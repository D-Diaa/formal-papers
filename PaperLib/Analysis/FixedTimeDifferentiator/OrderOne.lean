/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.FixedTimeDifferentiator.Defs

import PaperLib.Analysis.ODE.Caratheodory
import PaperLib.Analysis.ODE.SqrtDissipation
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Unconditional First-Order Uniform Differentiator Theory and Gain Sharpness

Complete first-order (`m = 1`) existence, uniform noisy accuracy, noiseless exact fixed-time
convergence, and gain-sharpness counterexamples for the Angulo–Moreno–Fridman uniform
differentiator in `ODE`:

1. **First-order inclusion characterization, pre-stage radius, and uniform settling horizon**
   (`ODE.mem_uniformDifferentiatorField_one_iff`, `ODE.orderOnePreStageRadius`,
   `ODE.orderOneSettlingTime`, `ODE.lt_orderOneSettlingTime`):
   explicit pre-stage compression radius
   $R_u = \max\bigl((2 L / k_1)^{1/(1 + \alpha)},\, (\alpha k_1 T_u / 2)^{-1/\alpha}\bigr)$ and
   initial-state- and noise-independent settling horizon
   $T_* = T_u + (R_u + 1) / (\kappa_1 - L) > T_u$.
2. **Global Filippov existence for $m = 1$** (`ODE.exists_isUniformDifferentiatorSol_one`,
   `ODE.exists_isUniformDifferentiatorSol_one_noiseless`):
   for every $L$-Lipschitz signal $y$, bounded Lebesgue-measurable noise $n$ (`|n t| ≤ η` on
   `[0, ∞)`), and initial state `z₀ : Fin 1 → ℝ`, global forward Filippov solutions exist on
   `[0, ∞)` by clamped Carathéodory integration on `[0, Tu]` concatenated with Lipschitz-regularized
   Arzelà–Ascoli compactness on `[Tu, ∞)`.
3. **Uniform noisy $\eta$-accuracy and noiseless exact convergence**
   (`ODE.abs_sub_le_add_orderOnePreStageRadius_at_switch`,
   `ODE.abs_sub_le_of_isUniformDifferentiatorSol_one`,
   `ODE.eq_of_isUniformDifferentiatorSol_one_noiseless`):
   deadzone quadratic Lyapunov analysis of $w(t) = \frac{1}{2}\max(0, |z_1(t) - y(t)| - \eta)^2$
   proves $|z_1(T_u) - y(T_u)| \le \eta + R_u$ at the switching instant and
   $|z_1(t) - y(t)| \le \eta$ for all $t \ge T_*$ (reducing to $z_1(t) = y(t)$ when $n = 0$).
4. **First-order gain-sharpness counterexamples** (`ODE.error_le_of_lt_lipschitz_one`,
   `ODE.tendsto_atBot_error_of_lt_lipschitz_one`, `ODE.not_exists_settling_of_lt_lipschitz_one`,
   `ODE.zeroPreStageTrajectory`, `ODE.isUniformDifferentiatorSol_zeroPreStageTrajectory`,
   `ODE.eq_zeroPreStageTrajectory_of_isUniformDifferentiatorSol`,
   `ODE.zeroPreStageTrajectory_ne_zero_of_lt`,
   `ODE.not_exists_uniform_settling_zero_prestage_one`):
   divergence to $-\infty$ against $y(t) = L t$ when $0 < \kappa_1 < L$, and exact linear growth
   $T_u + |z_1(0)| / \kappa_1$ of the settling time when $k_1 = 0$.

## Main declarations

- `ODE.mem_uniformDifferentiatorField_one_iff`, `ODE.orderOnePreStageRadius`,
  `ODE.orderOnePreStageRadius_def`, `ODE.orderOnePreStageRadius_pos`,
  `ODE.orderOnePreStageRadius_nonneg`, `ODE.orderOneSettlingTime`, `ODE.orderOneSettlingTime_def`,
  `ODE.lt_orderOneSettlingTime`, `ODE.orderOneSettlingTime_pos`,
  `ODE.exists_isUniformDifferentiatorSol_one`,
  `ODE.exists_isUniformDifferentiatorSol_one_noiseless`,
  `ODE.abs_sub_le_add_orderOnePreStageRadius_at_switch`,
  `ODE.abs_sub_le_of_isUniformDifferentiatorSol_one`,
  `ODE.eq_of_isUniformDifferentiatorSol_one_noiseless`, `ODE.error_le_of_lt_lipschitz_one`,
  `ODE.tendsto_atBot_error_of_lt_lipschitz_one`, `ODE.not_exists_settling_of_lt_lipschitz_one`,
  `ODE.zeroPreStageTrajectory`, `ODE.zeroPreStageTrajectory_def`,
  `ODE.zeroPreStageTrajectory_apply`, `ODE.zeroPreStageTrajectory_zero`,
  `ODE.isUniformDifferentiatorSol_zeroPreStageTrajectory`,
  `ODE.eq_zeroPreStageTrajectory_of_isUniformDifferentiatorSol`,
  `ODE.zeroPreStageTrajectory_ne_zero_of_lt`, `ODE.zeroPreStageTrajectory_eq_zero_of_ge`,
  `ODE.not_exists_uniform_settling_zero_prestage_one`.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric PaperLib.ODE Set
open scoped BoundedContinuousFunction NNReal Topology

namespace ODE

/-! ## 1. First-Order Inclusion Characterization, Pre-Stage Radius, and Settling Horizon -/

section Parameters

/-- Characterization of `ODE.uniformDifferentiatorField` at order `m = 1`. -/
@[grind =]
theorem mem_uniformDifferentiatorField_one_iff {Tu α : ℝ} {κ k : Fin 1 → ℝ}
    {yHat : ℝ → ℝ} {t : ℝ} {z v : Fin 1 → ℝ} :
    v ∈ uniformDifferentiatorField 1 Tu α κ k yHat t z ↔
      ∃ s ∈ setValuedSgn (z 0 - yHat t),
        v 0 = -κ 0 * differentiatorSwitch Tu t * s -
          k 0 * (1 - differentiatorSwitch Tu t) * signedRpow (1 + α) (z 0 - yHat t) := by
  rw [mem_uniformDifferentiatorField_iff]
  have hz0 : ∀ i : Fin 1, (⟨0, i.pos⟩ : Fin 1) = 0 := fun _ ↦ rfl
  constructor
  · intro h; have h0 := h 0; dsimp only at h0; rw [hz0 0] at h0
    simpa only [Fin.val_zero, zero_add, lt_self_iff_false, dite_false] using h0
  · intro h i; obtain rfl : i = 0 := Subsingleton.elim i 0; dsimp only; rw [hz0 0]
    simpa only [Fin.val_zero, zero_add, lt_self_iff_false, dite_false] using h

/-- Explicit pre-stage error radius
$R_u = \max\bigl((2 L / k_1)^{1/(1 + \alpha)},\, (\alpha k_1 T_u / 2)^{-1/\alpha}\bigr)$
achieved at the switching time `Tu` for the first-order uniform differentiator. -/
noncomputable def orderOnePreStageRadius (L k₁ α Tu : ℝ) : ℝ :=
  max ((2 * L / k₁) ^ (1 / (1 + α))) ((α * k₁ * Tu / 2) ^ (-1 / α))

theorem orderOnePreStageRadius_def (L k₁ α Tu : ℝ) : orderOnePreStageRadius L k₁ α Tu =
    max ((2 * L / k₁) ^ (1 / (1 + α))) ((α * k₁ * Tu / 2) ^ (-1 / α)) := rfl

/-- Strict positivity of `ODE.orderOnePreStageRadius` when `0 < k₁`, `0 < α`, `0 < Tu`. -/
theorem orderOnePreStageRadius_pos (L : ℝ) {k₁ α Tu : ℝ}
    (hk₁ : 0 < k₁) (hα : 0 < α) (hTu : 0 < Tu) : 0 < orderOnePreStageRadius L k₁ α Tu :=
  (Real.rpow_pos_of_pos (by positivity) (-1 / α)).trans_le (le_max_right _ _)

/-- Nonnegativity of `ODE.orderOnePreStageRadius` when `0 < k₁`, `0 < α`, `0 < Tu`. -/
theorem orderOnePreStageRadius_nonneg (L : ℝ) {k₁ α Tu : ℝ}
    (hk₁ : 0 < k₁) (hα : 0 < α) (hTu : 0 < Tu) : 0 ≤ orderOnePreStageRadius L k₁ α Tu :=
  (orderOnePreStageRadius_pos L hk₁ hα hTu).le

/-- Explicit initial-state- and noise-independent uniform convergence horizon
$T_* = T_u + (R_u + 1) / (\kappa_1 - L)$ for the first-order uniform differentiator. -/
noncomputable def orderOneSettlingTime (L k₁ κ₁ α Tu : ℝ) : ℝ :=
  Tu + (orderOnePreStageRadius L k₁ α Tu + 1) / (κ₁ - L)

theorem orderOneSettlingTime_def (L k₁ κ₁ α Tu : ℝ) : orderOneSettlingTime L k₁ κ₁ α Tu =
    Tu + (orderOnePreStageRadius L k₁ α Tu + 1) / (κ₁ - L) := rfl

/-- The settling horizon `ODE.orderOneSettlingTime` strictly exceeds `Tu` when `0 < k₁`, `L < κ₁`,
`0 < α`, and `0 < Tu`. -/
theorem lt_orderOneSettlingTime {L k₁ κ₁ α Tu : ℝ}
    (hk₁ : 0 < k₁) (hLκ : L < κ₁) (hα : 0 < α) (hTu : 0 < Tu) :
    Tu < orderOneSettlingTime L k₁ κ₁ α Tu := by
  have hR := orderOnePreStageRadius_nonneg L hk₁ hα hTu
  rw [orderOneSettlingTime_def]
  linarith [div_pos (by linarith : 0 < orderOnePreStageRadius L k₁ α Tu + 1) (sub_pos.mpr hLκ)]

/-- Positivity of `ODE.orderOneSettlingTime` when `0 < k₁`, `L < κ₁`, `0 < α`, `0 < Tu`. -/
theorem orderOneSettlingTime_pos {L k₁ κ₁ α Tu : ℝ}
    (hk₁ : 0 < k₁) (hLκ : L < κ₁) (hα : 0 < α) (hTu : 0 < Tu) :
    0 < orderOneSettlingTime L k₁ κ₁ α Tu := hTu.trans (lt_orderOneSettlingTime hk₁ hLκ hα hTu)

end Parameters

/-! ## 2. Private Analytic, Deadzone-Lyapunov, and Scalar-to-Vector Helpers -/

section PrivateHelpers

private lemma scalarSgn_mul_abs_eq (x : ℝ) : scalarSgn x * |x| = x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx <;>
    simp [scalarSgn_of_neg, scalarSgn_of_pos, abs_of_neg, abs_of_pos, *]

private lemma ae_ne_point (c a b : ℝ) : ∀ᵐ t ∂(volume.restrict (Icc a b)), t ≠ c :=
  (ae_restrict_iff' measurableSet_Icc).mpr <|
    (show ∀ᵐ t : ℝ, t ≠ c by simp [ae_iff, measure_singleton]).mono fun _ h _ ↦ h

private lemma abs_max_sub_max_le (c x y : ℝ) : |max c x - max c y| ≤ |x - y| := by
  rw [abs_le]; have hxy := abs_le.mp (le_rfl : |x - y| ≤ |x - y|)
  rcases le_total c x with hx | hx <;> rcases le_total c y with hy | hy
  · simp only [max_eq_right hx, max_eq_right hy]; exact hxy
  · rw [max_eq_right hx, max_eq_left hy]; constructor <;> linarith [abs_nonneg (x - y)]
  · rw [max_eq_left hx, max_eq_right hy]; constructor <;> linarith [abs_nonneg (x - y)]
  · rw [max_eq_left hx, max_eq_left hy, sub_self]; constructor <;> linarith [abs_nonneg (x - y)]

private lemma abs_min_sub_min_le (c x y : ℝ) : |min c x - min c y| ≤ |x - y| := by
  have h1 : min c x = -max (-c) (-x) := (le_total c x).elim
    (fun h ↦ by rw [min_eq_left h, max_eq_left (neg_le_neg h), neg_neg])
    (fun h ↦ by rw [min_eq_right h, max_eq_right (neg_le_neg h), neg_neg])
  have h2 : min c y = -max (-c) (-y) := (le_total c y).elim
    (fun h ↦ by rw [min_eq_left h, max_eq_left (neg_le_neg h), neg_neg])
    (fun h ↦ by rw [min_eq_right h, max_eq_right (neg_le_neg h), neg_neg])
  rw [h1, h2, show -max (-c) (-x) - -max (-c) (-y) = -(max (-c) (-x) - max (-c) (-y)) by ring,
    abs_neg]
  exact (abs_max_sub_max_le (-c) (-x) (-y)).trans_eq
    (by rw [show -x - -y = -(x - y) by ring, abs_neg])

private lemma abs_deriv_le_of_lipschitzWith_real {g : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hg : LipschitzWith L.toNNReal g) (t : ℝ) : |deriv g t| ≤ L := by
  by_cases hd : DifferentiableAt ℝ g t
  · have hlim0 : Tendsto (fun h : ℝ ↦ t + h) (𝓝[≠] 0) (𝓝 t) := by
      simpa only [add_zero, id_eq] using (tendsto_const_nhds (x := t)).add
        (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0))
    have h0 : Tendsto (fun h : ℝ ↦ t + h) (𝓝[≠] 0) (𝓝[≠] t) := tendsto_nhdsWithin_iff.mpr
      ⟨hlim0, eventually_of_mem self_mem_nhdsWithin fun _ hh ↦ by simpa using hh⟩
    have hslope : Tendsto (fun h : ℝ ↦ h⁻¹ * (g (t + h) - g t)) (𝓝[≠] 0) (𝓝 (deriv g t)) :=
      ((hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt).comp h0).congr fun _ ↦ by
        simp [slope, add_sub_cancel_left]
    refine le_of_tendsto hslope.abs (Eventually.mono self_mem_nhdsWithin fun h (hh : h ≠ 0) ↦ ?_)
    have hdist : |g (t + h) - g t| ≤ L * |h| := by
      have hl := hg.dist_le_mul (t + h) t
      rwa [Real.dist_eq, Real.dist_eq, add_sub_cancel_left, Real.coe_toNNReal L hL] at hl
    rw [abs_mul, abs_inv]
    exact (mul_le_mul_of_nonneg_left hdist (inv_nonneg.mpr (abs_nonneg h))).trans_eq
      (by field_simp [abs_ne_zero.mpr hh])
  · rw [deriv_zero_of_not_differentiableAt hd, abs_zero]; exact hL

private lemma hasDerivAt_signedRpow {p : ℝ} (hp : 1 < p) (x : ℝ) :
    HasDerivAt (signedRpow p) (p * |x| ^ (p - 1)) x := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [abs_of_neg hx]
    have hd := (HasDerivAt.comp (h₂ := fun u : ℝ ↦ u ^ p) (h := Neg.neg) x
      (Real.hasDerivAt_rpow_const (p := p) (Or.inl (neg_pos.mpr hx).ne')) (hasDerivAt_neg x)).neg
    exact (hd.congr_of_eventuallyEq (Filter.Eventually.mono (Iio_mem_nhds hx)
      fun y hy ↦ signedRpow_of_neg hy p)).congr_deriv (by ring)
  · rw [abs_zero, Real.zero_rpow (sub_pos.mpr hp).ne', mul_zero,
      hasDerivAt_iff_tendsto_slope_zero, tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [signedRpow_zero_right, sub_zero, zero_add, smul_eq_mul]
    have hlim : Tendsto (fun h : ℝ ↦ |h| ^ (p - 1)) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [abs_zero, Real.zero_rpow (sub_pos.mpr hp).ne'] using
        ((continuous_abs.rpow_const fun _ ↦ Or.inr (sub_pos.mpr hp).le).continuousAt
          (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with h hne
    rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_signedRpow hp0, ← Real.rpow_neg_one,
      ← Real.rpow_add (abs_pos.mpr hne) (-1) p, show -1 + p = p - 1 by ring]
  · rw [abs_of_pos hx]
    exact (Real.hasDerivAt_rpow_const (p := p) (Or.inl hx.ne')).congr_of_eventuallyEq
      (Filter.Eventually.mono (Ioi_mem_nhds hx) fun y hy ↦ signedRpow_of_pos hy p)

private lemma abs_signedRpow_sub_le {p B x y : ℝ} (hp : 1 < p) (hx : |x| ≤ B) (hy : |y| ≤ B) :
    |signedRpow p x - signedRpow p y| ≤ p * B ^ (p - 1) * |x - y| := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ ↦ (hasDerivAt_signedRpow hp u).hasDerivWithinAt)
    (fun u hu ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp0.le (Real.rpow_nonneg (abs_nonneg u) _))]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg u) (abs_le.mpr hu) (sub_pos.mpr hp).le) hp0.le)
    (convex_Icc (-B) B) (abs_le.mp hy) (abs_le.mp hx)

private noncomputable def halfMaxZeroSq (u : ℝ) : ℝ := (1 / 2) * (max 0 u) ^ 2

private lemma hasDerivAt_halfMaxZeroSq (u : ℝ) : HasDerivAt halfMaxZeroSq (max 0 u) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · rw [max_eq_left hu.le]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.mono (Iio_mem_nhds hu) fun z hz ↦
        by simp [halfMaxZeroSq, max_eq_left hz.le])
  · rw [max_self, hasDerivAt_iff_tendsto_slope_zero, tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [show halfMaxZeroSq 0 = 0 by simp [halfMaxZeroSq], sub_zero, zero_add, smul_eq_mul]
    have hc : Continuous (fun h : ℝ ↦ (1 / 2 : ℝ) * |h|) :=
      (continuous_const (y := (1 / 2 : ℝ))).mul continuous_abs
    have hlim : Tendsto (fun h : ℝ ↦ (1 / 2 : ℝ) * |h|) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with h hne
    rw [Real.norm_eq_abs, halfMaxZeroSq, abs_mul, abs_inv,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2) * (max 0 h) ^ 2)]
    have hsq : (max 0 h) ^ 2 ≤ |h| ^ 2 :=
      pow_le_pow_left₀ (le_max_left 0 h) (max_le (abs_nonneg h) (le_abs_self h)) 2
    exact (mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) * (max 0 h) ^ 2 ≤ (1 / 2) * |h| ^ 2 by
      linarith) (inv_nonneg.mpr (abs_nonneg h))).trans_eq (by field_simp [(abs_pos.mpr hne).ne'])
  · rw [max_eq_right hu.le]
    have hpow : HasDerivAt (fun z : ℝ ↦ (1 / 2 : ℝ) * z ^ 2) u u := by
      simpa [mul_assoc] using ((hasDerivAt_id u).pow 2).const_mul (1 / 2 : ℝ)
    exact hpow.congr_of_eventuallyEq
      (Filter.Eventually.mono (Ioi_mem_nhds hu) fun z hz ↦
        by simp [halfMaxZeroSq, max_eq_right hz.le])

private noncomputable def deadzoneExcess (η x : ℝ) : ℝ := max 0 (|x| - η)

private noncomputable def deadzoneQuad (η x : ℝ) : ℝ := (1 / 2) * (deadzoneExcess η x) ^ 2

private lemma deadzoneExcess_nonneg (η x : ℝ) : 0 ≤ deadzoneExcess η x := le_max_left 0 _

private lemma deadzoneQuad_nonneg (η x : ℝ) : 0 ≤ deadzoneQuad η x := by
  dsimp only [deadzoneQuad]; positivity

private lemma deadzoneQuad_eq_sum {η : ℝ} (hη : 0 ≤ η) (x : ℝ) :
    deadzoneQuad η x = halfMaxZeroSq (x - η) + halfMaxZeroSq (-x - η) := by
  dsimp only [deadzoneQuad, deadzoneExcess, halfMaxZeroSq]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [abs_of_neg hx, max_eq_left (by linarith : x - η ≤ 0)]; ring
  · rw [abs_zero, neg_zero, max_eq_left (by linarith : 0 - η ≤ 0)]; ring
  · rw [abs_of_pos hx, max_eq_left (by linarith : -x - η ≤ 0)]; ring

private lemma hasDerivAt_deadzoneQuad {η : ℝ} (hη : 0 ≤ η) (x : ℝ) :
    HasDerivAt (deadzoneQuad η) (scalarSgn x * deadzoneExcess η x) x := by
  rw [funext (deadzoneQuad_eq_sum hη)]
  have hd1 : HasDerivAt (fun z ↦ halfMaxZeroSq (z - η)) (max 0 (x - η)) x :=
    (HasDerivAt.comp (h₂ := halfMaxZeroSq) (h := fun z ↦ z - η) x
      (hasDerivAt_halfMaxZeroSq (x - η)) ((hasDerivAt_id x).sub_const η)).congr_deriv (mul_one _)
  have hd2 : HasDerivAt (fun z ↦ halfMaxZeroSq (-z - η)) (-max 0 (-x - η)) x :=
    (HasDerivAt.comp (h₂ := halfMaxZeroSq) (h := fun z ↦ -z - η) x
      (hasDerivAt_halfMaxZeroSq (-x - η)) ((hasDerivAt_neg x).sub_const η)).congr_deriv (by ring)
  refine (hd1.add hd2).congr_deriv ?_; dsimp only [deadzoneExcess]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [scalarSgn_of_neg hx, abs_of_neg hx, max_eq_left (by linarith : x - η ≤ 0)]; ring
  · rw [scalarSgn_zero, abs_zero, max_eq_left (by linarith : 0 - η ≤ 0),
      max_eq_left (by linarith : -0 - η ≤ 0)]; ring
  · rw [scalarSgn_of_pos hx, abs_of_pos hx, max_eq_left (by linarith : -x - η ≤ 0)]; ring

private lemma isAbsolutelyContinuousOn_deadzoneQuad {η a b : ℝ} {e : ℝ → ℝ}
    (hη : 0 ≤ η) (hab : a ≤ b) (he : IsAbsolutelyContinuousOn e a b) :
    IsAbsolutelyContinuousOn (fun t ↦ deadzoneQuad η (e t)) a b := by
  have h1 : ContDiff ℝ 1 halfMaxZeroSq := contDiff_one_iff_deriv.mpr
    ⟨fun u ↦ (hasDerivAt_halfMaxZeroSq u).differentiableAt,
      (continuous_const.max continuous_id).congr fun u ↦ ((hasDerivAt_halfMaxZeroSq u).deriv).symm⟩
  have hcd : ContDiff ℝ 1 (deadzoneQuad η) := by
    rw [funext (deadzoneQuad_eq_sum hη)]
    exact (h1.comp (contDiff_id.sub contDiff_const)).add (h1.comp (contDiff_neg.sub contDiff_const))
  exact isAbsolutelyContinuousOn_of_absolutelyContinuousOnInterval hab
    ((he.absolutelyContinuousOnInterval hab).comp_of_contDiffAt fun _ _ ↦ hcd.contDiffAt)

private lemma abs_le_add_of_deadzoneExcess_le {η x r : ℝ} (h : deadzoneExcess η x ≤ r) :
    |x| ≤ η + r := by
  have h1 : |x| - η ≤ deadzoneExcess η x := le_max_right 0 _
  linarith

private lemma noise_deadzone_sign_bounds {α η e n : ℝ}
    (hn : |n| ≤ η) (hα : 0 < α) (hpos : 0 < deadzoneExcess η e) :
    (∀ s ∈ setValuedSgn (e - n), scalarSgn e * s = 1) ∧
      (deadzoneExcess η e) ^ (1 + α) ≤ scalarSgn e * signedRpow (1 + α) (e - n) := by
  have habs_gt : η < |e| := by
    dsimp only [deadzoneExcess] at hpos
    by_contra hle; rw [max_eq_left (by linarith)] at hpos; exact lt_irrefl 0 hpos
  have hn_b := abs_le.mp hn; have h1α : 0 < 1 + α := by linarith
  rcases lt_trichotomy e 0 with he | rfl | he
  · have hex : deadzoneExcess η e = -e - η := by
      dsimp only [deadzoneExcess]
      rw [abs_of_neg he, max_eq_right (by rw [abs_of_neg he] at habs_gt; linarith)]
    have hen : e - n < 0 := by rw [abs_of_neg he] at habs_gt; linarith [hn_b.1]
    refine ⟨fun s hs ↦ ?_, ?_⟩
    · rw [setValuedSgn_of_neg hen, mem_singleton_iff] at hs; rw [scalarSgn_of_neg he, hs]; ring
    · rw [scalarSgn_of_neg he, signedRpow_of_neg hen]
      simpa only [neg_mul_neg, one_mul] using
        Real.rpow_le_rpow hpos.le (by rw [hex]; linarith [hn_b.1]) h1α.le
  · exfalso; rw [abs_zero] at habs_gt; linarith [abs_nonneg n]
  · have hex : deadzoneExcess η e = e - η := by
      dsimp only [deadzoneExcess]
      rw [abs_of_pos he, max_eq_right (by rw [abs_of_pos he] at habs_gt; linarith)]
    have hen : 0 < e - n := by rw [abs_of_pos he] at habs_gt; linarith [hn_b.2]
    refine ⟨fun s hs ↦ ?_, ?_⟩
    · rw [setValuedSgn_of_pos hen, mem_singleton_iff] at hs; rw [scalarSgn_of_pos he, hs]; ring
    · rw [scalarSgn_of_pos he, signedRpow_of_pos hen, one_mul]
      exact Real.rpow_le_rpow hpos.le (by rw [hex]; linarith [hn_b.2]) h1α.le

private lemma sub_mul_sub_nonneg_of_mem_setValuedSgn {x₁ x₂ s₁ s₂ : ℝ}
    (h₁ : s₁ ∈ setValuedSgn x₁) (h₂ : s₂ ∈ setValuedSgn x₂) :
    0 ≤ (x₁ - x₂) * (s₁ - s₂) := by
  obtain ⟨hb₁, hm₁⟩ := mem_setValuedSgn_iff.mp h₁; obtain ⟨hb₂, hm₂⟩ := mem_setValuedSgn_iff.mp h₂
  have hc₁ : x₁ * s₂ ≤ |x₁| :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg x₁) hb₂)
  have hc₂ : x₂ * s₁ ≤ |x₂| :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg x₂) hb₁)
  nlinarith [hm₁, hm₂]

private noncomputable def scalarDiffField (Tu α κ₁ k₁ : ℝ) (yHat : ℝ → ℝ) (t u : ℝ) : Set ℝ :=
  {w | ∃ s ∈ setValuedSgn (u - yHat t),
    w = -κ₁ * differentiatorSwitch Tu t * s -
      k₁ * (1 - differentiatorSwitch Tu t) * signedRpow (1 + α) (u - yHat t)}

private lemma isUniformDifferentiatorSol_one_of_scalar {Tu α : ℝ} {κ k : Fin 1 → ℝ}
    {yHat u : ℝ → ℝ}
    (hu : IsNonautDiffInclusionSolFrom (scalarDiffField Tu α (κ 0) (k 0) yHat) 0 u) :
    IsUniformDifferentiatorSol 1 Tu α κ k yHat (fun t _ ↦ u t) := by
  rw [isNonautDiffInclusionSolFrom_iff] at hu
  refine isUniformDifferentiatorSol_iff.mpr (isNonautDiffInclusionSolFrom_iff.mpr
    ⟨continuousOn_pi.mpr fun _ ↦ hu.1, fun T hT ↦ ?_⟩)
  obtain ⟨w, hw_int, hrep, hae⟩ := isNonautDiffInclusionSolOn_iff.mp (hu.2 T hT)
  let v : ℝ → Fin 1 → ℝ := fun s _ ↦ w s
  have hv_int : IntervalIntegrable v volume 0 T := (intervalIntegrable_iff_integrableOn_Ioc_of_le
    hT.le).mpr (integrable_pi_iff.mpr fun _ ↦
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp hw_int)
  refine isNonautDiffInclusionSolOn_iff.mpr ⟨v, hv_int, fun t ht ↦ ?_,
    hae.mono fun _ ht ↦ mem_uniformDifferentiatorField_one_iff.mpr ht⟩
  ext i; obtain rfl : i = 0 := Subsingleton.elim i 0
  have hv_sub := hv_int.mono_set (by
    rw [uIcc_of_le ht.1, uIcc_of_le hT.le]; exact Icc_subset_Icc_right ht.2)
  have hint_eval : (∫ s in 0..t, v s) 0 = ∫ s in 0..t, w s :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).intervalIntegral_comp_comm
      hv_sub).symm
  rw [Pi.add_apply, hint_eval]; exact hrep t ht

private lemma scalar_ac_and_ae_deriv_of_isUniformDifferentiatorSol_one {Tu α : ℝ}
    {κ k : Fin 1 → ℝ} {yHat : ℝ → ℝ} {z : ℝ → Fin 1 → ℝ}
    (hz : IsUniformDifferentiatorSol 1 Tu α κ k yHat z) :
    let u : ℝ → ℝ := fun t ↦ z t 0
    ContinuousOn u (Ici 0) ∧ (∀ T ≥ 0, IsAbsolutelyContinuousOn u 0 T) ∧
      ∀ T > 0, ∀ᵐ t ∂(volume.restrict (Icc 0 T)), HasDerivAt u (deriv u t) t ∧
        ∃ s ∈ setValuedSgn (u t - yHat t),
          deriv u t = -κ 0 * differentiatorSwitch Tu t * s -
            k 0 * (1 - differentiatorSwitch Tu t) * signedRpow (1 + α) (u t - yHat t) := by
  intro u; rw [isUniformDifferentiatorSol_iff] at hz
  refine ⟨(continuous_apply (0 : Fin 1)).comp_continuousOn hz.1, fun T hT ↦ ?_, fun T hT ↦ ?_⟩
  · obtain ⟨v, hv_int, hrep⟩ := isAbsolutelyContinuousOn_iff.mp (hz.isAbsolutelyContinuousOn hT)
    refine ⟨fun s ↦ v s 0, (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
      ((integrable_pi_iff.mp ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hv_int)) 0),
      fun t ht ↦ ?_⟩
    have hv_sub := hv_int.mono_set (by
      rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2)
    have hint_eval : (∫ s in 0..t, v s) 0 = ∫ s in 0..t, v s 0 :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).intervalIntegral_comp_comm
        hv_sub).symm
    simpa only [u, Pi.add_apply, hint_eval] using congrArg (fun x : Fin 1 → ℝ ↦ x 0) (hrep t ht)
  · filter_upwards [hz.ae_hasDerivAt_mem hT.le] with t ⟨hdz, hmem⟩
    have hdu0 : HasDerivAt u (deriv z t 0) t := (hasDerivAt_pi.mp hdz) 0
    have hd_eq : deriv u t = deriv z t 0 := hdu0.deriv
    rw [mem_uniformDifferentiatorField_one_iff] at hmem; rw [← hd_eq] at hdu0 hmem
    exact ⟨hdu0, hmem⟩

end PrivateHelpers

/-! ## 3. Global Filippov Existence for the First-Order Uniform Differentiator -/

section Existence

private lemma exists_prestage_scalar_solOn {L Tu α η κ₁ k₁ : ℝ} {y n : ℝ → ℝ}
    (hL : 0 ≤ L) (hk₁ : 0 ≤ k₁) (hα : 0 < α) (hTu : 0 < Tu)
    (hy : LipschitzWith L.toNNReal y) (hn_meas : Measurable n) (hη : 0 ≤ η)
    (hn_bdd : ∀ t ≥ 0, |n t| ≤ η) (u₀ : ℝ) :
    ∃ u : ℝ → ℝ, u 0 = u₀ ∧
      IsNonautDiffInclusionSolOn (scalarDiffField Tu α κ₁ k₁ (fun t ↦ y t + n t)) 0 Tu u := by
  let yHat : ℝ → ℝ := fun t ↦ y t + n t
  have hyHat_meas : Measurable yHat := hy.continuous.measurable.add hn_meas
  let My : ℝ := |y 0| + L * Tu + η
  have hMy_nn : 0 ≤ My := add_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg hL hTu.le)) hη
  have hyHat_bdd : ∀ t ∈ Icc 0 Tu, |yHat t| ≤ My := fun t ht ↦ by
    have hl := hy.dist_le_mul t 0
    rw [Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg ht.1, Real.coe_toNNReal L hL] at hl
    have hyt : |y t| ≤ |y 0| + L * Tu := by
      linarith [abs_sub_abs_le_abs_sub (y t) (y 0), mul_le_mul_of_nonneg_left ht.2 hL]
    exact (abs_add_le _ _).trans (add_le_add hyt (hn_bdd t ht.1))
  let R₀ : ℝ := max |u₀| My; have hR₀_nn : 0 ≤ R₀ := le_trans hMy_nn (le_max_right _ _)
  let clampR : ℝ → ℝ := fun u ↦ max (-R₀) (min R₀ u)
  have hclamp_abs : ∀ u, |clampR u| ≤ R₀ := fun u ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  let fPre : ℝ → ℝ → ℝ := fun t u ↦ -k₁ * signedRpow (1 + α) (clampR u - yHat t)
  let Klip : ℝ := k₁ * ((1 + α) * (2 * R₀) ^ α)
  have hf_car : IsCaratheodoryLipschitzOn fPre 0 Tu (fun _ ↦ Klip) := by
    rw [isCaratheodoryLipschitzOn_iff]
    refine ⟨hTu.le, integrableOn_const (hs := measure_Icc_lt_top.ne),
      Eventually.of_forall fun _ ↦ by positivity,
      fun u ↦ (measurable_const.mul ((continuous_signedRpow (by positivity)).measurable.comp
        (measurable_const.sub hyHat_meas))).aestronglyMeasurable, ?_, ?_⟩
    · refine (integrableOn_const (C := k₁ * (2 * R₀) ^ (1 + α))
        (hs := measure_Icc_lt_top.ne)).mono'
        (measurable_const.mul ((continuous_signedRpow (by positivity)).measurable.comp
          (measurable_const.sub hyHat_meas))).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [Real.norm_eq_abs]; dsimp only [fPre]
      rw [abs_mul, abs_neg, abs_of_nonneg hk₁, abs_signedRpow (by positivity)]
      have harg : |clampR 0 - yHat t| ≤ 2 * R₀ :=
        (abs_sub _ _).trans (by linarith [hclamp_abs 0, hyHat_bdd t ht, le_max_right |u₀| My])
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) harg (by positivity)) hk₁
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht u₁ u₂
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; dsimp only [fPre]
      rw [show -k₁ * signedRpow (1 + α) (clampR u₁ - yHat t) -
          -k₁ * signedRpow (1 + α) (clampR u₂ - yHat t) =
        -k₁ * (signedRpow (1 + α) (clampR u₁ - yHat t) -
          signedRpow (1 + α) (clampR u₂ - yHat t)) by ring,
        abs_mul, abs_neg, abs_of_nonneg hk₁]
      have hb1 : |clampR u₁ - yHat t| ≤ 2 * R₀ :=
        (abs_sub _ _).trans (by linarith [hclamp_abs u₁, hyHat_bdd t ht, le_max_right |u₀| My])
      have hb2 : |clampR u₂ - yHat t| ≤ 2 * R₀ :=
        (abs_sub _ _).trans (by linarith [hclamp_abs u₂, hyHat_bdd t ht, le_max_right |u₀| My])
      have hsub_sr := abs_signedRpow_sub_le (by linarith : 1 < 1 + α) hb1 hb2
      rw [show 1 + α - 1 = α by ring, sub_sub_sub_cancel_right] at hsub_sr
      have hcl := (abs_max_sub_max_le (-R₀) _ _).trans (abs_min_sub_min_le R₀ u₁ u₂)
      exact (mul_le_mul_of_nonneg_left hsub_sr hk₁).trans
        (by dsimp only [Klip]; rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_left hcl (by positivity))
  let u := hf_car.forwardSol u₀; have hu0 : u 0 = u₀ := hf_car.forwardSol_initial u₀
  have hu_ac := isAbsolutelyContinuousOn_of_absolutelyContinuousOnInterval hTu.le
    (hf_car.absolutelyContinuousOnInterval_forwardSol u₀)
  have htrap : ∀ t ∈ Icc 0 Tu, |u t| ≤ R₀ := fun t ht ↦ by
    let V : ℝ → ℝ := fun s ↦ deadzoneQuad R₀ (u s)
    have hV_d : ∀ᵐ s ∂(volume.restrict (Icc 0 t)), deriv V s ≤ 0 := by
      have hsub : Icc 0 t ⊆ Icc 0 Tu := Icc_subset_Icc_right ht.2
      filter_upwards
        [ae_restrict_of_ae_restrict_of_subset hsub (hf_car.ae_hasDerivAt_forwardSol u₀),
        ae_restrict_mem measurableSet_Icc] with s hds hsmem
      have hdV : HasDerivAt V (scalarSgn (u s) * deadzoneExcess R₀ (u s) * fPre s (u s)) s :=
        HasDerivAt.comp (h₂ := deadzoneQuad R₀) (h := u) s
          (hasDerivAt_deadzoneQuad hR₀_nn (u s)) hds
      rw [hdV.deriv]
      have hy_le := abs_le.mp (hyHat_bdd s (hsub hsmem)); have hMy_R₀ : My ≤ R₀ := le_max_right _ _
      by_cases hex : |u s| ≤ R₀
      · rw [show deadzoneExcess R₀ (u s) = 0 from max_eq_left (by linarith)]; ring_nf; exact le_rfl
      · push Not at hex
        rcases lt_trichotomy (u s) 0 with hus | hus0 | hus
        · have hcl : clampR (u s) = -R₀ := by
            have : u s < -R₀ := by rw [abs_of_neg hus] at hex; linarith
            dsimp only [clampR]; rw [min_eq_right (by linarith), max_eq_left (by linarith)]
          have hsr : signedRpow (1 + α) (clampR (u s) - yHat s) ≤ 0 :=
            ((strictMono_signedRpow (by linarith : 0 < 1 + α)).monotone
              (by rw [hcl]; linarith [hy_le.1])).trans_eq (signedRpow_zero_right _)
          have hf_nn : 0 ≤ fPre s (u s) := mul_nonneg_of_nonpos_of_nonpos (by linarith) hsr
          rw [scalarSgn_of_neg hus]; nlinarith [deadzoneExcess_nonneg R₀ (u s)]
        · rw [hus0, scalarSgn_zero, zero_mul, zero_mul]
        · have hcl : clampR (u s) = R₀ := by
            have : R₀ < u s := by rw [abs_of_pos hus] at hex; linarith
            dsimp only [clampR]; rw [min_eq_left this.le, max_eq_right (by linarith)]
          have hsr : 0 ≤ signedRpow (1 + α) (clampR (u s) - yHat s) :=
            (signedRpow_zero_right (1 + α)).symm.trans_le
              ((strictMono_signedRpow (by linarith : 0 < 1 + α)).monotone
                (by rw [hcl]; linarith [hy_le.2]))
          have hf_np : fPre s (u s) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hsr
          rw [scalarSgn_of_pos hus, one_mul]
          exact mul_nonpos_of_nonneg_of_nonpos (deadzoneExcess_nonneg R₀ (u s)) hf_np
    have hV0 : V 0 = 0 := by
      dsimp only [V, deadzoneQuad, deadzoneExcess]
      rw [hu0, max_eq_left (sub_nonpos.mpr (le_max_left |u₀| My))]; ring
    have hV_ac : IsAbsolutelyContinuousOn V 0 t :=
      isAbsolutelyContinuousOn_deadzoneQuad hR₀_nn ht.1 (hu_ac.mono le_rfl ht.1 ht.2)
    have hVt_le :=
      (antitone_of_isAbsolutelyContinuousOn_ae_deriv_nonpos ht.1 hV_ac hV_d).trans_eq hV0
    have hVt0 : deadzoneExcess R₀ (u t) = 0 := sq_eq_zero_iff.mp
      (le_antisymm (by dsimp only [V, deadzoneQuad] at hVt_le; linarith) (sq_nonneg _))
    exact (abs_le_add_of_deadzoneExcess_le hVt0.le).trans_eq (add_zero R₀)
  refine ⟨u, hu0, isNonautDiffInclusionSolOn_iff.mpr ⟨fun s ↦ fPre s (u s),
    (intervalIntegrable_iff_integrableOn_Icc_of_le hTu.le).mpr
      (hf_car.integrableOn_comp (hf_car.continuousOn_forwardSol u₀)),
    fun t ht ↦ by rw [hu0]; exact hf_car.forwardSol_eq_add_intervalIntegral u₀ t ht, ?_⟩⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_ne_point Tu 0 Tu] with t ht hne
  have hb := abs_le.mp (htrap t ht)
  have hcl : clampR (u t) = u t := by dsimp only [clampR]; rw [min_eq_right hb.2, max_eq_right hb.1]
  refine ⟨scalarSgn (u t - yHat t), scalarSgn_mem_setValuedSgn _, ?_⟩
  rw [differentiatorSwitch_of_lt (ht.2.lt_of_ne hne)]; dsimp only [fPre]; rw [hcl]; ring

private lemma exists_subseq_tendstoUniformlyOn_Icc_scalar {a b : ℝ} {M : ℝ≥0} {K : Set ℝ}
    (hK : IsCompact K) {un : ℕ → ℝ → ℝ} (hmem : ∀ j, ∀ t ∈ Icc a b, un j t ∈ K)
    (hlip : ∀ j, LipschitzOnWith M (un j) (Icc a b)) :
    ∃ (φ : ℕ → ℕ) (u : ℝ → ℝ), StrictMono φ ∧ LipschitzOnWith M u (Icc a b) ∧
      TendstoUniformlyOn (fun k ↦ un (φ k)) u atTop (Icc a b) := by
  classical
  let f : ℕ → (Icc a b) →ᵇ ℝ := fun j ↦ BoundedContinuousFunction.mkOfCompact
    ⟨fun t ↦ un j t.1, (hlip j).continuousOn.comp_continuous continuous_subtype_val fun t ↦ t.2⟩
  have heq : Equicontinuous (fun (p : range f) (t : Icc a b) ↦ p.1 t) := fun t ↦
    Metric.equicontinuousAt_iff.mpr fun ε hε ↦
      ⟨ε / ((M : ℝ) + 1), by positivity, fun s hst ⟨_, j, rfl⟩ ↦ by
        have h1 := (lipschitzOnWith_iff_dist_le_mul.mp (hlip j)) t.1 t.2 s.1 s.2
        have hpos : 0 < (M : ℝ) + 1 := by positivity
        have hst' : dist t.1 s.1 < ε / ((M : ℝ) + 1) := by
          simpa only [Subtype.dist_eq, dist_comm] using hst
        exact h1.trans_lt <| (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg).trans_lt <|
          (mul_lt_mul_of_pos_left hst' hpos).trans_eq (by field_simp [hpos.ne'])⟩
  obtain ⟨f_lim, _, φ, hφ, hlim⟩ := (BoundedContinuousFunction.arzela_ascoli K hK (range f)
    (by rintro _ t ⟨j, rfl⟩; exact hmem j t.1 t.2) heq).tendsto_subseq
    fun j ↦ subset_closure ⟨j, rfl⟩
  let u : ℝ → ℝ := fun t ↦ if ht : t ∈ Icc a b then f_lim ⟨t, ht⟩ else 0
  have hunif : TendstoUniformlyOn (fun k ↦ un (φ k)) u atTop (Icc a b) :=
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
      refine eventually_atTop.mpr ⟨N, fun k hk t ht ↦ ?_⟩
      have hdist : dist (f (φ k) ⟨t, ht⟩) (f_lim ⟨t, ht⟩) < ε :=
        (BoundedContinuousFunction.dist_coe_le_dist ⟨t, ht⟩).trans_lt (hN k hk)
      rw [dist_comm] at hdist
      simpa only [u, dite_eq_left ht, f, BoundedContinuousFunction.mkOfCompact_apply,
        ContinuousMap.coe_mk] using hdist
  exact ⟨φ, u, hφ, lipschitzOnWith_iff_dist_le_mul.mpr fun s hs t ht ↦
    le_of_tendsto ((hunif.tendsto_at hs).dist (hunif.tendsto_at ht))
      (Eventually.of_forall fun k ↦ (lipschitzOnWith_iff_dist_le_mul.mp (hlip (φ k))) s hs t ht),
    hunif⟩

private noncomputable def satSgn (j : ℕ) (x : ℝ) : ℝ := max (-1) (min 1 (((j : ℝ) + 1) * x))

private lemma abs_satSgn_le_one (j : ℕ) (x : ℝ) : |satSgn j x| ≤ 1 :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma satSgn_neg (j : ℕ) (x : ℝ) : satSgn j (-x) = -satSgn j x := by
  dsimp only [satSgn]; set y : ℝ := ((j : ℝ) + 1) * x
  rw [show ((j : ℝ) + 1) * (-x) = -y by ring]
  rcases lt_or_ge y (-1) with h1 | h1
  · rw [min_eq_left (by linarith : 1 ≤ -y), max_eq_right (by norm_num),
      min_eq_right (by linarith : y ≤ 1), max_eq_left h1.le]; ring
  · rcases le_or_gt y 1 with h2 | h2
    · rw [min_eq_right (by linarith : -y ≤ 1), max_eq_right (by linarith : -1 ≤ -y),
        min_eq_right h2, max_eq_right h1]
    · rw [min_eq_right (by linarith : -y ≤ 1), max_eq_left (by linarith : -y ≤ -1),
        min_eq_left h2.le, max_eq_right (by norm_num)]

private lemma abs_satSgn_sub_le (j : ℕ) (x₁ x₂ : ℝ) :
    |satSgn j x₁ - satSgn j x₂| ≤ ((j : ℝ) + 1) * |x₁ - x₂| := by
  dsimp only [satSgn]
  have h1 := (abs_max_sub_max_le (-1) _ _).trans
    (abs_min_sub_min_le 1 (((j : ℝ) + 1) * x₁) (((j : ℝ) + 1) * x₂))
  simpa only [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (j : ℝ) + 1)] using h1

private lemma slope_eq_neg_kappa_of_gt {a b κ₁ : ℝ} (hκ₁ : 0 < κ₁)
    {g w : ℝ → ℝ} {wSeq : ℕ → ℝ → ℝ} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hunif : TendstoUniformlyOn wSeq w atTop (Icc a b)) (hw_cont : ContinuousOn w (Icc a b))
    (hf_int : ∀ k, IntervalIntegrable (fun s ↦ -κ₁ * satSgn (φ k) (wSeq k s - g s)) volume a b)
    (hwSeq_diff : ∀ k t₁ t₂, t₁ ∈ Icc a b → t₂ ∈ Icc a b → t₁ ≤ t₂ →
      wSeq k t₂ - wSeq k t₁ = ∫ s in t₁..t₂, (-κ₁ * satSgn (φ k) (wSeq k s - g s)))
    (hpos_int : ∀ q : ℚ, IntervalIntegrable (fun s ↦ max 0 (g s - (q : ℝ))) volume a b)
    {t vt : ℝ} (htmem : t ∈ Icc a b) (htb : t < b) (hdw : HasDerivAt w vt t)
    (hd_pos : ∀ q : ℚ,
      HasDerivAt (fun r ↦ ∫ s in a..r, max 0 (g s - (q : ℝ))) (max 0 (g t - (q : ℝ))) t)
    (hgt : g t < w t) : vt = -κ₁ := by
  have hab : a ≤ b := htmem.1.trans htmem.2
  obtain ⟨q, hq_gt, _⟩ := exists_rat_btwn hgt
  set δ : ℝ := (w t - (q : ℝ)) / 4; have hδ : 0 < δ := by dsimp only [δ]; linarith
  let P : ℝ → ℝ := fun s ↦ max 0 (g s - (q : ℝ))
  have hdP0 : HasDerivAt (fun r ↦ ∫ s in a..r, P s) 0 t :=
    (max_eq_left (sub_nonpos.mpr hq_gt.le) : P t = 0) ▸ hd_pos q
  obtain ⟨ρ, hρ, hball⟩ := Metric.continuousWithinAt_iff.mp (hw_cont t htmem) δ hδ
  have hbound_h : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 ≤ h⁻¹ * (w (t + h) - w t) + κ₁ ∧
      h⁻¹ * (w (t + h) - w t) + κ₁ ≤
        (2 * κ₁ / δ) * (h⁻¹ * ((∫ s in a..(t + h), P s) - ∫ s in a..t, P s)) := by
    filter_upwards [self_mem_nhdsWithin,
      Filter.Eventually.mono (Ioo_mem_nhdsGT (lt_min (sub_pos.mpr htb) hρ)) fun _ hh ↦ hh.2]
      with h (hh0 : 0 < h) hh_lt
    have htle : t ≤ t + h := by linarith
    have hth_mem : t + h ∈ Icc a b := ⟨by linarith [htmem.1], by linarith [lt_min_iff.mp hh_lt]⟩
    have hw_near : ∀ s ∈ Icc t (t + h), (q : ℝ) + 3 * δ < w s := fun s hs ↦ by
      have hds : dist s t < ρ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
        linarith [hs.2, (lt_min_iff.mp hh_lt).2]
      have h1 := abs_lt.mp (by
        simpa [Real.dist_eq] using hball ⟨htmem.1.trans hs.1, hs.2.trans hth_mem.2⟩ hds)
      dsimp only [δ] at h1 ⊢; linarith [h1.1]
    have hsub_at : uIcc a t ⊆ uIcc a b := by
      rw [uIcc_of_le htmem.1, uIcc_of_le hab]; exact Icc_subset_Icc_right htmem.2
    have hsub_th : uIcc t (t + h) ⊆ uIcc a b := by
      rw [uIcc_of_le htle, uIcc_of_le hab]; exact Icc_subset_Icc htmem.1 hth_mem.2
    have hP_th := (hpos_int q).mono_set hsub_th
    rw [show (∫ s in a..(t + h), P s) - ∫ s in a..t, P s = ∫ s in t..(t + h), P s by
      linarith [intervalIntegral.integral_add_adjacent_intervals ((hpos_int q).mono_set hsub_at)
        hP_th]]
    have hφ_big : ∀ᶠ k in atTop, 1 / δ ≤ (φ k : ℝ) + 1 := by
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
      exact eventually_atTop.mpr ⟨N, fun k hk ↦ by
        linarith [show (N : ℝ) ≤ (φ k : ℝ) by exact_mod_cast hk.trans (hφ.id_le k)]⟩
    have hk_bounds : ∀ᶠ k in atTop, 0 ≤ (wSeq k (t + h) - wSeq k t) + κ₁ * h ∧
        (wSeq k (t + h) - wSeq k t) + κ₁ * h ≤ (2 * κ₁ / δ) * ∫ s in t..(t + h), P s := by
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif δ hδ, hφ_big] with k hk_u hk_φ
      have hf_th := (hf_int k).mono_set hsub_th
      have hconst_int : ∫ _s in t..(t + h), κ₁ = κ₁ * h := by
        rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul, mul_comm]
      have hint_eq : (wSeq k (t + h) - wSeq k t) + κ₁ * h =
          ∫ s in t..(t + h), ((-κ₁ * satSgn (φ k) (wSeq k s - g s)) + κ₁) := by
        rw [hwSeq_diff k t (t + h) htmem hth_mem htle, ← hconst_int,
          ← intervalIntegral.integral_add hf_th intervalIntegrable_const]
      have hpt : ∀ s ∈ Icc t (t + h), 0 ≤ (-κ₁ * satSgn (φ k) (wSeq k s - g s)) + κ₁ ∧
          (-κ₁ * satSgn (φ k) (wSeq k s - g s)) + κ₁ ≤ (2 * κ₁ / δ) * P s := fun s hs ↦ by
        have hs_b := abs_le.mp (abs_satSgn_le_one (φ k) (wSeq k s - g s))
        refine ⟨by nlinarith, ?_⟩
        by_cases hgs : g s ≤ (q : ℝ) + δ
        · have hku := abs_lt.mp (by
            simpa [Real.dist_eq] using hk_u s ⟨htmem.1.trans hs.1, hs.2.trans hth_mem.2⟩)
          have hprod : 1 ≤ ((φ k : ℝ) + 1) * (wSeq k s - g s) := by
            calc (1 : ℝ) = (1 / δ) * δ := by field_simp [hδ.ne']
              _ ≤ ((φ k : ℝ) + 1) * (wSeq k s - g s) :=
                mul_le_mul hk_φ (by linarith [hw_near s hs, hku.2]) hδ.le (by positivity)
          have hsat1 : satSgn (φ k) (wSeq k s - g s) = 1 := by
            dsimp only [satSgn]; rw [min_eq_left hprod, max_eq_right (by norm_num)]
          rw [hsat1, mul_one, neg_add_cancel]
          exact mul_nonneg (div_nonneg (by positivity) hδ.le) (le_max_left 0 _)
        · push Not at hgs
          have hPs : δ < P s := lt_of_lt_of_le (by linarith) (le_max_right 0 (g s - (q : ℝ)))
          have hle1 : (-κ₁ * satSgn (φ k) (wSeq k s - g s)) + κ₁ ≤ 2 * κ₁ := by nlinarith [hs_b.1]
          have hlt2 : 2 * κ₁ < (2 * κ₁ / δ) * P s := by
            calc 2 * κ₁ = (2 * κ₁ / δ) * δ := by field_simp [hδ.ne']
              _ < (2 * κ₁ / δ) * P s := mul_lt_mul_of_pos_left hPs (by positivity)
          linarith
      rw [hint_eq]
      refine ⟨intervalIntegral.integral_nonneg htle fun s hs ↦ (hpt s hs).1, ?_⟩
      exact (intervalIntegral.integral_mono_on htle (hf_th.add intervalIntegrable_const)
        (hP_th.const_mul _) fun s hs ↦ (hpt s hs).2).trans_eq
        (intervalIntegral.integral_const_mul _ _)
    have hlim_w : Tendsto (fun k ↦ (wSeq k (t + h) - wSeq k t) + κ₁ * h) atTop
        (𝓝 ((w (t + h) - w t) + κ₁ * h)) :=
      ((hunif.tendsto_at hth_mem).sub (hunif.tendsto_at htmem)).add tendsto_const_nhds
    have hlo := ge_of_tendsto hlim_w (hk_bounds.mono fun _ hk ↦ hk.1)
    have hhi := le_of_tendsto hlim_w (hk_bounds.mono fun _ hk ↦ hk.2)
    rw [show h⁻¹ * (w (t + h) - w t) + κ₁ = h⁻¹ * ((w (t + h) - w t) + κ₁ * h) by
      field_simp [hh0.ne']]
    exact ⟨mul_nonneg (inv_nonneg.mpr hh0.le) hlo,
      (mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr hh0.le)).trans_eq (by ring)⟩
  have hlim_lhs : Tendsto (fun h : ℝ ↦ h⁻¹ * (w (t + h) - w t) + κ₁) (𝓝[>] 0) (𝓝 (vt + κ₁)) := by
    simpa only [smul_eq_mul] using (hdw.tendsto_slope_zero_right).add tendsto_const_nhds
  have hlim_rhs : Tendsto (fun h : ℝ ↦
      (2 * κ₁ / δ) * (h⁻¹ * ((∫ s in a..(t + h), P s) - ∫ s in a..t, P s))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [smul_eq_mul, mul_zero] using (hdP0.tendsto_slope_zero_right).const_mul (2 * κ₁ / δ)
  linarith [ge_of_tendsto hlim_lhs (hbound_h.mono fun _ hh ↦ hh.1),
    le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (hbound_h.mono fun _ hh ↦ hh.2)]

private lemma exists_poststage_scalar_solOn {Tu α κ₁ k₁ a b My : ℝ} {yHat : ℝ → ℝ}
    (hκ₁ : 0 ≤ κ₁) (hTua : Tu ≤ a) (hab : a < b) (hyHat_meas : Measurable yHat)
    (hMy : 0 ≤ My) (hyHat_bdd : ∀ t ∈ Icc a b, |yHat t| ≤ My) (ua : ℝ) :
    ∃ u : ℝ → ℝ, u a = ua ∧ IsNonautDiffInclusionSolOn (scalarDiffField Tu α κ₁ k₁ yHat) a b u := by
  let fPost : ℕ → ℝ → ℝ → ℝ := fun j t u ↦ -κ₁ * satSgn j (u - yHat t)
  have hsat_cont : ∀ j, Continuous (satSgn j) := fun j ↦
    continuous_const.max (continuous_const.min (continuous_const.mul continuous_id))
  have hf_car : ∀ j, IsCaratheodoryLipschitzOn (fPost j) a b (fun _ ↦ κ₁ * ((j : ℝ) + 1)) :=
    fun j ↦ (isCaratheodoryLipschitzOn_iff _ _ _ _).mpr ⟨hab.le,
      integrableOn_const (hs := measure_Icc_lt_top.ne), Eventually.of_forall fun _ ↦ by positivity,
      fun u ↦ (measurable_const.mul ((hsat_cont j).measurable.comp
        (measurable_const.sub hyHat_meas))).aestronglyMeasurable,
      (integrableOn_const (C := κ₁) (hs := measure_Icc_lt_top.ne)).mono'
        (measurable_const.mul ((hsat_cont j).measurable.comp
          (measurable_const.sub hyHat_meas))).aestronglyMeasurable
        (Eventually.of_forall fun t ↦ by
          rw [Real.norm_eq_abs]; dsimp only [fPost]; rw [abs_mul, abs_neg, abs_of_nonneg hκ₁]
          exact mul_le_of_le_one_right hκ₁ (abs_satSgn_le_one j _)),
      Eventually.of_forall fun t u₁ u₂ ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs]; dsimp only [fPost]
        rw [show -κ₁ * satSgn j (u₁ - yHat t) - -κ₁ * satSgn j (u₂ - yHat t) =
          -κ₁ * (satSgn j (u₁ - yHat t) - satSgn j (u₂ - yHat t)) by ring,
          abs_mul, abs_neg, abs_of_nonneg hκ₁, mul_assoc]
        have hsub := abs_satSgn_sub_le j (u₁ - yHat t) (u₂ - yHat t)
        rw [sub_sub_sub_cancel_right] at hsub; exact mul_le_mul_of_nonneg_left hsub hκ₁⟩
  let uSeq : ℕ → ℝ → ℝ := fun j ↦ (hf_car j).forwardSol ua
  have hu_init : ∀ j, uSeq j a = ua := fun j ↦ (hf_car j).forwardSol_initial ua
  have hf_int : ∀ j, IntervalIntegrable (fun s ↦ fPost j s (uSeq j s)) volume a b := fun j ↦
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr
      ((hf_car j).integrableOn_comp ((hf_car j).continuousOn_forwardSol ua))
  have hu_rep : ∀ j, ∀ t ∈ Icc a b, uSeq j t = uSeq j a + ∫ s in a..t, fPost j s (uSeq j s) :=
    fun j t ht ↦ by rw [hu_init j]; exact (hf_car j).forwardSol_eq_add_intervalIntegral ua t ht
  have hu_lip : ∀ j, LipschitzOnWith κ₁.toNNReal (uSeq j) (Icc a b) := fun j ↦
    IsAbsolutelyContinuousOn.lipschitzOnWith_of_ae_norm_le (hf_int j) (hu_rep j)
      (Eventually.of_forall fun s ↦ by
        rw [Real.norm_eq_abs, Real.coe_toNNReal κ₁ hκ₁]; dsimp only [fPost]
        rw [abs_mul, abs_neg, abs_of_nonneg hκ₁]
        exact mul_le_of_le_one_right hκ₁ (abs_satSgn_le_one j _))
  have hmem_ball : ∀ j, ∀ t ∈ Icc a b, uSeq j t ∈ closedBall ua (κ₁ * (b - a)) := fun j t ht ↦ by
    have hd := (lipschitzOnWith_iff_dist_le_mul.mp (hu_lip j)) t ht a (left_mem_Icc.mpr hab.le)
    rw [hu_init j, Real.coe_toNNReal κ₁ hκ₁, Real.dist_eq t a,
      abs_of_nonneg (sub_nonneg.mpr ht.1)] at hd
    exact mem_closedBall.mpr (hd.trans (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hκ₁))
  obtain ⟨φ, uLim, hφ, huLim_lip, hunif⟩ := exists_subseq_tendstoUniformlyOn_Icc_scalar
    (isCompact_closedBall ua (κ₁ * (b - a))) hmem_ball hu_lip
  have huLim_a : uLim a = ua := tendsto_nhds_unique (hunif.tendsto_at (left_mem_Icc.mpr hab.le))
    (by simpa only [hu_init] using tendsto_const_nhds)
  obtain ⟨v, hv_int, hrep, hae_v⟩ := lipschitzOnWith_isAbsolutelyContinuousOn hab.le huLim_lip
  have hpart_int : ∀ (g : ℝ → ℝ), Measurable g → (∀ t ∈ Icc a b, |g t| ≤ My) →
      ∀ q : ℚ, IntervalIntegrable (fun s ↦ max 0 (g s - (q : ℝ))) volume a b :=
    fun g hg_m hg_b q ↦ (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr <|
      (integrableOn_const (C := My + |(q : ℝ)|) (hs := measure_Icc_lt_top.ne)).mono'
        (measurable_const.max (hg_m.sub measurable_const)).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]
          exact max_le (by positivity) ((le_abs_self _).trans
            ((abs_sub _ _).trans (add_le_add (hg_b s hs) le_rfl))))
  have hae_pos : ∀ᵐ t ∂(volume.restrict (Icc a b)), ∀ q : ℚ,
      HasDerivAt (fun r ↦ ∫ s in a..r, max 0 (yHat s - (q : ℝ))) (max 0 (yHat t - (q : ℝ))) t := by
    rw [ae_all_iff]; intro q; rw [ae_restrict_iff' measurableSet_Icc]
    exact ((hpart_int yHat hyHat_meas hyHat_bdd q).ae_hasDerivAt_integral).mono
      fun t ht htmem ↦ ht (uIcc_of_le hab.le ▸ htmem) a left_mem_uIcc
  have hae_neg : ∀ᵐ t ∂(volume.restrict (Icc a b)), ∀ q : ℚ,
      HasDerivAt (fun r ↦ ∫ s in a..r, max 0 (-yHat s - (q : ℝ)))
        (max 0 (-yHat t - (q : ℝ))) t := by
    rw [ae_all_iff]; intro q; rw [ae_restrict_iff' measurableSet_Icc]
    exact ((hpart_int (fun s ↦ -yHat s) hyHat_meas.neg
      (fun s hs ↦ by simpa only [abs_neg] using hyHat_bdd s hs) q).ae_hasDerivAt_integral).mono
      fun t ht htmem ↦ ht (uIcc_of_le hab.le ▸ htmem) a left_mem_uIcc
  have huSeq_diff : ∀ k t₁ t₂, t₁ ∈ Icc a b → t₂ ∈ Icc a b → t₁ ≤ t₂ →
      uSeq (φ k) t₂ - uSeq (φ k) t₁ =
        ∫ s in t₁..t₂, (-κ₁ * satSgn (φ k) (uSeq (φ k) s - yHat s)) := fun k t₁ t₂ ht₁ ht₂ hle ↦ by
    have hs1 : uIcc a t₁ ⊆ uIcc a b := by
      rw [uIcc_of_le ht₁.1, uIcc_of_le hab.le]; exact Icc_subset_Icc_right ht₁.2
    have hs2 : uIcc t₁ t₂ ⊆ uIcc a b := by
      rw [uIcc_of_le hle, uIcc_of_le hab.le]; exact Icc_subset_Icc ht₁.1 ht₂.2
    linarith [intervalIntegral.integral_add_adjacent_intervals
      ((hf_int (φ k)).mono_set hs1) ((hf_int (φ k)).mono_set hs2),
      hu_rep (φ k) t₂ ht₂, hu_rep (φ k) t₁ ht₁]
  refine ⟨uLim, huLim_a, isNonautDiffInclusionSolOn_iff.mpr ⟨v, hv_int, hrep, ?_⟩⟩
  filter_upwards [hae_v, hae_pos, hae_neg, ae_restrict_mem measurableSet_Icc,
    ae_ne_point a a b, ae_ne_point b a b] with t ⟨hd_u, hv_norm⟩ hd_pos hd_neg htmem hta htb
  rw [Real.norm_eq_abs, Real.coe_toNNReal κ₁ hκ₁] at hv_norm
  have hθ : differentiatorSwitch Tu t = 1 :=
    differentiatorSwitch_of_gt (hTua.trans_lt (htmem.1.lt_of_ne' hta))
  dsimp only [scalarDiffField]; rw [hθ]
  rcases hκ₁.eq_or_lt with rfl | hκ_pos
  · exact ⟨scalarSgn (uLim t - yHat t), scalarSgn_mem_setValuedSgn _,
      by rw [abs_nonpos_iff.mp hv_norm]; ring⟩
  · rcases lt_trichotomy (uLim t - yHat t) 0 with hlt | heq | hgt
    · have hunif_neg : TendstoUniformlyOn (fun k s ↦ -uSeq (φ k) s) (fun s ↦ -uLim s)
          atTop (Icc a b) := Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦
        (Metric.tendstoUniformlyOn_iff.mp hunif ε hε).mono fun k hk s hs ↦ by
          simpa only [dist_neg_neg] using hk s hs
      have hf_neg_eq : ∀ k s, -κ₁ * satSgn (φ k) (-uSeq (φ k) s - -yHat s) =
          -(fPost (φ k) s (uSeq (φ k) s)) := fun k s ↦ by
        dsimp only [fPost]
        rw [show -uSeq (φ k) s - -yHat s = -(uSeq (φ k) s - yHat s) by ring, satSgn_neg]; ring
      have hf_neg_int : ∀ k,
          IntervalIntegrable (fun s ↦ -κ₁ * satSgn (φ k) (-uSeq (φ k) s - -yHat s)) volume a b :=
        fun k ↦ ((hf_int (φ k)).neg).congr_ae <| (ae_restrict_iff' measurableSet_uIoc).mpr <|
          Eventually.of_forall fun s _ ↦ (hf_neg_eq k s).symm
      have hneg_vt := slope_eq_neg_kappa_of_gt hκ_pos hφ hunif_neg huLim_lip.continuousOn.neg
        hf_neg_int (fun k t₁ t₂ ht₁ ht₂ hle ↦ by
          simp_rw [hf_neg_eq, intervalIntegral.integral_neg]
          linarith [huSeq_diff k t₁ t₂ ht₁ ht₂ hle])
        (hpart_int (fun s ↦ -yHat s) hyHat_meas.neg
          (fun s hs ↦ by simpa only [abs_neg] using hyHat_bdd s hs))
        htmem (htmem.2.lt_of_ne htb) hd_u.neg hd_neg (by linarith)
      exact ⟨-1, by rw [setValuedSgn_of_neg hlt]; rfl, by linarith⟩
    · refine ⟨-v t / κ₁, ?_, by field_simp [hκ_pos.ne']; ring⟩
      rw [heq, mem_setValuedSgn_iff, abs_zero, zero_mul, abs_div, abs_neg,
        abs_of_pos hκ_pos, div_le_one hκ_pos]
      exact ⟨hv_norm, rfl⟩
    · have hvt := slope_eq_neg_kappa_of_gt hκ_pos hφ hunif huLim_lip.continuousOn
        (fun k ↦ hf_int (φ k)) huSeq_diff (hpart_int yHat hyHat_meas hyHat_bdd)
        htmem (htmem.2.lt_of_ne htb) hd_u hd_pos (sub_pos.mp hgt)
      exact ⟨1, by rw [setValuedSgn_of_pos hgt]; rfl, by linarith⟩

private lemma exists_poststage_scalar_solFrom {L Tu α η κ₁ k₁ : ℝ} {y n : ℝ → ℝ}
    (hL : 0 ≤ L) (hκ₁ : 0 ≤ κ₁) (hTu : 0 < Tu) (hy : LipschitzWith L.toNNReal y)
    (hn_meas : Measurable n) (hη : 0 ≤ η) (hn_bdd : ∀ t ≥ 0, |n t| ≤ η) (uTu : ℝ) :
    ∃ u : ℝ → ℝ, u Tu = uTu ∧
      IsNonautDiffInclusionSolFrom (scalarDiffField Tu α κ₁ k₁ (fun t ↦ y t + n t)) Tu u := by
  classical
  let yHat : ℝ → ℝ := fun t ↦ y t + n t; let F := scalarDiffField Tu α κ₁ k₁ yHat
  have hyHat_meas : Measurable yHat := hy.continuous.measurable.add hn_meas
  have hex_unit : ∀ (m : ℕ) (w₀ : ℝ), ∃ σ : ℝ → ℝ,
      σ (Tu + m) = w₀ ∧ IsNonautDiffInclusionSolOn F (Tu + m) (Tu + (m + 1 : ℕ)) σ :=
    fun m w₀ ↦ by
      let b : ℝ := Tu + (m + 1 : ℕ); let My : ℝ := |y 0| + L * b + η
      have hMy : 0 ≤ My := add_nonneg
        (add_nonneg (abs_nonneg _) (mul_nonneg hL (by dsimp only [b]; positivity))) hη
      have hbdd : ∀ t ∈ Icc (Tu + m) b, |yHat t| ≤ My := fun t ht ↦ by
        have ht0 : 0 ≤ t := by linarith [hTu.le, Nat.cast_nonneg (α := ℝ) m, ht.1]
        have hl := hy.dist_le_mul t 0
        rw [Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg ht0, Real.coe_toNNReal L hL] at hl
        have hyt : |y t| ≤ |y 0| + L * b := by
          linarith [abs_sub_abs_le_abs_sub (y t) (y 0), mul_le_mul_of_nonneg_left ht.2 hL]
        exact (abs_add_le _ _).trans (add_le_add hyt (hn_bdd t ht0))
      exact exists_poststage_scalar_solOn hκ₁ (by linarith [Nat.cast_nonneg (α := ℝ) m])
        (by dsimp only [b]; push_cast; linarith) hyHat_meas hMy hbdd w₀
  let step : ℕ → (ℝ × (ℝ → ℝ)) := Nat.rec (uTu, (hex_unit 0 uTu).choose) fun m p ↦
    let wNext := p.2 (Tu + (m + 1 : ℕ)); (wNext, (hex_unit (m + 1) wNext).choose)
  let σ (m : ℕ) : ℝ → ℝ := (step m).2
  have hσ_sol (m : ℕ) : IsNonautDiffInclusionSolOn F (Tu + m) (Tu + (m + 1 : ℕ)) (σ m) := by
    cases m with
    | zero => exact (hex_unit 0 uTu).choose_spec.2
    | succ m => exact (hex_unit (m + 1) _).choose_spec.2
  have hσ_init : σ 0 Tu = uTu := by
    change (hex_unit 0 uTu).choose Tu = uTu
    simpa only [Nat.cast_zero, add_zero] using (hex_unit 0 uTu).choose_spec.1
  have hσ_match (m : ℕ) : σ (m + 1) (Tu + (m + 1 : ℕ)) = σ m (Tu + (m + 1 : ℕ)) :=
    (hex_unit (m + 1) ((step m).2 (Tu + (m + 1 : ℕ)))).choose_spec.1
  let u : ℝ → ℝ := fun t ↦ if t ≤ Tu then uTu else σ ⌊t - Tu⌋₊ t
  have hu_Tu : u Tu = uTu := ite_eq_left le_rfl
  have hu_nat (m : ℕ) : u (Tu + (m + 1 : ℕ)) = σ (m + 1) (Tu + (m + 1 : ℕ)) := by
    dsimp only [u]; rw [ite_eq_right (not_le_of_gt (by push_cast; linarith)),
      add_sub_cancel_left, Nat.floor_natCast]
  have hu_cell (m : ℕ) {t : ℝ} (ht : t ∈ Icc (Tu + m) (Tu + (m + 1 : ℕ))) : u t = σ m t := by
    rcases eq_or_lt_of_le ht.1 with rfl | hlt1
    · cases m with | zero => simp [u, hσ_init] | succ m => exact hu_nat m
    · have hgt : Tu < t := lt_of_le_of_lt (by linarith [Nat.cast_nonneg (α := ℝ) m]) hlt1
      rcases eq_or_lt_of_le ht.2 with rfl | hlt2
      · rw [hu_nat m, hσ_match m]
      · have hfl : ⌊t - Tu⌋₊ = m := (Nat.floor_eq_iff (sub_nonneg.mpr hgt.le)).mpr
          ⟨by linarith, by push_cast at hlt2; linarith⟩
        dsimp only [u]; rw [ite_eq_right (not_le_of_gt hgt), hfl]
  have hu_N : ∀ N : ℕ, 0 < N → IsNonautDiffInclusionSolOn F Tu (Tu + N) u := fun N hN ↦ by
    induction N with
    | zero => exact absurd hN (lt_irrefl 0)
    | succ N ih => cases N with
      | zero =>
        obtain ⟨v, hv, hrep, hae⟩ := isNonautDiffInclusionSolOn_iff.mp (hσ_sol 0)
        simp only [Nat.cast_zero, add_zero] at hv hrep hae ⊢
        refine isNonautDiffInclusionSolOn_iff.mpr ⟨v, hv, fun t ht ↦ ?_,
          (hae.and (ae_restrict_mem measurableSet_Icc)).mono fun t ⟨_, h2⟩ ↦
            by rwa [hu_cell 0 (by simpa using h2)]⟩
        rw [hu_cell 0 (by simpa using ht), hu_Tu, ← hσ_init]; exact hrep t ht
      | succ N =>
        obtain ⟨v, hv, hrep, hae⟩ := isNonautDiffInclusionSolOn_iff.mp (hσ_sol (N + 1))
        have hnext : IsNonautDiffInclusionSolOn F (Tu + (N + 1 : ℕ)) (Tu + (N + 2 : ℕ)) u :=
          isNonautDiffInclusionSolOn_iff.mpr ⟨v, hv, fun t ht ↦ by
            rw [hu_cell (N + 1) ht,
              hu_cell (N + 1) (left_mem_Icc.mpr (by push_cast; linarith))]; exact hrep t ht,
            (hae.and (ae_restrict_mem measurableSet_Icc)).mono fun t ⟨_, h2⟩ ↦
              by rwa [hu_cell (N + 1) h2]⟩
        simpa only [ite_self] using (ih (Nat.succ_pos N)).concat
          (by linarith [Nat.cast_nonneg (α := ℝ) N]) (by push_cast; linarith) hnext rfl
  have hsol_all : ∀ T > Tu, IsNonautDiffInclusionSolOn F Tu T u := fun T hT ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt (T - Tu)
    exact (hu_N N (Nat.pos_of_ne_zero fun h0 ↦ by subst h0; simp at hN; linarith)).mono
      le_rfl hT.le (by linarith)
  refine ⟨u, hu_Tu, isNonautDiffInclusionSolFrom_iff.mpr ⟨fun t ht ↦ ?_, hsol_all⟩⟩
  exact ((hsol_all (t + 1) (by linarith [mem_Ici.mp ht])).isAbsolutelyContinuousOn.continuousOn
    (by linarith [mem_Ici.mp ht]) t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin
    (mem_nhdsWithin.mpr ⟨Iio (t + 1), isOpen_Iio, by change t < t + 1; linarith,
      fun s ⟨hs1, hs2⟩ ↦ ⟨hs2, hs1.le⟩⟩)

/-- **Global Filippov existence for the first-order (`m = 1`) uniform differentiator.**
For `0 ≤ L`, `0 < k 0`, `L < κ 0`, `0 < α`, `0 < Tu`, any `L`-Lipschitz signal `y`, any
Lebesgue-measurable noise `n` satisfying `|n t| ≤ η` on `[0, ∞)` (`0 ≤ η`), and any initial state
`z₀ : Fin 1 → ℝ`, there exists a global forward Filippov solution `z` from `0` with `z 0 = z₀`. -/
theorem exists_isUniformDifferentiatorSol_one {L Tu α η : ℝ} {κ k : Fin 1 → ℝ}
    {y n : ℝ → ℝ} (hL : 0 ≤ L) (hk : 0 < k 0) (hLκ : L < κ 0) (hα : 0 < α) (hTu : 0 < Tu)
    (hy : LipschitzWith L.toNNReal y) (hn_meas : Measurable n) (hη : 0 ≤ η)
    (hn_bdd : ∀ t ≥ 0, |n t| ≤ η) (z₀ : Fin 1 → ℝ) :
    ∃ z : ℝ → Fin 1 → ℝ, z 0 = z₀ ∧
      IsUniformDifferentiatorSol 1 Tu α κ k (fun t ↦ y t + n t) z := by
  let yHat : ℝ → ℝ := fun t ↦ y t + n t; let F := scalarDiffField Tu α (κ 0) (k 0) yHat
  obtain ⟨u₁, hu₁_0, hu₁_sol⟩ :=
    exists_prestage_scalar_solOn (κ₁ := κ 0) hL hk.le hα hTu hy hn_meas hη hn_bdd (z₀ 0)
  obtain ⟨u₂, hu₂_Tu, hu₂_sol⟩ :=
    exists_poststage_scalar_solFrom (α := α) (k₁ := k 0) hL (hL.trans hLκ.le) hTu hy hn_meas hη
      hn_bdd (u₁ Tu)
  rw [isNonautDiffInclusionSolFrom_iff] at hu₂_sol
  let u : ℝ → ℝ := fun t ↦ if t ≤ Tu then u₁ t else u₂ t
  have hu_le : ∀ t ≤ Tu, u t = u₁ t := fun t ht ↦ ite_eq_left ht
  have hu_ge : ∀ t ≥ Tu, u t = u₂ t := fun t ht ↦
    ht.eq_or_lt.elim (fun h ↦ by simp [u, ← h, hu₂_Tu]) fun h ↦ ite_eq_right (not_le_of_gt h)
  have hu_cont : ContinuousOn u (Ici 0) := by
    have hunion : Ici (0 : ℝ) = Icc 0 Tu ∪ Ici Tu := by
      ext t; simp only [mem_Ici, mem_union, mem_Icc]
      exact ⟨fun ht ↦ (le_total t Tu).imp (fun h ↦ ⟨ht, h⟩) id,
        fun h ↦ h.elim And.left hTu.le.trans⟩
    rw [hunion]; exact ContinuousOn.union_of_isClosed
      ((hu₁_sol.isAbsolutelyContinuousOn.continuousOn hTu.le).congr fun t ht ↦ hu_le t ht.2)
      (hu₂_sol.1.congr fun t ht ↦ hu_ge t ht) isClosed_Icc isClosed_Ici
  have hu_from : IsNonautDiffInclusionSolFrom F 0 u := by
    rw [isNonautDiffInclusionSolFrom_iff]; refine ⟨hu_cont, fun T hT ↦ ?_⟩
    rcases le_or_gt T Tu with hTTu | hTuT
    · obtain ⟨v, hv, hrep, hae⟩ :=
        isNonautDiffInclusionSolOn_iff.mp (hu₁_sol.mono le_rfl hT.le hTTu)
      refine isNonautDiffInclusionSolOn_iff.mpr ⟨v, hv, fun t ht ↦ ?_,
        (hae.and (ae_restrict_mem measurableSet_Icc)).mono fun t ⟨_, h2⟩ ↦
          by rwa [hu_le t (h2.2.trans hTTu)]⟩
      rw [hu_le t (ht.2.trans hTTu), hu_le 0 hTu.le]; exact hrep t ht
    · exact hu₁_sol.concat hTu.le hTuT.le (hu₂_sol.2 T hTuT) hu₂_Tu
  refine ⟨fun t _ ↦ u t, ?_, isUniformDifferentiatorSol_one_of_scalar hu_from⟩
  ext i; obtain rfl : i = 0 := Subsingleton.elim i 0; dsimp only; rw [hu_le 0 hTu.le, hu₁_0]

/-- Noiseless specialization of `ODE.exists_isUniformDifferentiatorSol_one`. -/
theorem exists_isUniformDifferentiatorSol_one_noiseless {L Tu α : ℝ} {κ k : Fin 1 → ℝ}
    {y : ℝ → ℝ} (hL : 0 ≤ L) (hk : 0 < k 0) (hLκ : L < κ 0) (hα : 0 < α) (hTu : 0 < Tu)
    (hy : LipschitzWith L.toNNReal y) (z₀ : Fin 1 → ℝ) :
    ∃ z : ℝ → Fin 1 → ℝ, z 0 = z₀ ∧ IsUniformDifferentiatorSol 1 Tu α κ k y z := by
  have hex := exists_isUniformDifferentiatorSol_one (κ := κ) (k := k) hL hk hLκ hα hTu hy
    (n := fun _ ↦ 0) measurable_const le_rfl (fun _ _ ↦ by simp) z₀
  simpa only [add_zero] using hex

end Existence

/-! ## 4. Uniform Noisy Accuracy and Noiseless Fixed-Time Convergence -/

section Accuracy

private lemma error_ac_and_deadzone_deriv {L Tu α η : ℝ} {κ k : Fin 1 → ℝ}
    {y n : ℝ → ℝ} {z : ℝ → Fin 1 → ℝ} (hη : 0 ≤ η) (hy : LipschitzWith L.toNNReal y)
    (hz : IsUniformDifferentiatorSol 1 Tu α κ k (fun t ↦ y t + n t) z) :
    let e : ℝ → ℝ := fun t ↦ z t 0 - y t; let w : ℝ → ℝ := fun t ↦ deadzoneQuad η (e t)
    ContinuousOn e (Ici 0) ∧ (∀ T ≥ 0, IsAbsolutelyContinuousOn w 0 T) ∧
      ∀ T > 0, ∀ᵐ t ∂(volume.restrict (Icc 0 T)), HasDerivAt w (deriv w t) t ∧
        ∃ s ∈ setValuedSgn (e t - n t),
          deriv w t = scalarSgn (e t) * deadzoneExcess η (e t) *
            ((-κ 0 * differentiatorSwitch Tu t * s -
              k 0 * (1 - differentiatorSwitch Tu t) * signedRpow (1 + α) (e t - n t)) -
              deriv y t) := by
  intro e w
  obtain ⟨hu_cont, hu_ac, hu_ae⟩ := scalar_ac_and_ae_deriv_of_isUniformDifferentiatorSol_one hz
  have hy_ac : ∀ T ≥ 0, IsAbsolutelyContinuousOn y 0 T := fun T hT ↦
    isAbsolutelyContinuousOn_of_absolutelyContinuousOnInterval hT
      (hy.lipschitzOnWith.absolutelyContinuousOnInterval)
  have hw_ac : ∀ T ≥ 0, IsAbsolutelyContinuousOn w 0 T := fun T hT ↦
    isAbsolutelyContinuousOn_deadzoneQuad hη hT
      (isAbsolutelyContinuousOn_sub (hu_ac T hT) (hy_ac T hT))
  refine ⟨hu_cont.sub hy.continuous.continuousOn, hw_ac, fun T hT ↦ ?_⟩
  filter_upwards [hu_ae T hT, (hy_ac T hT.le).ae_hasDerivAt_deriv hT.le]
    with t ⟨hdu, s, hs_mem, hdu_eq⟩ hdy
  have he_sub : z t 0 - (y t + n t) = e t - n t := by dsimp only [e]; ring
  rw [he_sub] at hs_mem hdu_eq
  have hdw : HasDerivAt w
      (scalarSgn (e t) * deadzoneExcess η (e t) * (deriv (fun r ↦ z r 0) t - deriv y t)) t :=
    HasDerivAt.comp (h₂ := deadzoneQuad η) (h := e) t (hasDerivAt_deadzoneQuad hη (e t))
      (hdu.sub hdy)
  exact ⟨hdw.deriv ▸ hdw, s, hs_mem, by rw [hdw.deriv, hdu_eq]⟩

private lemma deadzoneExcess_le_orderOnePreStageRadius {L Tu α η : ℝ} {κ k : Fin 1 → ℝ}
    {y n : ℝ → ℝ} {z : ℝ → Fin 1 → ℝ} (hL : 0 ≤ L) (hk : 0 < k 0) (hα : 0 < α) (hTu : 0 < Tu)
    (hy : LipschitzWith L.toNNReal y) (hη : 0 ≤ η) (hn_bdd : ∀ t ≥ 0, |n t| ≤ η)
    (hz : IsUniformDifferentiatorSol 1 Tu α κ k (fun t ↦ y t + n t) z) :
    deadzoneExcess η (z Tu 0 - y Tu) ≤ orderOnePreStageRadius L (k 0) α Tu := by
  obtain ⟨he_cont, hw_ac, hw_ae⟩ := error_ac_and_deadzone_deriv hη hy hz
  let e : ℝ → ℝ := fun t ↦ z t 0 - y t; let w : ℝ → ℝ := fun t ↦ deadzoneQuad η (e t)
  set r₀ : ℝ := (2 * L / k 0) ^ (1 / (1 + α))
  have hr₀_nn : 0 ≤ r₀ := Real.rpow_nonneg (div_nonneg (by positivity) hk.le) _
  have hL_le_of_gt : ∀ x : ℝ, r₀ < x → L ≤ (1 / 2) * k 0 * x ^ (1 + α) := fun x hx ↦ by
    rcases hL.eq_or_lt with rfl | _
    · exact mul_nonneg (by positivity) (Real.rpow_nonneg (hr₀_nn.trans hx.le) _)
    · have hr₀_pow : r₀ ^ (1 + α) = 2 * L / k 0 := by
        dsimp only [r₀]; rw [← Real.rpow_mul (div_nonneg (by positivity) hk.le),
          one_div_mul_cancel (by linarith : (1 + α) ≠ 0), Real.rpow_one]
      linarith [(div_lt_iff₀ hk).mp
        (hr₀_pow ▸ Real.rpow_lt_rpow hr₀_nn hx (by linarith : 0 < 1 + α))]
  have hw_pre_d : ∀ᵐ t ∂(volume.restrict (Icc 0 Tu)), r₀ < deadzoneExcess η (e t) →
      HasDerivAt w (deriv w t) t ∧
        deriv w t ≤ -(1 / 2) * k 0 * (deadzoneExcess η (e t)) ^ (2 + α) := by
    filter_upwards [hw_ae Tu hTu, ae_restrict_mem measurableSet_Icc, ae_ne_point Tu 0 Tu]
      with t ⟨hdw, s, hs_mem, hdw_eq⟩ htmem hne hgt
    refine ⟨hdw, ?_⟩
    have hp_pos : 0 < deadzoneExcess η (e t) := hr₀_nn.trans_lt hgt
    obtain ⟨_, hsr_ge⟩ := noise_deadzone_sign_bounds (hn_bdd t htmem.1) hα hp_pos
    rw [differentiatorSwitch_of_lt (htmem.2.lt_of_ne hne)] at hdw_eq
    have hy_d : -scalarSgn (e t) * deriv y t ≤ L := (le_abs_self _).trans <| by
      rw [abs_mul, abs_neg]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_scalarSgn_le_one _)).trans
        (abs_deriv_le_of_lipschitzWith_real hL hy t)
    have hL_half := hL_le_of_gt (deadzoneExcess η (e t)) hgt
    have hp_pow : deadzoneExcess η (e t) * (deadzoneExcess η (e t)) ^ (1 + α) =
        (deadzoneExcess η (e t)) ^ (2 + α) := by
      rw [← Real.rpow_one_add' hp_pos.le (by linarith)]; congr 1; ring
    rw [hdw_eq, show scalarSgn (e t) * deadzoneExcess η (e t) *
        ((-κ 0 * 0 * s - k 0 * (1 - 0) * signedRpow (1 + α) (e t - n t)) - deriv y t) =
        deadzoneExcess η (e t) * (-k 0 * (scalarSgn (e t) * signedRpow (1 + α) (e t - n t)) +
          (-scalarSgn (e t) * deriv y t)) by ring]
    have h1 : deadzoneExcess η (e t) * (-k 0 * (scalarSgn (e t) * signedRpow (1 + α) (e t - n t)) +
        (-scalarSgn (e t) * deriv y t)) ≤
        deadzoneExcess η (e t) * (-(1 / 2) * k 0 * (deadzoneExcess η (e t)) ^ (1 + α)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hp_pos.le
    exact h1.trans_eq (by rw [mul_left_comm, ← mul_assoc, mul_assoc (-(1 / 2) * k 0), hp_pow])
  by_contra hlt_R; push Not at hlt_R
  have hgt_r₀ : r₀ < deadzoneExcess η (e Tu) :=
    (le_max_left _ ((α * k 0 * Tu / 2) ^ (-1 / α))).trans_lt hlt_R
  by_cases hex_sub : ∃ t ∈ Icc 0 Tu, deadzoneExcess η (e t) ≤ r₀
  · let S : Set ℝ := Icc 0 Tu ∩ {t | deadzoneExcess η (e t) ≤ r₀}
    obtain ⟨t₀, ht₀_Icc, ht₀_le⟩ := hex_sub
    have hS_bdd : BddAbove S := ⟨Tu, fun _ ht ↦ ht.1.2⟩
    have hψ_cont : ContinuousOn (fun t ↦ deadzoneExcess η (e t)) (Icc 0 Tu) :=
      (continuous_const.max ((continuous_abs.comp continuous_id).sub
        continuous_const)).comp_continuousOn (he_cont.mono Icc_subset_Ici_self)
    set t₁ : ℝ := sSup S
    have ht₁_mem : t₁ ∈ S :=
      (hψ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).csSup_mem
        ⟨t₀, ht₀_Icc, ht₀_le⟩ hS_bdd
    have ht₁_lt : t₁ < Tu := lt_of_le_of_ne ht₁_mem.1.2 fun hEq ↦
      not_lt_of_ge ht₁_mem.2 (hEq ▸ hgt_r₀)
    have hw_sub_d : ∀ᵐ t ∂(volume.restrict (Icc t₁ Tu)), deriv w t ≤ 0 := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left ht₁_mem.1.1)
          hw_pre_d,
        ae_restrict_mem measurableSet_Icc, ae_ne_point t₁ t₁ Tu] with t htd htmem hne
      have hp_gt : r₀ < deadzoneExcess η (e t) := by
        by_contra hle; push Not at hle
        exact not_le_of_gt (htmem.1.lt_of_ne' hne)
          (le_csSup hS_bdd ⟨⟨ht₁_mem.1.1.trans htmem.1, htmem.2⟩, hle⟩)
      exact (htd hp_gt).2.trans (mul_nonpos_of_nonpos_of_nonneg (by linarith)
        (Real.rpow_nonneg (hr₀_nn.trans_lt hp_gt).le _))
    have hw_le := antitone_of_isAbsolutelyContinuousOn_ae_deriv_nonpos ht₁_lt.le
      ((hw_ac Tu hTu.le).mono ht₁_mem.1.1 ht₁_lt.le le_rfl) hw_sub_d
    have hsq_le : (deadzoneExcess η (e Tu)) ^ 2 ≤ r₀ ^ 2 :=
      (by dsimp only [w, deadzoneQuad] at hw_le; linarith :
        (deadzoneExcess η (e Tu)) ^ 2 ≤ (deadzoneExcess η (e t₁)) ^ 2).trans
        (pow_le_pow_left₀ (deadzoneExcess_nonneg _ _) ht₁_mem.2 2)
    nlinarith [hr₀_nn, hgt_r₀]
  · push Not at hex_sub
    have hw_pos : ∀ t ∈ Icc 0 Tu, 0 < 2 * w t := fun t ht ↦ by
      have hp_pos : 0 < deadzoneExcess η (e t) := hr₀_nn.trans_lt (hex_sub t ht)
      dsimp only [w, deadzoneQuad]; positivity
    let ψ : ℝ → ℝ := fun y ↦ (2 * y) ^ (-α / 2)
    have hΦ_ac : AbsolutelyContinuousOnInterval (fun t ↦ ψ (w t)) 0 Tu :=
      ((hw_ac Tu hTu.le).absolutelyContinuousOnInterval hTu.le).comp_of_contDiffAt (φ := ψ)
        fun y ⟨s, hs, hEq⟩ ↦ ((Real.contDiffAt_rpow_const_of_ne (by
          change 2 * y ≠ 0; rw [← hEq]; exact (hw_pos s (uIcc_of_le hTu.le ▸ hs)).ne')).comp y
          (contDiffAt_const.mul contDiffAt_id)).of_le le_top
    have hΦ_d : ∀ᵐ t ∂(volume.restrict (Icc 0 Tu)),
        α * k 0 / 2 ≤ deriv (fun s ↦ ψ (w s)) t := by
      filter_upwards [hw_pre_d, ae_restrict_mem measurableSet_Icc] with t htd htmem
      obtain ⟨hdw, hdw_le⟩ := htd (hex_sub t htmem)
      set p : ℝ := deadzoneExcess η (e t)
      have hp_pos : 0 < p := hr₀_nn.trans_lt (hex_sub t htmem)
      have h2w_eq : 2 * w t = p ^ 2 := by dsimp only [w, deadzoneQuad, p]; ring
      have h2w_pos : 0 < 2 * w t := hw_pos t htmem
      have hd_comp : HasDerivAt (fun s ↦ ψ (w s))
          ((-α / 2) * (2 * w t) ^ (-α / 2 - 1) * (2 * deriv w t)) t :=
        (HasDerivAt.comp (h₂ := fun y : ℝ ↦ y ^ (-α / 2)) (h := fun s ↦ 2 * w s) t
          (Real.hasDerivAt_rpow_const (p := -α / 2) (Or.inl h2w_pos.ne'))
          (hdw.const_mul 2)).congr_deriv (by ring)
      rw [hd_comp.deriv]
      have hpow_simp : (2 * w t) ^ (-α / 2 - 1) = p ^ (-α - 2) := by
        rw [h2w_eq, ← Real.rpow_natCast p 2, ← Real.rpow_mul hp_pos.le]; congr 1; push_cast; ring
      have hcoeff_neg : (-α / 2) * (2 * w t) ^ (-α / 2 - 1) * 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg h2w_pos.le _)) two_pos.le
      have hmid : α * k 0 / 2 =
          (-α / 2) * (2 * w t) ^ (-α / 2 - 1) * (2 * (-(1 / 2) * k 0 * p ^ (2 + α))) := by
        rw [hpow_simp, show (-α / 2) * p ^ (-α - 2) * (2 * (-(1 / 2) * k 0 * p ^ (2 + α))) =
          (α * k 0 / 2) * (p ^ (-α - 2) * p ^ (2 + α)) by ring,
          ← Real.rpow_add hp_pos, show -α - 2 + (2 + α) = 0 by ring, Real.rpow_zero, mul_one]
      linarith [mul_le_mul_of_nonpos_left hdw_le hcoeff_neg]
    have hint_ge : α * k 0 * Tu / 2 ≤ ψ (w Tu) - ψ (w 0) := by
      rw [← hΦ_ac.integral_deriv_eq_sub]
      exact (by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring :
        α * k 0 * Tu / 2 = ∫ _t in 0..Tu, (α * k 0 / 2)).trans_le
        (intervalIntegral.integral_mono_ae_restrict hTu.le intervalIntegrable_const
          hΦ_ac.intervalIntegrable_deriv hΦ_d)
    have hψ0_pos : 0 < ψ (w 0) := Real.rpow_pos_of_pos (hw_pos 0 ⟨le_rfl, hTu.le⟩) _
    set pTu : ℝ := deadzoneExcess η (e Tu); have hpTu_pos : 0 < pTu := hr₀_nn.trans_lt hgt_r₀
    have hψTu_eq : ψ (w Tu) = (pTu ^ α)⁻¹ := by
      dsimp only [ψ, w, deadzoneQuad, pTu]
      rw [show 2 * (1 / 2 * (deadzoneExcess η (e Tu)) ^ 2) = pTu ^ 2 by dsimp only [pTu]; ring,
        ← Real.rpow_natCast pTu 2, ← Real.rpow_mul hpTu_pos.le,
        show ((2 : ℕ) : ℝ) * (-α / 2) = -α by push_cast; ring, Real.rpow_neg hpTu_pos.le]
    have hhi_lt : (pTu ^ α)⁻¹ < (α * k 0 * Tu / 2) := by
      have hpow_lt := Real.rpow_lt_rpow (Real.rpow_nonneg (by positivity) _)
        ((le_max_right _ _).trans_lt hlt_R) hα
      rw [← Real.rpow_mul (by positivity),
        show (-1 / α) * α = -1 by field_simp [hα.ne'], Real.rpow_neg_one] at hpow_lt
      simpa only [inv_inv] using
        (inv_lt_inv₀ (Real.rpow_pos_of_pos hpTu_pos α) (by positivity)).mpr hpow_lt
    linarith

/-- **Pre-stage compression bound at switching time `Tu` (`m = 1`).**
Every global forward Filippov solution `z` satisfies
`|z Tu 0 - y Tu| ≤ η + orderOnePreStageRadius L (k 0) α Tu`. -/
theorem abs_sub_le_add_orderOnePreStageRadius_at_switch {L Tu α η : ℝ} {κ k : Fin 1 → ℝ}
    {y n : ℝ → ℝ} {z : ℝ → Fin 1 → ℝ} (hL : 0 ≤ L) (hk : 0 < k 0) (hα : 0 < α) (hTu : 0 < Tu)
    (hy : LipschitzWith L.toNNReal y) (hη : 0 ≤ η) (hn_bdd : ∀ t ≥ 0, |n t| ≤ η)
    (hz : IsUniformDifferentiatorSol 1 Tu α κ k (fun t ↦ y t + n t) z) :
    |z Tu 0 - y Tu| ≤ η + orderOnePreStageRadius L (k 0) α Tu :=
  abs_le_add_of_deadzoneExcess_le
    (deadzoneExcess_le_orderOnePreStageRadius hL hk hα hTu hy hη hn_bdd hz)

/-- **Uniform noisy $\eta$-accuracy for the first-order (`m = 1`) uniform differentiator.**
For `0 ≤ L`, `0 < k 0`, `L < κ 0`, `0 < α`, `0 < Tu`, any `L`-Lipschitz signal `y`, any noise `n`
satisfying `|n t| ≤ η` on `[0, ∞)` (`0 ≤ η`), and any global forward Filippov solution `z`, one has
`|z t 0 - y t| ≤ η` for all `t ≥ orderOneSettlingTime L (k 0) (κ 0) α Tu`. -/
theorem abs_sub_le_of_isUniformDifferentiatorSol_one {L Tu α η : ℝ} {κ k : Fin 1 → ℝ}
    {y n : ℝ → ℝ} {z : ℝ → Fin 1 → ℝ} (hL : 0 ≤ L) (hk : 0 < k 0) (hLκ : L < κ 0)
    (hα : 0 < α) (hTu : 0 < Tu) (hy : LipschitzWith L.toNNReal y) (hη : 0 ≤ η)
    (hn_bdd : ∀ t ≥ 0, |n t| ≤ η)
    (hz : IsUniformDifferentiatorSol 1 Tu α κ k (fun t ↦ y t + n t) z) :
    ∀ t ≥ orderOneSettlingTime L (k 0) (κ 0) α Tu, |z t 0 - y t| ≤ η := by
  obtain ⟨_, hw_ac, hw_ae⟩ := error_ac_and_deadzone_deriv hη hy hz
  let e : ℝ → ℝ := fun t ↦ z t 0 - y t; let w : ℝ → ℝ := fun t ↦ deadzoneQuad η (e t)
  have hpre := deadzoneExcess_le_orderOnePreStageRadius hL hk hα hTu hy hη hn_bdd hz
  have hw_post_d : ∀ T > Tu, ∀ᵐ t ∂(volume.restrict (Icc Tu T)),
      HasDerivAt w (deriv w t) t ∧ deriv w t ≤ -(κ 0 - L) * deadzoneExcess η (e t) := fun T hT ↦ by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left hTu.le)
        (hw_ae T (hTu.trans hT)),
      ae_restrict_mem measurableSet_Icc, ae_ne_point Tu Tu T]
      with t ⟨hdw, s, hs_mem, hdw_eq⟩ htmem hne
    refine ⟨hdw, ?_⟩
    rw [differentiatorSwitch_of_gt (htmem.1.lt_of_ne' hne)] at hdw_eq
    by_cases hp0 : deadzoneExcess η (e t) = 0
    · rw [hdw_eq, hp0]; ring_nf; exact le_rfl
    · have hp_pos := lt_of_le_of_ne (deadzoneExcess_nonneg η (e t)) (Ne.symm hp0)
      obtain ⟨hs_one, _⟩ := noise_deadzone_sign_bounds (hn_bdd t (hTu.le.trans htmem.1)) hα hp_pos
      have hy_d : -scalarSgn (e t) * deriv y t ≤ L := (le_abs_self _).trans <| by
        rw [abs_mul, abs_neg]
        exact (mul_le_of_le_one_left (abs_nonneg _) (abs_scalarSgn_le_one _)).trans
          (abs_deriv_le_of_lipschitzWith_real hL hy t)
      rw [hdw_eq, show scalarSgn (e t) * deadzoneExcess η (e t) *
          ((-κ 0 * 1 * s - k 0 * (1 - 1) * signedRpow (1 + α) (e t - n t)) - deriv y t) =
          deadzoneExcess η (e t) * (-κ 0 * (scalarSgn (e t) * s) +
            (-scalarSgn (e t) * deriv y t)) by ring, hs_one s hs_mem]
      nlinarith
  have hw_anti : AntitoneOn w (Ici Tu) := fun t₁ ht₁ t₂ _ hle ↦
    hle.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun hlt ↦
      antitone_of_isAbsolutelyContinuousOn_ae_deriv_nonpos hle
        ((hw_ac t₂ (hTu.trans (ht₁.trans_lt hlt)).le).mono (hTu.le.trans ht₁) hle le_rfl) <|
        (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left ht₁)
          (hw_post_d t₂ (ht₁.trans_lt hlt))).mono fun t ht ↦
          ht.2.trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (deadzoneExcess_nonneg _ _))
  set Tstar : ℝ := orderOneSettlingTime L (k 0) (κ 0) α Tu
  have hTu_lt_Tstar : Tu < Tstar := lt_orderOneSettlingTime hk hLκ hα hTu
  have hw_Tstar : w Tstar = 0 := by
    by_contra hne
    have hw_pos_Tstar : 0 < w Tstar := lt_of_le_of_ne (deadzoneQuad_nonneg _ _) (Ne.symm hne)
    have h2w_pos : ∀ t ∈ Icc Tu Tstar, 0 < 2 * w t := fun t ht ↦ by
      have hge := hw_anti (mem_Ici.mpr ht.1) (mem_Ici.mpr hTu_lt_Tstar.le) ht.2; linarith
    let χ : ℝ → ℝ := fun y ↦ Real.sqrt (2 * y)
    have hχ_ac : AbsolutelyContinuousOnInterval (fun t ↦ χ (w t)) Tu Tstar :=
      (((hw_ac Tstar (hTu.trans hTu_lt_Tstar).le).mono hTu.le hTu_lt_Tstar.le
        le_rfl).absolutelyContinuousOnInterval hTu_lt_Tstar.le).comp_of_contDiffAt (φ := χ)
        fun y ⟨s, hs, hEq⟩ ↦ ((Real.contDiffAt_sqrt (by
          change 2 * y ≠ 0; rw [← hEq]
          exact (h2w_pos s (uIcc_of_le hTu_lt_Tstar.le ▸ hs)).ne')).comp y
          (contDiffAt_const.mul contDiffAt_id)).of_le le_top
    have hχ_d : ∀ᵐ t ∂(volume.restrict (Icc Tu Tstar)),
        deriv (fun s ↦ χ (w s)) t ≤ -(κ 0 - L) := by
      filter_upwards [hw_post_d Tstar hTu_lt_Tstar, ae_restrict_mem measurableSet_Icc]
        with t ⟨hdw, hdw_le⟩ htmem
      have hsq_eq : Real.sqrt (2 * w t) = deadzoneExcess η (e t) := by
        rw [show 2 * w t = (deadzoneExcess η (e t)) ^ 2 by dsimp only [w, deadzoneQuad]; ring,
          Real.sqrt_sq (deadzoneExcess_nonneg _ _)]
      have hd_comp : HasDerivAt (fun s ↦ χ (w s))
          ((2 * deriv w t) / (2 * Real.sqrt (2 * w t))) t :=
        ((Real.hasDerivAt_sqrt (h2w_pos t htmem).ne').comp t (hdw.const_mul 2)).congr_deriv
          (by ring)
      rw [hd_comp.deriv, hsq_eq]
      have hp_pos : 0 < deadzoneExcess η (e t) := hsq_eq ▸ Real.sqrt_pos.mpr (h2w_pos t htmem)
      rw [show (2 * deriv w t) / (2 * deadzoneExcess η (e t)) =
          deriv w t / deadzoneExcess η (e t) by field_simp [hp_pos.ne']]
      exact (div_le_div_of_nonneg_right hdw_le hp_pos.le).trans_eq
        (mul_div_cancel_right₀ _ hp_pos.ne')
    have hint_le : χ (w Tstar) - χ (w Tu) ≤ -(κ 0 - L) * (Tstar - Tu) := by
      rw [← hχ_ac.integral_deriv_eq_sub]
      exact (intervalIntegral.integral_mono_ae_restrict hTu_lt_Tstar.le
        hχ_ac.intervalIntegrable_deriv intervalIntegrable_const hχ_d).trans_eq
        (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring)
    have hχ_Tu : χ (w Tu) = deadzoneExcess η (e Tu) := by
      dsimp only [χ, w, deadzoneQuad]
      rw [show 2 * (1 / 2 * (deadzoneExcess η (e Tu)) ^ 2) = (deadzoneExcess η (e Tu)) ^ 2 by ring,
        Real.sqrt_sq (deadzoneExcess_nonneg _ _)]
    have hprod_eq : (κ 0 - L) * (Tstar - Tu) = orderOnePreStageRadius L (k 0) α Tu + 1 := by
      dsimp only [Tstar]; rw [orderOneSettlingTime_def, add_sub_cancel_left]
      exact mul_div_cancel₀ _ (sub_pos.mpr hLκ).ne'
    linarith [Real.sqrt_pos.mpr (by linarith : 0 < 2 * w Tstar)]
  intro t ht
  have hwt0 : w t = 0 := le_antisymm
    ((hw_anti (mem_Ici.mpr hTu_lt_Tstar.le)
      (mem_Ici.mpr (hTu_lt_Tstar.le.trans ht)) ht).trans_eq hw_Tstar) (deadzoneQuad_nonneg _ _)
  have hex0 : deadzoneExcess η (e t) = 0 := sq_eq_zero_iff.mp
    (le_antisymm (by dsimp only [w, deadzoneQuad] at hwt0; linarith) (sq_nonneg _))
  exact (abs_le_add_of_deadzoneExcess_le hex0.le).trans_eq (add_zero η)

/-- **Noiseless exact fixed-time convergence for the first-order (`m = 1`) uniform differentiator.**
When `n = 0`, every global forward Filippov solution `z` satisfies exact equality `z t 0 = y t`
for all `t ≥ orderOneSettlingTime L (k 0) (κ 0) α Tu`. -/
theorem eq_of_isUniformDifferentiatorSol_one_noiseless {L Tu α : ℝ} {κ k : Fin 1 → ℝ}
    {y : ℝ → ℝ} {z : ℝ → Fin 1 → ℝ} (hL : 0 ≤ L) (hk : 0 < k 0) (hLκ : L < κ 0)
    (hα : 0 < α) (hTu : 0 < Tu) (hy : LipschitzWith L.toNNReal y)
    (hz : IsUniformDifferentiatorSol 1 Tu α κ k y z) :
    ∀ t ≥ orderOneSettlingTime L (k 0) (κ 0) α Tu, z t 0 = y t := by
  have hz0 : IsUniformDifferentiatorSol 1 Tu α κ k (fun t ↦ y t + 0) z := by
    simpa only [add_zero] using hz
  intro t ht
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (abs_sub_le_of_isUniformDifferentiatorSol_one hL hk hLκ
    hα hTu hy le_rfl (fun _ _ ↦ by simp) hz0 t ht))

end Accuracy

/-! ## 5. First-Order Gain-Sharpness Counterexamples -/

section Sharpness

/-- **Linear error upper bound against `y(t) = L * t` on `[Tu, ∞)`:** for `0 ≤ κ 0` and `0 ≤ Tu`,
every global forward Filippov solution `z` satisfies
`z t 0 - L * t ≤ (z Tu 0 - L * Tu) - (L - κ 0) * (t - Tu)` for all `t ≥ Tu`. -/
theorem error_le_of_lt_lipschitz_one {L Tu α : ℝ} {κ k : Fin 1 → ℝ} {z : ℝ → Fin 1 → ℝ}
    (hκ : 0 ≤ κ 0) (hTu : 0 ≤ Tu)
    (hz : IsUniformDifferentiatorSol 1 Tu α κ k (fun t ↦ L * t) z) :
    ∀ t ≥ Tu, z t 0 - L * t ≤ (z Tu 0 - L * Tu) - (L - κ 0) * (t - Tu) := by
  obtain ⟨_, hu_ac, hu_ae⟩ := scalar_ac_and_ae_deriv_of_isUniformDifferentiatorSol_one hz
  intro t ht
  rcases ht.eq_or_lt with rfl | hlt
  · ring_nf; exact le_rfl
  · have h0t : 0 < t := lt_of_le_of_lt hTu hlt
    let lin : ℝ → ℝ := fun s ↦ -L * s + (L - κ 0) * (s - Tu)
    let g : ℝ → ℝ := fun s ↦ z s 0 + lin s
    have hlin_lip : LipschitzWith (|L| + |L - κ 0|).toNNReal lin :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [Real.dist_eq, Real.dist_eq,
          Real.coe_toNNReal _ (add_nonneg (abs_nonneg _) (abs_nonneg _))]
        dsimp only [lin]
        rw [show -L * x + (L - κ 0) * (x - Tu) - (-L * y + (L - κ 0) * (y - Tu)) =
          (-L) * (x - y) + (L - κ 0) * (x - y) by ring]
        exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_neg]; exact le_of_eq (by ring))
    have hlin_ac : IsAbsolutelyContinuousOn lin Tu t :=
      isAbsolutelyContinuousOn_of_absolutelyContinuousOnInterval hlt.le
        (hlin_lip.lipschitzOnWith.absolutelyContinuousOnInterval)
    have hg_ac : IsAbsolutelyContinuousOn g Tu t :=
      isAbsolutelyContinuousOn_add ((hu_ac t h0t.le).mono hTu hlt.le le_rfl) hlin_ac
    have hg_d : ∀ᵐ s ∂(volume.restrict (Icc Tu t)), deriv g s ≤ 0 := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left hTu) (hu_ae t h0t),
        ae_restrict_mem measurableSet_Icc, ae_ne_point Tu Tu t] with s hds hsmem hne
      obtain ⟨hdu, sgn, hs_mem, hdu_eq⟩ := hds
      have hd_lin : HasDerivAt lin (-L + (L - κ 0)) s :=
        (((hasDerivAt_id s).const_mul (-L)).add
          (((hasDerivAt_id s).sub_const Tu).const_mul (L - κ 0))).congr_deriv (by ring)
      have hdg : HasDerivAt g (deriv (fun r ↦ z r 0) s + (-L + (L - κ 0))) s :=
        HasDerivAt.add hdu hd_lin
      rw [hdg.deriv, hdu_eq, differentiatorSwitch_of_gt (hsmem.1.lt_of_ne' hne)]
      have hs_ge : -1 ≤ sgn := (abs_le.mp (mem_setValuedSgn_iff.mp hs_mem).1).1; nlinarith
    have hgb := antitone_of_isAbsolutelyContinuousOn_ae_deriv_nonpos hlt.le hg_ac hg_d
    dsimp only [g, lin] at hgb; linarith

/-- **Divergence to `-∞` when sliding gain is below the Lipschitz constant (`0 ≤ κ 0 < L`):**
against the ramp `y(t) = L * t`, every global forward Filippov solution `z` satisfies
`Tendsto (fun t ↦ z t 0 - L * t) atTop atBot`. -/
theorem tendsto_atBot_error_of_lt_lipschitz_one {L Tu α : ℝ} {κ k : Fin 1 → ℝ}
    {z : ℝ → Fin 1 → ℝ} (hκ : 0 ≤ κ 0) (hκL : κ 0 < L) (hTu : 0 ≤ Tu)
    (hz : IsUniformDifferentiatorSol 1 Tu α κ k (fun t ↦ L * t) z) :
    Tendsto (fun t ↦ z t 0 - L * t) atTop atBot := by
  have hlin := error_le_of_lt_lipschitz_one hκ hTu hz; have hslope : 0 < L - κ 0 := sub_pos.mpr hκL
  have htend_rhs : Tendsto (fun t ↦ (z Tu 0 - L * Tu) - (L - κ 0) * (t - Tu)) atTop atBot :=
    tendsto_atBot.mpr fun B ↦ eventually_atTop.mpr ⟨Tu + (z Tu 0 - L * Tu - B) / (L - κ 0),
      fun t ht ↦ by
        have hmul := (mul_div_cancel₀ _ hslope.ne').symm.trans_le
          (mul_le_mul_of_nonneg_left (by linarith : (z Tu 0 - L * Tu - B) / (L - κ 0) ≤ t - Tu)
            hslope.le)
        linarith⟩
  exact tendsto_atBot_mono' atTop (eventually_ge_atTop Tu |>.mono hlin) htend_rhs

/-- **No finite-time convergence when `0 ≤ κ 0 < L`:** no `T₁` exists such that `z t 0 = L * t`
for all `t ≥ T₁`. -/
theorem not_exists_settling_of_lt_lipschitz_one {L Tu α : ℝ} {κ k : Fin 1 → ℝ}
    {z : ℝ → Fin 1 → ℝ} (hκ : 0 ≤ κ 0) (hκL : κ 0 < L) (hTu : 0 ≤ Tu)
    (hz : IsUniformDifferentiatorSol 1 Tu α κ k (fun t ↦ L * t) z) :
    ¬ ∃ T₁ : ℝ, ∀ t ≥ T₁, z t 0 = L * t := by
  rintro ⟨T₁, hT₁⟩
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp
    ((tendsto_atBot_error_of_lt_lipschitz_one hκ hκL hTu hz).eventually_lt_atBot (-1))
  have heq : z (max T₁ T₂) 0 - L * (max T₁ T₂) = 0 := sub_eq_zero.mpr (hT₁ _ (le_max_left T₁ T₂))
  linarith [hT₂ _ (le_max_right T₁ T₂)]

/-- Explicit global trajectory `t ↦ fun _ ↦ scalarSgn z₀ * max 0 (|z₀| - κ₁ * max 0 (t - Tu))`
for the zero pre-stage gain (`k = 0`) differentiator against `y = 0`. -/
noncomputable def zeroPreStageTrajectory (Tu κ₁ z₀ t : ℝ) : Fin 1 → ℝ :=
  fun _ ↦ scalarSgn z₀ * max 0 (|z₀| - κ₁ * max 0 (t - Tu))

theorem zeroPreStageTrajectory_def (Tu κ₁ z₀ t : ℝ) : zeroPreStageTrajectory Tu κ₁ z₀ t =
    fun _ ↦ scalarSgn z₀ * max 0 (|z₀| - κ₁ * max 0 (t - Tu)) := rfl

@[simp, grind =]
theorem zeroPreStageTrajectory_apply (Tu κ₁ z₀ t : ℝ) (i : Fin 1) :
    zeroPreStageTrajectory Tu κ₁ z₀ t i = scalarSgn z₀ * max 0 (|z₀| - κ₁ * max 0 (t - Tu)) := rfl

/-- Initial value of `ODE.zeroPreStageTrajectory` at `t = 0` when `0 ≤ Tu`. -/
theorem zeroPreStageTrajectory_zero {Tu : ℝ} (hTu : 0 ≤ Tu) (κ₁ z₀ : ℝ) :
    zeroPreStageTrajectory Tu κ₁ z₀ 0 0 = z₀ := by
  rw [zeroPreStageTrajectory_apply, zero_sub, max_eq_left (neg_nonpos.mpr hTu), mul_zero,
    sub_zero, max_eq_right (abs_nonneg z₀), scalarSgn_mul_abs_eq]

/-- `ODE.zeroPreStageTrajectory Tu (κ 0) z₀` is a global forward Filippov solution of the
`m = 1` uniform differentiator with `k = 0` and `y = 0` (`0 ≤ κ 0`). -/
theorem isUniformDifferentiatorSol_zeroPreStageTrajectory {Tu α : ℝ} {κ : Fin 1 → ℝ}
    (hκ : 0 ≤ κ 0) (z₀ : ℝ) :
    IsUniformDifferentiatorSol 1 Tu α κ 0 (fun _ ↦ 0) (zeroPreStageTrajectory Tu (κ 0) z₀) := by
  let ψ : ℝ → ℝ := fun t ↦ scalarSgn z₀ * max 0 (|z₀| - κ 0 * max 0 (t - Tu))
  have hψ_lip : LipschitzWith (κ 0).toNNReal ψ := LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ by
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hκ]; dsimp only [ψ]; rw [← mul_sub, abs_mul]
    have h1 : |max 0 (|z₀| - κ 0 * max 0 (t₁ - Tu)) - max 0 (|z₀| - κ 0 * max 0 (t₂ - Tu))| ≤
        κ 0 * |t₁ - t₂| := (abs_max_sub_max_le 0 _ _).trans <| by
      rw [show |z₀| - κ 0 * max 0 (t₁ - Tu) - (|z₀| - κ 0 * max 0 (t₂ - Tu)) =
        -(κ 0 * (max 0 (t₁ - Tu) - max 0 (t₂ - Tu))) by ring, abs_neg, abs_mul, abs_of_nonneg hκ]
      refine mul_le_mul_of_nonneg_left ?_ hκ
      simpa only [sub_sub_sub_cancel_right] using abs_max_sub_max_le 0 (t₁ - Tu) (t₂ - Tu)
    exact (mul_le_mul (abs_scalarSgn_le_one z₀) h1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  refine isUniformDifferentiatorSol_one_of_scalar (isNonautDiffInclusionSolFrom_iff.mpr
    ⟨hψ_lip.continuous.continuousOn, fun T hT ↦ ?_⟩)
  obtain ⟨v, hv_int, hrep, hae_v⟩ :=
    lipschitzOnWith_isAbsolutelyContinuousOn hT.le (hψ_lip.lipschitzOnWith (s := Icc 0 T))
  refine isNonautDiffInclusionSolOn_iff.mpr ⟨v, hv_int, hrep, ?_⟩
  filter_upwards [hae_v, ae_restrict_mem measurableSet_Icc, ae_ne_point Tu 0 T,
    ae_ne_point (Tu + |z₀| / κ 0) 0 T] with t ⟨hdt, _⟩ htmem hneTu hneHit
  dsimp only [scalarDiffField]; simp only [Pi.zero_apply, sub_zero, zero_mul]
  rcases lt_or_gt_of_ne hneTu with hlt | hgt
  · have hconst : (fun _ : ℝ ↦ z₀) =ᶠ[𝓝 t] ψ :=
      Filter.Eventually.mono (Iio_mem_nhds hlt) fun s hs ↦ by
        dsimp only [ψ]; rw [max_eq_left (sub_nonpos.mpr hs.le), mul_zero, sub_zero,
          max_eq_right (abs_nonneg z₀), scalarSgn_mul_abs_eq]
    have hv0 := (hdt.congr_of_eventuallyEq hconst).unique (hasDerivAt_const t z₀)
    rw [differentiatorSwitch_of_lt hlt]
    exact ⟨scalarSgn (ψ t), scalarSgn_mem_setValuedSgn _, by rw [hv0]; ring⟩
  · rw [differentiatorSwitch_of_gt hgt]
    rcases hκ.eq_or_lt with hκ0 | hκ_pos
    · have hconst : (fun _ : ℝ ↦ z₀) =ᶠ[𝓝 t] ψ := Filter.Eventually.mono univ_mem fun s _ ↦ by
        dsimp only [ψ]; rw [← hκ0, zero_mul, sub_zero, max_eq_right (abs_nonneg z₀),
          scalarSgn_mul_abs_eq]
      have hv0 := (hdt.congr_of_eventuallyEq hconst).unique (hasDerivAt_const t z₀)
      exact ⟨scalarSgn (ψ t), scalarSgn_mem_setValuedSgn _, by rw [hv0, ← hκ0]; ring⟩
    · rcases lt_or_gt_of_ne hneHit with hlt2 | hgt2
      · have hpos_arg : 0 < |z₀| - κ 0 * (t - Tu) := by
          have : κ 0 * (t - Tu) < |z₀| :=
            (mul_lt_mul_of_pos_left (by linarith) hκ_pos).trans_eq (mul_div_cancel₀ _ hκ_pos.ne')
          linarith
        have hnz : z₀ ≠ 0 := fun h0 ↦ by
          rw [h0, abs_zero] at hpos_arg; linarith [mul_nonneg hκ_pos.le (sub_nonneg.mpr hgt.le)]
        have hlin : (fun s ↦ scalarSgn z₀ * (|z₀| - κ 0 * (s - Tu))) =ᶠ[𝓝 t] ψ :=
          Filter.Eventually.mono (Ioo_mem_nhds hgt hlt2) fun s hs ↦ by
            have hs_arg : 0 < |z₀| - κ 0 * (s - Tu) := by
              have : κ 0 * (s - Tu) < |z₀| :=
                (mul_lt_mul_of_pos_left (by linarith [hs.2]) hκ_pos).trans_eq
                  (mul_div_cancel₀ _ hκ_pos.ne')
              linarith
            dsimp only [ψ]; rw [max_eq_right (sub_nonneg.mpr hs.1.le), max_eq_right hs_arg.le]
        have hd_lin : HasDerivAt (fun s ↦ scalarSgn z₀ * (|z₀| - κ 0 * (s - Tu)))
            (-κ 0 * scalarSgn z₀) t :=
          (((((hasDerivAt_id t).sub_const Tu).const_mul (κ 0)).const_sub |z₀|).const_mul
            (scalarSgn z₀)).congr_deriv (by ring)
        have hv_eq := (hdt.congr_of_eventuallyEq hlin).unique hd_lin
        have hψ_sgn : scalarSgn z₀ ∈ setValuedSgn (ψ t) := by
          have hψ_eq : ψ t = scalarSgn z₀ * (|z₀| - κ 0 * (t - Tu)) := by
            dsimp only [ψ]; rw [max_eq_right (sub_nonneg.mpr hgt.le), max_eq_right hpos_arg.le]
          rw [hψ_eq]
          rcases lt_or_gt_of_ne hnz with hz_neg | hz_pos
          · rw [scalarSgn_of_neg hz_neg, setValuedSgn_of_neg (by nlinarith)]; exact mem_singleton _
          · rw [scalarSgn_of_pos hz_pos, one_mul, setValuedSgn_of_pos hpos_arg]
            exact mem_singleton _
        exact ⟨scalarSgn z₀, hψ_sgn, by rw [hv_eq]; ring⟩
      · have hzero : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[𝓝 t] ψ :=
          Filter.Eventually.mono (Ioi_mem_nhds (max_lt hgt hgt2)) fun s hs ↦ by
            have h1 : Tu < s := (le_max_left _ _).trans_lt hs
            have h2 : Tu + |z₀| / κ 0 < s := (le_max_right _ _).trans_lt hs
            have harg_le : |z₀| - κ 0 * (s - Tu) ≤ 0 := by
              have : |z₀| < κ 0 * (s - Tu) := (mul_div_cancel₀ _ hκ_pos.ne').symm.trans_lt
                (mul_lt_mul_of_pos_left (by linarith) hκ_pos)
              linarith
            dsimp only [ψ]; rw [max_eq_right (sub_nonneg.mpr h1.le), max_eq_left harg_le, mul_zero]
        have hv0 := (hdt.congr_of_eventuallyEq hzero).unique (hasDerivAt_const t 0)
        change v t ∈ {w | ∃ s ∈ setValuedSgn (ψ t), w = -κ 0 * 1 * s}
        rw [hzero.self_of_nhds.symm]; exact ⟨0, by simp, by rw [hv0]; ring⟩

/-- **Uniqueness for `k = 0`, `y = 0`, `m = 1`:** every global forward Filippov solution `z` with
`z 0 0 = z₀` equals `ODE.zeroPreStageTrajectory Tu (κ 0) z₀` on `[0, ∞)` (`0 ≤ κ 0`, `0 ≤ Tu`).
-/
theorem eq_zeroPreStageTrajectory_of_isUniformDifferentiatorSol {Tu α : ℝ} {κ : Fin 1 → ℝ}
    {z : ℝ → Fin 1 → ℝ} (hκ : 0 ≤ κ 0) (hTu : 0 ≤ Tu)
    (hz : IsUniformDifferentiatorSol 1 Tu α κ 0 (fun _ ↦ 0) z) :
    ∀ t ≥ 0, z t = zeroPreStageTrajectory Tu (κ 0) (z 0 0) t := by
  set ψ : ℝ → Fin 1 → ℝ := zeroPreStageTrajectory Tu (κ 0) (z 0 0)
  have hψ_sol := isUniformDifferentiatorSol_zeroPreStageTrajectory (Tu := Tu) (α := α) hκ (z 0 0)
  obtain ⟨_, hz_ac, hz_ae⟩ := scalar_ac_and_ae_deriv_of_isUniformDifferentiatorSol_one hz
  obtain ⟨_, hψ_ac, hψ_ae⟩ := scalar_ac_and_ae_deriv_of_isUniformDifferentiatorSol_one hψ_sol
  intro t ht; ext i; obtain rfl : i = 0 := Subsingleton.elim i 0
  rcases ht.eq_or_lt with rfl | hpos
  · exact (zeroPreStageTrajectory_zero hTu (κ 0) (z 0 0)).symm
  · let u₁ : ℝ → ℝ := fun r ↦ z r 0; let u₂ : ℝ → ℝ := fun r ↦ ψ r 0
    let w : ℝ → ℝ := fun s ↦ (1 / 2) * (u₁ s - u₂ s) ^ 2
    have hw_ac : IsAbsolutelyContinuousOn w 0 t := by
      have hd := isAbsolutelyContinuousOn_sub (hz_ac t ht) (hψ_ac t ht)
      simpa only [w, Real.norm_eq_abs, sq_abs] using isAbsolutelyContinuousOn_half_norm_sq ht hd
    have hw_d : ∀ᵐ s ∂(volume.restrict (Icc 0 t)), deriv w s ≤ 0 := by
      filter_upwards [hz_ae t hpos, hψ_ae t hpos, ae_restrict_mem measurableSet_Icc]
        with s ⟨hdz, sz, hsz_mem, hdz_eq⟩ ⟨hdψ, sψ, hsψ_mem, hdψ_eq⟩ _
      have hsub : HasDerivAt (fun r ↦ u₁ r - u₂ r) (deriv u₁ s - deriv u₂ s) s :=
        HasDerivAt.sub hdz hdψ
      have hdw : HasDerivAt w ((u₁ s - u₂ s) * (deriv u₁ s - deriv u₂ s)) s :=
        (((hsub.mul hsub).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall
          fun r ↦ by
            change w r = (1 / 2 : ℝ) * ((u₁ r - u₂ r) * (u₁ r - u₂ r)); dsimp only [w]; ring))
          |>.congr_deriv (by dsimp only [u₁, u₂]; ring)
      rw [hdw.deriv]; change (u₁ s - u₂ s) * (deriv u₁ s - deriv u₂ s) ≤ 0
      rw [hdz_eq, hdψ_eq]; simp only [Pi.zero_apply, sub_zero, zero_mul] at hsz_mem hsψ_mem ⊢
      rw [show (u₁ s - u₂ s) * (-κ 0 * differentiatorSwitch Tu s * sz -
          (-κ 0 * differentiatorSwitch Tu s * sψ)) =
          -(κ 0 * differentiatorSwitch Tu s) * ((u₁ s - u₂ s) * (sz - sψ)) by ring]
      exact mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (mul_nonneg hκ (differentiatorSwitch_nonneg Tu s)))
        (sub_mul_sub_nonneg_of_mem_setValuedSgn hsz_mem hsψ_mem)
    have hw_le := antitone_of_isAbsolutelyContinuousOn_ae_deriv_nonpos ht hw_ac hw_d
    have hw0 : w 0 = 0 := by
      have hψ0 : ψ 0 0 = z 0 0 := zeroPreStageTrajectory_zero hTu (κ 0) (z 0 0)
      dsimp only [w, u₁, u₂]; rw [hψ0]; ring
    rw [hw0] at hw_le
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
      (by dsimp only [w] at hw_le; linarith) (sq_nonneg _)))

/-- Strict nonvanishing of `ODE.zeroPreStageTrajectory` prior to `Tu + |z₀| / κ₁` when
`z₀ ≠ 0` and `0 < κ₁`. -/
theorem zeroPreStageTrajectory_ne_zero_of_lt {Tu κ₁ z₀ t : ℝ} (hκ : 0 < κ₁)
    (hz₀ : z₀ ≠ 0) (ht : t < Tu + |z₀| / κ₁) : zeroPreStageTrajectory Tu κ₁ z₀ t 0 ≠ 0 := by
  rw [zeroPreStageTrajectory_apply]
  have hsgn : scalarSgn z₀ ≠ 0 := (lt_or_gt_of_ne hz₀).elim
    (fun h ↦ by rw [scalarSgn_of_neg h]; norm_num) (fun h ↦ by rw [scalarSgn_of_pos h]; norm_num)
  have hmax : 0 < max 0 (|z₀| - κ₁ * max 0 (t - Tu)) := by
    refine lt_of_lt_of_le ?_ (le_max_right 0 _)
    rcases le_or_gt t Tu with hle | hgt
    · rw [max_eq_left (sub_nonpos.mpr hle), mul_zero, sub_zero]; exact abs_pos.mpr hz₀
    · rw [max_eq_right (sub_nonneg.mpr hgt.le)]
      have : κ₁ * (t - Tu) < |z₀| :=
        (mul_lt_mul_of_pos_left (by linarith) hκ).trans_eq (mul_div_cancel₀ _ hκ.ne')
      linarith
  exact mul_ne_zero hsgn hmax.ne'

/-- Exact vanishing of `ODE.zeroPreStageTrajectory` for `t ≥ Tu + |z₀| / κ₁` (`0 < κ₁`). -/
theorem zeroPreStageTrajectory_eq_zero_of_ge {Tu κ₁ z₀ t : ℝ} (hκ : 0 < κ₁)
    (ht : Tu + |z₀| / κ₁ ≤ t) : zeroPreStageTrajectory Tu κ₁ z₀ t 0 = 0 := by
  rw [zeroPreStageTrajectory_apply]
  have h1 : |z₀| / κ₁ ≤ max 0 (t - Tu) :=
    (by linarith : |z₀| / κ₁ ≤ t - Tu).trans (le_max_right 0 _)
  have h2 : |z₀| ≤ κ₁ * max 0 (t - Tu) :=
    (mul_div_cancel₀ _ hκ.ne').symm.trans_le (mul_le_mul_of_nonneg_left h1 hκ.le)
  rw [max_eq_left (by linarith : |z₀| - κ₁ * max 0 (t - Tu) ≤ 0), mul_zero]

/-- **Sharpness of `0 < k 0` (`k = 0` counterexample):** when `k = 0`, `0 < κ 0`, `0 ≤ Tu`, and
`y = 0`, there exists no uniform settling horizon `T₁ : ℝ` valid across all initial states
`z₀ : Fin 1 → ℝ`. -/
theorem not_exists_uniform_settling_zero_prestage_one {Tu α : ℝ} {κ : Fin 1 → ℝ}
    (hκ : 0 < κ 0) (hTu : 0 ≤ Tu) :
    ¬ ∃ T₁ : ℝ, ∀ z₀ : Fin 1 → ℝ, ∀ z : ℝ → Fin 1 → ℝ, z 0 = z₀ →
      IsUniformDifferentiatorSol 1 Tu α κ 0 (fun _ ↦ 0) z → ∀ t ≥ T₁, z t 0 = 0 := by
  rintro ⟨T₁, hT₁⟩
  let tstar : ℝ := max T₁ Tu + 1; let r : ℝ := κ 0 * (tstar - Tu + 1)
  have hr_pos : 0 < r := mul_pos hκ (by dsimp only [tstar]; linarith [le_max_right T₁ Tu])
  let z₀ : Fin 1 → ℝ := fun _ ↦ r; let z := zeroPreStageTrajectory Tu (κ 0) r
  have hz0 : z 0 = z₀ := by
    ext i; obtain rfl : i = 0 := Subsingleton.elim i 0
    exact zeroPreStageTrajectory_zero hTu (κ 0) r
  have hz_sol := isUniformDifferentiatorSol_zeroPreStageTrajectory (Tu := Tu) (α := α) hκ.le r
  have hne := zeroPreStageTrajectory_ne_zero_of_lt (Tu := Tu) (κ₁ := κ 0) (z₀ := r) (t := tstar)
    hκ hr_pos.ne' (by
      rw [abs_of_pos hr_pos]; dsimp only [r]; rw [mul_div_cancel_left₀ _ hκ.ne']; linarith)
  exact hne (hT₁ z₀ z hz0 hz_sol tstar (by dsimp only [tstar]; linarith [le_max_left T₁ Tu]))

end Sharpness

end ODE
