/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.ODE.SecondOrderDichotomy
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Sobol' Asymptotic Dichotomy for Second-Order Linear Equations

This module formalizes Sobol's (1949) asymptotic dichotomy and weighted potential integrability
for positive solutions `y : ℝ → ℝ` of the second-order linear differential equation
`y''(t) = c(t) * y(t)` on `[0, ∞)` with nonnegative coefficient `c(t) ≥ 0`:

1. **Convexity and asymptotic dichotomy**: `y'` is monotone nondecreasing on `[0, ∞)` (strictly
   increasing when `c > 0`). Consequently, either `y'(t) ≤ 0` for all `t ≥ 0`—in which case `y`
   is antitone on `[0, ∞)` and converges to a limit `yInf ∈ [0, y(0)]` (with `y'(t) < 0`
   everywhere whenever `c > 0`)—or `y'(t₀) > 0` at some `t₀ ≥ 0`, in which case `y` grows at
   least linearly and tends to `+∞`.
2. **Integrability and vanishing of `y'`**: whenever `y(t) → yInf`, the derivative `y'` is
   integrable on `[0, ∞)` with `∫ t in Ioi 0, |y' t| = - ∫ t in Ioi 0, y' t = y 0 - yInf` and
   `y'(t) → 0` as `t → +∞` (without requiring an upper bound on `c`; we also record the
   normed-space extension of `ODE.tendsto_deriv_zero_of_tendsto_zero_of_bounded_second_deriv`
   for arbitrary limits `L`).
3. **Weighted potential integrability**: when `y(t) → yInf > 0`, the weighted coefficient
   `t ↦ t * c(t)` is integrable on `[0, ∞)`. When `y' < 0` everywhere, the logarithmic derivative
   `v(t) = y'(t) / y(t)` is integrable on `[0, ∞)` with `∫ |v| = log(y(0) / yInf)`, and
   monotonicity of `t ↦ -1 / v(t) + t` paired with Chebyshev's bound on dyadic intervals
   `[t / 2, t]` yields the eventual hyperbolic decay `|v(t)| < t⁻¹`.
4. **Active witnesses and sharpness counterexamples**: explicit realizations for
   `y(t) = 1 + (1 + t)⁻¹` (`yInf = 1 > 0`, integrable `t * c(t)`), `y(t) = (1 + t)⁻¹`
   (`yInf = 0`, non-integrable `t * c(t)`), `y(t) = exp t` (linearly growing divergence branch),
   and `y(t) = 1 + exp (-t)` (verifying `- ∫ y' = y 0 - yInf > 0`).

## Main declarations

* `ODE.sobol_deriv_monotoneOn`, `ODE.sobol_deriv_strictMonoOn`: convexity of `y` on `[0, ∞)`.
* `ODE.sobol_linear_lower_bound_of_deriv_pos`, `ODE.sobol_tendsto_atTop_of_deriv_pos`:
  at-least-linear growth and divergence to `+∞` from a positive derivative value.
* `ODE.sobol_antitone_of_bddAbove`, `ODE.sobol_antitone_of_tendsto`,
  `ODE.sobol_deriv_neg_of_nonpos_of_pos`, `ODE.sobol_dichotomy`, `ODE.sobol_dichotomy_of_pos`:
  Sobol' asymptotic dichotomy and boundedness characterization.
* `ODE.sobol_deriv_integrableOn`,
  `ODE.tendsto_deriv_zero_of_tendsto_nhds_of_bounded_second_deriv`,
  `ODE.sobol_deriv_tendsto_zero`: `L¹` integrability, signed integral identity, and `y' → 0`.
* `ODE.sobol_logDeriv_integrableOn`, `ODE.sobol_logDeriv_eventually_inv_bound`,
  `ODE.sobol_integrableOn_mul_c_of_limit_pos`: logarithmic-derivative estimates and
  integrability of `t * c(t)` when `yInf > 0`.
* `ODE.sobol_witness_inv_add_one`, `ODE.sobol_sharpness_inv`, `ODE.sobol_witness_exp`,
  `ODE.sobol_witness_one_add_exp_neg`: active witnesses and sharpness counterexample.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace ODE

/-! ### 1. Monotonicity and Sobol' Asymptotic Dichotomy -/

section Dichotomy

/-- For any nonnegative solution `y` of `y'' = c * y` on `[0, ∞)` with `c ≥ 0`, the derivative
`y'` is monotone nondecreasing on `[0, ∞)`. -/
theorem sobol_deriv_monotoneOn {y' y c : ℝ → ℝ}
    (hy' : ∀ t ≥ 0, HasDerivAt y' (c t * y t) t)
    (hy_nn : ∀ t ≥ 0, 0 ≤ y t) (hc : ∀ t ≥ 0, 0 ≤ c t) :
    MonotoneOn y' (Ici 0) :=
  monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t ht ↦ (hy' t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hy' t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by
      have ht0 : 0 ≤ t := interior_subset ht
      rw [(hy' t ht0).deriv]
      exact mul_nonneg (hc t ht0) (hy_nn t ht0))

/-- When `y > 0` and `c > 0` on `[0, ∞)`, the derivative `y'` of a solution of `y'' = c * y` is
strictly increasing on `[0, ∞)`. -/
theorem sobol_deriv_strictMonoOn {y' y c : ℝ → ℝ}
    (hy' : ∀ t ≥ 0, HasDerivAt y' (c t * y t) t)
    (hy_pos : ∀ t ≥ 0, 0 < y t) (hc_pos : ∀ t ≥ 0, 0 < c t) :
    StrictMonoOn y' (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun t ht ↦ (hy' t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ by
      have ht0 : 0 ≤ t := interior_subset ht
      rw [(hy' t ht0).deriv]
      exact mul_pos (hc_pos t ht0) (hy_pos t ht0))

/-- If `y'' = c * y` on `[0, ∞)` with `y ≥ 0` and `c ≥ 0`, then `y` satisfies the tangent-line
lower bound `y t₀ + y' t₀ * (t - t₀) ≤ y t` for all `0 ≤ t₀ ≤ t`. -/
theorem sobol_linear_lower_bound_of_deriv_pos {y y' c : ℝ → ℝ} {t₀ : ℝ}
    (ht₀ : 0 ≤ t₀) (hy : ∀ t ≥ 0, HasDerivAt y (y' t) t)
    (hy' : ∀ t ≥ 0, HasDerivAt y' (c t * y t) t)
    (hy_nn : ∀ t ≥ 0, 0 ≤ y t) (hc : ∀ t ≥ 0, 0 ≤ c t) :
    ∀ t ≥ t₀, y t₀ + y' t₀ * (t - t₀) ≤ y t := by
  have hmono := sobol_deriv_monotoneOn hy' hy_nn hc
  intro t ht
  rcases eq_or_lt_of_le ht with rfl | hlt
  · simp
  have hcont : ContinuousOn y (Icc t₀ t) := fun s hs ↦
    (hy s (ht₀.trans hs.1)).continuousAt.continuousWithinAt
  have hdiff : ∀ s ∈ Ioo t₀ t, HasDerivAt y (y' s) s := fun s hs ↦
    hy s (ht₀.trans hs.1.le)
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope y y' hlt hcont hdiff
  have hle : y' t₀ ≤ y' ξ := hmono ht₀ (ht₀.trans hξ.1.le) hξ.1.le
  have hsub : 0 < t - t₀ := sub_pos.mpr hlt
  rw [hslope] at hle
  linarith [(le_div_iff₀ hsub).mp hle]

/-- If `y'' = c * y` on `[0, ∞)` with `y ≥ 0`, `c ≥ 0`, and `y'(t₀) > 0` at some `t₀ ≥ 0`, then
`y(t) → +∞` as `t → +∞`. -/
theorem sobol_tendsto_atTop_of_deriv_pos {y y' c : ℝ → ℝ} {t₀ : ℝ}
    (ht₀ : 0 ≤ t₀) (hy : ∀ t ≥ 0, HasDerivAt y (y' t) t)
    (hy' : ∀ t ≥ 0, HasDerivAt y' (c t * y t) t)
    (hy_nn : ∀ t ≥ 0, 0 ≤ y t) (hc : ∀ t ≥ 0, 0 ≤ c t) (hy't₀ : 0 < y' t₀) :
    Tendsto y atTop atTop := by
  have hlin : Tendsto (fun t ↦ y t₀ + y' t₀ * (t - t₀)) atTop atTop :=
    tendsto_const_nhds.add_atTop
      ((tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop hy't₀)
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [eventually_ge_atTop t₀] with t ht
  exact sobol_linear_lower_bound_of_deriv_pos ht₀ hy hy' hy_nn hc t ht

private lemma exists_limit_of_antitoneOn_nonneg {y : ℝ → ℝ}
    (hanti : AntitoneOn y (Ici 0)) (hy_nn : ∀ t ≥ 0, 0 ≤ y t) :
    ∃ yInf ∈ Icc 0 (y 0), Tendsto y atTop (𝓝 yInf) := by
  let yInf : ℝ := sInf (y '' Ici 0)
  have hne : (y '' Ici 0).Nonempty := ⟨y 0, 0, self_mem_Ici, rfl⟩
  have hbdd : BddBelow (y '' Ici 0) := ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact hy_nn t ht⟩
  have hyInf_nn : 0 ≤ yInf := le_csInf hne (by rintro _ ⟨t, ht, rfl⟩; exact hy_nn t ht)
  have hyInf_le : yInf ≤ y 0 := csInf_le hbdd ⟨0, self_mem_Ici, rfl⟩
  refine ⟨yInf, ⟨hyInf_nn, hyInf_le⟩, tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩⟩
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact ha.trans_le (csInf_le hbdd ⟨t, ht, rfl⟩)
  · obtain ⟨_, ⟨t₀, ht₀, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne hb
    filter_upwards [eventually_ge_atTop t₀] with t ht
    exact (hanti ht₀ (ht₀.trans ht) ht).trans_lt hlt

/-- Any nonnegative solution `y` of `y'' = c * y` on `[0, ∞)` with `c ≥ 0` that is bounded above
on `[0, ∞)` has nonpositive derivative everywhere, is antitone on `[0, ∞)`, and converges to a
limit `yInf ∈ [0, y(0)]`. -/
theorem sobol_antitone_of_bddAbove {y y' c : ℝ → ℝ}
    (hy : ∀ t ≥ 0, HasDerivAt y (y' t) t)
    (hy' : ∀ t ≥ 0, HasDerivAt y' (c t * y t) t)
    (hy_nn : ∀ t ≥ 0, 0 ≤ y t) (hc : ∀ t ≥ 0, 0 ≤ c t)
    (hbdd : BddAbove (y '' Ici 0)) :
    (∀ t ≥ 0, y' t ≤ 0) ∧ AntitoneOn y (Ici 0) ∧
      ∃ yInf ∈ Icc 0 (y 0), Tendsto y atTop (𝓝 yInf) := by
  have hy'_nonpos : ∀ t ≥ 0, y' t ≤ 0 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨t₀, ht₀, hy't₀⟩ := hnot
    have hlim := sobol_tendsto_atTop_of_deriv_pos ht₀ hy hy' hy_nn hc hy't₀
    obtain ⟨M, hM⟩ := hbdd
    obtain ⟨t, ht0, htM⟩ := (hlim.eventually_gt_atTop M).and (eventually_ge_atTop (0 : ℝ)) |>.exists
    exact absurd (hM ⟨t, htM, rfl⟩) (not_le_of_gt ht0)
  have hanti : AntitoneOn y (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t ht ↦ (hy t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hy t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        have ht0 : 0 ≤ t := interior_subset ht
        rw [(hy t ht0).deriv]
        exact hy'_nonpos t ht0)
  exact ⟨hy'_nonpos, hanti, exists_limit_of_antitoneOn_nonneg hanti hy_nn⟩

/-- Any nonnegative solution `y` of `y'' = c * y` on `[0, ∞)` with `c ≥ 0` converging to `yInf`
at `+∞` is bounded above, hence satisfies `y' ≤ 0`, `AntitoneOn y (Ici 0)`, `yInf ∈ [0, y(0)]`,
and `yInf ≤ y(t) ≤ y(0)` for all `t ≥ 0`. -/
theorem sobol_antitone_of_tendsto {y y' c : ℝ → ℝ} {yInf : ℝ}
    (hy : ∀ t ≥ 0, HasDerivAt y (y' t) t)
    (hy' : ∀ t ≥ 0, HasDerivAt y' (c t * y t) t)
    (hy_nn : ∀ t ≥ 0, 0 ≤ y t) (hc : ∀ t ≥ 0, 0 ≤ c t)
    (hlim : Tendsto y atTop (𝓝 yInf)) :
    (∀ t ≥ 0, y' t ≤ 0) ∧ AntitoneOn y (Ici 0) ∧ yInf ∈ Icc 0 (y 0) ∧
      ∀ t ≥ 0, yInf ≤ y t := by
  obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
  let R' := max R 0
  have hcont : ContinuousOn y (Icc 0 R') := fun t ht ↦
    (hy t ht.1).continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hcont
  have hbdd : BddAbove (y '' Ici 0) := ⟨max B (yInf + 1), by
    rintro _ ⟨t, ht, rfl⟩
    rcases le_or_gt t R' with htR | htR
    · exact (hB ⟨t, ⟨ht, htR⟩, rfl⟩).trans (le_max_left _ _)
    · have hdist := hR t ((le_max_left R 0).trans htR.le)
      rw [Real.dist_eq] at hdist
      linarith [(abs_lt.mp hdist).2, le_max_right B (yInf + 1)]⟩
  obtain ⟨hy'_nonpos, hanti, yInf', hyInf'_mem, hlim'⟩ :=
    sobol_antitone_of_bddAbove hy hy' hy_nn hc hbdd
  have heq : yInf' = yInf := tendsto_nhds_unique hlim' hlim
  subst heq
  refine ⟨hy'_nonpos, hanti, hyInf'_mem, fun t ht ↦ ?_⟩
  exact le_of_tendsto hlim (by
    filter_upwards [eventually_ge_atTop t] with s hs
    exact hanti ht (ht.trans hs) hs)

/-- If `y'' = c * y` on `[0, ∞)` with `y > 0`, `c > 0`, and `y' ≤ 0`, then `y' < 0` everywhere
on `[0, ∞)` and `y` is strictly decreasing on `[0, ∞)`. -/
theorem sobol_deriv_neg_of_nonpos_of_pos {y y' c : ℝ → ℝ}
    (hy : ∀ t ≥ 0, HasDerivAt y (y' t) t)
    (hy' : ∀ t ≥ 0, HasDerivAt y' (c t * y t) t)
    (hy_pos : ∀ t ≥ 0, 0 < y t) (hc_pos : ∀ t ≥ 0, 0 < c t)
    (hy'_nonpos : ∀ t ≥ 0, y' t ≤ 0) :
    (∀ t ≥ 0, y' t < 0) ∧ StrictAntiOn y (Ici 0) := by
  have hstrict := sobol_deriv_strictMonoOn hy' hy_pos hc_pos
  have hy'_neg : ∀ t ≥ 0, y' t < 0 := fun t ht ↦
    (hstrict ht (by linarith : (0 : ℝ) ≤ t + 1) (by linarith)).trans_le
      (hy'_nonpos (t + 1) (by linarith))
  have hanti : StrictAntiOn y (Ici 0) :=
    strictAntiOn_of_deriv_neg (convex_Ici 0)
      (fun t ht ↦ (hy t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        have ht0 : 0 ≤ t := interior_subset ht
        rw [(hy t ht0).deriv]
        exact hy'_neg t ht0)
  exact ⟨hy'_neg, hanti⟩

/-- **Sobol' asymptotic dichotomy**: every nonnegative solution `y` of `y'' = c * y` on `[0, ∞)`
with `c ≥ 0` satisfies either:
* `y'(t) ≤ 0` for all `t ≥ 0`, `y` is antitone on `[0, ∞)`, and `y(t) → yInf` for some
  `yInf ∈ [0, y(0)]`; or
* `y'(t₀) > 0` for some `t₀ ≥ 0`, in which case `y(t) → +∞` at least linearly as `t → +∞`. -/
theorem sobol_dichotomy {y y' c : ℝ → ℝ}
    (hy : ∀ t ≥ 0, HasDerivAt y (y' t) t)
    (hy' : ∀ t ≥ 0, HasDerivAt y' (c t * y t) t)
    (hy_nn : ∀ t ≥ 0, 0 ≤ y t) (hc : ∀ t ≥ 0, 0 ≤ c t) :
    ((∀ t ≥ 0, y' t ≤ 0) ∧
      ∃ yInf ∈ Icc 0 (y 0), Tendsto y atTop (𝓝 yInf) ∧ AntitoneOn y (Ici 0)) ∨
    ((∃ t₀ ≥ 0, 0 < y' t₀) ∧ Tendsto y atTop atTop) := by
  by_cases hpos : ∃ t₀ ≥ 0, 0 < y' t₀
  · obtain ⟨t₀, ht₀, hy't₀⟩ := hpos
    exact Or.inr ⟨⟨t₀, ht₀, hy't₀⟩, sobol_tendsto_atTop_of_deriv_pos ht₀ hy hy' hy_nn hc hy't₀⟩
  · push Not at hpos
    have hanti : AntitoneOn y (Ici 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun t ht ↦ (hy t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hy t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          have ht0 : 0 ≤ t := interior_subset ht
          rw [(hy t ht0).deriv]
          exact hpos t ht0)
    obtain ⟨yInf, hyInf_mem, hlim⟩ := exists_limit_of_antitoneOn_nonneg hanti hy_nn
    exact Or.inl ⟨hpos, yInf, hyInf_mem, hlim, hanti⟩

/-- **Strict Sobol' asymptotic dichotomy**: when `y > 0` and `c > 0` on `[0, ∞)`, the non-divergent
branch satisfies `y'(t) < 0` everywhere and `StrictAntiOn y (Ici 0)`. -/
theorem sobol_dichotomy_of_pos {y y' c : ℝ → ℝ}
    (hy : ∀ t ≥ 0, HasDerivAt y (y' t) t)
    (hy' : ∀ t ≥ 0, HasDerivAt y' (c t * y t) t)
    (hy_pos : ∀ t ≥ 0, 0 < y t) (hc_pos : ∀ t ≥ 0, 0 < c t) :
    ((∀ t ≥ 0, y' t < 0) ∧
      ∃ yInf ∈ Icc 0 (y 0), Tendsto y atTop (𝓝 yInf) ∧ StrictAntiOn y (Ici 0)) ∨
    ((∃ t₀ ≥ 0, 0 < y' t₀) ∧ Tendsto y atTop atTop) := by
  rcases sobol_dichotomy hy hy' (fun t ht ↦ (hy_pos t ht).le) (fun t ht ↦ (hc_pos t ht).le) with
    ⟨hnonpos, yInf, hyInf_mem, hlim, _⟩ | hdiv
  · obtain ⟨hneg, hstrict⟩ := sobol_deriv_neg_of_nonpos_of_pos hy hy' hy_pos hc_pos hnonpos
    exact Or.inl ⟨hneg, yInf, hyInf_mem, hlim, hstrict⟩
  · exact Or.inr hdiv

end Dichotomy

/-! ### 2. `L¹` Integrability and Vanishing of the First Derivative -/

section DerivativeDecay

/-- Whenever a nonnegative solution `y` of `y'' = c * y` on `[0, ∞)` (`c ≥ 0`) converges to
`yInf` at `+∞`, its derivative `y'` is integrable on `[0, ∞)` with total variation
`∫ t in Ioi 0, |y' t| = - ∫ t in Ioi 0, y' t = y 0 - yInf`. -/
theorem sobol_deriv_integrableOn {y y' c : ℝ → ℝ} {yInf : ℝ}
    (hy : ∀ t ≥ 0, HasDerivAt y (y' t) t)
    (hy' : ∀ t ≥ 0, HasDerivAt y' (c t * y t) t)
    (hy_nn : ∀ t ≥ 0, 0 ≤ y t) (hc : ∀ t ≥ 0, 0 ≤ c t)
    (hlim : Tendsto y atTop (𝓝 yInf)) :
    IntegrableOn y' (Ici 0) volume ∧
      (∫ t in Ioi 0, |y' t| = y 0 - yInf) ∧
      (- ∫ t in Ioi 0, y' t = y 0 - yInf) := by
  obtain ⟨hy'_nonpos, _, _, _⟩ := sobol_antitone_of_tendsto hy hy' hy_nn hc hlim
  have hint_Ioi : IntegrableOn y' (Ioi 0) volume :=
    integrableOn_Ioi_deriv_of_nonpos' (fun t ht ↦ hy t ht) (fun t ht ↦ hy'_nonpos t ht.out.le) hlim
  have hint_val : ∫ t in Ioi 0, y' t = yInf - y 0 :=
    integral_Ioi_of_hasDerivAt_of_nonpos' (fun t ht ↦ hy t ht)
      (fun t ht ↦ hy'_nonpos t ht.out.le) hlim
  have habs : ∫ t in Ioi 0, |y' t| = - ∫ t in Ioi 0, y' t := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    exact abs_of_nonpos (hy'_nonpos t ht.out.le)
  refine ⟨(integrableOn_Ici_iff_integrableOn_Ioi ENNReal.coe_ne_top).mpr hint_Ioi, ?_,
    by linarith [hint_val]⟩
  rw [habs, hint_val]; ring

/-- If a `C²` curve `f : ℝ → E` in a real normed space converges to any limit `L : E` at `+∞` and
has uniformly bounded second derivative on `[y₀, ∞)`, then `f'(x) → 0` as `x → +∞`. -/
theorem tendsto_deriv_zero_of_tendsto_nhds_of_bounded_second_deriv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' f'' : ℝ → E} {y₀ M : ℝ} {L : E} (hM : 0 ≤ M)
    (hf : ∀ x ≥ y₀, HasDerivAt f (f' x) x) (hf' : ∀ x ≥ y₀, HasDerivAt f' (f'' x) x)
    (hbound : ∀ x ≥ y₀, ‖f'' x‖ ≤ M) (hlim : Tendsto f atTop (𝓝 L)) :
    Tendsto f' atTop (𝓝 0) :=
  tendsto_deriv_zero_of_tendsto_zero_of_bounded_second_deriv hM
    (fun x hx ↦ (hf x hx).sub_const L) hf' hbound (by simpa using hlim.sub_const L)

/-- Whenever a nonnegative solution `y` of `y'' = c * y` on `[0, ∞)` (`c ≥ 0`) converges to
`yInf` at `+∞`, its first derivative satisfies `y'(t) → 0` as `t → +∞` (even without assuming `c`
is bounded). -/
theorem sobol_deriv_tendsto_zero {y y' c : ℝ → ℝ} {yInf : ℝ}
    (hy : ∀ t ≥ 0, HasDerivAt y (y' t) t)
    (hy' : ∀ t ≥ 0, HasDerivAt y' (c t * y t) t)
    (hy_nn : ∀ t ≥ 0, 0 ≤ y t) (hc : ∀ t ≥ 0, 0 ≤ c t)
    (hlim : Tendsto y atTop (𝓝 yInf)) :
    Tendsto y' atTop (𝓝 0) := by
  obtain ⟨hy'_nonpos, _, _, _⟩ := sobol_antitone_of_tendsto hy hy' hy_nn hc hlim
  have hmono := sobol_deriv_monotoneOn hy' hy_nn hc
  have hne : (y' '' Ici 0).Nonempty := ⟨y' 0, 0, self_mem_Ici, rfl⟩
  have hbdd : BddAbove (y' '' Ici 0) := ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact hy'_nonpos t ht⟩
  let L : ℝ := sSup (y' '' Ici 0)
  have hL_nonpos : L ≤ 0 := csSup_le hne (by rintro _ ⟨t, ht, rfl⟩; exact hy'_nonpos t ht)
  have hlim_y' : Tendsto y' atTop (𝓝 L) := by
    refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · obtain ⟨_, ⟨t₀, ht₀, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne ha
      filter_upwards [eventually_ge_atTop t₀] with t ht
      exact hlt.trans_le (hmono ht₀ (ht₀.trans ht) ht)
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact (le_csSup hbdd ⟨t, ht, rfl⟩).trans_lt hb
  rcases eq_or_lt_of_le hL_nonpos with hL0 | hL_neg
  · exact hL0 ▸ hlim_y'
  · exfalso
    have hupper : ∀ t > 0, y t ≤ y 0 + L * t := fun t ht ↦ by
      have hcont : ContinuousOn y (Icc 0 t) := fun s hs ↦
        (hy s hs.1).continuousAt.continuousWithinAt
      have hdiff : ∀ s ∈ Ioo 0 t, HasDerivAt y (y' s) s := fun s hs ↦ hy s hs.1.le
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope y y' ht hcont hdiff
      have hle : y' ξ ≤ L := le_csSup hbdd ⟨ξ, hξ.1.le, rfl⟩
      rw [hslope, sub_zero] at hle
      linarith [(div_le_iff₀ ht).mp hle]
    have hbot : Tendsto (fun t ↦ y 0 + L * t) atTop atBot :=
      tendsto_const_nhds.add_atBot (Tendsto.const_mul_atTop_of_neg hL_neg tendsto_id)
    obtain ⟨t, htneg, ht0⟩ :=
      (hbot.eventually_lt_atBot 0).and (eventually_gt_atTop (0 : ℝ)) |>.exists
    linarith [hy_nn t ht0.le, hupper t ht0]

end DerivativeDecay

/-! ### 3. Weighted Potential Integrability Under a Positive Limit -/

section WeightedIntegrability

/-- When `y'' = c * y` on `[0, ∞)` with `y > 0`, `c ≥ 0`, and `y(t) → yInf > 0`, the logarithmic
derivative `v(t) = y'(t) / y(t)` is integrable on `[0, ∞)` with
`∫ t in Ioi 0, |y' t / y t| = Real.log (y 0 / yInf)`. -/
theorem sobol_logDeriv_integrableOn {y y' c : ℝ → ℝ} {yInf : ℝ}
    (hy : ∀ t ≥ 0, HasDerivAt y (y' t) t)
    (hy' : ∀ t ≥ 0, HasDerivAt y' (c t * y t) t)
    (hy_pos : ∀ t ≥ 0, 0 < y t) (hc : ∀ t ≥ 0, 0 ≤ c t)
    (hlim : Tendsto y atTop (𝓝 yInf)) (hyInf : 0 < yInf) :
    IntegrableOn (fun t ↦ y' t / y t) (Ici 0) volume ∧
      ∫ t in Ioi 0, |y' t / y t| = Real.log (y 0 / yInf) := by
  obtain ⟨hy'_nonpos, _, _, _⟩ :=
    sobol_antitone_of_tendsto hy hy' (fun t ht ↦ (hy_pos t ht).le) hc hlim
  have hv_nonpos : ∀ t ≥ 0, y' t / y t ≤ 0 := fun t ht ↦
    div_nonpos_of_nonpos_of_nonneg (hy'_nonpos t ht) (hy_pos t ht).le
  have hlog_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt (fun s ↦ Real.log (y s)) (y' t / y t) t :=
    fun t ht ↦ (hy t ht).log (hy_pos t ht).ne'
  have hlog_lim : Tendsto (fun s ↦ Real.log (y s)) atTop (𝓝 (Real.log yInf)) :=
    (Real.continuousAt_log hyInf.ne').tendsto.comp hlim
  have hint_Ioi : IntegrableOn (fun t ↦ y' t / y t) (Ioi 0) volume :=
    integrableOn_Ioi_deriv_of_nonpos' hlog_deriv (fun t ht ↦ hv_nonpos t ht.out.le) hlog_lim
  have hint_val : ∫ t in Ioi 0, y' t / y t = Real.log yInf - Real.log (y 0) :=
    integral_Ioi_of_hasDerivAt_of_nonpos' hlog_deriv (fun t ht ↦ hv_nonpos t ht.out.le) hlog_lim
  have habs : ∫ t in Ioi 0, |y' t / y t| = - ∫ t in Ioi 0, y' t / y t := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    exact abs_of_nonpos (hv_nonpos t ht.out.le)
  refine ⟨(integrableOn_Ici_iff_integrableOn_Ioi ENNReal.coe_ne_top).mpr hint_Ioi, ?_⟩
  rw [habs, hint_val, Real.log_div (hy_pos 0 le_rfl).ne' hyInf.ne']
  ring

/-- When `y'' = c * y` on `[0, ∞)` with `y > 0`, `c ≥ 0`, `y' < 0`, and `y(t) → yInf > 0`,
the logarithmic derivative satisfies `|y'(t) / y(t)| < t⁻¹` for all sufficiently large `t`. -/
theorem sobol_logDeriv_eventually_inv_bound {y y' c : ℝ → ℝ} {yInf : ℝ}
    (hy : ∀ t ≥ 0, HasDerivAt y (y' t) t)
    (hy' : ∀ t ≥ 0, HasDerivAt y' (c t * y t) t)
    (hy_pos : ∀ t ≥ 0, 0 < y t) (hc : ∀ t ≥ 0, 0 ≤ c t)
    (hy'_neg : ∀ t ≥ 0, y' t < 0)
    (hlim : Tendsto y atTop (𝓝 yInf)) (hyInf : 0 < yInf) :
    ∃ T > 0, ∀ t ≥ T, |y' t / y t| < t⁻¹ := by
  let v : ℝ → ℝ := fun t ↦ y' t / y t
  let w : ℝ → ℝ := fun t ↦ -(v t)⁻¹
  let h : ℝ → ℝ := fun t ↦ w t + t
  have hv_neg : ∀ t ≥ 0, v t < 0 := fun t ht ↦ div_neg_of_neg_of_pos (hy'_neg t ht) (hy_pos t ht)
  have hw_pos : ∀ t ≥ 0, 0 < w t := fun t ht ↦ neg_pos.mpr (inv_lt_zero.mpr (hv_neg t ht))
  have hv_deriv : ∀ t ≥ 0, HasDerivAt v (c t - v t ^ 2) t := fun t ht ↦ by
    have hq := (hy' t ht).div (hy t ht) (hy_pos t ht).ne'
    have heq : (c t * y t * y t - y' t * y' t) / y t ^ 2 = c t - v t ^ 2 := by
      dsimp [v]; field_simp [(hy_pos t ht).ne']
    exact heq ▸ hq
  have hh_mono : MonotoneOn h (Ici 0) := by
    have hh_deriv : ∀ t ≥ 0, HasDerivAt h (c t / v t ^ 2) t := fun t ht ↦ by
      have hw_d : HasDerivAt w (c t / v t ^ 2 - 1) t := by
        have hinv := ((hv_deriv t ht).inv (hv_neg t ht).ne).neg
        have heq : -(-(c t - v t ^ 2) / (v t) ^ 2) = c t / v t ^ 2 - 1 := by
          field_simp [(hv_neg t ht).ne]
        exact heq ▸ hinv
      have hadd := hw_d.fun_add (hasDerivAt_id t)
      simpa [h] using hadd
    exact monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t ht ↦ (hh_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hh_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        have ht0 : 0 ≤ t := interior_subset ht
        rw [(hh_deriv t ht0).deriv]
        exact div_nonneg (hc t ht0) (sq_nonneg _))
  obtain ⟨hv_int, _⟩ := sobol_logDeriv_integrableOn hy hy' hy_pos hc hlim hyInf
  have hv_abs_int : IntegrableOn (fun t ↦ |v t|) (Ioi 0) volume :=
    (hv_int.mono_set Ioi_subset_Ici_self).norm
  have htail : Tendsto (fun R : ℝ ↦ ∫ s in Ioi R, |v s|) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero tendsto_id
  obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.mp htail (1 / 4) (by norm_num)
  let T₀ : ℝ := max R₀ 1
  have hT₀_pos : 0 < T₀ := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have htail_T₀ : ∫ s in Ioi T₀, |v s| < 1 / 4 := by
    have h1 := hR₀ T₀ (le_max_left R₀ 1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg measurableSet_Ioi
      fun _ _ ↦ abs_nonneg _)] at h1
    exact h1
  refine ⟨2 * T₀, by positivity, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := by linarith
  have ht2_ge : T₀ ≤ t / 2 := by linarith
  have ht2_lt : t / 2 < t := by linarith
  have hint_sub : IntegrableOn (fun s ↦ |v s|) (Ioc (t / 2) t) volume :=
    hv_abs_int.mono_set (fun s hs ↦ mem_Ioi.mpr (by linarith [hs.1]))
  have hsub_lt : ∫ s in (t / 2)..t, |v s| < 1 / 4 := by
    rw [intervalIntegral.integral_of_le ht2_lt.le]
    calc ∫ s in Ioc (t / 2) t, |v s| ≤ ∫ s in Ioi T₀, |v s| :=
          setIntegral_mono_set (hv_abs_int.mono_set (Ioi_subset_Ioi hT₀_pos.le))
            (.of_forall fun _ ↦ abs_nonneg _)
            (Eventually.of_forall fun _ hs ↦ mem_Ioi.mpr (ht2_ge.trans_lt hs.1))
      _ < 1 / 4 := htail_T₀
  have hex_s : ∃ s ∈ Icc (t / 2) t, |v s| < (2 * t)⁻¹ := by
    by_contra hnot
    push Not at hnot
    have hlow : (1 / 4 : ℝ) ≤ ∫ s in (t / 2)..t, |v s| := by
      have hconst : (t - t / 2) * (2 * t)⁻¹ = 1 / 4 := by
        field_simp [ht_pos.ne']; ring
      rw [← hconst, ← smul_eq_mul, ← intervalIntegral.integral_const]
      refine intervalIntegral.integral_mono_on ht2_lt.le intervalIntegrable_const
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht2_lt.le).mpr hint_sub)
        (fun s hs ↦ hnot s hs)
    linarith
  obtain ⟨s, hs, hvs⟩ := hex_s
  have hs0 : 0 ≤ s := by linarith [hs.1]
  have hws : 2 * t < w s := by
    have habs : |v s| = (w s)⁻¹ := by
      dsimp [w]; rw [abs_of_neg (hv_neg s hs0), neg_inv, inv_inv]
    rw [habs] at hvs
    exact (inv_lt_inv₀ (hw_pos s hs0) (by positivity)).mp hvs
  have hwt_gt : t < w t := by
    have h1 : h s ≤ h t := hh_mono hs0 (hs0.trans hs.2) hs.2
    dsimp [h] at h1
    linarith [hs.1]
  have habs_t : |v t| = (w t)⁻¹ := by
    dsimp [w]; rw [abs_of_neg (hv_neg t ht_pos.le), neg_inv, inv_inv]
  rw [habs_t]
  exact (inv_lt_inv₀ (hw_pos t ht_pos.le) ht_pos).mpr hwt_gt

private lemma integrableOn_mul_c_Ioc {y y' c : ℝ → ℝ} {yInf : ℝ}
    (hy : ∀ t ≥ 0, HasDerivAt y (y' t) t)
    (hy' : ∀ t ≥ 0, HasDerivAt y' (c t * y t) t)
    (hy_pos : ∀ t ≥ 0, 0 < y t) (hc : ∀ t ≥ 0, 0 ≤ c t)
    (hlim : Tendsto y atTop (𝓝 yInf)) (hyInf : 0 < yInf) {R : ℝ} (hR : 0 ≤ R) :
    IntegrableOn (fun t ↦ t * c t) (Ioc 0 R) volume := by
  obtain ⟨_, _, _, hy_ge⟩ :=
    sobol_antitone_of_tendsto hy hy' (fun t ht ↦ (hy_pos t ht).le) hc hlim
  have hint_cy : IntegrableOn (fun t ↦ c t * y t) (Ioc 0 R) volume :=
    intervalIntegral.integrableOn_deriv_of_nonneg
      (fun t ht ↦ (hy' t ht.1).continuousAt.continuousWithinAt)
      (fun t ht ↦ hy' t ht.1.le)
      (fun t ht ↦ mul_nonneg (hc t ht.1.le) (hy_pos t ht.1.le).le)
  have hcont_y : ContinuousOn y (Icc 0 R) := fun t ht ↦
    (hy t ht.1).continuousAt.continuousWithinAt
  have hm_div : AEStronglyMeasurable (fun t ↦ t / y t) (volume.restrict (Ioc 0 R)) :=
    ((continuousOn_id.div (hcont_y.mono Ioc_subset_Icc_self) fun t ht ↦
      (hy_pos t ht.1.le).ne').aestronglyMeasurable measurableSet_Ioc)
  have hm_tc : AEStronglyMeasurable (fun t ↦ t * c t) (volume.restrict (Ioc 0 R)) := by
    refine (hm_div.mul hint_cy.aestronglyMeasurable).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hyn : y t ≠ 0 := (hy_pos t ht.1.le).ne'
    dsimp
    field_simp [hyn]
  refine (hint_cy.const_mul (R / yInf)).mono' hm_tc ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht0 : 0 ≤ t := ht.1.le
  have hct : 0 ≤ c t := hc t ht0
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht0 hct)]
  have h1 : 1 ≤ y t / yInf := (one_le_div hyInf).mpr (hy_ge t ht0)
  calc t * c t ≤ R * c t := mul_le_mul_of_nonneg_right ht.2 hct
    _ = R * (c t * 1) := by ring
    _ ≤ R * (c t * (y t / yInf)) := by gcongr
    _ = R / yInf * (c t * y t) := by ring

/-- **Sobol' weighted potential integrability**: if `y'' = c * y` on `[0, ∞)` with `y > 0`,
`c ≥ 0`, and `y(t) → yInf` with `yInf > 0`, then `t ↦ t * c(t)` is integrable on `[0, ∞)`. -/
theorem sobol_integrableOn_mul_c_of_limit_pos {y y' c : ℝ → ℝ} {yInf : ℝ}
    (hy : ∀ t ≥ 0, HasDerivAt y (y' t) t)
    (hy' : ∀ t ≥ 0, HasDerivAt y' (c t * y t) t)
    (hy_pos : ∀ t ≥ 0, 0 < y t) (hc : ∀ t ≥ 0, 0 ≤ c t)
    (hlim : Tendsto y atTop (𝓝 yInf)) (hyInf : 0 < yInf) :
    IntegrableOn (fun t ↦ t * c t) (Ici 0) volume := by
  obtain ⟨hy'_nonpos, _, _, _⟩ :=
    sobol_antitone_of_tendsto hy hy' (fun t ht ↦ (hy_pos t ht).le) hc hlim
  have hmono := sobol_deriv_monotoneOn hy' (fun t ht ↦ (hy_pos t ht).le) hc
  refine (integrableOn_Ici_iff_integrableOn_Ioi ENNReal.coe_ne_top).mpr ?_
  by_cases hex : ∃ t₀ ≥ 0, y' t₀ = 0
  · obtain ⟨t₀, ht₀, hy't₀⟩ := hex
    have hy'_zero : ∀ t ≥ t₀, y' t = 0 := fun t ht ↦
      le_antisymm (hy'_nonpos t (ht₀.trans ht)) (hy't₀ ▸ hmono ht₀ (ht₀.trans ht) ht)
    have hc_zero : ∀ t > t₀, c t = 0 := fun t ht ↦ by
      have hd0 : HasDerivAt y' 0 t :=
        (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
          (by filter_upwards [Ioi_mem_nhds ht] with s hs; exact hy'_zero s hs.le)
      have heq := (hy' t (ht₀.trans ht.le)).unique hd0
      exact (mul_eq_zero.mp heq).resolve_right (hy_pos t (ht₀.trans ht.le)).ne'
    have hcut := integrableOn_mul_c_Ioc hy hy' hy_pos hc hlim hyInf (by linarith : 0 ≤ t₀ + 1)
    have hsplit : Ioi (0 : ℝ) = Ioc 0 (t₀ + 1) ∪ Ioi (t₀ + 1) :=
      (Ioc_union_Ioi_eq_Ioi (by linarith : (0 : ℝ) ≤ t₀ + 1)).symm
    rw [hsplit]
    exact hcut.union (integrableOn_zero.congr_fun (fun t ht ↦
      (mul_eq_zero_of_right t (hc_zero t (by linarith [ht.out]))).symm) measurableSet_Ioi)
  · push Not at hex
    have hy'_neg : ∀ t ≥ 0, y' t < 0 := fun t ht ↦ lt_of_le_of_ne (hy'_nonpos t ht) (hex t ht)
    let v : ℝ → ℝ := fun t ↦ y' t / y t
    obtain ⟨hv_int, _⟩ := sobol_logDeriv_integrableOn hy hy' hy_pos hc hlim hyInf
    have hv_abs_int : IntegrableOn (fun t ↦ |v t|) (Ioi 0) volume :=
      (hv_int.mono_set Ioi_subset_Ici_self).norm
    obtain ⟨T, hT_pos, hT_bound⟩ :=
      sobol_logDeriv_eventually_inv_bound hy hy' hy_pos hc hy'_neg hlim hyInf
    let I₁ : ℝ := ∫ t in (0 : ℝ)..T, t * v t ^ 2
    let I₂ : ℝ := ∫ t in Ioi 0, |v t|
    have hcont_y : ContinuousOn y (Ici 0) := fun t ht ↦
      (hy t ht).continuousAt.continuousWithinAt
    have hcont_y' : ContinuousOn y' (Ici 0) := fun t ht ↦
      (hy' t ht).continuousAt.continuousWithinAt
    have hcont_v : ContinuousOn v (Ici 0) :=
      hcont_y'.div hcont_y fun t ht ↦ (hy_pos t ht).ne'
    have hv_deriv : ∀ t ≥ 0, HasDerivAt v (c t - v t ^ 2) t := fun t ht ↦ by
      have hq := (hy' t ht).div (hy t ht) (hy_pos t ht).ne'
      have heq : (c t * y t * y t - y' t * y' t) / y t ^ 2 = c t - v t ^ 2 := by
        dsimp [v]; field_simp [(hy_pos t ht).ne']
      exact heq ▸ hq
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (I₁ + 2 * I₂) 0 (b := fun R ↦ R)
      (fun R ↦ ?_) tendsto_id ?_
    · rcases le_or_gt R 0 with hR | hR
      · rw [Ioc_eq_empty_of_le hR]; exact integrableOn_empty
      · exact integrableOn_mul_c_Ioc hy hy' hy_pos hc hlim hyInf hR.le
    · filter_upwards [eventually_ge_atTop T] with R hR
      have hR0 : 0 ≤ R := hT_pos.le.trans hR
      have htc_int : IntervalIntegrable (fun t ↦ t * c t) volume 0 R :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hR0).mpr
          (integrableOn_mul_c_Ioc hy hy' hy_pos hc hlim hyInf hR0)
      have hv_ii : IntervalIntegrable v volume 0 R :=
        (hcont_v.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hR0
      have htv2_ii : IntervalIntegrable (fun t ↦ t * v t ^ 2) volume 0 R :=
        ((continuousOn_id.mul (hcont_v.pow 2)).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc
          hR0
      have hftc : ∫ t in (0 : ℝ)..R, (v t + (t * c t - t * v t ^ 2)) = R * v R := by
        have hsum_ii : IntervalIntegrable (fun t ↦ v t + (t * c t - t * v t ^ 2)) volume 0 R :=
          hv_ii.add (htc_int.sub htv2_ii)
        have hderiv_tv : ∀ t ∈ uIcc (0 : ℝ) R,
            HasDerivAt (fun s ↦ s * v s) (v t + (t * c t - t * v t ^ 2)) t := fun t ht ↦ by
          rw [uIcc_of_le hR0] at ht
          have hmul := (hasDerivAt_id t).fun_mul (hv_deriv t ht.1)
          have heq : 1 * v t + id t * (c t - v t ^ 2) = v t + (t * c t - t * v t ^ 2) := by
            simp only [id_eq]; ring
          exact heq ▸ hmul
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_tv hsum_ii
        simpa using h
      have hsplit_int : ∫ t in (0 : ℝ)..R, (v t + (t * c t - t * v t ^ 2)) =
          (∫ t in (0 : ℝ)..R, v t) + ((∫ t in (0 : ℝ)..R, t * c t) -
            ∫ t in (0 : ℝ)..R, t * v t ^ 2) := by
        rw [intervalIntegral.integral_add hv_ii (htc_int.sub htv2_ii),
          intervalIntegral.integral_sub htc_int htv2_ii]
      have hRvR_nonpos : R * v R ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hR0 (div_nonpos_of_nonpos_of_nonneg (hy'_neg R hR0).le
          (hy_pos R hR0).le)
      have hneg_v : - ∫ t in (0 : ℝ)..R, v t ≤ I₂ := by
        rw [← intervalIntegral.integral_neg, intervalIntegral.integral_of_le hR0]
        calc ∫ t in Ioc 0 R, -v t
            = ∫ t in Ioc 0 R, |v t| := setIntegral_congr_fun measurableSet_Ioc fun t ht ↦
              (abs_of_neg (div_neg_of_neg_of_pos (hy'_neg t ht.1.le) (hy_pos t ht.1.le))).symm
          _ ≤ I₂ := setIntegral_mono_set hv_abs_int (.of_forall fun _ ↦ abs_nonneg _)
              (Eventually.of_forall fun _ ht ↦ ht.1)
      have htv2_bound : ∫ t in (0 : ℝ)..R, t * v t ^ 2 ≤ I₁ + I₂ := by
        have htv2_0T : IntervalIntegrable (fun t ↦ t * v t ^ 2) volume 0 T :=
          ((continuousOn_id.mul (hcont_v.pow 2)).mono Icc_subset_Ici_self)
            |>.intervalIntegrable_of_Icc hT_pos.le
        have htv2_TR : IntervalIntegrable (fun t ↦ t * v t ^ 2) volume T R :=
          ((continuousOn_id.mul (hcont_v.pow 2)).mono
            (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hT_pos.le)))
            |>.intervalIntegrable_of_Icc hR
        have hv_TR : IntervalIntegrable (fun t ↦ |v t|) volume T R :=
          ((hcont_v.abs).mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hT_pos.le)))
            |>.intervalIntegrable_of_Icc hR
        have h1 : ∫ t in (0 : ℝ)..R, t * v t ^ 2 = I₁ + ∫ t in T..R, t * v t ^ 2 := by
          dsimp [I₁]
          exact (intervalIntegral.integral_add_adjacent_intervals htv2_0T htv2_TR).symm
        have h2 : ∫ t in T..R, t * v t ^ 2 ≤ ∫ t in T..R, |v t| := by
          refine intervalIntegral.integral_mono_on hR htv2_TR hv_TR fun t ht ↦ ?_
          have ht_pos : 0 < t := hT_pos.trans_le ht.1
          have hvt_bound : |v t| ≤ t⁻¹ := (hT_bound t ht.1).le
          calc t * v t ^ 2 = t * |v t| * |v t| := by rw [← sq_abs (v t)]; ring
            _ ≤ t * t⁻¹ * |v t| := by gcongr
            _ = |v t| := by rw [mul_inv_cancel₀ ht_pos.ne', one_mul]
        have h3 : ∫ t in T..R, |v t| ≤ I₂ := by
          rw [intervalIntegral.integral_of_le hR]
          exact setIntegral_mono_set hv_abs_int (.of_forall fun _ ↦ abs_nonneg _)
            (Eventually.of_forall fun s hs ↦ mem_Ioi.mpr (by linarith [hs.1]))
        linarith
      have hnorm_eq : ∫ t in (0 : ℝ)..R, ‖t * c t‖ = ∫ t in (0 : ℝ)..R, t * c t := by
        refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ ?_)
        rw [uIoc_of_le hR0] at ht
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht.1.le (hc t ht.1.le))]
      rw [hnorm_eq]
      linarith

end WeightedIntegrability

/-! ### 4. Active Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- **Active positive-limit witness**: `y(t) = 1 + (1 + t)⁻¹` solves `y'' = c * y` on `[0, ∞)`
with `c(t) = 2 / ((1 + t)^2 * (2 + t)) > 0`, `y' < 0`, `y(t) → 1 > 0`, and
`IntegrableOn (fun t ↦ t * c t) (Ici 0) volume`. -/
theorem sobol_witness_inv_add_one :
    let y : ℝ → ℝ := fun t ↦ 1 + (1 + t)⁻¹
    let y' : ℝ → ℝ := fun t ↦ -((1 + t) ^ 2)⁻¹
    let c : ℝ → ℝ := fun t ↦ 2 / ((1 + t) ^ 2 * (2 + t))
    (∀ t ≥ 0, HasDerivAt y (y' t) t ∧ HasDerivAt y' (c t * y t) t) ∧
      (∀ t ≥ 0, 0 < y t ∧ 0 < c t ∧ y' t < 0) ∧
      Tendsto y atTop (𝓝 1) ∧
      IntegrableOn (fun t ↦ t * c t) (Ici 0) volume := by
  intro y y' c
  have h1t : ∀ t ≥ (0 : ℝ), 0 < 1 + t := fun t ht ↦ by linarith
  have h2t : ∀ t ≥ (0 : ℝ), 0 < 2 + t := fun t ht ↦ by linarith
  have hode : ∀ t ≥ 0, HasDerivAt y (y' t) t ∧ HasDerivAt y' (c t * y t) t := fun t ht ↦ by
    have hne : 1 + t ≠ 0 := (h1t t ht).ne'
    have hne2 : 2 + t ≠ 0 := (h2t t ht).ne'
    have hd1 : HasDerivAt (fun s ↦ 1 + s) 1 t := by simpa using (hasDerivAt_id t).const_add 1
    have hdy : HasDerivAt y (y' t) t := by
      have hinv := (hd1.inv hne).const_add 1
      have heq : -(1 : ℝ) / (1 + t) ^ 2 = y' t := by dsimp [y']; ring
      exact heq ▸ hinv
    have hdy' : HasDerivAt y' (c t * y t) t := by
      have hpow := hd1.fun_pow 2
      have hinv := (hpow.inv (pow_ne_zero 2 hne)).neg
      have heq : -(-(↑2 * (1 + t) ^ (2 - 1) * 1) / ((1 + t) ^ 2) ^ 2) = c t * y t := by
        dsimp [c, y]; field_simp [hne, hne2]; ring
      exact heq ▸ hinv
    exact ⟨hdy, hdy'⟩
  have hpos : ∀ t ≥ 0, 0 < y t ∧ 0 < c t ∧ y' t < 0 := fun t ht ↦ by
    have h1 := h1t t ht
    have h2 := h2t t ht
    refine ⟨by dsimp [y]; positivity, by dsimp [c]; positivity, ?_⟩
    dsimp [y']
    exact neg_neg_of_pos (inv_pos.mpr (sq_pos_of_pos h1))
  have hlim : Tendsto y atTop (𝓝 1) := by
    have hinv : Tendsto (fun t : ℝ ↦ (1 + t)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_const_nhds.add_atTop tendsto_id)
    simpa [y] using tendsto_const_nhds.add hinv
  have hint := sobol_integrableOn_mul_c_of_limit_pos (fun t ht ↦ (hode t ht).1)
    (fun t ht ↦ (hode t ht).2) (fun t ht ↦ (hpos t ht).1) (fun t ht ↦ (hpos t ht).2.1.le)
    hlim zero_lt_one
  exact ⟨hode, hpos, hlim, hint⟩

/-- **Sharpness counterexample for `yInf > 0`**: `y(t) = (1 + t)⁻¹` solves `y'' = c * y` on
`[0, ∞)` with `c(t) = 2 * ((1 + t)^2)⁻¹ > 0` and `y(t) → 0`, satisfying every hypothesis of
`ODE.sobol_integrableOn_mul_c_of_limit_pos` except `0 < yInf`, yet `t ↦ t * c(t)` fails to be
integrable on `[0, ∞)`. -/
theorem sobol_sharpness_inv :
    let y : ℝ → ℝ := fun t ↦ (1 + t)⁻¹
    let y' : ℝ → ℝ := fun t ↦ -((1 + t) ^ 2)⁻¹
    let c : ℝ → ℝ := fun t ↦ 2 * ((1 + t) ^ 2)⁻¹
    (∀ t ≥ 0, HasDerivAt y (y' t) t ∧ HasDerivAt y' (c t * y t) t) ∧
      (∀ t ≥ 0, 0 < y t ∧ 0 < c t) ∧
      Tendsto y atTop (𝓝 0) ∧
      ¬ IntegrableOn (fun t ↦ t * c t) (Ici 0) volume := by
  intro y y' c
  have h1t : ∀ t ≥ (0 : ℝ), 0 < 1 + t := fun t ht ↦ by linarith
  have hode : ∀ t ≥ 0, HasDerivAt y (y' t) t ∧ HasDerivAt y' (c t * y t) t := fun t ht ↦ by
    have hne : 1 + t ≠ 0 := (h1t t ht).ne'
    have hd1 : HasDerivAt (fun s ↦ 1 + s) 1 t := by simpa using (hasDerivAt_id t).const_add 1
    have hdy : HasDerivAt y (y' t) t := by
      have hinv := hd1.inv hne
      have heq : -(1 : ℝ) / (1 + t) ^ 2 = y' t := by dsimp [y']; ring
      exact heq ▸ hinv
    have hdy' : HasDerivAt y' (c t * y t) t := by
      have hpow := hd1.fun_pow 2
      have hinv := (hpow.inv (pow_ne_zero 2 hne)).neg
      have heq : -(-(↑2 * (1 + t) ^ (2 - 1) * 1) / ((1 + t) ^ 2) ^ 2) = c t * y t := by
        dsimp [c, y]; field_simp [hne]
      exact heq ▸ hinv
    exact ⟨hdy, hdy'⟩
  have hpos : ∀ t ≥ 0, 0 < y t ∧ 0 < c t := fun t ht ↦
    ⟨by dsimp [y]; positivity, by dsimp [c]; positivity⟩
  have hlim : Tendsto y atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_const_nhds.add_atTop tendsto_id)
  have hnot : ¬ IntegrableOn (fun t ↦ t * c t) (Ici 0) volume := by
    intro hint
    have hint1 : IntegrableOn (fun t ↦ t * c t) (Ioi 1) volume :=
      hint.mono_set (Ioi_subset_Ici zero_le_one)
    have hpow_int : IntegrableOn (fun t : ℝ ↦ t ^ (-1 : ℝ)) (Ioi 1) volume := by
      refine (hint1.const_mul 2).mono' (ContinuousOn.aestronglyMeasurable
        (continuousOn_id.rpow_const fun t ht ↦ Or.inl (zero_lt_one.trans ht.out).ne')
        measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht1 : 1 < t := ht.out
      have ht_pos : 0 < t := zero_lt_one.trans ht1
      have h12 : 1 + t ≤ 2 * t := by linarith
      rw [Real.norm_eq_abs, Real.rpow_neg_one, abs_of_pos (inv_pos.mpr ht_pos)]
      dsimp [c]
      calc t⁻¹ = t / t ^ 2 := by field_simp [ht_pos.ne']
        _ = 4 * (t / (2 * t) ^ 2) := by ring
        _ ≤ 4 * (t / (1 + t) ^ 2) := by gcongr
        _ = 2 * (t * (2 * ((1 + t) ^ 2)⁻¹)) := by ring
    exact not_integrableOn_Ioi_rpow_of_neg_one_le (a := 1) (s := -1) le_rfl hpow_int
  exact ⟨hode, hpos, hlim, hnot⟩

/-- **Divergence-branch witness**: `y(t) = exp t` solves `y'' = 1 * y` on `[0, ∞)` with
`y'(0) = 1 > 0` and `y(t) → +∞`. -/
theorem sobol_witness_exp :
    let y : ℝ → ℝ := Real.exp
    let y' : ℝ → ℝ := Real.exp
    let c : ℝ → ℝ := fun _ ↦ 1
    (∀ t ≥ 0, HasDerivAt y (y' t) t ∧ HasDerivAt y' (c t * y t) t) ∧
      (∀ t ≥ 0, 0 < y t ∧ 0 < c t) ∧
      0 < y' 0 ∧ Tendsto y atTop atTop := by
  intro y y' c
  refine ⟨fun t _ ↦ ⟨Real.hasDerivAt_exp t, by simpa [c] using Real.hasDerivAt_exp t⟩,
    fun t _ ↦ ⟨Real.exp_pos t, zero_lt_one⟩, by simp [y'], Real.tendsto_exp_atTop⟩

/-- **Signed derivative integral witness**: `y(t) = 1 + exp (-t)` solves `y'' = c * y` on
`[0, ∞)` with `c(t) = exp (-t) / (1 + exp (-t)) > 0`, `y(t) → 1`, and
`∫ t in Ioi 0, |y' t| = - ∫ t in Ioi 0, y' t = y 0 - 1 = 1 ≠ 1 - y 0`. -/
theorem sobol_witness_one_add_exp_neg :
    let y : ℝ → ℝ := fun t ↦ 1 + Real.exp (-t)
    let y' : ℝ → ℝ := fun t ↦ -Real.exp (-t)
    let c : ℝ → ℝ := fun t ↦ Real.exp (-t) / (1 + Real.exp (-t))
    (∀ t ≥ 0, HasDerivAt y (y' t) t ∧ HasDerivAt y' (c t * y t) t) ∧
      (∀ t ≥ 0, 0 < y t ∧ 0 < c t) ∧
      Tendsto y atTop (𝓝 1) ∧
      (∫ t in Ioi 0, |y' t| = 1) ∧
      (- ∫ t in Ioi 0, y' t = y 0 - 1) ∧
      y 0 - 1 = 1 ∧ (1 : ℝ) - y 0 = -1 := by
  intro y y' c
  have hode : ∀ t ≥ 0, HasDerivAt y (y' t) t ∧ HasDerivAt y' (c t * y t) t := fun t _ ↦ by
    have hne : 1 + Real.exp (-t) ≠ 0 := (by positivity : 0 < 1 + Real.exp (-t)).ne'
    have hd_neg : HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using ((hasDerivAt_id t).neg).exp
    have hdy : HasDerivAt y (y' t) t := by simpa [y, y'] using hd_neg.const_add 1
    have hdy' : HasDerivAt y' (c t * y t) t := by
      have heq : -(-Real.exp (-t)) = c t * y t := by dsimp [c, y]; field_simp [hne]
      exact heq ▸ hd_neg.neg
    exact ⟨hdy, hdy'⟩
  have hpos : ∀ t ≥ 0, 0 < y t ∧ 0 < c t := fun t _ ↦
    ⟨by dsimp [y]; positivity, by dsimp [c]; positivity⟩
  have hlim : Tendsto y atTop (𝓝 1) := by
    have hdec : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    simpa [y] using tendsto_const_nhds.add hdec
  have hint := sobol_deriv_integrableOn (fun t ht ↦ (hode t ht).1) (fun t ht ↦ (hode t ht).2)
    (fun t ht ↦ (hpos t ht).1.le) (fun t ht ↦ (hpos t ht).2.le) hlim
  have hy0 : y 0 = 2 := by simp [y]; norm_num
  refine ⟨hode, hpos, hlim, ?_, hint.2.2, ?_, ?_⟩ <;> linarith [hint.2.1, hint.2.2, hy0]

end Witnesses

end ODE
