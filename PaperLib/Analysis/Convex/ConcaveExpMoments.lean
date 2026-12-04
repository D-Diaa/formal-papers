/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth Approximation and Exponential Moment Inequalities for Concave Functions

This module develops reusable one-dimensional convex analysis for nonnegative, nondecreasing,
concave functions `g : ℝ → ℝ` on `[0, ∞)`:

1. **Secant scaling and subadditivity**: `ConcaveOn.le_mul_div_of_nonneg` (`g y ≤ g x * (y / x)`
   for `0 < x ≤ y`) and linear growth `g u ≤ g 1 * (u + 1)` on `[0, ∞)`.
2. **Uniform `C¹` approximation**: every nonnegative, nondecreasing, concave function on `[0, ∞)`
   that is right-continuous at `0` can be uniformly approximated on `[0, ∞)` to arbitrary accuracy
   by a `C¹`-smooth nonnegative, nondecreasing, concave function
   (`ConcaveOn.exists_contDiffOn_uniform_approx`), constructed via shifted Steklov averaging.
3. **Exponential moment integrability and shift inequalities**: for every `m ≥ 0` and `q > 0`,
   `u ↦ g u ^ m * u ^ (q - 1) * Real.exp (-u)` is integrable on `(0, ∞)` without assuming continuity
   at `0`, and satisfies the sharp two-sided exponential moment shift bounds
   `q * ∫ g^m u^{q-1} e^{-u} ≤ ∫ g^m u^q e^{-u} ≤ (m + q) * ∫ g^m u^{q-1} e^{-u}`
   (`ConcaveOn.expMoment_lower`, `ConcaveOn.expMoment_upper`, `ConcaveOn.expMoment_ratio_bounds`).
4. **Power-step and factorial-type moment bounds**: combining supporting-line Jensen's inequality
   with the moment shift bound yields the recursive power-step inequality
   `∫ g^(m+1) u^{q-1} e^{-u} ≤ (g q / q) * ∫ g^m u^q e^{-u}` (`ConcaveOn.expMoment_succ_le`) and
   the iterated integer-power chain
   `g p ^ k * Real.exp (-p) ≤ ∫ g^k e^{-u} ≤ ∏ j ∈ Finset.Icc 1 k, g j ≤ g k ^ k`
   (`ConcaveOn.expMoment_pow_lower`, `ConcaveOn.expMoment_pow_le_prod`,
   `ConcaveOn.prod_le_pow_of_monotoneOn`, `ConcaveOn.expMoment_pow_le_pow`).
5. **Sharpness witness**: the identity function `g u = u` attains exact equality `k!` in the middle
   inequality `∫ u^k e^{-u} = ∏ j ∈ Finset.Icc 1 k, (j : ℝ)` (`ConcaveOn.expMoment_id_sharpness`).

## Main declarations

* `ConcaveOn.le_mul_div_of_nonneg`, `ConcaveOn.add_sub_le_sub_zero`
* `ConcaveOn.exists_contDiffOn_uniform_approx`
* `ConcaveOn.integrableOn_rpow_mul_rpow_mul_exp_neg`
* `ConcaveOn.expMoment_lower`, `ConcaveOn.expMoment_upper`, `ConcaveOn.expMoment_bounds`,
  `ConcaveOn.expMoment_pos`, `ConcaveOn.expMoment_ratio_bounds`
* `ConcaveOn.expMoment_succ_le`, `ConcaveOn.expMoment_natPow_succ_le`
* `ConcaveOn.expMoment_pow_lower`, `ConcaveOn.expMoment_pow_le_prod`,
  `ConcaveOn.prod_le_pow_of_monotoneOn`, `ConcaveOn.expMoment_pow_le_pow`
* `ConcaveOn.expMoment_id_sharpness`
-/

public section

open Filter MeasureTheory Set Topology
open scoped BigOperators

namespace ConcaveOn

/-! ### 1. Secant scaling, subadditivity, and Steklov smoothing -/

section BasicBounds

/-- If `g : ℝ → ℝ` is concave and nonnegative on `[0, ∞)`, then `g y ≤ g x * (y / x)` for all
`0 < x ≤ y`. -/
theorem le_mul_div_of_nonneg {g : ℝ → ℝ} (hg_conc : ConcaveOn ℝ (Ici (0 : ℝ)) g)
    (hg_nonneg : ∀ u ∈ Ici (0 : ℝ), 0 ≤ g u) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    g y ≤ g x * (y / x) := by
  have hy : 0 < y := hx.trans_le hxy
  have hconv := hg_conc.2 (show (0 : ℝ) ∈ Ici (0 : ℝ) from le_rfl)
    (show y ∈ Ici (0 : ℝ) from hy.le)
    (sub_nonneg.mpr ((div_le_one hy).mpr hxy)) (div_nonneg hx.le hy.le) (sub_add_cancel 1 _)
  have harg : (1 - x / y) • (0 : ℝ) + (x / y) • y = x := by
    simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ hy.ne']
  rw [harg] at hconv
  have hg0 : 0 ≤ g 0 := hg_nonneg 0 le_rfl
  have h1 : (x / y) * g y ≤ g x := by
    have h0 : 0 ≤ (1 - x / y) * g 0 := mul_nonneg (sub_nonneg.mpr ((div_le_one hy).mpr hxy)) hg0
    simp only [smul_eq_mul] at hconv
    linarith
  have := mul_le_mul_of_nonneg_right h1 (div_nonneg hy.le hx.le)
  calc g y = (x / y) * g y * (y / x) := by field_simp [hx.ne', hy.ne']
    _ ≤ g x * (y / x) := this

/-- Increment subadditivity for a concave function on `[0, ∞)`:
`g (u + h) - g u ≤ g h - g 0` for all `u ≥ 0` and `h ≥ 0`. -/
theorem add_sub_le_sub_zero {g : ℝ → ℝ} (hg_conc : ConcaveOn ℝ (Ici (0 : ℝ)) g)
    {u h : ℝ} (hu : 0 ≤ u) (hh : 0 ≤ h) :
    g (u + h) - g u ≤ g h - g 0 := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp
  rcases eq_or_lt_of_le hh with rfl | hh_pos
  · simp
  have hs : 0 < u + h := add_pos hu_pos hh_pos
  have ha : 0 ≤ u / (u + h) := div_nonneg hu hs.le
  have hb : 0 ≤ h / (u + h) := div_nonneg hh hs.le
  have hab : u / (u + h) + h / (u + h) = 1 := by
    rw [← add_div, div_self hs.ne']
  have h1 := hg_conc.2 (show (0 : ℝ) ∈ Ici (0 : ℝ) from le_rfl)
    (show u + h ∈ Ici (0 : ℝ) from hs.le) hb ha (by linarith)
  have h2 := hg_conc.2 (show (0 : ℝ) ∈ Ici (0 : ℝ) from le_rfl)
    (show u + h ∈ Ici (0 : ℝ) from hs.le) ha hb hab
  have harg1 : (h / (u + h)) • (0 : ℝ) + (u / (u + h)) • (u + h) = u := by
    simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ hs.ne']
  have harg2 : (u / (u + h)) • (0 : ℝ) + (h / (u + h)) • (u + h) = h := by
    simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ hs.ne']
  rw [harg1] at h1
  rw [harg2] at h2
  simp only [smul_eq_mul] at h1 h2
  have hsum : g 0 + g (u + h) ≤ g u + g h := by
    have : (h / (u + h) + u / (u + h)) * g 0 + (u / (u + h) + h / (u + h)) * g (u + h)
        ≤ g u + g h := by linarith
    rw [add_comm (h / (u + h)) (u / (u + h)), hab, one_mul, one_mul] at this
    exact this
  linarith

/-- Linear growth bound `g u ≤ g 1 * (u + 1)` on `[0, ∞)` for nonnegative, nondecreasing,
concave `g`. -/
private lemma le_apply_one_mul_add_one {g : ℝ → ℝ} (hg_conc : ConcaveOn ℝ (Ici (0 : ℝ)) g)
    (hg_nonneg : ∀ u ∈ Ici (0 : ℝ), 0 ≤ g u) (hg_mono : MonotoneOn g (Ici (0 : ℝ)))
    {u : ℝ} (hu : 0 ≤ u) :
    g u ≤ g 1 * (u + 1) := by
  have hg1 : 0 ≤ g 1 := hg_nonneg 1 zero_le_one
  rcases le_or_gt u 1 with hu1 | hu1
  · have hgu : g u ≤ g 1 := hg_mono hu zero_le_one hu1
    nlinarith
  · have hgu := hg_conc.le_mul_div_of_nonneg hg_nonneg zero_lt_one hu1.le
    rw [div_one] at hgu
    nlinarith

/-- Shifted Steklov average `u ↦ δ⁻¹ * ∫ t in (u + δ)..(u + 2 * δ), g t`. -/
private noncomputable def shiftedSteklov (g : ℝ → ℝ) (δ u : ℝ) : ℝ :=
  δ⁻¹ * ∫ t in (u + δ)..(u + 2 * δ), g t

private lemma continuousOn_Ioi_of_concaveOn_Ici {g : ℝ → ℝ}
    (hg_conc : ConcaveOn ℝ (Ici (0 : ℝ)) g) : ContinuousOn g (Ioi (0 : ℝ)) := by
  have h := hg_conc.continuousOn_interior
  rwa [interior_Ici] at h

private lemma uIcc_subset_Ioi_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    uIcc a b ⊆ Ioi (0 : ℝ) := fun _ hx ↦ lt_of_lt_of_le (lt_min ha hb) hx.1

private lemma shiftedSteklov_eq_sub_integral {g : ℝ → ℝ}
    (hg_conc : ConcaveOn ℝ (Ici (0 : ℝ)) g) {δ u : ℝ} (hδ : 0 < δ) (hu : -δ < u) :
    shiftedSteklov g δ u =
      δ⁻¹ * ((∫ t in δ..(u + 2 * δ), g t) - ∫ t in δ..(u + δ), g t) := by
  unfold shiftedSteklov
  have hcont : ContinuousOn g (Ioi (0 : ℝ)) := continuousOn_Ioi_of_concaveOn_Ici hg_conc
  have h1 : IntervalIntegrable g volume δ (u + δ) :=
    (hcont.mono (uIcc_subset_Ioi_of_pos hδ (by linarith))).intervalIntegrable
  have h2 : IntervalIntegrable g volume (u + δ) (u + 2 * δ) :=
    (hcont.mono (uIcc_subset_Ioi_of_pos (by linarith) (by linarith))).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, add_sub_cancel_left]

private lemma hasDerivAt_shiftedSteklov {g : ℝ → ℝ}
    (hg_conc : ConcaveOn ℝ (Ici (0 : ℝ)) g) {δ u : ℝ} (hδ : 0 < δ) (hu : -δ < u) :
    HasDerivAt (shiftedSteklov g δ) (δ⁻¹ * (g (u + 2 * δ) - g (u + δ))) u := by
  have hcont : ContinuousOn g (Ioi (0 : ℝ)) := continuousOn_Ioi_of_concaveOn_Ici hg_conc
  have hu2 : u + 2 * δ ∈ Ioi (0 : ℝ) := by simp only [mem_Ioi]; linarith
  have hu1 : u + δ ∈ Ioi (0 : ℝ) := by simp only [mem_Ioi]; linarith
  have hF2 : HasDerivAt (fun x ↦ ∫ t in δ..(x + 2 * δ), g t) (g (u + 2 * δ)) u := by
    have hI : IntervalIntegrable g volume δ (u + 2 * δ) :=
      (hcont.mono (uIcc_subset_Ioi_of_pos hδ hu2)).intervalIntegrable
    have hmeas : StronglyMeasurableAtFilter g (𝓝 (u + 2 * δ)) volume :=
      hcont.stronglyMeasurableAtFilter isOpen_Ioi (u + 2 * δ) hu2
    have hc : ContinuousAt g (u + 2 * δ) := hcont.continuousAt (isOpen_Ioi.mem_nhds hu2)
    have hbase := intervalIntegral.integral_hasDerivAt_right hI hmeas hc
    have hcomp := hbase.comp u ((hasDerivAt_id u).add_const (2 * δ))
    simpa only [Function.comp_def, id_eq, mul_one] using hcomp
  have hF1 : HasDerivAt (fun x ↦ ∫ t in δ..(x + δ), g t) (g (u + δ)) u := by
    have hI : IntervalIntegrable g volume δ (u + δ) :=
      (hcont.mono (uIcc_subset_Ioi_of_pos hδ hu1)).intervalIntegrable
    have hmeas : StronglyMeasurableAtFilter g (𝓝 (u + δ)) volume :=
      hcont.stronglyMeasurableAtFilter isOpen_Ioi (u + δ) hu1
    have hc : ContinuousAt g (u + δ) := hcont.continuousAt (isOpen_Ioi.mem_nhds hu1)
    have hbase := intervalIntegral.integral_hasDerivAt_right hI hmeas hc
    have hcomp := hbase.comp u ((hasDerivAt_id u).add_const δ)
    simpa only [Function.comp_def, id_eq, mul_one] using hcomp
  have hdiff : HasDerivAt (fun x ↦ δ⁻¹ * ((∫ t in δ..(x + 2 * δ), g t) -
      ∫ t in δ..(x + δ), g t)) (δ⁻¹ * (g (u + 2 * δ) - g (u + δ))) u :=
    (hF2.sub hF1).const_mul δ⁻¹
  refine hdiff.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hu] with x hx
  exact shiftedSteklov_eq_sub_integral hg_conc hδ hx

private lemma contDiffOn_shiftedSteklov {g : ℝ → ℝ}
    (hg_conc : ConcaveOn ℝ (Ici (0 : ℝ)) g) {δ : ℝ} (hδ : 0 < δ) :
    ContDiffOn ℝ 1 (shiftedSteklov g δ) (Ioi (-δ)) := by
  rw [contDiffOn_one_iff_derivWithin isOpen_Ioi.uniqueDiffOn]
  refine ⟨fun u hu ↦
    (hasDerivAt_shiftedSteklov hg_conc hδ hu).differentiableAt.differentiableWithinAt, ?_⟩
  have hcont : ContinuousOn g (Ioi (0 : ℝ)) := continuousOn_Ioi_of_concaveOn_Ici hg_conc
  have hderiv_eq : EqOn (derivWithin (shiftedSteklov g δ) (Ioi (-δ)))
      (fun u ↦ δ⁻¹ * (g (u + 2 * δ) - g (u + δ))) (Ioi (-δ)) := fun u hu ↦ by
    rw [derivWithin_of_isOpen isOpen_Ioi hu]
    exact (hasDerivAt_shiftedSteklov hg_conc hδ hu).deriv
  refine ContinuousOn.congr ?_ hderiv_eq
  have h1 : ContinuousOn (fun u ↦ g (u + 2 * δ)) (Ioi (-δ)) :=
    hcont.comp (continuous_id.add continuous_const).continuousOn
      (fun u hu ↦ by simp only [mem_Ioi] at hu ⊢; linarith)
  have h2 : ContinuousOn (fun u ↦ g (u + δ)) (Ioi (-δ)) :=
    hcont.comp (continuous_id.add continuous_const).continuousOn
      (fun u hu ↦ by simp only [mem_Ioi] at hu ⊢; linarith)
  exact continuousOn_const.mul (h1.sub h2)

private lemma shiftedSteklov_eq_zero_delta {g : ℝ → ℝ} (δ u : ℝ) :
    shiftedSteklov g δ u = δ⁻¹ * ∫ s in (0 : ℝ)..δ, g (u + δ + s) := by
  unfold shiftedSteklov
  rw [intervalIntegral.integral_comp_add_left (f := g) (u + δ)]
  congr 2 <;> ring

private lemma shiftedSteklov_nonneg {g : ℝ → ℝ}
    (hg_nonneg : ∀ u ∈ Ici (0 : ℝ), 0 ≤ g u) {δ u : ℝ} (hδ : 0 < δ) (hu : 0 ≤ u) :
    0 ≤ shiftedSteklov g δ u := by
  rw [shiftedSteklov_eq_zero_delta]
  refine mul_nonneg (inv_nonneg.mpr hδ.le) ?_
  refine intervalIntegral.integral_nonneg hδ.le fun s hs ↦ ?_
  exact hg_nonneg (u + δ + s) (show (0 : ℝ) ≤ u + δ + s by linarith [hs.1])

private lemma intervalIntegrable_shifted {g : ℝ → ℝ} (hg_conc : ConcaveOn ℝ (Ici (0 : ℝ)) g)
    {δ w : ℝ} (hδ : 0 < δ) (hw : 0 ≤ w) :
    IntervalIntegrable (fun s ↦ g (w + δ + s)) volume 0 δ := by
  have hcont : ContinuousOn g (Ioi (0 : ℝ)) := continuousOn_Ioi_of_concaveOn_Ici hg_conc
  refine (ContinuousOn.comp hcont
    (continuous_const.add continuous_id).continuousOn ?_).intervalIntegrable
  intro s hs
  rw [uIcc_of_le hδ.le] at hs
  change 0 < w + δ + s
  linarith [hs.1]

private lemma shiftedSteklov_mono {g : ℝ → ℝ} (hg_conc : ConcaveOn ℝ (Ici (0 : ℝ)) g)
    (hg_mono : MonotoneOn g (Ici (0 : ℝ))) {δ : ℝ} (hδ : 0 < δ) :
    MonotoneOn (shiftedSteklov g δ) (Ici (0 : ℝ)) := by
  intro u hu v hv huv
  rw [shiftedSteklov_eq_zero_delta, shiftedSteklov_eq_zero_delta]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hδ.le)
  refine intervalIntegral.integral_mono_on hδ.le
    (intervalIntegrable_shifted hg_conc hδ hu)
    (intervalIntegrable_shifted hg_conc hδ hv) fun s hs ↦ ?_
  have hu' : 0 ≤ u := hu
  have hv' : 0 ≤ v := hv
  exact hg_mono (show (0 : ℝ) ≤ u + δ + s by linarith [hs.1])
    (show (0 : ℝ) ≤ v + δ + s by linarith [hs.1]) (by linarith)

private lemma shiftedSteklov_concaveOn {g : ℝ → ℝ} (hg_conc : ConcaveOn ℝ (Ici (0 : ℝ)) g)
    {δ : ℝ} (hδ : 0 < δ) :
    ConcaveOn ℝ (Ici (0 : ℝ)) (shiftedSteklov g δ) := by
  refine ⟨convex_Ici 0, fun u hu v hv a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rw [shiftedSteklov_eq_zero_delta, shiftedSteklov_eq_zero_delta, shiftedSteklov_eq_zero_delta]
  have hint_u := intervalIntegrable_shifted hg_conc hδ hu
  have hint_v := intervalIntegrable_shifted hg_conc hδ hv
  have hcomb : a * (δ⁻¹ * ∫ s in (0 : ℝ)..δ, g (u + δ + s)) +
      b * (δ⁻¹ * ∫ s in (0 : ℝ)..δ, g (v + δ + s)) =
      δ⁻¹ * ∫ s in (0 : ℝ)..δ, (a * g (u + δ + s) + b * g (v + δ + s)) := by
    rw [intervalIntegral.integral_add (hint_u.const_mul a) (hint_v.const_mul b),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  rw [hcomb]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hδ.le)
  have hu' : 0 ≤ u := hu
  have hv' : 0 ≤ v := hv
  have huab : 0 ≤ a * u + b * v := by nlinarith
  refine intervalIntegral.integral_mono_on hδ.le
    ((hint_u.const_mul a).add (hint_v.const_mul b))
    (intervalIntegrable_shifted hg_conc hδ huab) fun s hs ↦ ?_
  have hc := hg_conc.2 (show (0 : ℝ) ≤ u + δ + s by linarith [hs.1])
    (show (0 : ℝ) ≤ v + δ + s by linarith [hs.1]) ha hb hab
  simp only [smul_eq_mul] at hc
  have harg : a * (u + δ + s) + b * (v + δ + s) = a * u + b * v + δ + s := by
    calc a * (u + δ + s) + b * (v + δ + s) = a * u + b * v + (a + b) * (δ + s) := by ring
      _ = a * u + b * v + δ + s := by rw [hab, one_mul]; ring
  rwa [harg] at hc

private lemma shiftedSteklov_bounds {g : ℝ → ℝ} (hg_conc : ConcaveOn ℝ (Ici (0 : ℝ)) g)
    (hg_mono : MonotoneOn g (Ici (0 : ℝ))) {δ u : ℝ} (hδ : 0 < δ) (hu : 0 ≤ u) :
    g u ≤ shiftedSteklov g δ u ∧ shiftedSteklov g δ u ≤ g (u + 2 * δ) := by
  have hint := intervalIntegrable_shifted hg_conc hδ hu
  rw [shiftedSteklov_eq_zero_delta]
  constructor
  · have hle : ∫ _ in (0 : ℝ)..δ, g u ≤ ∫ s in (0 : ℝ)..δ, g (u + δ + s) :=
      intervalIntegral.integral_mono_on hδ.le intervalIntegrable_const hint fun s hs ↦
        hg_mono hu (show (0 : ℝ) ≤ u + δ + s by linarith [hs.1]) (by linarith [hs.1])
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
    have := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hδ.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hδ.ne', one_mul] at this
  · have hle : ∫ s in (0 : ℝ)..δ, g (u + δ + s) ≤ ∫ _ in (0 : ℝ)..δ, g (u + 2 * δ) :=
      intervalIntegral.integral_mono_on hδ.le hint intervalIntegrable_const fun s hs ↦
        hg_mono (show (0 : ℝ) ≤ u + δ + s by linarith [hs.1])
          (show (0 : ℝ) ≤ u + 2 * δ by linarith [hs.2]) (by linarith [hs.2])
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
    have := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hδ.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hδ.ne', one_mul] at this

/-- Every nonnegative, nondecreasing, concave function `g : ℝ → ℝ` on `[0, ∞)` that is
right-continuous at `0` can be uniformly approximated on `[0, ∞)` to any accuracy `ε > 0` by a
`C¹`-smooth nonnegative, nondecreasing, concave function `g' : ℝ → ℝ`. -/
theorem exists_contDiffOn_uniform_approx {g : ℝ → ℝ}
    (hg_nonneg : ∀ u ∈ Ici (0 : ℝ), 0 ≤ g u) (hg_mono : MonotoneOn g (Ici (0 : ℝ)))
    (hg_conc : ConcaveOn ℝ (Ici (0 : ℝ)) g) (hg_cont0 : ContinuousWithinAt g (Ici (0 : ℝ)) 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g' : ℝ → ℝ, ContDiffOn ℝ 1 g' (Ici (0 : ℝ)) ∧
      (∀ u ∈ Ici (0 : ℝ), 0 ≤ g' u) ∧
      MonotoneOn g' (Ici (0 : ℝ)) ∧
      ConcaveOn ℝ (Ici (0 : ℝ)) g' ∧
      ∀ u ∈ Ici (0 : ℝ), |g' u - g u| ≤ ε := by
  have hlim : Tendsto g (𝓝[Ici (0 : ℝ)] (0 : ℝ)) (𝓝 (g 0)) := hg_cont0
  rw [Metric.tendsto_nhdsWithin_nhds] at hlim
  obtain ⟨r, hr_pos, hr⟩ := hlim ε hε
  let δ : ℝ := r / 4
  have hδ : 0 < δ := by positivity
  have h2δ_bound : g (2 * δ) - g 0 ≤ ε := by
    have hdist : dist (2 * δ) 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity : 0 < 2 * δ)]
      dsimp only [δ]
      linarith
    have h := hr (show (0 : ℝ) ≤ 2 * δ by positivity) hdist
    rw [Real.dist_eq] at h
    exact (le_abs_self _).trans h.le
  refine ⟨shiftedSteklov g δ, ?_, fun u hu ↦ shiftedSteklov_nonneg hg_nonneg hδ hu,
    shiftedSteklov_mono hg_conc hg_mono hδ, shiftedSteklov_concaveOn hg_conc hδ, fun u hu ↦ ?_⟩
  · exact (contDiffOn_shiftedSteklov hg_conc hδ).mono (fun x hx ↦ by
      simp only [mem_Ici, mem_Ioi] at hx ⊢; linarith)
  · obtain ⟨hlo, hhi⟩ := shiftedSteklov_bounds hg_conc hg_mono hδ hu
    have hsub := add_sub_le_sub_zero hg_conc hu (by positivity : 0 ≤ 2 * δ)
    rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
    linarith

end BasicBounds

/-! ### 2. Integrability and exponential moment shift bounds -/

section ExpMomentShift

/-- For any nonnegative, nondecreasing, concave `g : ℝ → ℝ` on `[0, ∞)` and any `m ≥ 0`, `q > 0`,
the weighted exponential moment integrand `u ↦ g u ^ m * u ^ (q - 1) * exp (-u)` is integrable on
`(0, ∞)`. -/
theorem integrableOn_rpow_mul_rpow_mul_exp_neg {g : ℝ → ℝ}
    (hg_nonneg : ∀ u ∈ Ici (0 : ℝ), 0 ≤ g u) (hg_mono : MonotoneOn g (Ici (0 : ℝ)))
    (hg_conc : ConcaveOn ℝ (Ici (0 : ℝ)) g) {m q : ℝ} (hm : 0 ≤ m) (hq : 0 < q) :
    IntegrableOn (fun u : ℝ ↦ g u ^ m * u ^ (q - 1) * Real.exp (-u)) (Ioi (0 : ℝ)) := by
  have hcont_g : ContinuousOn g (Ioi (0 : ℝ)) := continuousOn_Ioi_of_concaveOn_Ici hg_conc
  have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ g u ^ m * u ^ (q - 1) * Real.exp (-u))
      (volume.restrict (Ioi (0 : ℝ))) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ((hcont_g.rpow_const fun u _ ↦ Or.inr hm).mul ?_).mul
      (Real.continuous_exp.comp continuous_neg).continuousOn
    exact continuousOn_id.rpow_const fun u hu ↦ Or.inl (ne_of_gt hu)
  have hint1 : IntegrableOn (fun u : ℝ ↦ u ^ (q - 1) * Real.exp (-u)) (Ioi (0 : ℝ)) := by
    simpa only [Real.rpow_one] using
      integrableOn_rpow_mul_exp_neg_rpow (p := 1) (s := q - 1) (by linarith) zero_lt_one
  have hint2 : IntegrableOn (fun u : ℝ ↦ u ^ (m + q - 1) * Real.exp (-u)) (Ioi (0 : ℝ)) := by
    simpa only [Real.rpow_one] using
      integrableOn_rpow_mul_exp_neg_rpow (p := 1) (s := m + q - 1) (by linarith) zero_lt_one
  let C : ℝ := (g 1 * 2) ^ m
  have hdom : IntegrableOn
      (fun u : ℝ ↦ C * (u ^ (q - 1) * Real.exp (-u) + u ^ (m + q - 1) * Real.exp (-u)))
      (Ioi (0 : ℝ)) := (hint1.add hint2).const_mul C
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 < u := hu
  have hgu_nn : 0 ≤ g u := hg_nonneg u hu0.le
  have hg1_nn : 0 ≤ g 1 := hg_nonneg 1 zero_le_one
  have hgu_le : g u ≤ g 1 * (u + 1) := le_apply_one_mul_add_one hg_conc hg_nonneg hg_mono hu0.le
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hpow : g u ^ m ≤ C * (1 + u ^ m) := by
    have hmax : u + 1 ≤ 2 * max 1 u := by
      rcases le_total 1 u with h1u | hu1
      · rw [max_eq_right h1u]; linarith
      · rw [max_eq_left hu1]; linarith
    have h1 : g u ≤ (g 1 * 2) * max 1 u := by nlinarith
    calc g u ^ m ≤ ((g 1 * 2) * max 1 u) ^ m := Real.rpow_le_rpow hgu_nn h1 hm
      _ = C * (max 1 u) ^ m := Real.mul_rpow (by positivity) (by positivity)
      _ ≤ C * (1 + u ^ m) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rcases le_total 1 u with h1u | hu1
        · rw [max_eq_right h1u]; linarith
        · rw [max_eq_left hu1, Real.one_rpow]; linarith [Real.rpow_nonneg hu0.le m]
  have hadd : u ^ m * u ^ (q - 1) = u ^ (m + q - 1) := by
    rw [← Real.rpow_add hu0]; congr 1; ring
  calc g u ^ m * u ^ (q - 1) * Real.exp (-u)
      ≤ C * (1 + u ^ m) * u ^ (q - 1) * Real.exp (-u) := by gcongr
    _ = C * (u ^ (q - 1) * Real.exp (-u) + (u ^ m * u ^ (q - 1)) * Real.exp (-u)) := by ring
    _ = C * (u ^ (q - 1) * Real.exp (-u) + u ^ (m + q - 1) * Real.exp (-u)) := by rw [hadd]

/-- Integration-by-parts identity for weighted exponential moments of a strictly positive `C¹`
nondecreasing concave function on `[0, ∞)`. -/
private lemma expMoment_ibp_of_pos_contDiffOn {h : ℝ → ℝ}
    (hh_pos : ∀ u ∈ Ici (0 : ℝ), 0 < h u) (hh_mono : MonotoneOn h (Ici (0 : ℝ)))
    (hh_conc : ConcaveOn ℝ (Ici (0 : ℝ)) h) (hh_c1 : ContDiffOn ℝ 1 h (Ioi (0 : ℝ)))
    (hh_diff : ∀ u ∈ Ioi (0 : ℝ), DifferentiableAt ℝ h u)
    (hderiv_nonneg : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ deriv h u)
    (hderiv_le : ∀ u ∈ Ioi (0 : ℝ), deriv h u ≤ h u / u)
    {m q : ℝ} (hm : 0 ≤ m) (hq : 0 < q) :
    IntegrableOn (fun x ↦ m * h x ^ (m - 1) * deriv h x * x ^ q * Real.exp (-x)) (Ioi (0 : ℝ)) ∧
      ∫ x in Ioi (0 : ℝ), h x ^ m * x ^ q * Real.exp (-x) =
        (∫ x in Ioi (0 : ℝ), m * h x ^ (m - 1) * deriv h x * x ^ q * Real.exp (-x)) +
          q * ∫ x in Ioi (0 : ℝ), h x ^ m * x ^ (q - 1) * Real.exp (-x) := by
  have hh_nonneg : ∀ u ∈ Ici (0 : ℝ), 0 ≤ h u := fun u hu ↦ (hh_pos u hu).le
  let U : ℝ → ℝ := fun x ↦ h x ^ m * x ^ q
  let U' : ℝ → ℝ := fun x ↦
    m * h x ^ (m - 1) * deriv h x * x ^ q + h x ^ m * (q * x ^ (q - 1))
  let V : ℝ → ℝ := fun x ↦ -Real.exp (-x)
  let V' : ℝ → ℝ := fun x ↦ Real.exp (-x)
  have hU_deriv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt U (U' x) x := fun x hx ↦ by
    have h1 : HasDerivAt (fun t ↦ h t ^ m) (m * h x ^ (m - 1) * deriv h x) x := by
      have hrp := Real.hasDerivAt_rpow_const (x := h x) (p := m) (Or.inl (hh_pos x hx.le).ne')
      have hcomp := hrp.comp x (hh_diff x hx).hasDerivAt
      simpa only [Function.comp_def, mul_comm, mul_assoc, mul_left_comm] using hcomp
    have h2 : HasDerivAt (fun t ↦ t ^ q) (q * x ^ (q - 1)) x := by
      simpa using Real.hasDerivAt_rpow_const (p := q) (Or.inl (ne_of_gt hx))
    exact h1.mul h2
  have hV_deriv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt V (V' x) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
      have hcomp := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg
      simpa only [Function.comp_def, Pi.neg_apply, id_eq, mul_neg_one] using hcomp
    simpa only [V, V', neg_neg] using h1.fun_neg
  have hint_q1 : IntegrableOn (fun x ↦ h x ^ m * x ^ (q - 1) * Real.exp (-x)) (Ioi (0 : ℝ)) :=
    hh_conc.integrableOn_rpow_mul_rpow_mul_exp_neg hh_nonneg hh_mono hm hq
  have hint_q : IntegrableOn (fun x ↦ h x ^ m * x ^ q * Real.exp (-x)) (Ioi (0 : ℝ)) := by
    simpa only [add_sub_cancel_right] using
      hh_conc.integrableOn_rpow_mul_rpow_mul_exp_neg hh_nonneg hh_mono hm
        (by linarith : 0 < q + 1)
  have hint_term1 : IntegrableOn
      (fun x ↦ m * h x ^ (m - 1) * deriv h x * x ^ q * Real.exp (-x)) (Ioi (0 : ℝ)) := by
    have hmeas : AEStronglyMeasurable
        (fun x ↦ m * h x ^ (m - 1) * deriv h x * x ^ q * Real.exp (-x))
        (volume.restrict (Ioi (0 : ℝ))) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      have hc_h : ContinuousOn h (Ioi (0 : ℝ)) := hh_c1.continuousOn
      have hc_dh : ContinuousOn (deriv h) (Ioi (0 : ℝ)) :=
        (((contDiffOn_one_iff_derivWithin isOpen_Ioi.uniqueDiffOn).mp hh_c1).2).congr
          fun x hx ↦ (derivWithin_of_isOpen isOpen_Ioi hx).symm
      exact (((continuousOn_const.mul
        (hc_h.rpow_const fun x hx ↦ Or.inl (hh_pos x hx.le).ne')).mul hc_dh).mul
        (continuousOn_id.rpow_const fun x hx ↦ Or.inl (ne_of_gt hx))).mul
        (Real.continuous_exp.comp continuous_neg).continuousOn
    refine (hint_q1.const_mul m).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx_pos : 0 < x := hx
    have hdh_nn : 0 ≤ deriv h x := hderiv_nonneg x hx
    have hdh_le : deriv h x ≤ h x / x := hderiv_le x hx
    have hhx : 0 < h x := hh_pos x hx_pos.le
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hhm : h x ^ (m - 1) * h x = h x ^ m := by
      rw [← Real.rpow_add_one hhx.ne', sub_add_cancel]
    have hxq : x ^ q / x = x ^ (q - 1) := by rw [Real.rpow_sub hx_pos, Real.rpow_one]
    calc m * h x ^ (m - 1) * deriv h x * x ^ q * Real.exp (-x)
        ≤ m * h x ^ (m - 1) * (h x / x) * x ^ q * Real.exp (-x) := by gcongr
      _ = m * (h x ^ (m - 1) * h x) * (x ^ q / x) * Real.exp (-x) := by ring
      _ = m * (h x ^ m * x ^ (q - 1) * Real.exp (-x)) := by rw [hhm, hxq]; ring
  have hU'V : IntegrableOn (U' * V) (Ioi (0 : ℝ)) := by
    have heq : (U' * V) = fun x ↦
        -(m * h x ^ (m - 1) * deriv h x * x ^ q * Real.exp (-x) +
          q * (h x ^ m * x ^ (q - 1) * Real.exp (-x))) := by
      ext x; simp only [Pi.mul_apply, U', V]; ring
    rw [heq]
    exact (hint_term1.add (hint_q1.const_mul q)).neg
  have hzero : Tendsto (U * V) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun x ↦ h 1 ^ m * x ^ q) ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
      have hx_pos : 0 < x := hx.1
      have hhx_nn : 0 ≤ h x := hh_nonneg x hx_pos.le
      simp only [Pi.mul_apply, U, V, Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_pos (Real.exp_pos _), abs_of_nonneg (Real.rpow_nonneg hhx_nn _),
        abs_of_nonneg (Real.rpow_nonneg hx_pos.le _)]
      have h1 : h x ^ m ≤ h 1 ^ m :=
        Real.rpow_le_rpow hhx_nn (hh_mono hx_pos.le zero_le_one hx.2.le) hm
      have h2 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      calc h x ^ m * x ^ q * Real.exp (-x) ≤ h x ^ m * x ^ q * 1 := by gcongr
        _ = h x ^ m * x ^ q := mul_one _
        _ ≤ h 1 ^ m * x ^ q := by gcongr
    · have hpow : Tendsto (fun x : ℝ ↦ x ^ q) (𝓝[>] 0) (𝓝 0) := by
        simpa [Real.zero_rpow hq.ne'] using
          (Real.continuousAt_rpow_const 0 q (Or.inr hq.le)).continuousWithinAt.tendsto
      simpa [mul_zero] using hpow.const_mul (h 1 ^ m)
  have hinfty : Tendsto (U * V) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun x ↦ (2 * h 1) ^ m * (x ^ (m + q) * Real.exp (-x))) ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hx_pos : 0 < x := zero_lt_one.trans_le hx
      have hh1_nn : 0 ≤ h 1 := hh_nonneg 1 zero_le_one
      simp only [Pi.mul_apply, U, V, Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_pos (Real.exp_pos _), abs_of_nonneg (Real.rpow_nonneg (hh_nonneg x hx_pos.le) _),
        abs_of_nonneg (Real.rpow_nonneg hx_pos.le _)]
      have hle : h x ≤ (2 * h 1) * x := by
        have := hh_conc.le_mul_div_of_nonneg hh_nonneg zero_lt_one hx
        rw [div_one] at this; nlinarith
      have hpow : h x ^ m ≤ (2 * h 1) ^ m * x ^ m :=
        (Real.rpow_le_rpow (hh_nonneg x hx_pos.le) hle hm).trans_eq
          (Real.mul_rpow (by positivity) hx_pos.le)
      calc h x ^ m * x ^ q * Real.exp (-x)
          ≤ (2 * h 1) ^ m * x ^ m * x ^ q * Real.exp (-x) := by gcongr
        _ = (2 * h 1) ^ m * ((x ^ m * x ^ q) * Real.exp (-x)) := by ring
        _ = (2 * h 1) ^ m * (x ^ (m + q) * Real.exp (-x)) := by rw [Real.rpow_add hx_pos]
    · have hdecay : Tendsto (fun x : ℝ ↦ x ^ (m + q) * Real.exp (-x)) atTop (𝓝 0) := by
        simpa [one_mul] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (m + q) 1 zero_lt_one
      simpa [mul_zero] using hdecay.const_mul ((2 * h 1) ^ m)
  refine ⟨hint_term1, ?_⟩
  have hibp := integral_Ioi_mul_deriv_eq_deriv_mul hU_deriv hV_deriv hint_q hU'V hzero hinfty
  have h1 : ∫ x in Ioi (0 : ℝ), U x * V' x = - ∫ x in Ioi (0 : ℝ), U' x * V x := by
    simpa using hibp
  have h2 : (fun x ↦ U' x * V x) = fun x ↦
      -(m * h x ^ (m - 1) * deriv h x * x ^ q * Real.exp (-x) +
        q * (h x ^ m * x ^ (q - 1) * Real.exp (-x))) := by
    ext x; simp only [U', V]; ring
  rwa [h2, integral_neg, neg_neg, integral_add hint_term1 (hint_q1.const_mul q),
    integral_const_mul] at h1

/-- Integration-by-parts bounds for a strictly positive `C¹` nondecreasing concave function on
`[0, ∞)`. -/
private lemma expMoment_bounds_of_pos_contDiffOn {h : ℝ → ℝ}
    (hh_pos : ∀ u ∈ Ici (0 : ℝ), 0 < h u) (hh_mono : MonotoneOn h (Ici (0 : ℝ)))
    (hh_conc : ConcaveOn ℝ (Ici (0 : ℝ)) h) (hh_c1 : ContDiffOn ℝ 1 h (Ioi (0 : ℝ)))
    {m q : ℝ} (hm : 0 ≤ m) (hq : 0 < q) :
    q * ∫ u in Ioi (0 : ℝ), h u ^ m * u ^ (q - 1) * Real.exp (-u) ≤
        ∫ u in Ioi (0 : ℝ), h u ^ m * u ^ q * Real.exp (-u) ∧
      ∫ u in Ioi (0 : ℝ), h u ^ m * u ^ q * Real.exp (-u) ≤
        (m + q) * ∫ u in Ioi (0 : ℝ), h u ^ m * u ^ (q - 1) * Real.exp (-u) := by
  have hh_nonneg : ∀ u ∈ Ici (0 : ℝ), 0 ≤ h u := fun u hu ↦ (hh_pos u hu).le
  have hh_diff : ∀ u ∈ Ioi (0 : ℝ), DifferentiableAt ℝ h u := fun u hu ↦
    (hh_c1.differentiableOn one_ne_zero u hu).differentiableAt (isOpen_Ioi.mem_nhds hu)
  have hderiv_nonneg : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ deriv h u := fun u hu ↦ by
    have hslope : ∀ y ∈ Ioi u, 0 ≤ slope h u y := fun y hy ↦ by
      rw [slope_def_field]
      exact div_nonneg (sub_nonneg.mpr (hh_mono hu.le (hu.trans hy).le hy.le))
        (sub_pos.mpr hy).le
    have hlim : Tendsto (slope h u) (𝓝[>] u) (𝓝 (deriv h u)) :=
      (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
        (hh_diff u hu).hasDerivAt.hasDerivWithinAt
    exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall hslope)
  have hderiv_le : ∀ u ∈ Ioi (0 : ℝ), deriv h u ≤ h u / u := fun u hu ↦ by
    have hle := hh_conc.deriv_le_slope (show (0 : ℝ) ∈ Ici (0 : ℝ) from le_rfl) hu.le hu
      (hh_diff u hu)
    rw [slope_def_field, sub_zero] at hle
    have hh0 : 0 ≤ h 0 := hh_nonneg 0 le_rfl
    exact hle.trans (div_le_div_of_nonneg_right (by linarith) hu.le)
  have hint_q1 : IntegrableOn (fun x ↦ h x ^ m * x ^ (q - 1) * Real.exp (-x)) (Ioi (0 : ℝ)) :=
    hh_conc.integrableOn_rpow_mul_rpow_mul_exp_neg hh_nonneg hh_mono hm hq
  obtain ⟨hint_term1, hibp_eq⟩ := expMoment_ibp_of_pos_contDiffOn hh_pos hh_mono hh_conc hh_c1
    hh_diff hderiv_nonneg hderiv_le hm hq
  rw [hibp_eq]
  constructor
  · have hnn : 0 ≤ ∫ x in Ioi (0 : ℝ),
        m * h x ^ (m - 1) * deriv h x * x ^ q * Real.exp (-x) := by
      refine setIntegral_nonneg measurableSet_Ioi fun x hx ↦ ?_
      have hx_pos : 0 < x := hx
      have := hderiv_nonneg x hx
      have := (hh_pos x hx_pos.le).le
      positivity
    linarith
  · have hup : ∫ x in Ioi (0 : ℝ), m * h x ^ (m - 1) * deriv h x * x ^ q * Real.exp (-x) ≤
        m * ∫ x in Ioi (0 : ℝ), h x ^ m * x ^ (q - 1) * Real.exp (-x) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hint_term1 (hint_q1.const_mul m) measurableSet_Ioi fun x hx ↦ ?_
      have hx_pos : 0 < x := hx
      have hdh_le : deriv h x ≤ h x / x := hderiv_le x hx
      have hhx : 0 < h x := hh_pos x hx_pos.le
      have hhm : h x ^ (m - 1) * h x = h x ^ m := by
        rw [← Real.rpow_add_one hhx.ne', sub_add_cancel]
      have hxq : x ^ q / x = x ^ (q - 1) := by
        rw [Real.rpow_sub hx_pos, Real.rpow_one]
      calc m * h x ^ (m - 1) * deriv h x * x ^ q * Real.exp (-x)
          ≤ m * h x ^ (m - 1) * (h x / x) * x ^ q * Real.exp (-x) := by gcongr
        _ = m * (h x ^ (m - 1) * h x) * (x ^ q / x) * Real.exp (-x) := by ring
        _ = m * (h x ^ m * x ^ (q - 1) * Real.exp (-x)) := by rw [hhm, hxq]; ring
    linarith

/-- Lower and upper exponential moment shift inequalities for nonnegative, nondecreasing, concave
functions on `[0, ∞)` (without assuming continuity at `0`):
`q * ∫ g^m u^{q-1} e^{-u} ≤ ∫ g^m u^q e^{-u} ≤ (m + q) * ∫ g^m u^{q-1} e^{-u}`. -/
theorem expMoment_bounds {g : ℝ → ℝ}
    (hg_nonneg : ∀ u ∈ Ici (0 : ℝ), 0 ≤ g u) (hg_mono : MonotoneOn g (Ici (0 : ℝ)))
    (hg_conc : ConcaveOn ℝ (Ici (0 : ℝ)) g) {m q : ℝ} (hm : 0 ≤ m) (hq : 0 < q) :
    q * ∫ u in Ioi (0 : ℝ), g u ^ m * u ^ (q - 1) * Real.exp (-u) ≤
        ∫ u in Ioi (0 : ℝ), g u ^ m * u ^ q * Real.exp (-u) ∧
      ∫ u in Ioi (0 : ℝ), g u ^ m * u ^ q * Real.exp (-u) ≤
        (m + q) * ∫ u in Ioi (0 : ℝ), g u ^ m * u ^ (q - 1) * Real.exp (-u) := by
  let δ : ℕ → ℝ := fun n ↦ (n + 1 : ℝ)⁻¹
  let h : ℕ → ℝ → ℝ := fun n u ↦ shiftedSteklov g (δ n) u + δ n
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦ by dsimp only [δ]; positivity
  have hδ_le_one : ∀ n, δ n ≤ 1 := fun n ↦ by
    dsimp only [δ]; exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hδ_lim : Tendsto δ atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ by simp [δ]
  have hh_bounds : ∀ n,
      q * ∫ u in Ioi (0 : ℝ), h n u ^ m * u ^ (q - 1) * Real.exp (-u) ≤
        ∫ u in Ioi (0 : ℝ), h n u ^ m * u ^ q * Real.exp (-u) ∧
      ∫ u in Ioi (0 : ℝ), h n u ^ m * u ^ q * Real.exp (-u) ≤
        (m + q) * ∫ u in Ioi (0 : ℝ), h n u ^ m * u ^ (q - 1) * Real.exp (-u) := by
    intro n
    refine expMoment_bounds_of_pos_contDiffOn ?_ ?_ ?_ ?_ hm hq
    · intro u hu
      exact add_pos_of_nonneg_of_pos (shiftedSteklov_nonneg hg_nonneg (hδ_pos n) hu)
        (hδ_pos n)
    · exact (shiftedSteklov_mono hg_conc hg_mono (hδ_pos n)).add_const (δ n)
    · exact (shiftedSteklov_concaveOn hg_conc (hδ_pos n)).add_const (δ n)
    · refine ((contDiffOn_shiftedSteklov hg_conc (hδ_pos n)).mono ?_).add contDiffOn_const
      intro x hx
      simp only [mem_Ioi] at hx ⊢
      linarith [hδ_pos n]
  -- Pointwise convergence `h n u → g u` for every `u > 0`
  have hcont_g : ContinuousOn g (Ioi (0 : ℝ)) := continuousOn_Ioi_of_concaveOn_Ici hg_conc
  have hh_tendsto : ∀ u ∈ Ioi (0 : ℝ), Tendsto (fun n ↦ h n u) atTop (𝓝 (g u)) := by
    intro u hu
    have hgu_cont : ContinuousAt g u := hcont_g.continuousAt (isOpen_Ioi.mem_nhds hu)
    have hright : Tendsto (fun n ↦ g (u + 2 * δ n) + δ n) atTop (𝓝 (g u)) := by
      have harg : Tendsto (fun n ↦ u + 2 * δ n) atTop (𝓝 u) := by
        simpa using tendsto_const_nhds.add (hδ_lim.const_mul 2)
      simpa using (hgu_cont.tendsto.comp harg).add hδ_lim
    have hleft : Tendsto (fun n ↦ g u + δ n) atTop (𝓝 (g u)) := by
      simpa using tendsto_const_nhds.add hδ_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hleft hright (fun n ↦ ?_) (fun n ↦ ?_)
    · exact add_le_add_left (shiftedSteklov_bounds hg_conc hg_mono (hδ_pos n) hu.le).1 (δ n)
    · exact add_le_add_left (shiftedSteklov_bounds hg_conc hg_mono (hδ_pos n) hu.le).2 (δ n)
  -- Uniform dominating bound on `h n u` for `u > 0`: `h n u ≤ (g 1 + 1) * (u + 3)`.
  have hh_dom : ∀ n, ∀ u ∈ Ioi (0 : ℝ), 0 ≤ h n u ∧ h n u ≤ (g 1 + 1) * (u + 3) := by
    intro n u hu
    have hnn : 0 ≤ h n u :=
      (add_pos_of_nonneg_of_pos (shiftedSteklov_nonneg hg_nonneg (hδ_pos n) hu.le)
        (hδ_pos n)).le
    have hhi := (shiftedSteklov_bounds hg_conc hg_mono (hδ_pos n) hu.le).2
    have hlin := le_apply_one_mul_add_one hg_conc hg_nonneg hg_mono
      (show 0 ≤ u + 2 * δ n by linarith [hu.out, hδ_pos n])
    have hg1 : 0 ≤ g 1 := hg_nonneg 1 zero_le_one
    have hδ1 := hδ_le_one n
    refine ⟨hnn, ?_⟩
    dsimp only [h]
    nlinarith [hu.out]
  -- General DCT helper for any exponent `r > 0`
  have hdct : ∀ {r : ℝ}, 0 < r →
      Tendsto (fun n ↦ ∫ u in Ioi (0 : ℝ), h n u ^ m * u ^ (r - 1) * Real.exp (-u)) atTop
        (𝓝 (∫ u in Ioi (0 : ℝ), g u ^ m * u ^ (r - 1) * Real.exp (-u))) := by
    intro r hr
    let B : ℝ := (g 1 + 1) * 4
    have hB : 0 ≤ B := by
      have := hg_nonneg 1 zero_le_one; positivity
    have hint1 : IntegrableOn (fun u : ℝ ↦ u ^ (r - 1) * Real.exp (-u)) (Ioi (0 : ℝ)) := by
      simpa only [Real.rpow_one] using
        integrableOn_rpow_mul_exp_neg_rpow (p := 1) (s := r - 1) (by linarith) zero_lt_one
    have hint2 : IntegrableOn (fun u : ℝ ↦ u ^ (m + r - 1) * Real.exp (-u)) (Ioi (0 : ℝ)) := by
      simpa only [Real.rpow_one] using
        integrableOn_rpow_mul_exp_neg_rpow (p := 1) (s := m + r - 1) (by linarith) zero_lt_one
    let bound : ℝ → ℝ :=
      fun u ↦ B ^ m * (u ^ (r - 1) * Real.exp (-u) + u ^ (m + r - 1) * Real.exp (-u))
    have hbound_int : IntegrableOn bound (Ioi (0 : ℝ)) := (hint1.add hint2).const_mul (B ^ m)
    refine tendsto_integral_of_dominated_convergence bound ?_ hbound_int ?_ ?_
    · intro n
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      have hc : ContinuousOn (h n) (Ioi (0 : ℝ)) :=
        ((contDiffOn_shiftedSteklov hg_conc (hδ_pos n)).continuousOn.mono fun x hx ↦ by
          simp only [mem_Ioi] at hx ⊢; linarith [hδ_pos n]).add continuousOn_const
      refine ((hc.rpow_const fun x _ ↦ Or.inr hm).mul
        (continuousOn_id.rpow_const fun x hx ↦ Or.inl (ne_of_gt hx))).mul
        (Real.continuous_exp.comp continuous_neg).continuousOn
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu_pos : 0 < u := hu
      obtain ⟨hnn, hle⟩ := hh_dom n u hu
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hmax : u + 3 ≤ 4 * max 1 u := by
        rcases le_total 1 u with h1u | hu1
        · rw [max_eq_right h1u]; linarith
        · rw [max_eq_left hu1]; linarith
      have h1 : h n u ≤ B * max 1 u := by
        have hg1 : 0 ≤ g 1 := hg_nonneg 1 zero_le_one
        dsimp only [B]; nlinarith
      have hpow : h n u ^ m ≤ B ^ m * (1 + u ^ m) := by
        calc h n u ^ m ≤ (B * max 1 u) ^ m := Real.rpow_le_rpow hnn h1 hm
          _ = B ^ m * (max 1 u) ^ m := Real.mul_rpow hB (by positivity)
          _ ≤ B ^ m * (1 + u ^ m) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rcases le_total 1 u with h1u | hu1
            · rw [max_eq_right h1u]; linarith
            · rw [max_eq_left hu1, Real.one_rpow]; linarith [Real.rpow_nonneg hu_pos.le m]
      have hadd : u ^ m * u ^ (r - 1) = u ^ (m + r - 1) := by
        rw [← Real.rpow_add hu_pos]; congr 1; ring
      dsimp only [bound]
      calc h n u ^ m * u ^ (r - 1) * Real.exp (-u)
          ≤ B ^ m * (1 + u ^ m) * u ^ (r - 1) * Real.exp (-u) := by gcongr
        _ = B ^ m * (u ^ (r - 1) * Real.exp (-u) + (u ^ m * u ^ (r - 1)) * Real.exp (-u)) := by
            ring
        _ = B ^ m * (u ^ (r - 1) * Real.exp (-u) + u ^ (m + r - 1) * Real.exp (-u)) := by rw [hadd]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hpow_lim : Tendsto (fun n ↦ h n u ^ m) atTop (𝓝 (g u ^ m)) := by
        have hcont_pow : ContinuousAt (fun t : ℝ ↦ t ^ m) (g u) := by
          rcases eq_or_lt_of_le hm with rfl | hm_pos
          · simpa using continuousAt_const
          · exact Real.continuousAt_rpow_const (g u) m (Or.inr hm_pos.le)
        exact hcont_pow.tendsto.comp (hh_tendsto u hu)
      exact (hpow_lim.mul_const (u ^ (r - 1))).mul_const (Real.exp (-u))
  have hlim_q1 := hdct hq
  have hlim_q : Tendsto (fun n ↦ ∫ u in Ioi (0 : ℝ), h n u ^ m * u ^ q * Real.exp (-u)) atTop
      (𝓝 (∫ u in Ioi (0 : ℝ), g u ^ m * u ^ q * Real.exp (-u))) := by
    simpa only [add_sub_cancel_right] using hdct (by linarith : 0 < q + 1)
  exact ⟨le_of_tendsto_of_tendsto (hlim_q1.const_mul q) hlim_q
      (Eventually.of_forall fun n ↦ (hh_bounds n).1),
    le_of_tendsto_of_tendsto hlim_q (hlim_q1.const_mul (m + q))
      (Eventually.of_forall fun n ↦ (hh_bounds n).2)⟩

/-- Lower exponential moment shift bound:
`q * ∫ g^m u^{q-1} e^{-u} ≤ ∫ g^m u^q e^{-u}`. -/
theorem expMoment_lower {g : ℝ → ℝ}
    (hg_nonneg : ∀ u ∈ Ici (0 : ℝ), 0 ≤ g u) (hg_mono : MonotoneOn g (Ici (0 : ℝ)))
    (hg_conc : ConcaveOn ℝ (Ici (0 : ℝ)) g) {m q : ℝ} (hm : 0 ≤ m) (hq : 0 < q) :
    q * ∫ u in Ioi (0 : ℝ), g u ^ m * u ^ (q - 1) * Real.exp (-u) ≤
      ∫ u in Ioi (0 : ℝ), g u ^ m * u ^ q * Real.exp (-u) :=
  (hg_conc.expMoment_bounds hg_nonneg hg_mono hm hq).1

/-- Upper exponential moment shift bound:
`∫ g^m u^q e^{-u} ≤ (m + q) * ∫ g^m u^{q-1} e^{-u}`. -/
theorem expMoment_upper {g : ℝ → ℝ}
    (hg_nonneg : ∀ u ∈ Ici (0 : ℝ), 0 ≤ g u) (hg_mono : MonotoneOn g (Ici (0 : ℝ)))
    (hg_conc : ConcaveOn ℝ (Ici (0 : ℝ)) g) {m q : ℝ} (hm : 0 ≤ m) (hq : 0 < q) :
    ∫ u in Ioi (0 : ℝ), g u ^ m * u ^ q * Real.exp (-u) ≤
      (m + q) * ∫ u in Ioi (0 : ℝ), g u ^ m * u ^ (q - 1) * Real.exp (-u) :=
  (hg_conc.expMoment_bounds hg_nonneg hg_mono hm hq).2

/-- Strict positivity of the weighted exponential moment when `g` is not identically zero on
`[0, ∞)`. -/
theorem expMoment_pos {g : ℝ → ℝ}
    (hg_nonneg : ∀ u ∈ Ici (0 : ℝ), 0 ≤ g u) (hg_mono : MonotoneOn g (Ici (0 : ℝ)))
    (hg_conc : ConcaveOn ℝ (Ici (0 : ℝ)) g) (hg_ne : ∃ u ∈ Ici (0 : ℝ), g u ≠ 0)
    {m q : ℝ} (hm : 0 ≤ m) (hq : 0 < q) :
    0 < ∫ u in Ioi (0 : ℝ), g u ^ m * u ^ (q - 1) * Real.exp (-u) := by
  obtain ⟨u₀, hu₀, hgu₀_ne⟩ := hg_ne
  have hgu₀_pos : 0 < g u₀ := lt_of_le_of_ne (hg_nonneg u₀ hu₀) (Ne.symm hgu₀_ne)
  have hint := hg_conc.integrableOn_rpow_mul_rpow_mul_exp_neg hg_nonneg hg_mono hm hq
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsub : Ioi u₀ ⊆
        Function.support (fun u : ℝ ↦ g u ^ m * u ^ (q - 1) * Real.exp (-u)) ∩ Ioi (0 : ℝ) := by
      intro u hu
      have hu_pos : 0 < u := lt_of_le_of_lt hu₀ hu
      have hgu_pos : 0 < g u := lt_of_lt_of_le hgu₀_pos (hg_mono hu₀ hu_pos.le hu.le)
      refine ⟨?_, hu_pos⟩
      rw [Function.mem_support]
      exact (mul_pos (mul_pos (Real.rpow_pos_of_pos hgu_pos m)
        (Real.rpow_pos_of_pos hu_pos _)) (Real.exp_pos _)).ne'
    calc (0 : ENNReal) < volume (Ioi u₀) := by rw [Real.volume_Ioi]; exact ENNReal.zero_lt_top
      _ ≤ volume (Function.support (fun u : ℝ ↦ g u ^ m * u ^ (q - 1) * Real.exp (-u)) ∩ Ioi 0) :=
        measure_mono hsub
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u := hu
    have := hg_nonneg u hu_pos.le
    positivity
  · exact hint

/-- Ratio form of the exponential moment shift inequalities for nonnegative, nondecreasing,
concave `g` not identically zero on `[0, ∞)`:
`q ≤ (∫ g^m u^q e^{-u}) / (∫ g^m u^{q-1} e^{-u}) ≤ m + q`. -/
theorem expMoment_ratio_bounds {g : ℝ → ℝ}
    (hg_nonneg : ∀ u ∈ Ici (0 : ℝ), 0 ≤ g u) (hg_mono : MonotoneOn g (Ici (0 : ℝ)))
    (hg_conc : ConcaveOn ℝ (Ici (0 : ℝ)) g) (hg_ne : ∃ u ∈ Ici (0 : ℝ), g u ≠ 0)
    {m q : ℝ} (hm : 0 ≤ m) (hq : 0 < q) :
    q ≤ (∫ u in Ioi (0 : ℝ), g u ^ m * u ^ q * Real.exp (-u)) /
        (∫ u in Ioi (0 : ℝ), g u ^ m * u ^ (q - 1) * Real.exp (-u)) ∧
      (∫ u in Ioi (0 : ℝ), g u ^ m * u ^ q * Real.exp (-u)) /
        (∫ u in Ioi (0 : ℝ), g u ^ m * u ^ (q - 1) * Real.exp (-u)) ≤ m + q := by
  have hpos := hg_conc.expMoment_pos hg_nonneg hg_mono hg_ne hm hq
  obtain ⟨hlo, hhi⟩ := hg_conc.expMoment_bounds hg_nonneg hg_mono hm hq
  exact ⟨(le_div_iff₀ hpos).mpr hlo, (div_le_iff₀ hpos).mpr hhi⟩

end ExpMomentShift

/-! ### 3. Supporting-line Jensen, power-step inequality, and factorial-type bounds -/

section PowerStepAndCorollaries

/-- Supporting affine majorant at an interior point `y > 0` for a concave function on `[0, ∞)`:
there exists `s ∈ ℝ` such that `g u ≤ g y + s * (u - y)` for all `u ≥ 0`. -/
private lemma exists_supporting_line_concaveOn_Ici {g : ℝ → ℝ}
    (hg_conc : ConcaveOn ℝ (Ici (0 : ℝ)) g) {y : ℝ} (hy : 0 < y) :
    ∃ s : ℝ, ∀ u ∈ Ici (0 : ℝ), g u ≤ g y + s * (u - y) := by
  have hy_int : y ∈ interior (Ici (0 : ℝ)) := by rwa [interior_Ici]
  have hconv : ConvexOn ℝ (Ici (0 : ℝ)) (-g) := hg_conc.neg
  let s : ℝ := -derivWithin (-g) (Ioi y) y
  refine ⟨s, fun u hu ↦ ?_⟩
  rcases lt_trichotomy u y with huy | rfl | hyu
  · have hleft := hconv.slope_le_leftDeriv_of_mem_interior hu hy_int huy
    have hlr := hconv.leftDeriv_le_rightDeriv_of_mem_interior hy_int
    have hle : slope (-g) u y ≤ -s := by
      dsimp only [s]; rw [neg_neg]; exact hleft.trans hlr
    rw [slope_def_field] at hle
    have hsub : 0 < y - u := sub_pos.mpr huy
    have hmul := (div_le_iff₀ hsub).mp hle
    simp only [Pi.neg_apply] at hmul
    linarith
  · simp
  · have hright := hconv.rightDeriv_le_slope_of_mem_interior hy_int hu hyu
    rw [slope_def_field] at hright
    have hsub : 0 < u - y := sub_pos.mpr hyu
    have hmul := (le_div_iff₀ hsub).mp hright
    simp only [Pi.neg_apply] at hmul
    dsimp only [s]
    linarith

/-- Recursive power-step exponential moment inequality: for nonnegative, nondecreasing, concave
`g : ℝ → ℝ` on `[0, ∞)`, `m ≥ 0`, and `q > 0`,
`∫ g(u)^{m+1} u^{q-1} e^{-u} du ≤ (g(q) / q) * ∫ g(u)^m u^q e^{-u} du`. -/
theorem expMoment_succ_le {g : ℝ → ℝ}
    (hg_nonneg : ∀ u ∈ Ici (0 : ℝ), 0 ≤ g u) (hg_mono : MonotoneOn g (Ici (0 : ℝ)))
    (hg_conc : ConcaveOn ℝ (Ici (0 : ℝ)) g) {m q : ℝ} (hm : 0 ≤ m) (hq : 0 < q) :
    ∫ u in Ioi (0 : ℝ), g u ^ (m + 1) * u ^ (q - 1) * Real.exp (-u) ≤
      (g q / q) * ∫ u in Ioi (0 : ℝ), g u ^ m * u ^ q * Real.exp (-u) := by
  by_cases hzero : ∀ u ∈ Ici (0 : ℝ), g u = 0
  · have hL : ∫ u in Ioi (0 : ℝ), g u ^ (m + 1) * u ^ (q - 1) * Real.exp (-u) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ ?_
      rw [hzero u hu.out.le, Real.zero_rpow (by linarith), zero_mul, zero_mul]
    have hR : 0 ≤ (g q / q) * ∫ u in Ioi (0 : ℝ), g u ^ m * u ^ q * Real.exp (-u) := by
      refine mul_nonneg (div_nonneg (hg_nonneg q hq.le) hq.le) ?_
      refine setIntegral_nonneg measurableSet_Ioi fun u hu ↦ ?_
      have hu_pos : 0 < u := hu
      have := hg_nonneg u hu_pos.le
      positivity
    linarith
  · push Not at hzero
    let I0 : ℝ := ∫ u in Ioi (0 : ℝ), g u ^ m * u ^ (q - 1) * Real.exp (-u)
    let I1 : ℝ := ∫ u in Ioi (0 : ℝ), g u ^ m * u ^ q * Real.exp (-u)
    have hI0_pos : 0 < I0 := hg_conc.expMoment_pos hg_nonneg hg_mono hzero hm hq
    let y : ℝ := I1 / I0
    have hqy : q ≤ y := (hg_conc.expMoment_ratio_bounds hg_nonneg hg_mono hzero hm hq).1
    have hy_pos : 0 < y := hq.trans_le hqy
    obtain ⟨s, hs⟩ := exists_supporting_line_concaveOn_Ici hg_conc hy_pos
    have hint_m1 : IntegrableOn (fun u ↦ g u ^ (m + 1) * u ^ (q - 1) * Real.exp (-u))
        (Ioi (0 : ℝ)) :=
      hg_conc.integrableOn_rpow_mul_rpow_mul_exp_neg hg_nonneg hg_mono (by linarith) hq
    have hint_0 : IntegrableOn (fun u ↦ g u ^ m * u ^ (q - 1) * Real.exp (-u)) (Ioi (0 : ℝ)) :=
      hg_conc.integrableOn_rpow_mul_rpow_mul_exp_neg hg_nonneg hg_mono hm hq
    have hint_1 : IntegrableOn (fun u ↦ g u ^ m * u ^ q * Real.exp (-u)) (Ioi (0 : ℝ)) := by
      simpa only [add_sub_cancel_right] using
        hg_conc.integrableOn_rpow_mul_rpow_mul_exp_neg hg_nonneg hg_mono hm
          (by linarith : 0 < q + 1)
    -- Supporting-line Jensen bound: `∫ g^{m+1} u^{q-1} e^{-u} ≤ g(y) * I0`
    have hjensen : ∫ u in Ioi (0 : ℝ), g u ^ (m + 1) * u ^ (q - 1) * Real.exp (-u) ≤
        g y * I0 := by
      have hrhs_int : IntegrableOn
          (fun u ↦ (g y - s * y) * (g u ^ m * u ^ (q - 1) * Real.exp (-u)) +
            s * (g u ^ m * u ^ q * Real.exp (-u))) (Ioi (0 : ℝ)) :=
        (hint_0.const_mul (g y - s * y)).add (hint_1.const_mul s)
      have hmono := setIntegral_mono_on hint_m1 hrhs_int measurableSet_Ioi fun u hu ↦ by
        have hu_pos : 0 < u := hu
        have hgu_nn : 0 ≤ g u := hg_nonneg u hu_pos.le
        have hgm1 : g u ^ (m + 1) = g u * g u ^ m := by
          rcases eq_or_lt_of_le hgu_nn with h0 | hpos
          · rw [← h0, Real.zero_rpow (by linarith), zero_mul]
          · rw [Real.rpow_add_one hpos.ne', mul_comm]
        have huq : u * u ^ (q - 1) = u ^ q := by
          rw [mul_comm, ← Real.rpow_add_one hu_pos.ne', sub_add_cancel]
        have hsup := hs u hu_pos.le
        calc g u ^ (m + 1) * u ^ (q - 1) * Real.exp (-u)
            = g u * (g u ^ m * u ^ (q - 1) * Real.exp (-u)) := by rw [hgm1]; ring
          _ ≤ (g y + s * (u - y)) * (g u ^ m * u ^ (q - 1) * Real.exp (-u)) := by
              refine mul_le_mul_of_nonneg_right hsup ?_
              positivity
          _ = (g y - s * y) * (g u ^ m * u ^ (q - 1) * Real.exp (-u)) +
              s * (g u ^ m * (u * u ^ (q - 1)) * Real.exp (-u)) := by ring
          _ = (g y - s * y) * (g u ^ m * u ^ (q - 1) * Real.exp (-u)) +
              s * (g u ^ m * u ^ q * Real.exp (-u)) := by rw [huq]
      rw [integral_add (hint_0.const_mul _) (hint_1.const_mul _),
        integral_const_mul, integral_const_mul] at hmono
      have hlin : (g y - s * y) * I0 + s * I1 = g y * I0 := by
        dsimp only [y]
        field_simp [hI0_pos.ne']
        ring
      exact hmono.trans_eq hlin
    -- Concave secant scaling `g y ≤ g q * (y / q) = (g q / q) * (I1 / I0)`
    have hscale : g y ≤ g q * (y / q) := hg_conc.le_mul_div_of_nonneg hg_nonneg hq hqy
    calc ∫ u in Ioi (0 : ℝ), g u ^ (m + 1) * u ^ (q - 1) * Real.exp (-u)
        ≤ g y * I0 := hjensen
      _ ≤ (g q * (y / q)) * I0 := mul_le_mul_of_nonneg_right hscale hI0_pos.le
      _ = (g q / q) * I1 := by
        dsimp only [y]
        field_simp [hq.ne', hI0_pos.ne']

/-- Natural-power version of `ConcaveOn.expMoment_succ_le`:
`∫ g(u)^{k+1} u^{q-1} e^{-u} du ≤ (g(q) / q) * ∫ g(u)^k u^q e^{-u} du`. -/
theorem expMoment_natPow_succ_le {g : ℝ → ℝ}
    (hg_nonneg : ∀ u ∈ Ici (0 : ℝ), 0 ≤ g u) (hg_mono : MonotoneOn g (Ici (0 : ℝ)))
    (hg_conc : ConcaveOn ℝ (Ici (0 : ℝ)) g) (k : ℕ) {q : ℝ} (hq : 0 < q) :
    ∫ u in Ioi (0 : ℝ), g u ^ (k + 1) * u ^ (q - 1) * Real.exp (-u) ≤
      (g q / q) * ∫ u in Ioi (0 : ℝ), g u ^ k * u ^ q * Real.exp (-u) := by
  have h := hg_conc.expMoment_succ_le hg_nonneg hg_mono (Nat.cast_nonneg k) hq
  have hL : (fun u : ℝ ↦ g u ^ ((k : ℝ) + 1) * u ^ (q - 1) * Real.exp (-u)) =
      fun u ↦ g u ^ (k + 1) * u ^ (q - 1) * Real.exp (-u) := by
    ext u; rw [← Nat.cast_succ, Real.rpow_natCast]
  have hR : (fun u : ℝ ↦ g u ^ (k : ℝ) * u ^ q * Real.exp (-u)) =
      fun u ↦ g u ^ k * u ^ q * Real.exp (-u) := by
    ext u; rw [Real.rpow_natCast]
  rwa [hL, hR] at h

/-- Lower bound for exponential moments of a nonnegative, nondecreasing, concave function on
`[0, ∞)`: `g p ^ k * exp (-p) ≤ ∫ u in Ioi 0, g u ^ k * exp (-u)` for every `k : ℕ` and
`p ≥ 0`. -/
theorem expMoment_pow_lower {g : ℝ → ℝ}
    (hg_nonneg : ∀ u ∈ Ici (0 : ℝ), 0 ≤ g u) (hg_mono : MonotoneOn g (Ici (0 : ℝ)))
    (hg_conc : ConcaveOn ℝ (Ici (0 : ℝ)) g) (k : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    g p ^ k * Real.exp (-p) ≤ ∫ u in Ioi (0 : ℝ), g u ^ k * Real.exp (-u) := by
  have hint_full : IntegrableOn (fun u : ℝ ↦ g u ^ k * Real.exp (-u)) (Ioi (0 : ℝ)) := by
    have h := hg_conc.integrableOn_rpow_mul_rpow_mul_exp_neg hg_nonneg hg_mono
      (Nat.cast_nonneg k) zero_lt_one
    simpa only [sub_self, Real.rpow_zero, mul_one, Real.rpow_natCast] using h
  have hint_tail : IntegrableOn (fun u : ℝ ↦ g p ^ k * Real.exp (-u)) (Ioi p) :=
    ((integrableOn_exp_mul_Ioi (a := -1) (by norm_num) p).congr_fun
      (fun u _ ↦ by simp) measurableSet_Ioi).const_mul (g p ^ k)
  have heval : ∫ u in Ioi p, g p ^ k * Real.exp (-u) = g p ^ k * Real.exp (-p) := by
    rw [integral_const_mul]
    have hexp : ∫ u in Ioi p, Real.exp (-u) = Real.exp (-p) := by
      have h := integral_exp_mul_Ioi (a := -1) (by norm_num) p
      simpa using h
    rw [hexp]
  calc g p ^ k * Real.exp (-p)
      = ∫ u in Ioi p, g p ^ k * Real.exp (-u) := heval.symm
    _ ≤ ∫ u in Ioi p, g u ^ k * Real.exp (-u) := by
        refine setIntegral_mono_on hint_tail (hint_full.mono_set (Ioi_subset_Ioi hp))
          measurableSet_Ioi fun u hu ↦ ?_
        have hgp : 0 ≤ g p := hg_nonneg p hp
        have hgu : g p ≤ g u := hg_mono hp (hp.trans hu.out.le) hu.out.le
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hgp hgu k) (Real.exp_pos _).le
    _ ≤ ∫ u in Ioi (0 : ℝ), g u ^ k * Real.exp (-u) := by
        refine setIntegral_mono_set hint_full ?_ (Eventually.of_forall (Ioi_subset_Ioi hp))
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have := hg_nonneg u hu.out.le
        positivity

/-- Auxiliary induction for `ConcaveOn.expMoment_pow_le_prod`: for any `k, r : ℕ`,
`∫ g(u)^k u^r e^{-u} ≤ (∏ j ∈ Icc (r + 1) (r + k), g j / j) * (r + k)!`. -/
private lemma expMoment_natPow_mul_pow_le {g : ℝ → ℝ}
    (hg_nonneg : ∀ u ∈ Ici (0 : ℝ), 0 ≤ g u) (hg_mono : MonotoneOn g (Ici (0 : ℝ)))
    (hg_conc : ConcaveOn ℝ (Ici (0 : ℝ)) g) :
    ∀ (k r : ℕ),
      ∫ u in Ioi (0 : ℝ), g u ^ k * u ^ r * Real.exp (-u) ≤
        (∏ j ∈ Finset.Icc (r + 1) (r + k), (g (j : ℝ) / (j : ℝ))) * ((r + k).factorial : ℝ) := by
  intro k
  induction k with
  | zero =>
    intro r
    have hIcc : Finset.Icc (r + 1) (r + 0) = ∅ := by simp
    rw [hIcc, Finset.prod_empty, one_mul, Nat.add_zero]
    have hG := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (r : ℝ) + 1) (r := 1)
      (by positivity) zero_lt_one
    rw [one_div_one, Real.one_rpow, one_mul, add_sub_cancel_right,
      Real.Gamma_nat_eq_factorial] at hG
    have heq : (fun u : ℝ ↦ g u ^ 0 * u ^ r * Real.exp (-u)) =
        fun u ↦ u ^ (r : ℝ) * Real.exp (-(1 * u)) := by
      ext u; simp [Real.rpow_natCast]
    rw [heq, hG]
  | succ k ih =>
    intro r
    have hstep := hg_conc.expMoment_natPow_succ_le hg_nonneg hg_mono k
      (q := (r + 1 : ℕ)) (by positivity)
    have hL : (fun u : ℝ ↦ g u ^ (k + 1) * u ^ (((r + 1 : ℕ) : ℝ) - 1) * Real.exp (-u)) =
        fun u ↦ g u ^ (k + 1) * u ^ r * Real.exp (-u) := by
      ext u; simp [Real.rpow_natCast]
    have hR : (fun u : ℝ ↦ g u ^ k * u ^ ((r + 1 : ℕ) : ℝ) * Real.exp (-u)) =
        fun u ↦ g u ^ k * u ^ (r + 1) * Real.exp (-u) := by
      ext u; rw [Real.rpow_natCast]
    rw [hL, hR] at hstep
    have hih := ih (r + 1)
    have hq_nn : 0 ≤ g ((r + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ) :=
      div_nonneg (hg_nonneg _ (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have hcomb := hstep.trans (mul_le_mul_of_nonneg_left hih hq_nn)
    have hIcc : Finset.Icc (r + 1) (r + (k + 1)) =
        insert (r + 1) (Finset.Icc (r + 1 + 1) (r + 1 + k)) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : r + 1 ∉ Finset.Icc (r + 1 + 1) (r + 1 + k) := by simp
    have hadd : r + 1 + k = r + (k + 1) := by omega
    rw [hIcc, Finset.prod_insert hnotmem, mul_assoc, ← hadd]
    exact hcomb

/-- Helper identity `∏ j ∈ Finset.Icc 1 k, (j : ℝ) = k!`. -/
private lemma prod_Icc_one_natCast (k : ℕ) :
    (∏ j ∈ Finset.Icc 1 k, (j : ℝ)) = (k.factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ n ihn =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp), ihn, Nat.factorial_succ, Nat.cast_mul]

/-- Product upper bound for integer exponential moments of a nonnegative, nondecreasing, concave
function on `[0, ∞)`:
`∫ u in Ioi 0, g u ^ k * exp (-u) ≤ ∏ j ∈ Finset.Icc 1 k, g (j : ℝ)`. -/
theorem expMoment_pow_le_prod {g : ℝ → ℝ}
    (hg_nonneg : ∀ u ∈ Ici (0 : ℝ), 0 ≤ g u) (hg_mono : MonotoneOn g (Ici (0 : ℝ)))
    (hg_conc : ConcaveOn ℝ (Ici (0 : ℝ)) g) (k : ℕ) :
    ∫ u in Ioi (0 : ℝ), g u ^ k * Real.exp (-u) ≤
      ∏ j ∈ Finset.Icc 1 k, g (j : ℝ) := by
  have h := expMoment_natPow_mul_pow_le hg_nonneg hg_mono hg_conc k 0
  simp only [pow_zero, mul_one, zero_add] at h
  have hprod : (∏ j ∈ Finset.Icc 1 k, (g (j : ℝ) / (j : ℝ))) * (k.factorial : ℝ) =
      ∏ j ∈ Finset.Icc 1 k, g (j : ℝ) := by
    rw [Finset.prod_div_distrib, prod_Icc_one_natCast,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
  rwa [hprod] at h

/-- Monotonicity comparison `∏ j ∈ Finset.Icc 1 k, g (j : ℝ) ≤ g (k : ℝ) ^ k` for nonnegative,
nondecreasing `g` on `[0, ∞)`. -/
theorem prod_le_pow_of_monotoneOn {g : ℝ → ℝ}
    (hg_nonneg : ∀ u ∈ Ici (0 : ℝ), 0 ≤ g u) (hg_mono : MonotoneOn g (Ici (0 : ℝ))) (k : ℕ) :
    ∏ j ∈ Finset.Icc 1 k, g (j : ℝ) ≤ g (k : ℝ) ^ k := by
  calc ∏ j ∈ Finset.Icc 1 k, g (j : ℝ)
      ≤ ∏ _j ∈ Finset.Icc 1 k, g (k : ℝ) := by
        gcongr with j hj
        · intro i _; exact hg_nonneg _ (Nat.cast_nonneg i)
        · exact hg_mono (Nat.cast_nonneg j) (Nat.cast_nonneg k)
            (Nat.cast_le.mpr (Finset.mem_Icc.mp hj).2)
    _ = g (k : ℝ) ^ k := by
        rw [Finset.prod_const, Nat.card_Icc]
        simp

/-- Power upper bound for integer exponential moments of a nonnegative, nondecreasing, concave
function on `[0, ∞)`:
`∫ u in Ioi 0, g u ^ k * exp (-u) ≤ g (k : ℝ) ^ k`. -/
theorem expMoment_pow_le_pow {g : ℝ → ℝ}
    (hg_nonneg : ∀ u ∈ Ici (0 : ℝ), 0 ≤ g u) (hg_mono : MonotoneOn g (Ici (0 : ℝ)))
    (hg_conc : ConcaveOn ℝ (Ici (0 : ℝ)) g) (k : ℕ) :
    ∫ u in Ioi (0 : ℝ), g u ^ k * Real.exp (-u) ≤ g (k : ℝ) ^ k :=
  (hg_conc.expMoment_pow_le_prod hg_nonneg hg_mono k).trans
    (prod_le_pow_of_monotoneOn hg_nonneg hg_mono k)

end PowerStepAndCorollaries

/-! ### 4. Concrete sharpness and non-vacuity witness -/

section Witness

/-- Exact sharpness witness: the identity function `g u = u` is nonnegative, nondecreasing, and
concave on `[0, ∞)`, and achieves equality `∫₀^∞ u^k e^{-u} du = ∏_{j=1}^k j = k!` in
`ConcaveOn.expMoment_pow_le_prod` for every `k : ℕ`. -/
theorem expMoment_id_sharpness (k : ℕ) :
    (∀ u ∈ Ici (0 : ℝ), 0 ≤ id u) ∧
      MonotoneOn (id : ℝ → ℝ) (Ici (0 : ℝ)) ∧
      ConcaveOn ℝ (Ici (0 : ℝ)) (id : ℝ → ℝ) ∧
      ∫ u in Ioi (0 : ℝ), (id u) ^ k * Real.exp (-u) = (k.factorial : ℝ) ∧
      (∏ j ∈ Finset.Icc 1 k, id (j : ℝ)) = (k.factorial : ℝ) := by
  refine ⟨fun _ hu ↦ hu, monotoneOn_id, concaveOn_id (convex_Ici 0), ?_, ?_⟩
  · have hG := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (k : ℝ) + 1) (r := 1)
      (by positivity) zero_lt_one
    rw [one_div_one, Real.one_rpow, one_mul, add_sub_cancel_right,
      Real.Gamma_nat_eq_factorial] at hG
    have heq : (fun u : ℝ ↦ (id u) ^ k * Real.exp (-u)) =
        fun u ↦ u ^ (k : ℝ) * Real.exp (-(1 * u)) := by
      ext u; simp [Real.rpow_natCast]
    rw [heq, hG]
  · simpa only [id_eq] using prod_Icc_one_natCast k

end Witness

end ConcaveOn
