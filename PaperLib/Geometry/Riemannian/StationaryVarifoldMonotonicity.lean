/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.RectifiableVarifold
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sublevel-Cutoff Monotonicity for Stationary Rectifiable Varifolds

This module establishes the general abstract sublevel-cutoff monotonicity principle for stationary
rectifiable `k`-varifolds on smooth Riemannian manifolds: for any smooth non-increasing cutoff `χ`
(`χ = 1` on `(-∞, 0)`, `χ = 0` on `(1, ∞)`, `χ' ≥ -2`), any stationary `k`-varifold `S`, and any
`C²` function `f : M → ℝ` with compact sublevel sets (for example a proper nonnegative `C²`
function), `‖∇f‖ ≤ 1`, and `k`-plane Hessian trace `≥ κ`, the shifted sublevel mass
`r ↦ ∫_S χ_r(f) d‖S‖` satisfies `e^{κ(r - s)} ∫_S χ_s(f) d‖S‖ ≤ ∫_S χ_r(f) d‖S‖` for all `s ≤ r`.

## Main declarations

* `TauCeti.Manifold.IsMonotoneCutoff`, `TauCeti.Manifold.shiftedCutoff`,
  `TauCeti.Manifold.monotoneCutoffBump`, `TauCeti.Manifold.canonicalMonotoneCutoff`,
  `TauCeti.Manifold.isMonotoneCutoff_canonicalMonotoneCutoff`:
  smooth monotone cutoffs, shifted cutoffs `χ_r(t) = χ(t - r)`, and an explicit `C^∞` witness.
* `TauCeti.Manifold.stationaryVarifold_cutoff_monotonicity_of_compact_sublevels`,
  `TauCeti.Manifold.stationaryVarifold_cutoff_monotonicity`:
  abstract Grönwall sublevel-cutoff monotonicity under compact sublevels or properness of `f ≥ 0`.
* `TauCeti.Manifold.euclideanPointVarifold_cutoff_monotonicity_witness`:
  concrete evaluation on the stationary `0`-varifold on `ℝ` with `f(x) = √(1 + x²)`.
-/

public noncomputable section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal RealInnerProductSpace Topology

namespace TauCeti.Manifold

/-! ### 1. Smooth monotone cutoffs -/

section MonotoneCutoff

/-- Smooth non-increasing cutoff predicate: `χ : ℝ → ℝ` is `C^∞`, antitone, nonnegative, equal to
`1` on `(-∞, 0)`, equal to `0` on `(1, ∞)`, and satisfies `-2 ≤ deriv χ t` everywhere. -/
def IsMonotoneCutoff (χ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ χ ∧ Antitone χ ∧ (∀ t, 0 ≤ χ t) ∧
    (∀ t, t < 0 → χ t = 1) ∧ (∀ t, 1 < t → χ t = 0) ∧ (∀ t, -2 ≤ deriv χ t)

theorem isMonotoneCutoff_def (χ : ℝ → ℝ) :
    IsMonotoneCutoff χ ↔
      ContDiff ℝ ∞ χ ∧ Antitone χ ∧ (∀ t, 0 ≤ χ t) ∧
        (∀ t, t < 0 → χ t = 1) ∧ (∀ t, 1 < t → χ t = 0) ∧ (∀ t, -2 ≤ deriv χ t) := by
  rfl

@[simp]
theorem isMonotoneCutoff_iff (χ : ℝ → ℝ) :
    IsMonotoneCutoff χ ↔
      ContDiff ℝ ∞ χ ∧ Antitone χ ∧ (∀ t, 0 ≤ χ t) ∧
        (∀ t, t < 0 → χ t = 1) ∧ (∀ t, 1 < t → χ t = 0) ∧ (∀ t, -2 ≤ deriv χ t) := by
  rfl

namespace IsMonotoneCutoff

theorem contDiff {χ : ℝ → ℝ} (hχ : IsMonotoneCutoff χ) : ContDiff ℝ ∞ χ := hχ.1

theorem antitone {χ : ℝ → ℝ} (hχ : IsMonotoneCutoff χ) : Antitone χ := hχ.2.1

theorem nonneg {χ : ℝ → ℝ} (hχ : IsMonotoneCutoff χ) (t : ℝ) : 0 ≤ χ t := hχ.2.2.1 t

theorem eq_one_of_lt_zero {χ : ℝ → ℝ} (hχ : IsMonotoneCutoff χ) {t : ℝ} (ht : t < 0) :
    χ t = 1 := hχ.2.2.2.1 t ht

theorem eq_zero_of_one_lt {χ : ℝ → ℝ} (hχ : IsMonotoneCutoff χ) {t : ℝ} (ht : 1 < t) :
    χ t = 0 := hχ.2.2.2.2.1 t ht

theorem neg_two_le_deriv {χ : ℝ → ℝ} (hχ : IsMonotoneCutoff χ) (t : ℝ) :
    -2 ≤ deriv χ t := hχ.2.2.2.2.2 t

/-- Every monotone cutoff is bounded above by `1`. -/
theorem le_one {χ : ℝ → ℝ} (hχ : IsMonotoneCutoff χ) (t : ℝ) : χ t ≤ 1 := by
  rcases lt_or_ge t 0 with ht | ht
  · exact (hχ.eq_one_of_lt_zero ht).le
  · calc χ t ≤ χ (-1) := hχ.antitone (by linarith)
      _ = 1 := hχ.eq_one_of_lt_zero (by norm_num)

/-- At `0`, a monotone cutoff evaluates to `1`. -/
theorem apply_zero {χ : ℝ → ℝ} (hχ : IsMonotoneCutoff χ) : χ 0 = 1 := by
  have _ : NeBot (𝓝[<] (0 : ℝ)) := nhdsWithin_Iio_neBot le_rfl
  have hcont : ContinuousAt χ 0 := hχ.contDiff.continuous.continuousAt
  have hlim : Tendsto χ (𝓝[<] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hχ.eq_one_of_lt_zero ht).symm
  exact tendsto_nhds_unique (hcont.mono_left nhdsWithin_le_nhds) hlim

/-- At `1`, a monotone cutoff evaluates to `0`. -/
theorem apply_one {χ : ℝ → ℝ} (hχ : IsMonotoneCutoff χ) : χ 1 = 0 := by
  have _ : NeBot (𝓝[>] (1 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  have hcont : ContinuousAt χ 1 := hχ.contDiff.continuous.continuousAt
  have hlim : Tendsto χ (𝓝[>] 1) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hχ.eq_zero_of_one_lt ht).symm
  exact tendsto_nhds_unique (hcont.mono_left nhdsWithin_le_nhds) hlim

/-- The derivative of a monotone cutoff is nonpositive everywhere. -/
theorem deriv_nonpos {χ : ℝ → ℝ} (hχ : IsMonotoneCutoff χ) (t : ℝ) : deriv χ t ≤ 0 :=
  hχ.antitone.deriv_nonpos

/-- Absolute value bound `|deriv χ t| ≤ 2` for a monotone cutoff. -/
theorem abs_deriv_le_two {χ : ℝ → ℝ} (hχ : IsMonotoneCutoff χ) (t : ℝ) : |deriv χ t| ≤ 2 :=
  abs_le.mpr ⟨hχ.neg_two_le_deriv t, (hχ.deriv_nonpos t).trans (by norm_num)⟩

/-- On `(1, ∞)`, the derivative of a monotone cutoff vanishes. -/
theorem deriv_eq_zero_of_one_lt {χ : ℝ → ℝ} (hχ : IsMonotoneCutoff χ) {t : ℝ} (ht : 1 < t) :
    deriv χ t = 0 := by
  have hev : χ =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    exact hχ.eq_zero_of_one_lt hs
  rw [hev.deriv_eq, deriv_const]

end IsMonotoneCutoff

/-- Shifted monotone cutoff `χ_r(t) = χ(t - r)`. -/
def shiftedCutoff (χ : ℝ → ℝ) (r t : ℝ) : ℝ :=
  χ (t - r)

theorem shiftedCutoff_def (χ : ℝ → ℝ) (r t : ℝ) :
    shiftedCutoff χ r t = χ (t - r) := by
  rfl

@[simp]
theorem shiftedCutoff_apply (χ : ℝ → ℝ) (r t : ℝ) :
    shiftedCutoff χ r t = χ (t - r) := by
  rfl

theorem shiftedCutoff_eq_one_of_lt {χ : ℝ → ℝ} (hχ : IsMonotoneCutoff χ) {r t : ℝ} (ht : t < r) :
    shiftedCutoff χ r t = 1 :=
  hχ.eq_one_of_lt_zero (sub_lt_zero.mpr ht)

theorem shiftedCutoff_eq_zero_of_gt {χ : ℝ → ℝ} (hχ : IsMonotoneCutoff χ) {r t : ℝ}
    (ht : r + 1 < t) : shiftedCutoff χ r t = 0 :=
  hχ.eq_zero_of_one_lt (by linarith)

/-- Derivative of `r ↦ shiftedCutoff χ r t` with respect to the shift parameter `r`. -/
theorem IsMonotoneCutoff.hasDerivAt_shiftedCutoff_param {χ : ℝ → ℝ} (hχ : IsMonotoneCutoff χ)
    (t r : ℝ) :
    HasDerivAt (fun s ↦ shiftedCutoff χ s t) (-deriv χ (t - r)) r := by
  have h1 : HasDerivAt χ (deriv χ (t - r)) (t - r) :=
    (hχ.contDiff.differentiable (by simp) (t - r)).hasDerivAt
  have h2 : HasDerivAt (fun s : ℝ ↦ t - s) (0 - 1) r :=
    (hasDerivAt_const r t).sub (hasDerivAt_id' r)
  exact (HasDerivAt.comp (h₂ := χ) (h := fun s : ℝ ↦ t - s) r h1 h2).congr_deriv (by ring)

/-- Smooth bump centered at `1/2` with inner radius `3/8` and outer radius `1/2`, used to build
`canonicalMonotoneCutoff`. -/
def monotoneCutoffBump : ContDiffBump (1 / 2 : ℝ) where
  rIn := 3 / 8
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private lemma continuous_monotoneCutoffBump : Continuous monotoneCutoffBump :=
  (monotoneCutoffBump.contDiff (n := (⊤ : ℕ∞))).continuous

private lemma monotoneCutoffBump_eq_zero_of_le_zero {s : ℝ} (hs : s ≤ 0) :
    monotoneCutoffBump s = 0 := by
  apply monotoneCutoffBump.zero_of_le_dist
  rw [Real.dist_eq, abs_of_nonpos (by linarith)]
  change (1 / 2 : ℝ) ≤ -(s - 1 / 2)
  linarith

private lemma monotoneCutoffBump_eq_zero_of_one_le {s : ℝ} (hs : 1 ≤ s) :
    monotoneCutoffBump s = 0 := by
  apply monotoneCutoffBump.zero_of_le_dist
  rw [Real.dist_eq, abs_of_nonneg (by linarith)]
  change (1 / 2 : ℝ) ≤ s - 1 / 2
  linarith

private lemma monotoneCutoffBump_integral_ge :
    (3 / 4 : ℝ) ≤ ∫ s in (0 : ℝ)..1, monotoneCutoffBump s := by
  have hint : ∀ a b : ℝ, IntervalIntegrable monotoneCutoffBump volume a b :=
    fun a b ↦ continuous_monotoneCutoffBump.intervalIntegrable a b
  have hsub1 : 0 ≤ ∫ s in (0 : ℝ)..(1 / 8), monotoneCutoffBump s :=
    intervalIntegral.integral_nonneg (by norm_num) fun s _ ↦ monotoneCutoffBump.nonneg' s
  have hsub2 : ∫ s in (1 / 8 : ℝ)..(7 / 8), monotoneCutoffBump s = 3 / 4 := by
    have heq : EqOn monotoneCutoffBump (fun _ ↦ (1 : ℝ)) (uIcc (1 / 8 : ℝ) (7 / 8)) := by
      intro s hs
      rw [uIcc_of_le (by norm_num)] at hs
      apply monotoneCutoffBump.one_of_mem_closedBall
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      change -(3 / 8 : ℝ) ≤ s - 1 / 2 ∧ s - 1 / 2 ≤ 3 / 8
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const]
    norm_num
  have hsub3 : 0 ≤ ∫ s in (7 / 8 : ℝ)..1, monotoneCutoffBump s :=
    intervalIntegral.integral_nonneg (by norm_num) fun s _ ↦ monotoneCutoffBump.nonneg' s
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (hint 0 (1 / 8))
    (hint (1 / 8) (7 / 8))
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (hint 0 (7 / 8)) (hint (7 / 8) 1)
  linarith

/-- Explicit `C^∞` monotone cutoff constructed by normalizing the integral of
`monotoneCutoffBump`. -/
def canonicalMonotoneCutoff (t : ℝ) : ℝ :=
  1 - (∫ s in (0 : ℝ)..1, monotoneCutoffBump s)⁻¹ * ∫ s in (0 : ℝ)..t, monotoneCutoffBump s

theorem canonicalMonotoneCutoff_def (t : ℝ) :
    canonicalMonotoneCutoff t =
      1 - (∫ s in (0 : ℝ)..1, monotoneCutoffBump s)⁻¹ *
        ∫ s in (0 : ℝ)..t, monotoneCutoffBump s := by
  rfl

private lemma hasDerivAt_canonicalMonotoneCutoff (t : ℝ) :
    HasDerivAt canonicalMonotoneCutoff
      (-((∫ s in (0 : ℝ)..1, monotoneCutoffBump s)⁻¹ * monotoneCutoffBump t)) t := by
  have hint : IntervalIntegrable monotoneCutoffBump volume 0 t :=
    continuous_monotoneCutoffBump.intervalIntegrable 0 t
  have hd : HasDerivAt (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, monotoneCutoffBump s)
      (monotoneCutoffBump t) t :=
    intervalIntegral.integral_hasDerivAt_right hint
      (continuous_monotoneCutoffBump.stronglyMeasurableAtFilter volume (𝓝 t))
      continuous_monotoneCutoffBump.continuousAt
  exact ((hasDerivAt_const t (1 : ℝ)).sub
    (hd.const_mul (∫ s in (0 : ℝ)..1, monotoneCutoffBump s)⁻¹)).congr_deriv (by ring)

/-- `canonicalMonotoneCutoff` satisfies all axioms of `IsMonotoneCutoff`. -/
theorem isMonotoneCutoff_canonicalMonotoneCutoff :
    IsMonotoneCutoff canonicalMonotoneCutoff := by
  set I₀ : ℝ := ∫ s in (0 : ℝ)..1, monotoneCutoffBump s
  have hI₀_ge : (3 / 4 : ℝ) ≤ I₀ := monotoneCutoffBump_integral_ge
  have hI₀_pos : 0 < I₀ := by linarith
  have hderiv_eq : deriv canonicalMonotoneCutoff = fun t ↦ -(I₀⁻¹ * monotoneCutoffBump t) :=
    funext fun t ↦ (hasDerivAt_canonicalMonotoneCutoff t).deriv
  have hdiff : Differentiable ℝ canonicalMonotoneCutoff :=
    fun t ↦ (hasDerivAt_canonicalMonotoneCutoff t).differentiableAt
  have hbump_inf : ContDiff ℝ ∞ monotoneCutoffBump := monotoneCutoffBump.contDiff (n := (⊤ : ℕ∞))
  have hcontDiff_nat : ∀ n : ℕ, ContDiff ℝ n canonicalMonotoneCutoff := by
    intro n
    induction n with
    | zero => exact contDiff_zero.mpr hdiff.continuous
    | succ m _ =>
      rw [show ((m + 1 : ℕ) : ℕ∞ω) = (m : ℕ∞ω) + 1 by norm_cast, contDiff_succ_iff_deriv]
      refine ⟨hdiff, by simp, ?_⟩
      rw [hderiv_eq]
      exact ((contDiff_const.mul hbump_inf).neg).of_le (by simp)
  have hcontDiff : ContDiff ℝ ∞ canonicalMonotoneCutoff :=
    contDiff_infty.mpr hcontDiff_nat
  have hd_nonpos : ∀ t, deriv canonicalMonotoneCutoff t ≤ 0 := fun t ↦ by
    rw [hderiv_eq]
    exact neg_nonpos.mpr (mul_nonneg (inv_nonneg.mpr hI₀_pos.le) (monotoneCutoffBump.nonneg' t))
  have hanti : Antitone canonicalMonotoneCutoff :=
    antitone_of_deriv_nonpos hdiff hd_nonpos
  have hlt0 : ∀ t, t < 0 → canonicalMonotoneCutoff t = 1 := fun t ht ↦ by
    have hzero : ∫ s in (0 : ℝ)..t, monotoneCutoffBump s = 0 := by
      rw [intervalIntegral.integral_of_ge ht.le]
      have heq : EqOn monotoneCutoffBump 0 (Ioc t 0) :=
        fun s hs ↦ monotoneCutoffBump_eq_zero_of_le_zero hs.2
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc heq]
      simp
    rw [canonicalMonotoneCutoff_def, hzero, mul_zero, sub_zero]
  have hgt1 : ∀ t, 1 < t → canonicalMonotoneCutoff t = 0 := fun t ht ↦ by
    have hint : ∀ a b : ℝ, IntervalIntegrable monotoneCutoffBump volume a b :=
      fun a b ↦ continuous_monotoneCutoffBump.intervalIntegrable a b
    have htail : ∫ s in (1 : ℝ)..t, monotoneCutoffBump s = 0 := by
      rw [intervalIntegral.integral_of_le ht.le]
      have heq : EqOn monotoneCutoffBump 0 (Ioc 1 t) :=
        fun s hs ↦ monotoneCutoffBump_eq_zero_of_one_le hs.1.le
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc heq]
      simp
    have hsplit : ∫ s in (0 : ℝ)..t, monotoneCutoffBump s = I₀ := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 1) (hint 1 t), htail, add_zero]
    rw [canonicalMonotoneCutoff_def, hsplit, inv_mul_cancel₀ hI₀_pos.ne', sub_self]
  have hnonneg : ∀ t, 0 ≤ canonicalMonotoneCutoff t := fun t ↦ by
    rcases lt_or_ge 1 t with ht | ht
    · exact (hgt1 t ht).ge
    · calc (0 : ℝ) = canonicalMonotoneCutoff 2 := (hgt1 2 (by norm_num)).symm
        _ ≤ canonicalMonotoneCutoff t := hanti (by linarith)
  have hd_ge : ∀ t, -2 ≤ deriv canonicalMonotoneCutoff t := fun t ↦ by
    rw [hderiv_eq]
    have hb1 : monotoneCutoffBump t ≤ 1 := monotoneCutoffBump.le_one
    have hmul : I₀⁻¹ * monotoneCutoffBump t ≤ (3 / 4 : ℝ)⁻¹ * 1 :=
      mul_le_mul (inv_anti₀ (by norm_num) hI₀_ge) hb1 (monotoneCutoffBump.nonneg' t) (by norm_num)
    linarith
  exact ⟨hcontDiff, hanti, hnonneg, hlt0, hgt1, hd_ge⟩

end MonotoneCutoff

/-! ### 2. Abstract sublevel-cutoff monotonicity for stationary varifolds -/

section AbstractMonotonicity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)]

/-- **Abstract Varifold Cutoff Monotonicity (compact sublevel form).** Let `S` be a stationary
rectifiable `k`-varifold on `M`, `χ` a monotone cutoff, and `f : M → ℝ` a `C²` function with
compact sublevel sets `{x | f x ≤ c}`, `‖∇f‖ ≤ 1`, and `tr_W(Hess f_x) ≥ κ` for every
`k`-dimensional subspace `W ≤ TangentSpace I x`. Then for all `s ≤ r`,
`e^{κ(r - s)} ∫ χ_s(f) d‖S‖ ≤ ∫ χ_r(f) d‖S‖`. -/
theorem stationaryVarifold_cutoff_monotonicity_of_compact_sublevels {k : ℕ}
    (S : RectifiableManifoldVarifold I M k) (hStat : S.IsStationary)
    {χ : ℝ → ℝ} (hχ : IsMonotoneCutoff χ) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (hsub : ∀ c : ℝ, IsCompact {x : M | f x ≤ c})
    (hgrad : ∀ x : M, ‖mgradient I f x‖ ≤ 1)
    {κ : ℝ} (hhess :
      let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
      let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
        IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
      ∀ (x : M) (W : Submodule ℝ (TangentSpace I x)),
        Module.finrank ℝ W = k → κ ≤ subspaceHessianTrace I W f)
    {s r : ℝ} (hsr : s ≤ r) :
    Real.exp (κ * (r - s)) * ∫ x, shiftedCutoff χ s (f x) ∂S.weightMeasure ≤
      ∫ x, shiftedCutoff χ r (f x) ∂S.weightMeasure := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hf_cont : Continuous f := hf.continuous
  let G : ℝ → ℝ := fun t ↦ ∫ x, shiftedCutoff χ t (f x) ∂S.weightMeasure
  have hint_const : ∀ c C : ℝ,
      Integrable ({x : M | f x ≤ c}.indicator fun _ ↦ C) S.weightMeasure := fun c C ↦
    (integrableOn_const (hs := (S.weightMeasure_lt_top_of_isCompact (hsub c)).ne))
      |>.integrable_indicator (hsub c).isClosed.measurableSet
  have hint_G : ∀ t : ℝ, Integrable (fun x ↦ shiftedCutoff χ t (f x)) S.weightMeasure := fun t ↦ by
    have hcont : Continuous fun x ↦ shiftedCutoff χ t (f x) := by
      simp_rw [shiftedCutoff_apply]
      exact hχ.contDiff.continuous.comp (hf_cont.sub continuous_const)
    refine (hint_const (t + 1) 1).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, shiftedCutoff_apply, abs_of_nonneg (hχ.nonneg _)]
    by_cases hx : f x ≤ t + 1
    · rw [indicator_of_mem hx]; exact hχ.le_one _
    · rw [indicator_of_notMem hx, hχ.eq_zero_of_one_lt (by linarith)]
  have hint_deriv : ∀ t : ℝ, Integrable (fun x ↦ deriv χ (f x - t)) S.weightMeasure := fun t ↦ by
    have hcont : Continuous fun x ↦ deriv χ (f x - t) :=
      ((hχ.contDiff.of_le (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))).continuous_deriv le_rfl).comp
        (hf_cont.sub continuous_const)
    refine (hint_const (t + 1) 2).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    by_cases hx : f x ≤ t + 1
    · rw [indicator_of_mem hx]; exact hχ.abs_deriv_le_two _
    · rw [indicator_of_notMem hx, hχ.deriv_eq_zero_of_one_lt (by linarith), abs_zero]
  have hG_deriv : ∀ t₀ : ℝ,
      HasDerivAt G (∫ x, -deriv χ (f x - t₀) ∂S.weightMeasure) t₀ := by
    intro t₀
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun t x ↦ shiftedCutoff χ t (f x))
      (F' := fun t x ↦ -deriv χ (f x - t))
      (bound := {x : M | f x ≤ t₀ + 2}.indicator fun _ ↦ (2 : ℝ))
      (Metric.ball_mem_nhds t₀ zero_lt_one)
      (Eventually.of_forall fun t ↦ (hint_G t).aestronglyMeasurable)
      (hint_G t₀)
      ((hint_deriv t₀).neg.aestronglyMeasurable)
      (Eventually.of_forall fun x t ht ↦ ?_)
      (hint_const (t₀ + 2) 2)
      (Eventually.of_forall fun x t _ ↦ hχ.hasDerivAt_shiftedCutoff_param (f x) t)).2
    rw [Real.norm_eq_abs, abs_neg]
    have ht_lt : t < t₀ + 1 := by
      have := Metric.mem_ball.mp ht
      rw [Real.dist_eq] at this
      linarith [abs_lt.mp this]
    by_cases hx : f x ≤ t₀ + 2
    · rw [indicator_of_mem hx]; exact hχ.abs_deriv_le_two _
    · rw [indicator_of_notMem hx, hχ.deriv_eq_zero_of_one_lt (by linarith), abs_zero]
  have hdiff_ineq : ∀ t₀ : ℝ, κ * G t₀ ≤ ∫ x, -deriv χ (f x - t₀) ∂S.weightMeasure := by
    intro t₀
    let ψ : ℝ → ℝ := shiftedCutoff χ t₀
    have hψ_eq : ψ = fun u ↦ χ (u - t₀) := funext fun u ↦ shiftedCutoff_apply χ t₀ u
    have hψ_smooth : ContDiff ℝ ∞ ψ := by
      rw [hψ_eq]
      exact hχ.contDiff.comp (contDiff_id.sub contDiff_const)
    have hψ_deriv : ∀ u : ℝ, deriv ψ u = deriv χ (u - t₀) := fun u ↦ by
      have h1 : HasDerivAt χ (deriv χ (u - t₀)) (u - t₀) :=
        (hχ.contDiff.differentiable (by simp) (u - t₀)).hasDerivAt
      have h2 : HasDerivAt (fun w : ℝ ↦ w - t₀) 1 u := by
        simpa using (hasDerivAt_id' u).sub_const t₀
      have hcomp : ψ = χ ∘ fun w : ℝ ↦ w - t₀ := hψ_eq
      rw [hcomp]
      exact ((HasDerivAt.comp u h1 h2).congr_deriv (mul_one _)).deriv
    let X : (x : M) → TangentSpace I x := (ψ ∘ f) • mgradient I f
    have hGf : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, mgradient I f x⟩ : TangentBundle I M)) :=
      contMDiff_mgradient (n := 1) (by simpa only [one_add_one_eq_two] using hf)
    have hψf : ContMDiff I 𝓘(ℝ) 1 (ψ ∘ f) :=
      (((hψ_smooth.of_le (by simp)).contMDiff).comp hf).of_le (by simp)
    have hX_c1 : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)) :=
      hψf.smul_section hGf
    have hX_supp : HasCompactSupport (β := E) X := by
      refine HasCompactSupport.of_support_subset_isCompact (hsub (t₀ + 1)) fun x hx ↦ ?_
      by_contra hgt
      have h0 : ψ (f x) = 0 := shiftedCutoff_eq_zero_of_gt hχ (not_le.mp hgt)
      have hX0 : X x = 0 := by
        change ψ (f x) • mgradient I f x = 0
        rw [h0, zero_smul]
      exact hx (by rw [hX0]; rfl)
    have hstat0 : ∫ x, subspaceDivergence I (S.tangentSubspaceAt x) X ∂S.weightMeasure = 0 := by
      simpa only [S.firstVariation_def] using S.isStationary_def.mp hStat X hX_c1 hX_supp
    have hae_le : ∀ᵐ x ∂S.weightMeasure,
        shiftedCutoff χ t₀ (f x) * κ + deriv χ (f x - t₀) ≤
          subspaceDivergence I (S.tangentSubspaceAt x) X := by
      filter_upwards [S.ae_isRegularPoint] with x hx_reg
      have _ : CompleteSpace (S.tangentSubspaceAt x) := FiniteDimensional.completeSpace ℝ _
      have hdim : Module.finrank ℝ (S.tangentSubspaceAt x) = k :=
        S.finrank_tangentSubspaceAt_of_isRegularPoint hx_reg
      have htr_ge : κ ≤ subspaceHessianTrace I (S.tangentSubspaceAt x) f := hhess x _ hdim
      have hdiv_eq := subspaceDivergence_comp_smul_mgradient (S.tangentSubspaceAt x)
        (hψ_smooth.differentiable (by simp) (f x)) hf.contMDiffAt
      rw [hdiv_eq, hψ_deriv]
      have h1 : shiftedCutoff χ t₀ (f x) * κ ≤
          shiftedCutoff χ t₀ (f x) * subspaceHessianTrace I (S.tangentSubspaceAt x) f :=
        mul_le_mul_of_nonneg_left htr_ge (by rw [shiftedCutoff_apply]; exact hχ.nonneg _)
      have hproj_le : ‖(S.tangentSubspaceAt x).starProjection (mgradient I f x)‖ ^ 2 ≤ 1 := by
        have hle1 : ‖(S.tangentSubspaceAt x).starProjection (mgradient I f x)‖ ≤ 1 :=
          (Submodule.norm_starProjection_apply_le _ _).trans (hgrad x)
        nlinarith [norm_nonneg ((S.tangentSubspaceAt x).starProjection (mgradient I f x))]
      have h2 : deriv χ (f x - t₀) ≤
          deriv χ (f x - t₀) *
            ‖(S.tangentSubspaceAt x).starProjection (mgradient I f x)‖ ^ 2 := by
        have hd_np := hχ.deriv_nonpos (f x - t₀)
        nlinarith
      dsimp only [ψ]
      linarith
    have hint1 : Integrable (fun x ↦ shiftedCutoff χ t₀ (f x) * κ) S.weightMeasure :=
      (hint_G t₀).mul_const κ
    have hint2 : Integrable (fun x ↦ deriv χ (f x - t₀)) S.weightMeasure := hint_deriv t₀
    have hint_rhs := S.integrable_subspaceDivergence_of_hasCompactSupport hX_c1 hX_supp
    have hint_ineq : ∫ x, shiftedCutoff χ t₀ (f x) * κ + deriv χ (f x - t₀) ∂S.weightMeasure ≤
        ∫ x, subspaceDivergence I (S.tangentSubspaceAt x) X ∂S.weightMeasure :=
      integral_mono_ae (hint1.add hint2) hint_rhs hae_le
    rw [hstat0, integral_add hint1 hint2, integral_mul_const] at hint_ineq
    rw [integral_neg]
    dsimp only [G]
    linarith
  let Hfun : ℝ → ℝ := fun t ↦ Real.exp (-κ * t) * G t
  have hH_deriv : ∀ t : ℝ,
      HasDerivAt Hfun
        (Real.exp (-κ * t) * ((∫ x, -deriv χ (f x - t) ∂S.weightMeasure) - κ * G t)) t := by
    intro t
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-κ * u)) (Real.exp (-κ * t) * (-κ)) t := by
      simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (-κ)).exp
    exact (hexp.mul (hG_deriv t)).congr_deriv (by ring)
  have hH_mono : Monotone Hfun := by
    refine monotone_of_deriv_nonneg (fun t ↦ (hH_deriv t).differentiableAt) fun t ↦ ?_
    rw [(hH_deriv t).deriv]
    exact mul_nonneg (Real.exp_nonneg _) (sub_nonneg.mpr (hdiff_ineq t))
  have hHs_le := hH_mono hsr
  have hmul := mul_le_mul_of_nonneg_left hHs_le (Real.exp_nonneg (κ * r))
  calc Real.exp (κ * (r - s)) * G s
      = Real.exp (κ * r) * (Real.exp (-κ * s) * G s) := by
          rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ Real.exp (κ * r) * (Real.exp (-κ * r) * G r) := hmul
    _ = G r := by
          rw [← mul_assoc, ← Real.exp_add, show κ * r + -κ * r = 0 by ring, Real.exp_zero, one_mul]

/-- **Abstract Varifold Cutoff Monotonicity (proper nonnegative `f` form).** -/
theorem stationaryVarifold_cutoff_monotonicity {k : ℕ}
    (S : RectifiableManifoldVarifold I M k) (hStat : S.IsStationary)
    {χ : ℝ → ℝ} (hχ : IsMonotoneCutoff χ) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (hproper : IsProperMap f) (hnonneg : ∀ x : M, 0 ≤ f x)
    (hgrad : ∀ x : M, ‖mgradient I f x‖ ≤ 1)
    {κ : ℝ} (hhess :
      let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
      let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
        IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
      ∀ (x : M) (W : Submodule ℝ (TangentSpace I x)),
        Module.finrank ℝ W = k → κ ≤ subspaceHessianTrace I W f)
    {s r : ℝ} (hsr : s ≤ r) :
    Real.exp (κ * (r - s)) * ∫ x, shiftedCutoff χ s (f x) ∂S.weightMeasure ≤
      ∫ x, shiftedCutoff χ r (f x) ∂S.weightMeasure := by
  refine stationaryVarifold_cutoff_monotonicity_of_compact_sublevels S hStat hχ hf
    (fun c ↦ ?_) hgrad hhess hsr
  have heq : {x : M | f x ≤ c} = f ⁻¹' Icc 0 c :=
    Set.ext fun x ↦ ⟨fun hx ↦ ⟨hnonneg x, hx⟩, fun hx ↦ hx.2⟩
  rw [heq]
  exact hproper.isCompact_preimage isCompact_Icc

end AbstractMonotonicity

/-! ### 3. Concrete Euclidean witness -/

/-- Concrete evaluation of `stationaryVarifold_cutoff_monotonicity_of_compact_sublevels` on the
stationary `0`-varifold `euclideanSubspaceVarifold ⊥` on `ℝ` with `f(x) = √(1 + x²)`. -/
theorem euclideanPointVarifold_cutoff_monotonicity_witness :
    let S := euclideanSubspaceVarifold (⊥ : Submodule ℝ ℝ) (finrank_bot ℝ ℝ)
    let f : ℝ → ℝ := fun x ↦ Real.sqrt (1 + x ^ 2)
    ∫ x, shiftedCutoff canonicalMonotoneCutoff 1 (f x) ∂S.weightMeasure ≤
      ∫ x, shiftedCutoff canonicalMonotoneCutoff 2 (f x) ∂S.weightMeasure := by
  let S := euclideanSubspaceVarifold (⊥ : Submodule ℝ ℝ) (finrank_bot ℝ ℝ)
  let f : ℝ → ℝ := fun x ↦ Real.sqrt (1 + x ^ 2)
  have hf_cd : ContDiff ℝ ∞ f :=
    (contDiff_const.add (contDiff_id.pow 2)).sqrt fun x ↦ by positivity
  have hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) 2 f := (hf_cd.of_le (by simp)).contMDiff
  have hsub : ∀ c : ℝ, IsCompact {x : ℝ | f x ≤ c} := fun c ↦ by
    refine (isCompact_closedBall (0 : ℝ) (max c 0)).of_isClosed_subset
      (isClosed_le hf_cd.continuous continuous_const) fun x hx ↦ ?_
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
    have hc : f x ≤ max c 0 := le_trans hx (le_max_left c 0)
    have hsq : x ^ 2 ≤ (max c 0) ^ 2 := by
      have h1 : 1 + x ^ 2 ≤ (max c 0) ^ 2 := by
        have := (Real.sqrt_le_iff.mp hc).2
        exact this
      linarith
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (le_max_right c 0))
  have hgrad : ∀ x : ℝ, ‖mgradient 𝓘(ℝ, ℝ) f x‖ ≤ 1 := fun x ↦ by
    have hd : HasDerivAt f (x / Real.sqrt (1 + x ^ 2)) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (0 + 2 * x) x :=
        (hasDerivAt_const x (1 : ℝ)).add (by simpa using hasDerivAt_pow 2 x)
      have hsqrt_ne : Real.sqrt (1 + x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      exact (h1.sqrt (by positivity)).congr_deriv (by field_simp [hsqrt_ne]; ring)
    rw [norm_mgradient_eq_norm_mvfderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      hd.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
      Real.norm_eq_abs, abs_mul, one_mul]
    have hv_norm : |NormedSpace.fromTangentSpace x v| = ‖v‖ := by
      rw [← Real.norm_eq_abs]
      exact norm_tangentSpace_vectorSpace.symm
    rw [hv_norm, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
    have hle : |x| / Real.sqrt (1 + x ^ 2) ≤ 1 := by
      rw [div_le_one (Real.sqrt_pos.mpr (by positivity))]
      exact Real.le_sqrt_of_sq_le (by nlinarith [sq_abs x])
    nlinarith [norm_nonneg v]
  have hhess : ∀ (x : ℝ) (W : Submodule ℝ (TangentSpace 𝓘(ℝ, ℝ) x)),
      Module.finrank ℝ W = 0 → (0 : ℝ) ≤ subspaceHessianTrace 𝓘(ℝ, ℝ) W f := fun x W hW ↦ by
    rw [Submodule.finrank_eq_zero.mp hW, subspaceHessianTrace_bot]
  have h := stationaryVarifold_cutoff_monotonicity_of_compact_sublevels S
    (isStationary_euclideanSubspaceVarifold (⊥ : Submodule ℝ ℝ) (finrank_bot ℝ ℝ))
    isMonotoneCutoff_canonicalMonotoneCutoff hf hsub hgrad hhess (s := 1) (r := 2) (by norm_num)
  simpa using h

end TauCeti.Manifold
