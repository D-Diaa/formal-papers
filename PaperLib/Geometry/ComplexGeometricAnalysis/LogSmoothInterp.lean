/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Geometry.ComplexGeometricAnalysis.RegularizedMax
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth Convex Logarithmic Interpolation and Radial Smoothing

This module constructs an explicit smooth convex logarithmic interpolation function and the
resulting smooth antitone radial logarithmic cutoff family on `ℂ` for complex geometric analysis
and pluripotential regularization, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

* **Smooth convex logarithmic interpolation**: constructs an explicit smooth convex function
  `PaperLib.Geometry.ComplexGeometricAnalysis.logSmoothInterp : ℝ → ℝ` equal to
  `x ↦ Real.exp x - 1` on `(-∞, -1]` and `x ↦ x` on `[0, +∞)`, with first derivative in `[0, 1]`,
  nonnegative second derivative, identity domination `x ≤ logSmoothInterp x`, and antitone
  convergence `logSmoothInterp (x + k) - k → x` as `k → ∞`.
* **Smooth radial logarithmic cutoff**: constructs the smooth antitone radial family
  `PaperLib.Geometry.ComplexGeometricAnalysis.logRadialSmoothing : ℝ → ℂ → ℝ` agreeing with
  `τ ↦ Real.log (‖τ‖ ^ 2) - Real.log (1 + ‖τ‖ ^ 2)` outside `‖τ‖ ≥ Real.exp (-k / 2)`, agreeing
  with `τ ↦ Real.exp k * ‖τ‖ ^ 2 - 1 - k - Real.log (1 + ‖τ‖ ^ 2)` inside
  `‖τ‖ ≤ Real.exp (-(k + 1) / 2)`, and converging pointwise off `0` as `k → ∞`.

## Main definitions

* `PaperLib.Geometry.ComplexGeometricAnalysis.logSmoothInterp`: smooth convex transition between
  `x ↦ Real.exp x - 1` on `(-∞, -1]` and `x ↦ x` on `[0, +∞)`.
* `PaperLib.Geometry.ComplexGeometricAnalysis.logRadialSmoothing`: smooth antitone radial
  logarithmic cutoff on `ℂ`.

## Main results

* `PaperLib.Geometry.ComplexGeometricAnalysis.logSmoothInterp_def`,
  `PaperLib.Geometry.ComplexGeometricAnalysis.contDiff_logSmoothInterp`,
  `PaperLib.Geometry.ComplexGeometricAnalysis.logSmoothInterp_eq_self`,
  `PaperLib.Geometry.ComplexGeometricAnalysis.logSmoothInterp_zero`,
  `PaperLib.Geometry.ComplexGeometricAnalysis.logSmoothInterp_eq_exp_sub_one`,
  `PaperLib.Geometry.ComplexGeometricAnalysis.deriv_logSmoothInterp_mem_Icc`,
  `PaperLib.Geometry.ComplexGeometricAnalysis.deriv_deriv_logSmoothInterp_nonneg`,
  `PaperLib.Geometry.ComplexGeometricAnalysis.convexOn_logSmoothInterp`,
  `PaperLib.Geometry.ComplexGeometricAnalysis.self_le_logSmoothInterp`,
  `PaperLib.Geometry.ComplexGeometricAnalysis.logSmoothInterp_shift_antitone`,
  `PaperLib.Geometry.ComplexGeometricAnalysis.tendsto_logSmoothInterp_shift`.
* `PaperLib.Geometry.ComplexGeometricAnalysis.logRadialSmoothing_def`,
  `PaperLib.Geometry.ComplexGeometricAnalysis.logRadialSmoothing_zero`,
  `PaperLib.Geometry.ComplexGeometricAnalysis.logRadialSmoothing_eq_of_ge`,
  `PaperLib.Geometry.ComplexGeometricAnalysis.logRadialSmoothing_eq_of_le`,
  `PaperLib.Geometry.ComplexGeometricAnalysis.contDiff_logRadialSmoothing`,
  `PaperLib.Geometry.ComplexGeometricAnalysis.logRadialSmoothing_antitone`,
  `PaperLib.Geometry.ComplexGeometricAnalysis.tendsto_logRadialSmoothing_of_ne_zero`.

## References

* J.-P. Demailly, *Regularization of closed positive currents of type (1,1) by the flow of a
  Chern connection*, in *Contributions to Complex Analysis and Analytic Geometry*, Aspects of
  Mathematics E **26**, Vieweg, 1994, 105–126. DOI: 10.1007/978-3-663-14196-9_4.
* M. Klimek, *Pluripotential Theory*, Oxford University Press, 1991.
  DOI: 10.1093/oso/9780198535683.001.0001.
* V. Guedj and A. Zeriahi, *Degenerate Complex Monge–Ampère Equations*, EMS Tracts in
  Mathematics **26**, European Mathematical Society, 2016. DOI: 10.4171/167.
-/

public section
noncomputable section

open Filter Metric Set
open scoped ContDiff Topology

namespace PaperLib.Geometry.ComplexGeometricAnalysis

section LogSmoothInterp

open TauCeti

private lemma hasDerivAt_regStep_general (ε t : ℝ) :
    HasDerivAt (regStep ε) (ε⁻¹ * regKernel (t / ε)) t := by
  have hcdf (y : ℝ) : HasDerivAt (fun x : ℝ ↦ ∫ s in (-1 : ℝ)..x, regKernel s) (regKernel y) y :=
    intervalIntegral.integral_hasDerivAt_right
      (continuous_regKernel.intervalIntegrable (-1) y)
      (continuous_regKernel.stronglyMeasurableAtFilter _ _) continuous_regKernel.continuousAt
  have hcomp := (hcdf (t / ε)).comp t ((hasDerivAt_id' t).div_const ε)
  have hfun : (fun x : ℝ ↦ ∫ s in (-1 : ℝ)..x, regKernel s) ∘ (fun x : ℝ ↦ x / ε) = regStep ε :=
    funext fun x ↦ (regStep_def ε x).symm
  rw [hfun] at hcomp
  exact hcomp.congr_deriv (by rw [one_div, mul_comm])

private lemma integral_exp_eq (a b : ℝ) :
    ∫ t in a..b, Real.exp t = Real.exp b - Real.exp a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ Real.hasDerivAt_exp t)
    (Real.continuous_exp.intervalIntegrable a b)

private def interpKernel (x : ℝ) : ℝ :=
  Real.exp x * (1 - regStep (1 / 32) (x + 31 / 32))

private lemma contDiff_interpKernel : ContDiff ℝ ∞ interpKernel :=
  Real.contDiff_exp.mul
    (contDiff_const.sub ((contDiff_regStep (1 / 32)).comp (contDiff_id.add contDiff_const)))

private lemma interpKernel_nonneg (x : ℝ) : 0 ≤ interpKernel x :=
  mul_nonneg (Real.exp_pos x).le (sub_nonneg.mpr (regStep_mem_Icc (1 / 32) (x + 31 / 32)).2)

private lemma interpKernel_eq_exp_of_le {x : ℝ} (hx : x ≤ -1) : interpKernel x = Real.exp x := by
  rw [interpKernel, regStep_eq_zero_of_le_neg (by norm_num) (by linarith)]
  ring

private lemma interpKernel_eq_zero_of_ge {x : ℝ} (hx : -(15 / 16 : ℝ) ≤ x) :
    interpKernel x = 0 := by
  rw [interpKernel, regStep_eq_one_of_ge (by norm_num) (by linarith)]
  ring

private def interpRamp (x : ℝ) : ℝ :=
  Real.exp (-1) + ∫ t in (-1 : ℝ)..x, interpKernel t

private lemma hasDerivAt_interpRamp (x : ℝ) : HasDerivAt interpRamp (interpKernel x) x := by
  have hint := intervalIntegral.integral_hasDerivAt_right
    (contDiff_interpKernel.continuous.intervalIntegrable (-1) x)
    (contDiff_interpKernel.continuous.stronglyMeasurableAtFilter _ _)
    contDiff_interpKernel.continuous.continuousAt
  change HasDerivAt (fun u ↦ Real.exp (-1) + ∫ t in (-1 : ℝ)..u, interpKernel t) (interpKernel x) x
  simpa only [zero_add] using (hasDerivAt_const x (Real.exp (-1))).fun_add hint

private lemma contDiff_interpRamp : ContDiff ℝ ∞ interpRamp := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun x ↦ (hasDerivAt_interpRamp x).differentiableAt, ?_⟩
  rw [show deriv interpRamp = interpKernel from funext fun x ↦ (hasDerivAt_interpRamp x).deriv]
  exact contDiff_interpKernel

private lemma interpRamp_eq_exp_of_le {x : ℝ} (hx : x ≤ -1) : interpRamp x = Real.exp x := by
  rw [interpRamp, intervalIntegral.integral_symm]
  have hcongr : ∫ t in x..(-1 : ℝ), interpKernel t = ∫ t in x..(-1 : ℝ), Real.exp t :=
    intervalIntegral.integral_congr fun t ht ↦
      interpKernel_eq_exp_of_le ((Set.uIcc_of_le hx ▸ ht).2)
  rw [hcongr, integral_exp_eq]
  ring

private def interpPlateau : ℝ := interpRamp (-(15 / 16))

private lemma interpRamp_eq_plateau_of_ge {x : ℝ} (hx : -(15 / 16 : ℝ) ≤ x) :
    interpRamp x = interpPlateau := by
  rw [interpRamp, interpPlateau, interpRamp, ← intervalIntegral.integral_add_adjacent_intervals
    (contDiff_interpKernel.continuous.intervalIntegrable (-1) (-(15 / 16)))
    (contDiff_interpKernel.continuous.intervalIntegrable (-(15 / 16)) x)]
  have hz : ∫ t in (-(15 / 16 : ℝ))..x, interpKernel t = 0 :=
    intervalIntegral.integral_zero_ae (Eventually.of_forall fun t ht ↦
      interpKernel_eq_zero_of_ge ((Set.uIoc_of_le hx ▸ ht).1.le))
  rw [hz, add_zero]

private lemma exp_neg_one_bounds :
    (367 / 1000 : ℝ) < Real.exp (-1) ∧ Real.exp (-1) < 37 / 100 := by
  have hgt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hlt : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have hpos : 0 < Real.exp 1 := Real.exp_pos 1
  rw [Real.exp_neg, ← one_div]
  exact ⟨(lt_div_iff₀ hpos).mpr (by linarith), (div_lt_iff₀ hpos).mpr (by linarith)⟩

private lemma interpPlateau_bounds :
    Real.exp (-1) ≤ interpPlateau ∧ interpPlateau ≤ Real.exp (-1) + 1 / 16 := by
  have hlo : (0 : ℝ) ≤ ∫ t in (-1 : ℝ)..(-(15 / 16)), interpKernel t :=
    intervalIntegral.integral_nonneg (by norm_num) fun t _ ↦ interpKernel_nonneg t
  have hhi : ∫ t in (-1 : ℝ)..(-(15 / 16)), interpKernel t ≤ 1 / 16 := by
    have hle : ∫ t in (-1 : ℝ)..(-(15 / 16)), interpKernel t ≤
        ∫ _t in (-1 : ℝ)..(-(15 / 16)), (1 : ℝ) := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        (contDiff_interpKernel.continuous.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) fun t ht ↦ ?_
      have h1 : 1 - regStep (1 / 32) (t + 31 / 32) ≤ 1 := by
        linarith [(regStep_mem_Icc (1 / 32) (t + 31 / 32)).1]
      have hexp : Real.exp t ≤ 1 := by
        simpa [Real.exp_zero] using Real.exp_le_exp.mpr (by linarith [ht.2] : t ≤ 0)
      calc
        interpKernel t ≤ Real.exp t * 1 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos t).le
        _ ≤ 1 := by linarith
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hle
    linarith
  dsimp [interpPlateau, interpRamp]
  exact ⟨by linarith, by linarith⟩

private def interpShift : ℝ :=
  -((1 - Real.exp (-1) - ∫ t in (-1 : ℝ)..0, interpRamp t) / (1 - interpPlateau))

private lemma interpShift_mem_Icc : interpShift ∈ Set.Icc (-(7 / 8 : ℝ)) (-(1 / 8)) := by
  have hmono : Monotone interpRamp :=
    monotone_of_hasDerivAt_nonneg hasDerivAt_interpRamp interpKernel_nonneg
  have hint := contDiff_interpRamp.continuous.intervalIntegrable (μ := MeasureTheory.volume) (-1) 0
  have hlo : ∫ _t in (-1 : ℝ)..0, Real.exp (-1) ≤ ∫ t in (-1 : ℝ)..0, interpRamp t :=
    intervalIntegral.integral_mono_on (by norm_num)
      (continuous_const.intervalIntegrable _ _) hint fun t ht ↦ by
        simpa only [interpRamp_eq_exp_of_le le_rfl] using hmono ht.1
  have hhi : ∫ t in (-1 : ℝ)..0, interpRamp t ≤ ∫ _t in (-1 : ℝ)..0, interpPlateau :=
    intervalIntegral.integral_mono_on (by norm_num) hint
      (continuous_const.intervalIntegrable _ _) fun t ht ↦ by
        simpa only [interpRamp_eq_plateau_of_ge (by norm_num : -(15 / 16 : ℝ) ≤ 0)] using hmono ht.2
  simp only [intervalIntegral.integral_const, sub_neg_eq_add, zero_add, smul_eq_mul,
    one_mul] at hlo hhi
  have hp_bd := interpPlateau_bounds
  have he_bd := exp_neg_one_bounds
  have hp_pos : 0 < 1 - interpPlateau := by linarith
  dsimp [interpShift]
  exact ⟨by rw [neg_le_neg_iff, div_le_iff₀ hp_pos]; linarith,
    by rw [neg_le_neg_iff, le_div_iff₀ hp_pos]; linarith⟩

private lemma integral_regStep_sub_eq_neg {c : ℝ} (hc : c ∈ Set.Icc (-(7 / 8 : ℝ)) (-(1 / 8))) :
    ∫ t in (-1 : ℝ)..0, regStep (1 / 16) (t - c) = -c := by
  rw [intervalIntegral.integral_comp_sub_right (fun u ↦ regStep (1 / 16) u) c, zero_sub]
  have hcont : Continuous (regStep (1 / 16)) := (contDiff_regStep (1 / 16)).continuous
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) (-(1 / 16 : ℝ)) (-1 - c))
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) (-1 - c) (-c))
  have h1 : ∫ u in (-(1 / 16 : ℝ))..(-1 - c), regStep (1 / 16) u = 0 := by
    rw [← regMax_def]
    exact regMax_eq_zero_of_le_neg (by norm_num) (by linarith [hc.1])
  have h2 : ∫ u in (-(1 / 16 : ℝ))..(-c), regStep (1 / 16) u = -c := by
    rw [← regMax_def]
    exact regMax_eq_id_of_ge (by norm_num) (by linarith [hc.2])
  linarith

private def interpDeriv (x : ℝ) : ℝ :=
  interpRamp x + (1 - interpPlateau) * regStep (1 / 16) (x - interpShift)

private lemma contDiff_interpDeriv : ContDiff ℝ ∞ interpDeriv :=
  contDiff_interpRamp.add
    (contDiff_const.mul ((contDiff_regStep (1 / 16)).comp (contDiff_id.sub contDiff_const)))

private lemma hasDerivAt_interpDeriv (x : ℝ) :
    HasDerivAt interpDeriv
      (interpKernel x + (1 - interpPlateau) * ((1 / 16 : ℝ)⁻¹ *
        regKernel ((x - interpShift) / (1 / 16)))) x := by
  have hstep : HasDerivAt (fun t : ℝ ↦ regStep (1 / 16) (t - interpShift))
      ((1 / 16 : ℝ)⁻¹ * regKernel ((x - interpShift) / (1 / 16))) x := by
    have hcomp := (hasDerivAt_regStep_general (1 / 16) (x - interpShift)).comp x
      ((hasDerivAt_id' x).sub_const interpShift)
    simpa only [Function.comp_def, mul_one] using hcomp
  exact (hasDerivAt_interpRamp x).fun_add (hstep.const_mul (1 - interpPlateau))

private lemma deriv_interpDeriv_nonneg (x : ℝ) : 0 ≤ deriv interpDeriv x := by
  rw [(hasDerivAt_interpDeriv x).deriv]
  have hk := interpKernel_nonneg x
  have hp : 0 ≤ 1 - interpPlateau := by linarith [interpPlateau_bounds.2, exp_neg_one_bounds.2]
  have hrk := regKernel_nonneg ((x - interpShift) / (1 / 16))
  positivity

private lemma interpDeriv_eq_exp_of_le {x : ℝ} (hx : x ≤ -1) : interpDeriv x = Real.exp x := by
  rw [interpDeriv, interpRamp_eq_exp_of_le hx,
    regStep_eq_zero_of_le_neg (by norm_num) (by linarith [interpShift_mem_Icc.1]), mul_zero,
    add_zero]

private lemma interpDeriv_eq_one_of_nonneg {x : ℝ} (hx : 0 ≤ x) : interpDeriv x = 1 := by
  rw [interpDeriv, interpRamp_eq_plateau_of_ge (by linarith),
    regStep_eq_one_of_ge (by norm_num) (by linarith [interpShift_mem_Icc.2])]
  ring

private lemma interpDeriv_mem_Icc (x : ℝ) : interpDeriv x ∈ Set.Icc (0 : ℝ) 1 := by
  have hmono : Monotone interpDeriv :=
    monotone_of_hasDerivAt_nonneg hasDerivAt_interpDeriv fun t ↦ by
      rw [← (hasDerivAt_interpDeriv t).deriv]
      exact deriv_interpDeriv_nonneg t
  rcases le_or_gt x (-1) with hx1 | hx1
  · rw [interpDeriv_eq_exp_of_le hx1]
    exact ⟨(Real.exp_pos x).le, by simpa [Real.exp_zero] using Real.exp_le_exp.mpr (by linarith)⟩
  · rcases le_or_gt 0 x with hx2 | hx2
    · rw [interpDeriv_eq_one_of_nonneg hx2]
      exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨(Real.exp_pos (-1)).le.trans
        (by simpa [interpDeriv_eq_exp_of_le le_rfl] using hmono hx1.le),
        by simpa [interpDeriv_eq_one_of_nonneg le_rfl] using hmono hx2.le⟩

private lemma integral_interpDeriv_neg_one_zero :
    ∫ t in (-1 : ℝ)..0, interpDeriv t = 1 - Real.exp (-1) := by
  have h1 := contDiff_interpRamp.continuous.intervalIntegrable (μ := MeasureTheory.volume) (-1) 0
  have h2 : IntervalIntegrable
      (fun t ↦ (1 - interpPlateau) * regStep (1 / 16) (t - interpShift))
      MeasureTheory.volume (-1 : ℝ) 0 :=
    (continuous_const.mul ((contDiff_regStep (1 / 16)).continuous.comp
      (continuous_id.sub continuous_const))).intervalIntegrable _ _
  have hsum : ∫ t in (-1 : ℝ)..0, interpDeriv t =
      (∫ t in (-1 : ℝ)..0, interpRamp t) +
        (1 - interpPlateau) * ∫ t in (-1 : ℝ)..0, regStep (1 / 16) (t - interpShift) := by
    simp only [interpDeriv]
    rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul]
  rw [hsum, integral_regStep_sub_eq_neg interpShift_mem_Icc]
  have hp_ne : 1 - interpPlateau ≠ 0 := by linarith [interpPlateau_bounds.2, exp_neg_one_bounds.2]
  dsimp [interpShift]
  field_simp [hp_ne]
  ring

/-- Explicit smooth convex interpolation function `logSmoothInterp : ℝ → ℝ` equal to
`x ↦ Real.exp x - 1` on `(-∞, -1]` and to `x ↦ x` on `[0, +∞)`, with first derivative in `[0, 1]`
and nonnegative second derivative everywhere. -/
def logSmoothInterp (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, interpDeriv t

private lemma hasDerivAt_logSmoothInterp (x : ℝ) :
    HasDerivAt logSmoothInterp (interpDeriv x) x :=
  intervalIntegral.integral_hasDerivAt_right
    (contDiff_interpDeriv.continuous.intervalIntegrable 0 x)
    (contDiff_interpDeriv.continuous.stronglyMeasurableAtFilter _ _)
    contDiff_interpDeriv.continuous.continuousAt

/-- Fundamental-theorem-of-calculus representation of
`PaperLib.Geometry.ComplexGeometricAnalysis.logSmoothInterp`. -/
theorem logSmoothInterp_def (x : ℝ) :
    logSmoothInterp x = ∫ t in (0 : ℝ)..x, deriv logSmoothInterp t := by
  rw [show deriv logSmoothInterp = interpDeriv from
    funext fun t ↦ (hasDerivAt_logSmoothInterp t).deriv]
  rfl

/-- **Smoothness of `logSmoothInterp`:** `logSmoothInterp` is `C^∞` on `ℝ`. -/
theorem contDiff_logSmoothInterp : ContDiff ℝ ∞ logSmoothInterp := by
  refine contDiff_infty_iff_deriv.mpr
    ⟨fun x ↦ (hasDerivAt_logSmoothInterp x).differentiableAt, ?_⟩
  rw [show deriv logSmoothInterp = interpDeriv from
    funext fun t ↦ (hasDerivAt_logSmoothInterp t).deriv]
  exact contDiff_interpDeriv

/-- **Upper exactness of `logSmoothInterp`:** for `0 ≤ x`, `logSmoothInterp x = x`. -/
theorem logSmoothInterp_eq_self {x : ℝ} (hx : 0 ≤ x) : logSmoothInterp x = x := by
  have hcongr : ∫ t in (0 : ℝ)..x, interpDeriv t = ∫ _t in (0 : ℝ)..x, (1 : ℝ) :=
    intervalIntegral.integral_congr fun t ht ↦
      interpDeriv_eq_one_of_nonneg ((Set.uIcc_of_le hx ▸ ht).1)
  change ∫ t in (0 : ℝ)..x, interpDeriv t = x
  rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]

/-- Evaluation of `PaperLib.Geometry.ComplexGeometricAnalysis.logSmoothInterp` at `0` vanishes. -/
@[simp]
theorem logSmoothInterp_zero : logSmoothInterp 0 = 0 :=
  logSmoothInterp_eq_self le_rfl

/-- **Lower exactness of `logSmoothInterp`:** for `x ≤ -1`,
`logSmoothInterp x = Real.exp x - 1`. -/
theorem logSmoothInterp_eq_exp_sub_one {x : ℝ} (hx : x ≤ -1) :
    logSmoothInterp x = Real.exp x - 1 := by
  change ∫ t in (0 : ℝ)..x, interpDeriv t = Real.exp x - 1
  rw [intervalIntegral.integral_symm,
    ← intervalIntegral.integral_add_adjacent_intervals
      (contDiff_interpDeriv.continuous.intervalIntegrable x (-1))
      (contDiff_interpDeriv.continuous.intervalIntegrable (-1) 0),
    integral_interpDeriv_neg_one_zero]
  have hcongr : ∫ t in x..(-1 : ℝ), interpDeriv t = ∫ t in x..(-1 : ℝ), Real.exp t :=
    intervalIntegral.integral_congr fun t ht ↦
      interpDeriv_eq_exp_of_le ((Set.uIcc_of_le hx ▸ ht).2)
  rw [hcongr, integral_exp_eq]
  ring

/-- **First-derivative bounds:** `deriv logSmoothInterp x ∈ [0, 1]` for every `x : ℝ`. -/
theorem deriv_logSmoothInterp_mem_Icc (x : ℝ) :
    deriv logSmoothInterp x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [(hasDerivAt_logSmoothInterp x).deriv]
  exact interpDeriv_mem_Icc x

/-- **Second-derivative nonnegativity:** `0 ≤ deriv (deriv logSmoothInterp) x` for every
`x : ℝ`. -/
theorem deriv_deriv_logSmoothInterp_nonneg (x : ℝ) :
    0 ≤ deriv (deriv logSmoothInterp) x := by
  rw [show deriv logSmoothInterp = interpDeriv from
    funext fun t ↦ (hasDerivAt_logSmoothInterp t).deriv]
  exact deriv_interpDeriv_nonneg x

/-- **Global convexity:** `logSmoothInterp` is convex on all of `ℝ`. -/
theorem convexOn_logSmoothInterp : ConvexOn ℝ Set.univ logSmoothInterp := by
  refine convexOn_of_deriv2_nonneg convex_univ
    contDiff_logSmoothInterp.continuous.continuousOn
    (contDiff_logSmoothInterp.differentiable (by simp)).differentiableOn
    ((contDiff_infty_iff_deriv.mp contDiff_logSmoothInterp).2.differentiable
      (by simp)).differentiableOn fun x _ ↦ ?_
  simpa only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq] using
    deriv_deriv_logSmoothInterp_nonneg x

private lemma antitone_logSmoothInterp_sub_id : Antitone (fun u : ℝ ↦ logSmoothInterp u - u) :=
  antitone_of_hasDerivAt_nonpos
    (fun u ↦ (hasDerivAt_logSmoothInterp u).fun_sub (hasDerivAt_id u))
    (fun u ↦ sub_nonpos.mpr (interpDeriv_mem_Icc u).2)

/-- **Domination of the identity:** `x ≤ logSmoothInterp x` for every `x : ℝ`. -/
theorem self_le_logSmoothInterp (x : ℝ) : x ≤ logSmoothInterp x := by
  rcases le_or_gt x 0 with hx | hx
  · have h0 := antitone_logSmoothInterp_sub_id hx
    simp only [logSmoothInterp_zero, sub_self] at h0
    linarith
  · rw [logSmoothInterp_eq_self hx.le]

/-- **Shift antitonicity:** for every `x : ℝ`, the family `k ↦ logSmoothInterp (x + k) - k` is
antitone in `k : ℝ`. -/
theorem logSmoothInterp_shift_antitone (x : ℝ) :
    Antitone (fun k : ℝ ↦ logSmoothInterp (x + k) - k) := by
  intro k₁ k₂ hk
  have h := antitone_logSmoothInterp_sub_id (add_le_add (le_refl x) hk)
  dsimp only at h ⊢
  linarith

/-- **Shift convergence:** for every `x : ℝ`, `logSmoothInterp (x + k) - k → x` as `k → ∞` along
`ℕ`. -/
theorem tendsto_logSmoothInterp_shift (x : ℝ) :
    Filter.Tendsto (fun k : ℕ ↦ logSmoothInterp (x + (k : ℝ)) - (k : ℝ)) Filter.atTop (𝓝 x) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop ⌈-x⌉₊] with k hk
  have hle : -x ≤ (k : ℝ) := (Nat.le_ceil (-x)).trans (Nat.cast_le.mpr hk)
  rw [logSmoothInterp_eq_self (by linarith)]
  ring

/-- Smooth radial logarithmic cutoff on `ℂ` with scale parameter `k : ℝ`: equals
`log (‖τ‖²) - log (1 + ‖τ‖²)` outside the disk `‖τ‖ ≥ exp (-k / 2)` and equals the smooth
quadratic expression `exp k * ‖τ‖² - 1 - k - log (1 + ‖τ‖²)` inside `‖τ‖ ≤ exp (-(k + 1) / 2)`. -/
def logRadialSmoothing (k : ℝ) (τ : ℂ) : ℝ :=
  if τ = 0 then -1 - k
  else logSmoothInterp (Real.log (‖τ‖ ^ 2) + k) - k - Real.log (1 + ‖τ‖ ^ 2)

/-- Definitional formula for `PaperLib.Geometry.ComplexGeometricAnalysis.logRadialSmoothing`. -/
theorem logRadialSmoothing_def (k : ℝ) (τ : ℂ) :
    logRadialSmoothing k τ =
      if τ = 0 then -1 - k
      else logSmoothInterp (Real.log (‖τ‖ ^ 2) + k) - k - Real.log (1 + ‖τ‖ ^ 2) := (rfl)

/-- Evaluation of `PaperLib.Geometry.ComplexGeometricAnalysis.logRadialSmoothing` at the origin. -/
@[simp]
theorem logRadialSmoothing_zero (k : ℝ) : logRadialSmoothing k 0 = -1 - k := by
  simp [logRadialSmoothing_def]

/-- **Outer exactness of `logRadialSmoothing`:** for `Real.exp (-k / 2) ≤ ‖τ‖`,
`logRadialSmoothing k τ = Real.log (‖τ‖ ^ 2) - Real.log (1 + ‖τ‖ ^ 2)`. -/
theorem logRadialSmoothing_eq_of_ge {k : ℝ} {τ : ℂ} (hτ : Real.exp (-k / 2) ≤ ‖τ‖) :
    logRadialSmoothing k τ = Real.log (‖τ‖ ^ 2) - Real.log (1 + ‖τ‖ ^ 2) := by
  have hne : τ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (Real.exp_pos _) hτ)
  have hsq : Real.exp (-k) ≤ ‖τ‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (Real.exp_pos _).le hτ 2
    rwa [← Real.exp_nat_mul, show (2 : ℕ) * (-k / 2) = -k by push_cast; ring] at h1
  have hlog : -k ≤ Real.log (‖τ‖ ^ 2) := by
    rw [← Real.log_exp (-k)]
    exact Real.log_le_log (Real.exp_pos _) hsq
  rw [logRadialSmoothing_def, ite_eq_right (fun h ↦ False.elim (hne h)),
    logSmoothInterp_eq_self (by linarith)]
  ring

/-- **Inner exactness of `logRadialSmoothing`:** for `‖τ‖ ≤ Real.exp (-(k + 1) / 2)`,
`logRadialSmoothing k τ = Real.exp k * ‖τ‖ ^ 2 - 1 - k - Real.log (1 + ‖τ‖ ^ 2)`. -/
theorem logRadialSmoothing_eq_of_le {k : ℝ} {τ : ℂ} (hτ : ‖τ‖ ≤ Real.exp (-(k + 1) / 2)) :
    logRadialSmoothing k τ = Real.exp k * ‖τ‖ ^ 2 - 1 - k - Real.log (1 + ‖τ‖ ^ 2) := by
  by_cases h0 : τ = 0
  · subst h0
    simp [logRadialSmoothing_zero]
  · have hsq_pos : 0 < ‖τ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h0)
    have hsq : ‖τ‖ ^ 2 ≤ Real.exp (-(k + 1)) := by
      have h1 := pow_le_pow_left₀ (norm_nonneg τ) hτ 2
      rwa [← Real.exp_nat_mul, show (2 : ℕ) * (-(k + 1) / 2) = -(k + 1) by push_cast; ring] at h1
    have hlog : Real.log (‖τ‖ ^ 2) ≤ -(k + 1) := by
      rw [← Real.log_exp (-(k + 1))]
      exact Real.log_le_log hsq_pos hsq
    rw [logRadialSmoothing_def, ite_eq_right (fun h ↦ False.elim (h0 h)),
      logSmoothInterp_eq_exp_sub_one (by linarith), Real.exp_add, Real.exp_log hsq_pos]
    ring

private lemma contDiff_complex_norm_sq : ContDiff ℝ ∞ (fun z : ℂ ↦ ‖z‖ ^ 2) := by
  have heq : (fun z : ℂ ↦ ‖z‖ ^ 2) = fun z : ℂ ↦ z.re * z.re + z.im * z.im :=
    funext fun z ↦ by simp [Complex.sq_norm, Complex.normSq_apply]
  rw [heq]
  exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
    (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)

/-- **Smoothness of `logRadialSmoothing`:** for every `k : ℝ`, `logRadialSmoothing k : ℂ → ℝ` is
`C^∞` over `ℝ`. -/
theorem contDiff_logRadialSmoothing (k : ℝ) : ContDiff ℝ ∞ (logRadialSmoothing k) := by
  rw [contDiff_iff_contDiffAt]
  intro τ
  have hlog1 : ContDiffAt ℝ ∞ (fun z : ℂ ↦ Real.log (1 + ‖z‖ ^ 2)) τ :=
    (contDiff_const.add contDiff_complex_norm_sq).contDiffAt.log (by positivity)
  by_cases h0 : τ = 0
  · subst h0
    have hinner : ContDiffAt ℝ ∞
        (fun z : ℂ ↦ Real.exp k * ‖z‖ ^ 2 - 1 - k - Real.log (1 + ‖z‖ ^ 2)) 0 :=
      (((contDiff_const.mul contDiff_complex_norm_sq).sub contDiff_const).sub
        contDiff_const).contDiffAt.sub hlog1
    refine hinner.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (Real.exp_pos (-(k + 1) / 2))] with z hz
    exact logRadialSmoothing_eq_of_le (mem_ball_zero_iff.mp hz).le
  · have hlog0 : ContDiffAt ℝ ∞ (fun z : ℂ ↦ Real.log (‖z‖ ^ 2)) τ :=
      contDiff_complex_norm_sq.contDiffAt.log (sq_pos_of_pos (norm_pos_iff.mpr h0)).ne'
    have houter : ContDiffAt ℝ ∞
        (fun z : ℂ ↦ logSmoothInterp (Real.log (‖z‖ ^ 2) + k) - k - Real.log (1 + ‖z‖ ^ 2)) τ :=
      ((contDiff_logSmoothInterp.contDiffAt.comp τ (hlog0.add contDiffAt_const)).sub
        contDiffAt_const).sub hlog1
    refine houter.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds h0] with z hz
    rw [logRadialSmoothing_def, ite_eq_right (fun h ↦ False.elim (hz h))]

/-- **Monotonicity in the scale parameter:** for every `τ : ℂ`, `k ↦ logRadialSmoothing k τ` is
antitone on `ℝ`. -/
theorem logRadialSmoothing_antitone (τ : ℂ) :
    Antitone (fun k : ℝ ↦ logRadialSmoothing k τ) := by
  by_cases h0 : τ = 0
  · subst h0
    intro k₁ k₂ hk
    simp only [logRadialSmoothing_zero]
    linarith
  · intro k₁ k₂ hk
    simp only [logRadialSmoothing_def, h0, ↓reduceIte]
    linarith [logSmoothInterp_shift_antitone (Real.log (‖τ‖ ^ 2)) hk]

/-- **Pointwise convergence off the origin:** for every nonzero `τ : ℂ`,
`logRadialSmoothing k τ → Real.log (‖τ‖ ^ 2) - Real.log (1 + ‖τ‖ ^ 2)` as `k → ∞`. -/
theorem tendsto_logRadialSmoothing_of_ne_zero {τ : ℂ} (hτ : τ ≠ 0) :
    Filter.Tendsto (fun k : ℕ ↦ logRadialSmoothing (k : ℝ) τ) Filter.atTop
      (𝓝 (Real.log (‖τ‖ ^ 2) - Real.log (1 + ‖τ‖ ^ 2))) := by
  have heq : (fun k : ℕ ↦ logRadialSmoothing (k : ℝ) τ) =
      fun k : ℕ ↦ (logSmoothInterp (Real.log (‖τ‖ ^ 2) + (k : ℝ)) - (k : ℝ)) -
        Real.log (1 + ‖τ‖ ^ 2) := funext fun k ↦ by simp [logRadialSmoothing_def, hτ]
  rw [heq]
  exact (tendsto_logSmoothInterp_shift (Real.log (‖τ‖ ^ 2))).sub tendsto_const_nhds

end LogSmoothInterp

end PaperLib.Geometry.ComplexGeometricAnalysis
