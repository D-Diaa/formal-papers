/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import TauCeti.Analysis.ODE.GlobalSolution
public import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.Basic

import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import PaperLib.MeasureTheory.OptimalTransport.ContinuityEquationSource
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Gaussian mollification and flow invariance for the stationary continuity equation

On a finite-dimensional real inner product space `E` equipped with its canonical additive Haar
measure `Measure.addHaar`, this module develops the normalized isotropic Gaussian mollifier
`gaussianMollifier ε` and the corresponding regularized density, probability measure, and
effective velocity field `(gaussianMollifiedMeasure π ε, gaussianMollifiedVelocity π b ε)` for a
probability measure `π` and a bounded measurable drift `b : E → E`.

When `π` is compactly supported, the mollified velocity field is globally Lipschitz with an
explicit uniform derivative bound obtained by canceling the quadratic spatial score term. When
`(π, b)` satisfies the stationary infinitesimal invariance identity `∫ x, fderiv ℝ f x (b x) ∂π = 0`
for bounded `C²` test functions with bounded first and second derivatives, the mollified pair solves
the distributional continuity equation `TauCeti.IsContinuityEquation` and is invariant under the
global ODE flow `ODE.globalSolution` of the mollified velocity field.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `MeasureTheory.gaussianMollifier`, `gaussianMollifier_pos`, `integrable_gaussianMollifier`,
  `integral_gaussianMollifier_eq_one`, `gaussianMollifier_neg`, `integral_mul_gaussianMollifier_eq`,
  `hasFDerivAt_gaussianMollifier`, and `integrable_norm_sq_mul_gaussianMollifier`.
* `MeasureTheory.gaussianMollifiedDensity`, `MeasureTheory.gaussianMollifiedMeasure`, and
  `MeasureTheory.gaussianMollifiedVelocity`.
* `gaussianMollifiedDensity_pos`, `isProbabilityMeasure_gaussianMollifiedMeasure`,
  `norm_gaussianMollifiedVelocity_le`, and `lipschitzWith_gaussianMollifiedVelocity`.
* `integral_gaussianMollifiedMeasure_eq`, `tendsto_gaussianMollifiedMeasure`,
  `gaussianMollifiedMeasure_compl_closedBall_le`, `integral_norm_gaussianMollifiedVelocity_sub_le`,
  and `tendsto_integral_norm_sub_comp_gaussianMollifier`.
* `isContinuityEquation_gaussianMollified` and `map_globalSolution_gaussianMollifiedMeasure`.
-/

public section

open MeasureTheory Set Function Filter Topology Metric ContinuousLinearMap
open scoped ENNReal NNReal Pointwise Convolution RealInnerProductSpace BoundedContinuousFunction

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Normalized Gaussian mollifier kernel -/

/-- Normalized isotropic Gaussian mollifier kernel of scale `ε > 0` on a finite-dimensional real
inner product space `E` with respect to `Measure.addHaar`; equal to `0` for `ε ≤ 0`. -/
@[expose] noncomputable def gaussianMollifier (ε : ℝ) (x : E) : ℝ :=
  if 0 < ε then
    (∫ y : E, Real.exp (-‖y‖ ^ 2 / (2 * ε ^ 2)) ∂Measure.addHaar)⁻¹ *
      Real.exp (-‖x‖ ^ 2 / (2 * ε ^ 2))
  else 0

/-- Unapplied definitional formula for `gaussianMollifier`. -/
theorem gaussianMollifier_def (ε : ℝ) :
    gaussianMollifier (E := E) ε = fun x ↦
      if 0 < ε then
        (∫ y : E, Real.exp (-‖y‖ ^ 2 / (2 * ε ^ 2)) ∂Measure.addHaar)⁻¹ *
          Real.exp (-‖x‖ ^ 2 / (2 * ε ^ 2))
      else 0 :=
  rfl

/-- Pointwise formula for `gaussianMollifier` at a positive scale `ε > 0`. -/
theorem gaussianMollifier_of_pos {ε : ℝ} (hε : 0 < ε) (x : E) :
    gaussianMollifier ε x =
      (∫ y : E, Real.exp (-‖y‖ ^ 2 / (2 * ε ^ 2)) ∂Measure.addHaar)⁻¹ *
        Real.exp (-‖x‖ ^ 2 / (2 * ε ^ 2)) := by
  simp [gaussianMollifier, hε]

/-- For nonpositive scales `ε ≤ 0`, `gaussianMollifier` vanishes identically. -/
@[simp, grind =]
theorem gaussianMollifier_of_nonpos {ε : ℝ} (hε : ε ≤ 0) (x : E) :
    gaussianMollifier ε x = 0 := by
  simp [gaussianMollifier, not_lt.2 hε]

private lemma integrable_exp_neg_mul_norm_sq {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : E ↦ Real.exp (-c * ‖x‖ ^ 2)) Measure.addHaar := by
  have hdom : Integrable (fun x : E ↦ Real.exp (1 / (4 * c)) * Real.exp (-(1 * ‖x‖)))
      Measure.addHaar :=
    (TauCeti.integrable_exp_neg_mul_norm (Measure.addHaar : Measure E) zero_lt_one).const_mul _
  refine hdom.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hsq : 0 ≤ c * (‖x‖ - 1 / (2 * c)) ^ 2 := mul_nonneg hc.le (sq_nonneg _)
  have hcne : c ≠ 0 := hc.ne'
  field_simp at hsq ⊢
  nlinarith

private lemma integrable_unnorm_gaussian {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun y : E ↦ Real.exp (-‖y‖ ^ 2 / (2 * ε ^ 2))) Measure.addHaar := by
  have hc : 0 < (2 * ε ^ 2)⁻¹ := by positivity
  convert integrable_exp_neg_mul_norm_sq (E := E) hc using 1
  ext y
  congr 1
  ring

private lemma integral_unnorm_gaussian_pos {ε : ℝ} (hε : 0 < ε) :
    0 < ∫ y : E, Real.exp (-‖y‖ ^ 2 / (2 * ε ^ 2)) ∂Measure.addHaar := by
  rw [integral_pos_iff_support_of_nonneg (fun y ↦ (Real.exp_pos _).le)
    (integrable_unnorm_gaussian hε)]
  have hsupp : Function.support (fun y : E ↦ Real.exp (-‖y‖ ^ 2 / (2 * ε ^ 2))) = Set.univ := by
    ext y
    simp [(Real.exp_pos _).ne']
  rw [hsupp]
  exact isOpen_univ.measure_pos Measure.addHaar Set.univ_nonempty

/-- The Gaussian mollifier is everywhere nonnegative. -/
theorem gaussianMollifier_nonneg (ε : ℝ) (x : E) : 0 ≤ gaussianMollifier ε x := by
  by_cases hε : 0 < ε
  · rw [gaussianMollifier_of_pos hε]
    exact mul_nonneg (inv_nonneg.2 (integral_unnorm_gaussian_pos hε).le) (Real.exp_nonneg _)
  · rw [gaussianMollifier_of_nonpos (not_lt.1 hε)]

/-- At every positive scale `ε > 0`, the Gaussian mollifier is strictly positive everywhere. -/
theorem gaussianMollifier_pos {ε : ℝ} (hε : 0 < ε) (x : E) : 0 < gaussianMollifier ε x := by
  rw [gaussianMollifier_of_pos hε]
  exact mul_pos (inv_pos.2 (integral_unnorm_gaussian_pos hε)) (Real.exp_pos _)

/-- The Gaussian mollifier is continuous on `E`. -/
theorem continuous_gaussianMollifier (ε : ℝ) : Continuous (gaussianMollifier (E := E) ε) := by
  by_cases hε : 0 < ε
  · have hfn : gaussianMollifier (E := E) ε = fun x ↦
        (∫ y : E, Real.exp (-‖y‖ ^ 2 / (2 * ε ^ 2)) ∂Measure.addHaar)⁻¹ *
          Real.exp (-‖x‖ ^ 2 / (2 * ε ^ 2)) := funext (gaussianMollifier_of_pos hε)
    rw [hfn]
    fun_prop
  · have hfn : gaussianMollifier (E := E) ε = 0 :=
      funext (gaussianMollifier_of_nonpos (not_lt.1 hε))
    rw [hfn]
    exact continuous_const

/-- The Gaussian mollifier is measurable on `E`. -/
theorem measurable_gaussianMollifier (ε : ℝ) : Measurable (gaussianMollifier (E := E) ε) :=
  (continuous_gaussianMollifier ε).measurable

/-- The Gaussian mollifier is integrable with respect to `Measure.addHaar`. -/
theorem integrable_gaussianMollifier (ε : ℝ) :
    Integrable (gaussianMollifier (E := E) ε) Measure.addHaar := by
  by_cases hε : 0 < ε
  · have hfn : gaussianMollifier (E := E) ε = fun x ↦
        (∫ y : E, Real.exp (-‖y‖ ^ 2 / (2 * ε ^ 2)) ∂Measure.addHaar)⁻¹ *
          Real.exp (-‖x‖ ^ 2 / (2 * ε ^ 2)) := funext (gaussianMollifier_of_pos hε)
    rw [hfn]
    exact (integrable_unnorm_gaussian hε).const_mul _
  · have hfn : gaussianMollifier (E := E) ε = 0 :=
      funext (gaussianMollifier_of_nonpos (not_lt.1 hε))
    rw [hfn]
    exact integrable_zero _ _ _

/-- At every positive scale `ε > 0`, the Gaussian mollifier has unit Haar integral. -/
theorem integral_gaussianMollifier_eq_one {ε : ℝ} (hε : 0 < ε) :
    ∫ x : E, gaussianMollifier ε x ∂Measure.addHaar = 1 := by
  simp_rw [gaussianMollifier_of_pos hε]
  rw [integral_const_mul, inv_mul_cancel₀ (integral_unnorm_gaussian_pos hε).ne']

/-- The Gaussian mollifier is even: `gaussianMollifier ε (-x) = gaussianMollifier ε x`. -/
@[simp, grind =]
theorem gaussianMollifier_neg (ε : ℝ) (x : E) :
    gaussianMollifier ε (-x) = gaussianMollifier ε x := by
  by_cases hε : 0 < ε
  · simp [gaussianMollifier_of_pos hε]
  · simp [gaussianMollifier_of_nonpos (not_lt.1 hε)]

/-- Scaling identity for the normalized Gaussian mollifier:
`gaussianMollifier ε (ε • u) = (ε ^ Module.finrank ℝ E)⁻¹ * gaussianMollifier 1 u`. -/
theorem gaussianMollifier_smul {ε : ℝ} (hε : 0 < ε) (u : E) :
    gaussianMollifier ε (ε • u) =
      (ε ^ Module.finrank ℝ E)⁻¹ * gaussianMollifier 1 u := by
  rw [gaussianMollifier_of_pos hε, gaussianMollifier_of_pos zero_lt_one]
  have hnorm : ∀ w : E, -‖ε • w‖ ^ 2 / (2 * ε ^ 2) = -‖w‖ ^ 2 / 2 := fun w ↦ by
    rw [norm_smul, Real.norm_of_nonneg hε.le, mul_pow]
    have hε2 : ε ^ 2 ≠ 0 := (sq_pos_of_pos hε).ne'
    field_simp
  have hscale :
      ∫ y : E, Real.exp (-‖y‖ ^ 2 / (2 * (1 : ℝ) ^ 2)) ∂Measure.addHaar =
        (ε ^ Module.finrank ℝ E)⁻¹ *
          ∫ y : E, Real.exp (-‖y‖ ^ 2 / (2 * ε ^ 2)) ∂Measure.addHaar := by
    have h1 :
        (∫ y : E, Real.exp (-‖y‖ ^ 2 / (2 * (1 : ℝ) ^ 2)) ∂Measure.addHaar) =
          ∫ w : E, Real.exp (-‖ε • w‖ ^ 2 / (2 * ε ^ 2)) ∂Measure.addHaar := by
      congr 1
      ext w
      rw [hnorm w]
      ring_nf
    rw [h1, Measure.integral_comp_smul_of_nonneg (μ := Measure.addHaar)
      (fun y : E ↦ Real.exp (-‖y‖ ^ 2 / (2 * ε ^ 2))) ε (hR := hε.le), smul_eq_mul]
  rw [hscale, mul_inv, inv_inv, hnorm u]
  have h1 : (2 * (1 : ℝ) ^ 2) = 2 := by norm_num
  rw [h1]
  have hpow : ε ^ Module.finrank ℝ E ≠ 0 := pow_ne_zero _ hε.ne'
  field_simp

/-- Change-of-variables scaling identity against `Measure.addHaar`: integrating `g` against
`gaussianMollifier ε (· - y)` equals integrating `u ↦ g (y + ε • u)` against the unit-scale
mollifier `gaussianMollifier 1`. -/
theorem integral_mul_gaussianMollifier_eq {ε : ℝ} (hε : 0 < ε) (y : E) (g : E → ℝ) :
    ∫ u : E, g (y + ε • u) * gaussianMollifier 1 u ∂Measure.addHaar =
      ∫ x : E, g x * gaussianMollifier ε (x - y) ∂Measure.addHaar := by
  have hshift :
      ∫ x : E, g x * gaussianMollifier ε (x - y) ∂Measure.addHaar =
        ∫ w : E, g (y + w) * gaussianMollifier ε w ∂Measure.addHaar := by
    have h := integral_add_left_eq_self (μ := Measure.addHaar)
      (fun w : E ↦ g (y + w) * gaussianMollifier ε w) (-y)
    simpa [add_neg_cancel_left, sub_eq_add_neg, add_comm] using h
  rw [hshift]
  have hsmul := Measure.integral_comp_smul_of_nonneg (μ := Measure.addHaar)
    (fun w : E ↦ g (y + w) * gaussianMollifier ε w) ε (hR := hε.le)
  have hpow : ε ^ Module.finrank ℝ E ≠ 0 := pow_ne_zero _ hε.ne'
  have hstep :
      ∫ w : E, g (y + w) * gaussianMollifier ε w ∂Measure.addHaar =
        ε ^ Module.finrank ℝ E *
          ∫ u : E, g (y + ε • u) * gaussianMollifier ε (ε • u) ∂Measure.addHaar := by
    rw [hsmul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hpow, one_mul]
  rw [hstep, ← integral_const_mul]
  congr 1
  ext u
  rw [gaussianMollifier_smul hε u]
  field_simp

/-- Fréchet derivative of the normalized Gaussian mollifier at positive scale `ε > 0`. -/
theorem hasFDerivAt_gaussianMollifier {ε : ℝ} (hε : 0 < ε) (x : E) :
    HasFDerivAt (gaussianMollifier ε)
      (-(ε ^ 2)⁻¹ • (gaussianMollifier ε x • innerSL ℝ x)) x := by
  have hfn : gaussianMollifier (E := E) ε = fun z ↦
      (∫ y : E, Real.exp (-‖y‖ ^ 2 / (2 * ε ^ 2)) ∂Measure.addHaar)⁻¹ *
        Real.exp (-(2 * ε ^ 2)⁻¹ * ‖z‖ ^ 2) := by
    ext z
    rw [gaussianMollifier_of_pos hε]
    congr 2
    ring
  rw [hfn]
  have hnsq : HasFDerivAt (fun z : E ↦ ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
    have h := TauCeti.hasFDerivAt_norm_sq_sub (0 : E) x
    have hcast : ((2 : ℕ) • innerSL ℝ x) = ((2 : ℝ) • innerSL ℝ x) := by
      rw [← Nat.cast_smul_eq_nsmul ℝ 2 (innerSL ℝ x)]
      norm_num
    simpa [hcast] using h
  have harg : HasFDerivAt (fun z : E ↦ -(2 * ε ^ 2)⁻¹ * ‖z‖ ^ 2)
      (-(2 * ε ^ 2)⁻¹ • ((2 : ℝ) • innerSL ℝ x)) x :=
    hnsq.const_mul (-(2 * ε ^ 2)⁻¹)
  have hexp : HasFDerivAt (fun z : E ↦ Real.exp (-(2 * ε ^ 2)⁻¹ * ‖z‖ ^ 2))
      (Real.exp (-(2 * ε ^ 2)⁻¹ * ‖x‖ ^ 2) •
        (-(2 * ε ^ 2)⁻¹ • ((2 : ℝ) • innerSL ℝ x))) x :=
    harg.exp
  have hmul := hexp.const_mul (∫ y : E, Real.exp (-‖y‖ ^ 2 / (2 * ε ^ 2)) ∂Measure.addHaar)⁻¹
  convert hmul using 1
  ext v
  simp only [smul_apply, smul_eq_mul]
  have harg_eq : -(2 * ε ^ 2)⁻¹ * ‖x‖ ^ 2 = -‖x‖ ^ 2 / (2 * ε ^ 2) := by ring
  rw [harg_eq]
  have hε2 : ε ^ 2 ≠ 0 := (sq_pos_of_pos hε).ne'
  field_simp

/-- Finite second moment of the Gaussian mollifier with respect to `Measure.addHaar`. -/
theorem integrable_norm_sq_mul_gaussianMollifier (ε : ℝ) :
    Integrable (fun x : E ↦ ‖x‖ ^ 2 * gaussianMollifier ε x) Measure.addHaar := by
  by_cases hε : 0 < ε
  · set c : ℝ := (2 * ε ^ 2)⁻¹
    have hc : 0 < c := by positivity
    have hdom : Integrable (fun x : E ↦
        ((∫ y : E, Real.exp (-‖y‖ ^ 2 / (2 * ε ^ 2)) ∂Measure.addHaar)⁻¹ * (2 / c)) *
          Real.exp (-(c / 2) * ‖x‖ ^ 2)) Measure.addHaar :=
      (integrable_exp_neg_mul_norm_sq (E := E) (half_pos hc)).const_mul _
    refine hdom.mono'
      ((continuous_norm.pow 2).mul (continuous_gaussianMollifier ε)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gaussianMollifier_nonneg ε x)),
      gaussianMollifier_of_pos hε]
    have hCpos : 0 ≤ (∫ y : E, Real.exp (-‖y‖ ^ 2 / (2 * ε ^ 2)) ∂Measure.addHaar)⁻¹ :=
      inv_nonneg.2 (integral_unnorm_gaussian_pos hε).le
    have hle : ‖x‖ ^ 2 * Real.exp (-c * ‖x‖ ^ 2) ≤ (2 / c) * Real.exp (-(c / 2) * ‖x‖ ^ 2) := by
      have hexp : (c / 2) * ‖x‖ ^ 2 ≤ Real.exp ((c / 2) * ‖x‖ ^ 2) := by
        linarith [Real.add_one_le_exp ((c / 2) * ‖x‖ ^ 2)]
      have h1 : ‖x‖ ^ 2 ≤ (2 / c) * Real.exp ((c / 2) * ‖x‖ ^ 2) := by
        have hcne : c ≠ 0 := hc.ne'
        rw [div_mul_eq_mul_div, le_div_iff₀ hc]
        linarith
      calc ‖x‖ ^ 2 * Real.exp (-c * ‖x‖ ^ 2)
          ≤ ((2 / c) * Real.exp ((c / 2) * ‖x‖ ^ 2)) * Real.exp (-c * ‖x‖ ^ 2) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
        _ = (2 / c) * Real.exp (-(c / 2) * ‖x‖ ^ 2) := by
            rw [mul_assoc, ← Real.exp_add]
            congr 2
            ring
    have heq : -‖x‖ ^ 2 / (2 * ε ^ 2) = -c * ‖x‖ ^ 2 := by
      simp [c]; ring
    rw [heq]
    calc ‖x‖ ^ 2 * ((∫ y : E, Real.exp (-‖y‖ ^ 2 / (2 * ε ^ 2)) ∂Measure.addHaar)⁻¹ *
            Real.exp (-c * ‖x‖ ^ 2))
        = (∫ y : E, Real.exp (-‖y‖ ^ 2 / (2 * ε ^ 2)) ∂Measure.addHaar)⁻¹ *
            (‖x‖ ^ 2 * Real.exp (-c * ‖x‖ ^ 2)) := by ring
      _ ≤ (∫ y : E, Real.exp (-‖y‖ ^ 2 / (2 * ε ^ 2)) ∂Measure.addHaar)⁻¹ *
            ((2 / c) * Real.exp (-(c / 2) * ‖x‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hle hCpos
      _ = _ := by ring
  · have hfn : (fun x : E ↦ ‖x‖ ^ 2 * gaussianMollifier ε x) = 0 := by
      ext x; simp [gaussianMollifier_of_nonpos (not_lt.1 hε)]
    rw [hfn]
    exact integrable_zero _ _ _

private lemma gaussianMollifier_le_const {ε : ℝ} (hε : 0 < ε) (x : E) :
    gaussianMollifier ε x ≤ (∫ y : E, Real.exp (-‖y‖ ^ 2 / (2 * ε ^ 2)) ∂Measure.addHaar)⁻¹ := by
  rw [gaussianMollifier_of_pos hε]
  have h1 : Real.exp (-‖x‖ ^ 2 / (2 * ε ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)
  calc _ ≤ (∫ y : E, Real.exp (-‖y‖ ^ 2 / (2 * ε ^ 2)) ∂Measure.addHaar)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 (integral_unnorm_gaussian_pos hε).le)
    _ = _ := mul_one _

/-! ### Gaussian-mollified density, probability measure, and velocity field -/

/-- The Gaussian-mollified density `(π * ρ_ε)(x) = ∫ y, gaussianMollifier ε (x - y) ∂π`. -/
@[expose] noncomputable def gaussianMollifiedDensity (π : Measure E) (ε : ℝ) (x : E) : ℝ :=
  ∫ y, gaussianMollifier ε (x - y) ∂π

/-- Unapplied definitional formula for `gaussianMollifiedDensity`. -/
theorem gaussianMollifiedDensity_def (π : Measure E) (ε : ℝ) :
    gaussianMollifiedDensity π ε = fun x ↦ ∫ y, gaussianMollifier ε (x - y) ∂π :=
  rfl

/-- The Gaussian-mollified measure `π_ε = (gaussianMollifiedDensity π ε) · Measure.addHaar`. -/
@[expose] noncomputable def gaussianMollifiedMeasure (π : Measure E) (ε : ℝ) : Measure E :=
  Measure.addHaar.withDensity (fun x ↦ ENNReal.ofReal (gaussianMollifiedDensity π ε x))

/-- Unapplied definitional formula for `gaussianMollifiedMeasure`. -/
theorem gaussianMollifiedMeasure_def (π : Measure E) (ε : ℝ) :
    gaussianMollifiedMeasure π ε =
      Measure.addHaar.withDensity (fun x ↦ ENNReal.ofReal (gaussianMollifiedDensity π ε x)) :=
  rfl

/-- The Gaussian-mollified velocity field
`b_ε(x) = (gaussianMollifiedDensity π ε x)⁻¹ • ∫ y, gaussianMollifier ε (x - y) • b y ∂π`. -/
@[expose] noncomputable def gaussianMollifiedVelocity (π : Measure E) (b : E → E) (ε : ℝ)
    (x : E) : E :=
  (gaussianMollifiedDensity π ε x)⁻¹ • ∫ y, gaussianMollifier ε (x - y) • b y ∂π

/-- Unapplied definitional formula for `gaussianMollifiedVelocity`. -/
theorem gaussianMollifiedVelocity_def (π : Measure E) (b : E → E) (ε : ℝ) :
    gaussianMollifiedVelocity π b ε = fun x ↦
      (gaussianMollifiedDensity π ε x)⁻¹ • ∫ y, gaussianMollifier ε (x - y) • b y ∂π :=
  rfl

/-- The Gaussian-mollified density is everywhere nonnegative. -/
theorem gaussianMollifiedDensity_nonneg (π : Measure E) (ε : ℝ) (x : E) :
    0 ≤ gaussianMollifiedDensity π ε x :=
  integral_nonneg fun y ↦ gaussianMollifier_nonneg ε (x - y)

private lemma integrable_gaussianMollifier_sub {π : Measure E} [IsFiniteMeasure π]
    {ε : ℝ} (hε : 0 < ε) (x : E) :
    Integrable (fun y ↦ gaussianMollifier ε (x - y)) π := by
  refine (integrable_const
    (∫ z : E, Real.exp (-‖z‖ ^ 2 / (2 * ε ^ 2)) ∂Measure.addHaar)⁻¹).mono' ?_ ?_
  · exact ((continuous_gaussianMollifier ε).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
  · exact ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg (gaussianMollifier_nonneg ε _)]
      exact gaussianMollifier_le_const hε (x - y)

/-- The Gaussian-mollified density of a finite measure is continuous. -/
theorem continuous_gaussianMollifiedDensity {π : Measure E} [IsFiniteMeasure π]
    {ε : ℝ} (hε : 0 < ε) :
    Continuous (gaussianMollifiedDensity π ε) := by
  refine continuous_of_dominated
    (bound := fun _ ↦ (∫ z : E, Real.exp (-‖z‖ ^ 2 / (2 * ε ^ 2)) ∂Measure.addHaar)⁻¹)
    (fun x ↦ ((continuous_gaussianMollifier ε).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (fun x ↦ ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg (gaussianMollifier_nonneg ε _)]
      exact gaussianMollifier_le_const hε (x - y))
    (integrable_const _)
    (ae_of_all _ fun y ↦ (continuous_gaussianMollifier ε).comp (continuous_id.sub continuous_const))

/-- For a probability measure `π` and scale `ε > 0`, the mollified density is everywhere strictly
positive. -/
theorem gaussianMollifiedDensity_pos {π : Measure E} [IsProbabilityMeasure π]
    {ε : ℝ} (hε : 0 < ε) (x : E) :
    0 < gaussianMollifiedDensity π ε x := by
  rw [gaussianMollifiedDensity, integral_pos_iff_support_of_nonneg
    (fun y ↦ gaussianMollifier_nonneg ε (x - y)) (integrable_gaussianMollifier_sub hε x)]
  have hsupp : Function.support (fun y ↦ gaussianMollifier ε (x - y)) = Set.univ := by
    ext y
    simp [(gaussianMollifier_pos hε (x - y)).ne']
  rw [hsupp, measure_univ]
  exact zero_lt_one

/-- For a probability measure `π` and scale `ε > 0`, the Gaussian-mollified measure is a
probability measure. -/
theorem isProbabilityMeasure_gaussianMollifiedMeasure {π : Measure E} [IsProbabilityMeasure π]
    {ε : ℝ} (hε : 0 < ε) :
    IsProbabilityMeasure (gaussianMollifiedMeasure π ε) := by
  constructor
  rw [gaussianMollifiedMeasure, withDensity_apply _ .univ, Measure.restrict_univ]
  have hmeas_prod : Measurable (fun p : E × E ↦ ENNReal.ofReal (gaussianMollifier ε (p.1 - p.2))) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_gaussianMollifier ε).comp (measurable_fst.sub measurable_snd))
  have hof : ∀ x : E,
      ENNReal.ofReal (gaussianMollifiedDensity π ε x) =
        ∫⁻ y, ENNReal.ofReal (gaussianMollifier ε (x - y)) ∂π := fun x ↦
    ofReal_integral_eq_lintegral_ofReal (integrable_gaussianMollifier_sub hε x)
      (ae_of_all _ fun y ↦ gaussianMollifier_nonneg ε (x - y))
  simp_rw [hof]
  rw [lintegral_lintegral_swap hmeas_prod.aemeasurable]
  have hinner : ∀ y : E,
      ∫⁻ x, ENNReal.ofReal (gaussianMollifier ε (x - y)) ∂Measure.addHaar = 1 := fun y ↦ by
    rw [lintegral_sub_right_eq_self (fun x ↦ ENNReal.ofReal (gaussianMollifier ε x)) y,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_gaussianMollifier ε)
        (ae_of_all _ (gaussianMollifier_nonneg ε)),
      integral_gaussianMollifier_eq_one hε, ENNReal.ofReal_one]
  simp_rw [hinner]
  simp

private lemma integrable_gaussianMollifier_smul_b {π : Measure E} [IsFiniteMeasure π]
    {b : E → E} {M ε : ℝ} (hε : 0 < ε) (hb_meas : Measurable b) (hb_bdd : ∀ x, ‖b x‖ ≤ M) (x : E) :
    Integrable (fun y ↦ gaussianMollifier ε (x - y) • b y) π := by
  have hM0 : 0 ≤ M := (norm_nonneg (b 0)).trans (hb_bdd 0)
  refine (integrable_const
    ((∫ z : E, Real.exp (-‖z‖ ^ 2 / (2 * ε ^ 2)) ∂Measure.addHaar)⁻¹ * M)).mono' ?_ ?_
  · exact (((measurable_gaussianMollifier ε).comp (measurable_const.sub measurable_id)).smul
      hb_meas).aestronglyMeasurable
  · exact ae_of_all _ fun y ↦ by
      rw [norm_smul, Real.norm_of_nonneg (gaussianMollifier_nonneg ε _)]
      exact mul_le_mul (gaussianMollifier_le_const hε (x - y)) (hb_bdd y) (norm_nonneg _)
        (inv_nonneg.2 (integral_unnorm_gaussian_pos hε).le)

/-- Uniform pointwise bound `‖gaussianMollifiedVelocity π b ε x‖ ≤ M` whenever `‖b‖ ≤ M`. -/
theorem norm_gaussianMollifiedVelocity_le {π : Measure E} [IsProbabilityMeasure π]
    {b : E → E} {M ε : ℝ} (hε : 0 < ε) (_hb_meas : Measurable b) (hb_bdd : ∀ x, ‖b x‖ ≤ M) (x : E) :
    ‖gaussianMollifiedVelocity π b ε x‖ ≤ M := by
  have hpos : 0 < gaussianMollifiedDensity π ε x := gaussianMollifiedDensity_pos hε x
  rw [gaussianMollifiedVelocity, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le)]
  have hbound : ‖∫ y, gaussianMollifier ε (x - y) • b y ∂π‖ ≤
      gaussianMollifiedDensity π ε x * M := by
    calc ‖∫ y, gaussianMollifier ε (x - y) • b y ∂π‖
        ≤ ∫ y, ‖gaussianMollifier ε (x - y) • b y‖ ∂π := norm_integral_le_integral_norm _
      _ ≤ ∫ y, gaussianMollifier ε (x - y) * M ∂π := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            ((integrable_gaussianMollifier_sub hε x).mul_const M) (ae_of_all _ fun y ↦ ?_)
          dsimp only
          rw [norm_smul, Real.norm_of_nonneg (gaussianMollifier_nonneg ε _)]
          exact mul_le_mul_of_nonneg_left (hb_bdd y) (gaussianMollifier_nonneg ε _)
      _ = gaussianMollifiedDensity π ε x * M := by
          rw [integral_mul_const, gaussianMollifiedDensity]
  calc (gaussianMollifiedDensity π ε x)⁻¹ * ‖∫ y, gaussianMollifier ε (x - y) • b y ∂π‖
      ≤ (gaussianMollifiedDensity π ε x)⁻¹ * (gaussianMollifiedDensity π ε x * M) :=
        mul_le_mul_of_nonneg_left hbound (inv_nonneg.2 hpos.le)
    _ = M := by field_simp [hpos.ne']

/-- The Gaussian-mollified velocity of a bounded measurable drift is continuous. -/
theorem continuous_gaussianMollifiedVelocity {π : Measure E} [IsProbabilityMeasure π]
    {b : E → E} {M ε : ℝ} (hε : 0 < ε) (hb_meas : Measurable b) (hb_bdd : ∀ x, ‖b x‖ ≤ M) :
    Continuous (gaussianMollifiedVelocity π b ε) := by
  have hj : Continuous (fun x : E ↦ ∫ y, gaussianMollifier ε (x - y) • b y ∂π) := by
    refine continuous_of_dominated
      (bound := fun _ ↦ (∫ z : E, Real.exp (-‖z‖ ^ 2 / (2 * ε ^ 2)) ∂Measure.addHaar)⁻¹ * M)
      (fun x ↦ (((measurable_gaussianMollifier ε).comp (measurable_const.sub measurable_id)).smul
        hb_meas).aestronglyMeasurable)
      (fun x ↦ ae_of_all _ fun y ↦ by
        rw [norm_smul, Real.norm_of_nonneg (gaussianMollifier_nonneg ε _)]
        exact mul_le_mul (gaussianMollifier_le_const hε (x - y)) (hb_bdd y) (norm_nonneg _)
          (inv_nonneg.2 (integral_unnorm_gaussian_pos hε).le))
      (integrable_const _)
      (ae_of_all _ fun y ↦
        ((continuous_gaussianMollifier ε).comp (continuous_id.sub continuous_const)).smul
          continuous_const)
  exact ((continuous_gaussianMollifiedDensity hε).inv₀
    fun x ↦ (gaussianMollifiedDensity_pos hε x).ne').smul hj

/-- When `π` is supported in `Metric.closedBall 0 R`, the Gaussian-mollified velocity field is
globally Lipschitz on `E`. -/
theorem lipschitzWith_gaussianMollifiedVelocity {π : Measure E} [IsProbabilityMeasure π]
    {b : E → E} {R M ε : ℝ} (hε : 0 < ε) (hR : 0 ≤ R)
    (hsupp : π (Metric.closedBall (0 : E) R)ᶜ = 0)
    (hb_meas : Measurable b) (hb_bdd : ∀ x, ‖b x‖ ≤ M) :
    ∃ L : ℝ≥0, LipschitzWith L (gaussianMollifiedVelocity π b ε) := by
  have hM0 : 0 ≤ M := (norm_nonneg (b 0)).trans (hb_bdd 0)
  set Cε : ℝ := (∫ z : E, Real.exp (-‖z‖ ^ 2 / (2 * ε ^ 2)) ∂Measure.addHaar)⁻¹
  have hCε : 0 < Cε := inv_pos.2 (integral_unnorm_gaussian_pos hε)
  have hae_ball : ∀ᵐ y ∂π, ‖y‖ ≤ R := by
    filter_upwards [compl_mem_ae_iff.2 hsupp] with y hy
    simpa [Metric.mem_closedBall, dist_zero_right] using hy
  have hdiff_bound : ∀ x₀ : E,
      DifferentiableAt ℝ (gaussianMollifiedVelocity π b ε) x₀ ∧
        ‖fderiv ℝ (gaussianMollifiedVelocity π b ε) x₀‖ ≤ 2 * R * M / ε ^ 2 := by
    intro x₀
    let Dρ : E → E → E →L[ℝ] ℝ := fun x y ↦
      -(ε ^ 2)⁻¹ • (gaussianMollifier ε (x - y) • innerSL ℝ (x - y))
    let Dj : E → E → E →L[ℝ] E := fun x y ↦ (Dρ x y).smulRight (b y)
    have hDρ_fderiv : ∀ y : E, ∀ x : E,
        HasFDerivAt (fun z ↦ gaussianMollifier ε (z - y)) (Dρ x y) x := fun y x ↦ by
      have hc := (hasFDerivAt_gaussianMollifier hε (x - y)).comp x
        ((hasFDerivAt_id x).sub_const y)
      simpa [Dρ, Function.comp_def] using hc
    have hDj_fderiv : ∀ y : E, ∀ x : E,
        HasFDerivAt (fun z ↦ gaussianMollifier ε (z - y) • b y) (Dj x y) x := fun y x ↦
      (hDρ_fderiv y x).smul_const (b y)
    have hDρ_norm : ∀ x y : E, ‖Dρ x y‖ ≤ (ε ^ 2)⁻¹ * Cε * ‖x - y‖ := fun x y ↦ by
      have hinner_le : ‖innerSL ℝ (x - y)‖ ≤ ‖x - y‖ := by
        simpa using ((innerSL ℝ).le_opNorm (x - y)).trans
          (mul_le_mul_of_nonneg_right (norm_innerSL_le ℝ (E := E)) (norm_nonneg _))
      calc ‖Dρ x y‖
          = |(ε ^ 2)⁻¹| * (|gaussianMollifier ε (x - y)| * ‖innerSL ℝ (x - y)‖) := by
            simp [Dρ, norm_smul]
        _ ≤ (ε ^ 2)⁻¹ * (Cε * ‖x - y‖) := by
            rw [abs_of_nonneg (by positivity), abs_of_nonneg (gaussianMollifier_nonneg ε _)]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul (gaussianMollifier_le_const hε _) hinner_le
              (norm_nonneg _) hCε.le
        _ = (ε ^ 2)⁻¹ * Cε * ‖x - y‖ := by ring
    have hball_norm : ∀ x ∈ Metric.ball x₀ 1, ∀ y : E, ‖y‖ ≤ R →
        ‖x - y‖ ≤ 1 + ‖x₀‖ + R := fun x hx y hy ↦ by
      have hx1 : ‖x - x₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
      calc ‖x - y‖ = ‖(x - x₀) + (x₀ - y)‖ := by abel_nf
        _ ≤ ‖x - x₀‖ + ‖x₀ - y‖ := norm_add_le _ _
        _ ≤ 1 + (‖x₀‖ + ‖y‖) := add_le_add hx1.le (norm_sub_le _ _)
        _ ≤ 1 + ‖x₀‖ + R := by linarith
    have hDρ_cont : Continuous (Dρ x₀) := by
      have h1 : Continuous (fun y : E ↦ gaussianMollifier ε (x₀ - y)) :=
        (continuous_gaussianMollifier ε).comp (continuous_const.sub continuous_id)
      have h2 : Continuous (fun y : E ↦ innerSL ℝ (x₀ - y)) :=
        (innerSL ℝ).continuous.comp (continuous_const.sub continuous_id)
      exact (h1.smul h2).const_smul (-(ε ^ 2)⁻¹)
    have hDρ_meas : AEStronglyMeasurable (Dρ x₀) π := hDρ_cont.aestronglyMeasurable
    have hDj_meas : AEStronglyMeasurable (Dj x₀) π :=
      ((ContinuousLinearMap.smulRightL ℝ E E).continuous₂.measurable.comp
        (hDρ_cont.measurable.prodMk hb_meas)).aestronglyMeasurable
    have hρ_deriv : HasFDerivAt (gaussianMollifiedDensity π ε) (∫ y, Dρ x₀ y ∂π) x₀ := by
      exact hasFDerivAt_integral_of_dominated_of_fderiv_le
        (F := fun x y ↦ gaussianMollifier ε (x - y))
        (F' := Dρ)
        (s := Metric.ball x₀ 1)
        (bound := fun _ ↦ (ε ^ 2)⁻¹ * Cε * (1 + ‖x₀‖ + R))
        (Metric.ball_mem_nhds x₀ zero_lt_one)
        (Eventually.of_forall fun x ↦ ((continuous_gaussianMollifier ε).comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable)
        (integrable_gaussianMollifier_sub hε x₀)
        hDρ_meas
        (hae_ball.mono fun y hy x hx ↦ (hDρ_norm x y).trans
          (mul_le_mul_of_nonneg_left (hball_norm x hx y hy) (by positivity)))
        (integrable_const _)
        (ae_of_all _ fun y x _ ↦ hDρ_fderiv y x)
    have hj_deriv : HasFDerivAt (fun x ↦ ∫ y, gaussianMollifier ε (x - y) • b y ∂π)
        (∫ y, Dj x₀ y ∂π) x₀ := by
      exact hasFDerivAt_integral_of_dominated_of_fderiv_le
        (F := fun x y ↦ gaussianMollifier ε (x - y) • b y)
        (F' := Dj)
        (s := Metric.ball x₀ 1)
        (bound := fun _ ↦ (ε ^ 2)⁻¹ * Cε * (1 + ‖x₀‖ + R) * M)
        (Metric.ball_mem_nhds x₀ zero_lt_one)
        (Eventually.of_forall fun x ↦ (((measurable_gaussianMollifier ε).comp
          (measurable_const.sub measurable_id)).smul hb_meas).aestronglyMeasurable)
        (integrable_gaussianMollifier_smul_b hε hb_meas hb_bdd x₀)
        hDj_meas
        (hae_ball.mono fun y hy x hx ↦ by
          calc ‖Dj x y‖ = ‖Dρ x y‖ * ‖b y‖ := ContinuousLinearMap.norm_smulRight_apply _ _
            _ ≤ ((ε ^ 2)⁻¹ * Cε * (1 + ‖x₀‖ + R)) * M :=
              mul_le_mul ((hDρ_norm x y).trans
                (mul_le_mul_of_nonneg_left (hball_norm x hx y hy) (by positivity)))
                (hb_bdd y) (norm_nonneg _) (by positivity))
        (integrable_const _)
        (ae_of_all _ fun y x _ ↦ hDj_fderiv y x)
    have hρpos : 0 < gaussianMollifiedDensity π ε x₀ := gaussianMollifiedDensity_pos hε x₀
    have hρ_inv_deriv : HasFDerivAt (fun x ↦ (gaussianMollifiedDensity π ε x)⁻¹)
        (-(gaussianMollifiedDensity π ε x₀ ^ 2)⁻¹ • (∫ y, Dρ x₀ y ∂π)) x₀ := by
      have hc := (hasFDerivAt_inv hρpos.ne').comp x₀ hρ_deriv
      have heq : ContinuousLinearMap.toSpanSingleton ℝ
            (-(gaussianMollifiedDensity π ε x₀ ^ 2)⁻¹) ∘L (∫ y, Dρ x₀ y ∂π) =
          -(gaussianMollifiedDensity π ε x₀ ^ 2)⁻¹ • (∫ y, Dρ x₀ y ∂π) := by
        ext v
        simp [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]
      rw [heq] at hc
      exact hc
    have hvel_deriv : HasFDerivAt (gaussianMollifiedVelocity π b ε)
        ((gaussianMollifiedDensity π ε x₀)⁻¹ • (∫ y, Dj x₀ y ∂π) +
          ((-(gaussianMollifiedDensity π ε x₀ ^ 2)⁻¹ • (∫ y, Dρ x₀ y ∂π)).smulRight
            (∫ y, gaussianMollifier ε (x₀ - y) • b y ∂π))) x₀ :=
      hρ_inv_deriv.smul hj_deriv
    refine ⟨hvel_deriv.differentiableAt, ?_⟩
    rw [hvel_deriv.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
    have hDρ_int : Integrable (Dρ x₀) π := by
      refine (integrable_const ((ε ^ 2)⁻¹ * Cε * (1 + ‖x₀‖ + R))).mono' hDρ_meas ?_
      exact hae_ball.mono fun y hy ↦ (hDρ_norm x₀ y).trans
        (mul_le_mul_of_nonneg_left (hball_norm x₀ (Metric.mem_ball_self zero_lt_one) y hy)
          (by positivity))
    have hDj_int : Integrable (Dj x₀) π := by
      refine (integrable_const ((ε ^ 2)⁻¹ * Cε * (1 + ‖x₀‖ + R) * M)).mono' hDj_meas ?_
      exact hae_ball.mono fun y hy ↦ by
        calc ‖Dj x₀ y‖ = ‖Dρ x₀ y‖ * ‖b y‖ := ContinuousLinearMap.norm_smulRight_apply _ _
          _ ≤ ((ε ^ 2)⁻¹ * Cε * (1 + ‖x₀‖ + R)) * M :=
            mul_le_mul ((hDρ_norm x₀ y).trans
              (mul_le_mul_of_nonneg_left (hball_norm x₀ (Metric.mem_ball_self zero_lt_one) y hy)
                (by positivity)))
              (hb_bdd y) (norm_nonneg _) (by positivity)
    set bε₀ : E := gaussianMollifiedVelocity π b ε x₀
    have hDj_apply : (∫ y, Dj x₀ y ∂π) h = ∫ y, Dj x₀ y h ∂π :=
      ContinuousLinearMap.integral_apply hDj_int h
    have hDρ_apply : (∫ y, Dρ x₀ y ∂π) h = ∫ y, Dρ x₀ y h ∂π :=
      ContinuousLinearMap.integral_apply hDρ_int h
    have hcancel :
        ((gaussianMollifiedDensity π ε x₀)⁻¹ • (∫ y, Dj x₀ y ∂π) +
          ((-(gaussianMollifiedDensity π ε x₀ ^ 2)⁻¹ • (∫ y, Dρ x₀ y ∂π)).smulRight
            (∫ y, gaussianMollifier ε (x₀ - y) • b y ∂π))) h =
        (ε ^ 2 * gaussianMollifiedDensity π ε x₀)⁻¹ •
          ∫ y, (gaussianMollifier ε (x₀ - y) * ⟪y, h⟫) • (b y - bε₀) ∂π := by
      simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        hDj_apply, hDρ_apply, smul_eq_mul]
      have hjb : ∫ y, gaussianMollifier ε (x₀ - y) • b y ∂π =
          gaussianMollifiedDensity π ε x₀ • bε₀ := by
        simp [bε₀, gaussianMollifiedVelocity, smul_smul, mul_inv_cancel₀ hρpos.ne']
      rw [hjb, smul_smul]
      have hcoeff :
          (-(gaussianMollifiedDensity π ε x₀ ^ 2)⁻¹ * (∫ y, Dρ x₀ y h ∂π)) *
            gaussianMollifiedDensity π ε x₀ =
          -((gaussianMollifiedDensity π ε x₀)⁻¹ * ∫ y, Dρ x₀ y h ∂π) := by
        field_simp [hρpos.ne']
      rw [hcoeff, neg_smul, ← smul_smul, ← sub_eq_add_neg, ← smul_sub]
      have hDρ_h_int : Integrable (fun y ↦ Dρ x₀ y h) π :=
        (ContinuousLinearMap.apply ℝ ℝ h).integrable_comp hDρ_int
      have hDj_h_int : Integrable (fun y ↦ Dj x₀ y h) π :=
        (ContinuousLinearMap.apply ℝ E h).integrable_comp hDj_int
      have hsub_int :
          (∫ y, Dj x₀ y h ∂π) - (∫ y, Dρ x₀ y h ∂π) • bε₀ =
            ∫ y, (Dρ x₀ y h) • (b y - bε₀) ∂π := by
        rw [← integral_smul_const, ← integral_sub hDj_h_int (hDρ_h_int.smul_const bε₀)]
        congr 1; ext y
        simp [Dj, smul_sub]
      rw [hsub_int]
      have hzero : ∫ y, gaussianMollifier ε (x₀ - y) • (b y - bε₀) ∂π = 0 := by
        have h1 := integrable_gaussianMollifier_smul_b (π := π) hε hb_meas hb_bdd x₀
        have h2 := (integrable_gaussianMollifier_sub (π := π) hε x₀).smul_const bε₀
        have heq : (fun y ↦ gaussianMollifier ε (x₀ - y) • (b y - bε₀)) =
            fun y ↦ gaussianMollifier ε (x₀ - y) • b y - gaussianMollifier ε (x₀ - y) • bε₀ := by
          ext y; exact smul_sub _ _ _
        rw [heq, integral_sub h1 h2, integral_smul_const, ← gaussianMollifiedDensity, hjb, sub_self]
      have hsplit : (fun y ↦ Dρ x₀ y h • (b y - bε₀)) =
          fun y ↦ (-(ε ^ 2)⁻¹ * ⟪x₀, h⟫) • (gaussianMollifier ε (x₀ - y) • (b y - bε₀)) +
            (ε ^ 2)⁻¹ • ((gaussianMollifier ε (x₀ - y) * ⟪y, h⟫) • (b y - bε₀)) := by
        ext y
        simp only [Dρ, smul_apply, innerSL_apply_apply, smul_eq_mul,
          inner_sub_left, smul_smul, ← add_smul]
        congr 1
        ring
      have hint1 : Integrable
          (fun y ↦ (-(ε ^ 2)⁻¹ * ⟪x₀, h⟫) • (gaussianMollifier ε (x₀ - y) • (b y - bε₀))) π := by
        refine Integrable.smul _ ?_
        have heq : (fun y ↦ gaussianMollifier ε (x₀ - y) • (b y - bε₀)) =
            fun y ↦ gaussianMollifier ε (x₀ - y) • b y - gaussianMollifier ε (x₀ - y) • bε₀ := by
          ext y; exact smul_sub _ _ _
        rw [heq]
        exact (integrable_gaussianMollifier_smul_b hε hb_meas hb_bdd x₀).sub
          ((integrable_gaussianMollifier_sub hε x₀).smul_const bε₀)
      have hint2 : Integrable
          (fun y ↦ (ε ^ 2)⁻¹ • ((gaussianMollifier ε (x₀ - y) * ⟪y, h⟫) • (b y - bε₀))) π := by
        have hdiff_int : Integrable (fun y ↦ Dρ x₀ y h • (b y - bε₀)) π := by
          have heq : (fun y ↦ Dρ x₀ y h • (b y - bε₀)) =
              fun y ↦ Dj x₀ y h - Dρ x₀ y h • bε₀ := by
            ext y; simp [Dj, smul_sub]
          rw [heq]
          exact hDj_h_int.sub (hDρ_h_int.smul_const bε₀)
        have hsub : (fun y ↦ (ε ^ 2)⁻¹ • ((gaussianMollifier ε (x₀ - y) * ⟪y, h⟫) • (b y - bε₀))) =
            fun y ↦ Dρ x₀ y h • (b y - bε₀) -
              (-(ε ^ 2)⁻¹ * ⟪x₀, h⟫) • (gaussianMollifier ε (x₀ - y) • (b y - bε₀)) := by
          ext y
          rw [congrFun hsplit y, add_sub_cancel_left]
        rw [hsub]
        exact hdiff_int.sub hint1
      rw [hsplit, integral_add hint1 hint2, integral_smul, hzero, smul_zero, zero_add,
        integral_smul, smul_smul, mul_inv, mul_comm]
    rw [hcancel, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hbε_le : ‖bε₀‖ ≤ M := norm_gaussianMollifiedVelocity_le hε hb_meas hb_bdd x₀
    have hint_le :
        ‖∫ y, (gaussianMollifier ε (x₀ - y) * ⟪y, h⟫) • (b y - bε₀) ∂π‖ ≤
          gaussianMollifiedDensity π ε x₀ * (2 * R * M * ‖h‖) := by
      calc ‖∫ y, (gaussianMollifier ε (x₀ - y) * ⟪y, h⟫) • (b y - bε₀) ∂π‖
          ≤ ∫ y, ‖(gaussianMollifier ε (x₀ - y) * ⟪y, h⟫) • (b y - bε₀)‖ ∂π :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ y, gaussianMollifier ε (x₀ - y) * (2 * R * M * ‖h‖) ∂π := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
              ((integrable_gaussianMollifier_sub hε x₀).mul_const _) ?_
            filter_upwards [hae_ball] with y hy
            rw [norm_smul, Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (gaussianMollifier_nonneg ε _), mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (gaussianMollifier_nonneg ε _)
            have h1 : |⟪y, h⟫| ≤ R * ‖h‖ :=
              (abs_real_inner_le_norm y h).trans (mul_le_mul_of_nonneg_right hy (norm_nonneg h))
            have h2 : ‖b y - bε₀‖ ≤ 2 * M := by
              calc ‖b y - bε₀‖ ≤ ‖b y‖ + ‖bε₀‖ := norm_sub_le _ _
                _ ≤ M + M := add_le_add (hb_bdd y) hbε_le
                _ = 2 * M := by ring
            calc |⟪y, h⟫| * ‖b y - bε₀‖ ≤ (R * ‖h‖) * (2 * M) :=
                  mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
              _ = 2 * R * M * ‖h‖ := by ring
        _ = gaussianMollifiedDensity π ε x₀ * (2 * R * M * ‖h‖) := by
            rw [integral_mul_const, gaussianMollifiedDensity]
    calc (ε ^ 2 * gaussianMollifiedDensity π ε x₀)⁻¹ *
          ‖∫ y, (gaussianMollifier ε (x₀ - y) * ⟪y, h⟫) • (b y - bε₀) ∂π‖
        ≤ (ε ^ 2 * gaussianMollifiedDensity π ε x₀)⁻¹ *
            (gaussianMollifiedDensity π ε x₀ * (2 * R * M * ‖h‖)) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = 2 * R * M / ε ^ 2 * ‖h‖ := by
          field_simp [hρpos.ne', (sq_pos_of_pos hε).ne']
  refine ⟨⟨2 * R * M / ε ^ 2, by positivity⟩, ?_⟩
  refine lipschitzWith_of_nnNorm_fderiv_le (fun x ↦ (hdiff_bound x).1) fun x ↦ ?_
  change ‖fderiv ℝ (gaussianMollifiedVelocity π b ε) x‖ ≤ 2 * R * M / ε ^ 2
  exact (hdiff_bound x).2

/-! ### Integration, narrow convergence, tail bounds, and $L^1$ approximation -/

/-- Integrating a bounded measurable function against `gaussianMollifiedMeasure π ε` equals the
doubled expectation `∫ y, ∫ u, g (y + ε • u) * gaussianMollifier 1 u ∂Measure.addHaar ∂π`. -/
theorem integral_gaussianMollifiedMeasure_eq {π : Measure E} [IsProbabilityMeasure π]
    {ε : ℝ} (hε : 0 < ε) {g : E → ℝ} (hg_meas : Measurable g) (hg_bdd : ∃ C, ∀ x, ‖g x‖ ≤ C) :
    ∫ x, g x ∂(gaussianMollifiedMeasure π ε) =
      ∫ y, ∫ u, g (y + ε • u) * gaussianMollifier 1 u ∂Measure.addHaar ∂π := by
  obtain ⟨C, hC⟩ := hg_bdd
  have hC0 : 0 ≤ C := (norm_nonneg (g 0)).trans (hC 0)
  rw [gaussianMollifiedMeasure,
    integral_withDensity_eq_integral_toReal_smul
      (f := fun x ↦ ENNReal.ofReal (gaussianMollifiedDensity π ε x))
      (ENNReal.measurable_ofReal.comp (continuous_gaussianMollifiedDensity hε).measurable)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (gaussianMollifiedDensity_nonneg π ε _), smul_eq_mul,
    gaussianMollifiedDensity, ← integral_mul_const]
  have hprod_int :
      Integrable (uncurry fun x y : E ↦ gaussianMollifier ε (x - y) * g x)
        (Measure.addHaar.prod π) := by
    rw [integrable_prod_iff' (by
      exact (((measurable_gaussianMollifier ε).comp (measurable_fst.sub measurable_snd)).mul
        (hg_meas.comp measurable_fst)).aestronglyMeasurable)]
    refine ⟨ae_of_all _ fun y ↦ ?_, ?_⟩
    · refine ((integrable_gaussianMollifier ε).comp_sub_right y |>.const_mul C).mono' ?_ ?_
      · exact (((measurable_gaussianMollifier ε).comp (measurable_id.sub measurable_const)).mul
          hg_meas).aestronglyMeasurable
      · exact ae_of_all _ fun x ↦ by
          dsimp only [uncurry]
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianMollifier_nonneg ε _), mul_comm]
          exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hC x)
            (gaussianMollifier_nonneg ε _)
    · refine (integrable_const C).mono' ?_ ?_
      · exact (((((measurable_gaussianMollifier ε).comp (measurable_fst.sub measurable_snd)).mul
            (hg_meas.comp measurable_fst)).norm).stronglyMeasurable.integral_prod_left
          ).aestronglyMeasurable
      · exact ae_of_all _ fun y ↦ by
          rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
          calc ∫ x, ‖gaussianMollifier ε (x - y) * g x‖ ∂Measure.addHaar
              ≤ ∫ x, gaussianMollifier ε (x - y) * C ∂Measure.addHaar := by
                refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
                  (((integrable_gaussianMollifier ε).comp_sub_right y).mul_const C)
                  (ae_of_all _ fun x ↦ ?_)
                dsimp only
                rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianMollifier_nonneg ε _)]
                exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hC x)
                  (gaussianMollifier_nonneg ε _)
            _ = C := by
                rw [integral_mul_const, integral_sub_right_eq_self,
                  integral_gaussianMollifier_eq_one hε, one_mul]
  rw [integral_integral_swap hprod_int]
  congr 1
  ext y
  rw [integral_mul_gaussianMollifier_eq hε y g]
  congr 1
  ext x
  exact mul_comm _ _

/-- Narrow convergence of Gaussian mollifications `π_{1/(k+1)} → π` as `k → ∞`. -/
theorem tendsto_gaussianMollifiedMeasure {π : Measure E} [IsProbabilityMeasure π] :
    Tendsto (fun k : ℕ ↦
        @Measure.toProbabilityMeasure E _ (gaussianMollifiedMeasure π (1 / (k + 1 : ℝ)))
          (isProbabilityMeasure_gaussianMollifiedMeasure (by positivity)))
      atTop (𝓝 π.toProbabilityMeasure) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have heq : ∀ k : ℕ,
      ∫ x, f x ∂(gaussianMollifiedMeasure π (1 / (k + 1 : ℝ))) =
        ∫ y, ∫ u, f (y + (1 / (k + 1 : ℝ)) • u) * gaussianMollifier 1 u ∂Measure.addHaar ∂π :=
    fun k ↦ integral_gaussianMollifiedMeasure_eq (by positivity) f.continuous.measurable
      ⟨‖f‖, fun x ↦ f.norm_coe_le_norm x⟩
  simp_rw [Measure.coe_toProbabilityMeasure, heq]
  have hinner_tendsto : ∀ y : E,
      Tendsto (fun k : ℕ ↦
          ∫ u, f (y + (1 / (k + 1 : ℝ)) • u) * gaussianMollifier 1 u ∂Measure.addHaar)
        atTop (𝓝 (f y)) := fun y ↦ by
    have htarget : ∫ u : E, f y * gaussianMollifier 1 u ∂Measure.addHaar = f y := by
      rw [integral_const_mul, integral_gaussianMollifier_eq_one zero_lt_one, mul_one]
    rw [← htarget]
    refine tendsto_integral_of_dominated_convergence
      (bound := fun u ↦ ‖f‖ * gaussianMollifier 1 u)
      (fun k ↦ ((f.continuous.comp (continuous_const.add (continuous_const.smul continuous_id))).mul
        (continuous_gaussianMollifier 1)).aestronglyMeasurable)
      ((integrable_gaussianMollifier 1).const_mul ‖f‖)
      (fun k ↦ ae_of_all _ fun u ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianMollifier_nonneg 1 u)]
        exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm _)
          (gaussianMollifier_nonneg 1 u))
      (ae_of_all _ fun u ↦ ?_)
    have hε0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k + 1 : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hpt : Tendsto (fun k : ℕ ↦ y + (1 / (k + 1 : ℝ)) • u) atTop (𝓝 y) := by
      simpa using tendsto_const_nhds.add (hε0.smul_const u)
    exact ((f.continuous.tendsto y).comp hpt).mul tendsto_const_nhds
  refine tendsto_integral_of_dominated_convergence (bound := fun _ ↦ ‖f‖)
    (fun k ↦ by
      have hm : Measurable (fun p : E × E ↦
          f (p.1 + (1 / (k + 1 : ℝ)) • p.2) * gaussianMollifier 1 p.2) :=
        (f.continuous.measurable.comp
          (measurable_fst.add (measurable_const.smul measurable_snd))).mul
          ((measurable_gaussianMollifier 1).comp measurable_snd)
      exact hm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable)
    (integrable_const _)
    (fun k ↦ ae_of_all _ fun y ↦ by
      calc ‖∫ u, f (y + (1 / (k + 1 : ℝ)) • u) * gaussianMollifier 1 u ∂Measure.addHaar‖
          ≤ ∫ u, ‖f (y + (1 / (k + 1 : ℝ)) • u) * gaussianMollifier 1 u‖ ∂Measure.addHaar :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ u, ‖f‖ * gaussianMollifier 1 u ∂Measure.addHaar := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
              ((integrable_gaussianMollifier 1).const_mul ‖f‖) (ae_of_all _ fun u ↦ ?_)
            dsimp only
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianMollifier_nonneg 1 u)]
            exact mul_le_mul_of_nonneg_right
              (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm _)
              (gaussianMollifier_nonneg 1 u)
        _ = ‖f‖ := by
            rw [integral_const_mul, integral_gaussianMollifier_eq_one zero_lt_one, mul_one])
    (ae_of_all _ hinner_tendsto)

/-- Uniform tail bound for Gaussian mollifications of a compactly supported probability measure
across all scales `0 < ε ≤ 1`. -/
theorem gaussianMollifiedMeasure_compl_closedBall_le {π : Measure E} [IsProbabilityMeasure π]
    {R ε r : ℝ} (hsupp : π (Metric.closedBall (0 : E) R)ᶜ = 0)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hr : 0 < r) :
    gaussianMollifiedMeasure π ε (Metric.closedBall (0 : E) (R + r))ᶜ ≤
      ENNReal.ofReal
        ((∫ u : E, ‖u‖ ^ 2 * gaussianMollifier 1 u ∂Measure.addHaar) / r ^ 2) := by
  have : IsProbabilityMeasure (gaussianMollifiedMeasure π ε) :=
    isProbabilityMeasure_gaussianMollifiedMeasure hε0
  set S : Set E := (Metric.closedBall (0 : E) (R + r))ᶜ
  have hS_meas : MeasurableSet S := measurableSet_closedBall.compl
  have hreal_eq : (gaussianMollifiedMeasure π ε).real S =
      ∫ x, S.indicator (fun _ ↦ (1 : ℝ)) x ∂(gaussianMollifiedMeasure π ε) :=
    (integral_indicator_one hS_meas).symm
  have hreal_le : (gaussianMollifiedMeasure π ε).real S ≤
      (∫ u : E, ‖u‖ ^ 2 * gaussianMollifier 1 u ∂Measure.addHaar) / r ^ 2 := by
    rw [hreal_eq, integral_gaussianMollifiedMeasure_eq hε0
      (measurable_const.indicator hS_meas) ⟨1, fun x ↦ by
        by_cases hx : x ∈ S <;> simp [Set.indicator, hx]⟩]
    have hae_ball : ∀ᵐ y ∂π, ‖y‖ ≤ R := by
      filter_upwards [compl_mem_ae_iff.2 hsupp] with y hy
      simpa [Metric.mem_closedBall, dist_zero_right] using hy
    have hinner_le : ∀ y : E, ‖y‖ ≤ R →
        ∫ u, S.indicator (fun _ ↦ (1 : ℝ)) (y + ε • u) * gaussianMollifier 1 u ∂Measure.addHaar ≤
          (∫ u : E, ‖u‖ ^ 2 * gaussianMollifier 1 u ∂Measure.addHaar) / r ^ 2 := fun y hy ↦ by
      rw [← integral_div]
      refine integral_mono_of_nonneg
        (ae_of_all _ fun u ↦ mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
          (gaussianMollifier_nonneg 1 u))
        ((integrable_norm_sq_mul_gaussianMollifier (E := E) 1).div_const (r ^ 2))
        (ae_of_all _ fun u ↦ ?_)
      dsimp only
      rw [mul_div_right_comm]
      refine mul_le_mul_of_nonneg_right ?_ (gaussianMollifier_nonneg 1 u)
      by_cases hmem : y + ε • u ∈ S
      · rw [Set.indicator_of_mem hmem]
        have hgt : R + r < ‖y + ε • u‖ := by
          simpa [S, Metric.mem_closedBall, dist_zero_right, not_le] using hmem
        have htri : ‖y + ε • u‖ ≤ R + ‖u‖ := by
          calc ‖y + ε • u‖ ≤ ‖y‖ + ‖ε • u‖ := norm_add_le _ _
            _ = ‖y‖ + ε * ‖u‖ := by rw [norm_smul, Real.norm_of_nonneg hε0.le]
            _ ≤ R + 1 * ‖u‖ := add_le_add hy (mul_le_mul_of_nonneg_right hε1 (norm_nonneg u))
            _ = R + ‖u‖ := by rw [one_mul]
        have hru : r ≤ ‖u‖ := by linarith
        rw [one_le_div (sq_pos_of_pos hr)]
        exact sq_le_sq' (by linarith [norm_nonneg u]) hru
      · rw [Set.indicator_of_notMem hmem]
        positivity
    calc ∫ y, ∫ u, S.indicator (fun _ ↦ (1 : ℝ)) (y + ε • u) *
            gaussianMollifier 1 u ∂Measure.addHaar ∂π
        ≤ ∫ _y : E, (∫ u : E, ‖u‖ ^ 2 * gaussianMollifier 1 u ∂Measure.addHaar) / r ^ 2 ∂π := by
          refine integral_mono_of_nonneg
            (ae_of_all _ fun y ↦ integral_nonneg fun u ↦
              mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
                (gaussianMollifier_nonneg 1 u))
            (integrable_const _)
            (hae_ball.mono hinner_le)
      _ = (∫ u : E, ‖u‖ ^ 2 * gaussianMollifier 1 u ∂Measure.addHaar) / r ^ 2 := by
          simp
  have hconv : ENNReal.ofReal ((gaussianMollifiedMeasure π ε).real S) =
      gaussianMollifiedMeasure π ε S :=
    ENNReal.ofReal_toReal (measure_ne_top _ _)
  rw [← hconv]
  exact ENNReal.ofReal_le_ofReal hreal_le

/-- Jensen $L^1$ approximation estimate comparing the mollified velocity field against any bounded
continuous vector field `c : E →ᵇ E`. -/
theorem integral_norm_gaussianMollifiedVelocity_sub_le {π : Measure E} [IsProbabilityMeasure π]
    {b : E → E} {M ε : ℝ} (hε : 0 < ε) (hb_meas : Measurable b) (hb_bdd : ∀ x, ‖b x‖ ≤ M)
    (c : E →ᵇ E) :
    ∫ x, ‖gaussianMollifiedVelocity π b ε x - c x‖ ∂(gaussianMollifiedMeasure π ε) ≤
      ∫ y, ∫ u, ‖b y - c (y + ε • u)‖ * gaussianMollifier 1 u ∂Measure.addHaar ∂π := by
  have hM0 : 0 ≤ M := (norm_nonneg (b 0)).trans (hb_bdd 0)
  rw [gaussianMollifiedMeasure,
    integral_withDensity_eq_integral_toReal_smul
      (f := fun x ↦ ENNReal.ofReal (gaussianMollifiedDensity π ε x))
      (ENNReal.measurable_ofReal.comp (continuous_gaussianMollifiedDensity hε).measurable)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (gaussianMollifiedDensity_nonneg π ε _), smul_eq_mul]
  have hpt : ∀ x : E,
      gaussianMollifiedDensity π ε x * ‖gaussianMollifiedVelocity π b ε x - c x‖ ≤
        ∫ y, gaussianMollifier ε (x - y) * ‖b y - c x‖ ∂π := fun x ↦ by
    have hpos : 0 < gaussianMollifiedDensity π ε x := gaussianMollifiedDensity_pos hε x
    have hrewrite :
        gaussianMollifiedDensity π ε x • (gaussianMollifiedVelocity π b ε x - c x) =
          ∫ y, gaussianMollifier ε (x - y) • (b y - c x) ∂π := by
      rw [smul_sub, gaussianMollifiedVelocity, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul,
        gaussianMollifiedDensity, ← integral_smul_const,
        ← integral_sub (integrable_gaussianMollifier_smul_b hε hb_meas hb_bdd x)
          ((integrable_gaussianMollifier_sub hε x).smul_const (c x))]
      congr 1; ext y; exact (smul_sub _ _ _).symm
    calc gaussianMollifiedDensity π ε x * ‖gaussianMollifiedVelocity π b ε x - c x‖
        = ‖gaussianMollifiedDensity π ε x • (gaussianMollifiedVelocity π b ε x - c x)‖ := by
          rw [norm_smul, Real.norm_of_nonneg hpos.le]
      _ = ‖∫ y, gaussianMollifier ε (x - y) • (b y - c x) ∂π‖ := by rw [hrewrite]
      _ ≤ ∫ y, ‖gaussianMollifier ε (x - y) • (b y - c x)‖ ∂π := norm_integral_le_integral_norm _
      _ = ∫ y, gaussianMollifier ε (x - y) * ‖b y - c x‖ ∂π := by
          congr 1; ext y
          rw [norm_smul, Real.norm_of_nonneg (gaussianMollifier_nonneg ε _)]
  have hprod_int :
      Integrable (uncurry fun x y : E ↦ gaussianMollifier ε (x - y) * ‖b y - c x‖)
        (Measure.addHaar.prod π) := by
    have hmeas : Measurable (uncurry fun x y : E ↦ gaussianMollifier ε (x - y) * ‖b y - c x‖) :=
      ((measurable_gaussianMollifier ε).comp (measurable_fst.sub measurable_snd)).mul
        ((hb_meas.comp measurable_snd).sub (c.continuous.measurable.comp measurable_fst)).norm
    rw [integrable_prod_iff' hmeas.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun y ↦ ?_, ?_⟩
    · refine (((integrable_gaussianMollifier ε).comp_sub_right y).mul_const (M + ‖c‖)).mono'
        (hmeas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      dsimp only [uncurry]
      rw [Real.norm_of_nonneg (mul_nonneg (gaussianMollifier_nonneg ε _) (norm_nonneg _))]
      refine mul_le_mul_of_nonneg_left ?_ (gaussianMollifier_nonneg ε _)
      exact (norm_sub_le _ _).trans (add_le_add (hb_bdd y) (c.norm_coe_le_norm x))
    · refine (integrable_const (M + ‖c‖)).mono'
        (hmeas.norm.stronglyMeasurable.integral_prod_left.aestronglyMeasurable)
        (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      calc ∫ x, ‖gaussianMollifier ε (x - y) * ‖b y - c x‖‖ ∂Measure.addHaar
          ≤ ∫ x, gaussianMollifier ε (x - y) * (M + ‖c‖) ∂Measure.addHaar := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
              (((integrable_gaussianMollifier ε).comp_sub_right y).mul_const _)
              (ae_of_all _ fun x ↦ ?_)
            dsimp only
            rw [Real.norm_of_nonneg (mul_nonneg (gaussianMollifier_nonneg ε _) (norm_nonneg _))]
            refine mul_le_mul_of_nonneg_left ?_ (gaussianMollifier_nonneg ε _)
            exact (norm_sub_le _ _).trans (add_le_add (hb_bdd y) (c.norm_coe_le_norm x))
        _ = M + ‖c‖ := by
            rw [integral_mul_const, integral_sub_right_eq_self,
              integral_gaussianMollifier_eq_one hε, one_mul]
  calc ∫ x, gaussianMollifiedDensity π ε x *
          ‖gaussianMollifiedVelocity π b ε x - c x‖ ∂Measure.addHaar
      ≤ ∫ x, ∫ y, gaussianMollifier ε (x - y) * ‖b y - c x‖ ∂π ∂Measure.addHaar := by
        refine integral_mono_of_nonneg
          (ae_of_all _ fun x ↦ mul_nonneg (gaussianMollifiedDensity_nonneg π ε x) (norm_nonneg _))
          hprod_int.integral_prod_left (ae_of_all _ hpt)
    _ = ∫ y, ∫ x, gaussianMollifier ε (x - y) * ‖b y - c x‖ ∂Measure.addHaar ∂π :=
        integral_integral_swap hprod_int
    _ = ∫ y, ∫ u, ‖b y - c (y + ε • u)‖ * gaussianMollifier 1 u ∂Measure.addHaar ∂π := by
        congr 1; ext y
        rw [integral_mul_gaussianMollifier_eq hε y (fun x ↦ ‖b y - c x‖)]
        congr 1; ext x; exact mul_comm _ _

/-- As `ε = 1 / (k + 1) → 0`, the Jensen upper bound converges to `∫ y, ‖b y - c y‖ ∂π`. -/
theorem tendsto_integral_norm_sub_comp_gaussianMollifier {π : Measure E} [IsProbabilityMeasure π]
    {b : E → E} {M : ℝ} (hb_meas : Measurable b) (hb_bdd : ∀ x, ‖b x‖ ≤ M) (c : E →ᵇ E) :
    Tendsto (fun k : ℕ ↦
        ∫ y, ∫ u, ‖b y - c (y + (1 / (k + 1 : ℝ)) • u)‖ *
          gaussianMollifier 1 u ∂Measure.addHaar ∂π)
      atTop (𝓝 (∫ y, ‖b y - c y‖ ∂π)) := by
  have hM0 : 0 ≤ M := (norm_nonneg (b 0)).trans (hb_bdd 0)
  have hinner : ∀ y : E,
      Tendsto (fun k : ℕ ↦
          ∫ u, ‖b y - c (y + (1 / (k + 1 : ℝ)) • u)‖ * gaussianMollifier 1 u ∂Measure.addHaar)
        atTop (𝓝 ‖b y - c y‖) := fun y ↦ by
    have htarget : ∫ u : E, ‖b y - c y‖ * gaussianMollifier 1 u ∂Measure.addHaar = ‖b y - c y‖ := by
      rw [integral_const_mul, integral_gaussianMollifier_eq_one zero_lt_one, mul_one]
    rw [← htarget]
    refine tendsto_integral_of_dominated_convergence
      (bound := fun u ↦ (M + ‖c‖) * gaussianMollifier 1 u)
      (fun k ↦ (((continuous_const.sub (c.continuous.comp
        (continuous_const.add (continuous_const.smul continuous_id)))).norm).mul
        (continuous_gaussianMollifier 1)).aestronglyMeasurable)
      ((integrable_gaussianMollifier 1).const_mul (M + ‖c‖))
      (fun k ↦ ae_of_all _ fun u ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (gaussianMollifier_nonneg 1 u))]
        exact mul_le_mul_of_nonneg_right
          ((norm_sub_le _ _).trans (add_le_add (hb_bdd y) (c.norm_coe_le_norm _)))
          (gaussianMollifier_nonneg 1 u))
      (ae_of_all _ fun u ↦ ?_)
    have hε0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k + 1 : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hpt : Tendsto (fun k : ℕ ↦ y + (1 / (k + 1 : ℝ)) • u) atTop (𝓝 y) := by
      simpa using tendsto_const_nhds.add (hε0.smul_const u)
    exact ((tendsto_const_nhds.sub ((c.continuous.tendsto y).comp hpt)).norm).mul tendsto_const_nhds
  refine tendsto_integral_of_dominated_convergence (bound := fun _ ↦ M + ‖c‖)
    (fun k ↦ by
      have hm : Measurable (fun p : E × E ↦
          ‖b p.1 - c (p.1 + (1 / (k + 1 : ℝ)) • p.2)‖ * gaussianMollifier 1 p.2) :=
        ((hb_meas.comp measurable_fst).sub (c.continuous.measurable.comp
          (measurable_fst.add (measurable_const.smul measurable_snd)))).norm.mul
          ((measurable_gaussianMollifier 1).comp measurable_snd)
      exact hm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable)
    (integrable_const _)
    (fun k ↦ ae_of_all _ fun y ↦ by
      calc ‖∫ u, ‖b y - c (y + (1 / (k + 1 : ℝ)) • u)‖ * gaussianMollifier 1 u ∂Measure.addHaar‖
          ≤ ∫ u, ‖‖b y - c (y + (1 / (k + 1 : ℝ)) • u)‖ * gaussianMollifier 1 u‖ ∂Measure.addHaar :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ u, (M + ‖c‖) * gaussianMollifier 1 u ∂Measure.addHaar := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
              ((integrable_gaussianMollifier 1).const_mul (M + ‖c‖)) (ae_of_all _ fun u ↦ ?_)
            dsimp only
            rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (gaussianMollifier_nonneg 1 u))]
            exact mul_le_mul_of_nonneg_right
              ((norm_sub_le _ _).trans (add_le_add (hb_bdd y) (c.norm_coe_le_norm _)))
              (gaussianMollifier_nonneg 1 u)
        _ = M + ‖c‖ := by
            rw [integral_const_mul, integral_gaussianMollifier_eq_one zero_lt_one, mul_one])
    (ae_of_all _ hinner)

/-! ### Stationary continuity equation and global ODE flow invariance -/

private lemma integral_fderiv_gaussianMollifiedVelocity_eq_zero {π : Measure E}
    [IsProbabilityMeasure π] {b : E → E} {M ε : ℝ} (hε : 0 < ε)
    (hb_meas : Measurable b) (hb_bdd : ∀ x, ‖b x‖ ≤ M)
    (hinv : ∀ f : E → ℝ, ContDiff ℝ 2 f → (∃ C₀, ∀ x, ‖f x‖ ≤ C₀) →
      (∃ C₁, ∀ x, ‖fderiv ℝ f x‖ ≤ C₁) → (∃ C₂, ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ C₂) →
      ∫ x, fderiv ℝ f x (b x) ∂π = 0)
    {g : E → ℝ} (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g) :
    ∫ x, fderiv ℝ g x (gaussianMollifiedVelocity π b ε x) ∂(gaussianMollifiedMeasure π ε) = 0 := by
  have hM0 : 0 ≤ M := (norm_nonneg (b 0)).trans (hb_bdd 0)
  have hρ_loc : LocallyIntegrable (gaussianMollifier (E := E) ε) Measure.addHaar :=
    (integrable_gaussianMollifier ε).locallyIntegrable
  set f : E → ℝ := gaussianMollifier ε ⋆[lsmul ℝ ℝ, Measure.addHaar] g
  have hf_cd : ContDiff ℝ 2 f := hgc.contDiff_convolution_right (lsmul ℝ ℝ) hρ_loc hg
  have hg_bdd : ∃ C₀, ∀ x, ‖g x‖ ≤ C₀ := by
    obtain ⟨C₀, hC₀⟩ := hgc.exists_bound_of_continuous hg.continuous
    exact ⟨C₀, hC₀⟩
  have hDg_bdd : ∃ C₁, ∀ x, ‖fderiv ℝ g x‖ ≤ C₁ := by
    have hDgc : HasCompactSupport (fderiv ℝ g) := hgc.fderiv ℝ
    have hDg_cont : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by norm_num)
    exact hDgc.exists_bound_of_continuous hDg_cont
  have hD2g_bdd : ∃ C₂, ∀ x, ‖iteratedFDeriv ℝ 2 g x‖ ≤ C₂ := by
    have hD2gc : HasCompactSupport (iteratedFDeriv ℝ 2 g) := hgc.iteratedFDeriv 2
    have hD2g_cont : Continuous (iteratedFDeriv ℝ 2 g) := hg.continuous_iteratedFDeriv le_rfl
    exact hD2gc.exists_bound_of_continuous hD2g_cont
  obtain ⟨C₀, hC₀⟩ := hg_bdd
  obtain ⟨C₁, hC₁⟩ := hDg_bdd
  obtain ⟨C₂, hC₂⟩ := hD2g_bdd
  have hC₀0 : 0 ≤ C₀ := (norm_nonneg (g 0)).trans (hC₀ 0)
  have hC₁0 : 0 ≤ C₁ := (norm_nonneg (fderiv ℝ g 0)).trans (hC₁ 0)
  have hC₂0 : 0 ≤ C₂ := (norm_nonneg (iteratedFDeriv ℝ 2 g 0)).trans (hC₂ 0)
  have hf_C0 : ∃ C, ∀ y, ‖f y‖ ≤ C := by
    refine ⟨C₀, fun y ↦ ?_⟩
    calc ‖f y‖ = ‖∫ x, gaussianMollifier ε x * g (y - x) ∂Measure.addHaar‖ := rfl
      _ ≤ ∫ x, ‖gaussianMollifier ε x * g (y - x)‖ ∂Measure.addHaar :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x, gaussianMollifier ε x * C₀ ∂Measure.addHaar := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            ((integrable_gaussianMollifier ε).mul_const C₀) (ae_of_all _ fun x ↦ ?_)
          dsimp only
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianMollifier_nonneg ε x)]
          exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hC₀ (y - x))
            (gaussianMollifier_nonneg ε x)
      _ = C₀ := by rw [integral_mul_const, integral_gaussianMollifier_eq_one hε, one_mul]
  have hf_deriv_apply : ∀ y v : E,
      fderiv ℝ f y v = ∫ x, fderiv ℝ g x v * gaussianMollifier ε (x - y) ∂Measure.addHaar := by
    intro y v
    have h1 := hgc.fderiv_convolution_right_apply (lsmul ℝ ℝ) (μ := Measure.addHaar)
      hρ_loc (hg.of_le (by norm_num)) y v
    change fderiv ℝ f y v = ∫ x, gaussianMollifier ε x * fderiv ℝ g (y - x) v ∂Measure.addHaar
      at h1
    rw [h1]
    have hsub := integral_sub_left_eq_self
      (fun x : E ↦ gaussianMollifier ε (y - x) * fderiv ℝ g x v) Measure.addHaar y
    have hsym : ∀ x : E, gaussianMollifier ε (y - x) = gaussianMollifier ε (x - y) := fun x ↦ by
      rw [← gaussianMollifier_neg, neg_sub]
    calc ∫ x, gaussianMollifier ε x * fderiv ℝ g (y - x) v ∂Measure.addHaar
        = ∫ x, gaussianMollifier ε (y - x) * fderiv ℝ g x v ∂Measure.addHaar := by
          simpa [sub_sub_cancel] using hsub
      _ = ∫ x, fderiv ℝ g x v * gaussianMollifier ε (x - y) ∂Measure.addHaar := by
          congr 1; ext x; rw [hsym x, mul_comm]
  have hf_C1 : ∃ C, ∀ y, ‖fderiv ℝ f y‖ ≤ C := by
    refine ⟨C₁, fun y ↦ ContinuousLinearMap.opNorm_le_bound _ hC₁0 fun v ↦ ?_⟩
    rw [hf_deriv_apply y v]
    calc ‖∫ x, fderiv ℝ g x v * gaussianMollifier ε (x - y) ∂Measure.addHaar‖
        ≤ ∫ x, ‖fderiv ℝ g x v * gaussianMollifier ε (x - y)‖ ∂Measure.addHaar :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x, (C₁ * ‖v‖) * gaussianMollifier ε (x - y) ∂Measure.addHaar := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            (((integrable_gaussianMollifier ε).comp_sub_right y).const_mul _)
            (ae_of_all _ fun x ↦ ?_)
          dsimp only
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianMollifier_nonneg ε _)]
          refine mul_le_mul_of_nonneg_right ?_ (gaussianMollifier_nonneg ε _)
          exact ((fderiv ℝ g x).le_opNorm v).trans
            (mul_le_mul_of_nonneg_right (hC₁ x) (norm_nonneg v))
      _ = C₁ * ‖v‖ := by
          rw [integral_const_mul, integral_sub_right_eq_self,
            integral_gaussianMollifier_eq_one hε, mul_one]
  have hf_C2 : ∃ C, ∀ y, ‖iteratedFDeriv ℝ 2 f y‖ ≤ C := by
    have hiter := hgc.iteratedFDeriv_convolution_right (lsmul ℝ ℝ) (μ := Measure.addHaar)
      hρ_loc hg (n := 2) le_rfl
    set B := (ContinuousLinearMap.compContinuousMultilinearMapL ℝ
      (fun _ : Fin 2 ↦ E) ℝ ℝ).comp (lsmul ℝ ℝ)
    refine ⟨‖B‖ * C₂, fun y ↦ ?_⟩
    rw [hiter]
    calc ‖(gaussianMollifier ε ⋆[B, Measure.addHaar] iteratedFDeriv ℝ 2 g) y‖
        ≤ ∫ x, ‖B (gaussianMollifier ε x) (iteratedFDeriv ℝ 2 g (y - x))‖ ∂Measure.addHaar :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x, ‖B‖ * gaussianMollifier ε x * C₂ ∂Measure.addHaar := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            (((integrable_gaussianMollifier ε).const_mul ‖B‖).mul_const C₂)
            (ae_of_all _ fun x ↦ ?_)
          dsimp only
          calc ‖B (gaussianMollifier ε x) (iteratedFDeriv ℝ 2 g (y - x))‖
              ≤ ‖B (gaussianMollifier ε x)‖ * ‖iteratedFDeriv ℝ 2 g (y - x)‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ (‖B‖ * ‖gaussianMollifier ε x‖) * C₂ :=
                mul_le_mul (ContinuousLinearMap.le_opNorm _ _) (hC₂ (y - x))
                  (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            _ = ‖B‖ * gaussianMollifier ε x * C₂ := by
                rw [Real.norm_of_nonneg (gaussianMollifier_nonneg ε x)]
      _ = ‖B‖ * C₂ := by
          have heq : (fun x : E ↦ ‖B‖ * gaussianMollifier ε x * C₂) =
              fun x : E ↦ (‖B‖ * C₂) * gaussianMollifier ε x := by ext x; ring
          rw [heq, integral_const_mul, integral_gaussianMollifier_eq_one hε, mul_one]
  have hzero : ∫ y, fderiv ℝ f y (b y) ∂π = 0 := hinv f hf_cd hf_C0 hf_C1 hf_C2
  rw [gaussianMollifiedMeasure,
    integral_withDensity_eq_integral_toReal_smul
      (f := fun x ↦ ENNReal.ofReal (gaussianMollifiedDensity π ε x))
      (ENNReal.measurable_ofReal.comp (continuous_gaussianMollifiedDensity (π := π) hε).measurable)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (gaussianMollifiedDensity_nonneg π ε _), smul_eq_mul]
  have hstep1 : ∀ x : E,
      gaussianMollifiedDensity π ε x * fderiv ℝ g x (gaussianMollifiedVelocity π b ε x) =
        ∫ y, fderiv ℝ g x (b y) * gaussianMollifier ε (x - y) ∂π := fun x ↦ by
    have hpos : 0 < gaussianMollifiedDensity π ε x := gaussianMollifiedDensity_pos hε x
    have h1 : gaussianMollifiedDensity π ε x * fderiv ℝ g x (gaussianMollifiedVelocity π b ε x) =
        fderiv ℝ g x (∫ y, gaussianMollifier ε (x - y) • b y ∂π) := by
      rw [← smul_eq_mul, ← map_smul, gaussianMollifiedVelocity, smul_smul,
        mul_inv_cancel₀ hpos.ne', one_smul]
    rw [h1, ← ContinuousLinearMap.integral_comp_comm (fderiv ℝ g x)
      (integrable_gaussianMollifier_smul_b hε hb_meas hb_bdd x)]
    congr 1; ext y
    rw [map_smul, smul_eq_mul, mul_comm]
  simp_rw [hstep1]
  have hprod_int :
      Integrable (uncurry fun x y : E ↦ fderiv ℝ g x (b y) * gaussianMollifier ε (x - y))
        (Measure.addHaar.prod π) := by
    have hDg_cont : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by norm_num)
    have hmeas : Measurable
        (uncurry fun x y : E ↦ fderiv ℝ g x (b y) * gaussianMollifier ε (x - y)) :=
      ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := ℝ)).continuous.measurable.comp
        ((hDg_cont.measurable.comp measurable_fst).prodMk (hb_meas.comp measurable_snd))).mul
        ((measurable_gaussianMollifier ε).comp (measurable_fst.sub measurable_snd))
    rw [integrable_prod_iff' hmeas.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun y ↦ ?_, ?_⟩
    · refine (((integrable_gaussianMollifier ε).comp_sub_right y).const_mul (C₁ * M)).mono'
        (hmeas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      dsimp only [uncurry]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianMollifier_nonneg ε _)]
      refine mul_le_mul_of_nonneg_right ?_ (gaussianMollifier_nonneg ε _)
      calc |fderiv ℝ g x (b y)| ≤ ‖fderiv ℝ g x‖ * ‖b y‖ := (fderiv ℝ g x).le_opNorm (b y)
        _ ≤ C₁ * M := mul_le_mul (hC₁ x) (hb_bdd y) (norm_nonneg _) hC₁0
    · refine (integrable_const (C₁ * M)).mono'
        (hmeas.norm.stronglyMeasurable.integral_prod_left.aestronglyMeasurable)
        (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      calc ∫ x, ‖fderiv ℝ g x (b y) * gaussianMollifier ε (x - y)‖ ∂Measure.addHaar
          ≤ ∫ x, (C₁ * M) * gaussianMollifier ε (x - y) ∂Measure.addHaar := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
              (((integrable_gaussianMollifier ε).comp_sub_right y).const_mul _)
              (ae_of_all _ fun x ↦ ?_)
            dsimp only
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianMollifier_nonneg ε _)]
            refine mul_le_mul_of_nonneg_right ?_ (gaussianMollifier_nonneg ε _)
            calc |fderiv ℝ g x (b y)| ≤ ‖fderiv ℝ g x‖ * ‖b y‖ := (fderiv ℝ g x).le_opNorm (b y)
              _ ≤ C₁ * M := mul_le_mul (hC₁ x) (hb_bdd y) (norm_nonneg _) hC₁0
        _ = C₁ * M := by
            rw [integral_const_mul, integral_sub_right_eq_self,
              integral_gaussianMollifier_eq_one hε, mul_one]
  rw [integral_integral_swap hprod_int]
  simp_rw [← hf_deriv_apply]
  exact hzero

/-- If `(π, b)` satisfies stationary infinitesimal invariance for bounded `C²` test functions with
bounded first and second derivatives, then the constant curve `t ↦ gaussianMollifiedMeasure π ε`
with velocity `gaussianMollifiedVelocity π b ε` solves `TauCeti.IsContinuityEquation` on every
interval `(a, b_t)`. -/
theorem isContinuityEquation_gaussianMollified {π : Measure E} [IsProbabilityMeasure π]
    {b : E → E} {M ε : ℝ} (hε : 0 < ε) (hb_meas : Measurable b) (hb_bdd : ∀ x, ‖b x‖ ≤ M)
    (hinv : ∀ f : E → ℝ, ContDiff ℝ 2 f → (∃ C₀, ∀ x, ‖f x‖ ≤ C₀) →
      (∃ C₁, ∀ x, ‖fderiv ℝ f x‖ ≤ C₁) → (∃ C₂, ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ C₂) →
      ∫ x, fderiv ℝ f x (b x) ∂π = 0)
    (a b_t : ℝ) :
    TauCeti.IsContinuityEquation (fun _ ↦ gaussianMollifiedMeasure π ε)
      (fun _ ↦ gaussianMollifiedVelocity π b ε) a b_t := by
  have : IsProbabilityMeasure (gaussianMollifiedMeasure π ε) :=
    isProbabilityMeasure_gaussianMollifiedMeasure hε
  have hM0 : 0 ≤ M := (norm_nonneg (b 0)).trans (hb_bdd 0)
  have hvel_cont : Continuous (gaussianMollifiedVelocity π b ε) :=
    continuous_gaussianMollifiedVelocity hε hb_meas hb_bdd
  refine
    { measurable := measurable_const
      measurable_velocity := (hvel_cont.comp continuous_snd).measurable
      lintegral_measure_univ_lt_top := by
        simp [measure_univ, Real.volume_Ioo]
      lintegral_lintegral_enorm_lt_top := by
        have hle : ∫⁻ x, ‖gaussianMollifiedVelocity π b ε x‖ₑ ∂(gaussianMollifiedMeasure π ε) ≤
            ENNReal.ofReal M := by
          calc ∫⁻ x, ‖gaussianMollifiedVelocity π b ε x‖ₑ ∂(gaussianMollifiedMeasure π ε)
              ≤ ∫⁻ _x, ENNReal.ofReal M ∂(gaussianMollifiedMeasure π ε) := by
                refine lintegral_mono fun x ↦ ?_
                rw [← ofReal_norm]
                exact ENNReal.ofReal_le_ofReal
                  (norm_gaussianMollifiedVelocity_le hε hb_meas hb_bdd x)
            _ = ENNReal.ofReal M := by simp
        calc ∫⁻ t in Ioo a b_t,
                ∫⁻ x, ‖gaussianMollifiedVelocity π b ε x‖ₑ ∂(gaussianMollifiedMeasure π ε)
            ≤ ∫⁻ _t in Ioo a b_t, ENNReal.ofReal M := setLIntegral_mono' measurableSet_Ioo
              fun _ _ ↦ hle
          _ < ∞ := by
              simp [ENNReal.mul_lt_top ENNReal.ofReal_lt_top, Real.volume_Ioo]
      integral_integral_fderiv_eq_zero := ?_ }
  intro φ hφ hφc hφs
  have hconst := (TauCeti.isContinuityEquation_const (gaussianMollifiedMeasure π ε) a b_t)
    |>.integral_integral_fderiv_eq_zero hφ hφc hφs
  have hDφ_bdd : ∃ C, ∀ q, ‖fderiv ℝ φ q‖ ≤ C :=
    (hφc.fderiv ℝ).exists_bound_of_continuous (hφ.continuous_fderiv (by simp))
  obtain ⟨C, hC⟩ := hDφ_bdd
  have hsplit : ∀ t x,
      fderiv ℝ φ (t, x) (1, gaussianMollifiedVelocity π b ε x) =
        fderiv ℝ φ (t, x) (1, (0 : E)) +
          fderiv ℝ φ (t, x) (0, gaussianMollifiedVelocity π b ε x) := fun t x ↦ by
    have hpair : ((1 : ℝ), gaussianMollifiedVelocity π b ε x) =
        ((1 : ℝ), (0 : E)) + ((0 : ℝ), gaussianMollifiedVelocity π b ε x) := by
      ext <;> simp
    rw [hpair, map_add]
  have hspace_zero : ∀ t : ℝ,
      ∫ x, fderiv ℝ φ (t, x) (0, gaussianMollifiedVelocity π b ε x)
        ∂(gaussianMollifiedMeasure π ε) = 0 := fun t ↦ by
    let g : E → ℝ := fun x ↦ φ (t, x)
    have hg : ContDiff ℝ 2 g :=
      (hφ.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)
    have hgc : HasCompactSupport g := by
      refine HasCompactSupport.of_support_subset_isCompact
        (hφc.isCompact.image continuous_snd) fun x hx ↦ ?_
      exact ⟨(t, x), subset_tsupport φ hx, rfl⟩
    have hfg : ∀ x v : E, fderiv ℝ φ (t, x) (0, v) = fderiv ℝ g x v := fun x v ↦ by
      have hd : HasFDerivAt g
          ((fderiv ℝ φ (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) x := by
        have h1 : HasFDerivAt φ (fderiv ℝ φ (t, x)) (t, x) :=
          (hφ.differentiable (by simp) (t, x)).hasFDerivAt
        have h2 : HasFDerivAt (fun z : E ↦ (t, z)) (ContinuousLinearMap.inr ℝ ℝ E) x :=
          (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
        exact h1.comp x h2
      rw [hd.fderiv]
      rfl
    simp_rw [hfg]
    exact integral_fderiv_gaussianMollifiedVelocity_eq_zero hε hb_meas hb_bdd hinv hg hgc
  have hint1 : ∀ t : ℝ,
      Integrable (fun x ↦ fderiv ℝ φ (t, x) (1, (0 : E))) (gaussianMollifiedMeasure π ε) :=
    fun t ↦ by
      refine (integrable_const C).mono'
        (((hφ.continuous_fderiv (by simp)).comp (continuous_const.prodMk continuous_id)).clm_apply
          continuous_const).aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      calc ‖fderiv ℝ φ (t, x) (1, (0 : E))‖
          ≤ ‖fderiv ℝ φ (t, x)‖ * ‖((1 : ℝ), (0 : E))‖ := (fderiv ℝ φ (t, x)).le_opNorm _
        _ ≤ C * 1 := by
            have h1 : ‖((1 : ℝ), (0 : E))‖ = 1 := by simp [Prod.norm_def]
            rw [h1]
            exact mul_le_mul_of_nonneg_right (hC (t, x)) zero_le_one
        _ = C := mul_one C
  have hint2 : ∀ t : ℝ,
      Integrable (fun x ↦ fderiv ℝ φ (t, x) (0, gaussianMollifiedVelocity π b ε x))
        (gaussianMollifiedMeasure π ε) := fun t ↦ by
    refine (integrable_const (C * M)).mono'
      (((hφ.continuous_fderiv (by simp)).comp (continuous_const.prodMk continuous_id)).clm_apply
        (continuous_const.prodMk hvel_cont)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    calc ‖fderiv ℝ φ (t, x) (0, gaussianMollifiedVelocity π b ε x)‖
        ≤ ‖fderiv ℝ φ (t, x)‖ * ‖((0 : ℝ), gaussianMollifiedVelocity π b ε x)‖ :=
          (fderiv ℝ φ (t, x)).le_opNorm _
      _ ≤ C * M := by
          have h2 : ‖((0 : ℝ), gaussianMollifiedVelocity π b ε x)‖ =
              ‖gaussianMollifiedVelocity π b ε x‖ := by simp [Prod.norm_def]
          rw [h2]
          exact mul_le_mul (hC (t, x)) (norm_gaussianMollifiedVelocity_le hε hb_meas hb_bdd x)
            (norm_nonneg _) ((norm_nonneg (fderiv ℝ φ (0, 0))).trans (hC (0, 0)))
  simp_rw [hsplit]
  have heq : ∀ t : ℝ,
      ∫ x, (fderiv ℝ φ (t, x) (1, (0 : E)) +
          fderiv ℝ φ (t, x) (0, gaussianMollifiedVelocity π b ε x))
        ∂(gaussianMollifiedMeasure π ε) =
      ∫ x, fderiv ℝ φ (t, x) (1, (0 : E)) ∂(gaussianMollifiedMeasure π ε) := fun t ↦ by
    rw [integral_add (hint1 t) (hint2 t), hspace_zero t, add_zero]
  simp_rw [heq]
  exact hconst

/-- **Global flow invariance of Gaussian mollifications.** If `(π, b)` satisfies stationary
infinitesimal invariance and `gaussianMollifiedVelocity π b ε` is globally Lipschitz, then
`gaussianMollifiedMeasure π ε` is invariant under `ODE.globalSolution` for every `t : ℝ`. -/
theorem map_globalSolution_gaussianMollifiedMeasure {π : Measure E} [IsProbabilityMeasure π]
    {b : E → E} {M ε : ℝ} (hε : 0 < ε) (hb_meas : Measurable b) (hb_bdd : ∀ x, ‖b x‖ ≤ M)
    (hinv : ∀ f : E → ℝ, ContDiff ℝ 2 f → (∃ C₀, ∀ x, ‖f x‖ ≤ C₀) →
      (∃ C₁, ∀ x, ‖fderiv ℝ f x‖ ≤ C₁) → (∃ C₂, ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ C₂) →
      ∫ x, fderiv ℝ f x (b x) ∂π = 0)
    {L : ℝ≥0} (hb_lip : LipschitzWith L (gaussianMollifiedVelocity π b ε)) (t : ℝ) :
    (gaussianMollifiedMeasure π ε).map
        (fun x ↦ ODE.globalSolution (gaussianMollifiedVelocity π b ε) hb_lip x t) =
      gaussianMollifiedMeasure π ε := by
  have : IsProbabilityMeasure (gaussianMollifiedMeasure π ε) :=
    isProbabilityMeasure_gaussianMollifiedMeasure hε
  set v : E → E := gaussianMollifiedVelocity π b ε
  set μ : Measure E := gaussianMollifiedMeasure π ε
  have hnonneg : ∀ s : ℝ, 0 ≤ s →
      μ.map (fun x ↦ ODE.globalSolution v hb_lip x s) = μ := fun s hs ↦ by
    let ν : ℝ → FiniteMeasure E := fun _ ↦ ⟨μ, inferInstance⟩
    let Φ : ℝ → ℝ → E → E := fun t₀ t₁ x ↦ ODE.globalSolution v hb_lip x (t₁ - t₀)
    have hcont : Continuous (uncurry fun _ : ℝ ↦ v) := hb_lip.continuous.comp continuous_snd
    have hΦ_id : ∀ t₀ x, Φ t₀ t₀ x = x := fun t₀ x ↦ by
      simp [Φ, ODE.globalSolution_zero]
    have hΦ_deriv : ∀ t₀ x τ, HasDerivAt (fun r ↦ Φ t₀ r x) (v (Φ t₀ τ x)) τ := fun t₀ x τ ↦ by
      have hc := (ODE.hasDerivAt_globalSolution v hb_lip x (τ - t₀)).scomp τ
        ((hasDerivAt_id τ).sub_const t₀)
      simpa [Φ, Function.comp_def] using hc
    have hc : TauCeti.IsContinuityEquation (fun t' ↦ (ν t' : Measure E)) (fun _ ↦ v) 0 s :=
      isContinuityEquation_gaussianMollified hε hb_meas hb_bdd hinv 0 s
    have hflow := eq_map_flow_of_isContinuityEquation hcont (fun _ ↦ hb_lip) hΦ_id hΦ_deriv hc
      continuous_const.continuousOn (right_mem_Icc.2 hs)
    simpa [ν, Φ] using hflow.symm
  rcases le_total 0 t with ht | ht
  · exact hnonneg t ht
  · have hpos : μ.map (fun x ↦ ODE.globalSolution v hb_lip x (-t)) = μ :=
      hnonneg (-t) (neg_nonneg.2 ht)
    have hm1 : Measurable (fun x ↦ ODE.globalSolution v hb_lip x t) :=
      ((ODE.continuous_globalSolution v hb_lip).comp
        (continuous_const.prodMk continuous_id)).measurable
    have hm2 : Measurable (fun x ↦ ODE.globalSolution v hb_lip x (-t)) :=
      ((ODE.continuous_globalSolution v hb_lip).comp
        (continuous_const.prodMk continuous_id)).measurable
    calc μ.map (fun x ↦ ODE.globalSolution v hb_lip x t)
        = (μ.map (fun x ↦ ODE.globalSolution v hb_lip x (-t))).map
            (fun x ↦ ODE.globalSolution v hb_lip x t) := by rw [hpos]
      _ = μ.map ((fun x ↦ ODE.globalSolution v hb_lip x t) ∘
            (fun x ↦ ODE.globalSolution v hb_lip x (-t))) := Measure.map_map hm1 hm2
      _ = μ.map id := by
          congr 1; ext x
          simp only [Function.comp_apply, id_eq]
          rw [← ODE.globalSolution_add, neg_add_cancel, ODE.globalSolution_zero]
      _ = μ := Measure.map_id

end MeasureTheory
