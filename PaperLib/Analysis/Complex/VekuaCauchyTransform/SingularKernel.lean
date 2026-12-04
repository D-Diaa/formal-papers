/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Topology.Algebra.Module.Determinant

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Complex.Conformal.Area
import TauCeti.Analysis.Complex.Determinant
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Vekua's Two-Pole Singular Kernel Trichotomy and Complex Inversion Jacobian

This module establishes the complex inversion Jacobian change-of-variables formulas on `ℂ` and
Vekua's three-regime integral estimate for two-pole Riesz-type singular kernels
`‖z - k₁‖ ^ (-μ) * ‖z - k₂‖ ^ (-ν)` on bounded planar sets.

## Main declarations

* `PaperLib.Complex.hasFDerivAt_inv_real`: the real Fréchet derivative of complex inversion
  `z ↦ z⁻¹` at `w ≠ 0`.
* `PaperLib.Complex.abs_det_fderiv_inv_complex`: exact real Jacobian determinant
  `|(fderiv ℝ (fun z : ℂ ↦ z⁻¹) w).det| = ‖w‖ ^ (-4 : ℝ)` for `w ≠ 0`.
* `PaperLib.Complex.lintegral_image_inv_eq`, `PaperLib.Complex.integral_image_inv_eq`,
  `PaperLib.Complex.integrableOn_image_inv_iff`: Lebesgue, Bochner, and `IntegrableOn`
  change-of-variables formulas under complex inversion `z ↦ z⁻¹` on measurable subsets of
  `{(0 : ℂ)}ᶜ`.
* `PaperLib.VekuaCauchyTransform.twoPoleKernel`,
  `PaperLib.VekuaCauchyTransform.twoPoleKernel_def`,
  `PaperLib.VekuaCauchyTransform.twoPoleKernel_nonneg`,
  `PaperLib.VekuaCauchyTransform.measurable_twoPoleKernel`,
  `PaperLib.VekuaCauchyTransform.twoPoleKernel_comm`: the two-pole Riesz kernel
  `z ↦ ‖z - k₁‖ ^ (-μ) * ‖z - k₂‖ ^ (-ν)` and basic properties.
* `PaperLib.VekuaCauchyTransform.integrableOn_twoPoleKernel_ball`: local integrability of
  `‖z‖ ^ (-μ) * ‖z + 1‖ ^ (-ν)` on `Metric.ball 0 2` for `0 < μ < 2` and `0 < ν < 2`.
* `PaperLib.VekuaCauchyTransform.integrableOn_twoPoleKernel`: integrability of
  `twoPoleKernel μ ν k₁ k₂` on any bounded set `G ⊆ ℂ` for `k₁ ≠ k₂` and `0 < μ, ν < 2`.
* `PaperLib.VekuaCauchyTransform.integral_twoPoleKernel_lt_two`: uniform bound in `k₁ ≠ k₂`
  when `μ + ν < 2`.
* `PaperLib.VekuaCauchyTransform.integral_twoPoleKernel_eq_two`: logarithmic bound
  `M₂ + 8 * π * |log ‖k₁ - k₂‖|` when `μ + ν = 2`.
* `PaperLib.VekuaCauchyTransform.integral_twoPoleKernel_gt_two`: scale-covariant bound
  `M₃ * ‖k₁ - k₂‖ ^ (2 - μ - ν)` uniform over all bounded sets `G` and distinct poles `k₁ ≠ k₂`
  when `2 < μ + ν`.
-/

public section

noncomputable section

open _root_.Complex MeasureTheory Metric Set
open scoped ENNReal Real

/-! ### Complex inversion Jacobian and change of variables -/

namespace PaperLib.Complex

private lemma norm_deriv_inv_sq (w : ℂ) :
    ‖deriv (fun z : ℂ ↦ z⁻¹) w‖ ^ 2 = ‖w‖ ^ (-4 : ℝ) := by
  rw [deriv_inv, norm_neg, norm_inv, norm_pow, ← Real.rpow_natCast ‖w‖ 2,
    ← Real.rpow_neg (norm_nonneg w), ← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg w)]
  congr 1
  norm_num

/-- The real Fréchet derivative of complex inversion `z ↦ z⁻¹` at `w ≠ 0` is scalar
multiplication by `-(w ^ 2)⁻¹` viewed as an `ℝ`-linear map. -/
theorem hasFDerivAt_inv_real {w : ℂ} (hw : w ≠ 0) :
    HasFDerivAt (fun z : ℂ ↦ z⁻¹)
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (-(w ^ 2)⁻¹)).restrictScalars ℝ) w :=
  (hasDerivAt_inv hw).hasFDerivAt.restrictScalars ℝ

/-- At `w ≠ 0`, the absolute real Jacobian determinant of complex inversion `z ↦ z⁻¹` equals
`‖w‖ ^ (-4 : ℝ)`. -/
theorem abs_det_fderiv_inv_complex {w : ℂ} (hw : w ≠ 0) :
    |(fderiv ℝ (fun z : ℂ ↦ z⁻¹) w).det| = ‖w‖ ^ (-4 : ℝ) := by
  rw [(hasFDerivAt_inv_real hw).fderiv, ContinuousLinearMap.det_restrictScalars_smulRight_one,
    abs_of_nonneg (sq_nonneg _), ← deriv_inv, norm_deriv_inv_sq]

/-- Lebesgue integral change of variables under complex inversion `z ↦ z⁻¹` on a measurable
subset `s ⊆ {(0 : ℂ)}ᶜ`. -/
theorem lintegral_image_inv_eq {s : Set ℂ} (hs : MeasurableSet s)
    (hs0 : s ⊆ {(0 : ℂ)}ᶜ) (g : ℂ → ℝ≥0∞) :
    ∫⁻ z in Inv.inv '' s, g z = ∫⁻ w in s, ‖w‖ₑ ^ (-4 : ℝ) * g w⁻¹ := by
  have hdiff : ∀ w ∈ s, DifferentiableAt ℂ (fun z : ℂ ↦ z⁻¹) w :=
    fun w hw ↦ differentiableAt_inv (hs0 hw)
  rw [TauCeti.lintegral_image_eq_lintegral_enorm_deriv_sq_mul hdiff hs
    (fun _ _ _ _ h ↦ inv_inj.mp h) g]
  refine setLIntegral_congr_fun hs fun w hw ↦ ?_
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr (hs0 hw)
  rw [← ofReal_norm, ← ofReal_norm, ENNReal.ofReal_rpow_of_pos hwpos,
    ← norm_deriv_inv_sq w, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- `IntegrableOn` equivalence under complex inversion `z ↦ z⁻¹` on a measurable subset
`s ⊆ {(0 : ℂ)}ᶜ`. -/
theorem integrableOn_image_inv_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set ℂ} (hs : MeasurableSet s) (hs0 : s ⊆ {(0 : ℂ)}ᶜ) (g : ℂ → F) :
    IntegrableOn g (Inv.inv '' s) MeasureTheory.volume ↔
      IntegrableOn (fun w ↦ (‖w‖ ^ (-4 : ℝ)) • g w⁻¹) s MeasureTheory.volume := by
  have hdiff : ∀ w ∈ s, DifferentiableAt ℂ (fun z : ℂ ↦ z⁻¹) w :=
    fun w hw ↦ differentiableAt_inv (hs0 hw)
  rw [TauCeti.integrableOn_image_iff_integrableOn_norm_deriv_sq_smul hdiff hs
    (fun _ _ _ _ h ↦ inv_inj.mp h) g]
  refine integrableOn_congr_fun (fun w _ ↦ ?_) hs
  rw [norm_deriv_inv_sq]

/-- Bochner integral change of variables under complex inversion `z ↦ z⁻¹` on a measurable
subset `s ⊆ {(0 : ℂ)}ᶜ`. -/
theorem integral_image_inv_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set ℂ} (hs : MeasurableSet s) (hs0 : s ⊆ {(0 : ℂ)}ᶜ) (g : ℂ → F) :
    ∫ z in Inv.inv '' s, g z = ∫ w in s, (‖w‖ ^ (-4 : ℝ)) • g w⁻¹ := by
  have hdiff : ∀ w ∈ s, DifferentiableAt ℂ (fun z : ℂ ↦ z⁻¹) w :=
    fun w hw ↦ differentiableAt_inv (hs0 hw)
  rw [TauCeti.integral_image_eq_integral_norm_deriv_sq_smul hdiff hs
    (fun _ _ _ _ h ↦ inv_inj.mp h) g]
  refine setIntegral_congr_fun hs fun w _ ↦ ?_
  rw [norm_deriv_inv_sq]

end PaperLib.Complex

/-! ### Vekua's two-pole singular kernel and trichotomy -/

namespace PaperLib.VekuaCauchyTransform


/-- The two-pole Riesz-type singular kernel `z ↦ ‖z - k₁‖ ^ (-μ) * ‖z - k₂‖ ^ (-ν)` on `ℂ`. -/
@[expose] def twoPoleKernel (μ ν : ℝ) (k₁ k₂ z : ℂ) : ℝ :=
  ‖z - k₁‖ ^ (-μ) * ‖z - k₂‖ ^ (-ν)

/-- Defining formula for `PaperLib.VekuaCauchyTransform.twoPoleKernel`. -/
theorem twoPoleKernel_def (μ ν : ℝ) (k₁ k₂ z : ℂ) :
    twoPoleKernel μ ν k₁ k₂ z = ‖z - k₁‖ ^ (-μ) * ‖z - k₂‖ ^ (-ν) :=
  rfl

/-- `PaperLib.VekuaCauchyTransform.twoPoleKernel` takes nonnegative values everywhere. -/
theorem twoPoleKernel_nonneg (μ ν : ℝ) (k₁ k₂ z : ℂ) :
    0 ≤ twoPoleKernel μ ν k₁ k₂ z :=
  mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)

/-- `PaperLib.VekuaCauchyTransform.twoPoleKernel` is measurable in `z`. -/
theorem measurable_twoPoleKernel (μ ν : ℝ) (k₁ k₂ : ℂ) :
    Measurable (twoPoleKernel μ ν k₁ k₂) := by
  rw [show twoPoleKernel μ ν k₁ k₂ = fun z ↦ ‖z - k₁‖ ^ (-μ) * ‖z - k₂‖ ^ (-ν) from
    funext (twoPoleKernel_def μ ν k₁ k₂)]
  fun_prop

/-- Swapping poles and exponents preserves `PaperLib.VekuaCauchyTransform.twoPoleKernel`. -/
theorem twoPoleKernel_comm (μ ν : ℝ) (k₁ k₂ z : ℂ) :
    twoPoleKernel μ ν k₁ k₂ z = twoPoleKernel ν μ k₂ k₁ z :=
  mul_comm _ _

private lemma rpow_neg_le_two_rpow {r α : ℝ} (hr : 1 / 2 ≤ r) (hα : 0 ≤ α) :
    r ^ (-α) ≤ 2 ^ α := by
  refine (Real.rpow_le_rpow_of_nonpos (by norm_num) hr (neg_nonpos.mpr hα)).trans_eq ?_
  rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv]

private lemma twoPoleKernel_zero_neg_one_le {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) (z : ℂ) :
    ‖z‖ ^ (-μ) * ‖z + 1‖ ^ (-ν) ≤
      2 ^ ν * ‖z‖ ^ (-μ) + 2 ^ μ * ‖z + 1‖ ^ (-ν) + 2 ^ (μ + ν) := by
  have h1_nn : 0 ≤ 2 ^ ν * ‖z‖ ^ (-μ) := by positivity
  have h2_nn : 0 ≤ 2 ^ μ * ‖z + 1‖ ^ (-ν) := by positivity
  have h3_nn : 0 ≤ (2 : ℝ) ^ (μ + ν) := by positivity
  have htri : (1 : ℝ) ≤ ‖z + 1‖ + ‖z‖ := by
    simpa using norm_sub_le (z + 1) z
  by_cases hz0 : ‖z‖ < 1 / 2
  · have hbd : ‖z + 1‖ ^ (-ν) ≤ 2 ^ ν := rpow_neg_le_two_rpow (by linarith) hν.le
    have hmul : ‖z‖ ^ (-μ) * ‖z + 1‖ ^ (-ν) ≤ 2 ^ ν * ‖z‖ ^ (-μ) := by
      rw [mul_comm (2 ^ ν)]
      exact mul_le_mul_of_nonneg_left hbd (Real.rpow_nonneg (norm_nonneg z) _)
    linarith
  · by_cases hz1 : ‖z + 1‖ < 1 / 2
    · have hbd : ‖z‖ ^ (-μ) ≤ 2 ^ μ := rpow_neg_le_two_rpow (by linarith) hμ.le
      have hmul : ‖z‖ ^ (-μ) * ‖z + 1‖ ^ (-ν) ≤ 2 ^ μ * ‖z + 1‖ ^ (-ν) :=
        mul_le_mul_of_nonneg_right hbd (Real.rpow_nonneg (norm_nonneg (z + 1)) _)
      linarith
    · have hbd1 : ‖z‖ ^ (-μ) ≤ 2 ^ μ := rpow_neg_le_two_rpow (not_lt.mp hz0) hμ.le
      have hbd2 : ‖z + 1‖ ^ (-ν) ≤ 2 ^ ν := rpow_neg_le_two_rpow (not_lt.mp hz1) hν.le
      have hmul : ‖z‖ ^ (-μ) * ‖z + 1‖ ^ (-ν) ≤ 2 ^ (μ + ν) := by
        calc ‖z‖ ^ (-μ) * ‖z + 1‖ ^ (-ν)
            ≤ 2 ^ μ * 2 ^ ν :=
              mul_le_mul hbd1 hbd2 (Real.rpow_nonneg (norm_nonneg _) _) (by positivity)
          _ = 2 ^ (μ + ν) := (Real.rpow_add zero_lt_two μ ν).symm
      linarith

/-- On `Metric.ball 0 2`, the normalized two-pole kernel `z ↦ ‖z‖ ^ (-μ) * ‖z + 1‖ ^ (-ν)`
is integrable whenever `0 < μ < 2` and `0 < ν < 2`. -/
theorem integrableOn_twoPoleKernel_ball {μ ν : ℝ} (hμ0 : 0 < μ) (hμ2 : μ < 2)
    (hν0 : 0 < ν) (hν2 : ν < 2) :
    IntegrableOn (fun z : ℂ ↦ ‖z‖ ^ (-μ) * ‖z + 1‖ ^ (-ν))
      (Metric.ball 0 2) MeasureTheory.volume := by
  have h1 : IntegrableOn (fun z : ℂ ↦ 2 ^ ν * ‖z‖ ^ (-μ)) (ball 0 2) volume :=
    (TauCeti.integrableOn_norm_rpow_ball (E := ℂ) (mu := volume) (s := -μ)
      (by simp [Complex.finrank_real_complex]; linarith) (R := 2)).const_mul (2 ^ ν)
  have h2 : IntegrableOn (fun z : ℂ ↦ 2 ^ μ * ‖z + 1‖ ^ (-ν)) (ball 0 2) volume := by
    have hsub : ball (0 : ℂ) 2 ⊆ ball (-1 : ℂ) 3 := by
      intro z hz
      rw [mem_ball_zero_iff] at hz
      rw [mem_ball_iff_norm]
      calc ‖z - (-1 : ℂ)‖ = ‖z + 1‖ := by ring_nf
        _ ≤ ‖z‖ + ‖(1 : ℂ)‖ := norm_add_le z 1
        _ < 2 + 1 := by simp [hz]
        _ = 3 := by norm_num
    have hbase : IntegrableOn (fun z : ℂ ↦ ‖(-1 : ℂ) - z‖ ^ (-ν)) (ball (-1 : ℂ) 3) volume :=
      TauCeti.integrableOn_norm_sub_rpow_ball (E := ℂ) (mu := volume) (s := -ν)
        (by simp [Complex.finrank_real_complex]; linarith) (-1 : ℂ) (R := 3)
    refine ((hbase.mono_set hsub).congr_fun (fun z _ ↦ ?_) measurableSet_ball).const_mul (2 ^ μ)
    rw [show (-1 : ℂ) - z = -(z + 1) by ring, norm_neg]
  have h3 : IntegrableOn (fun _ : ℂ ↦ (2 : ℝ) ^ (μ + ν)) (ball 0 2) volume :=
    integrableOn_const measure_ball_lt_top.ne
  refine ((h1.add h2).add h3).mono'
    (by fun_prop : Measurable fun z : ℂ ↦ ‖z‖ ^ (-μ) * ‖z + 1‖ ^ (-ν)).aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    (Real.rpow_nonneg (norm_nonneg _) _))]
  exact twoPoleKernel_zero_neg_one_le hμ0 hν0 z

private def affinePoleMap (k₁ k₂ w : ℂ) : ℂ := k₁ + (k₁ - k₂) * w

private lemma differentiableAt_affinePoleMap (k₁ k₂ w : ℂ) :
    DifferentiableAt ℂ (affinePoleMap k₁ k₂) w :=
  (differentiableAt_fun_id.const_mul (k₁ - k₂)).const_add k₁

private lemma deriv_affinePoleMap (k₁ k₂ w : ℂ) :
    deriv (affinePoleMap k₁ k₂) w = k₁ - k₂ := by
  have h : HasDerivAt (fun x : ℂ ↦ k₁ + (k₁ - k₂) * x) (0 + (k₁ - k₂) * 1) w :=
    (hasDerivAt_const w k₁).add ((hasDerivAt_id w).const_mul (k₁ - k₂))
  change deriv (fun x : ℂ ↦ k₁ + (k₁ - k₂) * x) w = k₁ - k₂
  rw [h.deriv, zero_add, mul_one]

private lemma injective_affinePoleMap {k₁ k₂ : ℂ} (hk : k₁ ≠ k₂) :
    Function.Injective (affinePoleMap k₁ k₂) := by
  intro w₁ w₂ h
  dsimp [affinePoleMap] at h
  exact mul_left_cancel₀ (sub_ne_zero.mpr hk) (add_left_cancel h)

private lemma image_ball_affinePoleMap {k₁ k₂ : ℂ} (hk : k₁ ≠ k₂) (r : ℝ) :
    affinePoleMap k₁ k₂ '' ball 0 r = ball k₁ (r * ‖k₁ - k₂‖) := by
  have hδ : 0 < ‖k₁ - k₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hk)
  ext z
  simp only [mem_image, mem_ball_iff_norm, sub_zero, affinePoleMap]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [add_sub_cancel_left, norm_mul, mul_comm]
    exact mul_lt_mul_of_pos_right hw hδ
  · intro hz
    refine ⟨(z - k₁) / (k₁ - k₂), ?_, ?_⟩
    · rw [norm_div, div_lt_iff₀ hδ]
      exact hz
    · rw [mul_div_cancel₀ _ (sub_ne_zero.mpr hk), add_sub_cancel]

private lemma twoPoleKernel_comp_affinePoleMap (μ ν : ℝ) {k₁ k₂ : ℂ} (hk : k₁ ≠ k₂) (w : ℂ) :
    ‖k₁ - k₂‖ ^ 2 * twoPoleKernel μ ν k₁ k₂ (affinePoleMap k₁ k₂ w) =
      ‖k₁ - k₂‖ ^ (2 - μ - ν) * (‖w‖ ^ (-μ) * ‖w + 1‖ ^ (-ν)) := by
  have hδ : 0 < ‖k₁ - k₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hk)
  have h1 : affinePoleMap k₁ k₂ w - k₁ = (k₁ - k₂) * w := by
    dsimp [affinePoleMap]; ring
  have h2 : affinePoleMap k₁ k₂ w - k₂ = (k₁ - k₂) * (w + 1) := by
    dsimp [affinePoleMap]; ring
  rw [twoPoleKernel_def, h1, h2, norm_mul, norm_mul,
    Real.mul_rpow hδ.le (norm_nonneg w), Real.mul_rpow hδ.le (norm_nonneg (w + 1)),
    ← Real.rpow_two ‖k₁ - k₂‖]
  calc ‖k₁ - k₂‖ ^ (2 : ℝ) * ((‖k₁ - k₂‖ ^ (-μ) * ‖w‖ ^ (-μ)) *
          (‖k₁ - k₂‖ ^ (-ν) * ‖w + 1‖ ^ (-ν)))
      = (‖k₁ - k₂‖ ^ (2 : ℝ) * ‖k₁ - k₂‖ ^ (-μ) * ‖k₁ - k₂‖ ^ (-ν)) *
          (‖w‖ ^ (-μ) * ‖w + 1‖ ^ (-ν)) := by ring
    _ = ‖k₁ - k₂‖ ^ (2 - μ - ν) * (‖w‖ ^ (-μ) * ‖w + 1‖ ^ (-ν)) := by
        rw [← Real.rpow_add hδ, ← Real.rpow_add hδ, show (2 : ℝ) + -μ + -ν = 2 - μ - ν by ring]

private lemma integrableOn_twoPoleKernel_ball_two_mul {μ ν : ℝ} (hμ0 : 0 < μ) (hμ2 : μ < 2)
    (hν0 : 0 < ν) (hν2 : ν < 2) {k₁ k₂ : ℂ} (hk : k₁ ≠ k₂) :
    IntegrableOn (twoPoleKernel μ ν k₁ k₂) (ball k₁ (2 * ‖k₁ - k₂‖)) volume := by
  rw [← image_ball_affinePoleMap hk 2,
    TauCeti.integrableOn_image_iff_integrableOn_norm_deriv_sq_smul
      (fun w _ ↦ differentiableAt_affinePoleMap k₁ k₂ w) measurableSet_ball
      (injective_affinePoleMap hk).injOn]
  simp_rw [deriv_affinePoleMap, smul_eq_mul, twoPoleKernel_comp_affinePoleMap μ ν hk]
  exact (integrableOn_twoPoleKernel_ball hμ0 hμ2 hν0 hν2).const_mul _

private lemma integral_twoPoleKernel_ball_two_mul (μ ν : ℝ) {k₁ k₂ : ℂ} (hk : k₁ ≠ k₂) :
    ∫ z in ball k₁ (2 * ‖k₁ - k₂‖), twoPoleKernel μ ν k₁ k₂ z =
      ‖k₁ - k₂‖ ^ (2 - μ - ν) * ∫ w in ball (0 : ℂ) 2, ‖w‖ ^ (-μ) * ‖w + 1‖ ^ (-ν) := by
  rw [← image_ball_affinePoleMap hk 2,
    TauCeti.integral_image_eq_integral_norm_deriv_sq_smul
      (fun w _ ↦ differentiableAt_affinePoleMap k₁ k₂ w) measurableSet_ball
      (injective_affinePoleMap hk).injOn]
  simp_rw [deriv_affinePoleMap, smul_eq_mul, twoPoleKernel_comp_affinePoleMap μ ν hk]
  exact integral_const_mul _ _

private lemma half_norm_sub_le_of_notMem_ball {k₁ k₂ z : ℂ}
    (hz : z ∉ ball k₁ (2 * ‖k₁ - k₂‖)) :
    (1 / 2 : ℝ) * ‖z - k₁‖ ≤ ‖z - k₂‖ := by
  rw [mem_ball_iff_norm, not_lt] at hz
  have htri : ‖z - k₁‖ ≤ ‖z - k₂‖ + ‖k₁ - k₂‖ := by
    calc ‖z - k₁‖ = ‖(z - k₂) - (k₁ - k₂)‖ := by ring_nf
      _ ≤ ‖z - k₂‖ + ‖k₁ - k₂‖ := norm_sub_le _ _
  linarith

private lemma twoPoleKernel_outer_le {μ ν : ℝ} (hν : 0 < ν) {k₁ k₂ z : ℂ}
    (hk : k₁ ≠ k₂) (hz : z ∉ ball k₁ (2 * ‖k₁ - k₂‖)) :
    twoPoleKernel μ ν k₁ k₂ z ≤ 2 ^ ν * ‖z - k₁‖ ^ (-(μ + ν)) := by
  have hδ : 0 < ‖k₁ - k₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hk)
  have hz1 : 0 < ‖z - k₁‖ := by
    rw [mem_ball_iff_norm, not_lt] at hz
    linarith
  have hz2_ge : (1 / 2 : ℝ) * ‖z - k₁‖ ≤ ‖z - k₂‖ := half_norm_sub_le_of_notMem_ball hz
  have h2_rpow : ‖z - k₂‖ ^ (-ν) ≤ 2 ^ ν * ‖z - k₁‖ ^ (-ν) := by
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) hz2_ge (neg_nonpos.mpr hν.le)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) hz1.le, one_div, Real.inv_rpow zero_le_two,
      Real.rpow_neg zero_le_two, inv_inv]
  rw [twoPoleKernel_def]
  calc ‖z - k₁‖ ^ (-μ) * ‖z - k₂‖ ^ (-ν)
      ≤ ‖z - k₁‖ ^ (-μ) * (2 ^ ν * ‖z - k₁‖ ^ (-ν)) :=
        mul_le_mul_of_nonneg_left h2_rpow (Real.rpow_nonneg hz1.le _)
    _ = 2 ^ ν * (‖z - k₁‖ ^ (-μ) * ‖z - k₁‖ ^ (-ν)) := by ring
    _ = 2 ^ ν * ‖z - k₁‖ ^ (-(μ + ν)) := by
        rw [← Real.rpow_add hz1, show -μ + -ν = -(μ + ν) by ring]

/-- For `0 < μ < 2`, `0 < ν < 2`, and distinct poles `k₁ ≠ k₂`, `twoPoleKernel μ ν k₁ k₂` is
integrable over every bounded subset `G ⊆ ℂ`. -/
theorem integrableOn_twoPoleKernel {μ ν : ℝ} (hμ0 : 0 < μ) (hμ2 : μ < 2)
    (hν0 : 0 < ν) (hν2 : ν < 2) {G : Set ℂ} (hG : Bornology.IsBounded G)
    {k₁ k₂ : ℂ} (hk : k₁ ≠ k₂) :
    IntegrableOn (twoPoleKernel μ ν k₁ k₂) G MeasureTheory.volume := by
  have hδ : 0 < ‖k₁ - k₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hk)
  obtain ⟨R, hGR⟩ := hG.subset_ball k₁
  have hin : IntegrableOn (twoPoleKernel μ ν k₁ k₂) (ball k₁ (2 * ‖k₁ - k₂‖)) volume :=
    integrableOn_twoPoleKernel_ball_two_mul hμ0 hμ2 hν0 hν2 hk
  have hout : IntegrableOn (twoPoleKernel μ ν k₁ k₂)
      (ball k₁ R \ ball k₁ (2 * ‖k₁ - k₂‖)) volume := by
    have hfin : volume (ball k₁ R \ ball k₁ (2 * ‖k₁ - k₂‖)) ≠ ⊤ :=
      ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne
    refine (integrableOn_const (C := (2 * ‖k₁ - k₂‖) ^ (-μ) * ‖k₁ - k₂‖ ^ (-ν)) hfin).mono'
      (measurable_twoPoleKernel μ ν k₁ k₂).aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem (measurableSet_ball.diff measurableSet_ball)] with z hz
    rw [Real.norm_of_nonneg (twoPoleKernel_nonneg μ ν k₁ k₂ z), twoPoleKernel_def]
    have hz1 : 2 * ‖k₁ - k₂‖ ≤ ‖z - k₁‖ :=
      not_lt.mp (by simpa only [mem_ball, dist_eq_norm] using hz.2)
    have hz2 : ‖k₁ - k₂‖ ≤ ‖z - k₂‖ := by
      linarith [half_norm_sub_le_of_notMem_ball hz.2]
    exact mul_le_mul
      (Real.rpow_le_rpow_of_nonpos (by positivity) hz1 (neg_nonpos.mpr hμ0.le))
      (Real.rpow_le_rpow_of_nonpos hδ hz2 (neg_nonpos.mpr hν0.le))
      (Real.rpow_nonneg (norm_nonneg _) _) (by positivity)
  refine (hin.union hout).mono_set fun z hz ↦ ?_
  by_cases h : z ∈ ball k₁ (2 * ‖k₁ - k₂‖)
  · exact Or.inl h
  · exact Or.inr ⟨hGR hz, h⟩

private lemma twoPoleKernel_le_add_rpow {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) (k₁ k₂ z : ℂ) :
    twoPoleKernel μ ν k₁ k₂ z ≤ ‖z - k₁‖ ^ (-(μ + ν)) + ‖z - k₂‖ ^ (-(μ + ν)) := by
  rw [twoPoleKernel_def]
  rcases eq_or_ne z k₁ with rfl | hz1
  · rw [sub_self, norm_zero, Real.zero_rpow (neg_ne_zero.mpr hμ.ne'), zero_mul]
    positivity
  rcases eq_or_ne z k₂ with rfl | hz2
  · rw [sub_self, norm_zero, Real.zero_rpow (neg_ne_zero.mpr hν.ne'), mul_zero]
    positivity
  have hn1 : 0 < ‖z - k₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz1)
  have hn2 : 0 < ‖z - k₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz2)
  rcases le_total ‖z - k₁‖ ‖z - k₂‖ with hle | hle
  · have hrp : ‖z - k₂‖ ^ (-ν) ≤ ‖z - k₁‖ ^ (-ν) :=
      Real.rpow_le_rpow_of_nonpos hn1 hle (neg_nonpos.mpr hν.le)
    have hmul : ‖z - k₁‖ ^ (-μ) * ‖z - k₂‖ ^ (-ν) ≤ ‖z - k₁‖ ^ (-(μ + ν)) := by
      calc ‖z - k₁‖ ^ (-μ) * ‖z - k₂‖ ^ (-ν)
          ≤ ‖z - k₁‖ ^ (-μ) * ‖z - k₁‖ ^ (-ν) :=
            mul_le_mul_of_nonneg_left hrp (Real.rpow_nonneg hn1.le _)
        _ = ‖z - k₁‖ ^ (-(μ + ν)) := by
            rw [← Real.rpow_add hn1, show -μ + -ν = -(μ + ν) by ring]
    linarith [Real.rpow_nonneg (norm_nonneg (z - k₂)) (-(μ + ν))]
  · have hrp : ‖z - k₁‖ ^ (-μ) ≤ ‖z - k₂‖ ^ (-μ) :=
      Real.rpow_le_rpow_of_nonpos hn2 hle (neg_nonpos.mpr hμ.le)
    have hmul : ‖z - k₁‖ ^ (-μ) * ‖z - k₂‖ ^ (-ν) ≤ ‖z - k₂‖ ^ (-(μ + ν)) := by
      calc ‖z - k₁‖ ^ (-μ) * ‖z - k₂‖ ^ (-ν)
          ≤ ‖z - k₂‖ ^ (-μ) * ‖z - k₂‖ ^ (-ν) :=
            mul_le_mul_of_nonneg_right hrp (Real.rpow_nonneg hn2.le _)
        _ = ‖z - k₂‖ ^ (-(μ + ν)) := by
            rw [← Real.rpow_add hn2, show -μ + -ν = -(μ + ν) by ring]
    linarith [Real.rpow_nonneg (norm_nonneg (z - k₁)) (-(μ + ν))]

private lemma single_pole_integral_le (s : ℝ) (hs0 : s < 0) (hs2 : -2 < s) {R : ℝ}
    (hR : 1 ≤ R) (k : ℂ) :
    IntegrableOn (fun z : ℂ ↦ ‖z - k‖ ^ s) (closedBall 0 R) volume ∧
      ∫ z in closedBall (0 : ℂ) R, ‖z - k‖ ^ s ≤
        max (2 * Real.pi * ((3 * R + 1) ^ (2 + s) / (2 + s))) (Real.pi * R ^ 2) := by
  by_cases hk : ‖k‖ ≤ 2 * R
  · have hsub : closedBall (0 : ℂ) R ⊆ ball k (3 * R + 1) := by
      intro z hz
      rw [mem_closedBall_zero_iff] at hz
      rw [mem_ball_iff_norm]
      calc ‖z - k‖ ≤ ‖z‖ + ‖k‖ := norm_sub_le z k
        _ ≤ R + 2 * R := add_le_add hz hk
        _ < 3 * R + 1 := by linarith
    have hint_ball : IntegrableOn (fun z : ℂ ↦ ‖z - k‖ ^ s) (ball k (3 * R + 1)) volume := by
      have h := TauCeti.integrableOn_norm_sub_rpow_ball (E := ℂ) (mu := volume) (s := s)
        (by simp [Complex.finrank_real_complex]; linarith) k (R := 3 * R + 1)
      exact h.congr_fun (fun z _ ↦ by rw [norm_sub_rev]) measurableSet_ball
    refine ⟨hint_ball.mono_set hsub, ?_⟩
    have hval : ∫ z in ball k (3 * R + 1), ‖z - k‖ ^ s =
        2 * Real.pi * ((3 * R + 1) ^ (2 + s) / (2 + s)) := by
      have h := TauCeti.integral_norm_sub_rpow_ball (E := ℂ) (mu := volume) (s := s)
        (by simp [Complex.finrank_real_complex]; linarith) (by positivity : 0 ≤ 3 * R + 1) k
      rw [Complex.finrank_real_complex, measureReal_def, Complex.volume_ball] at h
      have heq : ∫ z in ball k (3 * R + 1), ‖z - k‖ ^ s =
          ∫ z in ball k (3 * R + 1), ‖k - z‖ ^ s :=
        setIntegral_congr_fun measurableSet_ball fun z _ ↦ by rw [norm_sub_rev]
      rw [heq]
      simpa using h
    calc ∫ z in closedBall (0 : ℂ) R, ‖z - k‖ ^ s
        ≤ ∫ z in ball k (3 * R + 1), ‖z - k‖ ^ s :=
          setIntegral_mono_set hint_ball
            (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hsub.eventuallySubset
      _ = 2 * Real.pi * ((3 * R + 1) ^ (2 + s) / (2 + s)) := hval
      _ ≤ max (2 * Real.pi * ((3 * R + 1) ^ (2 + s) / (2 + s))) (Real.pi * R ^ 2) :=
          le_max_left _ _
  · have hk_gt : 2 * R < ‖k‖ := not_le.mp hk
    have hpt : ∀ z ∈ closedBall (0 : ℂ) R, ‖z - k‖ ^ s ≤ 1 := by
      intro z hz
      rw [mem_closedBall_zero_iff] at hz
      have hge : 1 ≤ ‖z - k‖ := by
        have htri : ‖k‖ ≤ ‖z - k‖ + ‖z‖ := by
          calc ‖k‖ = ‖z - (z - k)‖ := by ring_nf
            _ ≤ ‖z‖ + ‖z - k‖ := norm_sub_le _ _
            _ = ‖z - k‖ + ‖z‖ := add_comm _ _
        linarith
      exact (Real.rpow_le_rpow_of_nonpos zero_lt_one hge hs0.le).trans_eq (Real.one_rpow s)
    have hint : IntegrableOn (fun z : ℂ ↦ ‖z - k‖ ^ s) (closedBall (0 : ℂ) R) volume := by
      refine (integrableOn_const (C := (1 : ℝ)) measure_closedBall_lt_top.ne).mono'
        (by fun_prop : Measurable fun z : ℂ ↦ ‖z - k‖ ^ s).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact hpt z hz
    refine ⟨hint, ?_⟩
    have hconst : ∫ _ in closedBall (0 : ℂ) R, (1 : ℝ) = Real.pi * R ^ 2 := by
      rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Complex.volume_closedBall]
      simp [ENNReal.toReal_ofReal (by positivity : 0 ≤ R), mul_comm]
    calc ∫ z in closedBall (0 : ℂ) R, ‖z - k‖ ^ s
        ≤ ∫ _ in closedBall (0 : ℂ) R, (1 : ℝ) :=
          setIntegral_mono_on hint (integrableOn_const measure_closedBall_lt_top.ne)
            measurableSet_closedBall hpt
      _ = Real.pi * R ^ 2 := hconst
      _ ≤ max (2 * Real.pi * ((3 * R + 1) ^ (2 + s) / (2 + s))) (Real.pi * R ^ 2) :=
          le_max_right _ _

/-- **Subcritical two-pole bound (`μ + ν < 2`)**: for every bounded set `G ⊆ ℂ`, the integral of
`twoPoleKernel μ ν k₁ k₂` over `G` is bounded uniformly in `k₁ ≠ k₂`. -/
theorem integral_twoPoleKernel_lt_two {μ ν : ℝ} (hμ0 : 0 < μ) (hμ2 : μ < 2)
    (hν0 : 0 < ν) (hν2 : ν < 2) (hμν : μ + ν < 2) {G : Set ℂ}
    (hG : Bornology.IsBounded G) :
    ∃ M₁ > 0, ∀ k₁ k₂ : ℂ, k₁ ≠ k₂ → ∫ z in G, twoPoleKernel μ ν k₁ k₂ z ≤ M₁ := by
  obtain ⟨R₀, hGR₀⟩ := hG.subset_closedBall 0
  set R : ℝ := max R₀ 1
  have hR1 : 1 ≤ R := le_max_right R₀ 1
  have hGR : G ⊆ closedBall (0 : ℂ) R :=
    hGR₀.trans (closedBall_subset_closedBall (le_max_left R₀ 1))
  set C : ℝ :=
    max (2 * Real.pi * ((3 * R + 1) ^ (2 - μ - ν) / (2 - μ - ν))) (Real.pi * R ^ 2)
  refine ⟨2 * C, ?_, fun k₁ k₂ hk ↦ ?_⟩
  · have hpiR : 0 < Real.pi * R ^ 2 := mul_pos Real.pi_pos (sq_pos_of_pos (by linarith))
    exact mul_pos two_pos (hpiR.trans_le (le_max_right _ _))
  · obtain ⟨hi₁, hle₁⟩ := single_pole_integral_le (-(μ + ν)) (by linarith) (by linarith) hR1 k₁
    obtain ⟨hi₂, hle₂⟩ := single_pole_integral_le (-(μ + ν)) (by linarith) (by linarith) hR1 k₂
    have hint_ker : IntegrableOn (twoPoleKernel μ ν k₁ k₂) (closedBall (0 : ℂ) R) volume :=
      integrableOn_twoPoleKernel hμ0 hμ2 hν0 hν2 isBounded_closedBall hk
    have hG_le : ∫ z in G, twoPoleKernel μ ν k₁ k₂ z ≤
        ∫ z in closedBall (0 : ℂ) R, twoPoleKernel μ ν k₁ k₂ z :=
      setIntegral_mono_set hint_ker
        (ae_of_all _ fun z ↦ twoPoleKernel_nonneg μ ν k₁ k₂ z) hGR.eventuallySubset
    have hsum_le : ∫ z in closedBall (0 : ℂ) R, twoPoleKernel μ ν k₁ k₂ z ≤
        ∫ z in closedBall (0 : ℂ) R, (‖z - k₁‖ ^ (-(μ + ν)) + ‖z - k₂‖ ^ (-(μ + ν))) :=
      setIntegral_mono_on hint_ker (hi₁.add hi₂) measurableSet_closedBall
        fun z _ ↦ twoPoleKernel_le_add_rpow hμ0 hν0 k₁ k₂ z
    have hsplit : (∫ z in closedBall (0 : ℂ) R,
          (‖z - k₁‖ ^ (-(μ + ν)) + ‖z - k₂‖ ^ (-(μ + ν)))) =
        (∫ z in closedBall (0 : ℂ) R, ‖z - k₁‖ ^ (-(μ + ν))) +
          (∫ z in closedBall (0 : ℂ) R, ‖z - k₂‖ ^ (-(μ + ν))) :=
      integral_add hi₁ hi₂
    have hC_eq : 2 + -(μ + ν) = 2 - μ - ν := by ring
    rw [hC_eq] at hle₁ hle₂
    linarith

private lemma integral_annulus_norm_rpow_neg_two {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₁R₂ : R₁ ≤ R₂) :
    ∫ z in ball (0 : ℂ) R₂ \ ball (0 : ℂ) R₁, ‖z‖ ^ (-2 : ℝ) =
      2 * Real.pi * (Real.log R₂ - Real.log R₁) := by
  rcases eq_or_lt_of_le hR₁R₂ with rfl | hlt
  · simp
  let f : ℝ → ℝ := fun r ↦ if R₁ ≤ r ∧ r < R₂ then r ^ (-2 : ℝ) else 0
  have hind : (ball (0 : ℂ) R₂ \ ball (0 : ℂ) R₁).indicator (fun z ↦ ‖z‖ ^ (-2 : ℝ)) =
      fun z ↦ f ‖z‖ := by
    ext z
    simp only [indicator, mem_sdiff, mem_ball_zero_iff, not_lt, f, and_comm]
  have hconv : ∫ z in ball (0 : ℂ) R₂ \ ball (0 : ℂ) R₁, ‖z‖ ^ (-2 : ℝ) = ∫ z : ℂ, f ‖z‖ := by
    rw [← integral_indicator (measurableSet_ball.diff measurableSet_ball), hind]
  have hradial : ∫ z : ℂ, f ‖z‖ =
      2 • (volume : Measure ℂ).real (ball 0 1) • ∫ r in Ioi (0 : ℝ), r ^ (2 - 1) • f r := by
    simpa [Complex.finrank_real_complex] using
      MeasureTheory.integral_fun_norm_addHaar (volume : Measure ℂ) f
  have hcoeff : (2 • (volume : Measure ℂ).real (ball 0 1) : ℝ) = 2 * Real.pi := by
    rw [measureReal_def, Complex.volume_ball]
    simp
  have heq : EqOn (fun r : ℝ ↦ r ^ (2 - 1) • f r)
      ((Ico R₁ R₂).indicator fun r ↦ r⁻¹) (Ioi 0) := by
    intro r hr
    simp only [mem_Ioi] at hr
    simp only [f, smul_eq_mul, indicator, mem_Ico, Nat.add_one_sub_one, pow_one]
    split_ifs with h
    · nth_rw 1 [← Real.rpow_one r]
      rw [← Real.rpow_add hr]
      norm_num
      rw [Real.rpow_neg_one]
    · simp
  have hsub_ioi : Ico R₁ R₂ ⊆ Ioi 0 := fun _ hx ↦ hR₁.trans_le hx.1
  have hrad_int : ∫ r in Ioi (0 : ℝ), r ^ (2 - 1) • f r = Real.log R₂ - Real.log R₁ := by
    rw [setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator measurableSet_Ico,
      inter_eq_right.mpr hsub_ioi, integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hR₁R₂, integral_inv_of_pos hR₁ (hR₁.trans hlt),
      Real.log_div (hR₁.trans hlt).ne' hR₁.ne']
  rw [hconv, hradial, ← smul_eq_mul, ← smul_assoc, hcoeff, hrad_int, smul_eq_mul]

private lemma integral_twoPoleKernel_inter_ball_le {μ ν : ℝ} (hμ0 : 0 < μ) (hμ2 : μ < 2)
    (hν0 : 0 < ν) (hν2 : ν < 2) (S : Set ℂ) {k₁ k₂ : ℂ} (hk : k₁ ≠ k₂) :
    ∫ z in S ∩ ball k₁ (2 * ‖k₁ - k₂‖), twoPoleKernel μ ν k₁ k₂ z ≤
      ‖k₁ - k₂‖ ^ (2 - μ - ν) * ∫ w in ball (0 : ℂ) 2, ‖w‖ ^ (-μ) * ‖w + 1‖ ^ (-ν) := by
  have hint_ball : IntegrableOn (twoPoleKernel μ ν k₁ k₂) (ball k₁ (2 * ‖k₁ - k₂‖)) volume :=
    integrableOn_twoPoleKernel_ball_two_mul hμ0 hμ2 hν0 hν2 hk
  calc ∫ z in S ∩ ball k₁ (2 * ‖k₁ - k₂‖), twoPoleKernel μ ν k₁ k₂ z
      ≤ ∫ z in ball k₁ (2 * ‖k₁ - k₂‖), twoPoleKernel μ ν k₁ k₂ z :=
        setIntegral_mono_set hint_ball
          (ae_of_all _ fun z ↦ twoPoleKernel_nonneg μ ν k₁ k₂ z)
          inter_subset_right.eventuallySubset
    _ = ‖k₁ - k₂‖ ^ (2 - μ - ν) * ∫ w in ball (0 : ℂ) 2, ‖w‖ ^ (-μ) * ‖w + 1‖ ^ (-ν) :=
        integral_twoPoleKernel_ball_two_mul μ ν hk

private lemma integral_twoPoleKernel_eq_two_outer {μ ν R : ℝ} (hμ0 : 0 < μ) (hμ2 : μ < 2)
    (hν0 : 0 < ν) (hν2 : ν < 2) (hμν : μ + ν = 2) (hR1 : 1 ≤ R)
    {k₁ k₂ : ℂ} (hk : k₁ ≠ k₂) :
    ∫ z in closedBall (0 : ℂ) R \ ball k₁ (2 * ‖k₁ - k₂‖), twoPoleKernel μ ν k₁ k₂ z ≤
      max (2 ^ ν * (Real.pi * R ^ 2)) (8 * Real.pi * Real.log (3 * R + 1)) +
        8 * Real.pi * |Real.log ‖k₁ - k₂‖| := by
  set δ : ℝ := ‖k₁ - k₂‖
  have hδ : 0 < δ := norm_pos_iff.mpr (sub_ne_zero.mpr hk)
  set β : ℝ := 2 * δ
  have hβ : 0 < β := mul_pos two_pos hδ
  have hint_R : IntegrableOn (twoPoleKernel μ ν k₁ k₂) (closedBall (0 : ℂ) R) volume :=
    integrableOn_twoPoleKernel hμ0 hμ2 hν0 hν2 isBounded_closedBall hk
  have hlog_nn : 0 ≤ 8 * Real.pi * |Real.log δ| := by positivity
  by_cases hk1 : 2 * R < ‖k₁‖
  · have hpt : ∀ z ∈ closedBall (0 : ℂ) R \ ball k₁ β,
        twoPoleKernel μ ν k₁ k₂ z ≤ 2 ^ ν := by
      intro z hz
      have hzR : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp hz.1
      have hge : 1 ≤ ‖z - k₁‖ := by
        have htri : ‖k₁‖ ≤ ‖z - k₁‖ + ‖z‖ := by
          calc ‖k₁‖ = ‖z - (z - k₁)‖ := by ring_nf
            _ ≤ ‖z‖ + ‖z - k₁‖ := norm_sub_le _ _
            _ = ‖z - k₁‖ + ‖z‖ := add_comm _ _
        linarith
      have houter := twoPoleKernel_outer_le (μ := μ) hν0 hk hz.2
      rw [show -(μ + ν) = (-2 : ℝ) by linarith] at houter
      have hrp : ‖z - k₁‖ ^ (-2 : ℝ) ≤ 1 :=
        (Real.rpow_le_rpow_of_nonpos zero_lt_one hge (by norm_num)).trans_eq
          (Real.one_rpow (-2 : ℝ))
      nlinarith [show (0 : ℝ) ≤ 2 ^ ν by positivity]
    have hconst : ∫ _ in closedBall (0 : ℂ) R, (2 ^ ν : ℝ) = 2 ^ ν * (Real.pi * R ^ 2) := by
      rw [setIntegral_const, smul_eq_mul, mul_comm, measureReal_def, Complex.volume_closedBall]
      simp [ENNReal.toReal_ofReal (by positivity : 0 ≤ R), mul_comm]
    have h1 : ∫ z in closedBall (0 : ℂ) R \ ball k₁ β, twoPoleKernel μ ν k₁ k₂ z ≤
        2 ^ ν * (Real.pi * R ^ 2) := by
      calc ∫ z in closedBall (0 : ℂ) R \ ball k₁ β, twoPoleKernel μ ν k₁ k₂ z
          ≤ ∫ _ in closedBall (0 : ℂ) R \ ball k₁ β, (2 ^ ν : ℝ) :=
            setIntegral_mono_on (hint_R.mono_set sdiff_subset)
              (integrableOn_const
                ((measure_mono sdiff_subset).trans_lt measure_closedBall_lt_top).ne)
              (measurableSet_closedBall.diff measurableSet_ball) hpt
        _ ≤ ∫ _ in closedBall (0 : ℂ) R, (2 ^ ν : ℝ) :=
            setIntegral_mono_set (integrableOn_const measure_closedBall_lt_top.ne)
              (ae_of_all _ fun _ ↦ by positivity) sdiff_subset.eventuallySubset
        _ = 2 ^ ν * (Real.pi * R ^ 2) := hconst
    exact h1.trans (le_add_of_le_of_nonneg (le_max_left _ _) hlog_nn)
  · have hk1_le : ‖k₁‖ ≤ 2 * R := not_lt.mp hk1
    have hsub : closedBall (0 : ℂ) R \ ball k₁ β ⊆ ball k₁ (3 * R + 1) \ ball k₁ β := by
      intro z hz
      refine ⟨?_, hz.2⟩
      rw [mem_ball_iff_norm]
      have hzR : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp hz.1
      calc ‖z - k₁‖ ≤ ‖z‖ + ‖k₁‖ := norm_sub_le z k₁
        _ ≤ R + 2 * R := add_le_add hzR hk1_le
        _ < 3 * R + 1 := by linarith
    by_cases hβR : 3 * R + 1 ≤ β
    · have hempty : closedBall (0 : ℂ) R \ ball k₁ β = ∅ := by
        ext z
        simp only [mem_empty_iff_false, iff_false]
        intro hz
        have h1 := hsub hz
        rw [mem_sdiff, mem_ball_iff_norm, mem_ball_iff_norm] at h1
        linarith
      rw [hempty, setIntegral_empty]
      exact add_nonneg (le_max_of_le_left (by positivity)) hlog_nn
    · have hβ_lt : β < 3 * R + 1 := not_le.mp hβR
      have hpres := measurePreserving_add_right (volume : Measure ℂ) k₁
      have hemb := (MeasurableEquiv.addRight k₁ : ℂ ≃ᵐ ℂ).measurableEmbedding
      have hpre : (fun w : ℂ ↦ w + k₁) ⁻¹' (ball k₁ (3 * R + 1) \ ball k₁ β) =
          ball (0 : ℂ) (3 * R + 1) \ ball (0 : ℂ) β := by
        ext w
        simp only [mem_preimage, mem_sdiff, mem_ball_iff_norm, add_sub_cancel_right, sub_zero]
      have hint_ann : IntegrableOn (fun z : ℂ ↦ 2 ^ ν * ‖z - k₁‖ ^ (-2 : ℝ))
          (ball k₁ (3 * R + 1) \ ball k₁ β) volume := by
        have hfin : volume (ball k₁ (3 * R + 1) \ ball k₁ β) ≠ ⊤ :=
          ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne
        refine (integrableOn_const (C := 2 ^ ν * β ^ (-2 : ℝ)) hfin).mono'
          (by fun_prop : Measurable fun z : ℂ ↦
            2 ^ ν * ‖z - k₁‖ ^ (-2 : ℝ)).aestronglyMeasurable.restrict ?_
        filter_upwards [ae_restrict_mem (measurableSet_ball.diff measurableSet_ball)] with z hz
        have hzβ : β ≤ ‖z - k₁‖ :=
          not_lt.mp (by simpa only [mem_ball, dist_eq_norm] using hz.2)
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hβ hzβ (by norm_num)) (by positivity)
      have hval_ann : ∫ z in ball k₁ (3 * R + 1) \ ball k₁ β,
          2 ^ ν * ‖z - k₁‖ ^ (-2 : ℝ) =
          2 ^ ν * (2 * Real.pi * (Real.log (3 * R + 1) - Real.log β)) := by
        rw [integral_const_mul, ← hpres.setIntegral_preimage_emb hemb, hpre]
        simp_rw [add_sub_cancel_right]
        rw [integral_annulus_norm_rpow_neg_two hβ hβ_lt.le]
      have hlog_bound : 2 ^ ν * (2 * Real.pi * (Real.log (3 * R + 1) - Real.log β)) ≤
          8 * Real.pi * Real.log (3 * R + 1) + 8 * Real.pi * |Real.log δ| := by
        have hdiff_nn : 0 ≤ Real.log (3 * R + 1) - Real.log β :=
          sub_nonneg.mpr (Real.log_le_log hβ hβ_lt.le)
        have h2ν : (2 : ℝ) ^ ν ≤ 4 := by
          calc (2 : ℝ) ^ ν ≤ 2 ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two hν2.le
            _ = 4 := by norm_num
        have hlog_β : Real.log β = Real.log 2 + Real.log δ :=
          Real.log_mul two_ne_zero hδ.ne'
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
        have hneg_log : -Real.log δ ≤ |Real.log δ| := neg_le_abs (Real.log δ)
        have h1 : 2 ^ ν * (2 * Real.pi * (Real.log (3 * R + 1) - Real.log β)) ≤
            4 * (2 * Real.pi * (Real.log (3 * R + 1) - Real.log β)) :=
          mul_le_mul_of_nonneg_right h2ν (by positivity)
        have h2 : Real.log (3 * R + 1) - Real.log β ≤
            Real.log (3 * R + 1) + |Real.log δ| := by
          linarith
        calc 2 ^ ν * (2 * Real.pi * (Real.log (3 * R + 1) - Real.log β))
            ≤ 4 * (2 * Real.pi * (Real.log (3 * R + 1) - Real.log β)) := h1
          _ ≤ 4 * (2 * Real.pi * (Real.log (3 * R + 1) + |Real.log δ|)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)
          _ = 8 * Real.pi * Real.log (3 * R + 1) + 8 * Real.pi * |Real.log δ| := by ring
      have hout_sub : ∫ z in closedBall (0 : ℂ) R \ ball k₁ β, twoPoleKernel μ ν k₁ k₂ z ≤
          ∫ z in ball k₁ (3 * R + 1) \ ball k₁ β, 2 ^ ν * ‖z - k₁‖ ^ (-2 : ℝ) := by
        calc ∫ z in closedBall (0 : ℂ) R \ ball k₁ β, twoPoleKernel μ ν k₁ k₂ z
            ≤ ∫ z in closedBall (0 : ℂ) R \ ball k₁ β, 2 ^ ν * ‖z - k₁‖ ^ (-2 : ℝ) :=
              setIntegral_mono_on (hint_R.mono_set sdiff_subset) (hint_ann.mono_set hsub)
                (measurableSet_closedBall.diff measurableSet_ball) fun z hz ↦ by
                  have ho := twoPoleKernel_outer_le (μ := μ) hν0 hk hz.2
                  rwa [show -(μ + ν) = (-2 : ℝ) by linarith] at ho
          _ ≤ ∫ z in ball k₁ (3 * R + 1) \ ball k₁ β, 2 ^ ν * ‖z - k₁‖ ^ (-2 : ℝ) :=
              setIntegral_mono_set hint_ann
                (ae_of_all _ fun _ ↦ by positivity) hsub.eventuallySubset
      have hfin_bound : ∫ z in closedBall (0 : ℂ) R \ ball k₁ β,
          twoPoleKernel μ ν k₁ k₂ z ≤
          8 * Real.pi * Real.log (3 * R + 1) + 8 * Real.pi * |Real.log δ| :=
        hout_sub.trans (hval_ann.le.trans hlog_bound)
      linarith [le_max_right (2 ^ ν * (Real.pi * R ^ 2))
        (8 * Real.pi * Real.log (3 * R + 1))]

/-- **Critical two-pole bound (`μ + ν = 2`)**: for every bounded set `G ⊆ ℂ`, the integral of
`twoPoleKernel μ ν k₁ k₂` over `G` grows at most logarithmically as `‖k₁ - k₂‖ → 0` or `∞`. -/
theorem integral_twoPoleKernel_eq_two {μ ν : ℝ} (hμ0 : 0 < μ) (hμ2 : μ < 2)
    (hν0 : 0 < ν) (hν2 : ν < 2) (hμν : μ + ν = 2) {G : Set ℂ}
    (hG : Bornology.IsBounded G) :
    ∃ M₂ > 0, ∀ k₁ k₂ : ℂ, k₁ ≠ k₂ →
      ∫ z in G, twoPoleKernel μ ν k₁ k₂ z ≤ M₂ + 8 * Real.pi * |Real.log ‖k₁ - k₂‖| := by
  obtain ⟨R₀, hGR₀⟩ := hG.subset_closedBall 0
  set R : ℝ := max R₀ 1
  have hR1 : 1 ≤ R := le_max_right R₀ 1
  have hGR : G ⊆ closedBall (0 : ℂ) R :=
    hGR₀.trans (closedBall_subset_closedBall (le_max_left R₀ 1))
  let M₀ : ℝ := ∫ w in ball (0 : ℂ) 2, ‖w‖ ^ (-μ) * ‖w + 1‖ ^ (-ν)
  have hM₀_nn : 0 ≤ M₀ := setIntegral_nonneg measurableSet_ball fun w _ ↦
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)
  set M₂ : ℝ := M₀ + max (2 ^ ν * (Real.pi * R ^ 2)) (8 * Real.pi * Real.log (3 * R + 1)) + 1
  refine ⟨M₂, ?_, fun k₁ k₂ hk ↦ ?_⟩
  · have hmax_nn : 0 ≤ max (2 ^ ν * (Real.pi * R ^ 2)) (8 * Real.pi * Real.log (3 * R + 1)) :=
      le_max_of_le_left (by positivity)
    linarith
  · set β : ℝ := 2 * ‖k₁ - k₂‖
    have hint_R : IntegrableOn (twoPoleKernel μ ν k₁ k₂) (closedBall (0 : ℂ) R) volume :=
      integrableOn_twoPoleKernel hμ0 hμ2 hν0 hν2 isBounded_closedBall hk
    have hG_le : ∫ z in G, twoPoleKernel μ ν k₁ k₂ z ≤
        ∫ z in closedBall (0 : ℂ) R, twoPoleKernel μ ν k₁ k₂ z :=
      setIntegral_mono_set hint_R
        (ae_of_all _ fun z ↦ twoPoleKernel_nonneg μ ν k₁ k₂ z) hGR.eventuallySubset
    have hpart : (∫ z in closedBall (0 : ℂ) R, twoPoleKernel μ ν k₁ k₂ z) =
        (∫ z in closedBall (0 : ℂ) R ∩ ball k₁ β, twoPoleKernel μ ν k₁ k₂ z) +
          (∫ z in closedBall (0 : ℂ) R \ ball k₁ β, twoPoleKernel μ ν k₁ k₂ z) := by
      nth_rw 1 [← inter_union_sdiff (closedBall (0 : ℂ) R) (ball k₁ β)]
      exact setIntegral_union (disjoint_sdiff_self_right.mono_left inter_subset_right)
        (measurableSet_closedBall.diff measurableSet_ball)
        (hint_R.mono_set inter_subset_left) (hint_R.mono_set sdiff_subset)
    have hin_le : ∫ z in closedBall (0 : ℂ) R ∩ ball k₁ β, twoPoleKernel μ ν k₁ k₂ z ≤ M₀ := by
      have h := integral_twoPoleKernel_inter_ball_le hμ0 hμ2 hν0 hν2 (closedBall (0 : ℂ) R) hk
      rwa [show (2 : ℝ) - μ - ν = 0 by linarith, Real.rpow_zero, one_mul] at h
    have hout_le := integral_twoPoleKernel_eq_two_outer hμ0 hμ2 hν0 hν2 hμν hR1 hk
    linarith

private lemma integral_compl_ball_norm_rpow {β s : ℝ} (hβ : 0 < β) (hs : s < -2) :
    ∫ z in (ball (0 : ℂ) β)ᶜ, ‖z‖ ^ s = 2 * Real.pi * (β ^ (2 + s) / (-(2 + s))) := by
  have hae : (closedBall (0 : ℂ) β)ᶜ =ᵐ[volume] (ball (0 : ℂ) β)ᶜ :=
    ((volume : Measure ℂ).addHaar_closedBall_ae_eq_ball (0 : ℂ) β).compl
  rw [← Measure.restrict_congr_set hae]
  let U : Set ℂ := ball (0 : ℂ) β⁻¹ \ {0}
  have hU_meas : MeasurableSet U := measurableSet_ball.diff (measurableSet_singleton 0)
  have hU_sub : U ⊆ {(0 : ℂ)}ᶜ := fun _ hz ↦ hz.2
  have himg : Inv.inv '' U = (closedBall (0 : ℂ) β)ᶜ := by
    ext z
    simp only [mem_image, U, mem_sdiff, mem_ball_zero_iff, mem_singleton_iff,
      mem_compl_iff, mem_closedBall_zero_iff, not_le]
    constructor
    · rintro ⟨w, ⟨hw1, hw0⟩, rfl⟩
      rw [norm_inv]
      exact (lt_inv_comm₀ hβ (norm_pos_iff.mpr hw0)).2 hw1
    · intro hz
      have hz0 : z ≠ 0 := norm_pos_iff.mp (hβ.trans hz)
      refine ⟨z⁻¹, ⟨?_, inv_ne_zero hz0⟩, inv_inv z⟩
      rw [norm_inv]
      exact inv_strictAnti₀ hβ hz
  rw [← himg, PaperLib.Complex.integral_image_inv_eq hU_meas hU_sub (fun z : ℂ ↦ ‖z‖ ^ s)]
  simp_rw [smul_eq_mul]
  have hcongr : ∫ w in U, ‖w‖ ^ (-4 : ℝ) * ‖w⁻¹‖ ^ s =
      ∫ w in U, ‖w‖ ^ (-4 - s) := by
    refine setIntegral_congr_fun hU_meas fun w hw ↦ ?_
    have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw.2
    rw [norm_inv, Real.inv_rpow hwpos.le, ← Real.rpow_neg hwpos.le,
      ← Real.rpow_add hwpos, show (-4 : ℝ) + -s = -4 - s by ring]
  have haeU : (U : Set ℂ) =ᵐ[volume] ball (0 : ℂ) β⁻¹ := by
    rw [ae_eq_set]
    refine ⟨by simp [U], measure_mono_null (fun x hx ↦ ?_) (measure_singleton (0 : ℂ))⟩
    by_contra hx0
    exact hx.2 ⟨hx.1, hx0⟩
  rw [hcongr, Measure.restrict_congr_set haeU,
    TauCeti.integral_norm_rpow_ball (E := ℂ) (mu := volume) (s := -4 - s)
      (by simp [Complex.finrank_real_complex]; linarith) (inv_pos.mpr hβ).le,
    Complex.finrank_real_complex, measureReal_def, Complex.volume_ball]
  simp only [Nat.cast_ofNat, ENNReal.ofReal_one, one_pow, one_mul, ENNReal.coe_toReal]
  have hpi : (↑NNReal.pi : ℝ) = Real.pi := rfl
  have hexp : (2 : ℝ) + (-4 - s) = -(2 + s) := by ring
  have hpow : (β⁻¹) ^ (-(2 + s)) = β ^ (2 + s) := by
    rw [Real.inv_rpow hβ.le, Real.rpow_neg hβ.le, inv_inv]
  rw [hpi, hexp, hpow]

/-- **Supercritical two-pole bound (`2 < μ + ν`)**: there exists a constant `M₃ > 0` depending
only on `μ` and `ν` (independent of `G`, `k₁`, and `k₂`) such that for every bounded set `G ⊆ ℂ`
and all `k₁ ≠ k₂`, `∫ z in G, twoPoleKernel μ ν k₁ k₂ z ≤ M₃ * ‖k₁ - k₂‖ ^ (2 - μ - ν)`. -/
theorem integral_twoPoleKernel_gt_two {μ ν : ℝ} (hμ0 : 0 < μ) (hμ2 : μ < 2)
    (hν0 : 0 < ν) (hν2 : ν < 2) (hμν : 2 < μ + ν) :
    ∃ M₃ > 0, ∀ (G : Set ℂ), Bornology.IsBounded G → ∀ k₁ k₂ : ℂ, k₁ ≠ k₂ →
      ∫ z in G, twoPoleKernel μ ν k₁ k₂ z ≤ M₃ * ‖k₁ - k₂‖ ^ (2 - μ - ν) := by
  let M₀ : ℝ := ∫ w in ball (0 : ℂ) 2, ‖w‖ ^ (-μ) * ‖w + 1‖ ^ (-ν)
  have hM₀_nn : 0 ≤ M₀ := setIntegral_nonneg measurableSet_ball fun w _ ↦
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)
  set M_out : ℝ := Real.pi * 2 ^ (3 - μ) / (μ + ν - 2)
  have hM_out_pos : 0 < M_out :=
    div_pos (mul_pos Real.pi_pos (Real.rpow_pos_of_pos two_pos _)) (sub_pos.mpr hμν)
  refine ⟨M₀ + M_out, by linarith, fun G hG k₁ k₂ hk ↦ ?_⟩
  set δ : ℝ := ‖k₁ - k₂‖
  have hδ : 0 < δ := norm_pos_iff.mpr (sub_ne_zero.mpr hk)
  set β : ℝ := 2 * δ
  have hβ : 0 < β := mul_pos two_pos hδ
  obtain ⟨R, hGR⟩ := hG.subset_ball k₁
  have hint_R : IntegrableOn (twoPoleKernel μ ν k₁ k₂) (ball k₁ R) volume :=
    integrableOn_twoPoleKernel hμ0 hμ2 hν0 hν2 isBounded_ball hk
  have hG_le : ∫ z in G, twoPoleKernel μ ν k₁ k₂ z ≤
      ∫ z in ball k₁ R, twoPoleKernel μ ν k₁ k₂ z :=
    setIntegral_mono_set hint_R
      (ae_of_all _ fun z ↦ twoPoleKernel_nonneg μ ν k₁ k₂ z) hGR.eventuallySubset
  have hpart : (∫ z in ball k₁ R, twoPoleKernel μ ν k₁ k₂ z) =
      (∫ z in ball k₁ R ∩ ball k₁ β, twoPoleKernel μ ν k₁ k₂ z) +
        (∫ z in ball k₁ R \ ball k₁ β, twoPoleKernel μ ν k₁ k₂ z) := by
    nth_rw 1 [← inter_union_sdiff (ball k₁ R) (ball k₁ β)]
    exact setIntegral_union (disjoint_sdiff_self_right.mono_left inter_subset_right)
      (measurableSet_ball.diff measurableSet_ball)
      (hint_R.mono_set inter_subset_left) (hint_R.mono_set sdiff_subset)
  have hin_le : ∫ z in ball k₁ R ∩ ball k₁ β, twoPoleKernel μ ν k₁ k₂ z ≤
      M₀ * δ ^ (2 - μ - ν) := by
    have h := integral_twoPoleKernel_inter_ball_le hμ0 hμ2 hν0 hν2 (ball k₁ R) hk
    rwa [mul_comm (δ ^ (2 - μ - ν)) M₀] at h
  have hout_le : ∫ z in ball k₁ R \ ball k₁ β, twoPoleKernel μ ν k₁ k₂ z ≤
      M_out * δ ^ (2 - μ - ν) := by
    have hpres := measurePreserving_add_right (volume : Measure ℂ) k₁
    have hemb := (MeasurableEquiv.addRight k₁ : ℂ ≃ᵐ ℂ).measurableEmbedding
    have hpre : (fun w : ℂ ↦ w + k₁) ⁻¹' (ball k₁ β)ᶜ = (ball (0 : ℂ) β)ᶜ := by
      ext w
      simp only [mem_preimage, mem_compl_iff, mem_ball_iff_norm, add_sub_cancel_right, sub_zero]
    have hint_compl0 : IntegrableOn (fun w : ℂ ↦ ‖w‖ ^ (-(μ + ν))) (ball (0 : ℂ) β)ᶜ volume := by
      have hc := (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (E := ℂ) (mu := volume)
        (s := -(μ + ν)) hβ).mpr (by simp [Complex.finrank_real_complex]; linarith)
      exact hc.congr_set_ae
        ((volume : Measure ℂ).addHaar_closedBall_ae_eq_ball (0 : ℂ) β).compl.symm
    have hint_compl : IntegrableOn (fun z : ℂ ↦ 2 ^ ν * ‖z - k₁‖ ^ (-(μ + ν)))
        (ball k₁ β)ᶜ volume := by
      rw [← hpres.integrableOn_comp_preimage hemb, hpre]
      simp_rw [Function.comp_def, add_sub_cancel_right]
      exact hint_compl0.const_mul (2 ^ ν)
    have hsub_compl : ball k₁ R \ ball k₁ β ⊆ (ball k₁ β)ᶜ := fun _ hz ↦ hz.2
    have hval_compl : ∫ z in (ball k₁ β)ᶜ, 2 ^ ν * ‖z - k₁‖ ^ (-(μ + ν)) =
        M_out * δ ^ (2 - μ - ν) := by
      rw [integral_const_mul, ← hpres.setIntegral_preimage_emb hemb, hpre]
      simp_rw [add_sub_cancel_right]
      rw [integral_compl_ball_norm_rpow hβ (by linarith)]
      have hβ_pow : β ^ (2 + -(μ + ν)) = 2 ^ (2 - μ - ν) * δ ^ (2 - μ - ν) := by
        rw [show (2 : ℝ) + -(μ + ν) = 2 - μ - ν by ring,
          Real.mul_rpow zero_le_two hδ.le]
      have h2_pow : (2 : ℝ) ^ ν * (2 * Real.pi * (2 ^ (2 - μ - ν) * δ ^ (2 - μ - ν) /
          (-(2 + -(μ + ν))))) =
          Real.pi * (2 ^ ν * 2 ^ (1 : ℝ) * 2 ^ (2 - μ - ν)) / (μ + ν - 2) *
            δ ^ (2 - μ - ν) := by
        rw [Real.rpow_one, show -(2 + -(μ + ν)) = μ + ν - 2 by ring]
        ring
      have h2_exp : (2 : ℝ) ^ ν * 2 ^ (1 : ℝ) * 2 ^ (2 - μ - ν) = 2 ^ (3 - μ) := by
        rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos,
          show ν + 1 + (2 - μ - ν) = 3 - μ by ring]
      rw [hβ_pow, h2_pow, h2_exp]
    calc ∫ z in ball k₁ R \ ball k₁ β, twoPoleKernel μ ν k₁ k₂ z
        ≤ ∫ z in ball k₁ R \ ball k₁ β, 2 ^ ν * ‖z - k₁‖ ^ (-(μ + ν)) :=
          setIntegral_mono_on (hint_R.mono_set sdiff_subset) (hint_compl.mono_set hsub_compl)
            (measurableSet_ball.diff measurableSet_ball)
            fun z hz ↦ twoPoleKernel_outer_le (μ := μ) hν0 hk hz.2
      _ ≤ ∫ z in (ball k₁ β)ᶜ, 2 ^ ν * ‖z - k₁‖ ^ (-(μ + ν)) :=
          setIntegral_mono_set hint_compl
            (ae_of_all _ fun _ ↦ by positivity) hsub_compl.eventuallySubset
      _ = M_out * δ ^ (2 - μ - ν) := hval_compl
  calc ∫ z in G, twoPoleKernel μ ν k₁ k₂ z
      ≤ ∫ z in ball k₁ R, twoPoleKernel μ ν k₁ k₂ z := hG_le
    _ = (∫ z in ball k₁ R ∩ ball k₁ β, twoPoleKernel μ ν k₁ k₂ z) +
          (∫ z in ball k₁ R \ ball k₁ β, twoPoleKernel μ ν k₁ k₂ z) := hpart
    _ ≤ M₀ * δ ^ (2 - μ - ν) + M_out * δ ^ (2 - μ - ν) := add_le_add hin_le hout_le
    _ = (M₀ + M_out) * δ ^ (2 - μ - ν) := by ring

end PaperLib.VekuaCauchyTransform
