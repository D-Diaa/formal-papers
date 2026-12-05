/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskGagliardoTrace.Basic

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Poisson Gradient Representation and 1D Kernel Integrals on the Unit Disk

Spatial gradient representation and cancellation inequality for `diskPoissonIntegral`, and explicit
one-dimensional angular and radial singular kernel bounds for `1 < p < ∞`.

## Main definitions

* `PaperLib.Complex.diskPoissonGrad`: spatial Poisson gradient integral `∇P[f](z)` on `𝔻`.

## Main results

* `PaperLib.Complex.diskPoissonIntegral_eq_cartesian_intervalIntegral`,
  `PaperLib.Complex.hasFDerivAt_diskPoissonIntegral`,
  `PaperLib.Complex.fderiv_diskPoissonIntegral`,
  `PaperLib.Complex.norm_fderiv_diskPoissonIntegral`,
  `PaperLib.Complex.diskPoissonIntegral_const_one`,
  `PaperLib.Complex.integral_cartesianPoissonKernelGrad_eq_zero`,
  `PaperLib.Complex.norm_diskPoissonGrad_le_integral_addCircle`: gradient representation and
  cancellation inequality for `diskPoissonIntegral`.
* `PaperLib.Complex.lintegral_addCircle_sq_add_norm_sq_rpow_le`,
  `PaperLib.Complex.lintegral_addCircle_sq_add_norm_sq_rpow_pow_le`,
  `PaperLib.Complex.lintegral_radial_delta_rpow_le`: one-dimensional singular kernel estimates
  for `1 < p < ∞`.

## References

* E. Gagliardo, "Caratterizzazioni delle tracce sulla frontiera relative ad alcune classi di
  funzioni in $n$ variabili", *Rend. Sem. Mat. Univ. Padova* **27** (1957), 284–305.
* E. Di Nezza, G. Palatucci, and E. Valdinoci, "Hitchhiker's guide to the fractional Sobolev
  spaces", *Bull. Sci. Math.* **136** (2012), no. 5, 521–573,
  DOI `10.1016/j.bulsci.2011.12.004`.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., American Mathematical Society, 2010,
  Chapter 2 & Chapter 5, ISBN 978-0-8218-4974-3.
* R. A. Adams and J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Academic Press, 2003,
  ISBN 978-0-12-044143-3.
-/

public section

open MeasureTheory InnerProductSpace Metric _root_.AddCircle Topology
open scoped ENNReal NNReal Real

namespace PaperLib.Complex

local instance instFactTwoPiPosDGTGrad : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

noncomputable section

/-! ### Part 4: Gradient Representation and Cancellation for the Poisson Integral -/

section PoissonGradientRep

/-- Spatial gradient `∇ P[f](z) = (2π)⁻¹ ∫_{-π}^{π} f(τ) ∇_z K(z, e^{iτ}) dτ` for `z ∈ 𝔻`. -/
def diskPoissonGrad (f : AddCircle (2 * Real.pi) → ℝ) (z : ℂ) : ℂ :=
  (2 * Real.pi)⁻¹ • ∫ τ in -Real.pi..Real.pi,
    f (τ : AddCircle (2 * Real.pi)) •
      cartesianPoissonKernelGrad z (_root_.Complex.exp ((τ : ℂ) * _root_.Complex.I))

/-- Definitional formula for `PaperLib.Complex.diskPoissonGrad`. -/
theorem diskPoissonGrad_def (f : AddCircle (2 * Real.pi) → ℝ) (z : ℂ) :
    diskPoissonGrad f z =
      (2 * Real.pi)⁻¹ • ∫ τ in -Real.pi..Real.pi,
        f (τ : AddCircle (2 * Real.pi)) •
          cartesianPoissonKernelGrad z (_root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)) := by
  unfold diskPoissonGrad; rfl

private lemma cartesianPoissonKernel_polar (r θ τ : ℝ) :
    cartesianPoissonKernel ((r : ℂ) * _root_.Complex.exp ((θ : ℂ) * _root_.Complex.I))
      (_root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)) =
      diskPoissonKernel r (θ - τ) := by
  rw [cartesianPoissonKernel_def, ← poissonKernel_zero_eq_diskPoissonKernel,
    _root_.poissonKernel_def, sub_zero, sub_zero, _root_.Complex.norm_exp_ofReal_mul_I, one_pow,
    norm_sub_rev]

/-- Cartesian kernel integral representation of `diskPoissonIntegral f z` on `𝔻`:
`P[f](z) = (2π)⁻¹ ∫_{-π}^{π} K(z, e^{iτ}) f(τ) dτ`. -/
theorem diskPoissonIntegral_eq_cartesian_intervalIntegral
    (f : AddCircle (2 * Real.pi) → ℝ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    diskPoissonIntegral f z =
      (2 * Real.pi)⁻¹ * ∫ τ in -Real.pi..Real.pi,
        cartesianPoissonKernel z (_root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)) *
          f (τ : AddCircle (2 * Real.pi)) := by
  have hz_eq : z = (‖z‖ : ℂ) * _root_.Complex.exp ((_root_.Complex.arg z : ℂ) * _root_.Complex.I) :=
    (_root_.Complex.norm_mul_exp_arg_mul_I z).symm
  have hz_norm : ‖z‖ < 1 := by simpa [mem_ball_zero_iff] using hz
  conv_lhs => rw [hz_eq]
  rw [diskPoissonIntegral_eq_intervalIntegral f (norm_nonneg z) hz_norm (_root_.Complex.arg z)]
  congr 1
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  rw [mul_comm (f _), ← cartesianPoissonKernel_polar, ← hz_eq]

private lemma continuous_cartesianPoissonKernel_circle {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    Continuous fun τ : ℝ ↦
      cartesianPoissonKernel w (_root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)) := by
  simp_rw [cartesianPoissonKernel_def]
  refine Continuous.div continuous_const ?_ fun τ ↦ ?_
  · refine (Continuous.norm ?_).pow 2
    exact (_root_.Complex.continuous_exp.comp
      (_root_.Complex.continuous_ofReal.mul continuous_const)).sub continuous_const
  · apply pow_ne_zero 2
    have h1 : 0 < 1 - ‖w‖ := sub_pos.mpr (by simpa [mem_ball_zero_iff] using hw)
    have h2 : 1 - ‖w‖ ≤ ‖_root_.Complex.exp ((τ : ℂ) * _root_.Complex.I) - w‖ := by
      have h := norm_sub_norm_le (_root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)) w
      rwa [_root_.Complex.norm_exp_ofReal_mul_I] at h
    exact (h1.trans_le h2).ne'

private lemma continuous_cartesianPoissonKernelGrad_circle {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    Continuous fun τ : ℝ ↦
      cartesianPoissonKernelGrad w (_root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)) := by
  have hζ : Continuous fun τ : ℝ ↦ _root_.Complex.exp ((τ : ℂ) * _root_.Complex.I) :=
    _root_.Complex.continuous_exp.comp (_root_.Complex.continuous_ofReal.mul continuous_const)
  simp_rw [cartesianPoissonKernelGrad_def]
  refine Continuous.smul (Continuous.inv₀ ((hζ.sub continuous_const).norm.pow 4) fun τ ↦ ?_) ?_
  · apply pow_ne_zero 4
    have h1 : 0 < 1 - ‖w‖ := sub_pos.mpr (by simpa [mem_ball_zero_iff] using hw)
    have h2 : 1 - ‖w‖ ≤ ‖_root_.Complex.exp ((τ : ℂ) * _root_.Complex.I) - w‖ := by
      have h := norm_sub_norm_le (_root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)) w
      rwa [_root_.Complex.norm_exp_ofReal_mul_I] at h
    exact (h1.trans_le h2).ne'
  · have hc1 : Continuous fun _ : ℝ ↦ (2 * (1 - ‖w‖ ^ 2) : ℝ) := continuous_const
    have hc2 : Continuous fun τ : ℝ ↦
        2 * ‖_root_.Complex.exp ((τ : ℂ) * _root_.Complex.I) - w‖ ^ 2 :=
      continuous_const.mul ((hζ.sub continuous_const).norm.pow 2)
    exact (hc1.smul (hζ.sub continuous_const)).sub (hc2.smul continuous_const)

/-- For `f ∈ C(𝕋_{2π}, ℝ)` and `z ∈ 𝔻`, `diskPoissonIntegral f` is real Fréchet differentiable at
`z` with derivative `innerSL ℝ (diskPoissonGrad f z)`. -/
theorem hasFDerivAt_diskPoissonIntegral {f : AddCircle (2 * Real.pi) → ℝ} (hf : Continuous f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasFDerivAt (diskPoissonIntegral f) (innerSL ℝ (diskPoissonGrad f z)) z := by
  have hz_lt : ‖z‖ < 1 := by simpa [mem_ball_zero_iff] using hz
  set R : ℝ := (1 + ‖z‖) / 2
  have hz_lt_R : ‖z‖ < R := by simp only [R]; linarith
  have hR_lt_one : R < 1 := by simp only [R]; linarith
  have hs_nhds : Metric.ball (0 : ℂ) R ∈ nhds z :=
    isOpen_ball.mem_nhds (by simpa [mem_ball_zero_iff] using hz_lt_R)
  have hf_add : Continuous fun τ : ℝ ↦ f (τ : AddCircle (2 * Real.pi)) :=
    hf.comp (_root_.AddCircle.continuous_mk' (2 * Real.pi))
  set M : ℝ := ‖ContinuousMap.mk f hf‖
  have hf_bound : ∀ τ : ℝ, |f (τ : AddCircle (2 * Real.pi))| ≤ M := fun τ ↦ by
    simpa [Real.norm_eq_abs] using (ContinuousMap.mk f hf).norm_coe_le_norm _
  let F : ℂ → ℝ → ℝ := fun w τ ↦
    cartesianPoissonKernel w (_root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)) *
      f (τ : AddCircle (2 * Real.pi))
  let F' : ℂ → ℝ → (ℂ →L[ℝ] ℝ) := fun w τ ↦
    f (τ : AddCircle (2 * Real.pi)) •
      innerSL ℝ (cartesianPoissonKernelGrad w (_root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)))
  have hF_meas : ∀ᶠ w in nhds z,
      AEStronglyMeasurable (F w) (volume.restrict (Set.uIoc (-Real.pi) Real.pi)) := by
    filter_upwards [hs_nhds] with w hw
    have hw1 : w ∈ Metric.ball (0 : ℂ) 1 :=
      Metric.ball_subset_ball hR_lt_one.le hw
    exact ((continuous_cartesianPoissonKernel_circle hw1).mul hf_add).aestronglyMeasurable
  have hF_int : IntervalIntegrable (F z) volume (-Real.pi) Real.pi :=
    ((continuous_cartesianPoissonKernel_circle hz).mul hf_add).intervalIntegrable _ _
  have hF'_meas : AEStronglyMeasurable (F' z) (volume.restrict (Set.uIoc (-Real.pi) Real.pi)) := by
    have hcont : Continuous (F' z) :=
      hf_add.smul ((innerSL ℝ : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)).continuous.comp
        (continuous_cartesianPoissonKernelGrad_circle hz))
    exact hcont.aestronglyMeasurable
  have h_bound : ∀ᵐ τ : ℝ ∂volume, τ ∈ Set.uIoc (-Real.pi) Real.pi →
      ∀ w ∈ Metric.ball (0 : ℂ) R, ‖F' w τ‖ ≤ 6 / (1 - R) ^ 2 * M := by
    refine Filter.Eventually.of_forall fun τ _ w hw ↦ ?_
    have hw1 : w ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball hR_lt_one.le hw
    have hwR : ‖w‖ < R := by simpa [mem_ball_zero_iff] using hw
    have hζ : _root_.Complex.exp ((τ : ℂ) * _root_.Complex.I) ∈ Metric.sphere (0 : ℂ) 1 := by
      simp [_root_.Complex.norm_exp_ofReal_mul_I]
    have hdenom_pos : 0 < 1 - R := sub_pos.mpr hR_lt_one
    have hnorm_sub : 1 - R ≤ ‖_root_.Complex.exp ((τ : ℂ) * _root_.Complex.I) - w‖ := by
      have h := norm_sub_norm_le (_root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)) w
      rw [_root_.Complex.norm_exp_ofReal_mul_I] at h
      linarith
    have hgrad_le :
        ‖cartesianPoissonKernelGrad w (_root_.Complex.exp ((τ : ℂ) * _root_.Complex.I))‖ ≤
          6 / (1 - R) ^ 2 :=
      (norm_cartesianPoissonKernelGrad_le hw1 hζ).trans
        (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hdenom_pos)
          (pow_le_pow_left₀ hdenom_pos.le hnorm_sub 2))
    rw [show F' w τ = f (τ : AddCircle (2 * Real.pi)) •
        innerSL ℝ (cartesianPoissonKernelGrad w (_root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)))
        from rfl, norm_smul, Real.norm_eq_abs]
    have hnorm_isom :
        ‖innerSL ℝ (cartesianPoissonKernelGrad w
            (_root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)))‖ =
          ‖cartesianPoissonKernelGrad w (_root_.Complex.exp ((τ : ℂ) * _root_.Complex.I))‖ :=
      (InnerProductSpace.toDual ℝ ℂ).norm_map _
    rw [hnorm_isom]
    exact (mul_le_mul (hf_bound τ) hgrad_le (norm_nonneg _) (norm_nonneg _)).trans_eq
      (mul_comm _ _)
  have h_diff : ∀ᵐ τ : ℝ ∂volume, τ ∈ Set.uIoc (-Real.pi) Real.pi →
      ∀ w ∈ Metric.ball (0 : ℂ) R, HasFDerivAt (fun x ↦ F x τ) (F' w τ) w := by
    refine Filter.Eventually.of_forall fun τ _ w hw ↦ ?_
    have hw1 : w ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball hR_lt_one.le hw
    have hζ : _root_.Complex.exp ((τ : ℂ) * _root_.Complex.I) ∈ Metric.sphere (0 : ℂ) 1 := by
      simp [_root_.Complex.norm_exp_ofReal_mul_I]
    have hk :=
      (hasFDerivAt_cartesianPoissonKernel hw1 hζ).mul_const (f (τ : AddCircle (2 * Real.pi)))
    simpa [F, F', smul_eq_mul, mul_comm] using hk
  have hderiv := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    hs_nhds hF_meas hF_int hF'_meas h_bound intervalIntegrable_const h_diff
  have hderiv_scaled := hderiv.const_mul (2 * Real.pi)⁻¹
  have h_ev_eq : (fun w ↦ (2 * Real.pi)⁻¹ * ∫ τ in -Real.pi..Real.pi, F w τ) =ᶠ[nhds z]
      diskPoissonIntegral f := by
    filter_upwards [hs_nhds] with w hw
    exact (diskPoissonIntegral_eq_cartesian_intervalIntegral f
      (Metric.ball_subset_ball hR_lt_one.le hw)).symm
  have h_comm :
      (2 * Real.pi)⁻¹ • ∫ τ in -Real.pi..Real.pi, F' z τ = innerSL ℝ (diskPoissonGrad f z) := by
    have hint_g : IntervalIntegrable
        (fun τ : ℝ ↦ f (τ : AddCircle (2 * Real.pi)) •
          cartesianPoissonKernelGrad z (_root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)))
        volume (-Real.pi) Real.pi :=
      (hf_add.smul (continuous_cartesianPoissonKernelGrad_circle hz)).intervalIntegrable _ _
    have hlin : ∫ τ in -Real.pi..Real.pi,
        (innerSL ℝ : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ))
          (f (τ : AddCircle (2 * Real.pi)) •
            cartesianPoissonKernelGrad z (_root_.Complex.exp ((τ : ℂ) * _root_.Complex.I))) =
        (innerSL ℝ : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ))
          (∫ τ in -Real.pi..Real.pi, f (τ : AddCircle (2 * Real.pi)) •
            cartesianPoissonKernelGrad z (_root_.Complex.exp ((τ : ℂ) * _root_.Complex.I))) :=
      (innerSL ℝ : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)).intervalIntegral_comp_comm hint_g
    have hF'_eq : (fun τ : ℝ ↦ F' z τ) = fun τ : ℝ ↦ (innerSL ℝ : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ))
        (f (τ : AddCircle (2 * Real.pi)) •
          cartesianPoissonKernelGrad z (_root_.Complex.exp ((τ : ℂ) * _root_.Complex.I))) := by
      ext τ v
      simp only [F', FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply]
      rw [real_inner_smul_left]
    rw [hF'_eq, hlin, ← map_smul]
    rfl
  rw [h_comm] at hderiv_scaled
  exact hderiv_scaled.congr_of_eventuallyEq h_ev_eq.symm

/-- Exact formula `fderiv ℝ (diskPoissonIntegral f) z = innerSL ℝ (diskPoissonGrad f z)` on `𝔻`. -/
theorem fderiv_diskPoissonIntegral {f : AddCircle (2 * Real.pi) → ℝ} (hf : Continuous f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    fderiv ℝ (diskPoissonIntegral f) z = innerSL ℝ (diskPoissonGrad f z) :=
  (hasFDerivAt_diskPoissonIntegral hf hz).fderiv

/-- Operator norm identity `‖fderiv ℝ (diskPoissonIntegral f) z‖ = ‖diskPoissonGrad f z‖`. -/
theorem norm_fderiv_diskPoissonIntegral {f : AddCircle (2 * Real.pi) → ℝ} (hf : Continuous f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖fderiv ℝ (diskPoissonIntegral f) z‖ = ‖diskPoissonGrad f z‖ := by
  rw [fderiv_diskPoissonIntegral hf hz]
  exact (InnerProductSpace.toDual ℝ ℂ).norm_map _

/-- Poisson integral of the constant function `1` equals `1` on `𝔻̄`. -/
theorem diskPoissonIntegral_const_one {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    diskPoissonIntegral (fun _ : AddCircle (2 * Real.pi) ↦ (1 : ℝ)) z = 1 := by
  have h := eqOn_diskPoissonIntegral_of_harmonicOnNhd
    (f := fun _ : AddCircle (2 * Real.pi) ↦ (1 : ℝ))
    (u := fun _ : ℂ ↦ (1 : ℝ))
    (harmonicOnNhd_const 1) continuousOn_const (fun _ ↦ rfl) hz
  exact h.symm

/-- Cancellation identity for the Poisson kernel gradient:
`(2π)⁻¹ ∫_{-π}^{π} ∇_z K(z, e^{iτ}) dτ = 0` for every `z ∈ 𝔻`. -/
theorem integral_cartesianPoissonKernelGrad_eq_zero {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (2 * Real.pi)⁻¹ • ∫ τ in -Real.pi..Real.pi,
      cartesianPoissonKernelGrad z (_root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)) = 0 := by
  set f₁ : AddCircle (2 * Real.pi) → ℝ := fun _ ↦ 1
  have hfderiv : fderiv ℝ (diskPoissonIntegral f₁) z = innerSL ℝ (diskPoissonGrad f₁ z) :=
    fderiv_diskPoissonIntegral continuous_const hz
  have h_const_nhd : diskPoissonIntegral f₁ =ᶠ[nhds z] fun _ : ℂ ↦ (1 : ℝ) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact diskPoissonIntegral_const_one (Metric.ball_subset_closedBall hw)
  have hzero : fderiv ℝ (diskPoissonIntegral f₁) z = 0 := by
    rw [h_const_nhd.fderiv_eq]; simp
  have hnorm : ‖diskPoissonGrad f₁ z‖ = 0 := by
    rw [← norm_fderiv_diskPoissonIntegral continuous_const hz, hzero, norm_zero]
  simpa [diskPoissonGrad, f₁] using norm_eq_zero.mp hnorm

/-- Cancellation gradient bound on `AddCircle (2 * Real.pi)` for every `z ∈ 𝔻` and
`θ : AddCircle (2 * Real.pi)`:
`‖∇ P[f](z)‖ ≤ (2π)⁻¹ ∫ t, ‖∇_z K(z, e^{i(θ - t)})‖ * |f (θ - t) - f θ|`. -/
theorem norm_diskPoissonGrad_le_integral_addCircle {f : AddCircle (2 * Real.pi) → ℝ}
    (hf : Continuous f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (θ : AddCircle (2 * Real.pi)) :
    ‖diskPoissonGrad f z‖ ≤
      (2 * Real.pi)⁻¹ * ∫ t : AddCircle (2 * Real.pi),
        ‖cartesianPoissonKernelGrad z (AddCircle.toCircle (θ - t) : ℂ)‖ *
          |f (θ - t) - f θ| := by
  have hgrad_sub :
      diskPoissonGrad f z =
        (2 * Real.pi)⁻¹ • ∫ τ in -Real.pi..Real.pi,
          (f (τ : AddCircle (2 * Real.pi)) - f θ) •
            cartesianPoissonKernelGrad z (_root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)) := by
    have hk_const_int : IntervalIntegrable
        (fun τ : ℝ ↦ f θ • cartesianPoissonKernelGrad z
          (_root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)))
        volume (-Real.pi) Real.pi :=
      ((continuous_const : Continuous fun _ : ℝ ↦ f θ).smul
        (continuous_cartesianPoissonKernelGrad_circle hz)).intervalIntegrable _ _
    have hf_int : IntervalIntegrable
        (fun τ : ℝ ↦ f (τ : AddCircle (2 * Real.pi)) •
          cartesianPoissonKernelGrad z (_root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)))
        volume (-Real.pi) Real.pi :=
      ((hf.comp (_root_.AddCircle.continuous_mk' (2 * Real.pi))).smul
        (continuous_cartesianPoissonKernelGrad_circle hz)).intervalIntegrable _ _
    have h0 := integral_cartesianPoissonKernelGrad_eq_zero hz
    have h1 : (2 * Real.pi)⁻¹ • ∫ τ in -Real.pi..Real.pi,
        f θ • cartesianPoissonKernelGrad z
          (_root_.Complex.exp ((τ : ℂ) * _root_.Complex.I)) = 0 := by
      rw [intervalIntegral.integral_smul, smul_comm, h0, smul_zero]
    rw [diskPoissonGrad_def, ← sub_zero (_ • _), ← h1, ← smul_sub,
      ← intervalIntegral.integral_sub hf_int hk_const_int]
    congr 2; ext τ; rw [sub_smul]
  have hnorm_le :
      ‖diskPoissonGrad f z‖ ≤
        (2 * Real.pi)⁻¹ * ∫ τ in -Real.pi..Real.pi,
          ‖cartesianPoissonKernelGrad z (_root_.Complex.exp ((τ : ℂ) * _root_.Complex.I))‖ *
            |f (τ : AddCircle (2 * Real.pi)) - f θ| := by
    rw [hgrad_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr Real.two_pi_pos)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr Real.two_pi_pos.le)
    refine (intervalIntegral.norm_integral_le_integral_norm
      (by linarith [Real.two_pi_pos])).trans_eq ?_
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
  have h_addCircle_eq :
      ∫ τ in -Real.pi..Real.pi,
        ‖cartesianPoissonKernelGrad z (_root_.Complex.exp ((τ : ℂ) * _root_.Complex.I))‖ *
          |f (τ : AddCircle (2 * Real.pi)) - f θ| =
      ∫ t : AddCircle (2 * Real.pi),
        ‖cartesianPoissonKernelGrad z (AddCircle.toCircle (θ - t) : ℂ)‖ *
          |f (θ - t) - f θ| := by
    have h_coe : ∀ τ : ℝ, _root_.Complex.exp ((τ : ℂ) * _root_.Complex.I) =
        ((AddCircle.toCircle (τ : AddCircle (2 * Real.pi)) : Circle) : ℂ) := fun τ ↦ by
      rw [AddCircle.toCircle_apply_mk, div_self Real.two_pi_pos.ne', one_mul, Circle.coe_exp,
        mul_comm]
    simp_rw [h_coe]
    have hpi : -Real.pi + 2 * Real.pi = Real.pi := by ring
    have h_pre := AddCircle.intervalIntegral_preimage (2 * Real.pi) (-Real.pi)
      (fun ξ : AddCircle (2 * Real.pi) ↦
        ‖cartesianPoissonKernelGrad z ((AddCircle.toCircle ξ : Circle) : ℂ)‖ * |f ξ - f θ|)
    rw [hpi] at h_pre
    rw [h_pre, ← MeasureTheory.integral_sub_left_eq_self
      (fun ξ : AddCircle (2 * Real.pi) ↦
        ‖cartesianPoissonKernelGrad z ((AddCircle.toCircle ξ : Circle) : ℂ)‖ * |f ξ - f θ|)
      volume θ]
  exact hnorm_le.trans_eq (by rw [h_addCircle_eq])

end PoissonGradientRep

/-! ### Part 5: Explicit One-Dimensional Kernel Integrals for `1 < p < ∞` -/

section OneDimIntegrals

private lemma rpow_sq_mul_neg_half {x : ℝ} (hx : 0 < x) (a : ℝ) :
    (x ^ 2) ^ (-(a / 2)) = x ^ (-a) := by
  rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx.le]
  congr 1; push_cast; ring

private lemma lintegral_Ioo_neg_half_le {a : ℝ} (ha : 0 < a) :
    ∫⁻ x in Set.Ioo (0 : ℝ) a, ‖(0 : ℝ) - x‖ₑ ^ (-(1 / 2 : ℝ)) ≤
      ENNReal.ofReal (2 * a ^ (1 / 2 : ℝ)) := by
  set g : ℝ → ℝ≥0∞ := fun x ↦ ‖(0 : ℝ) - x‖ₑ ^ (-(1 / 2 : ℝ))
  have hg_neg : ∀ x : ℝ, g (-x) = g x := fun x ↦ by
    simp only [g, zero_sub, eNorm_neg]
  have h_eq_neg : ∫⁻ x in Set.Ioo (-a) 0, g x = ∫⁻ x in Set.Ioo 0 a, g x := by
    have hmp : MeasurePreserving Neg.neg (volume : Measure ℝ) (volume : Measure ℝ) :=
      Measure.measurePreserving_neg volume
    have hemb : MeasurableEmbedding (Neg.neg : ℝ → ℝ) := measurableEmbedding_neg
    have hset : Neg.neg ⁻¹' Set.Ioo (-a) 0 = Set.Ioo 0 a := by
      ext x; change (-a < -x ∧ -x < 0) ↔ (0 < x ∧ x < a)
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    have h1 := hmp.setLIntegral_comp_preimage_emb hemb g (Set.Ioo (-a) 0)
    rw [hset] at h1
    rw [← h1]
    exact setLIntegral_congr_fun measurableSet_Ioo fun x _ ↦ hg_neg x
  have h_ball :
      ∫⁻ x in Set.Ioo (-a) 0 ∪ Set.Ioo 0 a, g x ≤
        ∫⁻ x in Metric.closedBall (0 : ℝ) a, g x := by
    refine lintegral_mono_set fun x hx ↦ ?_
    rw [Real.closedBall_eq_Icc, zero_sub, zero_add]
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have h_union :
      ∫⁻ x in Set.Ioo (-a) 0 ∪ Set.Ioo 0 a, g x =
        (∫⁻ x in Set.Ioo (-a) 0, g x) + ∫⁻ x in Set.Ioo 0 a, g x :=
    lintegral_union measurableSet_Ioo
      (Set.disjoint_iff_forall_ne.mpr fun x hx y hy hxy ↦ by
        rw [Set.mem_Ioo] at hx hy; linarith)
  have h_tau := TauCeti.setLIntegral_closedBall_enorm_sub_rpow
    (E := ℝ) (mu := (volume : Measure ℝ)) (s := -(1 / 2 : ℝ))
    (by simp only [Module.finrank_self, Nat.cast_one]; norm_num) ha.le (0 : ℝ)
  have hvol : (volume : Measure ℝ).real (Metric.ball (0 : ℝ) 1) = 2 := by
    rw [measureReal_def, Real.volume_ball]; norm_num
  have h_val : ∫⁻ x in Metric.closedBall (0 : ℝ) a, g x =
      ENNReal.ofReal (4 * a ^ (1 / 2 : ℝ)) := by
    refine h_tau.trans ?_
    simp only [Module.finrank_self, Nat.cast_one, hvol]
    congr 1; norm_num; ring
  have h_two : 2 * ∫⁻ x in Set.Ioo 0 a, g x ≤ ENNReal.ofReal (4 * a ^ (1 / 2 : ℝ)) := by
    calc 2 * ∫⁻ x in Set.Ioo 0 a, g x
        = (∫⁻ x in Set.Ioo 0 a, g x) + ∫⁻ x in Set.Ioo 0 a, g x := two_mul _
      _ = (∫⁻ x in Set.Ioo (-a) 0, g x) + ∫⁻ x in Set.Ioo 0 a, g x := by rw [h_eq_neg]
      _ = ∫⁻ x in Set.Ioo (-a) 0 ∪ Set.Ioo 0 a, g x := h_union.symm
      _ ≤ ∫⁻ x in Metric.closedBall (0 : ℝ) a, g x := h_ball
      _ = ENNReal.ofReal (4 * a ^ (1 / 2 : ℝ)) := h_val
  rw [show ENNReal.ofReal (4 * a ^ (1 / 2 : ℝ)) =
      2 * ENNReal.ofReal (2 * a ^ (1 / 2 : ℝ)) by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring] at h_two
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp h_two

/-- Explicit one-dimensional angular integral bound for `1 < p < ∞` and `0 < δ ≤ 1/2`:
`∫ t : AddCircle (2π), (δ² + ‖t‖²) ^ (-γ q) ≤ 2(2p - 1) * δ ^ (-1 / (2(p - 1)))`,
where `γ = (2p - 1) / (4p)` and `q = p / (p - 1)`. -/
theorem lintegral_addCircle_sq_add_norm_sq_rpow_le {p : ℝ} (hp : 1 < p)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∫⁻ t : AddCircle (2 * Real.pi),
        ENNReal.ofReal ((δ ^ 2 + ‖t‖ ^ 2) ^ (-((2 * p - 1) / (4 * p) * (p / (p - 1))))) ≤
      ENNReal.ofReal (2 * (2 * p - 1) * δ ^ (-(1 / (2 * (p - 1))))) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  set α : ℝ := 1 + 1 / (2 * (p - 1))
  have hα_sub : α - 1 = 1 / (2 * (p - 1)) := by simp [α]
  have hα1_pos : 0 < α - 1 := by rw [hα_sub]; positivity
  have hα_pos : 0 < α := by linarith
  have hexp_eq : -((2 * p - 1) / (4 * p) * (p / (p - 1))) = -(α / 2) := by
    simp only [α]; field_simp; ring
  simp_rw [hexp_eq]
  rw [← AddCircle.lintegral_preimage (2 * Real.pi) (-Real.pi),
    show -Real.pi + 2 * Real.pi = Real.pi by ring]
  have h_congr :
      ∫⁻ x in Set.Ioc (-Real.pi) Real.pi,
          ENNReal.ofReal ((δ ^ 2 + ‖(x : AddCircle (2 * Real.pi))‖ ^ 2) ^ (-(α / 2))) =
        ∫⁻ x in Set.Ioc (-Real.pi) Real.pi,
          ENNReal.ofReal ((δ ^ 2 + x ^ 2) ^ (-(α / 2))) := by
    refine setLIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    have hx_abs : |x| ≤ |2 * Real.pi| / 2 := by
      rw [abs_of_pos Real.two_pi_pos, mul_div_cancel_left₀ _ two_ne_zero]
      exact abs_le.mpr ⟨hx.1.le, hx.2⟩
    rw [(AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) Real.two_pi_pos.ne').mpr hx_abs, sq_abs]
  rw [h_congr]
  have h_even_split :
      ∫⁻ x in Set.Ioc (-Real.pi) Real.pi, ENNReal.ofReal ((δ ^ 2 + x ^ 2) ^ (-(α / 2))) ≤
        2 * ∫⁻ x in Set.Ioc 0 Real.pi, ENNReal.ofReal ((δ ^ 2 + x ^ 2) ^ (-(α / 2))) := by
    have hsub : Set.Ioc (-Real.pi) Real.pi ⊆ Set.Ioo (-Real.pi) 0 ∪ Set.Icc 0 Real.pi := by
      intro x hx
      rcases lt_or_ge x 0 with hlt | hge
      · exact Or.inl ⟨hx.1, hlt⟩
      · exact Or.inr ⟨hge, hx.2⟩
    have h_neg :
        ∫⁻ x in Set.Ioo (-Real.pi) 0, ENNReal.ofReal ((δ ^ 2 + x ^ 2) ^ (-(α / 2))) =
          ∫⁻ x in Set.Ioo 0 Real.pi, ENNReal.ofReal ((δ ^ 2 + x ^ 2) ^ (-(α / 2))) := by
      have hmp : MeasurePreserving Neg.neg (volume : Measure ℝ) (volume : Measure ℝ) :=
        Measure.measurePreserving_neg volume
      have hset : Neg.neg ⁻¹' Set.Ioo (-Real.pi) 0 = Set.Ioo 0 Real.pi := by
        ext x; change (-Real.pi < -x ∧ -x < 0) ↔ (0 < x ∧ x < Real.pi)
        constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
      have h1 := hmp.setLIntegral_comp_preimage_emb measurableEmbedding_neg
        (fun x : ℝ ↦ ENNReal.ofReal ((δ ^ 2 + x ^ 2) ^ (-(α / 2)))) (Set.Ioo (-Real.pi) 0)
      rw [hset] at h1
      rw [← h1]
      exact setLIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by simp only [neg_sq]
    have h_icc_eq :
        ∫⁻ x in Set.Icc (0 : ℝ) Real.pi, ENNReal.ofReal ((δ ^ 2 + x ^ 2) ^ (-(α / 2))) =
          ∫⁻ x in Set.Ioc 0 Real.pi, ENNReal.ofReal ((δ ^ 2 + x ^ 2) ^ (-(α / 2))) := by
      rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]
    have h_neg_le :
        ∫⁻ x in Set.Ioo (-Real.pi) 0, ENNReal.ofReal ((δ ^ 2 + x ^ 2) ^ (-(α / 2))) ≤
          ∫⁻ x in Set.Ioc 0 Real.pi, ENNReal.ofReal ((δ ^ 2 + x ^ 2) ^ (-(α / 2))) :=
      h_neg.trans_le (lintegral_mono_set Set.Ioo_subset_Ioc_self)
    calc ∫⁻ x in Set.Ioc (-Real.pi) Real.pi, ENNReal.ofReal ((δ ^ 2 + x ^ 2) ^ (-(α / 2)))
        ≤ ∫⁻ x in Set.Ioo (-Real.pi) 0 ∪ Set.Icc 0 Real.pi,
            ENNReal.ofReal ((δ ^ 2 + x ^ 2) ^ (-(α / 2))) := lintegral_mono_set hsub
      _ ≤ (∫⁻ x in Set.Ioo (-Real.pi) 0, ENNReal.ofReal ((δ ^ 2 + x ^ 2) ^ (-(α / 2)))) +
            ∫⁻ x in Set.Icc 0 Real.pi, ENNReal.ofReal ((δ ^ 2 + x ^ 2) ^ (-(α / 2))) :=
          lintegral_union_le _ _ _
      _ ≤ (∫⁻ x in Set.Ioc 0 Real.pi, ENNReal.ofReal ((δ ^ 2 + x ^ 2) ^ (-(α / 2)))) +
            ∫⁻ x in Set.Ioc 0 Real.pi, ENNReal.ofReal ((δ ^ 2 + x ^ 2) ^ (-(α / 2))) := by
          rw [h_icc_eq]; exact add_le_add_left h_neg_le _
      _ = 2 * ∫⁻ x in Set.Ioc 0 Real.pi, ENNReal.ofReal ((δ ^ 2 + x ^ 2) ^ (-(α / 2))) := by
          rw [two_mul]
  have hδ_lt_pi : δ < Real.pi := hδ1.trans_lt (by linarith [Real.two_le_pi])
  have h_split_δ : Set.Ioc (0 : ℝ) Real.pi ⊆ Set.Ioc 0 δ ∪ Set.Ioc δ Real.pi := by
    intro x hx
    rcases le_or_gt x δ with hle | hgt
    · exact Or.inl ⟨hx.1, hle⟩
    · exact Or.inr ⟨hgt, hx.2⟩
  have h_part1 :
      ∫⁻ x in Set.Ioc 0 δ, ENNReal.ofReal ((δ ^ 2 + x ^ 2) ^ (-(α / 2))) ≤
        ENNReal.ofReal (δ ^ (1 - α)) := by
    have h_mono : ∀ x ∈ Set.Ioc (0 : ℝ) δ,
        ENNReal.ofReal ((δ ^ 2 + x ^ 2) ^ (-(α / 2))) ≤ ENNReal.ofReal (δ ^ (-α)) := fun x _ ↦ by
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← rpow_sq_mul_neg_half hδ0 α]
      exact Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hδ0)
        (by linarith [sq_nonneg x]) (by linarith)
    refine (setLIntegral_mono' measurableSet_Ioc h_mono).trans ?_
    rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hmul : δ ^ (-α) * δ = δ ^ (1 - α) := by
      conv_lhs => rhs; rw [← Real.rpow_one δ]
      rw [← Real.rpow_add hδ0]
      congr 1; ring
    exact hmul.le
  have h_part2 :
      ∫⁻ x in Set.Ioc δ Real.pi, ENNReal.ofReal ((δ ^ 2 + x ^ 2) ^ (-(α / 2))) ≤
        ENNReal.ofReal (2 * (p - 1) * δ ^ (1 - α)) := by
    have h_mono : ∀ x ∈ Set.Ioc δ Real.pi,
        ENNReal.ofReal ((δ ^ 2 + x ^ 2) ^ (-(α / 2))) ≤ ENNReal.ofReal (x ^ (-α)) := fun x hx ↦ by
      have hx_pos : 0 < x := hδ0.trans hx.1
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← rpow_sq_mul_neg_half hx_pos α]
      exact Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hx_pos) (by linarith [sq_nonneg δ])
        (by linarith)
    refine (setLIntegral_mono' measurableSet_Ioc h_mono).trans ?_
    have h0_notin : (0 : ℝ) ∉ Set.uIcc δ Real.pi := by
      rw [Set.uIcc_of_le hδ_lt_pi.le]
      exact fun h ↦ hδ0.not_ge h.1
    have hint_le : IntegrableOn (fun x : ℝ ↦ x ^ (-α)) (Set.Ioc δ Real.pi) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ_lt_pi.le).mp
        (intervalIntegral.intervalIntegrable_rpow (Or.inr h0_notin))
    rw [← ofReal_integral_eq_lintegral_ofReal hint_le
        (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦
          Real.rpow_nonneg (hδ0.trans hx.1).le _),
      ← intervalIntegral.integral_of_le hδ_lt_pi.le,
      integral_rpow (Or.inr ⟨by linarith [hα1_pos], h0_notin⟩)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1a : 1 - α = -(1 / (2 * (p - 1))) := by simp [α]
    have h_pi_nonneg : 0 ≤ Real.pi ^ (1 - α) := Real.rpow_nonneg Real.pi_pos.le _
    have h_eq : (Real.pi ^ (-α + 1) - δ ^ (-α + 1)) / (-α + 1) =
        2 * (p - 1) * (δ ^ (1 - α) - Real.pi ^ (1 - α)) := by
      rw [show -α + 1 = 1 - α by ring, h1a]
      field_simp
      ring
    rw [h_eq]
    nlinarith
  have h_half :
      ∫⁻ x in Set.Ioc 0 Real.pi, ENNReal.ofReal ((δ ^ 2 + x ^ 2) ^ (-(α / 2))) ≤
        ENNReal.ofReal ((2 * p - 1) * δ ^ (1 - α)) := by
    calc ∫⁻ x in Set.Ioc 0 Real.pi, ENNReal.ofReal ((δ ^ 2 + x ^ 2) ^ (-(α / 2)))
        ≤ ∫⁻ x in Set.Ioc 0 δ ∪ Set.Ioc δ Real.pi,
            ENNReal.ofReal ((δ ^ 2 + x ^ 2) ^ (-(α / 2))) := lintegral_mono_set h_split_δ
      _ ≤ (∫⁻ x in Set.Ioc 0 δ, ENNReal.ofReal ((δ ^ 2 + x ^ 2) ^ (-(α / 2)))) +
            ∫⁻ x in Set.Ioc δ Real.pi, ENNReal.ofReal ((δ ^ 2 + x ^ 2) ^ (-(α / 2))) :=
          lintegral_union_le _ _ _
      _ ≤ ENNReal.ofReal (δ ^ (1 - α)) + ENNReal.ofReal (2 * (p - 1) * δ ^ (1 - α)) :=
          add_le_add h_part1 h_part2
      _ = ENNReal.ofReal ((2 * p - 1) * δ ^ (1 - α)) := by
          rw [← ENNReal.ofReal_add (Real.rpow_nonneg hδ0.le _) (by positivity)]
          congr 1; ring
  have h_final : 2 * ENNReal.ofReal ((2 * p - 1) * δ ^ (1 - α)) =
      ENNReal.ofReal (2 * (2 * p - 1) * δ ^ (-(1 / (2 * (p - 1))))) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by positivity),
      show 1 - α = -(1 / (2 * (p - 1))) by simp [α]]
    congr 1; ring
  exact h_even_split.trans ((mul_le_mul_of_nonneg_left h_half (by positivity)).trans_eq h_final)

/-- `(p - 1)`-th power form of `lintegral_addCircle_sq_add_norm_sq_rpow_le`. -/
theorem lintegral_addCircle_sq_add_norm_sq_rpow_pow_le {p : ℝ} (hp : 1 < p)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    (∫⁻ t : AddCircle (2 * Real.pi),
        ENNReal.ofReal ((δ ^ 2 + ‖t‖ ^ 2) ^ (-((2 * p - 1) / (4 * p) * (p / (p - 1)))))) ^ (p - 1) ≤
      ENNReal.ofReal ((2 * (2 * p - 1)) ^ (p - 1) * δ ^ (-(1 / 2 : ℝ))) := by
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  refine (ENNReal.rpow_le_rpow (lintegral_addCircle_sq_add_norm_sq_rpow_le hp hδ0 hδ1)
    hp1_pos.le).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hδ0.le _))
      hp1_pos.le,
    Real.mul_rpow (by linarith) (Real.rpow_nonneg hδ0.le _),
    ← Real.rpow_mul hδ0.le]
  congr 2; field_simp

/-- Explicit one-dimensional radial integral bound for `1 < p < ∞` and `t ∈ AddCircle (2π) \ {0}`:
`∫ δ in (0, 1/2), δ^(-1/2) (δ² + ‖t‖²)^(-(1-γ)p) ≤ (2 + 1/p)‖t‖^(-p) ≤ (2 + 1/p)‖e^{it}-1‖^(-p)`. -/
theorem lintegral_radial_delta_rpow_le {p : ℝ} (hp : 1 < p)
    {t : AddCircle (2 * Real.pi)} (ht : t ≠ 0) :
    ∫⁻ δ in Set.Ioo (0 : ℝ) (1 / 2),
        ENNReal.ofReal (δ ^ (-(1 / 2 : ℝ)) *
          (δ ^ 2 + ‖t‖ ^ 2) ^ (-((1 - (2 * p - 1) / (4 * p)) * p))) ≤
      ENNReal.ofReal ((2 + 1 / p) * ‖t‖ ^ (-p)) ∧
    ENNReal.ofReal ((2 + 1 / p) * ‖t‖ ^ (-p)) ≤
      ENNReal.ofReal ((2 + 1 / p) * ‖(AddCircle.toCircle t : ℂ) - 1‖ ^ (-p)) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  set a : ℝ := ‖t‖
  have ha_pos : 0 < a := norm_pos_iff.mpr ht
  have hexp : -((1 - (2 * p - 1) / (4 * p)) * p) = -((p + 1 / 2) / 2) := by
    field_simp; ring
  have h_small : ∀ {b : ℝ}, 0 < b → b ≤ a →
      ∫⁻ δ in Set.Ioo (0 : ℝ) b,
        ENNReal.ofReal (δ ^ (-(1 / 2 : ℝ)) *
          (δ ^ 2 + a ^ 2) ^ (-((1 - (2 * p - 1) / (4 * p)) * p))) ≤
        ENNReal.ofReal (2 * a ^ (-p)) := by
    intro b hb0 hba
    have h_pt : ∀ δ ∈ Set.Ioo (0 : ℝ) b,
        ENNReal.ofReal (δ ^ (-(1 / 2 : ℝ)) *
          (δ ^ 2 + a ^ 2) ^ (-((1 - (2 * p - 1) / (4 * p)) * p))) ≤
        ENNReal.ofReal (a ^ (-(p + 1 / 2))) * ‖(0 : ℝ) - δ‖ₑ ^ (-(1 / 2 : ℝ)) := by
      intro δ hδ
      have hδ0 : 0 < δ := hδ.1
      rw [← ofReal_norm, zero_sub, norm_neg, Real.norm_eq_abs, abs_of_pos hδ0,
        ENNReal.ofReal_rpow_of_pos hδ0, ← ENNReal.ofReal_mul (Real.rpow_nonneg ha_pos.le _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_comm (a ^ _)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hδ0.le _)
      rw [hexp, ← rpow_sq_mul_neg_half ha_pos (p + 1 / 2)]
      exact Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos ha_pos) (by linarith [sq_nonneg δ])
        (by linarith)
    refine (setLIntegral_mono' measurableSet_Ioo h_pt).trans ?_
    have hconst := lintegral_const_mul'' (μ := volume.restrict (Set.Ioo (0 : ℝ) b))
      (ENNReal.ofReal (a ^ (-(p + 1 / 2))))
      (f := fun x : ℝ ↦ ‖(0 : ℝ) - x‖ₑ ^ (-(1 / 2 : ℝ)))
      ((measurable_const.sub measurable_id).eNorm.pow_const _).aemeasurable
    rw [hconst]
    have h_tail : ∫⁻ δ in Set.Ioo (0 : ℝ) b, ‖(0 : ℝ) - δ‖ₑ ^ (-(1 / 2 : ℝ)) ≤
        ENNReal.ofReal (2 * a ^ (1 / 2 : ℝ)) :=
      (lintegral_mono_set (Set.Ioo_subset_Ioo_right hba)).trans (lintegral_Ioo_neg_half_le ha_pos)
    refine (mul_le_mul_of_nonneg_left h_tail (by positivity)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ha_pos.le _)]
    congr 1
    rw [mul_left_comm, ← Real.rpow_add ha_pos]
    congr 2; ring
  have hfirst :
      ∫⁻ δ in Set.Ioo (0 : ℝ) (1 / 2),
        ENNReal.ofReal (δ ^ (-(1 / 2 : ℝ)) *
          (δ ^ 2 + a ^ 2) ^ (-((1 - (2 * p - 1) / (4 * p)) * p))) ≤
        ENNReal.ofReal ((2 + 1 / p) * a ^ (-p)) := by
    rcases le_or_gt (1 / 2 : ℝ) a with hle | hlt
    · refine (h_small (by norm_num) hle).trans (ENNReal.ofReal_le_ofReal ?_)
      have hpa : 0 ≤ a ^ (-p) := Real.rpow_nonneg ha_pos.le _
      have : 2 * a ^ (-p) ≤ (2 + 1 / p) * a ^ (-p) := by
        nlinarith [div_nonneg zero_le_one hp_pos.le]
      exact this
    · have hsub : Set.Ioo (0 : ℝ) (1 / 2) ⊆ Set.Ioc 0 a ∪ Set.Ioo a (1 / 2) := by
        intro δ hδ
        rcases le_or_gt δ a with hd | hd
        · exact Or.inl ⟨hδ.1, hd⟩
        · exact Or.inr ⟨hd, hδ.2⟩
      have h_head :
          ∫⁻ δ in Set.Ioc (0 : ℝ) a,
            ENNReal.ofReal (δ ^ (-(1 / 2 : ℝ)) *
              (δ ^ 2 + a ^ 2) ^ (-((1 - (2 * p - 1) / (4 * p)) * p))) ≤
            ENNReal.ofReal (2 * a ^ (-p)) := by
        rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        exact h_small ha_pos le_rfl
      have h_tail :
          ∫⁻ δ in Set.Ioo a (1 / 2),
            ENNReal.ofReal (δ ^ (-(1 / 2 : ℝ)) *
              (δ ^ 2 + a ^ 2) ^ (-((1 - (2 * p - 1) / (4 * p)) * p))) ≤
            ENNReal.ofReal ((1 / p) * a ^ (-p)) := by
        have h_pt : ∀ δ ∈ Set.Ioo a (1 / 2),
            ENNReal.ofReal (δ ^ (-(1 / 2 : ℝ)) *
              (δ ^ 2 + a ^ 2) ^ (-((1 - (2 * p - 1) / (4 * p)) * p))) ≤
              ENNReal.ofReal (δ ^ (-p - 1)) := fun δ hδ ↦ by
          have hδ0 : 0 < δ := ha_pos.trans hδ.1
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 :
              (δ ^ 2 + a ^ 2) ^ (-((1 - (2 * p - 1) / (4 * p)) * p)) ≤ δ ^ (-(p + 1 / 2)) := by
            rw [hexp, ← rpow_sq_mul_neg_half hδ0 (p + 1 / 2)]
            exact Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hδ0) (by linarith [sq_nonneg a])
              (by linarith)
          calc δ ^ (-(1 / 2 : ℝ)) * (δ ^ 2 + a ^ 2) ^ (-((1 - (2 * p - 1) / (4 * p)) * p))
              ≤ δ ^ (-(1 / 2 : ℝ)) * δ ^ (-(p + 1 / 2)) :=
                mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hδ0.le _)
            _ = δ ^ (-p - 1) := by
                rw [← Real.rpow_add hδ0]; congr 1; ring
        refine (setLIntegral_mono' measurableSet_Ioo h_pt).trans ?_
        rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        have h0_notin : (0 : ℝ) ∉ Set.uIcc a (1 / 2) := by
          rw [Set.uIcc_of_le hlt.le]
          exact fun h ↦ ha_pos.not_ge h.1
        have hint : IntegrableOn (fun δ : ℝ ↦ δ ^ (-p - 1)) (Set.Ioc a (1 / 2)) volume :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hlt.le).mp
            (intervalIntegral.intervalIntegrable_rpow (Or.inr h0_notin))
        rw [← ofReal_integral_eq_lintegral_ofReal hint
            (ae_restrict_of_forall_mem measurableSet_Ioc fun δ hδ ↦
              Real.rpow_nonneg (ha_pos.trans hδ.1).le _),
          ← intervalIntegral.integral_of_le hlt.le,
          integral_rpow (Or.inr ⟨by linarith, h0_notin⟩)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hhalf_nonneg : 0 ≤ (1 / 2 : ℝ) ^ (-p) := Real.rpow_nonneg (by norm_num) _
        have h_eq : ((1 / 2 : ℝ) ^ (-p - 1 + 1) - a ^ (-p - 1 + 1)) / (-p - 1 + 1) =
            (1 / p) * (a ^ (-p) - (1 / 2 : ℝ) ^ (-p)) := by
          rw [show -p - 1 + 1 = -p by ring]; field_simp; ring
        rw [h_eq]
        nlinarith [div_nonneg zero_le_one hp_pos.le]
      calc ∫⁻ δ in Set.Ioo (0 : ℝ) (1 / 2),
              ENNReal.ofReal (δ ^ (-(1 / 2 : ℝ)) *
                (δ ^ 2 + a ^ 2) ^ (-((1 - (2 * p - 1) / (4 * p)) * p)))
          ≤ ∫⁻ δ in Set.Ioc 0 a ∪ Set.Ioo a (1 / 2),
              ENNReal.ofReal (δ ^ (-(1 / 2 : ℝ)) *
                (δ ^ 2 + a ^ 2) ^ (-((1 - (2 * p - 1) / (4 * p)) * p))) :=
            lintegral_mono_set hsub
        _ ≤ (∫⁻ δ in Set.Ioc 0 a, _) + ∫⁻ δ in Set.Ioo a (1 / 2), _ := lintegral_union_le _ _ _
        _ ≤ ENNReal.ofReal (2 * a ^ (-p)) + ENNReal.ofReal ((1 / p) * a ^ (-p)) :=
            add_le_add h_head h_tail
        _ = ENNReal.ofReal ((2 + 1 / p) * a ^ (-p)) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
  have hsecond : ENNReal.ofReal ((2 + 1 / p) * a ^ (-p)) ≤
      ENNReal.ofReal ((2 + 1 / p) * ‖(AddCircle.toCircle t : ℂ) - 1‖ ^ (-p)) := by
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hchord_pos : 0 < ‖(AddCircle.toCircle t : ℂ) - 1‖ := by
      have h0 := (_root_.Complex.circleChordDist_eq_zero_iff t 0).not.mpr ht
      rw [_root_.Complex.circleChordDist_def] at h0
      simpa [norm_pos_iff] using h0
    have hchord_le : ‖(AddCircle.toCircle t : ℂ) - 1‖ ≤ a := by
      simpa [_root_.Complex.circleChordDist_def] using
        _root_.Complex.circleChordDist_le_norm_sub t 0
    exact Real.rpow_le_rpow_of_nonpos hchord_pos hchord_le (by linarith)
  exact ⟨hfirst, hsecond⟩

end OneDimIntegrals

end

end PaperLib.Complex
