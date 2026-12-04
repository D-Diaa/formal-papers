/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.PlanarPoisson.GreenDisk
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Gradient
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Potential

/-!
# Full-Disk Poisson Equation for the Unit-Disk Dirichlet Green Potential

This module proves that for any source function `f ∈ L^p(B_1)` (`1 < p`) that is `C²` on the
open unit disk `Metric.ball (0 : ℂ) 1`, the unit-disk Dirichlet Green potential
`PaperLib.PDE.PlanarPoisson.greenPotentialUnitDisk f` satisfies
`-Δ(greenPotentialUnitDisk f) z = f z` (and equivalently `Δ(-greenPotentialUnitDisk f) z = f z`)
at every point `z ∈ Metric.ball (0 : ℂ) 1`, including the origin `z = 0`.

Whereas `PaperLib.Analysis.PDE.PlanarPoisson.WirtingerDecomp` works on the punctured disk
`B_1 \ {0}`, splitting the potential around an arbitrary center `z₀ ∈ B_1` into a compactly
supported bump-cutoff Newtonian convolution, a holomorphic-logarithm exterior Newtonian integral,
and a globally holomorphic reflected-logarithm integral handles every point of `B_1`.

## Main declarations

* `PaperLib.PDE.DiskGreen.contDiffAt_greenPotentialUnitDisk`: `greenPotentialUnitDisk f` is `C²`
  at every `z ∈ Metric.ball (0 : ℂ) 1`.
* `PaperLib.PDE.DiskGreen.laplacian_greenPotentialUnitDisk_eq_neg`:
  `-Δ(greenPotentialUnitDisk f) z = f z` at every `z ∈ Metric.ball (0 : ℂ) 1`.
* `PaperLib.PDE.DiskGreen.laplacian_neg_greenPotentialUnitDisk`:
  `Δ(-greenPotentialUnitDisk f) z = f z` at every `z ∈ Metric.ball (0 : ℂ) 1`.
-/

public section

noncomputable section

open Complex Filter InnerProductSpace Laplacian MeasureTheory Metric PaperLib.PDE.PlanarPoisson
open Set TauCeti Topology
open scoped Real

namespace PaperLib.PDE.DiskGreen

/-- Complex-logarithmic integral potential for a kernel weight `φ`:
`rotatedLogPotential φ g S z = -(2π)⁻¹ ∫_{w ∈ S} log(φ z w) g(w) dw`. -/
private def rotatedLogPotential (φ : ℂ → ℂ → ℂ) (g : ℂ → ℝ)
    (S : Set ℂ) (z : ℂ) : ℂ :=
  -(2 * Real.pi : ℂ)⁻¹ * ∫ w in S, Complex.log (φ z w) * (g w : ℂ)

private lemma complex_log_norm_le {ζ : ℂ} {m M : ℝ} (hm : 0 < m)
    (hlo : m ≤ ‖ζ‖) (hhi : ‖ζ‖ ≤ M) :
    ‖Complex.log ζ‖ ≤ |Real.log M| + |Real.log m| + Real.pi := by
  have hpos : 0 < ‖ζ‖ := lt_of_lt_of_le hm hlo
  have hlog_real : |Real.log ‖ζ‖| ≤ |Real.log M| + |Real.log m| := by
    rw [abs_le]; constructor
    · have h1 : Real.log m ≤ Real.log ‖ζ‖ := Real.log_le_log hm hlo
      have h2 : -|Real.log m| ≤ Real.log m := neg_abs_le (Real.log m)
      have h3 : 0 ≤ |Real.log M| := abs_nonneg (Real.log M)
      linarith
    · have h1 : Real.log ‖ζ‖ ≤ Real.log M := Real.log_le_log hpos hhi
      have h2 : Real.log M ≤ |Real.log M| := le_abs_self (Real.log M)
      have h3 : 0 ≤ |Real.log m| := abs_nonneg (Real.log m)
      linarith
  have hsplit : Complex.log ζ = (Real.log ‖ζ‖ : ℂ) + (Complex.arg ζ : ℂ) * Complex.I := by
    rw [← Complex.re_add_im (Complex.log ζ), Complex.log_re, Complex.log_im]
  calc ‖Complex.log ζ‖
      = ‖(Real.log ‖ζ‖ : ℂ) + (Complex.arg ζ : ℂ) * Complex.I‖ := by rw [hsplit]
    _ ≤ |Real.log ‖ζ‖| + |Complex.arg ζ| := by
        simpa [Complex.norm_real, norm_mul] using
          norm_add_le (Real.log ‖ζ‖ : ℂ) ((Complex.arg ζ : ℂ) * Complex.I)
    _ ≤ (|Real.log M| + |Real.log m|) + Real.pi := add_le_add hlog_real (Complex.abs_arg_le_pi _)
    _ = |Real.log M| + |Real.log m| + Real.pi := by ring

private lemma integrableOn_log_mul_of_bounds {S : Set ℂ} (hSm : MeasurableSet S)
    {g : ℂ → ℝ} (hg : IntegrableOn g S) {φ : ℂ → ℂ}
    (hφ_meas : AEStronglyMeasurable (fun w ↦ Complex.log (φ w)) (volume.restrict S))
    {m M : ℝ} (hm : 0 < m)
    (hlo : ∀ w ∈ S, m ≤ ‖φ w‖) (hhi : ∀ w ∈ S, ‖φ w‖ ≤ M) :
    IntegrableOn (fun w ↦ Complex.log (φ w) * (g w : ℂ)) S := by
  have hmeas : AEStronglyMeasurable (fun w ↦ Complex.log (φ w) * (g w : ℂ))
      (volume.restrict S) :=
    hφ_meas.mul (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable hg.aestronglyMeasurable)
  refine (hg.norm.const_mul (|Real.log M| + |Real.log m| + Real.pi)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem hSm] with w hw
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (complex_log_norm_le hm (hlo w hw) (hhi w hw)) (abs_nonneg _)

private lemma re_rotatedLogPotential_eq {S : Set ℂ} (hSm : MeasurableSet S)
    {g : ℂ → ℝ} (hg : IntegrableOn g S) {φ : ℂ → ℂ → ℂ} {z : ℂ}
    (hφ_meas : AEStronglyMeasurable (fun w ↦ Complex.log (φ z w)) (volume.restrict S))
    {m M : ℝ} (hm : 0 < m)
    (hlo : ∀ w ∈ S, m ≤ ‖φ z w‖) (hhi : ∀ w ∈ S, ‖φ z w‖ ≤ M) :
    (rotatedLogPotential φ g S z).re =
      ∫ w in S, planarNewtonianKernel (φ z w) * g w := by
  have hint := integrableOn_log_mul_of_bounds hSm hg hφ_meas hm hlo hhi
  rw [rotatedLogPotential]
  have hc : (-(2 * Real.pi : ℂ)⁻¹) = ((-(2 * Real.pi)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  have hcomp := Complex.reCLM.integral_comp_comm hint
  simp only [Complex.reCLM_apply] at hcomp
  rw [hc, Complex.re_ofReal_mul, ← hcomp, ← integral_const_mul]
  refine setIntegral_congr_fun hSm fun w _ ↦ ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.log_re, planarNewtonianKernel_def]
  ring

private lemma harmonicAt_re_rotatedLogPotential {S : Set ℂ} (hSm : MeasurableSet S)
    {g : ℂ → ℝ} (hg : IntegrableOn g S)
    {φ : ℂ → ℂ → ℂ} {φ' : ℂ → ℂ → ℂ} {z₀ : ℂ} {r m M C : ℝ}
    (hr : 0 < r) (hm : 0 < m) (hC : 0 ≤ C)
    (hφ_cont : ∀ z ∈ ball z₀ r, ContinuousOn (φ z) S)
    (hφ'_meas : ∀ z ∈ ball z₀ r, AEStronglyMeasurable (φ' z) (volume.restrict S))
    (h_slit : ∀ w ∈ S, ∀ z ∈ ball z₀ r, φ z w ∈ Complex.slitPlane)
    (h_lo : ∀ w ∈ S, ∀ z ∈ ball z₀ r, m ≤ ‖φ z w‖)
    (h_hi : ∀ w ∈ S, ∀ z ∈ ball z₀ r, ‖φ z w‖ ≤ M)
    (h_dbound : ∀ w ∈ S, ∀ z ∈ ball z₀ r, ‖φ' z w‖ ≤ C)
    (h_diff : ∀ w ∈ S, ∀ z ∈ ball z₀ r, HasDerivAt (fun u ↦ φ u w) (φ' z w) z) :
    HarmonicAt (fun z ↦ (rotatedLogPotential φ g S z).re) z₀ := by
  have hlog_meas : ∀ z ∈ ball z₀ r,
      AEStronglyMeasurable (fun w ↦ Complex.log (φ z w)) (volume.restrict S) := fun z hz ↦
    ContinuousOn.aestronglyMeasurable
      (fun w hw ↦ (Complex.differentiableAt_log
        (h_slit w hw z hz)).continuousAt.comp_continuousWithinAt
        (hφ_cont z hz w hw)) hSm
  have hdiff : DifferentiableOn ℂ (rotatedLogPotential φ g S) (ball z₀ r) := fun z hz ↦ by
    obtain ⟨δ, hδ0, hδ_sub⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds hz)
    have hF_meas : ∀ᶠ u in 𝓝 z,
        AEStronglyMeasurable (fun w ↦ Complex.log (φ u w) * (g w : ℂ)) (volume.restrict S) :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds z hδ0) fun u hu ↦
        (hlog_meas u (hδ_sub hu)).mul
          (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable hg.aestronglyMeasurable)
    have hF_int : Integrable (fun w ↦ Complex.log (φ z w) * (g w : ℂ)) (volume.restrict S) :=
      integrableOn_log_mul_of_bounds hSm hg (hlog_meas z hz) hm
        (fun w hw ↦ h_lo w hw z hz) (fun w hw ↦ h_hi w hw z hz)
    have hF'_meas : AEStronglyMeasurable
        (fun w ↦ (φ' z w / φ z w) * (g w : ℂ)) (volume.restrict S) := by
      simp_rw [div_eq_mul_inv]
      exact ((hφ'_meas z hz).mul
        ((hφ_cont z hz).aestronglyMeasurable hSm).aemeasurable.inv.aestronglyMeasurable).mul
        (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable hg.aestronglyMeasurable)
    have h_bound : ∀ᵐ w ∂(volume.restrict S), ∀ u ∈ ball z δ,
        ‖(φ' u w / φ u w) * (g w : ℂ)‖ ≤ (C / m) * ‖(g w : ℂ)‖ := by
      filter_upwards [ae_restrict_mem hSm] with w hw u hu
      have hu' := hδ_sub hu
      rw [norm_mul, norm_div]
      exact mul_le_mul_of_nonneg_right
        (div_le_div₀ hC (h_dbound w hw u hu') hm (h_lo w hw u hu')) (norm_nonneg _)
    have h_deriv : ∀ᵐ w ∂(volume.restrict S), ∀ u ∈ ball z δ,
        HasDerivAt (fun x ↦ Complex.log (φ x w) * (g w : ℂ))
          ((φ' u w / φ u w) * (g w : ℂ)) u := by
      filter_upwards [ae_restrict_mem hSm] with w hw u hu
      have hu' := hδ_sub hu
      have h0 : HasDerivAt (fun x ↦ Complex.log (φ x w) * (g w : ℂ))
          ((φ u w)⁻¹ * φ' u w * (g w : ℂ)) u := by
        simpa [Function.comp_def] using
          ((Complex.hasDerivAt_log (h_slit w hw u hu')).comp u
            (h_diff w hw u hu')).mul_const (g w : ℂ)
      rwa [div_eq_inv_mul]
    obtain ⟨_, hd⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds z hδ0) hF_meas hF_int hF'_meas
      h_bound (by simpa only [Complex.norm_real] using hg.norm.const_mul (C / m)) h_deriv
    exact ((hd.const_mul (-(2 * Real.pi : ℂ)⁻¹)).differentiableAt).differentiableWithinAt
  exact (hdiff.analyticOnNhd isOpen_ball z₀ (mem_ball_self hr)).harmonicAt_re

private lemma harmonicAt_unitMul_newtonian {S : Set ℂ} (hSm : MeasurableSet S)
    {g : ℂ → ℝ} (hg : IntegrableOn g S) (α : ℂ) (hα : ‖α‖ = 1)
    {z₀ : ℂ} {r M : ℝ} (hr : 0 < r)
    (h_re : ∀ w ∈ S, ∀ z ∈ ball z₀ r, r ≤ (α * (w - z)).re)
    (h_hi : ∀ w ∈ S, ∀ z ∈ ball z₀ r, ‖w - z‖ ≤ M) :
    HarmonicAt (fun z ↦ ∫ w in S, planarNewtonianKernel (w - z) * g w) z₀ := by
  let φ : ℂ → ℂ → ℂ := fun z w ↦ α * (w - z)
  let φ' : ℂ → ℂ → ℂ := fun _ _ ↦ -α
  have hφ_cont : ∀ z ∈ ball z₀ r, ContinuousOn (φ z) S := fun z _ ↦
    (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
  have hφ'_meas : ∀ z, AEStronglyMeasurable (φ' z) (volume.restrict S) := fun _ ↦
    continuous_const.aestronglyMeasurable
  have h_slit : ∀ w ∈ S, ∀ z ∈ ball z₀ r, φ z w ∈ Complex.slitPlane :=
    fun w hw z hz ↦ Or.inl (lt_of_lt_of_le hr (h_re w hw z hz))
  have h_lo : ∀ w ∈ S, ∀ z ∈ ball z₀ r, r ≤ ‖φ z w‖ :=
    fun w hw z hz ↦ (h_re w hw z hz).trans (Complex.re_le_norm _)
  have h_hi' : ∀ w ∈ S, ∀ z ∈ ball z₀ r, ‖φ z w‖ ≤ M := fun w hw z hz ↦ by
    simpa [φ, hα] using h_hi w hw z hz
  have h_dbound : ∀ w ∈ S, ∀ z ∈ ball z₀ r, ‖φ' z w‖ ≤ 1 := fun _ _ _ _ ↦ by
    simp [φ', norm_neg, hα]
  have h_diff : ∀ w ∈ S, ∀ z ∈ ball z₀ r, HasDerivAt (fun u ↦ φ u w) (φ' z w) z :=
    fun w _ z _ ↦ by
      simpa [φ, φ'] using ((hasDerivAt_const z w).sub (hasDerivAt_id z)).const_mul α
  have hharm := harmonicAt_re_rotatedLogPotential hSm hg hr hr zero_le_one
    hφ_cont (fun z _ ↦ hφ'_meas z) h_slit h_lo h_hi' h_dbound h_diff
  refine (harmonicAt_congr_nhds (Filter.eventually_of_mem (Metric.ball_mem_nhds z₀ hr)
    fun z hz ↦ ?_)).1 hharm
  have hlog_m : AEStronglyMeasurable (fun w ↦ Complex.log (φ z w)) (volume.restrict S) :=
    ContinuousOn.aestronglyMeasurable
      (fun w hw ↦ (Complex.differentiableAt_log
        (h_slit w hw z hz)).continuousAt.comp_continuousWithinAt
        (hφ_cont z hz w hw)) hSm
  rw [re_rotatedLogPotential_eq hSm hg hlog_m hr
    (fun w hw ↦ h_lo w hw z hz) (fun w hw ↦ h_hi' w hw z hz)]
  refine setIntegral_congr_fun hSm fun w _ ↦ ?_
  have hnorm : ‖φ z w‖ = ‖w - z‖ := by simp [φ, hα]
  rw [planarNewtonianKernel_eq_of_norm_eq hnorm]

private lemma harmonicAt_re_reflectedLogPotential {f : ℂ → ℝ}
    (hf : IntegrableOn f (ball (0 : ℂ) 1)) {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) :
    HarmonicAt (fun z ↦ ∫ w in ball (0 : ℂ) 1,
      planarNewtonianKernel (1 - starRingEnd ℂ w * z) * f w) z₀ := by
  obtain ⟨r₀, hzr₀, hr₀1⟩ := exists_between (mem_ball_zero_iff.mp hz₀)
  set r : ℝ := (r₀ - ‖z₀‖) / 2
  have hr : 0 < r := half_pos (sub_pos.mpr hzr₀)
  have hm : 0 < 1 - r₀ := sub_pos.mpr hr₀1
  let φ : ℂ → ℂ → ℂ := fun z w ↦ 1 - starRingEnd ℂ w * z
  let φ' : ℂ → ℂ → ℂ := fun _ w ↦ -starRingEnd ℂ w
  have hφ_cont : ∀ z ∈ ball z₀ r, ContinuousOn (φ z) (ball (0 : ℂ) 1) := fun z _ ↦
    (continuous_const.sub (Complex.continuous_conj.mul continuous_const)).continuousOn
  have hφ'_meas : ∀ z, AEStronglyMeasurable (φ' z) (volume.restrict (ball 0 1)) := fun _ ↦
    Complex.continuous_conj.neg.aestronglyMeasurable
  have hz_r₀ : ∀ z ∈ ball z₀ r, ‖z‖ ≤ r₀ := fun z hz ↦ by
    have h1 : ‖z - z₀‖ < r := mem_ball_iff_norm.mp hz
    have h2 : ‖z‖ - ‖z₀‖ ≤ ‖z - z₀‖ := norm_sub_norm_le z z₀
    dsimp [r] at h1
    linarith
  have h_slit : ∀ w ∈ ball (0 : ℂ) 1, ∀ z ∈ ball z₀ r, φ z w ∈ Complex.slitPlane :=
    fun w hw z hz ↦ Or.inl <| by
      have hmul : ‖starRingEnd ℂ w * z‖ ≤ r₀ := by
        rw [norm_mul, Complex.norm_conj]
        nlinarith [norm_nonneg w, norm_nonneg z, (mem_ball_zero_iff.mp hw).le, hz_r₀ z hz]
      simp only [φ, Complex.sub_re, Complex.one_re]
      linarith [Complex.re_le_norm (starRingEnd ℂ w * z)]
  have h_lo : ∀ w ∈ ball (0 : ℂ) 1, ∀ z ∈ ball z₀ r, 1 - r₀ ≤ ‖φ z w‖ :=
    fun w hw z hz ↦ by
      have h1 := norm_sub_norm_le 1 (starRingEnd ℂ w * z)
      rw [norm_one, norm_mul, Complex.norm_conj] at h1
      nlinarith [norm_nonneg w, norm_nonneg z, (mem_ball_zero_iff.mp hw).le, hz_r₀ z hz]
  have h_hi : ∀ w ∈ ball (0 : ℂ) 1, ∀ z ∈ ball z₀ r, ‖φ z w‖ ≤ 2 :=
    fun w hw z hz ↦ (norm_sub_le 1 _).trans (by
      rw [norm_one, norm_mul, Complex.norm_conj]
      nlinarith [norm_nonneg w, norm_nonneg z, (mem_ball_zero_iff.mp hw).le, hz_r₀ z hz])
  have h_dbound : ∀ w ∈ ball (0 : ℂ) 1, ∀ z ∈ ball z₀ r, ‖φ' z w‖ ≤ 1 :=
    fun w hw _ _ ↦ by
      simpa [φ', norm_neg, Complex.norm_conj] using (mem_ball_zero_iff.mp hw).le
  have h_diff : ∀ w ∈ ball (0 : ℂ) 1, ∀ z ∈ ball z₀ r, HasDerivAt (fun u ↦ φ u w) (φ' z w) z :=
    fun w _ z _ ↦ by
      simpa [φ, φ'] using ((hasDerivAt_id z).const_mul (starRingEnd ℂ w)).const_sub 1
  have hharm := harmonicAt_re_rotatedLogPotential measurableSet_ball hf hr hm zero_le_one
    hφ_cont (fun z _ ↦ hφ'_meas z) h_slit h_lo h_hi h_dbound h_diff
  refine (harmonicAt_congr_nhds (Filter.eventually_of_mem (Metric.ball_mem_nhds z₀ hr)
    fun z hz ↦ ?_)).1 hharm
  have hlog_m : AEStronglyMeasurable (fun w ↦ Complex.log (φ z w)) (volume.restrict (ball 0 1)) :=
    ContinuousOn.aestronglyMeasurable
      (fun w hw ↦ (Complex.differentiableAt_log
        (h_slit w hw z hz)).continuousAt.comp_continuousWithinAt
        (hφ_cont z hz w hw)) measurableSet_ball
  exact re_rotatedLogPotential_eq measurableSet_ball hf hlog_m hm
    (fun w hw ↦ h_lo w hw z hz) (fun w hw ↦ h_hi w hw z hz)

private lemma harmonicAt_exterior_newtonian {g : ℂ → ℝ} (hg : IntegrableOn g (ball (0 : ℂ) 1))
    {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hg_zero : ∀ w ∈ ball (0 : ℂ) 1, w ∈ ball z₀ R₀ → g w = 0) :
    HarmonicAt (fun z ↦ ∫ w in ball (0 : ℂ) 1, planarNewtonianKernel (w - z) * g w) z₀ := by
  set δ : ℝ := R₀ / 4
  have hδ : 0 < δ := by positivity
  let B := ball (0 : ℂ) 1 \ ball z₀ R₀
  have hBm : MeasurableSet B := measurableSet_ball.diff measurableSet_ball
  let S₁ : Set ℂ := B ∩ {w | 2 * δ ≤ (w - z₀).re}
  let S₂ : Set ℂ := (B \ S₁) ∩ {w | (w - z₀).re ≤ -(2 * δ)}
  let S₃ : Set ℂ := ((B \ S₁) \ S₂) ∩ {w | 2 * δ ≤ (w - z₀).im}
  let S₄ : Set ℂ := ((B \ S₁) \ S₂) \ S₃
  have hS₁m : MeasurableSet S₁ :=
    hBm.inter (measurableSet_le measurable_const (by fun_prop))
  have hS₂m : MeasurableSet S₂ :=
    (hBm.diff hS₁m).inter (measurableSet_le (by fun_prop) measurable_const)
  have hS₃m : MeasurableSet S₃ :=
    ((hBm.diff hS₁m).diff hS₂m).inter (measurableSet_le measurable_const (by fun_prop))
  have hS₄m : MeasurableSet S₄ := ((hBm.diff hS₁m).diff hS₂m).diff hS₃m
  have hz₀1 : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
  have hM : ∀ w ∈ B, ∀ z ∈ ball z₀ δ, ‖w - z‖ ≤ 2 + δ := fun w hw z hz ↦ by
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw.1
    have hzd : ‖z‖ ≤ ‖z₀‖ + δ := by
      linarith [norm_sub_norm_le z z₀, mem_ball_iff_norm.mp hz]
    exact (norm_sub_le w z).trans (by linarith)
  have hlo_B : ∀ w ∈ B, ∀ z ∈ ball z₀ δ, 3 * δ ≤ ‖w - z‖ := fun w hw z hz ↦ by
    have hwR : R₀ ≤ ‖w - z₀‖ := by simpa [B, mem_ball, dist_eq_norm] using hw.2
    have hzd : ‖z - z₀‖ < δ := mem_ball_iff_norm.mp hz
    have h1 := norm_sub_norm_le (w - z₀) (z - z₀)
    rw [show (w - z₀) - (z - z₀) = w - z by ring] at h1
    dsimp [δ] at *; linarith
  have hH₁ : HarmonicAt (fun z ↦ ∫ w in S₁, planarNewtonianKernel (w - z) * g w) z₀ :=
    harmonicAt_unitMul_newtonian hS₁m (hg.mono_set (inter_subset_left.trans sdiff_subset))
      1 norm_one hδ
      (fun w hw z hz ↦ by
        simp only [one_mul, Complex.sub_re]
        have hzd : z.re - z₀.re ≤ δ :=
          (Complex.re_le_norm (z - z₀)).trans (mem_ball_iff_norm.mp hz).le
        have hre : 2 * δ ≤ w.re - z₀.re := by simpa [S₁] using hw.2
        linarith)
      (fun w hw z hz ↦ hM w hw.1 z hz)
  have hH₂ : HarmonicAt (fun z ↦ ∫ w in S₂, planarNewtonianKernel (w - z) * g w) z₀ :=
    harmonicAt_unitMul_newtonian hS₂m
      (hg.mono_set (inter_subset_left.trans (sdiff_subset.trans sdiff_subset)))
      (-1) (by simp) hδ
      (fun w hw z hz ↦ by
        simp only [neg_mul, one_mul, Complex.neg_re, Complex.sub_re]
        have h1 : (z₀ - z).re ≤ ‖z₀ - z‖ := Complex.re_le_norm (z₀ - z)
        have h2 : ‖z₀ - z‖ < δ := by rw [norm_sub_rev]; exact mem_ball_iff_norm.mp hz
        have hzd : z₀.re - z.re ≤ δ := by
          simpa only [Complex.sub_re] using h1.trans h2.le
        have hre : w.re - z₀.re ≤ -(2 * δ) := by simpa [S₂] using hw.2
        linarith)
      (fun w hw z hz ↦ hM w hw.1.1 z hz)
  have hH₃ : HarmonicAt (fun z ↦ ∫ w in S₃, planarNewtonianKernel (w - z) * g w) z₀ :=
    harmonicAt_unitMul_newtonian hS₃m
      (hg.mono_set (inter_subset_left.trans (sdiff_subset.trans (sdiff_subset.trans sdiff_subset))))
      (-Complex.I) (by simp) hδ
      (fun w hw z hz ↦ by
        have hzd : z.im - z₀.im ≤ δ :=
          (Complex.im_le_norm (z - z₀)).trans (mem_ball_iff_norm.mp hz).le
        have him : 2 * δ ≤ w.im - z₀.im := by simpa [S₃] using hw.2
        have hre_eq : (-Complex.I * (w - z)).re = w.im - z.im := by
          simp [Complex.sub_im]
        rw [hre_eq]
        linarith)
      (fun w hw z hz ↦ hM w hw.1.1.1 z hz)
  have hH₄ : HarmonicAt (fun z ↦ ∫ w in S₄, planarNewtonianKernel (w - z) * g w) z₀ :=
    harmonicAt_unitMul_newtonian hS₄m
      (hg.mono_set (sdiff_subset.trans (sdiff_subset.trans (sdiff_subset.trans sdiff_subset))))
      Complex.I Complex.norm_I hδ
      (fun w hw z hz ↦ by
        have hwB : w ∈ B := hw.1.1.1
        have hw1 : ¬ 2 * δ ≤ (w - z₀).re := fun h ↦ hw.1.1.2 ⟨hwB, h⟩
        have hw2 : ¬ (w - z₀).re ≤ -(2 * δ) := fun h ↦ hw.1.2 ⟨hw.1.1, h⟩
        have hw3 : ¬ 2 * δ ≤ (w - z₀).im := fun h ↦ hw.2 ⟨hw.1, h⟩
        have hre_abs : |(w - z₀).re| < 2 * δ := abs_lt.mpr ⟨not_le.mp hw2, not_le.mp hw1⟩
        have hw_dist : 4 * δ ≤ ‖w - z₀‖ := by
          have hR : R₀ ≤ ‖w - z₀‖ := by simpa [B, mem_ball, dist_eq_norm] using hwB.2
          dsimp [δ]; linarith
        have hsum_le : ‖w - z₀‖ ≤ |(w - z₀).re| + |(w - z₀).im| :=
          Complex.norm_le_abs_re_add_abs_im (w - z₀)
        have him_abs : 2 * δ < |(w - z₀).im| := by linarith
        have him_neg : (w - z₀).im ≤ -(2 * δ) := by
          cases abs_cases (w - z₀).im with
          | inl h => exact absurd (h.1 ▸ him_abs.le) hw3
          | inr h => linarith [h.1]
        have h1 : (z₀ - z).im ≤ ‖z₀ - z‖ := Complex.im_le_norm (z₀ - z)
        have h2 : ‖z₀ - z‖ < δ := by rw [norm_sub_rev]; exact mem_ball_iff_norm.mp hz
        have hzd : z₀.im - z.im ≤ δ := by
          simpa only [Complex.sub_im] using h1.trans h2.le
        have him' : w.im - z₀.im ≤ -(2 * δ) := by simpa only [Complex.sub_im] using him_neg
        simp only [Complex.I_mul_re, Complex.sub_im]; linarith)
      (fun w hw z hz ↦ hM w hw.1.1.1 z hz)
  have hharm_sum : HarmonicAt (fun z ↦
      (((∫ w in S₁, planarNewtonianKernel (w - z) * g w) +
        (∫ w in S₂, planarNewtonianKernel (w - z) * g w)) +
        (∫ w in S₃, planarNewtonianKernel (w - z) * g w)) +
        (∫ w in S₄, planarNewtonianKernel (w - z) * g w)) z₀ :=
    ((hH₁.add hH₂).add hH₃).add hH₄
  refine (harmonicAt_congr_nhds (Filter.eventually_of_mem (Metric.ball_mem_nhds z₀ hδ)
    fun z hz ↦ ?_)).1 hharm_sum
  have h_all : ∀ T : Set ℂ, MeasurableSet T → T ⊆ B →
      IntegrableOn (fun w ↦ planarNewtonianKernel (w - z) * g w) T :=
    fun T hTm hT ↦ by
      have hgT : IntegrableOn g T := hg.mono_set (hT.trans sdiff_subset)
      have hcontT : ContinuousOn (fun w ↦ planarNewtonianKernel (w - z)) T := fun w hwT ↦ by
        have hwne : w ≠ z := sub_ne_zero.mp (norm_pos_iff.mp (lt_of_lt_of_le (by positivity)
          (hlo_B w (hT hwT) z hz)))
        exact (contDiffAt_planarNewtonianKernel_sub (n := 0) hwne).continuousAt.continuousWithinAt
      refine (hgT.norm.const_mul
        ((2 * Real.pi)⁻¹ * (|Real.log (2 + δ)| + |Real.log (3 * δ)|))).mono'
        ((hcontT.aestronglyMeasurable hTm).mul hgT.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem hTm] with w hwT
      have hwB := hT hwT
      have hlo := hlo_B w hwB z hz
      have hhi := hM w hwB z hz
      have hlog : |Real.log ‖w - z‖| ≤ |Real.log (2 + δ)| + |Real.log (3 * δ)| := by
        rw [abs_le]; constructor
        · have h1 : Real.log (3 * δ) ≤ Real.log ‖w - z‖ := Real.log_le_log (by positivity) hlo
          have h2 : -|Real.log (3 * δ)| ≤ Real.log (3 * δ) := neg_abs_le (Real.log (3 * δ))
          have h3 : 0 ≤ |Real.log (2 + δ)| := abs_nonneg (Real.log (2 + δ))
          linarith
        · have h1 : Real.log ‖w - z‖ ≤ Real.log (2 + δ) :=
            Real.log_le_log (lt_of_lt_of_le (by positivity) hlo) hhi
          have h2 : Real.log (2 + δ) ≤ |Real.log (2 + δ)| := le_abs_self (Real.log (2 + δ))
          have h3 : 0 ≤ |Real.log (3 * δ)| := abs_nonneg (Real.log (3 * δ))
          linarith
      simp only [planarNewtonianKernel_def, Real.norm_eq_abs, abs_mul,
        abs_neg, abs_inv, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      gcongr
  have hS₁₂ : Disjoint S₁ S₂ := disjoint_sdiff_self_right.mono_right inter_subset_left
  have hS₂₃ : Disjoint S₂ S₃ := disjoint_sdiff_self_right.mono_right inter_subset_left
  have hS₁₃ : Disjoint S₁ S₃ :=
    disjoint_sdiff_self_right.mono_right (inter_subset_left.trans sdiff_subset)
  have hS₃_disj : Disjoint (S₁ ∪ S₂) S₃ := disjoint_union_left.mpr ⟨hS₁₃, hS₂₃⟩
  have hS₁₄ : Disjoint S₁ S₄ :=
    disjoint_sdiff_self_right.mono_right (sdiff_subset.trans sdiff_subset)
  have hS₂₄ : Disjoint S₂ S₄ := disjoint_sdiff_self_right.mono_right sdiff_subset
  have hS₃₄ : Disjoint S₃ S₄ := disjoint_sdiff_self_right
  have hS₄_disj : Disjoint ((S₁ ∪ S₂) ∪ S₃) S₄ :=
    disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hS₁₄, hS₂₄⟩, hS₃₄⟩
  have hunion : ((S₁ ∪ S₂) ∪ S₃) ∪ S₄ = B := by
    rw [union_assoc (S₁ ∪ S₂),
      show S₃ ∪ S₄ = (B \ S₁) \ S₂ from Set.union_sdiff_cancel inter_subset_left,
      union_assoc S₁,
      show S₂ ∪ (B \ S₁) \ S₂ = B \ S₁ from Set.union_sdiff_cancel inter_subset_left]
    exact Set.union_sdiff_cancel inter_subset_left
  have hSub₁ : S₁ ⊆ B := inter_subset_left
  have hSub₂ : S₂ ⊆ B := inter_subset_left.trans sdiff_subset
  have hSub₃ : S₃ ⊆ B := inter_subset_left.trans (sdiff_subset.trans sdiff_subset)
  have hSub₄ : S₄ ⊆ B := sdiff_subset.trans (sdiff_subset.trans sdiff_subset)
  have hB_int : IntegrableOn (fun w ↦ planarNewtonianKernel (w - z) * g w) B := by
    have hsum_int : IntegrableOn (fun w ↦ planarNewtonianKernel (w - z) * g w)
        (((S₁ ∪ S₂) ∪ S₃) ∪ S₄) :=
      (((h_all S₁ hS₁m hSub₁).union (h_all S₂ hS₂m hSub₂)).union (h_all S₃ hS₃m hSub₃)).union
        (h_all S₄ hS₄m hSub₄)
    rwa [hunion] at hsum_int
  have hB_eq : ∫ w in B, planarNewtonianKernel (w - z) * g w =
      (((∫ w in S₁, planarNewtonianKernel (w - z) * g w) +
        (∫ w in S₂, planarNewtonianKernel (w - z) * g w)) +
        (∫ w in S₃, planarNewtonianKernel (w - z) * g w)) +
        (∫ w in S₄, planarNewtonianKernel (w - z) * g w) := by
    conv_lhs =>
      rw [← hunion,
        MeasureTheory.setIntegral_union hS₄_disj hS₄m
          (((h_all S₁ hS₁m hSub₁).union (h_all S₂ hS₂m hSub₂)).union (h_all S₃ hS₃m hSub₃))
          (h_all S₄ hS₄m hSub₄),
        MeasureTheory.setIntegral_union hS₃_disj hS₃m
          ((h_all S₁ hS₁m hSub₁).union (h_all S₂ hS₂m hSub₂)) (h_all S₃ hS₃m hSub₃),
        MeasureTheory.setIntegral_union hS₁₂ hS₂m (h_all S₁ hS₁m hSub₁) (h_all S₂ hS₂m hSub₂)]
  have hInner_zero : ∫ w in ball (0 : ℂ) 1 ∩ ball z₀ R₀,
      planarNewtonianKernel (w - z) * g w = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun w hw ↦ ?_
    simp [hg_zero w hw.1 hw.2]
  have hBall_split : ball (0 : ℂ) 1 ∩ ball z₀ R₀ ∪ B = ball (0 : ℂ) 1 :=
    Set.inter_union_sdiff (ball (0 : ℂ) 1) (ball z₀ R₀)
  have hInner_int : IntegrableOn (fun w ↦ planarNewtonianKernel (w - z) * g w)
      (ball (0 : ℂ) 1 ∩ ball z₀ R₀) := by
    refine (integrableOn_zero (μ := volume) (s := ball (0 : ℂ) 1 ∩ ball z₀ R₀)).congr_fun
      (fun w hw ↦ by simp [hg_zero w hw.1 hw.2]) (measurableSet_ball.inter measurableSet_ball)
  rw [← hBall_split, MeasureTheory.setIntegral_union disjoint_inf_sdiff hBm hInner_int hB_int,
    hInner_zero, zero_add, hB_eq]

private lemma contDiffAt_and_laplacian_greenPotentialUnitDisk_eq_neg {f : ℂ → ℝ} {p : ℝ}
    (hp : 1 < p) (hf_lp : MemLp f (ENNReal.ofReal p) (volume.restrict (ball (0 : ℂ) 1)))
    (hf_c2 : ContDiffOn ℝ 2 f (ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ContDiffAt ℝ 2 (greenPotentialUnitDisk f) z ∧ Δ (greenPotentialUnitDisk f) z = -f z := by
  have hf1 : IntegrableOn f (ball (0 : ℂ) 1) := integrableOn_of_memLp_ball hp hf_lp
  set R₀ : ℝ := (1 - ‖z‖) / 2
  have hR₀ : 0 < R₀ := half_pos (sub_pos.mpr (mem_ball_zero_iff.mp hz))
  have h_sub_ball : closedBall z R₀ ⊆ ball (0 : ℂ) 1 := fun w hw ↦ by
    rw [mem_closedBall, dist_eq_norm] at hw
    rw [mem_ball_zero_iff]
    have h1 : ‖w‖ ≤ ‖z‖ + ‖w - z‖ := by
      simpa using norm_add_le z (w - z)
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    dsimp [R₀] at hw
    linarith
  let χ : ContDiffBump z :=
    { rIn := R₀ / 2
      rOut := R₀
      rIn_pos := half_pos hR₀
      rIn_lt_rOut := half_lt_self hR₀ }
  let φ : ℂ → ℝ := fun w ↦ χ w * f w
  let g : ℂ → ℝ := fun w ↦ (1 - χ w) * f w
  have hχ_c2 : ContDiff ℝ 2 (χ : ℂ → ℝ) := χ.contDiff
  have hφ_c2 : ContDiff ℝ 2 φ := by
    rw [contDiff_iff_contDiffAt]; intro w
    by_cases hw : w ∈ ball (0 : ℂ) 1
    · exact (hχ_c2.contDiffAt).mul ((hf_c2 w hw).contDiffAt (isOpen_ball.mem_nhds hw))
    · have hev : φ =ᶠ[𝓝 w] 0 := by
        have hopen : (closedBall z R₀)ᶜ ∈ 𝓝 w :=
          isClosed_closedBall.isOpen_compl.mem_nhds fun hc ↦ hw (h_sub_ball hc)
        filter_upwards [hopen] with y hy
        have hnot : y ∉ tsupport (χ : ℂ → ℝ) := by
          rw [χ.tsupport_eq]; exact hy
        simp [φ, image_eq_zero_of_notMem_tsupport hnot]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hφ_supp : tsupport φ ⊆ closedBall z R₀ := by
    have hsub : tsupport (fun w ↦ (χ : ℂ → ℝ) w * f w) ⊆ tsupport (χ : ℂ → ℝ) :=
      tsupport_mul_subset_left (f := (χ : ℂ → ℝ)) (g := f)
    simpa only [φ, χ.tsupport_eq] using hsub
  have hφ_comp : HasCompactSupport φ := χ.hasCompactSupport.mul_right
  let u₁ : ℂ → ℝ := fun x ↦ ∫ w in ball (0 : ℂ) 1, planarNewtonianKernel (w - x) * φ w
  let u₂ : ℂ → ℝ := fun x ↦ ∫ w in ball (0 : ℂ) 1, planarNewtonianKernel (w - x) * g w
  let u₃ : ℂ → ℝ := fun x ↦
    ∫ w in ball (0 : ℂ) 1, planarNewtonianKernel (1 - starRingEnd ℂ w * x) * f w
  have hu₁_eq : u₁ =
      MeasureTheory.convolution planarNewtonianKernel φ
        (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
    ext x
    have hfull : (∫ w in ball (0 : ℂ) 1, planarNewtonianKernel (w - x) * φ w) =
        ∫ w, planarNewtonianKernel (w - x) * φ w := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) fun w hw ↦ ?_
      have hnot : w ∉ tsupport φ := fun ht ↦ hw (h_sub_ball (hφ_supp ht))
      simp [image_eq_zero_of_notMem_tsupport hnot]
    calc u₁ x
        = ∫ w, planarNewtonianKernel (w - x) * φ w := hfull
      _ = ∫ t, planarNewtonianKernel (x - t) * φ t :=
          integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by
            dsimp only
            rw [planarNewtonianKernel_sub_comm])
      _ = MeasureTheory.convolution planarNewtonianKernel φ
            (ContinuousLinearMap.lsmul ℝ ℝ) volume x := by
          rw [MeasureTheory.convolution_eq_swap (L := ContinuousLinearMap.lsmul ℝ ℝ)]
          simp [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have hu₁_c2 : ContDiffAt ℝ 2 u₁ z := by
    rw [hu₁_eq]; exact (contDiff_planarNewtonianKernel_convolution hφ_c2 hφ_comp).contDiffAt
  have hu₁_lap : Δ u₁ z = -φ z := by
    rw [hu₁_eq, laplacian_planarNewtonianKernel_convolution hφ_c2 hφ_comp, Pi.neg_apply]
  have hg_int : IntegrableOn g (ball (0 : ℂ) 1) := by
    refine (hf1.norm.const_mul 2).mono'
      ((by fun_prop : Continuous fun w ↦ (1 - χ w)).aestronglyMeasurable.mul
        hf1.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with w _
    rw [Real.norm_eq_abs, abs_mul]
    have h01 : 0 ≤ χ w ∧ χ w ≤ 1 := ⟨χ.nonneg, χ.le_one⟩
    have habs : |1 - χ w| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    exact mul_le_mul_of_nonneg_right habs (abs_nonneg _)
  have hg_zero : ∀ w ∈ ball (0 : ℂ) 1, w ∈ ball z (R₀ / 2) → g w = 0 := fun w _ hw ↦ by
    have h1 : χ w = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hw)
    simp [g, h1]
  have hu₂_harm : HarmonicAt u₂ z :=
    harmonicAt_exterior_newtonian hg_int hz (half_pos hR₀) hg_zero
  have hu₃_harm : HarmonicAt u₃ z := harmonicAt_re_reflectedLogPotential hf1 hz
  have hsplit_eq : greenPotentialUnitDisk f =ᶠ[𝓝 z] fun x ↦ u₁ x + u₂ x - u₃ x := by
    filter_upwards [isOpen_ball.mem_nhds hz] with x hx
    have hφ_int : IntegrableOn (fun w ↦ planarNewtonianKernel (w - x) * φ w) (ball (0 : ℂ) 1) := by
      have hφ_lp : MemLp φ (ENNReal.ofReal p) (volume.restrict (ball (0 : ℂ) 1)) := by
        refine hf_lp.norm.mono' hφ_c2.continuous.aestronglyMeasurable ?_
        filter_upwards with w
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _)
          (abs_le.mpr ⟨by linarith [χ.nonneg (x := w)], χ.le_one⟩)
      simpa only [mul_comm] using integrableOn_planarNewtonianKernel_sub_mul hp hφ_lp x
    have hg_lp : MemLp g (ENNReal.ofReal p) (volume.restrict (ball (0 : ℂ) 1)) := by
      refine hf_lp.norm.mono'
        ((continuous_const.sub χ.continuous).aestronglyMeasurable.mul
          hf_lp.aestronglyMeasurable) ?_
      filter_upwards with w
      rw [Real.norm_eq_abs, abs_mul]
      have h01 : 0 ≤ χ w ∧ χ w ≤ 1 := ⟨χ.nonneg, χ.le_one⟩
      have habs : |1 - χ w| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      exact mul_le_of_le_one_left (abs_nonneg _) habs
    have hg_int_x : IntegrableOn (fun w ↦ planarNewtonianKernel (w - x) * g w)
        (ball (0 : ℂ) 1) := by
      simpa only [mul_comm] using integrableOn_planarNewtonianKernel_sub_mul hp hg_lp x
    have hf_int_x : IntegrableOn (fun w ↦ planarNewtonianKernel (w - x) * f w)
        (ball (0 : ℂ) 1) := by
      simpa only [mul_comm] using integrableOn_planarNewtonianKernel_sub_mul hp hf_lp x
    have hr_int_x : IntegrableOn (fun w ↦ planarNewtonianKernel (1 - starRingEnd ℂ w * x) * f w)
        (ball (0 : ℂ) 1) := by
      convert integrableOn_reflected_planarNewtonianKernel_mul hp hf_lp
        (ball_subset_closedBall hx) using 2 with w
      rw [planarNewtonianKernel_eq_of_norm_eq (Complex.norm_one_sub_conj_mul_comm x w)]
    rw [greenPotentialUnitDisk_def]
    have hsub1 : (∫ w in ball (0 : ℂ) 1, planarGreenKernel x w * f w) =
        (∫ w in ball (0 : ℂ) 1, planarNewtonianKernel (w - x) * f w) -
          (∫ w in ball (0 : ℂ) 1, planarNewtonianKernel (1 - starRingEnd ℂ w * x) * f w) := by
      rw [← integral_sub hf_int_x hr_int_x]
      refine setIntegral_congr_fun measurableSet_ball fun w _ ↦ ?_
      rw [planarGreenKernel_def, planarNewtonianKernel_sub_comm w x,
        planarNewtonianKernel_eq_of_norm_eq (Complex.norm_one_sub_conj_mul_comm x w)]
      ring
    have hadd1 : (∫ w in ball (0 : ℂ) 1, planarNewtonianKernel (w - x) * f w) = u₁ x + u₂ x := by
      rw [← integral_add hφ_int hg_int_x]
      refine setIntegral_congr_fun measurableSet_ball fun w _ ↦ ?_
      dsimp [φ, g]; ring
    rw [hsub1, hadd1]
  refine ⟨((hu₁_c2.add hu₂_harm.1).sub hu₃_harm.1).congr_of_eventuallyEq hsplit_eq, ?_⟩
  rw [(laplacian_congr_nhds hsplit_eq).eq_of_nhds]
  change Δ ((fun x ↦ u₁ x + u₂ x) - u₃) z = -f z
  rw [(hu₁_c2.add hu₂_harm.1).laplacian_sub hu₃_harm.1]
  change Δ (u₁ + u₂) z - Δ u₃ z = -f z
  rw [hu₁_c2.laplacian_add hu₂_harm.1, hu₁_lap, hu₂_harm.2.self_of_nhds, hu₃_harm.2.self_of_nhds]
  have hχz : χ z = 1 := χ.one_of_mem_closedBall (mem_closedBall_self (half_pos hR₀).le)
  simp [φ, hχz]

/-- **`C²` regularity of the unit-disk Dirichlet Green potential.**
If `f : ℂ → ℝ` is in `L^p(ball 0 1)` (`1 < p`) and `C²` on `ball 0 1`, then
`PaperLib.PDE.PlanarPoisson.greenPotentialUnitDisk f` is `C²` at every `z ∈ ball 0 1`. -/
theorem contDiffAt_greenPotentialUnitDisk {f : ℂ → ℝ} {p : ℝ} (hp : 1 < p)
    (hf_lp : MemLp f (ENNReal.ofReal p) (volume.restrict (ball (0 : ℂ) 1)))
    (hf_c2 : ContDiffOn ℝ 2 f (ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ContDiffAt ℝ 2 (greenPotentialUnitDisk f) z :=
  (contDiffAt_and_laplacian_greenPotentialUnitDisk_eq_neg hp hf_lp hf_c2 hz).1

/-- **Poisson equation for the unit-disk Dirichlet Green potential.**
If `f : ℂ → ℝ` is in `L^p(ball 0 1)` (`1 < p`) and `C²` on `ball 0 1`, then the Euclidean
Laplacian of `PaperLib.PDE.PlanarPoisson.greenPotentialUnitDisk f` at every `z ∈ ball 0 1`
equals `-f z`. -/
theorem laplacian_greenPotentialUnitDisk_eq_neg {f : ℂ → ℝ} {p : ℝ} (hp : 1 < p)
    (hf_lp : MemLp f (ENNReal.ofReal p) (volume.restrict (ball (0 : ℂ) 1)))
    (hf_c2 : ContDiffOn ℝ 2 f (ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Δ (greenPotentialUnitDisk f) z = -f z :=
  (contDiffAt_and_laplacian_greenPotentialUnitDisk_eq_neg hp hf_lp hf_c2 hz).2

/-- Negated Dirichlet Green potential `H(z) = ∫_{B_1} (-G_D(z, w)) f(w) dw` solving
`+Δ H = f` on the open unit disk `ball 0 1`. -/
theorem laplacian_neg_greenPotentialUnitDisk {f : ℂ → ℝ} {p : ℝ} (hp : 1 < p)
    (hf_lp : MemLp f (ENNReal.ofReal p) (volume.restrict (ball (0 : ℂ) 1)))
    (hf_c2 : ContDiffOn ℝ 2 f (ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Δ (fun x ↦ -greenPotentialUnitDisk f x) z = f z := by
  have h_eq : (fun x ↦ -greenPotentialUnitDisk f x) = greenPotentialUnitDisk (-f) := by
    ext x
    rw [greenPotentialUnitDisk_def, greenPotentialUnitDisk_def, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_ball fun w _ ↦ ?_
    simp [mul_neg]
  rw [h_eq, laplacian_greenPotentialUnitDisk_eq_neg hp hf_lp.neg hf_c2.neg hz]
  simp

/-- Non-vacuity witness for `laplacian_neg_greenPotentialUnitDisk` at the origin `z = 0`:
for the constant unit source `f ≡ 1`, `Δ(-greenPotentialUnitDisk 1) 0 = 1`. -/
private theorem exists_disk_greenPotential_poisson_witness :
    Δ (fun z ↦ -greenPotentialUnitDisk (fun _ ↦ (1 : ℝ)) z) 0 = 1 := by
  have hp : (1 : ℝ) < 2 := by norm_num
  have : Fact (volume (ball (0 : ℂ) 1) < ⊤) := ⟨measure_ball_lt_top⟩
  have hmem : MemLp (fun _ : ℂ ↦ (1 : ℝ)) (ENNReal.ofReal 2) (volume.restrict (ball (0 : ℂ) 1)) :=
    memLp_const 1
  have hc2 : ContDiffOn ℝ 2 (fun _ : ℂ ↦ (1 : ℝ)) (ball (0 : ℂ) 1) := contDiffOn_const
  exact laplacian_neg_greenPotentialUnitDisk hp hmem hc2 (mem_ball_self zero_lt_one)

end PaperLib.PDE.DiskGreen
