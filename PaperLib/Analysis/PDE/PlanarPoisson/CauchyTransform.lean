/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import TauCeti.Analysis.Complex.Wirtinger.Basic

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Calculus.FDeriv.OfReal
import TauCeti.Analysis.Complex.CauchyKernel
import TauCeti.Analysis.Complex.Pompeiu.Basic
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Wirtinger Gradient Recovery, Planar Cauchy Bounds, and Smooth-Cutoff Estimates

This module develops real gradient recovery and `C^{m+1}` jet bounds from complex-linear Wirtinger
derivatives, `L^p → L^∞` (`2 < p < ∞`) and `p = 4` bounds for the planar Cauchy transform,
Lipschitz–exponential mean-value inequalities and uniform compact decay, and global `C^m` bounds
for translated smooth-cutoff Cauchy convolutions on disks.

## Main declarations

* `PaperLib.PDE.PlanarPoisson.wirtingerGradientRecoveryCLM`: the bounded `ℝ`-linear operator
  `Λ : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)` given by `Λ w h = 2 * (w * h).re` (`‖Λ‖ ≤ 2`).
* `PaperLib.PDE.PlanarPoisson.fderiv_eq_two_mul_re_wirtingerDeriv_mul`,
  `PaperLib.PDE.PlanarPoisson.fderiv_eq_wirtingerGradientRecoveryCLM`,
  `PaperLib.PDE.PlanarPoisson.norm_fderiv_le_two_mul_norm_wirtingerDeriv`,
  `PaperLib.PDE.PlanarPoisson.contDiffOn_succ_of_contDiffOn_wirtingerDeriv`,
  `PaperLib.PDE.PlanarPoisson.norm_iteratedFDeriv_succ_le_two_mul_wirtingerDeriv`: real gradient
  recovery and `C^{m+1}` derivative bounds from `∂_z U`.
* `PaperLib.PDE.PlanarPoisson.norm_setIntegral_div_sub_le_of_subset_ball`,
  `PaperLib.PDE.PlanarPoisson.norm_setIntegral_div_sub_le_of_mem_closedBall_l4`: Cauchy transform
  `L^p → L^∞` bound (`2 < p < ∞`) and `p = 4` specialization.
* `PaperLib.PDE.PlanarPoisson.exp_le_div_mul_setIntegral_ball_of_norm_fderiv_le`,
  `PaperLib.PDE.PlanarPoisson.tendstoUniformlyOn_exp_zero_of_isCompact`: Lipschitz–exponential
  mean-value bound and uniform compact decay.
* `PaperLib.PDE.PlanarPoisson.contDiff_cutoff_cauchy_integral`: translated smooth-cutoff Cauchy
  convolution `C^m` estimate on `closedBall 0 R`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set TauCeti
open scoped ComplexConjugate ContDiff Convolution ENNReal Real Topology

namespace PaperLib.PDE.PlanarPoisson

/-! ### Real gradient recovery and `C^{m+1}` bounds from Wirtinger derivatives -/

/-- Bounded `ℝ`-linear operator `Λ : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)` recovering the real Fréchet differential
of a real-valued function from its complex-linear Wirtinger derivative via
`Λ w h = 2 * (w * h).re`. -/
def wirtingerGradientRecoveryCLM : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) :=
  (2 : ℝ) • ((ContinuousLinearMap.compL ℝ ℂ ℂ ℝ Complex.reCLM).comp
    (ContinuousLinearMap.mul ℝ ℂ))

/-- Defining formula for `PaperLib.PDE.PlanarPoisson.wirtingerGradientRecoveryCLM`. -/
theorem wirtingerGradientRecoveryCLM_def :
    wirtingerGradientRecoveryCLM =
      (2 : ℝ) • ((ContinuousLinearMap.compL ℝ ℂ ℂ ℝ Complex.reCLM).comp
        (ContinuousLinearMap.mul ℝ ℂ)) := by
  rfl

@[simp]
theorem wirtingerGradientRecoveryCLM_apply (w h : ℂ) :
    wirtingerGradientRecoveryCLM w h = 2 * (w * h).re := by
  simp [wirtingerGradientRecoveryCLM_def]

theorem norm_wirtingerGradientRecoveryCLM_le : ‖wirtingerGradientRecoveryCLM‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ two_pos.le fun w ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
  rw [wirtingerGradientRecoveryCLM_apply, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((Complex.abs_re_le_norm (w * h)).trans_eq (norm_mul w h)) two_pos.le

/-- **Real gradient recovery from Wirtinger derivatives (directional form).**
For `U : ℂ → ℝ` real-differentiable at `z` and `W z = ∂_z U(z)`,
`fderiv ℝ U z h = 2 * (W z * h).re`. -/
theorem fderiv_eq_two_mul_re_wirtingerDeriv_mul {U : ℂ → ℝ} {z : ℂ}
    (hU : DifferentiableAt ℝ U z) (h : ℂ) :
    fderiv ℝ U z h = 2 * (wirtingerDeriv (fun w ↦ (U w : ℂ)) z 1 * h).re := by
  have hfd_eq : fderiv ℝ (fun w ↦ (U w : ℂ)) z h = (fderiv ℝ U z h : ℂ) :=
    DFunLike.congr_fun (Complex.ofRealCLM.hasFDerivAt.comp z hU.hasFDerivAt).fderiv h
  have hc := fderiv_apply_eq_smul_wirtingerDeriv_add_smul_conjWirtingerDeriv
    (f := fun w ↦ (U w : ℂ)) z h
  rw [hfd_eq, conjWirtingerDeriv_ofReal_comp_apply] at hc
  have hre := congrArg Complex.re hc
  simp only [Complex.ofReal_re, smul_eq_mul, Complex.add_re, Complex.mul_re,
    Complex.conj_re, Complex.conj_im] at hre
  rw [hre]
  simp only [Complex.mul_re]
  ring

/-- For `U : ℂ → ℝ` real-differentiable at `z`, `fderiv ℝ U z = Λ (∂_z U(z))`. -/
theorem fderiv_eq_wirtingerGradientRecoveryCLM {U : ℂ → ℝ} {z : ℂ}
    (hU : DifferentiableAt ℝ U z) :
    fderiv ℝ U z = wirtingerGradientRecoveryCLM (wirtingerDeriv (fun w ↦ (U w : ℂ)) z 1) := by
  ext h
  rw [wirtingerGradientRecoveryCLM_apply]
  exact fderiv_eq_two_mul_re_wirtingerDeriv_mul hU h

/-- **Operator-norm gradient bound from Wirtinger derivatives.**
For `U : ℂ → ℝ` real-differentiable at `z`, `‖fderiv ℝ U z‖ ≤ 2 * ‖∂_z U(z)‖`. -/
theorem norm_fderiv_le_two_mul_norm_wirtingerDeriv {U : ℂ → ℝ} {z : ℂ}
    (hU : DifferentiableAt ℝ U z) :
    ‖fderiv ℝ U z‖ ≤ 2 * ‖wirtingerDeriv (fun w ↦ (U w : ℂ)) z 1‖ := by
  rw [fderiv_eq_wirtingerGradientRecoveryCLM hU]
  exact (wirtingerGradientRecoveryCLM.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right norm_wirtingerGradientRecoveryCLM_le (norm_nonneg _))

/-- **`C^{m+1}` regularity recovery from Wirtinger derivatives.**
If `Ω ⊆ ℂ` is open, `U : ℂ → ℝ` is `ℝ`-differentiable on `Ω`, and
`W z = ∂_z U(z)` is `C^m` on `Ω`, then `U` is `C^{m+1}` on `Ω`. -/
theorem contDiffOn_succ_of_contDiffOn_wirtingerDeriv {U : ℂ → ℝ} {Ω : Set ℂ} {m : ℕ}
    (hΩ : IsOpen Ω) (hU : DifferentiableOn ℝ U Ω)
    (hW : ContDiffOn ℝ m (fun z ↦ wirtingerDeriv (fun w ↦ (U w : ℂ)) z 1) Ω) :
    ContDiffOn ℝ (m + 1 : ℕ) U Ω := by
  have h1 : ContDiffOn ℝ ((m : ℕ∞ω) + 1) U Ω := by
    rw [contDiffOn_succ_iff_fderiv_of_isOpen hΩ]
    refine ⟨hU, by simp, ?_⟩
    have hcomp : ContDiffOn ℝ m
        (fun z ↦ wirtingerGradientRecoveryCLM (wirtingerDeriv (fun w ↦ (U w : ℂ)) z 1)) Ω :=
      wirtingerGradientRecoveryCLM.contDiff.comp_contDiffOn hW
    exact hcomp.congr fun z hz ↦
      fderiv_eq_wirtingerGradientRecoveryCLM (hU.differentiableAt (hΩ.mem_nhds hz))
  simpa using h1

/-- **Higher jet norm bound from Wirtinger derivatives.**
Under the hypotheses of `contDiffOn_succ_of_contDiffOn_wirtingerDeriv`, for every `j ≤ m` and
`z ∈ Ω`, `‖iteratedFDeriv ℝ (j + 1) U z‖ ≤ 2 * ‖iteratedFDeriv ℝ j W z‖`. -/
theorem norm_iteratedFDeriv_succ_le_two_mul_wirtingerDeriv {U : ℂ → ℝ} {Ω : Set ℂ} {m j : ℕ}
    (hΩ : IsOpen Ω) (hU : DifferentiableOn ℝ U Ω)
    (hW : ContDiffOn ℝ m (fun z ↦ wirtingerDeriv (fun w ↦ (U w : ℂ)) z 1) Ω)
    (hj : j ≤ m) {z : ℂ} (hz : z ∈ Ω) :
    ‖iteratedFDeriv ℝ (j + 1) U z‖ ≤
      2 * ‖iteratedFDeriv ℝ j (fun w ↦ wirtingerDeriv (fun ζ ↦ (U ζ : ℂ)) w 1) z‖ := by
  let W : ℂ → ℂ := fun w ↦ wirtingerDeriv (fun ζ ↦ (U ζ : ℂ)) w 1
  have heq : fderiv ℝ U =ᶠ[𝓝 z] wirtingerGradientRecoveryCLM ∘ W := by
    filter_upwards [hΩ.mem_nhds hz] with w hw
    exact fderiv_eq_wirtingerGradientRecoveryCLM (hU.differentiableAt (hΩ.mem_nhds hw))
  have hWz : ContDiffAt ℝ m W z := hW.contDiffAt (hΩ.mem_nhds hz)
  have hiter_eq : iteratedFDeriv ℝ j (fderiv ℝ U) z =
      iteratedFDeriv ℝ j (wirtingerGradientRecoveryCLM ∘ W) z := by
    rw [← iteratedFDerivWithin_univ, ← iteratedFDerivWithin_univ]
    exact Filter.EventuallyEq.iteratedFDerivWithin_eq
      (nhdsWithin_le_nhds heq) (heq.eq_of_nhds) j
  calc ‖iteratedFDeriv ℝ (j + 1) U z‖
      = ‖iteratedFDeriv ℝ j (fderiv ℝ U) z‖ := norm_iteratedFDeriv_fderiv.symm
    _ = ‖iteratedFDeriv ℝ j (wirtingerGradientRecoveryCLM ∘ W) z‖ := by rw [hiter_eq]
    _ ≤ ‖wirtingerGradientRecoveryCLM‖ * ‖iteratedFDeriv ℝ j W z‖ :=
        wirtingerGradientRecoveryCLM.norm_iteratedFDeriv_comp_left hWz (Nat.cast_le.mpr hj)
    _ ≤ 2 * ‖iteratedFDeriv ℝ j W z‖ :=
        mul_le_mul_of_nonneg_right norm_wirtingerGradientRecoveryCLM_le (norm_nonneg _)

/-! ### Cauchy transform `L^p → L^∞` bound and Lipschitz–exponential decay -/

/-- **Planar Cauchy transform `L^p → L^∞` bound (`2 < p < ∞`).**
For `E ⊆ ball z R₀` measurable (`R₀ > 0`), `2 < p`, conjugate exponent `q = Real.conjExponent p`,
and `f ∈ L^p(E)`, `‖∫ w in E, f w / (z - w)‖` is bounded by
`(2 * π * R₀ ^ (2 - q) / (2 - q)) ^ (1 / q) * (∫ w in E, ‖f w‖ ^ p) ^ (1 / p)`. -/
theorem norm_setIntegral_div_sub_le_of_subset_ball {f : ℂ → ℂ} {E : Set ℂ} {z : ℂ}
    {p R₀ : ℝ} (hE : MeasurableSet E) (hp : 2 < p) (hR₀ : 0 < R₀) (hsub : E ⊆ ball z R₀)
    (hf : MemLp f (ENNReal.ofReal p) (volume.restrict E)) :
    ‖∫ w in E, f w / (z - w)‖ ≤
      (2 * Real.pi * R₀ ^ (2 - p.conjExponent) / (2 - p.conjExponent)) ^
          (1 / p.conjExponent) *
        (∫ w in E, ‖f w‖ ^ p) ^ (1 / p) := by
  have hp1 : 1 < p := by linarith
  have hpq : p.HolderConjugate p.conjExponent := Real.HolderConjugate.conjExponent hp1
  set q := p.conjExponent
  have hq_pos : 0 < q := hpq.symm.pos
  have hq_lt2 : q < 2 := by
    have h1 : 1 / p + 1 / q = 1 := by simpa [one_div] using hpq.inv_add_inv_eq_one
    have h2 : 1 / p < 1 / 2 := one_div_lt_one_div_of_lt zero_lt_two hp
    have h3 : 1 / 2 < 1 / q := by linarith
    exact (one_div_lt_one_div zero_lt_two hq_pos).mp h3
  have hk_ball_int : IntegrableOn (fun w : ℂ ↦ ‖z - w‖ ^ (-q)) (ball z R₀) :=
    integrableOn_norm_sub_rpow_ball (E := ℂ) (mu := volume) (s := -q)
      (by simp [Complex.finrank_real_complex]; linarith) z
  have hk_ball_val : ∫ w in ball z R₀, ‖z - w‖ ^ (-q) = 2 * Real.pi * R₀ ^ (2 - q) / (2 - q) := by
    have h := integral_norm_sub_rpow_ball (E := ℂ) (mu := volume) (s := -q)
      (by simp [Complex.finrank_real_complex]; linarith) hR₀.le z
    rw [Complex.finrank_real_complex, measureReal_def, Complex.volume_ball] at h
    simp only [ENNReal.ofReal_one, one_pow, one_mul, ENNReal.coe_toReal] at h
    have hpi : (↑NNReal.pi : ℝ) = Real.pi := rfl
    rw [hpi] at h
    calc ∫ w in ball z R₀, ‖z - w‖ ^ (-q)
        = 2 * Real.pi * (R₀ ^ (2 + -q) / (2 + -q)) := by simpa [Nat.cast_ofNat] using h
      _ = 2 * Real.pi * R₀ ^ (2 - q) / (2 - q) := by rw [← sub_eq_add_neg]; ring
  have hk_mem : MemLp (fun w : ℂ ↦ (z - w)⁻¹) (ENNReal.ofReal q) (volume.restrict E) := by
    have hm : AEStronglyMeasurable (fun w : ℂ ↦ (z - w)⁻¹) (volume.restrict E) :=
      (by fun_prop : Measurable fun w : ℂ ↦ (z - w)⁻¹).aestronglyMeasurable
    refine (integrable_norm_rpow_iff hm (by positivity) (by simp)).1 ?_
    rw [ENNReal.toReal_ofReal hq_pos.le]
    refine (hk_ball_int.mono_set hsub).congr_fun_ae ?_
    filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton z))] with w hw
    have hwz : 0 < ‖z - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm (by simpa using hw)))
    rw [norm_inv, Real.inv_rpow hwz.le, Real.rpow_neg hwz.le]
  have hholder := integral_mul_norm_le_Lp_mul_Lq (μ := volume.restrict E) hpq hf hk_mem
  have hk_le : ∫ w in E, ‖(z - w)⁻¹‖ ^ q ≤ 2 * Real.pi * R₀ ^ (2 - q) / (2 - q) := by
    rw [← hk_ball_val]
    have hcongr : ∫ w in E, ‖(z - w)⁻¹‖ ^ q = ∫ w in E, ‖z - w‖ ^ (-q) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton z))] with w hw
      have hwz : 0 < ‖z - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm (by simpa using hw)))
      rw [norm_inv, Real.inv_rpow hwz.le, Real.rpow_neg hwz.le]
    rw [hcongr]
    exact setIntegral_mono_set hk_ball_int
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hsub.eventuallySubset
  calc ‖∫ w in E, f w / (z - w)‖
      ≤ ∫ w in E, ‖f w / (z - w)‖ := norm_integral_le_integral_norm _
    _ = ∫ w in E, ‖f w‖ * ‖(z - w)⁻¹‖ :=
        setIntegral_congr_fun hE fun w _ ↦ by rw [div_eq_mul_inv, norm_mul]
    _ ≤ (∫ w in E, ‖f w‖ ^ p) ^ (1 / p) * (∫ w in E, ‖(z - w)⁻¹‖ ^ q) ^ (1 / q) := hholder
    _ ≤ (∫ w in E, ‖f w‖ ^ p) ^ (1 / p) *
          (2 * Real.pi * R₀ ^ (2 - q) / (2 - q)) ^ (1 / q) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) hk_le (by positivity))
          (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _)
    _ = (2 * Real.pi * R₀ ^ (2 - q) / (2 - q)) ^ (1 / q) *
          (∫ w in E, ‖f w‖ ^ p) ^ (1 / p) := mul_comm _ _

/-- **`L^4 → L^∞` Cauchy transform specialization on `closedBall 0 R`.**
For `R > 0`, `E ⊆ closedBall 0 R` measurable, `z ∈ closedBall 0 R`, and `f ∈ L^4(E)`,
`‖∫ w in E, f w / (z - w)‖` is bounded by
`(6 * π) ^ (3 / 4) * (2 * R) ^ (1 / 2) * (∫ w in E, ‖f w‖ ^ 4) ^ (1 / 4)`. -/
theorem norm_setIntegral_div_sub_le_of_mem_closedBall_l4 {f : ℂ → ℂ} {E : Set ℂ}
    (hE : MeasurableSet E) {R : ℝ} (hR : 0 < R) (hE_sub : E ⊆ closedBall (0 : ℂ) R)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) R)
    (hf : MemLp f (ENNReal.ofReal 4) (volume.restrict E)) :
    ‖∫ w in E, f w / (z - w)‖ ≤
      (6 * Real.pi) ^ (3 / 4 : ℝ) * (2 * R) ^ (1 / 2 : ℝ) *
        (∫ w in E, ‖f w‖ ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
  let E' : Set ℂ := E ∩ ball z (2 * R)
  have hE'_meas : MeasurableSet E' := hE.inter measurableSet_ball
  have hnull : volume (E \ E') = 0 := by
    have hdiff_sub : E \ E' ⊆ sphere z (2 * R) := fun w ⟨hwE, hwnot⟩ ↦ by
      rw [mem_sphere, dist_comm, dist_eq_norm]
      have hwR : ‖w‖ ≤ R := mem_closedBall_zero_iff.mp (hE_sub hwE)
      have hzR : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp hz
      have hle : ‖z - w‖ ≤ 2 * R := (norm_sub_le z w).trans (by linarith)
      have hge : ¬ ‖z - w‖ < 2 * R := fun hlt ↦ hwnot ⟨hwE, by
        simpa [mem_ball, dist_comm, dist_eq_norm] using hlt⟩
      linarith
    exact measure_mono_null hdiff_sub ((volume : Measure ℂ).addHaar_sphere z (2 * R))
  have hae_eq : (E' : Set ℂ) =ᵐ[volume] E :=
    ae_eq_set.mpr ⟨measure_mono_null (fun _ ⟨hx, hnot⟩ ↦ (hnot hx.1).elim) measure_empty, hnull⟩
  have hint_eq : (∫ w in E, f w / (z - w)) = ∫ w in E', f w / (z - w) := by
    rw [Measure.restrict_congr_set hae_eq.symm]
  have hf_eq : (∫ w in E', ‖f w‖ ^ (4 : ℝ)) = ∫ w in E, ‖f w‖ ^ (4 : ℝ) := by
    rw [Measure.restrict_congr_set hae_eq]
  have hf' : MemLp f (ENNReal.ofReal 4) (volume.restrict E') :=
    hf.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
  have hmain := norm_setIntegral_div_sub_le_of_subset_ball hE'_meas (by norm_num : (2 : ℝ) < 4)
    (by positivity : 0 < 2 * R) inter_subset_right hf'
  rw [← hint_eq, hf_eq] at hmain
  refine hmain.trans ?_
  have hq : Real.conjExponent 4 = 4 / 3 := by rw [Real.conjExponent]; norm_num
  have h2q : (2 : ℝ) - 4 / 3 = 2 / 3 := by norm_num
  have h1q : (1 : ℝ) / (4 / 3) = 3 / 4 := by norm_num
  rw [hq, h2q, h1q]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _)
  have hconst_eq : (2 * Real.pi * (2 * R) ^ (2 / 3 : ℝ) / (2 / 3)) ^ (3 / 4 : ℝ) =
      (3 * Real.pi) ^ (3 / 4 : ℝ) * (2 * R) ^ (1 / 2 : ℝ) := by
    rw [show 2 * Real.pi * (2 * R) ^ (2 / 3 : ℝ) / (2 / 3) =
      (3 * Real.pi) * (2 * R) ^ (2 / 3 : ℝ) by ring,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)]
    congr 2; norm_num
  rw [hconst_eq]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (by positivity) (by linarith [Real.pi_pos]) (by positivity))
    (by positivity)

/-- **Lipschitz–exponential mean-value inequality on disks.**
If `u : ℂ → ℝ` is `C¹` on `ball z₀ δ` (`δ > 0`) with `‖fderiv ℝ u z‖ ≤ L` on `ball z₀ δ`, then
`exp (u z₀) ≤ exp (L * δ) / (π * δ ^ 2) * ∫ z in ball z₀ δ, exp (u z)`. -/
theorem exp_le_div_mul_setIntegral_ball_of_norm_fderiv_le {u : ℂ → ℝ} {z₀ : ℂ} {δ L : ℝ}
    (hδ : 0 < δ) (hu : ContDiffOn ℝ 1 u (ball z₀ δ))
    (hgrad : ∀ z ∈ ball z₀ δ, ‖fderiv ℝ u z‖ ≤ L) :
    Real.exp (u z₀) ≤
      Real.exp (L * δ) / (Real.pi * δ ^ 2) * ∫ z in ball z₀ δ, Real.exp (u z) := by
  have hL_nn : 0 ≤ L := (norm_nonneg _).trans (hgrad z₀ (mem_ball_self hδ))
  have hconv : Convex ℝ (ball z₀ δ) := convex_ball z₀ δ
  have hdiff_on : DifferentiableOn ℝ u (ball z₀ δ) := hu.differentiableOn one_ne_zero
  have hpt : ∀ z ∈ ball z₀ δ, Real.exp (u z₀ - L * δ) ≤ Real.exp (u z) := fun z hz ↦ by
    have hmvt := Convex.norm_image_sub_le_of_norm_fderivWithin_le hdiff_on
      (fun w hw ↦ by
        rw [fderivWithin_eq_fderiv (isOpen_ball.uniqueDiffWithinAt hw)
          (hdiff_on.differentiableAt (isOpen_ball.mem_nhds hw))]
        exact hgrad w hw)
      hconv hz (mem_ball_self hδ)
    have hdist : ‖z₀ - z‖ ≤ δ := (by simpa [mem_ball, dist_comm, dist_eq_norm] using hz :
      ‖z₀ - z‖ < δ).le
    have hsub_le : u z₀ - u z ≤ L * δ := by
      calc u z₀ - u z ≤ |u z₀ - u z| := le_abs_self _
        _ = ‖u z₀ - u z‖ := (Real.norm_eq_abs _).symm
        _ ≤ L * ‖z₀ - z‖ := hmvt
        _ ≤ L * δ := mul_le_mul_of_nonneg_left hdist hL_nn
    exact Real.exp_le_exp.mpr (by linarith)
  have hint_exp : IntegrableOn (fun z : ℂ ↦ Real.exp (u z)) (ball z₀ δ) := by
    have hupper : ∀ z ∈ ball z₀ δ, Real.exp (u z) ≤ Real.exp (u z₀ + L * δ) := fun z hz ↦ by
      have hmvt := Convex.norm_image_sub_le_of_norm_fderivWithin_le hdiff_on
        (fun w hw ↦ by
          rw [fderivWithin_eq_fderiv (isOpen_ball.uniqueDiffWithinAt hw)
            (hdiff_on.differentiableAt (isOpen_ball.mem_nhds hw))]
          exact hgrad w hw)
        hconv (mem_ball_self hδ) hz
      have hdist : ‖z - z₀‖ ≤ δ := (by simpa [mem_ball, dist_eq_norm] using hz : ‖z - z₀‖ < δ).le
      have hsub_le : u z - u z₀ ≤ L * δ :=
        (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le
          (hmvt.trans (mul_le_mul_of_nonneg_left hdist hL_nn)))
      exact Real.exp_le_exp.mpr (by linarith)
    refine (integrableOn_const (C := Real.exp (u z₀ + L * δ)) measure_ball_lt_top.ne).mono'
      ((Real.continuous_exp.comp_continuousOn hu.continuousOn).aestronglyMeasurable
        measurableSet_ball) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hupper z hz
  have hmono := setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) hint_exp
    measurableSet_ball hpt
  rw [setIntegral_const, smul_eq_mul, measureReal_def, Complex.volume_ball, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hδ.le, ENNReal.coe_toReal] at hmono
  have hpi : (↑NNReal.pi : ℝ) = Real.pi := rfl
  rw [hpi] at hmono
  have hexp_split : Real.exp (u z₀ - L * δ) = Real.exp (u z₀) * (Real.exp (L * δ))⁻¹ := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg]
  rw [hexp_split] at hmono
  have hpos_den : 0 < Real.pi * δ ^ 2 := by positivity
  have hpos_exp : 0 < Real.exp (L * δ) := Real.exp_pos _
  calc Real.exp (u z₀)
      = Real.exp (L * δ) / (Real.pi * δ ^ 2) *
          ((δ ^ 2 * Real.pi) * (Real.exp (u z₀) * (Real.exp (L * δ))⁻¹)) := by
        field_simp [hpos_den.ne', hpos_exp.ne']
    _ ≤ Real.exp (L * δ) / (Real.pi * δ ^ 2) * ∫ z in ball z₀ δ, Real.exp (u z) :=
        mul_le_mul_of_nonneg_left hmono (by positivity)

/-- **Uniform compact decay of Lipschitz exponentials from `L¹_loc` decay.**
If `u_k ∈ C¹(Ω)` has uniformly bounded gradients on every compact subset of `Ω` and
`∫_K exp (u_k) → 0` on every compact `K ⊆ Ω`, then `exp (u_k) → 0` uniformly on every compact
`K ⊆ Ω`. -/
theorem tendstoUniformlyOn_exp_zero_of_isCompact {u : ℕ → ℂ → ℝ} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hu : ∀ k, ContDiffOn ℝ 1 (u k) Ω)
    (hgrad : ∀ K ⊆ Ω, IsCompact K → ∃ L : ℝ, ∀ k, ∀ z ∈ K, ‖fderiv ℝ (u k) z‖ ≤ L)
    (hl1 : ∀ K ⊆ Ω, IsCompact K → Tendsto (fun k ↦ ∫ z in K, Real.exp (u k z)) atTop (𝓝 0))
    {K : Set ℂ} (hKΩ : K ⊆ Ω) (hK : IsCompact K) :
    TendstoUniformlyOn (fun k z ↦ Real.exp (u k z)) 0 atTop K := by
  rcases K.eq_empty_or_nonempty with rfl | _
  · rw [Metric.tendstoUniformlyOn_iff]; intro _ _; filter_upwards with _ z hz; cases hz
  obtain ⟨δ, hδ, hKδ_sub⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  let Kδ : Set ℂ := cthickening δ K
  have hKδ_cpt : IsCompact Kδ := hK.cthickening
  obtain ⟨L, hL⟩ := hgrad Kδ hKδ_sub hKδ_cpt
  have hlim := (hl1 Kδ hKδ_sub hKδ_cpt).const_mul (Real.exp (L * δ) / (Real.pi * δ ^ 2))
  rw [mul_zero] at hlim
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with k hk z hz
  have hball_sub : ball z δ ⊆ Kδ :=
    ball_subset_closedBall.trans (closedBall_subset_cthickening hz δ)
  have hball_Ω : ball z δ ⊆ Ω := hball_sub.trans hKδ_sub
  have hpt := exp_le_div_mul_setIntegral_ball_of_norm_fderiv_le hδ ((hu k).mono hball_Ω)
    fun w hw ↦ hL k w (hball_sub hw)
  have hint_Kδ : IntegrableOn (fun w : ℂ ↦ Real.exp (u k w)) Kδ :=
    (Real.continuous_exp.comp_continuousOn ((hu k).continuousOn.mono hKδ_sub)).integrableOn_compact
      hKδ_cpt
  have hmono : ∫ w in ball z δ, Real.exp (u k w) ≤ ∫ w in Kδ, Real.exp (u k w) :=
    setIntegral_mono_set hint_Kδ (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
      hball_sub.eventuallySubset
  rw [Pi.zero_apply, dist_zero_left, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc Real.exp (u k z)
      ≤ Real.exp (L * δ) / (Real.pi * δ ^ 2) * ∫ w in ball z δ, Real.exp (u k w) := hpt
    _ ≤ Real.exp (L * δ) / (Real.pi * δ ^ 2) * ∫ w in Kδ, Real.exp (u k w) :=
        mul_le_mul_of_nonneg_left hmono (by positivity)
    _ < ε := hk

/-! ### Translated smooth-cutoff Cauchy convolution `C^m` estimate -/

/-- **Translated smooth-cutoff Cauchy convolution `C^m` estimate.**
Let `R > 0` and `m : ℕ`. If `χ : ℂ → ℝ` is smooth with `tsupport χ ⊆ ball 0 R`, and `g : ℂ → ℝ`
is `C^m` on an open neighborhood `U` of `closedBall 0 R`, then for `h z = χ z * g z` and
`I z = ∫ w, (h w : ℂ) / (z - w)`, `I` is globally `C^m` on `ℂ`, satisfies
`I z = ∫ ζ in ball 0 (2 * R), (h (z - ζ) : ℂ) / ζ` for `z ∈ closedBall 0 R`, and for every
`j ≤ m` and `z ∈ closedBall 0 R`, `‖iteratedFDeriv ℝ j I z‖` is bounded by
`4 * π * R * sSup ((fun y ↦ ‖iteratedFDeriv ℝ j h y‖) '' closedBall 0 R)`. -/
theorem contDiff_cutoff_cauchy_integral {χ g : ℂ → ℝ} {U : Set ℂ} {R : ℝ} (hR : 0 < R) (m : ℕ)
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_supp : tsupport χ ⊆ ball (0 : ℂ) R)
    (hU_open : IsOpen U) (hcb_U : closedBall (0 : ℂ) R ⊆ U) (hg_cd : ContDiffOn ℝ m g U) :
    let h : ℂ → ℝ := fun z ↦ χ z * g z
    let I : ℂ → ℂ := fun z ↦ ∫ w : ℂ, (h w : ℂ) / (z - w)
    ContDiff ℝ m I ∧
      (∀ z ∈ closedBall (0 : ℂ) R,
        I z = ∫ ζ in ball (0 : ℂ) (2 * R), (h (z - ζ) : ℂ) / ζ) ∧
      (∀ j ≤ m, ∀ z ∈ closedBall (0 : ℂ) R,
        ‖iteratedFDeriv ℝ j I z‖ ≤
          4 * Real.pi * R *
            sSup ((fun y ↦ ‖iteratedFDeriv ℝ j h y‖) '' closedBall (0 : ℂ) R)) := by
  intro h I
  have hχ_U : tsupport χ ⊆ U := hχ_supp.trans (ball_subset_closedBall.trans hcb_U)
  have hh_cd : ContDiff ℝ m h :=
    hg_cd.contDiff_smul_of_tsupport_subset hU_open (hχ_cd.of_le (by simp)).contDiffOn hχ_U
  have hh_supp_ball : Function.support h ⊆ closedBall (0 : ℂ) R := fun w hw ↦ by
    have hχw : χ w ≠ 0 := fun h0 ↦ hw (by simp [h, h0])
    exact ball_subset_closedBall (hχ_supp (subset_tsupport _ hχw))
  have hh_cpt : HasCompactSupport h :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) hh_supp_ball
  let hC : ℂ → ℂ := Complex.ofRealCLM ∘ h
  have hhC_cd : ContDiff ℝ (m : ℕ∞) hC := Complex.ofRealCLM.contDiff.comp hh_cd
  have hhC_cpt : HasCompactSupport hC := hh_cpt.comp_left Complex.ofReal_zero
  have hI_eq_ct : I = fun z ↦ (Real.pi : ℂ) • cauchyTransform hC z := by
    ext z
    rw [cauchyTransform_apply, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr
      Real.pi_ne_zero), one_smul]
    exact integral_congr_ae (ae_of_all _ fun w ↦ by simp [hC, div_eq_inv_mul])
  have hI_cd : ContDiff ℝ m I := by
    rw [hI_eq_ct]
    exact (hhC_cpt.contDiff_cauchyTransform hhC_cd).const_smul (Real.pi : ℂ)
  have hI_conv : I = ((fun ζ : ℂ ↦ ζ⁻¹) ⋆[ContinuousLinearMap.lsmul ℝ ℂ] hC) := by
    ext z
    rw [hI_eq_ct, cauchyTransform_eq_convolution]
    dsimp only
    rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero), one_smul]
  refine ⟨hI_cd, ?_, ?_⟩
  · intro z hz
    rw [hI_conv, convolution_def]
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    have hsupp_2R : ∀ ζ ∉ closedBall (0 : ℂ) (2 * R), ζ⁻¹ * hC (z - ζ) = 0 := fun ζ hζ ↦ by
      by_cases h0 : hC (z - ζ) = 0
      · simp [h0]
      · exfalso; apply hζ
        have hmem : z - ζ ∈ closedBall (0 : ℂ) R := hh_supp_ball fun hh0 : h (z - ζ) = 0 ↦
          h0 (by dsimp [hC]; rw [hh0, Complex.ofReal_zero])
        rw [mem_closedBall_zero_iff] at hz hmem ⊢
        calc ‖ζ‖ = ‖z - (z - ζ)‖ := by ring_nf
          _ ≤ ‖z‖ + ‖z - ζ‖ := norm_sub_le _ _
          _ ≤ R + R := add_le_add hz hmem
          _ = 2 * R := by ring
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_2R,
      Measure.restrict_congr_set ((volume : Measure ℂ).addHaar_closedBall_ae_eq_ball 0 (2 * R))]
    exact setIntegral_congr_fun measurableSet_ball fun ζ _ ↦ by simp [hC, div_eq_inv_mul]
  · intro j hj z hz
    let L_j := (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin j ↦ ℂ) ℂ ℂ).comp
      (ContinuousLinearMap.lsmul ℝ ℂ)
    have hiter_conv := hhC_cpt.iteratedFDeriv_convolution_right (ContinuousLinearMap.lsmul ℝ ℂ)
      Complex.locallyIntegrable_inv hhC_cd (Nat.cast_le.mpr hj)
    have hiter_z : iteratedFDeriv ℝ j I z =
        ∫ ζ in ball (0 : ℂ) (2 * R), L_j ζ⁻¹ (iteratedFDeriv ℝ j hC (z - ζ)) := by
      rw [hI_conv, hiter_conv, convolution_def]
      have hsupp_iter : ∀ ζ ∉ closedBall (0 : ℂ) (2 * R),
          L_j ζ⁻¹ (iteratedFDeriv ℝ j hC (z - ζ)) = 0 := fun ζ hζ ↦ by
        have hnot : z - ζ ∉ tsupport h := fun hmem ↦ hζ (by
          have h1 : z - ζ ∈ closedBall (0 : ℂ) R :=
            (closure_minimal hh_supp_ball isClosed_closedBall) hmem
          rw [mem_closedBall_zero_iff] at hz h1 ⊢
          calc ‖ζ‖ = ‖z - (z - ζ)‖ := by ring_nf
            _ ≤ ‖z‖ + ‖z - ζ‖ := norm_sub_le _ _
            _ ≤ 2 * R := by linarith)
        have hzero_nhds : hC =ᶠ[𝓝 (z - ζ)] 0 := by
          filter_upwards [(isClosed_tsupport h).isOpen_compl.mem_nhds hnot] with y hy
          simp [hC, image_eq_zero_of_notMem_tsupport hy]
        have hiter0 : iteratedFDeriv ℝ j hC (z - ζ) = 0 := by
          rw [← iteratedFDerivWithin_univ,
            Filter.EventuallyEq.iteratedFDerivWithin_eq (nhdsWithin_le_nhds hzero_nhds)
              hzero_nhds.eq_of_nhds j,
            iteratedFDerivWithin_zero]
          rfl
        rw [hiter0, map_zero]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_iter,
        Measure.restrict_congr_set ((volume : Measure ℂ).addHaar_closedBall_ae_eq_ball 0 (2 * R))]
    let S_j : ℝ := sSup ((fun y ↦ ‖iteratedFDeriv ℝ j h y‖) '' closedBall (0 : ℂ) R)
    have hcont_norm : Continuous (fun y ↦ ‖iteratedFDeriv ℝ j h y‖) :=
      continuous_norm.comp (hh_cd.continuous_iteratedFDeriv (Nat.cast_le.mpr hj))
    have hbdd_S : BddAbove ((fun y ↦ ‖iteratedFDeriv ℝ j h y‖) '' closedBall (0 : ℂ) R) :=
      ((isCompact_closedBall (0 : ℂ) R).image hcont_norm).bddAbove
    have hS_nonneg : 0 ≤ S_j :=
      (norm_nonneg _).trans (le_csSup hbdd_S ⟨0, mem_closedBall_self hR.le, rfl⟩)
    have hnorm_hC : ∀ y : ℂ, ‖iteratedFDeriv ℝ j hC y‖ = ‖iteratedFDeriv ℝ j h y‖ := fun y ↦
      Complex.ofRealLI.norm_iteratedFDeriv_comp_left
        (hh_cd.contDiffAt) (Nat.cast_le.mpr hj)
    have hpt_le : ∀ ζ : ℂ, ‖L_j ζ⁻¹ (iteratedFDeriv ℝ j hC (z - ζ))‖ ≤ ‖ζ‖⁻¹ * S_j := fun ζ ↦ by
      have hLj : ‖L_j ζ⁻¹ (iteratedFDeriv ℝ j hC (z - ζ))‖ ≤
          ‖ζ‖⁻¹ * ‖iteratedFDeriv ℝ j h (z - ζ)‖ := by
        have happly : L_j ζ⁻¹ (iteratedFDeriv ℝ j hC (z - ζ)) =
            (ContinuousLinearMap.lsmul ℝ ℂ ζ⁻¹).compContinuousMultilinearMap
              (iteratedFDeriv ℝ j hC (z - ζ)) := rfl
        rw [happly, ← hnorm_hC (z - ζ)]
        refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
        simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
          ContinuousLinearMap.lsmul_apply, smul_eq_mul, norm_mul, norm_inv]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left ((iteratedFDeriv ℝ j hC (z - ζ)).le_opNorm v)
          (inv_nonneg.mpr (norm_nonneg _))
      refine hLj.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (norm_nonneg _)))
      by_cases hmem : z - ζ ∈ closedBall (0 : ℂ) R
      · exact le_csSup hbdd_S ⟨z - ζ, hmem, rfl⟩
      · have hnot : z - ζ ∉ tsupport h := fun ht ↦
          hmem ((closure_minimal hh_supp_ball isClosed_closedBall) ht)
        have hzero_nhds : h =ᶠ[𝓝 (z - ζ)] 0 := by
          filter_upwards [(isClosed_tsupport h).isOpen_compl.mem_nhds hnot] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        have hiter0 : iteratedFDeriv ℝ j h (z - ζ) = 0 := by
          rw [← iteratedFDerivWithin_univ,
            Filter.EventuallyEq.iteratedFDerivWithin_eq (nhdsWithin_le_nhds hzero_nhds)
              hzero_nhds.eq_of_nhds j,
            iteratedFDerivWithin_zero]
          rfl
        rw [hiter0, norm_zero]
        exact hS_nonneg
    have hint_inv : IntegrableOn (fun ζ : ℂ ↦ ‖ζ‖⁻¹) (ball (0 : ℂ) (2 * R)) := by
      simpa only [sub_zero, norm_neg] using
        integrableOn_norm_sub_rpow_ball (E := ℂ) (mu := volume) (s := -1)
          (by simp [Complex.finrank_real_complex]) (0 : ℂ) (R := 2 * R)
          |>.congr_fun_ae (by
            filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : ℂ)))]
              with ζ _
            simp [Real.rpow_neg_one])
    have hint_val : ∫ ζ in ball (0 : ℂ) (2 * R), ‖ζ‖⁻¹ = 4 * Real.pi * R := by
      have hcb := integral_norm_sub_inv_closedBall (by positivity : 0 ≤ 2 * R) (0 : ℂ)
      rw [Measure.restrict_congr_set
        ((volume : Measure ℂ).addHaar_closedBall_ae_eq_ball 0 (2 * R))] at hcb
      simpa only [sub_zero, show 2 * Real.pi * (2 * R) = 4 * Real.pi * R by ring] using hcb
    rw [hiter_z]
    calc ‖∫ ζ in ball (0 : ℂ) (2 * R), L_j ζ⁻¹ (iteratedFDeriv ℝ j hC (z - ζ))‖
        ≤ ∫ ζ in ball (0 : ℂ) (2 * R), ‖L_j ζ⁻¹ (iteratedFDeriv ℝ j hC (z - ζ))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ ζ in ball (0 : ℂ) (2 * R), ‖ζ‖⁻¹ * S_j :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (hint_inv.mul_const S_j) (Eventually.of_forall hpt_le)
      _ = (∫ ζ in ball (0 : ℂ) (2 * R), ‖ζ‖⁻¹) * S_j := integral_mul_const _ _
      _ = 4 * Real.pi * R * S_j := by rw [hint_val]

/-! ### Non-vacuity and sharpness witnesses -/

/-- Active `[Nontrivial]` witness for `fderiv_eq_two_mul_re_wirtingerDeriv_mul`: for the linear
harmonic function `U z = z.re`, `∂_z U z = 2⁻¹` and `fderiv ℝ U 1 1 = 1`. -/
theorem fderiv_re_eq_one_via_wirtingerDeriv :
    fderiv ℝ (Complex.reCLM : ℂ → ℝ) 1 1 = 1 := by
  rw [fderiv_eq_two_mul_re_wirtingerDeriv_mul Complex.reCLM.differentiableAt 1,
    wirtingerDeriv_apply, show (I : ℂ) • (1 : ℂ) = I by simp]
  have h1 : fderiv ℝ (fun w : ℂ ↦ ((Complex.reCLM w : ℝ) : ℂ)) 1 =
      Complex.ofRealCLM.comp Complex.reCLM :=
    (Complex.ofRealCLM.comp Complex.reCLM).fderiv
  rw [h1]
  simp

/-- Sharpness witness for `norm_setIntegral_div_sub_le_of_subset_ball` (`2 < p`): at the critical
exponent `p = 2` (conjugate `q = 2`), the planar Cauchy kernel `w ↦ (0 - w)⁻¹` does not belong to
`L^2(ball (0 : ℂ) 1)`. -/
theorem not_memLp_two_cauchyKernel_ball :
    ¬ MemLp (fun w : ℂ ↦ ((0 : ℂ) - w)⁻¹) (ENNReal.ofReal 2)
      (volume.restrict (ball (0 : ℂ) 1)) := by
  intro hmem
  have hrpow : IntegrableOn (fun w : ℂ ↦ ‖((0 : ℂ) - w)⁻¹‖ ^ (2 : ℝ)) (ball (0 : ℂ) 1) := by
    have h := (integrable_norm_rpow_iff hmem.aestronglyMeasurable (by positivity)
      (by simp)).2 hmem
    rw [IntegrableOn]; simpa [ENNReal.toReal_ofReal zero_le_two] using h
  have heq : (fun w : ℂ ↦ ‖((0 : ℂ) - w)⁻¹‖ ^ (2 : ℝ)) =ᵐ[volume.restrict (ball (0 : ℂ) 1)]
      fun w : ℂ ↦ ‖w‖ ^ (-(2 : ℝ)) := by
    filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : ℂ)))]
      with w hw
    have hw0 : 0 < ‖w‖ := norm_pos_iff.mpr (by simpa using hw)
    rw [zero_sub, norm_inv, norm_neg, Real.inv_rpow hw0.le, Real.rpow_neg hw0.le]
  have hiff := (integrableOn_norm_rpow_ball_iff (E := ℂ) (mu := volume) (s := -2) one_pos).mp
    (hrpow.congr_fun_ae heq)
  rw [Complex.finrank_real_complex] at hiff
  norm_num at hiff

end PaperLib.PDE.PlanarPoisson
