/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.FunctionalSpaces.HomogeneousSobolev
public import PaperLib.Analysis.Sobolev.FourierPlancherel
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import TauCeti.Analysis.PDE.HeatKernel.Basic
public import TauCeti.Analysis.PDE.HeatKernel.HeatEquation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.PDE.HeatKernel.Semigroup
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Fourier Splitting, Polynomial-Time ODE Comparison, and Heat-Kernel Sobolev Lower Bounds

Reusable Fourier-splitting and polynomial-time ODE comparison infrastructure for dissipative PDEs
and the linear heat equation on finite-dimensional real inner product spaces:

1. **Frequency-ball Fourier splitting and ball integral bounds**:
   `PaperLib.PDE.fourierSplitting_homSobolevNorm_sq_lower`,
   `PaperLib.PDE.fourierSplitting_energy_lower`,
   `PaperLib.PDE.volume_real_closedBall_vec3`,
   `PaperLib.PDE.setIntegral_closedBall_norm_pow_le`,
   `PaperLib.PDE.setIntegral_closedBall_fourier_sq_le_of_integrable`,
   `PaperLib.PDE.fourierSplitting_energy_lower_of_integrable`,
   `PaperLib.PDE.memHomSobolev_one_toComplexLp`,
   `PaperLib.PDE.homSobolevNorm_one_sq_toComplexLp`,
   `PaperLib.PDE.fourierSplitting_gradient_sq_lower`.
2. **Polynomial-time damping, dissipation-integral, and growth ODE comparison**:
   `PaperLib.PDE.polynomial_damping_ode_upper_bound_of_continuousOn_Ioo`,
   `PaperLib.PDE.polynomial_damping_ode_upper_bound`,
   `PaperLib.PDE.polynomial_damping_ode_upper_bound_ac`,
   `PaperLib.PDE.fourierSplitting_decay_of_rpow_source_split`,
   `PaperLib.PDE.fourierSplitting_decay_of_rpow_source`,
   `PaperLib.PDE.fourierSplitting_decay_of_rpow_source_of_le`,
   `PaperLib.PDE.weighted_integral_of_dissipation_ineq`,
   `PaperLib.PDE.exists_weighted_integral_of_dissipation_ineq`,
   `PaperLib.PDE.rpow_damping_ode_lower_bound`,
   `PaperLib.PDE.rpow_gronwall_upper_bound`.
3. **Linear heat-equation sharp `L²` Sobolev lower bound**:
   `PaperLib.PDE.memLp_two_heatKernel_convolution`,
   `PaperLib.PDE.memLp_two_heatKernel_convolution_ite`,
   `PaperLib.PDE.fourier_toLp_ofReal_heatKernel_convolution`,
   `PaperLib.PDE.memHomSobolev_ofReal_heatKernel_convolution`,
   `PaperLib.PDE.exists_heatKernel_convolution_homSobolev_lower_bound`,
   `PaperLib.PDE.hasDerivAt_heatKernel_convolution_mul`,
   `PaperLib.PDE.hasDerivAt_heatKernel_convolution_mul_of_integrable`.
-/

noncomputable section

open Filter FourierTransform MeasureTheory Metric Set Topology
open TauCeti (W1p)
open scoped Convolution ENNReal Laplacian NNReal Real SchwartzMap

namespace PaperLib.PDE

/-! ### 1. Frequency-Ball Fourier Splitting and Ball Integral Bounds -/

section FrequencyBall

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- **General-order Fourier-splitting lower bound.** For `s ≥ 0`, `f ∈ \dot{H}^s(E, F)`, and any
radius `r ≥ 0`, restricting the frequency-weighted Plancherel integral to the exterior of
`Metric.closedBall (0 : E) r` yields
`(2π r)^{2s} (‖f‖_{L^2}^2 - ∫_{B_r} ‖(𝓕 f)(ξ)‖^2 dξ) ≤ ‖f‖_{\dot{H}^s}^2`. -/
public theorem fourierSplitting_homSobolevNorm_sq_lower {s : ℝ} (hs : 0 ≤ s)
    {f : Lp F 2 (volume : Measure E)} (hf : Lp.MemHomSobolev s f) {r : ℝ} (hr : 0 ≤ r) :
    (2 * Real.pi * r) ^ (2 * s) *
        (‖f‖ ^ 2 - ∫ ξ in Metric.closedBall (0 : E) r,
          ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ ^ 2) ≤
      Lp.homSobolevNorm s f ^ 2 := by
  let g : E → ℝ := fun ξ ↦ ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ ^ 2
  have hg_int : Integrable g (volume : Measure E) := (Lp.memLp (𝓕 f)).norm.integrable_sq
  have hS_meas : MeasurableSet (Metric.closedBall (0 : E) r) := measurableSet_closedBall
  have hnorm_sq : ‖f‖ ^ 2 = ∫ ξ : E, g ξ := by
    rw [← Lp.norm_fourier_eq, Lp.integral_norm_sq_eq_norm_sq]
  have hsplit : (∫ ξ in Metric.closedBall (0 : E) r, g ξ) +
      (∫ ξ in (Metric.closedBall (0 : E) r)ᶜ, g ξ) = ∫ ξ : E, g ξ :=
    integral_add_compl hS_meas hg_int
  have hcompl_eq : ‖f‖ ^ 2 - ∫ ξ in Metric.closedBall (0 : E) r, g ξ =
      ∫ ξ in (Metric.closedBall (0 : E) r)ᶜ, g ξ := by linarith [hnorm_sq, hsplit]
  have hsob_int : Integrable
      (fun ξ : E ↦ (2 * Real.pi * ‖ξ‖) ^ (2 * s) * g ξ) (volume : Measure E) :=
    (Lp.memHomSobolev_iff).1 hf
  have hmono : ∫ ξ in (Metric.closedBall (0 : E) r)ᶜ, (2 * Real.pi * r) ^ (2 * s) * g ξ ≤
      ∫ ξ in (Metric.closedBall (0 : E) r)ᶜ, (2 * Real.pi * ‖ξ‖) ^ (2 * s) * g ξ := by
    refine setIntegral_mono_on (hg_int.const_mul _).integrableOn hsob_int.integrableOn
      hS_meas.compl fun ξ hξ ↦ ?_
    have hr_lt : r < ‖ξ‖ := not_le.1 (mt mem_closedBall_zero_iff.2 hξ)
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by positivity) (by gcongr) (by positivity)) (sq_nonneg _)
  have hle_univ : ∫ ξ in (Metric.closedBall (0 : E) r)ᶜ,
        (2 * Real.pi * ‖ξ‖) ^ (2 * s) * g ξ ≤
      ∫ ξ : E, (2 * Real.pi * ‖ξ‖) ^ (2 * s) * g ξ :=
    setIntegral_le_integral hsob_int (Eventually.of_forall fun ξ ↦
      mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _))
  rw [Lp.homSobolevNorm_sq_eq_integral hf, hcompl_eq, ← integral_const_mul]
  exact hmono.trans hle_univ

/-- **First-order Fourier-splitting energy lower bound.** For any `f ∈ L²(E, F)` with
`MemHomSobolev 1 f` and any frequency radius `r ≥ 0`,
`(2π r)^2 (‖f‖_{L^2}^2 - ∫_{B_r} ‖(𝓕 f)(ξ)‖^2 dξ) ≤ ∫ (2π ‖ξ‖)^2 ‖(𝓕 f)(ξ)‖^2 dξ`. -/
public theorem fourierSplitting_energy_lower {f : Lp F 2 (volume : Measure E)}
    (hf : Lp.MemHomSobolev 1 f) {r : ℝ} (hr : 0 ≤ r) :
    (2 * Real.pi * r) ^ 2 *
        (‖f‖ ^ 2 - ∫ ξ in Metric.closedBall (0 : E) r,
          ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ ^ 2) ≤
      ∫ ξ : E, (2 * Real.pi * ‖ξ‖) ^ 2 *
        ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ ^ 2 := by
  have h := fourierSplitting_homSobolevNorm_sq_lower zero_le_one hf hr
  rw [Lp.homSobolevNorm_sq_eq_integral hf] at h
  simpa only [show (2 : ℝ) * 1 = (2 : ℝ) by norm_num, Real.rpow_two] using h

/-- Exact Euclidean volume of a closed ball of radius `r ≥ 0` in `ℝ^3`. -/
public theorem volume_real_closedBall_vec3 (x₀ : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.closedBall x₀ r) = (4 * Real.pi / 3) * r ^ 3 := by
  rw [Measure.real, EuclideanSpace.volume_closedBall_fin_three,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr,
    ENNReal.toReal_ofReal (by positivity)]
  ring

/-- Radial polynomial integral bound on a closed ball in any finite-dimensional inner product
space: for any `p : ℕ` and `r ≥ 0`, `∫_{B(0, r)} ‖ξ‖^p dξ ≤ volume.real (B(0, r)) * r^p`. -/
public theorem setIntegral_closedBall_norm_pow_le {r : ℝ} (hr : 0 ≤ r) (p : ℕ) :
    ∫ ξ in Metric.closedBall (0 : E) r, ‖ξ‖ ^ p ≤
      volume.real (Metric.closedBall (0 : E) r) * r ^ p := by
  let _ := hr
  have hcomp : IsCompact (Metric.closedBall (0 : E) r) := isCompact_closedBall 0 r
  have hmono : ∫ ξ in Metric.closedBall (0 : E) r, ‖ξ‖ ^ p ≤
      ∫ _ in Metric.closedBall (0 : E) r, r ^ p :=
    setIntegral_mono_on ((continuous_norm.pow p).continuousOn.integrableOn_compact hcomp)
      (continuousOn_const.integrableOn_compact hcomp) measurableSet_closedBall fun ξ hξ ↦
      pow_le_pow_left₀ (norm_nonneg ξ) (mem_closedBall_zero_iff.1 hξ) p
  refine hmono.trans_eq ?_
  rw [setIntegral_const, smul_eq_mul]

/-- For `f ∈ L¹ ∩ L²(E, F)` and `r ≥ 0`, the frequency-ball `L²` mass of `𝓕 f` satisfies
`∫_{B_r} ‖(𝓕 f)(ξ)‖^2 dξ ≤ volume.real (B_r) * ‖f‖_{L¹}^2`. -/
public theorem setIntegral_closedBall_fourier_sq_le_of_integrable
    {f : E → F} (hf₁ : Integrable f) (hf₂ : MemLp f 2 volume) {r : ℝ} (hr : 0 ≤ r) :
    ∫ ξ in Metric.closedBall (0 : E) r,
        ‖(𝓕 (hf₂.toLp f) : Lp F 2 (volume : Measure E)) ξ‖ ^ 2 ≤
      volume.real (Metric.closedBall (0 : E) r) * (∫ x, ‖f x‖) ^ 2 := by
  have _ := hr
  have hae : ∀ᵐ ξ ∂(volume.restrict (Metric.closedBall (0 : E) r)),
      ‖(𝓕 (hf₂.toLp f) : Lp F 2 (volume : Measure E)) ξ‖ ^ 2 ≤ (∫ x, ‖f x‖) ^ 2 := by
    filter_upwards [ae_restrict_of_ae (hf₁.coeFn_fourier_toLp hf₂)] with ξ hξ
    rw [hξ]; exact pow_le_pow_left₀ (norm_nonneg _) (Real.norm_fourier_le_integral_norm f ξ) 2
  refine (setIntegral_mono_ae_restrict (Lp.memLp (𝓕 (hf₂.toLp f))).norm.integrable_sq.integrableOn
    (continuousOn_const.integrableOn_compact (isCompact_closedBall 0 r)) hae).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul]

/-- Schonbek `L¹ ∩ \dot{H}¹(E, F)` Fourier-splitting energy lower bound: for `f ∈ L¹ ∩ L²` with
`MemHomSobolev 1 (hf₂.toLp f)` and `r ≥ 0`,
`(2π r)^2 (‖f‖_{L^2}^2 - volume.real (B_r) * ‖f‖_{L¹}^2) ≤ ∫ (2π ‖ξ‖)^2 ‖(𝓕 f)(ξ)‖^2 dξ`. -/
public theorem fourierSplitting_energy_lower_of_integrable
    {f : E → F} (hf₁ : Integrable f) (hf₂ : MemLp f 2 volume)
    (hf_sob : Lp.MemHomSobolev 1 (hf₂.toLp f)) {r : ℝ} (hr : 0 ≤ r) :
    (2 * Real.pi * r) ^ 2 *
        (‖hf₂.toLp f‖ ^ 2 - volume.real (Metric.closedBall (0 : E) r) * (∫ x, ‖f x‖) ^ 2) ≤
      ∫ ξ : E, (2 * Real.pi * ‖ξ‖) ^ 2 *
        ‖(𝓕 (hf₂.toLp f) : Lp F 2 (volume : Measure E)) ξ‖ ^ 2 :=
  (mul_le_mul_of_nonneg_left (sub_le_sub_left
      (setIntegral_closedBall_fourier_sq_le_of_integrable hf₁ hf₂ hr) _)
    (sq_nonneg _)).trans (fourierSplitting_energy_lower hf_sob hr)

end FrequencyBall

section FourierSplittingBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Every whole-space Sobolev function `u ∈ W^{1,2}(E)` maps into `Lp.MemHomSobolev 1`. -/
public theorem memHomSobolev_one_toComplexLp (u : W1p (volume : Measure E) ⊤ 2) :
    Lp.MemHomSobolev 1 (W1p.toComplexLp u) :=
  (Lp.memHomSobolev_iff_memSobolev zero_le_one).2 (W1p.memSobolev_one_toComplexLp u)

/-- Exact identification of the `\dot{H}^1` homogeneous Sobolev norm of `W1p.toComplexLp u` with
the `L²` gradient norm `‖W1p.gradient u‖`. -/
public theorem homSobolevNorm_one_sq_toComplexLp (u : W1p (volume : Measure E) ⊤ 2) :
    Lp.homSobolevNorm 1 (W1p.toComplexLp u) ^ 2 = ‖W1p.gradient u‖ ^ 2 := by
  have hpi_pos : 0 < (2 * Real.pi : ℝ) := by positivity
  have hc : (2 * Real.pi)⁻¹ ≠ (0 : ℝ) := by positivity
  have hdil : (fun ξ : E ↦
      ‖ξ‖ ^ 2 * ‖(Lp.bochnerPlancherelEquiv E ℂ (W1p.toComplexLp u)) ξ‖ ^ 2) =ᵐ[volume]
      fun ξ : E ↦
        ((2 * Real.pi)⁻¹) ^ (Module.finrank ℝ E : ℝ) *
          ((2 * Real.pi * ‖(2 * Real.pi)⁻¹ • ξ‖) ^ 2 *
            ‖(𝓕 (W1p.toComplexLp u) : Lp ℂ 2 (volume : Measure E))
              ((2 * Real.pi)⁻¹ • ξ)‖ ^ 2) := by
    filter_upwards [Lp.coeFn_dilateLinearIsometryEquiv (2 * Real.pi)⁻¹ hc
      (𝓕 (W1p.toComplexLp u))] with ξ hξ
    have hBoch : (Lp.bochnerPlancherelEquiv E ℂ (W1p.toComplexLp u)) ξ =
        (Lp.dilateLinearIsometryEquiv E ℂ (2 * Real.pi)⁻¹ hc (𝓕 (W1p.toComplexLp u))) ξ := by
      rw [Lp.bochnerPlancherelEquiv_def, LinearIsometryEquiv.trans_apply]; congr 1
    rw [hBoch, hξ, norm_smul, Real.norm_of_nonneg (by positivity), abs_of_pos (inv_pos.2 hpi_pos),
      mul_pow, norm_smul, Real.norm_of_nonneg (inv_pos.2 hpi_pos).le, mul_pow]
    have hp1 : ((2 * Real.pi)⁻¹ ^ ((Module.finrank ℝ E : ℝ) / 2)) ^ 2 =
        ((2 * Real.pi)⁻¹) ^ (Module.finrank ℝ E : ℝ) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (inv_pos.2 hpi_pos).le]; congr 1; ring
    rw [hp1]; field_simp [hpi_pos.ne']
  have hsmul_int : ∫ ξ : E, (2 * Real.pi * ‖ξ‖) ^ 2 *
        ‖(𝓕 (W1p.toComplexLp u) : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 =
      ((2 * Real.pi)⁻¹) ^ (Module.finrank ℝ E : ℝ) *
        ∫ ξ : E, (2 * Real.pi * ‖(2 * Real.pi)⁻¹ • ξ‖) ^ 2 *
          ‖(𝓕 (W1p.toComplexLp u) : Lp ℂ 2 (volume : Measure E))
            ((2 * Real.pi)⁻¹ • ξ)‖ ^ 2 := by
    have hinv := Measure.integral_comp_smul_of_nonneg (volume : Measure E)
      (fun η : E ↦ (2 * Real.pi * ‖η‖) ^ 2 *
        ‖(𝓕 (W1p.toComplexLp u) : Lp ℂ 2 (volume : Measure E)) η‖ ^ 2)
      (2 * Real.pi)⁻¹ (hR := (inv_pos.2 hpi_pos).le)
    simp only [smul_eq_mul, ← Real.rpow_natCast _ (Module.finrank ℝ E)] at hinv
    have hinv2 := congrArg (fun x ↦ ((2 * Real.pi)⁻¹) ^ (Module.finrank ℝ E : ℝ) * x) hinv
    rwa [← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos (inv_pos.2 hpi_pos) _).ne',
      one_mul, eq_comm] at hinv2
  rw [Lp.homSobolevNorm_sq_eq_integral (memHomSobolev_one_toComplexLp u)]
  simp only [show (2 : ℝ) * 1 = (2 : ℝ) by norm_num, Real.rpow_two]
  rw [← W1p.integral_norm_sq_mul_norm_sq_bochnerFourier u, integral_congr_ae hdil,
    integral_const_mul, ← hsmul_int]

/-- **Fourier-splitting lower bound for `W^{1,2}(E)` gradients.** For `u ∈ W^{1,2}(E)` and
`r ≥ 0`, `(2π r)^2 (‖u‖_{L^2}^2 - ∫_{B_r} ‖(𝓕 u)(ξ)‖^2 dξ) ≤ ‖∇u‖_{L^2}^2`. -/
public theorem fourierSplitting_gradient_sq_lower (u : W1p (volume : Measure E) ⊤ 2)
    {r : ℝ} (hr : 0 ≤ r) :
    (2 * Real.pi * r) ^ 2 *
        (‖W1p.value u‖ ^ 2 - ∫ ξ in Metric.closedBall (0 : E) r,
          ‖(𝓕 (W1p.toComplexLp u) : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2) ≤
      ‖W1p.gradient u‖ ^ 2 := by
  have h := fourierSplitting_homSobolevNorm_sq_lower zero_le_one
    (memHomSobolev_one_toComplexLp u) hr
  rw [homSobolevNorm_one_sq_toComplexLp u, W1p.norm_toComplexLp u] at h
  simpa only [show (2 : ℝ) * 1 = (2 : ℝ) by norm_num, Real.rpow_two] using h

end FourierSplittingBridge

/-! ### 2. Polynomial-Time Differential Comparison Inequalities -/

section PolynomialODE

private lemma hasDerivAt_add_one_rpow (m s : ℝ) (hs : -1 < s) :
    HasDerivAt (fun x : ℝ ↦ (x + 1) ^ m) (m * (s + 1) ^ (m - 1)) s := by
  simpa [mul_one] using
    ((hasDerivAt_id s).add_const 1).rpow_const (Or.inl (by linarith : s + 1 ≠ 0))

private lemma hasDerivAt_mul_add_one_rpow {E : ℝ → ℝ} {m s : ℝ} (hs : -1 < s)
    (hE : DifferentiableAt ℝ E s) :
    HasDerivAt (fun x : ℝ ↦ (x + 1) ^ m * E x)
      ((s + 1) ^ m * (deriv E s + (m / (s + 1)) * E s)) s := by
  have hmul := (hasDerivAt_add_one_rpow m s hs).mul hE.hasDerivAt
  have hs1 : 0 < s + 1 := by linarith
  have hsplit : (s + 1) ^ m = (s + 1) ^ (m - 1) * (s + 1) := by
    rw [← Real.rpow_add_one hs1.ne', sub_add_cancel]
  convert hmul using 1; rw [hsplit]; field_simp [hs1.ne']; ring

private lemma hasDerivAt_exp_mul_add_one_rpow (c m s : ℝ) (hs : -1 < s) :
    HasDerivAt (fun x : ℝ ↦ Real.exp (c * (x + 1) ^ m))
      ((c * m * (s + 1) ^ (m - 1)) * Real.exp (c * (s + 1) ^ m)) s := by
  have hexp := ((hasDerivAt_add_one_rpow m s hs).const_mul c).exp
  convert hexp using 1; ring

private lemma continuousOn_add_one_rpow (m a b : ℝ) (ha : -1 < a) :
    ContinuousOn (fun x : ℝ ↦ (x + 1) ^ m) (Icc a b) := fun x hx ↦
  (((continuousAt_id.add continuousAt_const).rpow_const
    (Or.inl (by linarith [hx.1, ha] : x + 1 ≠ 0))).continuousWithinAt)

private lemma continuousOn_primitive_Icc {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf : IntervalIntegrable f volume 0 t) :
    ContinuousOn (fun s : ℝ ↦ ∫ r in (0 : ℝ)..s, f r) (Icc 0 t) := by
  have hint : IntegrableOn f (uIcc 0 t) volume :=
    uIcc_of_le ht ▸ (intervalIntegrable_iff_integrableOn_Icc_of_le ht).1 hf
  simpa only [uIcc_of_le ht] using
    intervalIntegral.continuousOn_primitive_interval (μ := volume) hint

private lemma integral_hasDerivAt_right_Ioo {f : ℝ → ℝ} {t s : ℝ} (ht : 0 ≤ t)
    (hf_int : IntervalIntegrable f volume 0 t) (hf_cont : ContinuousOn f (Ioo 0 t))
    (hs : s ∈ Ioo 0 t) :
    HasDerivAt (fun r : ℝ ↦ ∫ u in (0 : ℝ)..r, f u) (f s) s := by
  have hint_s : IntervalIntegrable f volume 0 s :=
    hf_int.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le ht]; exact Ioo_subset_Icc_self hs))
  have hmeas : StronglyMeasurableAtFilter f (𝓝 s) volume := by
    have hm := hf_cont.stronglyMeasurableAtFilter_nhdsWithin (μ := volume) measurableSet_Ioo s
    rwa [nhdsWithin_eq_nhds.mpr (isOpen_Ioo.mem_nhds hs)] at hm
  exact intervalIntegral.integral_hasDerivAt_right hint_s hmeas
    (hf_cont.continuousAt (isOpen_Ioo.mem_nhds hs))

/-- **Polynomial-time damping ODE upper bound (weak-endpoint continuous forcing).** If `E` is
continuous on `[0, t]` (`0 ≤ t`), differentiable on `(0, t)`, `g` is continuous on `(0, t)` with
`(s + 1) ^ m * g s` interval integrable on `[0, t]`, and
`deriv E s + (m / (s + 1)) * E s ≤ g s` on `(0, t)`, then
`(t + 1) ^ m * E t ≤ E 0 + ∫ s in 0..t, (s + 1) ^ m * g s`. -/
public theorem polynomial_damping_ode_upper_bound_of_continuousOn_Ioo {E g : ℝ → ℝ} {t m : ℝ}
    (ht : 0 ≤ t)
    (hE_cont : ContinuousOn E (Icc 0 t))
    (hE_diff : DifferentiableOn ℝ E (Ioo 0 t))
    (hg_cont : ContinuousOn g (Ioo 0 t))
    (hg_int : IntervalIntegrable (fun s ↦ (s + 1) ^ m * g s) volume 0 t)
    (hderiv : ∀ s ∈ Ioo 0 t, deriv E s + (m / (s + 1)) * E s ≤ g s) :
    (t + 1) ^ m * E t ≤ E 0 + ∫ s in (0 : ℝ)..t, (s + 1) ^ m * g s := by
  let f : ℝ → ℝ := fun s ↦ (s + 1) ^ m * g s
  let G : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, f r
  let w : ℝ → ℝ := fun s ↦ (s + 1) ^ m * E s - G s
  have hw_cont : ContinuousOn w (Icc 0 t) :=
    ((continuousOn_add_one_rpow m 0 t (by norm_num)).mul hE_cont).sub
      (continuousOn_primitive_Icc ht hg_int)
  have hf_cont : ContinuousOn f (Ioo 0 t) :=
    ((continuousOn_add_one_rpow m 0 t (by norm_num)).mono Ioo_subset_Icc_self).mul hg_cont
  have hw_hasDeriv : ∀ s ∈ Ioo 0 t,
      HasDerivAt w ((s + 1) ^ m * (deriv E s + (m / (s + 1)) * E s - g s)) s := fun s hs ↦ by
    have h1 := hasDerivAt_mul_add_one_rpow (m := m) (by linarith [hs.1])
      (hE_diff.differentiableAt (isOpen_Ioo.mem_nhds hs))
    convert h1.sub (integral_hasDerivAt_right_Ioo ht hg_int hf_cont hs) using 1; ring
  have hw_anti : AntitoneOn w (Icc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hw_cont ?_ ?_
    · rw [interior_Icc]; exact fun s hs ↦ (hw_hasDeriv s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]; intro s hs; rw [(hw_hasDeriv s hs).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (by linarith [hs.1]) m)
        (sub_nonpos.2 (hderiv s hs))
  have hwt := hw_anti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  simp only [w, G, zero_add, Real.one_rpow, one_mul, intervalIntegral.integral_same,
    sub_zero] at hwt
  linarith

/-- **Polynomial-time damping ODE upper bound.** If `E` is continuous on `[0, t]` (`0 ≤ t`),
differentiable on `(0, t)`, `g` is continuous on `[0, t]`, and
`deriv E s + (m / (s + 1)) * E s ≤ g s` on `(0, t)`, then
`(t + 1) ^ m * E t ≤ E 0 + ∫ s in 0..t, (s + 1) ^ m * g s`. -/
public theorem polynomial_damping_ode_upper_bound {E g : ℝ → ℝ} {t m : ℝ}
    (ht : 0 ≤ t)
    (hE_cont : ContinuousOn E (Icc 0 t))
    (hE_diff : DifferentiableOn ℝ E (Ioo 0 t))
    (hg_cont : ContinuousOn g (Icc 0 t))
    (hderiv : ∀ s ∈ Ioo 0 t, deriv E s + (m / (s + 1)) * E s ≤ g s) :
    (t + 1) ^ m * E t ≤ E 0 + ∫ s in (0 : ℝ)..t, (s + 1) ^ m * g s := by
  have hf_cont : ContinuousOn (fun s ↦ (s + 1) ^ m * g s) (uIcc 0 t) :=
    uIcc_of_le ht ▸ (continuousOn_add_one_rpow m 0 t (by norm_num)).mul hg_cont
  exact polynomial_damping_ode_upper_bound_of_continuousOn_Ioo ht hE_cont hE_diff
    (hg_cont.mono Ioo_subset_Icc_self) hf_cont.intervalIntegrable hderiv

/-- **Polynomial-time damping ODE upper bound (absolutely continuous a.e. form).** -/
public theorem polynomial_damping_ode_upper_bound_ac {E g : ℝ → ℝ} {t m : ℝ}
    (ht : 0 ≤ t)
    (hAC : AbsolutelyContinuousOnInterval E 0 t)
    (hg_int : IntervalIntegrable g volume 0 t)
    (hderiv : ∀ᵐ s ∂(volume.restrict (Ioo 0 t)),
      deriv E s + (m / (s + 1)) * E s ≤ g s) :
    (t + 1) ^ m * E t ≤ E 0 + ∫ s in (0 : ℝ)..t, (s + 1) ^ m * g s := by
  let u : ℝ → ℝ := fun s ↦ (s + 1) ^ m * E s
  have hp_cont : ContinuousOn (fun s : ℝ ↦ (s + 1) ^ m) (uIcc 0 t) :=
    uIcc_of_le ht ▸ continuousOn_add_one_rpow m 0 t (by norm_num)
  have hp_ac : AbsolutelyContinuousOnInterval (fun s : ℝ ↦ (s + 1) ^ m) 0 t := by
    refine ContDiffOn.absolutelyContinuousOnInterval fun s hs ↦ ?_
    have hs1 : s + 1 ≠ 0 := by rw [uIcc_of_le ht] at hs; linarith [hs.1]
    exact ((contDiffAt_id.add contDiffAt_const).rpow_const_of_ne hs1).contDiffWithinAt
  have hu_ac : AbsolutelyContinuousOnInterval u 0 t := hp_ac.mul hAC
  have hftc : ∫ s in (0 : ℝ)..t, deriv u s = u t - u 0 := hu_ac.integral_deriv_eq_sub
  have hae_diff : ∀ᵐ s ∂(volume.restrict (Ioo 0 t)), DifferentiableAt ℝ E s := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hAC.ae_differentiableAt] with s hEs hs'
    exact hEs (uIcc_of_le ht ▸ Ioo_subset_Icc_self hs')
  have hae_le : ∀ᵐ s ∂(volume.restrict (Ioo 0 t)), deriv u s ≤ (s + 1) ^ m * g s := by
    rw [ae_restrict_iff' measurableSet_Ioo] at hae_diff hderiv ⊢
    filter_upwards [hae_diff, hderiv] with s hEs hds hs'
    rw [(hasDerivAt_mul_add_one_rpow (m := m) (by linarith [hs'.1]) (hEs hs')).deriv]
    exact mul_le_mul_of_nonneg_left (hds hs') (Real.rpow_nonneg (by linarith [hs'.1]) m)
  have hfg_int : IntervalIntegrable (fun s ↦ (s + 1) ^ m * g s) volume 0 t :=
    hg_int.continuousOn_mul hp_cont
  have hint_le : ∫ s in (0 : ℝ)..t, deriv u s ≤ ∫ s in (0 : ℝ)..t, (s + 1) ^ m * g s := by
    rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_mono_ae_restrict
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht).1 hu_ac.intervalIntegrable_deriv)
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht).1 hfg_int) hae_le
  rw [hftc] at hint_le; simp only [u, zero_add, Real.one_rpow, one_mul] at hint_le; linarith

/-- **Explicit split algebraic decay from polynomial damping and `rpow` forcing.** If `E` is
continuous on `[0, t]` (`t ≥ 0`), differentiable on `(0, t)`, and obeys
`deriv E s + (m / (s + 1)) * E s ≤ A * (s + 1) ^ (-α)` with `0 ≤ A` and `α < m + 1`, then
`E t ≤ E 0 * (t + 1) ^ (-m) + (A / (m + 1 - α)) * (t + 1) ^ (1 - α)`. -/
public theorem fourierSplitting_decay_of_rpow_source_split {E : ℝ → ℝ} {t m A α : ℝ}
    (ht : 0 ≤ t) (hA : 0 ≤ A) (hα : α < m + 1)
    (hE_cont : ContinuousOn E (Icc 0 t))
    (hE_diff : DifferentiableOn ℝ E (Ioo 0 t))
    (hderiv : ∀ s ∈ Ioo 0 t, deriv E s + (m / (s + 1)) * E s ≤ A * (s + 1) ^ (-α)) :
    E t ≤ E 0 * (t + 1) ^ (-m) + (A / (m + 1 - α)) * (t + 1) ^ (1 - α) := by
  have hg_cont : ContinuousOn (fun s : ℝ ↦ A * (s + 1) ^ (-α)) (Icc 0 t) :=
    continuousOn_const.mul (continuousOn_add_one_rpow (-α) 0 t (by norm_num))
  have hode := polynomial_damping_ode_upper_bound ht hE_cont hE_diff hg_cont hderiv
  have hint_eq : ∫ s in (0 : ℝ)..t, (s + 1) ^ m * (A * (s + 1) ^ (-α)) =
      (A / (m + 1 - α)) * ((t + 1) ^ (m - α + 1) - 1) := by
    have hcongr : ∫ s in (0 : ℝ)..t, (s + 1) ^ m * (A * (s + 1) ^ (-α)) =
        ∫ s in (0 : ℝ)..t, A * (s + 1) ^ (m - α) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht] at hs
      have hs1 : 0 < s + 1 := by linarith [hs.1]
      rw [mul_left_comm, ← Real.rpow_add hs1, sub_eq_add_neg]
    have hcomp : ∫ s in (0 : ℝ)..t, (s + 1) ^ (m - α) =
        ∫ u in (1 : ℝ)..(t + 1), u ^ (m - α) := by
      simpa using intervalIntegral.integral_comp_add_right (fun u : ℝ ↦ u ^ (m - α)) 1 (a := 0)
        (b := t)
    have hrpow : ∫ u in (1 : ℝ)..(t + 1), u ^ (m - α) =
        ((t + 1) ^ (m - α + 1) - 1) / (m - α + 1) := by
      rw [integral_rpow (Or.inl (by linarith : (-1 : ℝ) < m - α)), Real.one_rpow]
    rw [hcongr, intervalIntegral.integral_const_mul, hcomp, hrpow,
      show m - α + 1 = m + 1 - α by ring]; ring
  rw [hint_eq] at hode
  have htail_le : (A / (m + 1 - α)) * ((t + 1) ^ (m - α + 1) - 1) ≤
      (A / (m + 1 - α)) * (t + 1) ^ (m - α + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hA (by linarith))
  have ht1_pos : 0 < t + 1 := by linarith
  have hmul := mul_le_mul_of_nonneg_left (hode.trans (add_le_add_right htail_le (E 0)))
    (Real.rpow_nonneg ht1_pos.le (-m))
  have hcancel1 : (t + 1) ^ (-m) * ((t + 1) ^ m * E t) = E t := by
    rw [← mul_assoc, ← Real.rpow_add ht1_pos, neg_add_cancel, Real.rpow_zero, one_mul]
  have hcancel2 : (t + 1) ^ (-m) * (E 0 + (A / (m + 1 - α)) * (t + 1) ^ (m - α + 1)) =
      E 0 * (t + 1) ^ (-m) + (A / (m + 1 - α)) * (t + 1) ^ (1 - α) := by
    have hp : (t + 1) ^ (-m) * (t + 1) ^ (m - α + 1) = (t + 1) ^ (1 - α) := by
      rw [← Real.rpow_add ht1_pos]; congr 1; ring
    rw [mul_add, mul_left_comm ((t + 1) ^ (-m)) (A / (m + 1 - α)), hp,
      mul_comm ((t + 1) ^ (-m)) (E 0)]
  rwa [hcancel1, hcancel2] at hmul

/-- **Fourier-splitting decay estimate for `rpow` forcing.** Under `0 ≤ E 0`, `0 ≤ A`,
`α < m + 1`, and `deriv E s + (m / (s + 1)) * E s ≤ A * (s + 1) ^ (-α)` on `(0, t)`,
`E t ≤ (E 0 + A / (m + 1 - α)) * (t + 1) ^ (-min m (α - 1))`. -/
public theorem fourierSplitting_decay_of_rpow_source {E : ℝ → ℝ} {t m A α : ℝ}
    (ht : 0 ≤ t) (hE0 : 0 ≤ E 0) (hA : 0 ≤ A) (hα : α < m + 1)
    (hE_cont : ContinuousOn E (Icc 0 t))
    (hE_diff : DifferentiableOn ℝ E (Ioo 0 t))
    (hderiv : ∀ s ∈ Ioo 0 t, deriv E s + (m / (s + 1)) * E s ≤ A * (s + 1) ^ (-α)) :
    E t ≤ (E 0 + A / (m + 1 - α)) * (t + 1) ^ (-min m (α - 1)) := by
  have hsplit := fourierSplitting_decay_of_rpow_source_split ht hA hα hE_cont hE_diff hderiv
  have ht1_ge : 1 ≤ t + 1 := by linarith
  have hp1 : (t + 1) ^ (-m) ≤ (t + 1) ^ (-min m (α - 1)) :=
    Real.rpow_le_rpow_of_exponent_le ht1_ge (by linarith [min_le_left m (α - 1)])
  have hp2 : (t + 1) ^ (1 - α) ≤ (t + 1) ^ (-min m (α - 1)) :=
    Real.rpow_le_rpow_of_exponent_le ht1_ge (by linarith [min_le_right m (α - 1)])
  have hcoef2 : 0 ≤ A / (m + 1 - α) := div_nonneg hA (by linarith)
  calc E t ≤ E 0 * (t + 1) ^ (-m) + (A / (m + 1 - α)) * (t + 1) ^ (1 - α) := hsplit
    _ ≤ E 0 * (t + 1) ^ (-min m (α - 1)) +
        (A / (m + 1 - α)) * (t + 1) ^ (-min m (α - 1)) :=
      add_le_add (mul_le_mul_of_nonneg_left hp1 hE0) (mul_le_mul_of_nonneg_left hp2 hcoef2)
    _ = (E 0 + A / (m + 1 - α)) * (t + 1) ^ (-min m (α - 1)) := by ring

/-- **Source-dominated algebraic decay (`α - 1 ≤ m`).** When the forcing decay exponent `α - 1`
is at most the damping exponent `m` (with `α < m + 1`),
`E t ≤ (E 0 + A / (m + 1 - α)) * (t + 1) ^ (1 - α)`. -/
public theorem fourierSplitting_decay_of_rpow_source_of_le {E : ℝ → ℝ} {t m A α : ℝ}
    (ht : 0 ≤ t) (hE0 : 0 ≤ E 0) (hA : 0 ≤ A) (hα : α < m + 1) (hle : α - 1 ≤ m)
    (hE_cont : ContinuousOn E (Icc 0 t))
    (hE_diff : DifferentiableOn ℝ E (Ioo 0 t))
    (hderiv : ∀ s ∈ Ioo 0 t, deriv E s + (m / (s + 1)) * E s ≤ A * (s + 1) ^ (-α)) :
    E t ≤ (E 0 + A / (m + 1 - α)) * (t + 1) ^ (1 - α) := by
  have h := fourierSplitting_decay_of_rpow_source ht hE0 hA hα hE_cont hE_diff hderiv
  rwa [min_eq_right hle, neg_sub] at h

/-- **Time-weighted dissipation integral bound (explicit constant).** If `E` is continuous on
`[0, t]` (`t ≥ 0`), differentiable on `(0, t)`, `0 ≤ E t`, `E s ≤ C₀ * (s + 1) ^ (-α)` on
`[0, t]`, `Q` is continuous on `[0, t]`, and `deriv E s + Q s ≤ C₀ * (s + 1) ^ (-β)` on `(0, t)`
with `0 ≤ C₀`, `0 ≤ γ`, `α < γ`, and `α + 1 ≤ β`, then
`∫ s in 0..t, (s + 1) ^ γ * Q s ≤ C₀ * (1 + ((γ + 1) / (γ - α)) * (t + 1) ^ (γ - α))`. -/
public theorem weighted_integral_of_dissipation_ineq {E Q : ℝ → ℝ} {t C₀ α β γ : ℝ}
    (ht : 0 ≤ t) (hC₀ : 0 ≤ C₀) (hγ : 0 ≤ γ) (hγα : α < γ) (hαβ : α + 1 ≤ β)
    (hEt : 0 ≤ E t)
    (hE_cont : ContinuousOn E (Icc 0 t))
    (hE_diff : DifferentiableOn ℝ E (Ioo 0 t))
    (hQ_cont : ContinuousOn Q (Icc 0 t))
    (hE_bound : ∀ s ∈ Icc 0 t, E s ≤ C₀ * (s + 1) ^ (-α))
    (hderiv : ∀ s ∈ Ioo 0 t, deriv E s + Q s ≤ C₀ * (s + 1) ^ (-β)) :
    ∫ s in (0 : ℝ)..t, (s + 1) ^ γ * Q s ≤
      C₀ * (1 + ((γ + 1) / (γ - α)) * (t + 1) ^ (γ - α)) := by
  let w : ℝ → ℝ := fun s ↦ (s + 1) ^ γ * E s
  let qf : ℝ → ℝ := fun r ↦ (r + 1) ^ γ * Q r
  let ff : ℝ → ℝ := fun r ↦ γ * C₀ * (r + 1) ^ (γ - 1 - α) + C₀ * (r + 1) ^ (γ - β)
  let F : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, ff r
  let R : ℝ → ℝ := fun s ↦ w s + ∫ r in (0 : ℝ)..s, qf r
  have hq_cont : ContinuousOn qf (Icc 0 t) :=
    (continuousOn_add_one_rpow γ 0 t (by norm_num)).mul hQ_cont
  have hf_cont : ContinuousOn ff (Icc 0 t) :=
    (continuousOn_const.mul (continuousOn_add_one_rpow (γ - 1 - α) 0 t (by norm_num))).add
      (continuousOn_const.mul (continuousOn_add_one_rpow (γ - β) 0 t (by norm_num)))
  have hQ_int : IntervalIntegrable qf volume 0 t :=
    (uIcc_of_le ht ▸ hq_cont : ContinuousOn qf (uIcc 0 t)).intervalIntegrable
  have hF_int : IntervalIntegrable ff volume 0 t :=
    (uIcc_of_le ht ▸ hf_cont : ContinuousOn ff (uIcc 0 t)).intervalIntegrable
  have hDiff_cont : ContinuousOn (fun s ↦ R s - F s) (Icc 0 t) :=
    (((continuousOn_add_one_rpow γ 0 t (by norm_num)).mul hE_cont).add
      (continuousOn_primitive_Icc ht hQ_int)).sub (continuousOn_primitive_Icc ht hF_int)
  have hDiff_hasDeriv : ∀ s ∈ Ioo 0 t,
      HasDerivAt (fun s ↦ R s - F s)
        ((s + 1) ^ γ * (deriv E s + Q s - C₀ * (s + 1) ^ (-β)) +
          γ * (s + 1) ^ (γ - 1) * (E s - C₀ * (s + 1) ^ (-α))) s := by
    intro s hs
    have hs1 : 0 < s + 1 := by linarith [hs.1]
    have h1 := hasDerivAt_mul_add_one_rpow (m := γ) (by linarith [hs.1])
      (hE_diff.differentiableAt (isOpen_Ioo.mem_nhds hs))
    have h2 := integral_hasDerivAt_right_Ioo ht hQ_int (hq_cont.mono Ioo_subset_Icc_self) hs
    have h3 := integral_hasDerivAt_right_Ioo ht hF_int (hf_cont.mono Ioo_subset_Icc_self) hs
    convert (h1.add h2).sub h3 using 1
    have hp1 : (s + 1) ^ γ * (γ / (s + 1) * E s) = γ * (s + 1) ^ (γ - 1) * E s := by
      have hdiv : (s + 1) ^ γ / (s + 1) = (s + 1) ^ (γ - 1) := by rw [← Real.rpow_sub_one hs1.ne']
      rw [← hdiv]; ring
    have hp2 : (s + 1) ^ γ * (s + 1) ^ (-β) = (s + 1) ^ (γ - β) := by
      rw [← Real.rpow_add hs1, sub_eq_add_neg]
    have hp3 : (s + 1) ^ (γ - 1) * (s + 1) ^ (-α) = (s + 1) ^ (γ - 1 - α) := by
      rw [← Real.rpow_add hs1, sub_eq_add_neg, sub_eq_add_neg]
    dsimp only [qf, ff]; rw [← hp2, ← hp3]
    calc (s + 1) ^ γ * (deriv E s + Q s - C₀ * (s + 1) ^ (-β)) +
          γ * (s + 1) ^ (γ - 1) * (E s - C₀ * (s + 1) ^ (-α))
        = (s + 1) ^ γ * (deriv E s + Q s - C₀ * (s + 1) ^ (-β)) +
            γ * (s + 1) ^ (γ - 1) * E s -
            γ * C₀ * ((s + 1) ^ (γ - 1) * (s + 1) ^ (-α)) := by ring
      _ = (s + 1) ^ γ * (deriv E s + γ / (s + 1) * E s) + (s + 1) ^ γ * Q s -
            (γ * C₀ * ((s + 1) ^ (γ - 1) * (s + 1) ^ (-α)) +
              C₀ * ((s + 1) ^ γ * (s + 1) ^ (-β))) := by rw [← hp1]; ring
  have hDiff_anti : AntitoneOn (fun s ↦ R s - F s) (Icc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hDiff_cont ?_ ?_
    · rw [interior_Icc]
      exact fun s hs ↦ (hDiff_hasDeriv s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]; intro s hs; rw [(hDiff_hasDeriv s hs).deriv]
      have hs1 : 0 ≤ s + 1 := by linarith [hs.1]
      have hterm1 := mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hs1 γ)
        (sub_nonpos.2 (hderiv s hs))
      have hterm2 := mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg hγ (Real.rpow_nonneg hs1 (γ - 1)))
        (sub_nonpos.2 (hE_bound s (Ioo_subset_Icc_self hs)))
      linarith
  have hle_RF := hDiff_anti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  simp only [R, F, w, zero_add, Real.one_rpow, one_mul, intervalIntegral.integral_same,
    add_zero, sub_zero] at hle_RF
  have hwt_nonneg : 0 ≤ (t + 1) ^ γ * E t := mul_nonneg (Real.rpow_nonneg (by linarith) γ) hEt
  have hE0_le : E 0 ≤ C₀ := by simpa using hE_bound 0 ⟨le_rfl, ht⟩
  have hF_le : ∫ r in (0 : ℝ)..t, ff r ≤ C₀ * (((γ + 1) / (γ - α)) * (t + 1) ^ (γ - α)) := by
    have hmono : ∫ r in (0 : ℝ)..t, ff r ≤
        ∫ r in (0 : ℝ)..t, (γ + 1) * C₀ * (r + 1) ^ (γ - 1 - α) := by
      have hc2 : ContinuousOn (fun r : ℝ ↦ (γ + 1) * C₀ * (r + 1) ^ (γ - 1 - α)) (uIcc 0 t) :=
        uIcc_of_le ht ▸ continuousOn_const.mul
          (continuousOn_add_one_rpow (γ - 1 - α) 0 t (by norm_num))
      refine intervalIntegral.integral_mono_on ht hF_int hc2.intervalIntegrable fun r hr ↦ ?_
      have hp : (r + 1) ^ (γ - β) ≤ (r + 1) ^ (γ - 1 - α) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [hr.1]) (by linarith)
      dsimp only [ff]; nlinarith
    have hpow_int : ∫ r in (0 : ℝ)..t, (r + 1) ^ (γ - 1 - α) ≤ ((t + 1) ^ (γ - α)) / (γ - α) := by
      have hcomp : ∫ r in (0 : ℝ)..t, (r + 1) ^ (γ - 1 - α) =
          ∫ u in (1 : ℝ)..(t + 1), u ^ (γ - 1 - α) := by
        simpa using intervalIntegral.integral_comp_add_right
          (fun u : ℝ ↦ u ^ (γ - 1 - α)) 1 (a := 0) (b := t)
      rw [hcomp, integral_rpow (Or.inl (by linarith : (-1 : ℝ) < γ - 1 - α)),
        show γ - 1 - α + 1 = γ - α by ring, Real.one_rpow]
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    calc ∫ r in (0 : ℝ)..t, ff r
        ≤ ∫ r in (0 : ℝ)..t, (γ + 1) * C₀ * (r + 1) ^ (γ - 1 - α) := hmono
      _ = (γ + 1) * C₀ * ∫ r in (0 : ℝ)..t, (r + 1) ^ (γ - 1 - α) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ (γ + 1) * C₀ * (((t + 1) ^ (γ - α)) / (γ - α)) :=
          mul_le_mul_of_nonneg_left hpow_int (by positivity)
      _ = C₀ * (((γ + 1) / (γ - α)) * (t + 1) ^ (γ - α)) := by ring
  dsimp only [qf] at hle_RF; linarith

/-- **Time-weighted dissipation integral bound (global existential constant form).** If
`E, Q : ℝ → ℝ` satisfy the dissipation inequality `deriv E s + Q s ≤ C₀ (s + 1) ^ (-β)` and
`E s ≤ C₀ (s + 1) ^ (-α)` on `[0, ∞)` with `E ≥ 0`, `0 ≤ C₀`, `0 ≤ γ`, `α < γ`, and
`α + 1 ≤ β`, then there exists `C₁ ≥ 0` such that
`∫ s in 0..t, (s + 1) ^ γ * Q s ≤ C₁ * (1 + (t + 1) ^ (γ - α))` for all `t ≥ 0`. -/
public theorem exists_weighted_integral_of_dissipation_ineq {E Q : ℝ → ℝ} {C₀ α β γ : ℝ}
    (hC₀ : 0 ≤ C₀) (hγ : 0 ≤ γ) (hγα : α < γ) (hαβ : α + 1 ≤ β)
    (hE_nonneg : ∀ s ≥ 0, 0 ≤ E s)
    (hE_cont : ContinuousOn E (Ici 0))
    (hE_diff : DifferentiableOn ℝ E (Ioi 0))
    (hQ_cont : ContinuousOn Q (Ici 0))
    (hE_bound : ∀ s ≥ 0, E s ≤ C₀ * (s + 1) ^ (-α))
    (hderiv : ∀ s ∈ Ioi 0, deriv E s + Q s ≤ C₀ * (s + 1) ^ (-β)) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ t ≥ 0,
      ∫ s in (0 : ℝ)..t, (s + 1) ^ γ * Q s ≤ C₁ * (1 + (t + 1) ^ (γ - α)) := by
  refine ⟨C₀ * max 1 ((γ + 1) / (γ - α)),
    mul_nonneg hC₀ (le_trans zero_le_one (le_max_left _ _)), fun t ht ↦ ?_⟩
  have h := weighted_integral_of_dissipation_ineq ht hC₀ hγ hγα hαβ (hE_nonneg t ht)
    (hE_cont.mono Icc_subset_Ici_self) (hE_diff.mono Ioo_subset_Ioi_self)
    (hQ_cont.mono Icc_subset_Ici_self) (fun s hs ↦ hE_bound s hs.1)
    (fun s hs ↦ hderiv s hs.1)
  have hm : 1 + ((γ + 1) / (γ - α)) * (t + 1) ^ (γ - α) ≤
      max 1 ((γ + 1) / (γ - α)) * (1 + (t + 1) ^ (γ - α)) := by
    rw [mul_add, mul_one]
    exact add_le_add (le_max_left _ _)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by linarith) _))
  exact h.trans ((mul_le_mul_of_nonneg_left hm hC₀).trans_eq (by ring))

/-- **Lower-bound ODE with integrable `(s + 1)^{-p}` damping (`p > 1`).** If `N` is continuous
on `[0, t]` (`t ≥ 0`), differentiable on `(0, t)`, `1 < p`, `0 ≤ N 0`, `0 ≤ a`, `0 ≤ b`, and
`deriv N s ≥ a - b * (s + 1) ^ (-p) * N s` on `(0, t)`, then
`Real.exp (-(b / (p - 1))) * (N 0 + a * t) ≤ N t`. -/
public theorem rpow_damping_ode_lower_bound {N : ℝ → ℝ} {t a b p : ℝ}
    (ht : 0 ≤ t) (hp : 1 < p) (hN0 : 0 ≤ N 0) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hN_cont : ContinuousOn N (Icc 0 t))
    (hN_diff : DifferentiableOn ℝ N (Ioo 0 t))
    (hderiv : ∀ s ∈ Ioo 0 t, a - b * (s + 1) ^ (-p) * N s ≤ deriv N s) :
    Real.exp (-(b / (p - 1))) * (N 0 + a * t) ≤ N t := by
  let c : ℝ := b / (p - 1)
  have hp1_pos : 0 < p - 1 := by linarith
  have hc_nn : 0 ≤ c := div_nonneg hb hp1_pos.le
  let φ : ℝ → ℝ := fun s ↦ Real.exp (-c * (s + 1) ^ (1 - p))
  let w : ℝ → ℝ := fun s ↦ φ s * N s - a * Real.exp (-c) * s
  have hw_cont : ContinuousOn w (Icc 0 t) :=
    (((continuousOn_const.mul (continuousOn_add_one_rpow (1 - p) 0 t
      (by norm_num))).rexp).mul hN_cont).sub (continuousOn_const.mul continuousOn_id)
  have hφ_bounds : ∀ s ∈ Icc 0 t, Real.exp (-c) ≤ φ s ∧ φ s ≤ 1 := fun s hs ↦ by
    have hpow_le : (s + 1) ^ (1 - p) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hs.1]) (by linarith)
    have hpow_nn : 0 ≤ (s + 1) ^ (1 - p) := Real.rpow_nonneg (by linarith [hs.1]) _
    exact ⟨Real.exp_le_exp.2 (by nlinarith), Real.exp_le_one_iff.2 (by nlinarith)⟩
  have hw_hasDeriv : ∀ s ∈ Ioo 0 t,
      HasDerivAt w (φ s * (deriv N s + b * (s + 1) ^ (-p) * N s) - a * Real.exp (-c)) s := by
    intro s hs
    have hNs := (hN_diff.differentiableAt (isOpen_Ioo.mem_nhds hs)).hasDerivAt
    have hφs := hasDerivAt_exp_mul_add_one_rpow (-c) (1 - p) s (by linarith [hs.1])
    have hcoef : -c * (1 - p) = b := by
      dsimp only [c]; field_simp [hp1_pos.ne']; ring
    have hexp_eq : 1 - p - 1 = -p := by ring
    rw [hcoef, hexp_eq] at hφs
    have hlin : HasDerivAt (fun x : ℝ ↦ a * Real.exp (-c) * x) (a * Real.exp (-c)) s := by
      simpa [mul_one] using (hasDerivAt_id s).const_mul (a * Real.exp (-c))
    convert (hφs.mul hNs).sub hlin using 1; dsimp only [φ]; ring
  have hw_mono : MonotoneOn w (Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hw_cont ?_ ?_
    · rw [interior_Icc]; exact fun s hs ↦ (hw_hasDeriv s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]; intro s hs; rw [(hw_hasDeriv s hs).deriv]
      have h1 : φ s * a ≤ φ s * (deriv N s + b * (s + 1) ^ (-p) * N s) :=
        mul_le_mul_of_nonneg_left (by linarith [hderiv s hs]) (Real.exp_pos _).le
      have h2 : a * Real.exp (-c) ≤ φ s * a := by
        rw [mul_comm a]
        exact mul_le_mul_of_nonneg_right (hφ_bounds s (Ioo_subset_Icc_self hs)).1 ha
      linarith
  have hwt := hw_mono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  simp only [w, φ, zero_add, Real.one_rpow, mul_one, mul_zero, sub_zero] at hwt
  have hmid : Real.exp (-c) * (N 0 + a * t) ≤ φ t * N t := by dsimp only [φ] at hwt ⊢; linarith
  have hNt_nn : 0 ≤ N t :=
    nonneg_of_mul_nonneg_right
      ((mul_nonneg (Real.exp_pos _).le (add_nonneg hN0 (mul_nonneg ha ht))).trans hmid)
      (Real.exp_pos _)
  exact hmid.trans (mul_le_of_le_one_left hNt_nn (hφ_bounds t ⟨ht, le_rfl⟩).2)

/-- **Grönwall ODE upper bound with integrable `(s + 1)^{-p}` growth and `(s + 1)^q` forcing.**
If `M` is continuous on `[0, t]` (`t ≥ 0`), differentiable on `(0, t)`, `1 < p`, `-1 < q`,
`0 ≤ M 0`, `0 ≤ C₀`, `0 ≤ C₁`, and
`deriv M s ≤ C₀ * (s + 1) ^ (-p) * M s + C₁ * (s + 1) ^ q` on `(0, t)`, then
`M t ≤ Real.exp (C₀ / (p - 1)) * (M 0 + (C₁ / (q + 1)) * (t + 1) ^ (q + 1))`. -/
public theorem rpow_gronwall_upper_bound {M : ℝ → ℝ} {t C₀ C₁ p q : ℝ}
    (ht : 0 ≤ t) (hp : 1 < p) (hq : -1 < q) (hM0 : 0 ≤ M 0) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hM_cont : ContinuousOn M (Icc 0 t))
    (hM_diff : DifferentiableOn ℝ M (Ioo 0 t))
    (hderiv : ∀ s ∈ Ioo 0 t, deriv M s ≤ C₀ * (s + 1) ^ (-p) * M s + C₁ * (s + 1) ^ q) :
    M t ≤ Real.exp (C₀ / (p - 1)) * (M 0 + (C₁ / (q + 1)) * (t + 1) ^ (q + 1)) := by
  let c : ℝ := C₀ / (p - 1)
  have hp1_pos : 0 < p - 1 := by linarith
  have hq1_pos : 0 < q + 1 := by linarith
  have hc_nn : 0 ≤ c := div_nonneg hC₀ hp1_pos.le
  let ψ : ℝ → ℝ := fun s ↦ Real.exp (c * (s + 1) ^ (1 - p))
  let src : ℝ → ℝ := fun s ↦ Real.exp c * C₁ / (q + 1) * (s + 1) ^ (q + 1)
  let w : ℝ → ℝ := fun s ↦ ψ s * M s - src s
  have hw_cont : ContinuousOn w (Icc 0 t) :=
    (((continuousOn_const.mul (continuousOn_add_one_rpow (1 - p) 0 t
      (by norm_num))).rexp).mul hM_cont).sub
      (continuousOn_const.mul (continuousOn_add_one_rpow (q + 1) 0 t (by norm_num)))
  have hψ_bounds : ∀ s ∈ Icc 0 t, 1 ≤ ψ s ∧ ψ s ≤ Real.exp c := fun s hs ↦ by
    have hpow_le : (s + 1) ^ (1 - p) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hs.1]) (by linarith)
    have hpow_nn : 0 ≤ (s + 1) ^ (1 - p) := Real.rpow_nonneg (by linarith [hs.1]) _
    exact ⟨Real.one_le_exp (by nlinarith), Real.exp_le_exp.2 (by nlinarith)⟩
  have hw_hasDeriv : ∀ s ∈ Ioo 0 t,
      HasDerivAt w
        (ψ s * (deriv M s - C₀ * (s + 1) ^ (-p) * M s) - Real.exp c * C₁ * (s + 1) ^ q) s := by
    intro s hs
    have hMs := (hM_diff.differentiableAt (isOpen_Ioo.mem_nhds hs)).hasDerivAt
    have hψs := hasDerivAt_exp_mul_add_one_rpow c (1 - p) s (by linarith [hs.1])
    have hcoef : c * (1 - p) = -C₀ := by
      dsimp only [c]; field_simp [hp1_pos.ne']; ring
    have hexp_eq : 1 - p - 1 = -p := by ring
    rw [hcoef, hexp_eq] at hψs
    have hsrcs : HasDerivAt src (Real.exp c * C₁ * (s + 1) ^ q) s := by
      have h := (hasDerivAt_add_one_rpow (q + 1) s (by linarith [hs.1])).const_mul
        (Real.exp c * C₁ / (q + 1))
      convert h using 1
      rw [show q + 1 - 1 = q by ring]; field_simp [hq1_pos.ne']
    convert (hψs.mul hMs).sub hsrcs using 1; dsimp only [ψ]; ring
  have hw_anti : AntitoneOn w (Icc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hw_cont ?_ ?_
    · rw [interior_Icc]; exact fun s hs ↦ (hw_hasDeriv s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]; intro s hs; rw [(hw_hasDeriv s hs).deriv]
      have h1 : ψ s * (deriv M s - C₀ * (s + 1) ^ (-p) * M s) ≤ ψ s * (C₁ * (s + 1) ^ q) :=
        mul_le_mul_of_nonneg_left (by linarith [hderiv s hs]) (Real.exp_pos _).le
      have h2 : ψ s * (C₁ * (s + 1) ^ q) ≤ Real.exp c * C₁ * (s + 1) ^ q := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hψ_bounds s (Ioo_subset_Icc_self hs)).2 hC₁)
          (Real.rpow_nonneg (by linarith [hs.1]) _)
      linarith
  have hwt := hw_anti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  simp only [w, ψ, src, zero_add, Real.one_rpow, mul_one] at hwt
  have hsrc0_nn : 0 ≤ Real.exp c * C₁ / (q + 1) := by positivity
  have hle_psi : ψ t * M t ≤ Real.exp c * (M 0 + (C₁ / (q + 1)) * (t + 1) ^ (q + 1)) := by
    dsimp only [ψ] at hwt ⊢
    have hmul : Real.exp c * C₁ / (q + 1) * (t + 1) ^ (q + 1) =
        Real.exp c * ((C₁ / (q + 1)) * (t + 1) ^ (q + 1)) := by ring
    linarith
  rcases le_or_gt 0 (M t) with hMt | hMt
  · exact (le_mul_of_one_le_left hMt (hψ_bounds t ⟨ht, le_rfl⟩).1).trans hle_psi
  · have hrhs_nn : 0 ≤ Real.exp c * (M 0 + (C₁ / (q + 1)) * (t + 1) ^ (q + 1)) :=
      mul_nonneg (Real.exp_pos _).le (add_nonneg hM0 (mul_nonneg (div_nonneg hC₁ hq1_pos.le)
        (Real.rpow_nonneg (by linarith) _)))
    exact hMt.le.trans hrhs_nn

end PolynomialODE

/-! ### 3. Linear Heat-Equation Sharp `L²` Sobolev Lower Bound -/

section HeatSobolevLower

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For `c₀ ∈ L²(E, ℝ)` and `τ > 0`, the heat convolution `TauCeti.heatKernel τ ⋆ c₀` lies in
`L²(E, ℝ)`. -/
public theorem memLp_two_heatKernel_convolution {c₀ : E → ℝ} (hc₀₂ : MemLp c₀ 2 volume)
    {τ : ℝ} (hτ : 0 < τ) :
    MemLp (TauCeti.heatKernel τ ⋆ c₀) 2 volume := by
  let τ' : ℝ≥0 := ⟨τ, hτ.le⟩
  have hτ' : τ' ≠ 0 := Subtype.coe_ne_coe.1 hτ.ne'
  have hae := TauCeti.heatSemigroup_ae_eq_convolution (E := E) (F := ℝ)
    ENNReal.ofNat_ne_top hτ' hc₀₂
  exact (Lp.memLp (TauCeti.heatSemigroup (E := E) (F := ℝ) ENNReal.ofNat_ne_top τ'
    (hc₀₂.toLp c₀))).ae_eq hae

/-- For `c₀ ∈ L²(E, ℝ)`, `D > 0`, and `t ≥ 0`, the complexified heat flow
`x ↦ ((if t = 0 then c₀ x else (TauCeti.heatKernel (D * t) ⋆ c₀) x : ℝ) : ℂ)` lies in
`L²(E, ℂ)`. -/
public theorem memLp_two_heatKernel_convolution_ite {c₀ : E → ℝ} (hc₀₂ : MemLp c₀ 2 volume)
    {D : ℝ} (hD : 0 < D) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (fun x : E ↦
      ((if t = 0 then c₀ x else (TauCeti.heatKernel (D * t) ⋆ c₀) x : ℝ) : ℂ)) 2 volume := by
  have hreal : MemLp (fun x : E ↦
      if t = 0 then c₀ x else (TauCeti.heatKernel (D * t) ⋆ c₀) x) 2 volume := by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simpa using hc₀₂
    · simpa [ite_eq_right ht_pos.ne'] using
        memLp_two_heatKernel_convolution hc₀₂ (mul_pos hD ht_pos)
  exact hreal.continuousLinearMap_comp Complex.ofRealCLM

private lemma ofReal_heatKernel_convolution_eq {c₀ : E → ℝ} (hc₀ : Integrable c₀)
    {τ : ℝ} (hτ : 0 < τ) (x : E) :
    ((TauCeti.heatKernel τ ⋆ c₀) x : ℂ) =
      ((fun y : E ↦ (TauCeti.heatKernel τ y : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ]
        (fun y : E ↦ (c₀ y : ℂ))) x := by
  rw [convolution_def, convolution_def]
  have hint : Integrable (fun y : E ↦ TauCeti.heatKernel τ y * c₀ (x - y)) := by
    have hcomp : Integrable (fun y : E ↦ c₀ (x - y)) := hc₀.comp_sub_left x
    refine (hcomp.norm.const_mul
      ((4 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2))).mono' ?_ ?_
    · exact ((TauCeti.contDiff_heatKernel (k := ⊤) τ).continuous.aestronglyMeasurable).mul
        hcomp.aestronglyMeasurable
    · refine Eventually.of_forall fun y ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (TauCeti.heatKernel_pos hτ y).le]
      exact mul_le_mul_of_nonneg_right (TauCeti.heatKernel_le hτ y) (abs_nonneg _)
  simpa only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, ContinuousLinearMap.mul_apply',
    Complex.ofRealCLM_apply, Complex.ofReal_mul] using
      (Complex.ofRealCLM.integral_comp_comm hint).symm

/-- Exact Fourier transform of the complexified heat convolution `(K_τ ⋆ c₀)` in `L²(E, ℂ)` for
`c₀ ∈ L¹ ∩ L²(E, ℝ)`. -/
public theorem fourier_toLp_ofReal_heatKernel_convolution {c₀ : E → ℝ}
    (hc₀₁ : Integrable c₀) {τ : ℝ} (hτ : 0 < τ)
    (hconv : MemLp (fun x : E ↦ ((TauCeti.heatKernel τ ⋆ c₀) x : ℂ)) 2 volume) :
    (𝓕 (hconv.toLp (fun x : E ↦ ((TauCeti.heatKernel τ ⋆ c₀) x : ℂ))) :
        Lp ℂ 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ : E ↦ (Real.exp (-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2)) : ℂ) *
        𝓕 (fun x : E ↦ (c₀ x : ℂ)) ξ := by
  let k_c : E → ℂ := fun y ↦ (TauCeti.heatKernel τ y : ℂ)
  let c₀_c : E → ℂ := fun y ↦ (c₀ y : ℂ)
  have hk_int : Integrable k_c :=
    Complex.ofRealCLM.integrable_comp (TauCeti.integrable_heatKernel hτ)
  have hc₀_int : Integrable c₀_c := Complex.ofRealCLM.integrable_comp hc₀₁
  have hconv_eq : (fun x : E ↦ ((TauCeti.heatKernel τ ⋆ c₀) x : ℂ)) =
      k_c ⋆[ContinuousLinearMap.mul ℂ ℂ] c₀_c :=
    funext (ofReal_heatKernel_convolution_eq hc₀₁ hτ)
  have huc_int : Integrable (fun x : E ↦ ((TauCeti.heatKernel τ ⋆ c₀) x : ℂ)) := by
    rw [hconv_eq]
    exact hk_int.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hc₀_int
  filter_upwards [huc_int.coeFn_fourier_toLp hconv] with ξ hξ
  rw [hξ, hconv_eq, Real.fourier_mul_convolution_eq hk_int hc₀_int ξ]
  simp only [k_c, c₀_c, TauCeti.fourier_heatKernel hτ ξ]

/-- Every positive-time heat convolution `K_τ ⋆ c₀` of `c₀ ∈ L¹ ∩ L²(E, ℝ)` lies in
`\dot{H}^k(E, ℂ)` for every `k : ℕ`. -/
public theorem memHomSobolev_ofReal_heatKernel_convolution {c₀ : E → ℝ}
    (hc₀₁ : Integrable c₀) (hc₀₂ : MemLp c₀ 2 volume) {τ : ℝ} (hτ : 0 < τ) (k : ℕ)
    (hconv : MemLp (fun x : E ↦ ((TauCeti.heatKernel τ ⋆ c₀) x : ℂ)) 2 volume) :
    Lp.MemHomSobolev (k : ℝ)
      (hconv.toLp (fun x : E ↦ ((TauCeti.heatKernel τ ⋆ c₀) x : ℂ))) := by
  let c₀_c : E → ℂ := fun y ↦ (c₀ y : ℂ)
  have hc₀c₁ : Integrable c₀_c := Complex.ofRealCLM.integrable_comp hc₀₁
  have hc₀c₂ : MemLp c₀_c 2 volume := hc₀₂.continuousLinearMap_comp Complex.ofRealCLM
  have hF_sq : Integrable (fun ξ : E ↦ ‖𝓕 c₀_c ξ‖ ^ 2) volume :=
    (hc₀c₁.memLp_fourier_two hc₀c₂).norm.integrable_sq
  let a : ℝ := 8 * Real.pi ^ 2 * τ
  have ha : 0 < a := by positivity
  let M : ℝ := (2 * Real.pi) ^ (2 * k) * (a⁻¹ ^ k * (k.factorial : ℝ))
  rw [Lp.memHomSobolev_iff]
  have hae_eq : (fun ξ : E ↦ (2 * Real.pi * ‖ξ‖) ^ (2 * (k : ℝ)) *
      ‖(𝓕 (hconv.toLp (fun x : E ↦ ((TauCeti.heatKernel τ ⋆ c₀) x : ℂ))) :
        Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2) =ᵐ[volume]
      fun ξ : E ↦ (2 * Real.pi * ‖ξ‖) ^ (2 * k) *
        (Real.exp (-(a * ‖ξ‖ ^ 2)) * ‖𝓕 c₀_c ξ‖ ^ 2) := by
    filter_upwards [fourier_toLp_ofReal_heatKernel_convolution hc₀₁ hτ hconv] with ξ hξ
    rw [hξ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
    have hexp : (Real.exp (-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2))) ^ 2 = Real.exp (-(a * ‖ξ‖ ^ 2)) := by
      rw [← Real.exp_nat_mul]; congr 1; simp only [a, Nat.cast_ofNat]; ring
    have hrpow : (2 * Real.pi * ‖ξ‖) ^ (2 * (k : ℝ)) = (2 * Real.pi * ‖ξ‖) ^ (2 * k) := by
      rw [← Real.rpow_natCast (2 * Real.pi * ‖ξ‖) (2 * k)]; congr 1; push_cast; ring
    rw [hexp, hrpow]
  refine (integrable_congr hae_eq).2 ?_
  refine (hF_sq.const_mul M).mono' ?_ ?_
  · have hcont : Continuous
        (fun ξ : E ↦ (2 * Real.pi * ‖ξ‖) ^ (2 * k) * Real.exp (-(a * ‖ξ‖ ^ 2))) := by fun_prop
    exact (hcont.aestronglyMeasurable.mul hF_sq.aestronglyMeasurable).congr
      (Eventually.of_forall fun ξ ↦ by dsimp only [Pi.mul_apply]; ring)
  · refine Eventually.of_forall fun ξ ↦ ?_
    rw [Real.norm_of_nonneg (by positivity)]
    have hpow_fac : (a * ‖ξ‖ ^ 2) ^ k * Real.exp (-(a * ‖ξ‖ ^ 2)) ≤ (k.factorial : ℝ) := by
      have h0 : (a * ‖ξ‖ ^ 2) ^ k / (k.factorial : ℝ) ≤ Real.exp (a * ‖ξ‖ ^ 2) :=
        Real.pow_div_factorial_le_exp (a * ‖ξ‖ ^ 2) (by positivity) k
      have hfac_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.2 (Nat.factorial_pos k)
      have h1 : (a * ‖ξ‖ ^ 2) ^ k ≤ Real.exp (a * ‖ξ‖ ^ 2) * (k.factorial : ℝ) := by
        simpa [div_eq_mul_inv, mul_assoc, hfac_pos.ne'] using
          mul_le_mul_of_nonneg_right h0 hfac_pos.le
      calc (a * ‖ξ‖ ^ 2) ^ k * Real.exp (-(a * ‖ξ‖ ^ 2))
          ≤ (Real.exp (a * ‖ξ‖ ^ 2) * (k.factorial : ℝ)) * Real.exp (-(a * ‖ξ‖ ^ 2)) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = (k.factorial : ℝ) := by
            rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    have hbound : (2 * Real.pi * ‖ξ‖) ^ (2 * k) * Real.exp (-(a * ‖ξ‖ ^ 2)) ≤ M := by
      have hpow_eq : (2 * Real.pi * ‖ξ‖) ^ (2 * k) =
          (2 * Real.pi) ^ (2 * k) * (a⁻¹ ^ k * (a * ‖ξ‖ ^ 2) ^ k) := by
        rw [mul_pow, pow_mul ‖ξ‖ 2 k, mul_pow a (‖ξ‖ ^ 2) k, ← mul_assoc (a⁻¹ ^ k),
          ← mul_pow a⁻¹ a k, inv_mul_cancel₀ ha.ne', one_pow, one_mul]
      rw [hpow_eq, mul_assoc ((2 * Real.pi) ^ (2 * k)), mul_assoc (a⁻¹ ^ k)]
      dsimp only [M]; gcongr
    calc (2 * Real.pi * ‖ξ‖) ^ (2 * k) * (Real.exp (-(a * ‖ξ‖ ^ 2)) * ‖𝓕 c₀_c ξ‖ ^ 2)
        = ((2 * Real.pi * ‖ξ‖) ^ (2 * k) * Real.exp (-(a * ‖ξ‖ ^ 2))) * ‖𝓕 c₀_c ξ‖ ^ 2 := by
            ring
      _ ≤ M * ‖𝓕 c₀_c ξ‖ ^ 2 := mul_le_mul_of_nonneg_right hbound (sq_nonneg _)

/-- **Sharp `d`-dimensional linear heat-equation homogeneous Sobolev lower bound.** Let `E` be a
finite-dimensional real inner product space of dimension `d := Module.finrank ℝ E > 0`, let
`c₀ : E → ℝ` satisfy `c₀ ∈ L¹ ∩ L²`, `0 < ∫ x, c₀ x`, and `c₀ ∈ \dot{H}^k` for `k : ℕ`, and let
`D > 0`. Then for the linear heat flow `u(t) = c₀` (`t = 0`), `u(t) = K_{Dt} ⋆ c₀` (`t > 0`),
there exists `c₁ > 0` such that `c₁ (t + 1)^{-(k + d/2)} ≤ ‖u(t)‖_{\dot{H}^k}^2` for every
`t ≥ 0`. -/
public theorem exists_heatKernel_convolution_homSobolev_lower_bound
    (hdim : 0 < Module.finrank ℝ E)
    {c₀ : E → ℝ} (hc₀₁ : Integrable c₀) (hc₀₂ : MemLp c₀ 2 volume)
    (hmass : 0 < ∫ x, c₀ x)
    {D : ℝ} (hD : 0 < D) (k : ℕ)
    (hc₀_sob : Lp.MemHomSobolev (k : ℝ)
      ((hc₀₂.continuousLinearMap_comp Complex.ofRealCLM).toLp (fun x ↦ (c₀ x : ℂ)))) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ (t : ℝ), 0 ≤ t →
      ∀ hu : MemLp (fun x : E ↦
        ((if t = 0 then c₀ x else (TauCeti.heatKernel (D * t) ⋆ c₀) x : ℝ) : ℂ)) 2 volume,
        c₁ * (t + 1) ^ (-((k : ℝ) + (Module.finrank ℝ E : ℝ) / 2)) ≤
          Lp.homSobolevNorm (k : ℝ) (hu.toLp _) ^ 2 := by
  let d : ℕ := Module.finrank ℝ E
  let v₁ : ℝ := volume.real (Metric.ball (0 : E) 1)
  have hv₁_pos : 0 < v₁ := by
    have hne_top : volume (Metric.ball (0 : E) 1) ≠ ⊤ := isBounded_ball.measure_lt_top.ne
    have hpos : 0 < volume (Metric.ball (0 : E) 1) :=
      isOpen_ball.measure_pos volume ⟨0, mem_ball_self zero_lt_one⟩
    exact ENNReal.toReal_pos hpos.ne' hne_top
  let c_vol : ℝ := (1 - (1 / 2 : ℝ) ^ d) * v₁
  have hc_vol_pos : 0 < c_vol := by
    have hhalf_lt : (1 / 2 : ℝ) ^ d < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hdim.ne'
    exact mul_pos (sub_pos.2 hhalf_lt) hv₁_pos
  let c₀_c : E → ℂ := fun x ↦ (c₀ x : ℂ)
  have hc₀c₁ : Integrable c₀_c := Complex.ofRealCLM.integrable_comp hc₀₁
  have hc₀c₂ : MemLp c₀_c 2 volume := hc₀₂.continuousLinearMap_comp Complex.ofRealCLM
  have hF0 : 𝓕 c₀_c 0 = ((∫ x, c₀ x : ℝ) : ℂ) := by
    rw [Real.fourier_eq']
    have h0 : (fun v : E ↦
        Complex.exp (↑(-2 * Real.pi * @inner ℝ _ _ v (0 : E)) * Complex.I) • c₀_c v) =
        fun v ↦ Complex.ofRealCLM (c₀ v) := by
      ext v
      simp [c₀_c, inner_zero_right]
    rw [h0]; exact Complex.ofRealCLM.integral_comp_comm hc₀₁
  let m₀ : ℝ := (∫ x, c₀ x) / 2
  have hm₀ : 0 < m₀ := half_pos hmass
  have hF0_norm : ‖𝓕 c₀_c 0‖ = ∫ x, c₀ x := by
    rw [hF0, Complex.norm_real, Real.norm_of_nonneg hmass.le]
  obtain ⟨δ, hδ, hδ_bound⟩ := Metric.continuousAt_iff.1 hc₀c₁.continuous_fourier.continuousAt.norm
    m₀ hm₀
  let cδ : ℝ := min (δ / 2) (1 / Real.sqrt D)
  have hcδ : 0 < cδ := lt_min (half_pos hδ) (one_div_pos.2 (Real.sqrt_pos.2 hD))
  let c₁ : ℝ := c_vol * m₀ ^ 2 * Real.exp (-(8 * Real.pi ^ 2)) * Real.pi ^ (2 * k) *
    cδ ^ (2 * k + d)
  refine ⟨c₁, by positivity, fun t ht hu ↦ ?_⟩
  let r : ℝ := min (δ / 2) (1 / Real.sqrt (D * (t + 1)))
  have hr : 0 < r := lt_min (half_pos hδ) (one_div_pos.2 (Real.sqrt_pos.2 (by positivity)))
  let A : Set E := Metric.closedBall (0 : E) r \ Metric.closedBall (0 : E) (r / 2)
  have hF_lower : ∀ ξ ∈ A, m₀ ^ 2 ≤ ‖𝓕 c₀_c ξ‖ ^ 2 := fun ξ hξ ↦ by
    have hξ_lt : dist ξ 0 < δ := by
      rw [dist_zero_right]
      exact (mem_closedBall_zero_iff.1 hξ.1).trans_lt
        (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ))
    have hdiff := hδ_bound hξ_lt
    rw [Real.dist_eq, abs_lt, hF0_norm] at hdiff
    have hm_le : m₀ ≤ ‖𝓕 c₀_c ξ‖ := by dsimp only [m₀] at hdiff ⊢; linarith [hdiff.1]
    exact pow_le_pow_left₀ hm₀.le hm_le 2
  have hvol_closedBall : ∀ {ρ : ℝ}, 0 ≤ ρ →
      volume.real (Metric.closedBall (0 : E) ρ) = ρ ^ d * v₁ := fun hρ ↦ by
    rw [Measure.real, Measure.addHaar_closedBall (volume : Measure E) (0 : E) hρ,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hρ _)]
    rfl
  have hvol_A : volume.real A = c_vol * r ^ d := by
    have hsub : Metric.closedBall (0 : E) (r / 2) ⊆ Metric.closedBall (0 : E) r :=
      closedBall_subset_closedBall (by linarith)
    have hne_top_r : volume (Metric.closedBall (0 : E) r) ≠ ⊤ :=
      (isCompact_closedBall (0 : E) r).measure_lt_top.ne
    have hne_top_r2 : volume (Metric.closedBall (0 : E) (r / 2)) ≠ ⊤ :=
      (isCompact_closedBall (0 : E) (r / 2)).measure_lt_top.ne
    rw [Measure.real, measure_sdiff hsub measurableSet_closedBall.nullMeasurableSet hne_top_r2,
      ENNReal.toReal_sub_of_le (measure_mono hsub) hne_top_r]
    change volume.real (Metric.closedBall (0 : E) r) -
        volume.real (Metric.closedBall (0 : E) (r / 2)) = c_vol * r ^ d
    rw [hvol_closedBall hr.le, hvol_closedBall (by positivity)]
    dsimp only [c_vol]
    rw [div_pow, div_eq_mul_inv, ← inv_pow, show (2⁻¹ : ℝ) = 1 / 2 by norm_num]
    ring
  let c_int : ℝ := m₀ ^ 2 * Real.exp (-(8 * Real.pi ^ 2)) * Real.pi ^ (2 * k) * r ^ (2 * k)
  have hsob_mem : Lp.MemHomSobolev (k : ℝ) (hu.toLp _) := by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simpa only [ite_true] using hc₀_sob
    · have hconv_eq : (fun x : E ↦
          ((if t = 0 then c₀ x else (TauCeti.heatKernel (D * t) ⋆ c₀) x : ℝ) : ℂ)) =
          fun x ↦ ((TauCeti.heatKernel (D * t) ⋆ c₀) x : ℂ) := by
        ext x; simp [ite_eq_right ht_pos.ne']
      have hu' : MemLp (fun x ↦ ((TauCeti.heatKernel (D * t) ⋆ c₀) x : ℂ)) 2 volume := by
        simpa [hconv_eq] using hu
      simpa [hconv_eq] using memHomSobolev_ofReal_heatKernel_convolution hc₀₁ hc₀₂
        (mul_pos hD ht_pos) k hu'
  have hae_Fourier_bound : ∀ᵐ ξ ∂(volume.restrict A),
      c_int ≤ (2 * Real.pi * ‖ξ‖) ^ (2 * (k : ℝ)) *
        ‖(𝓕 (hu.toLp _) : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 := by
    have hF_ae : (𝓕 (hu.toLp _) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume]
        fun ξ ↦ (Real.exp (-(4 * Real.pi ^ 2 * (D * t) * ‖ξ‖ ^ 2)) : ℂ) * 𝓕 c₀_c ξ := by
      rcases eq_or_lt_of_le ht with rfl | ht_pos
      · filter_upwards [hc₀c₁.coeFn_fourier_toLp hc₀c₂] with ξ hξ
        simp only [mul_zero]; simpa [ite_true, c₀_c] using hξ
      · have hconv_eq : (fun x : E ↦
            ((if t = 0 then c₀ x else (TauCeti.heatKernel (D * t) ⋆ c₀) x : ℝ) : ℂ)) =
            fun x ↦ ((TauCeti.heatKernel (D * t) ⋆ c₀) x : ℂ) := by
          ext x; simp [ite_eq_right ht_pos.ne']
        have hu' : MemLp (fun x ↦ ((TauCeti.heatKernel (D * t) ⋆ c₀) x : ℂ)) 2 volume := by
          simpa [hconv_eq] using hu
        filter_upwards [fourier_toLp_ofReal_heatKernel_convolution hc₀₁
          (mul_pos hD ht_pos) hu'] with ξ hξ
        simpa [hconv_eq, c₀_c] using hξ
    rw [ae_restrict_iff' (measurableSet_closedBall.diff measurableSet_closedBall)]
    filter_upwards [hF_ae] with ξ hξ_eq hξA
    rw [hξ_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
    have hξ_low : r / 2 ≤ ‖ξ‖ := le_of_lt (not_le.1 (mt mem_closedBall_zero_iff.2 hξA.2))
    have hξ_hi : ‖ξ‖ ≤ r := mem_closedBall_zero_iff.1 hξA.1
    have hweight : (Real.pi * r) ^ (2 * k) ≤ (2 * Real.pi * ‖ξ‖) ^ (2 * (k : ℝ)) := by
      have hrpow : (2 * Real.pi * ‖ξ‖) ^ (2 * (k : ℝ)) = (2 * Real.pi * ‖ξ‖) ^ (2 * k) := by
        rw [← Real.rpow_natCast (2 * Real.pi * ‖ξ‖) (2 * k)]; congr 1; push_cast; ring
      rw [hrpow]; exact pow_le_pow_left₀ (by positivity) (by nlinarith [Real.pi_pos]) (2 * k)
    have hexp_low : Real.exp (-(8 * Real.pi ^ 2)) ≤
        (Real.exp (-(4 * Real.pi ^ 2 * (D * t) * ‖ξ‖ ^ 2))) ^ 2 := by
      rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.2 ?_
      have hξ_sq : ‖ξ‖ ^ 2 ≤ 1 / (D * (t + 1)) := by
        calc ‖ξ‖ ^ 2 ≤ (1 / Real.sqrt (D * (t + 1))) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (hξ_hi.trans (min_le_right _ _)) 2
          _ = 1 / (D * (t + 1)) := by rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
      have hmul_le : D * t * ‖ξ‖ ^ 2 ≤ 1 := by
        calc D * t * ‖ξ‖ ^ 2 ≤ D * (t + 1) * (1 / (D * (t + 1))) :=
              mul_le_mul (by nlinarith [hD]) hξ_sq (sq_nonneg _) (by positivity)
          _ = 1 := mul_one_div_cancel (by positivity)
      rw [show (Nat.cast 2 : ℝ) * -(4 * Real.pi ^ 2 * (D * t) * ‖ξ‖ ^ 2) =
        -(8 * Real.pi ^ 2 * (D * t * ‖ξ‖ ^ 2)) by simp only [Nat.cast_ofNat]; ring]
      nlinarith [sq_nonneg Real.pi]
    have hmul_rhs := mul_le_mul hweight
      (mul_le_mul hexp_low (hF_lower ξ hξA) (by positivity) (by positivity))
      (by positivity) (by positivity)
    calc c_int = (Real.pi * r) ^ (2 * k) * (Real.exp (-(8 * Real.pi ^ 2)) * m₀ ^ 2) := by
          simp only [c_int, mul_pow]; ring
      _ ≤ _ := hmul_rhs
  have hint_sob := (Lp.memHomSobolev_iff).1 hsob_mem
  have hint_A_const : IntegrableOn (fun _ : E ↦ c_int) A volume :=
    integrableOn_const ((measure_mono Set.sdiff_subset).trans_lt
      (isCompact_closedBall (0 : E) r).measure_lt_top |>.ne)
  have hlow_A : c_vol * m₀ ^ 2 * Real.exp (-(8 * Real.pi ^ 2)) * Real.pi ^ (2 * k) *
        r ^ (2 * k + d) ≤
      ∫ ξ in A, (2 * Real.pi * ‖ξ‖) ^ (2 * (k : ℝ)) *
        ‖(𝓕 (hu.toLp _) : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 := by
    have h1 := setIntegral_mono_ae_restrict hint_A_const hint_sob.integrableOn hae_Fourier_bound
    rw [setIntegral_const, smul_eq_mul, hvol_A] at h1
    refine le_trans (le_of_eq ?_) h1; simp only [c_int, pow_add]; ring
  have hA_le_univ : ∫ ξ in A, (2 * Real.pi * ‖ξ‖) ^ (2 * (k : ℝ)) *
        ‖(𝓕 (hu.toLp _) : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 ≤
      Lp.homSobolevNorm (k : ℝ) (hu.toLp _) ^ 2 := by
    rw [Lp.homSobolevNorm_sq_eq_integral hsob_mem]
    exact setIntegral_le_integral hint_sob (Eventually.of_forall fun ξ ↦
      mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _))
  have hr_lower : cδ * (t + 1) ^ (-(1 / 2 : ℝ)) ≤ r := by
    have hsqrt_ge : 1 ≤ Real.sqrt (t + 1) := by
      simpa using Real.sqrt_le_sqrt (by linarith : 1 ≤ t + 1)
    rw [Real.rpow_neg (by linarith), ← Real.sqrt_eq_rpow, ← one_div]
    refine le_min ?_ ?_
    · calc cδ * (1 / Real.sqrt (t + 1)) ≤ (δ / 2) * (1 / Real.sqrt (t + 1)) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
        _ ≤ (δ / 2) * 1 :=
            mul_le_mul_of_nonneg_left (div_le_one_of_le₀ hsqrt_ge (by positivity)) (by positivity)
        _ = δ / 2 := mul_one _
    · calc cδ * (1 / Real.sqrt (t + 1)) ≤ (1 / Real.sqrt D) * (1 / Real.sqrt (t + 1)) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = 1 / Real.sqrt (D * (t + 1)) := by rw [Real.sqrt_mul hD.le]; field_simp
  have hr_pow : cδ ^ (2 * k + d) * (t + 1) ^ (-((k : ℝ) + (d : ℝ) / 2)) ≤ r ^ (2 * k + d) := by
    have hp := pow_le_pow_left₀ (by positivity) hr_lower (2 * k + d)
    rw [mul_pow, ← Real.rpow_natCast ((t + 1) ^ (-(1 / 2 : ℝ))) (2 * k + d),
      ← Real.rpow_mul (by linarith)] at hp
    rwa [show -(1 / 2 : ℝ) * ((2 * k + d : ℕ) : ℝ) = -((k : ℝ) + (d : ℝ) / 2) by
      push_cast; ring] at hp
  exact (show c₁ * (t + 1) ^ (-((k : ℝ) + (d : ℝ) / 2)) ≤ _ by
    dsimp only [c₁]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hr_pow (by positivity)).trans
    (hlow_A.trans hA_le_univ)

/-- **Time derivative of the rescaled heat convolution for bounded data.** If `g : E → F` is
`AEStronglyMeasurable` and essentially bounded (`∀ᵐ y, ‖g y‖ ≤ M`), `D > 0`, and `t > 0`, then
`HasDerivAt (fun s ↦ (TauCeti.heatKernel (D * s) ⋆ g) x)
(D • Δ (TauCeti.heatKernel (D * t) ⋆ g) x) t`. -/
public theorem hasDerivAt_heatKernel_convolution_mul {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : E → F} {M D t : ℝ} (hD : 0 < D) (ht : 0 < t)
    (hg : AEStronglyMeasurable g) (hM : ∀ᵐ y, ‖g y‖ ≤ M) (x : E) :
    HasDerivAt (fun s ↦ (TauCeti.heatKernel (D * s) ⋆ g) x)
      (D • Δ (TauCeti.heatKernel (D * t) ⋆ g) x) t := by
  let _ := hg
  have h1 := TauCeti.hasDerivAt_heatKernel_convolution (mul_pos hD ht) hM x
  have hlin : HasDerivAt (fun s : ℝ ↦ D * s) D t := by
    simpa [mul_one] using (hasDerivAt_id t).const_mul D
  simpa only [Function.comp_def] using h1.scomp t hlin

/-- **Time derivative of the rescaled heat convolution for `L¹` data.** If `c₀ : E → ℝ` is
integrable, `D > 0`, and `t > 0`, then `u(s) = K_{Ds} ⋆ c₀` solves `∂_t u(t, x) = D Δ u(t, x)`
pointwise everywhere. -/
public theorem hasDerivAt_heatKernel_convolution_mul_of_integrable
    {c₀ : E → ℝ} (hc₀ : Integrable c₀) {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (x : E) :
    HasDerivAt (fun s ↦ (TauCeti.heatKernel (D * s) ⋆ c₀) x)
      (D * Δ (TauCeti.heatKernel (D * t) ⋆ c₀) x) t := by
  let s₀ : ℝ := D * (t / 2)
  have hs₀ : 0 < s₀ := by positivity
  let g₁ : E → ℝ := TauCeti.heatKernel s₀ ⋆ c₀
  let M : ℝ := (4 * Real.pi * s₀) ^ (-(Module.finrank ℝ E : ℝ) / 2) * ∫ y, ‖c₀ y‖
  have hg₁_bound : ∀ᵐ y, ‖g₁ y‖ ≤ M := Eventually.of_forall fun y ↦ by
    dsimp only [g₁]; rw [convolution_def]
    have hcomp : Integrable (fun z : E ↦ c₀ (y - z)) := hc₀.comp_sub_left y
    have hdom : Integrable (fun z : E ↦
        (4 * Real.pi * s₀) ^ (-(Module.finrank ℝ E : ℝ) / 2) * ‖c₀ (y - z)‖) :=
      hcomp.norm.const_mul _
    refine (norm_integral_le_of_norm_le hdom (Eventually.of_forall fun z ↦ ?_)).trans_eq ?_
    · rw [ContinuousLinearMap.lsmul_apply, smul_eq_mul, norm_mul,
        Real.norm_of_nonneg (TauCeti.heatKernel_pos hs₀ z).le]
      exact mul_le_mul_of_nonneg_right (TauCeti.heatKernel_le hs₀ z) (norm_nonneg _)
    · rw [integral_const_mul, integral_sub_left_eq_self (fun z ↦ ‖c₀ z‖) volume y]
  have hsemigroup_eq : ∀ {a : ℝ}, 0 < a → ∀ y : E,
      (TauCeti.heatKernel a ⋆ g₁) y = (TauCeti.heatKernel (a + s₀) ⋆ c₀) y := by
    intro a ha y
    have hL : ∀ u v w : ℝ, (ContinuousLinearMap.lsmul ℝ ℝ)
        ((ContinuousLinearMap.lsmul ℝ ℝ) u v) w =
        (ContinuousLinearMap.lsmul ℝ ℝ) u ((ContinuousLinearMap.lsmul ℝ ℝ) v w) := mul_assoc
    have hfg : ∀ᵐ z ∂(volume : Measure E),
        ConvolutionExistsAt (TauCeti.heatKernel a : E → ℝ) (TauCeti.heatKernel s₀ : E → ℝ) z
          (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
      Eventually.of_forall fun z ↦ convolutionExists_of_integrable_of_ae_norm_le
        (M := (4 * Real.pi * s₀) ^ (-(Module.finrank ℝ E : ℝ) / 2))
        (ContinuousLinearMap.lsmul ℝ ℝ) (TauCeti.integrable_heatKernel ha)
        (TauCeti.contDiff_heatKernel (k := ⊤) s₀).continuous.aestronglyMeasurable
        (Eventually.of_forall fun w ↦ by
          rw [Real.norm_of_nonneg (TauCeti.heatKernel_pos hs₀ w).le]
          exact TauCeti.heatKernel_le hs₀ w) z
    have hgk : ∀ᵐ z ∂(volume : Measure E),
        ConvolutionExistsAt (fun w : E ↦ ‖TauCeti.heatKernel s₀ w‖)
          (fun w : E ↦ ‖c₀ w‖) z (ContinuousLinearMap.mul ℝ ℝ) volume :=
      Eventually.of_forall fun z ↦ by
        have hcomp : Integrable (fun w : E ↦ ‖c₀ (z - w)‖) := hc₀.norm.comp_sub_left z
        refine (hcomp.const_mul ((4 * Real.pi * s₀) ^ (-(Module.finrank ℝ E : ℝ) / 2))).mono'
          (((TauCeti.contDiff_heatKernel (k := ⊤) s₀).continuous.norm.aestronglyMeasurable).mul
            hcomp.aestronglyMeasurable) (Eventually.of_forall fun w ↦ ?_)
        rw [ContinuousLinearMap.mul_apply', Real.norm_eq_abs, abs_mul, abs_norm, abs_norm,
          Real.norm_of_nonneg (TauCeti.heatKernel_pos hs₀ w).le]
        exact mul_le_mul_of_nonneg_right (TauCeti.heatKernel_le hs₀ w) (norm_nonneg _)
    have hfgk : ConvolutionExistsAt (fun w : E ↦ ‖TauCeti.heatKernel a w‖)
        ((fun w : E ↦ ‖TauCeti.heatKernel s₀ w‖) ⋆[ContinuousLinearMap.mul ℝ ℝ]
          fun w : E ↦ ‖c₀ w‖) y (ContinuousLinearMap.mul ℝ ℝ) volume := by
      have hconv_int := (TauCeti.integrable_heatKernel hs₀).norm.integrable_convolution
        (ContinuousLinearMap.mul ℝ ℝ) hc₀.norm
      have hcomp := hconv_int.comp_sub_left y
      refine (hcomp.const_mul ((4 * Real.pi * a) ^ (-(Module.finrank ℝ E : ℝ) / 2))).mono'
        (((TauCeti.contDiff_heatKernel (k := ⊤) a).continuous.norm.aestronglyMeasurable).mul
          hcomp.aestronglyMeasurable) (Eventually.of_forall fun w ↦ ?_)
      rw [ContinuousLinearMap.mul_apply', Real.norm_eq_abs, abs_mul, abs_norm,
        Real.norm_of_nonneg (TauCeti.heatKernel_pos ha w).le]
      have hpos_conv : 0 ≤ ((fun u : E ↦ ‖TauCeti.heatKernel s₀ u‖) ⋆[ContinuousLinearMap.mul ℝ ℝ]
          fun u : E ↦ ‖c₀ u‖) (y - w) := by
        rw [convolution_def]
        exact integral_nonneg fun u ↦ by
          simp only [ContinuousLinearMap.mul_apply']; exact mul_nonneg (abs_nonneg _) (abs_nonneg _)
      rw [abs_of_nonneg hpos_conv]
      exact mul_le_mul_of_nonneg_right (TauCeti.heatKernel_le ha w) hpos_conv
    have hassoc := MeasureTheory.convolution_assoc (μ := (volume : Measure E))
      (ν := (volume : Measure E)) (ContinuousLinearMap.lsmul ℝ ℝ) (ContinuousLinearMap.lsmul ℝ ℝ)
      (ContinuousLinearMap.lsmul ℝ ℝ) (ContinuousLinearMap.lsmul ℝ ℝ) hL (x₀ := y)
      (TauCeti.contDiff_heatKernel (k := ⊤) a).continuous.aestronglyMeasurable
      (TauCeti.contDiff_heatKernel (k := ⊤) s₀).continuous.aestronglyMeasurable
      hc₀.aestronglyMeasurable hfg hgk hfgk
    simpa only [g₁, TauCeti.heatKernel_convolution_heatKernel (E := E) ha hs₀] using hassoc.symm
  have ha₀ : 0 < D * t - s₀ := by simp only [s₀]; nlinarith [hD, ht]
  have hderiv := TauCeti.hasDerivAt_heatKernel_convolution ha₀ hg₁_bound x
  have hcomp := hderiv.comp t
    (by simpa [mul_one] using ((hasDerivAt_id t).const_mul D).sub_const s₀ :
      HasDerivAt (fun s : ℝ ↦ D * s - s₀) D t)
  have hev : (fun s : ℝ ↦ (TauCeti.heatKernel (D * s - s₀) ⋆ g₁) x) =ᶠ[𝓝 t]
      fun s : ℝ ↦ (TauCeti.heatKernel (D * s) ⋆ c₀) x := by
    filter_upwards [Ioi_mem_nhds (by linarith : t / 2 < t)] with s (hs : t / 2 < s)
    rw [hsemigroup_eq (by simp only [s₀]; nlinarith [hD] : 0 < D * s - s₀) x, sub_add_cancel]
  have hfn_eq : (TauCeti.heatKernel (D * t - s₀) ⋆ g₁) = (TauCeti.heatKernel (D * t) ⋆ c₀) := by
    ext y; rw [hsemigroup_eq ha₀ y, sub_add_cancel]
  rw [hfn_eq, mul_comm] at hcomp; exact hcomp.congr_of_eventuallyEq hev.symm

end HeatSobolevLower

/-! ### 4. Compile-Time Non-Vacuity and Sharpness Checks -/

section Examples

example :
    ∃ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))),
      f ≠ 0 ∧ Lp.MemHomSobolev 1 f ∧
      (2 * Real.pi * 1) ^ 2 *
          (‖f‖ ^ 2 - ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
            ‖(𝓕 f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) ξ‖ ^ 2) ≤
        ∫ ξ : EuclideanSpace ℝ (Fin 3), (2 * Real.pi * ‖ξ‖) ^ 2 *
          ‖(𝓕 f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) ξ‖ ^ 2 := by
  let g : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) := SchwartzMap.gaussian (b := 1) (by norm_num)
  let f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) := g.toLp 2
  have hf_ne : f ≠ 0 := fun h0 ↦ by
    have hae : (g : EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume] 0 := by
      have hc := (g.coeFn_toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))).symm
      change (g : EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume] (f : Lp ℂ 2 volume) at hc
      rw [h0] at hc; exact hc.trans (Lp.coeFn_zero ℂ 2 volume)
    obtain ⟨x, hx⟩ := hae.exists
    exact Complex.exp_ne_zero _
      ((by simp [g, SchwartzMap.gaussian_apply] : g x = Complex.exp (-(1 : ℂ) * (‖x‖ ^ 2 : ℝ))) ▸
        hx)
  have hf_sob := SchwartzMap.memHomSobolev_of_nonneg (E := EuclideanSpace ℝ (Fin 3)) (F := ℂ)
    zero_le_one g
  exact ⟨f, hf_ne, hf_sob, fourierSplitting_energy_lower hf_sob zero_le_one⟩

example :
    ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, ‖ξ‖ ^ (2 * 0) =
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) * (1 : ℝ) ^ (2 * 0) := by
  simp only [mul_zero, pow_zero, mul_one, setIntegral_const, smul_eq_mul]

example {t : ℝ} (ht : 0 ≤ t) :
    let E : ℝ → ℝ := fun s ↦ (s + 1) ^ (-2 : ℝ)
    let g : ℝ → ℝ := fun _ ↦ 0
    ContinuousOn E (Icc 0 t) ∧ DifferentiableOn ℝ E (Ioo 0 t) ∧ ContinuousOn g (Icc 0 t) ∧
      (∀ s ∈ Ioo 0 t, deriv E s + ((2 : ℝ) / (s + 1)) * E s ≤ g s) ∧
      (t + 1) ^ (2 : ℝ) * E t = E 0 + ∫ s in (0 : ℝ)..t, (s + 1) ^ (2 : ℝ) * g s := by
  intro E g
  have hE_cont : ContinuousOn E (Icc 0 t) := continuousOn_add_one_rpow (-2) 0 t (by norm_num)
  have hE_hasDeriv : ∀ s ∈ Ioo 0 t, HasDerivAt E ((-2 : ℝ) * (s + 1) ^ (-3 : ℝ)) s := fun s hs ↦
    (by norm_num : (-2 : ℝ) - 1 = -3) ▸ hasDerivAt_add_one_rpow (-2 : ℝ) s (by linarith [hs.1])
  have hE_diff : DifferentiableOn ℝ E (Ioo 0 t) :=
    fun s hs ↦ (hE_hasDeriv s hs).differentiableAt.differentiableWithinAt
  have hode : ∀ s ∈ Ioo 0 t, deriv E s + ((2 : ℝ) / (s + 1)) * E s ≤ g s := fun s hs ↦ by
    rw [(hE_hasDeriv s hs).deriv]
    have hs1 : 0 < s + 1 := by linarith [hs.1]
    have hsplit : (s + 1) ^ (-2 : ℝ) / (s + 1) = (s + 1) ^ (-3 : ℝ) := by
      rw [← Real.rpow_sub_one hs1.ne']; congr 1; norm_num
    calc (-2 : ℝ) * (s + 1) ^ (-3 : ℝ) + 2 / (s + 1) * (s + 1) ^ (-2 : ℝ)
        = (-2 : ℝ) * (s + 1) ^ (-3 : ℝ) + 2 * ((s + 1) ^ (-2 : ℝ) / (s + 1)) := by ring
      _ ≤ 0 := by rw [hsplit]; ring_nf; exact le_rfl
  refine ⟨hE_cont, hE_diff, continuousOn_const, hode, ?_⟩
  simp only [E, g, mul_zero, intervalIntegral.integral_zero, add_zero, zero_add, Real.one_rpow]
  rw [← Real.rpow_add (by linarith : 0 < t + 1), add_neg_cancel, Real.rpow_zero]

example {t : ℝ} (ht : 0 ≤ t) :
    let E : ℝ → ℝ := fun s ↦ (s + 1) ^ (-1 : ℝ)
    0 ≤ E 0 ∧ ContinuousOn E (Icc 0 t) ∧ DifferentiableOn ℝ E (Ioo 0 t) ∧
      (∀ s ∈ Ioo 0 t, deriv E s + ((2 : ℝ) / (s + 1)) * E s ≤ 1 * (s + 1) ^ (-2 : ℝ)) ∧
      E t ≤ (E 0 + 1 / ((2 : ℝ) + 1 - 2)) * (t + 1) ^ (-min (2 : ℝ) ((2 : ℝ) - 1)) := by
  intro E
  have hE0 : 0 ≤ E 0 := by simp [E]
  have hE_cont : ContinuousOn E (Icc 0 t) := continuousOn_add_one_rpow (-1) 0 t (by norm_num)
  have hE_hasDeriv : ∀ s ∈ Ioo 0 t, HasDerivAt E ((-1 : ℝ) * (s + 1) ^ (-2 : ℝ)) s := fun s hs ↦
    (by norm_num : (-1 : ℝ) - 1 = -2) ▸ hasDerivAt_add_one_rpow (-1 : ℝ) s (by linarith [hs.1])
  have hE_diff : DifferentiableOn ℝ E (Ioo 0 t) :=
    fun s hs ↦ (hE_hasDeriv s hs).differentiableAt.differentiableWithinAt
  have hode : ∀ s ∈ Ioo 0 t, deriv E s + ((2 : ℝ) / (s + 1)) * E s ≤ 1 * (s + 1) ^ (-2 : ℝ) := by
    intro s hs; rw [(hE_hasDeriv s hs).deriv]
    have hs1 : 0 < s + 1 := by linarith [hs.1]
    have hsplit : (s + 1) ^ (-1 : ℝ) / (s + 1) = (s + 1) ^ (-2 : ℝ) := by
      rw [← Real.rpow_sub_one hs1.ne']; congr 1; norm_num
    calc (-1 : ℝ) * (s + 1) ^ (-2 : ℝ) + 2 / (s + 1) * (s + 1) ^ (-1 : ℝ)
        = (-1 : ℝ) * (s + 1) ^ (-2 : ℝ) + 2 * ((s + 1) ^ (-1 : ℝ) / (s + 1)) := by ring
      _ ≤ 1 * (s + 1) ^ (-2 : ℝ) := by rw [hsplit]; ring_nf; exact le_rfl
  exact ⟨hE0, hE_cont, hE_diff, hode,
    fourierSplitting_decay_of_rpow_source ht hE0 zero_le_one (by norm_num) hE_cont hE_diff hode⟩

example {t : ℝ} (ht : 0 ≤ t) :
    let E : ℝ → ℝ := fun s ↦ (s + 1) ^ (-1 : ℝ)
    let Q : ℝ → ℝ := fun s ↦ (s + 1) ^ (-2 : ℝ)
    0 ≤ E t ∧ ContinuousOn E (Icc 0 t) ∧ DifferentiableOn ℝ E (Ioo 0 t) ∧
      ContinuousOn Q (Icc 0 t) ∧
      (∀ s ∈ Icc 0 t, E s ≤ 1 * (s + 1) ^ (-1 : ℝ)) ∧
      (∀ s ∈ Ioo 0 t, deriv E s + Q s ≤ 1 * (s + 1) ^ (-2 : ℝ)) ∧
      ∫ s in (0 : ℝ)..t, (s + 1) ^ (2 : ℝ) * Q s ≤
        1 * (1 + (((2 : ℝ) + 1) / (2 - 1)) * (t + 1) ^ ((2 : ℝ) - 1)) := by
  intro E Q
  have hEt : 0 ≤ E t := Real.rpow_nonneg (by linarith) _
  have hE_cont : ContinuousOn E (Icc 0 t) := continuousOn_add_one_rpow (-1) 0 t (by norm_num)
  have hQ_cont : ContinuousOn Q (Icc 0 t) := continuousOn_add_one_rpow (-2) 0 t (by norm_num)
  have hE_hasDeriv : ∀ s ∈ Ioo 0 t, HasDerivAt E ((-1 : ℝ) * (s + 1) ^ (-2 : ℝ)) s := fun s hs ↦
    (by norm_num : (-1 : ℝ) - 1 = -2) ▸ hasDerivAt_add_one_rpow (-1 : ℝ) s (by linarith [hs.1])
  have hE_diff : DifferentiableOn ℝ E (Ioo 0 t) :=
    fun s hs ↦ (hE_hasDeriv s hs).differentiableAt.differentiableWithinAt
  have hE_bound : ∀ s ∈ Icc 0 t, E s ≤ 1 * (s + 1) ^ (-1 : ℝ) := fun s _ ↦ by simp [E]
  have hderiv : ∀ s ∈ Ioo 0 t, deriv E s + Q s ≤ 1 * (s + 1) ^ (-2 : ℝ) := fun s hs ↦ by
    rw [(hE_hasDeriv s hs).deriv]; simp only [Q]
    linarith [Real.rpow_nonneg (by linarith [hs.1] : 0 ≤ s + 1) (-2 : ℝ)]
  exact ⟨hEt, hE_cont, hE_diff, hQ_cont, hE_bound, hderiv,
    weighted_integral_of_dissipation_ineq ht zero_le_one (by norm_num) (by norm_num) (by norm_num)
      hEt hE_cont hE_diff hQ_cont hE_bound hderiv⟩

example {t : ℝ} (ht : 0 ≤ t) :
    let N : ℝ → ℝ := fun s ↦ 1 + s
    0 ≤ N 0 ∧ 0 ≤ N t ∧ ContinuousOn N (Icc 0 t) ∧ DifferentiableOn ℝ N (Ioo 0 t) ∧
      (∀ s ∈ Ioo 0 t, (1 : ℝ) - 0 * (s + 1) ^ (-(3 / 2 : ℝ)) * N s ≤ deriv N s) ∧
      Real.exp (-((0 : ℝ) / ((3 / 2 : ℝ) - 1))) * (N 0 + 1 * t) = N t := by
  intro N
  have hN_hasDeriv : ∀ s : ℝ, HasDerivAt N 1 s := fun s ↦ by
    simpa using (hasDerivAt_id s).const_add 1
  refine ⟨by norm_num [N], by dsimp [N]; linarith, continuousOn_const.add continuousOn_id,
    fun s _ ↦ (hN_hasDeriv s).differentiableAt.differentiableWithinAt,
    fun s _ ↦ by rw [(hN_hasDeriv s).deriv]; simp, by simp [N]⟩

example {t : ℝ} (ht : 0 ≤ t) :
    let N : ℝ → ℝ := fun s ↦ s + 2
    0 ≤ N 0 ∧ ContinuousOn N (Icc 0 t) ∧ DifferentiableOn ℝ N (Ioo 0 t) ∧
      (∀ s ∈ Ioo 0 t, (1 : ℝ) - 1 * (s + 1) ^ (-(3 / 2 : ℝ)) * N s ≤ deriv N s) ∧
      Real.exp (-((1 : ℝ) / ((3 / 2 : ℝ) - 1))) * (N 0 + 1 * t) ≤ N t := by
  intro N
  have hN_hasDeriv : ∀ s : ℝ, HasDerivAt N 1 s := fun s ↦ (hasDerivAt_id s).add_const 2
  have hN_cont : ContinuousOn N (Icc 0 t) := continuousOn_id.add continuousOn_const
  have hN_diff : DifferentiableOn ℝ N (Ioo 0 t) :=
    fun s _ ↦ (hN_hasDeriv s).differentiableAt.differentiableWithinAt
  have hderiv : ∀ s ∈ Ioo 0 t, (1 : ℝ) - 1 * (s + 1) ^ (-(3 / 2 : ℝ)) * N s ≤ deriv N s :=
    fun s hs ↦ by
      rw [(hN_hasDeriv s).deriv]
      have hp : 0 ≤ (s + 1) ^ (-(3 / 2 : ℝ)) * N s :=
        mul_nonneg (Real.rpow_nonneg (by linarith [hs.1]) _) (by dsimp [N]; linarith [hs.1])
      linarith
  exact ⟨by norm_num [N], hN_cont, hN_diff, hderiv,
    rpow_damping_ode_lower_bound ht (by norm_num) (by norm_num [N]) zero_le_one zero_le_one
      hN_cont hN_diff hderiv⟩

example {t : ℝ} (ht : 0 ≤ t) :
    let M : ℝ → ℝ := fun s ↦ (s + 1) ^ (5 / 2 : ℝ)
    0 ≤ M 0 ∧ ContinuousOn M (Icc 0 t) ∧ DifferentiableOn ℝ M (Ioo 0 t) ∧
      (∀ s ∈ Ioo 0 t,
        deriv M s ≤ 1 * (s + 1) ^ (-(3 / 2 : ℝ)) * M s + 3 * (s + 1) ^ (3 / 2 : ℝ)) ∧
      M t ≤ Real.exp (1 / ((3 / 2 : ℝ) - 1)) *
        (M 0 + (3 / ((3 / 2 : ℝ) + 1)) * (t + 1) ^ ((3 / 2 : ℝ) + 1)) := by
  intro M
  have hM_cont : ContinuousOn M (Icc 0 t) := continuousOn_add_one_rpow (5 / 2) 0 t (by norm_num)
  have hM_hasDeriv : ∀ s ∈ Ioo 0 t, HasDerivAt M ((5 / 2 : ℝ) * (s + 1) ^ (3 / 2 : ℝ)) s :=
    fun s hs ↦ (by norm_num : (5 / 2 : ℝ) - 1 = 3 / 2) ▸
      hasDerivAt_add_one_rpow (5 / 2 : ℝ) s (by linarith [hs.1])
  have hM_diff : DifferentiableOn ℝ M (Ioo 0 t) :=
    fun s hs ↦ (hM_hasDeriv s hs).differentiableAt.differentiableWithinAt
  have hderiv : ∀ s ∈ Ioo 0 t,
      deriv M s ≤ 1 * (s + 1) ^ (-(3 / 2 : ℝ)) * M s + 3 * (s + 1) ^ (3 / 2 : ℝ) := fun s hs ↦ by
    rw [(hM_hasDeriv s hs).deriv]
    have h1 : 0 ≤ (s + 1) ^ (-(3 / 2 : ℝ)) * M s :=
      mul_nonneg (Real.rpow_nonneg (by linarith [hs.1]) _) (Real.rpow_nonneg (by linarith [hs.1]) _)
    have h2 : 0 ≤ (s + 1) ^ (3 / 2 : ℝ) := Real.rpow_nonneg (by linarith [hs.1]) _
    linarith
  exact ⟨by simp [M], hM_cont, hM_diff, hderiv,
    rpow_gronwall_upper_bound ht (by norm_num) (by norm_num) (by simp [M]) zero_le_one (by norm_num)
      hM_cont hM_diff hderiv⟩

example {D : ℝ} (hD : 0 < D) (k : ℕ) :
    let c₀ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ Real.exp (-‖x‖ ^ 2)
    Integrable c₀ ∧ MemLp c₀ 2 volume ∧ (0 < ∫ x, c₀ x) ∧
      ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ (t : ℝ), 0 ≤ t →
        ∀ hu : MemLp (fun x : EuclideanSpace ℝ (Fin 3) ↦
          ((if t = 0 then c₀ x else (TauCeti.heatKernel (D * t) ⋆ c₀) x : ℝ) : ℂ)) 2 volume,
          c₁ * (t + 1) ^ (-((k : ℝ) + (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) / 2)) ≤
            Lp.homSobolevNorm (k : ℝ) (hu.toLp _) ^ 2 := by
  intro c₀
  let g : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) := SchwartzMap.gaussian (b := 1) (by norm_num)
  have hc₀_eq : c₀ = fun x ↦ Complex.reCLM (g x) := by
    ext x
    have hre : (Complex.exp (-(1 : ℂ) * (‖x‖ : ℂ) ^ 2)).re = Real.exp (-‖x‖ ^ 2) := by
      have harg : -(1 : ℂ) * (‖x‖ : ℂ) ^ 2 = ((-‖x‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [harg, ← Complex.ofReal_exp, Complex.ofReal_re]
    simpa [c₀, g, SchwartzMap.gaussian_apply, Complex.reCLM_apply] using hre.symm
  have hc₀₁ : Integrable c₀ := hc₀_eq ▸ Complex.reCLM.integrable_comp g.integrable
  have hc₀₂ : MemLp c₀ 2 volume := hc₀_eq ▸ (g.memLp 2).continuousLinearMap_comp Complex.reCLM
  have hmass : 0 < ∫ x, c₀ x := by
    have hgauss : ∫ x : EuclideanSpace ℝ (Fin 3), Real.exp (-‖x‖ ^ 2) =
        (Real.pi / 1) ^ ((3 : ℝ) / 2) := by
      simpa [finrank_euclideanSpace_fin] using
        (GaussianFourier.integral_rexp_neg_mul_sq_norm (V := EuclideanSpace ℝ (Fin 3))
          (b := 1) zero_lt_one)
    change 0 < ∫ x : EuclideanSpace ℝ (Fin 3), Real.exp (-‖x‖ ^ 2); rw [hgauss]; positivity
  have htoLp_eq : (hc₀₂.continuousLinearMap_comp Complex.ofRealCLM).toLp
      (fun x ↦ (c₀ x : ℂ)) = g.toLp 2 := by
    apply Lp.ext
    filter_upwards [(hc₀₂.continuousLinearMap_comp Complex.ofRealCLM).coeFn_toLp,
      g.coeFn_toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))] with x hx₁ hx₂
    change ((hc₀₂.continuousLinearMap_comp Complex.ofRealCLM).toLp (fun x ↦ (c₀ x : ℂ))) x =
      (g.toLp 2) x
    have hx₁' : ((hc₀₂.continuousLinearMap_comp Complex.ofRealCLM).toLp
        (fun x ↦ (c₀ x : ℂ))) x = Complex.ofRealCLM (c₀ x) := hx₁
    rw [hx₁', hx₂]; simp [c₀, g, SchwartzMap.gaussian_apply]
  have hdim : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [finrank_euclideanSpace_fin]; norm_num
  exact ⟨hc₀₁, hc₀₂, hmass, exists_heatKernel_convolution_homSobolev_lower_bound hdim
    hc₀₁ hc₀₂ hmass hD k (htoLp_eq ▸ SchwartzMap.memHomSobolev_of_nonneg (Nat.cast_nonneg k) g)⟩

end Examples

end PaperLib.PDE
