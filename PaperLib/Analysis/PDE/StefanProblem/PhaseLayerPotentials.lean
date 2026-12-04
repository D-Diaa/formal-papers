/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.OnePhaseStefan.HeatKernelBounds
public import PaperLib.Analysis.PDE.OnePhaseStefan.InitialPotential
public import PaperLib.Analysis.PDE.OnePhaseStefan.LayerRepresentation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.LeftRightNhds
import PaperLib.Analysis.PDE.OnePhaseStefan.SingleLayerPotential

/-!
# Gaussian Moment Bounds, Moving-Strip Minimum Principle, and Phase Layer Potentials

Analytical layer-potential infrastructure for the 1D two-phase Stefan problem under standard Lean
axioms: exact and quantitative Gaussian kernel moment bounds, initial-potential derivative bounds
for merely continuous linearly bounded initial data, a unified parabolic minimum principle on
moving space-time strips with Dirichlet or homogeneous-Neumann left lateral boundary, and
time-scaled single-phase heat layer potentials with bounded continuous densities on `(0, T]`.

## Main definitions

* `PaperLib.StefanProblem.phaseLayerTemp`, `PaperLib.StefanProblem.phaseLayerTempX`,
  `PaperLib.StefanProblem.phaseLayerTempXX`: time-scaled single-phase layer potential and its
  first and second spatial derivative integrals.

## Main results

* `PaperLib.StefanProblem.integral_abs_mul_causalHeatKernelX`,
  `PaperLib.StefanProblem.integral_abs_causalHeatKernelXX_le`,
  `PaperLib.StefanProblem.integral_abs_mul_causalHeatKernelXX_le`: full-line Gaussian moment
  identities and bounds for spatial derivatives of the causal heat kernel.
* `PaperLib.StefanProblem.abs_initPotentialX_le_of_linear_bound`,
  `PaperLib.StefanProblem.abs_initPotentialXX_le_inv_sqrt_of_linear_bound`: quantitative bounds
  for spatial derivatives of the initial heat potential near the moving interface.
* `PaperLib.StefanProblem.moving_strip_min_principle`: parabolic minimum principle on a moving
  strip `{(x, t) | t ∈ [0, T], x ∈ [a(t), b(t)]}` with Dirichlet or homogeneous-Neumann left
  boundary condition and Dirichlet right boundary condition.
* `PaperLib.StefanProblem.phaseLayerTemp_eq_zero_of_ge`,
  `PaperLib.StefanProblem.phaseLayerTemp_boundary_traces`: exterior vanishing, interior `C^{2,1}`
  regularity, and lateral boundary traces of `phaseLayerTemp`.

## References

* J. R. Cannon and M. Primicerio, *A two phase Stefan problem with flux boundary conditions*,
  Ann. Mat. Pura Appl. (4) **88** (1971), 193–205.
* J. R. Cannon, *The One-Dimensional Heat Equation*, Addison-Wesley, 1984.
* A. Fasano and M. Primicerio, *General free-boundary problems for the heat equation, I*,
  J. Math. Anal. Appl. **57** (1977), 694–723.
-/

public section

open Filter MeasureTheory Set Topology
open PaperLib.PDE

namespace PaperLib.StefanProblem

/-! ### 1. Gaussian Moments and Linearly Bounded Initial Potential Estimates -/

section GaussianMoments

private theorem continuous_causalHeatKernel_pos {σ : ℝ} (hσ : 0 < σ) :
    Continuous (fun w : ℝ ↦ causalHeatKernel w σ) := by
  rw [show (fun w : ℝ ↦ causalHeatKernel w σ) = TauCeti.heatKernel σ from
    funext fun w ↦ causalHeatKernel_eq_heatKernel w hσ]
  exact (TauCeti.contDiff_heatKernel (k := 0) σ).continuous

private theorem continuous_causalHeatKernelXX_pos {σ : ℝ} (hσ : 0 < σ) :
    Continuous (fun w : ℝ ↦ causalHeatKernelXX w σ) := by
  rw [show (fun w : ℝ ↦ causalHeatKernelXX w σ) =
      fun w ↦ (w ^ 2 / (4 * σ ^ 2) - (2 * σ)⁻¹) * causalHeatKernel w σ from
    funext fun w ↦ causalHeatKernelXX_of_pos w hσ]
  exact (((continuous_pow 2).div_const _).sub continuous_const).mul
    (continuous_causalHeatKernel_pos hσ)

private theorem integrable_abs_pow_mul_causalHeatKernel {σ : ℝ} (hσ : 0 < σ) (k : ℕ) :
    Integrable (fun w : ℝ ↦ |w| ^ k * causalHeatKernel w σ) := by
  obtain ⟨C, _, hC⟩ := TauCeti.exists_one_add_norm_pow_mul_heatKernel_le (E := ℝ) hσ k
  refine ((TauCeti.integrable_heatKernel (mul_pos two_pos hσ)).const_mul C).mono'
    ((continuous_abs.pow k).mul (continuous_causalHeatKernel_pos hσ)).aestronglyMeasurable
    (ae_of_all _ fun w ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg w) k)
    (causalHeatKernel_nonneg w σ)), causalHeatKernel_eq_heatKernel w hσ]
  have hpow : |w| ^ k ≤ (1 + ‖w‖) ^ k := by
    rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg w) (by linarith) k
  exact (mul_le_mul_of_nonneg_right hpow (TauCeti.heatKernel_pos hσ w).le).trans (hC w)

private theorem tendsto_pow_mul_causalHeatKernel_atTop {σ : ℝ} (hσ : 0 < σ) (k : ℕ) :
    Tendsto (fun w : ℝ ↦ w ^ k * causalHeatKernel w σ) atTop (𝓝 0) := by
  have hsub : Tendsto (fun w : ℝ ↦ w ^ 2 / (4 * σ)) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by positivity)
  have hmaj : Tendsto (fun w : ℝ ↦ ((Real.sqrt (4 * Real.pi * σ))⁻¹ * (4 * σ) ^ k) *
      ((w ^ 2 / (4 * σ)) ^ k * Real.exp (-(w ^ 2 / (4 * σ))))) atTop (𝓝 0) := by
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp hsub).const_mul
      ((Real.sqrt (4 * Real.pi * σ))⁻¹ * (4 * σ) ^ k)
    rwa [mul_zero] at h
  refine squeeze_zero_norm' ?_ hmaj
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with w hw
  have hw0 : 0 ≤ w := zero_le_one.trans hw
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hw0 k) (causalHeatKernel_nonneg w σ)),
    causalHeatKernel_of_pos w hσ, show -(w ^ 2 / (4 * σ)) = -w ^ 2 / (4 * σ) by ring]
  have hrew : (Real.sqrt (4 * Real.pi * σ))⁻¹ * (4 * σ) ^ k *
      ((w ^ 2 / (4 * σ)) ^ k * Real.exp (-w ^ 2 / (4 * σ))) =
      (w ^ 2) ^ k * ((Real.sqrt (4 * Real.pi * σ))⁻¹ * Real.exp (-w ^ 2 / (4 * σ))) := by
    rw [div_pow]; field_simp [pow_ne_zero k (by positivity : (4 * σ) ≠ 0)]
  rw [hrew]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw0 (by nlinarith) k)
    (by positivity)

private theorem integral_even_eq_two_mul_Ioi {f : ℝ → ℝ} (hf : Integrable f)
    (heven : ∀ w : ℝ, f (-w) = f w) : (∫ w : ℝ, f w) = 2 * ∫ w in Ioi (0 : ℝ), f w := by
  have hsplit : (∫ w : ℝ, f w) = (∫ w in Iic (0 : ℝ), f w) + ∫ w in Ioi (0 : ℝ), f w := by
    rw [← integral_add_compl measurableSet_Iic hf, Set.compl_Iic]
  have hsym := integral_comp_neg_Ioi (c := (0 : ℝ)) (f := f)
  simp only [neg_zero, heven] at hsym; rw [hsplit, ← hsym, two_mul]

/-- Exact first spatial moment of the causal heat kernel gradient:
`∫ w, |w| * |causalHeatKernelX w σ| = 1` for every `σ > 0`. -/
theorem integral_abs_mul_causalHeatKernelX {σ : ℝ} (hσ : 0 < σ) :
    MeasureTheory.Integrable (fun w : ℝ ↦ |w| * |causalHeatKernelX w σ|) ∧
      (∫ w : ℝ, |w| * |causalHeatKernelX w σ|) = 1 := by
  have hpt : ∀ w : ℝ, |w| * |causalHeatKernelX w σ| =
      (2 * σ)⁻¹ * (|w| ^ 2 * causalHeatKernel w σ) := fun w ↦ by
    rw [causalHeatKernelX_of_pos w hσ, abs_mul, abs_neg, abs_div,
      abs_of_pos (by positivity : 0 < 2 * σ), abs_of_pos (causalHeatKernel_pos w hσ)]; ring
  have hint : Integrable (fun w : ℝ ↦ |w| * |causalHeatKernelX w σ|) :=
    ((integrable_abs_pow_mul_causalHeatKernel hσ 2).const_mul (2 * σ)⁻¹).congr
      (ae_of_all _ fun w ↦ (hpt w).symm)
  refine ⟨hint, ?_⟩
  have hderiv : ∀ w ∈ Ici (0 : ℝ), HasDerivAt (fun y ↦ y * causalHeatKernel y σ)
      (causalHeatKernel w σ - |w| * |causalHeatKernelX w σ|) w := fun w _ ↦
    ((hasDerivAt_id' w).mul (hasDerivAt_causalHeatKernel_x w σ)).congr_deriv <| by
      rw [one_mul, hpt w, causalHeatKernelX_of_pos w hσ, sq_abs]; ring
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    ((integrable_causalHeatKernel hσ).sub hint).integrableOn
    (by simpa only [pow_one] using tendsto_pow_mul_causalHeatKernel_atTop hσ 1)
  simp only [zero_mul, sub_zero] at hftc
  rw [integral_sub (integrable_causalHeatKernel hσ).integrableOn hint.integrableOn] at hftc
  rw [integral_even_eq_two_mul_Ioi hint (fun w ↦ by simp [causalHeatKernelX_neg]),
    show (∫ w in Ioi (0 : ℝ), |w| * |causalHeatKernelX w σ|) =
      ∫ w in Ioi (0 : ℝ), causalHeatKernel w σ by linarith,
    ← integral_even_eq_two_mul_Ioi (integrable_causalHeatKernel hσ)
      (fun w ↦ by simp [causalHeatKernel_neg]), integral_causalHeatKernel hσ]

/-- Full-line `L¹` bound `∫ w, |causalHeatKernelXX w σ| ≤ σ⁻¹` for every `σ > 0`. -/
theorem integral_abs_causalHeatKernelXX_le {σ : ℝ} (hσ : 0 < σ) :
    MeasureTheory.Integrable (fun w : ℝ ↦ |causalHeatKernelXX w σ|) ∧
      (∫ w : ℝ, |causalHeatKernelXX w σ|) ≤ σ⁻¹ := by
  obtain ⟨hint1, hval1⟩ := integral_abs_mul_causalHeatKernelX hσ
  have hdom : Integrable
      (fun w : ℝ ↦ (2 * σ)⁻¹ * (|w| * |causalHeatKernelX w σ| + causalHeatKernel w σ)) :=
    (hint1.add (integrable_causalHeatKernel hσ)).const_mul (2 * σ)⁻¹
  have hpt : ∀ w : ℝ, |causalHeatKernelXX w σ| ≤
      (2 * σ)⁻¹ * (|w| * |causalHeatKernelX w σ| + causalHeatKernel w σ) := fun w ↦ by
    rw [causalHeatKernelXX_of_pos w hσ, abs_mul, abs_of_pos (causalHeatKernel_pos w hσ),
      causalHeatKernelX_of_pos w hσ, abs_mul, abs_neg, abs_div,
      abs_of_pos (by positivity : 0 < 2 * σ), abs_of_pos (causalHeatKernel_pos w hσ)]
    have htri := abs_sub (w ^ 2 / (4 * σ ^ 2)) (2 * σ)⁻¹
    rw [abs_of_nonneg (by positivity : 0 ≤ w ^ 2 / (4 * σ ^ 2)),
      abs_of_pos (by positivity : 0 < (2 * σ)⁻¹)] at htri
    exact (mul_le_mul_of_nonneg_right htri (causalHeatKernel_nonneg w σ)).trans_eq <| by
      rw [← sq_abs w]; field_simp [hσ.ne']; ring
  have hint : Integrable (fun w : ℝ ↦ |causalHeatKernelXX w σ|) :=
    hdom.mono' (continuous_causalHeatKernelXX_pos hσ).abs.aestronglyMeasurable
      (ae_of_all _ fun w ↦ by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hpt w)
  refine ⟨hint, ?_⟩
  calc (∫ w : ℝ, |causalHeatKernelXX w σ|)
      ≤ ∫ w : ℝ, (2 * σ)⁻¹ * (|w| * |causalHeatKernelX w σ| + causalHeatKernel w σ) :=
        integral_mono hint hdom hpt
    _ = σ⁻¹ := by
        rw [integral_const_mul, integral_add hint1 (integrable_causalHeatKernel hσ), hval1,
          integral_causalHeatKernel hσ]; field_simp [hσ.ne']; ring

/-- Full-line first-moment bound `∫ w, |w| * |causalHeatKernelXX w σ| ≤ 3 / √(π * σ)` for every
`σ > 0`. -/
theorem integral_abs_mul_causalHeatKernelXX_le {σ : ℝ} (hσ : 0 < σ) :
    MeasureTheory.Integrable (fun w : ℝ ↦ |w| * |causalHeatKernelXX w σ|) ∧
      (∫ w : ℝ, |w| * |causalHeatKernelXX w σ|) ≤ 3 / Real.sqrt (Real.pi * σ) := by
  have hint3 : Integrable (fun w : ℝ ↦ (4 * σ ^ 2)⁻¹ * (|w| ^ 3 * causalHeatKernel w σ)) :=
    (integrable_abs_pow_mul_causalHeatKernel hσ 3).const_mul (4 * σ ^ 2)⁻¹
  have hintX := integrable_abs_causalHeatKernelX hσ
  have hdom : Integrable
      (fun w : ℝ ↦ (4 * σ ^ 2)⁻¹ * (|w| ^ 3 * causalHeatKernel w σ) + |causalHeatKernelX w σ|) :=
    hint3.add hintX
  have hpt : ∀ w : ℝ, |w| * |causalHeatKernelXX w σ| ≤
      (4 * σ ^ 2)⁻¹ * (|w| ^ 3 * causalHeatKernel w σ) + |causalHeatKernelX w σ| := fun w ↦ by
    rw [causalHeatKernelXX_of_pos w hσ, abs_mul, abs_of_pos (causalHeatKernel_pos w hσ),
      causalHeatKernelX_of_pos w hσ, abs_mul, abs_neg, abs_div,
      abs_of_pos (by positivity : 0 < 2 * σ), abs_of_pos (causalHeatKernel_pos w hσ)]
    have htri := abs_sub (w ^ 2 / (4 * σ ^ 2)) (2 * σ)⁻¹
    rw [abs_of_nonneg (by positivity : 0 ≤ w ^ 2 / (4 * σ ^ 2)),
      abs_of_pos (by positivity : 0 < (2 * σ)⁻¹)] at htri
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htri
      (causalHeatKernel_nonneg w σ)) (abs_nonneg w)).trans_eq <| by
        rw [← sq_abs w]; field_simp [hσ.ne']
  have hint : Integrable (fun w : ℝ ↦ |w| * |causalHeatKernelXX w σ|) :=
    hdom.mono'
      (continuous_abs.mul (continuous_causalHeatKernelXX_pos hσ).abs).aestronglyMeasurable
      (ae_of_all _ fun w ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hpt w)
  refine ⟨hint, ?_⟩
  have hderiv : ∀ w ∈ Ici (0 : ℝ), HasDerivAt (fun y : ℝ ↦ -(y ^ 2 * causalHeatKernel y σ))
      ((2 * σ)⁻¹ * (|w| ^ 3 * causalHeatKernel w σ) - 4 * σ * |causalHeatKernelX w σ|) w :=
    fun w hw ↦
      (((hasDerivAt_pow 2 w).mul (hasDerivAt_causalHeatKernel_x w σ)).neg).congr_deriv <| by
        rw [causalHeatKernelX_of_pos w hσ, abs_mul, abs_neg, abs_div,
          abs_of_pos (by positivity : 0 < 2 * σ), abs_of_pos (causalHeatKernel_pos w hσ),
          abs_of_nonneg hw]; field_simp [hσ.ne']; ring
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (((integrable_abs_pow_mul_causalHeatKernel hσ 3).const_mul (2 * σ)⁻¹).sub
      (hintX.const_mul (4 * σ))).integrableOn
    (by simpa only [neg_zero] using (tendsto_pow_mul_causalHeatKernel_atTop hσ 2).neg)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, neg_zero,
    sub_zero] at hftc
  rw [integral_sub
      ((integrable_abs_pow_mul_causalHeatKernel hσ 3).const_mul (2 * σ)⁻¹).integrableOn
      (hintX.const_mul (4 * σ)).integrableOn, integral_const_mul, integral_const_mul] at hftc
  have hIoi_3 : (∫ w in Ioi (0 : ℝ), |w| ^ 3 * causalHeatKernel w σ) =
      8 * σ ^ 2 * ∫ w in Ioi (0 : ℝ), |causalHeatKernelX w σ| := by
    have h3 := congrArg ((2 * σ) * ·) (show (2 * σ)⁻¹ *
      (∫ w in Ioi (0 : ℝ), |w| ^ 3 * causalHeatKernel w σ) =
      4 * σ * ∫ w in Ioi (0 : ℝ), |causalHeatKernelX w σ| by linarith)
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity : 2 * σ ≠ 0), one_mul] at h3; linarith
  have hval3 : (∫ w : ℝ, (4 * σ ^ 2)⁻¹ * (|w| ^ 3 * causalHeatKernel w σ)) =
      2 / Real.sqrt (Real.pi * σ) := by
    rw [integral_const_mul, integral_even_eq_two_mul_Ioi
      (integrable_abs_pow_mul_causalHeatKernel hσ 3) (fun w ↦ by simp [causalHeatKernel_neg]),
      hIoi_3]
    have hX := integral_abs_causalHeatKernelX hσ
    rw [integral_even_eq_two_mul_Ioi hintX (fun w ↦ by simp [causalHeatKernelX_neg])] at hX
    have hsq_ne := (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hσ)).ne'
    have hIoiX : (∫ w in Ioi (0 : ℝ), |causalHeatKernelX w σ|) =
        1 / (2 * Real.sqrt (Real.pi * σ)) := by field_simp [hsq_ne] at hX ⊢; linarith
    rw [hIoiX]; field_simp [hσ.ne', hsq_ne]; ring
  calc (∫ w : ℝ, |w| * |causalHeatKernelXX w σ|)
      ≤ ∫ w : ℝ, ((4 * σ ^ 2)⁻¹ * (|w| ^ 3 * causalHeatKernel w σ) + |causalHeatKernelX w σ|) :=
        integral_mono hint hdom hpt
    _ = 3 / Real.sqrt (Real.pi * σ) := by
        rw [integral_add hint3 hintX, hval3, integral_abs_causalHeatKernelX hσ]; ring

private theorem abs_initPotential_kernel_le_of_linear_bound
    {s₀ δ M₀ C₀ Λ x σ C_off I₀ I₁ : ℝ} {u₀ K : ℝ → ℝ}
    (hs₀ : 0 < s₀) (hC₀ : 0 ≤ C₀) (hΛ : 0 ≤ Λ) (hσ : 0 < σ) (hCoff : 0 ≤ C_off)
    (hx_lo : δ ≤ x) (hx_lip : |x - s₀| ≤ Λ * σ) (hK_cont : Continuous K)
    (hK_off : ∀ ⦃z : ℝ⦄, δ ≤ z → z ≤ x + s₀ → |K z| ≤ C_off)
    (hK_int0 : Integrable (fun w ↦ |K w|) ∧ (∫ w : ℝ, |K w|) ≤ I₀)
    (hK_int1 : Integrable (fun w ↦ |w| * |K w|) ∧ (∫ w : ℝ, |w| * |K w|) ≤ I₁)
    (hu₀_cont : ContinuousOn u₀ (Set.Icc 0 s₀))
    (hu₀_bdd : ∀ y ∈ Set.Icc 0 s₀, 0 ≤ u₀ y ∧ u₀ y ≤ M₀ ∧ u₀ y ≤ C₀ * (s₀ - y)) :
    |∫ y in (-s₀)..s₀, K (x - y) * evenSupportExt s₀ u₀ y| ≤
      C_off * M₀ * s₀ + C₀ * (I₁ + Λ * σ * I₀) := by
  have hu₀_s₀ : u₀ s₀ = 0 := by have h := hu₀_bdd s₀ ⟨hs₀.le, le_rfl⟩; linarith
  have hint_all : Continuous (fun y : ℝ ↦ K (x - y) * evenSupportExt s₀ u₀ y) :=
    (hK_cont.comp (continuous_const.sub continuous_id)).mul
      (continuous_evenSupportExt hs₀.le hu₀_cont hu₀_s₀)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hint_all.intervalIntegrable (-s₀) 0) (hint_all.intervalIntegrable 0 s₀)]
  have hneg : |∫ y in (-s₀)..0, K (x - y) * evenSupportExt s₀ u₀ y| ≤ C_off * M₀ * s₀ := by
    rw [← Real.norm_eq_abs]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := -s₀) (b := 0)
      (C := C_off * M₀) fun y hy ↦ by
        rw [Set.uIoc_of_le (by linarith : -s₀ ≤ 0)] at hy
        have hy_abs : |y| ∈ Set.Icc 0 s₀ :=
          ⟨abs_nonneg y, abs_le.mpr ⟨hy.1.le, hy.2.trans hs₀.le⟩⟩
        have hu_le : |evenSupportExt s₀ u₀ y| ≤ M₀ := by
          rw [evenSupportExt_def, ite_eq_left_iff.mpr fun h ↦ absurd hy_abs.2 h,
            abs_of_nonneg (hu₀_bdd |y| hy_abs).1]; exact (hu₀_bdd |y| hy_abs).2.1
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hK_off (z := x - y) (by linarith [hy.2, hx_lo]) (by linarith [hy.1]))
          hu_le (abs_nonneg _) hCoff
    simpa only [sub_neg_eq_add, zero_add, abs_of_pos hs₀] using hle
  have hpos : |∫ y in (0 : ℝ)..s₀, K (x - y) * evenSupportExt s₀ u₀ y| ≤
      C₀ * (I₁ + Λ * σ * I₀) := by
    have hdom : Integrable (fun y : ℝ ↦ C₀ * (|x - y| * |K (x - y)| + Λ * σ * |K (x - y)|)) :=
      ((hK_int1.1.comp_sub_left x).add
        ((hK_int0.1.comp_sub_left x).const_mul (Λ * σ))).const_mul C₀
    have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
      (f := fun y ↦ K (x - y) * evenSupportExt s₀ u₀ y) hs₀.le
    have h2 : (∫ y in (0 : ℝ)..s₀, |K (x - y) * evenSupportExt s₀ u₀ y|) ≤
        ∫ y in (0 : ℝ)..s₀, C₀ * (|x - y| * |K (x - y)| + Λ * σ * |K (x - y)|) := by
      refine intervalIntegral.integral_mono_on hs₀.le (hint_all.abs.intervalIntegrable 0 s₀)
        hdom.intervalIntegrable fun y hy ↦ ?_
      rw [evenSupportExt_of_mem_Icc u₀ hy, abs_mul, abs_of_nonneg (hu₀_bdd y hy).1]
      have htri : s₀ - y ≤ |x - y| + |x - s₀| := by
        have := abs_add_le (s₀ - x) (x - y)
        rw [sub_add_sub_cancel, abs_sub_comm s₀ x] at this; linarith [le_abs_self (s₀ - y)]
      have hlin : u₀ y ≤ C₀ * (|x - y| + Λ * σ) :=
        (hu₀_bdd y hy).2.2.trans (mul_le_mul_of_nonneg_left (by linarith) hC₀)
      exact (mul_le_mul_of_nonneg_left hlin (abs_nonneg _)).trans_eq (by ring)
    have h3 : (∫ y in (0 : ℝ)..s₀, C₀ * (|x - y| * |K (x - y)| + Λ * σ * |K (x - y)|)) ≤
        ∫ y : ℝ, C₀ * (|x - y| * |K (x - y)| + Λ * σ * |K (x - y)|) := by
      rw [intervalIntegral.integral_of_le hs₀.le]
      exact setIntegral_le_integral hdom (ae_of_all _ fun y ↦ by positivity)
    have h4 : (∫ y : ℝ, C₀ * (|x - y| * |K (x - y)| + Λ * σ * |K (x - y)|)) ≤
        C₀ * (I₁ + Λ * σ * I₀) := by
      rw [integral_const_mul,
        integral_add (hK_int1.1.comp_sub_left x) ((hK_int0.1.comp_sub_left x).const_mul (Λ * σ)),
        integral_const_mul, integral_sub_left_eq_self (fun w ↦ |w| * |K w|) volume x,
        integral_sub_left_eq_self (fun w ↦ |K w|) volume x]
      exact mul_le_mul_of_nonneg_left
        (add_le_add hK_int1.2 (mul_le_mul_of_nonneg_left hK_int0.2 (by positivity))) hC₀
    linarith
  exact (abs_add_le _ _).trans (add_le_add hneg hpos)

/-- Quantitative bound on `|initPotentialX s₀ u₀ x σ|` for merely continuous, linearly bounded
initial data `0 ≤ u₀ y ≤ min M₀ (C₀ (s₀ - y))` near the interface `|x - s₀| ≤ Λ σ`. -/
theorem abs_initPotentialX_le_of_linear_bound {s₀ δ B M₀ C₀ Λ x σ : ℝ} {u₀ : ℝ → ℝ}
    (hs₀ : 0 < s₀) (hδ : 0 < δ) (hB : 0 < B) (hC₀ : 0 ≤ C₀)
    (hΛ : 0 ≤ Λ) (hσ : 0 < σ) (hx_lo : δ ≤ x) (hx_lip : |x - s₀| ≤ Λ * σ)
    (hB_off : ∀ ⦃z : ℝ⦄, δ ≤ |z| → ∀ r : ℝ,
      causalHeatKernel z r ≤ B ∧ |causalHeatKernelX z r| ≤ B * |z| ∧
        |causalHeatKernelXX z r| ≤ B * (1 + z ^ 2))
    (hu₀_cont : ContinuousOn u₀ (Set.Icc 0 s₀))
    (hu₀_bdd : ∀ y ∈ Set.Icc 0 s₀, 0 ≤ u₀ y ∧ u₀ y ≤ M₀ ∧ u₀ y ≤ C₀ * (s₀ - y)) :
    |initPotentialX s₀ u₀ x σ| ≤
      B * (x + s₀) * M₀ * s₀ + C₀ * (1 + Λ * Real.sqrt σ / Real.sqrt Real.pi) := by
  have hx0 : 0 ≤ x := hδ.le.trans hx_lo
  obtain ⟨hint1, hval1⟩ := integral_abs_mul_causalHeatKernelX hσ
  have hmain := abs_initPotential_kernel_le_of_linear_bound hs₀ hC₀ hΛ hσ
    (C_off := B * (x + s₀)) (by positivity) hx_lo hx_lip
    (continuous_iff_continuousAt.mpr fun z ↦ (hasDerivAt_causalHeatKernelX_x z σ).continuousAt)
    (fun z hz1 hz2 ↦ by
      have hz0 := hδ.trans_le hz1
      have h1 := (hB_off (by rwa [abs_of_pos hz0]) σ).2.1
      rw [abs_of_pos hz0] at h1; exact h1.trans (mul_le_mul_of_nonneg_left hz2 hB.le))
    ⟨integrable_abs_causalHeatKernelX hσ, (integral_abs_causalHeatKernelX hσ).le⟩
    ⟨hint1, hval1.le⟩ hu₀_cont hu₀_bdd
  rw [initPotentialX_def]; refine hmain.trans_eq ?_
  rw [Real.sqrt_mul Real.pi_pos.le]; congr 2
  have hsqσ := Real.sq_sqrt hσ.le
  field_simp [(Real.sqrt_pos.mpr hσ).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
  linarith [congrArg (Λ * ·) hsqσ]

/-- Quantitative `O(Λ + σ^(-1/2))` bound on `|initPotentialXX s₀ u₀ x σ|` for merely continuous,
linearly bounded initial data `0 ≤ u₀ y ≤ min M₀ (C₀ (s₀ - y))` near `|x - s₀| ≤ Λ σ`. -/
theorem abs_initPotentialXX_le_inv_sqrt_of_linear_bound {s₀ δ B M₀ C₀ Λ x σ : ℝ} {u₀ : ℝ → ℝ}
    (hs₀ : 0 < s₀) (hδ : 0 < δ) (hB : 0 < B) (hC₀ : 0 ≤ C₀)
    (hΛ : 0 ≤ Λ) (hσ : 0 < σ) (hx_lo : δ ≤ x) (hx_lip : |x - s₀| ≤ Λ * σ)
    (hB_off : ∀ ⦃z : ℝ⦄, δ ≤ |z| → ∀ r : ℝ,
      causalHeatKernel z r ≤ B ∧ |causalHeatKernelX z r| ≤ B * |z| ∧
        |causalHeatKernelXX z r| ≤ B * (1 + z ^ 2))
    (hu₀_cont : ContinuousOn u₀ (Set.Icc 0 s₀))
    (hu₀_bdd : ∀ y ∈ Set.Icc 0 s₀, 0 ≤ u₀ y ∧ u₀ y ≤ M₀ ∧ u₀ y ≤ C₀ * (s₀ - y)) :
    |initPotentialXX s₀ u₀ x σ| ≤
      B * (1 + (x + s₀) ^ 2) * M₀ * s₀ + C₀ * (Λ + 3 / Real.sqrt (Real.pi * σ)) := by
  have hmain := abs_initPotential_kernel_le_of_linear_bound hs₀ hC₀ hΛ hσ
    (C_off := B * (1 + (x + s₀) ^ 2)) (by positivity) hx_lo hx_lip
    (continuous_causalHeatKernelXX_pos hσ)
    (fun z hz1 hz2 ↦ by
      have hz0 := hδ.trans_le hz1
      have h1 := (hB_off (by rwa [abs_of_pos hz0]) σ).2.2
      exact h1.trans (mul_le_mul_of_nonneg_left
        (by linarith [pow_le_pow_left₀ hz0.le hz2 2]) hB.le))
    (integral_abs_causalHeatKernelXX_le hσ)
    (integral_abs_mul_causalHeatKernelXX_le hσ) hu₀_cont hu₀_bdd
  rw [initPotentialXX_def]; refine hmain.trans_eq ?_; congr 2; field_simp [hσ.ne']; ring

end GaussianMoments

/-! ### 2. Unified Moving-Strip Parabolic Minimum Principle -/

section MovingStripMinPrinciple

private theorem derivWithin_Icc_left_nonneg_of_isMinOn {g : ℝ → ℝ} {a b g' : ℝ}
    (hab : a < b) (hmin : IsMinOn g (Set.Icc a b) a)
    (hd : HasDerivWithinAt g g' (Set.Icc a b) a) : 0 ≤ g' := by
  have hne : (𝓝[Set.Ioo a b] a).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (closure_Ioo hab.ne ▸ left_mem_Icc.mpr hab.le)
  have hpt : ∀ x ∈ Set.Ioo a b, 0 ≤ slope g a x := fun x hx ↦ by
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr (hmin ⟨hx.1.le, hx.2.le⟩)) (sub_pos.mpr hx.1).le
  exact ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left
    (nhdsWithin_mono a fun x (hx : x ∈ Set.Ioo a b) ↦ ⟨⟨hx.1.le, hx.2.le⟩, hx.1.ne'⟩))
    (Filter.eventually_of_mem self_mem_nhdsWithin hpt)

private theorem second_deriv_nonneg_of_isMinOn_Ioo {g gx : ℝ → ℝ} {a b x₀ gxx : ℝ}
    (hx₀ : x₀ ∈ Set.Ioo a b) (hmin : IsMinOn g (Set.Ioo a b) x₀)
    (hg : ∀ x ∈ Set.Ioo a b, HasDerivAt g (gx x) x) (hgx : HasDerivAt gx gxx x₀) :
    0 ≤ gxx := by
  have hgx0 : gx x₀ = 0 :=
    (hmin.isLocalMin (Ioo_mem_nhds hx₀.1 hx₀.2)).hasDerivAt_eq_zero (hg x₀ hx₀)
  by_contra! hneg
  obtain ⟨δ, hδ, hslope_neg⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    ((hasDerivAt_iff_tendsto_slope.mp hgx).eventually (Iio_mem_nhds hneg)))
  set η : ℝ := min (δ / 2) ((b - x₀) / 2)
  have hη : 0 < η := lt_min (half_pos hδ) (half_pos (sub_pos.mpr hx₀.2))
  have hsub : Set.Icc x₀ (x₀ + η) ⊆ Set.Ioo a b := fun y hy ↦
    ⟨hx₀.1.trans_le hy.1, hy.2.trans_lt (by linarith [min_le_right (δ / 2) ((b - x₀) / 2)])⟩
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g gx (by linarith : x₀ < x₀ + η)
    (fun y hy ↦ (hg y (hsub hy)).continuousAt.continuousWithinAt)
    (fun y hy ↦ hg y (hsub ⟨hy.1.le, hy.2.le⟩))
  have hsl : slope gx x₀ c < 0 := hslope_neg (by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc_mem.1)]
    linarith [min_le_left (δ / 2) ((b - x₀) / 2), hc_mem.2]) hc_mem.1.ne'
  rw [slope_def_field, hgx0, sub_zero, div_lt_iff₀ (sub_pos.mpr hc_mem.1), zero_mul] at hsl
  have hdiff := (div_lt_iff₀ (by linarith : 0 < x₀ + η - x₀)).mp (hc_eq ▸ hsl)
  linarith [isMinOn_iff.mp hmin (x₀ + η) (hsub ⟨by linarith, le_rfl⟩)]

/-- Parabolic minimum principle on a moving space-time strip
`{(x, t) | t ∈ [0, T], x ∈ [a(t), b(t)]}` for supersolutions of `∂_t u - α ∂_{xx} u ≥ 0`
satisfying `u(·, 0) ≥ 0`, right Dirichlet bound `u(b(t), t) ≥ c` (with `c ≤ 0`), and on the left
lateral boundary either `u(a(t), t) ≥ c` or homogeneous Neumann condition `∂_x u(a(t), t) = 0`. -/
theorem moving_strip_min_principle {α T c : ℝ} {a b : ℝ → ℝ} {u ux uxx : ℝ → ℝ → ℝ}
    (hα : 0 < α) (hT : 0 < T) (hc : c ≤ 0)
    (ha_cont : ContinuousOn a (Set.Icc 0 T)) (hb_cont : ContinuousOn b (Set.Icc 0 T))
    (hab : ∀ t ∈ Set.Icc 0 T, a t < b t)
    (hu_cont : ContinuousOn (Function.uncurry u)
      {p : ℝ × ℝ | p.2 ∈ Set.Icc 0 T ∧ p.1 ∈ Set.Icc (a p.2) (b p.2)})
    (hu_init : ∀ x ∈ Set.Icc (a 0) (b 0), 0 ≤ u x 0)
    (hu_left : ∀ t ∈ Set.Ioc 0 T,
      c ≤ u (a t) t ∨ HasDerivWithinAt (fun y ↦ u y t) 0 (Set.Icc (a t) (b t)) (a t))
    (hu_right : ∀ t ∈ Set.Ioc 0 T, c ≤ u (b t) t)
    (hu_pde : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Set.Ioo (a t) (b t),
      HasDerivAt (fun y ↦ u y t) (ux x t) x ∧ HasDerivAt (fun y ↦ ux y t) (uxx x t) x ∧
      ∃ ut, HasDerivAt (fun r ↦ u x r) ut t ∧ α * uxx x t ≤ ut) :
    ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc (a t) (b t), c ≤ u x t := by
  have htrunc : ∀ τ ∈ Set.Ioo 0 T, ∀ t ∈ Set.Icc 0 τ, ∀ x ∈ Set.Icc (a t) (b t), c ≤ u x t := by
    intro τ hτ t ht_mem x hx_mem
    have haτ := ha_cont.mono (Icc_subset_Icc_right hτ.2.le)
    have hbτ := hb_cont.mono (Icc_subset_Icc_right hτ.2.le)
    obtain ⟨ta, _, hmina⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr hτ.1.le⟩ haτ
    obtain ⟨tb, _, hmaxb⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hτ.1.le⟩ hbτ
    let Qτ : Set (ℝ × ℝ) := {p | p.2 ∈ Set.Icc 0 τ ∧ p.1 ∈ Set.Icc (a p.2) (b p.2)}
    have hQτ_comp : IsCompact Qτ := by
      let ae : ℝ → ℝ := fun r ↦ a (max 0 (min τ r))
      let be : ℝ → ℝ := fun r ↦ b (max 0 (min τ r))
      have hae : Continuous ae := haτ.comp_continuous (by fun_prop)
        fun _ ↦ ⟨le_max_left _ _, max_le hτ.1.le (min_le_left _ _)⟩
      have hbe : Continuous be := hbτ.comp_continuous (by fun_prop)
        fun _ ↦ ⟨le_max_left _ _, max_le hτ.1.le (min_le_left _ _)⟩
      have heq : Qτ = (Set.Icc (a ta) (b tb) ×ˢ Set.Icc 0 τ) ∩
          {p : ℝ × ℝ | ae p.2 ≤ p.1 ∧ p.1 ≤ be p.2} := by
        ext ⟨y, r⟩
        have ha_eq : r ∈ Set.Icc 0 τ → ae r = a r := fun hr ↦ by
          simp only [ae, min_eq_right hr.2, max_eq_right hr.1]
        have hb_eq : r ∈ Set.Icc 0 τ → be r = b r := fun hr ↦ by
          simp only [be, min_eq_right hr.2, max_eq_right hr.1]
        exact ⟨fun ⟨hr, hay, hyb⟩ ↦ ⟨⟨⟨(isMinOn_iff.mp hmina r hr).trans hay,
            hyb.trans (isMaxOn_iff.mp hmaxb r hr)⟩, hr⟩,
            by rw [ha_eq hr]; exact hay, by rw [hb_eq hr]; exact hyb⟩,
          fun ⟨⟨_, hr⟩, hay, hyb⟩ ↦ ⟨hr, by rwa [← ha_eq hr], by rwa [← hb_eq hr]⟩⟩
      rw [heq]
      exact (isCompact_Icc.prod isCompact_Icc).inter_right
        ((isClosed_le (hae.comp continuous_snd) continuous_fst).inter
          (isClosed_le continuous_fst (hbe.comp continuous_snd)))
    have hw_ge : ∀ ε > 0, c ≤ u x t + ε * (2 * α * t + Real.exp (a ta - x)) := by
      intro ε hε
      let w : ℝ → ℝ → ℝ := fun y r ↦ u y r + ε * (2 * α * r + Real.exp (a ta - y))
      have hw_cont : ContinuousOn (Function.uncurry w) Qτ :=
        (hu_cont.mono fun p (hp : p ∈ Qτ) ↦ ⟨⟨hp.1.1, hp.1.2.trans hτ.2.le⟩, hp.2⟩).add
          (continuousOn_const.mul ((continuousOn_const.mul continuousOn_snd).add
            (Real.continuous_exp.comp (continuous_const.sub continuous_fst)).continuousOn))
      obtain ⟨⟨x₀, t₀⟩, hp₀, hmin⟩ := hQτ_comp.exists_isMinOn ⟨(x, t), ⟨ht_mem, hx_mem⟩⟩ hw_cont
      have hmin_pt : ∀ y r, r ∈ Set.Icc 0 τ → y ∈ Set.Icc (a r) (b r) → w x₀ t₀ ≤ w y r :=
        fun y r hr hy ↦ @hmin (y, r) ⟨hr, hy⟩
      refine le_trans ?_ (hmin_pt x t ht_mem hx_mem)
      rcases eq_or_lt_of_le hp₀.1.1 with ht0 | ht_pos
      · dsimp only at ht0; rw [← ht0]; dsimp only [w]
        nlinarith [hu_init x₀ (ht0 ▸ hp₀.2), Real.exp_pos (a ta - x₀)]
      have ht₀_Ioo : t₀ ∈ Set.Ioo 0 T := ⟨ht_pos, lt_of_le_of_lt hp₀.1.2 hτ.2⟩
      have h2αt : 0 < 2 * α * t₀ := by positivity
      rcases eq_or_lt_of_le hp₀.2.2 with hx_b | hx_lt_b
      · dsimp only at hx_b; rw [hx_b]; dsimp only [w]
        nlinarith [hu_right t₀ ⟨ht_pos, ht₀_Ioo.2.le⟩, Real.exp_pos (a ta - b t₀)]
      have hd_ex : ∀ y, HasDerivAt (fun z ↦ Real.exp (a ta - z)) (-Real.exp (a ta - y)) y :=
        fun y ↦ (((hasDerivAt_id' y).const_sub (a ta)).exp).congr_deriv (by ring)
      rcases eq_or_lt_of_le hp₀.2.1 with hx_a | ha_lt
      · dsimp only at hx_a; rw [← hx_a]
        rcases hu_left t₀ ⟨ht_pos, ht₀_Ioo.2.le⟩ with hdir | hneu
        · dsimp only [w]; nlinarith [Real.exp_pos (a ta - a t₀)]
        · exfalso
          have hd_e : HasDerivAt (fun y ↦ ε * (2 * α * t₀ + Real.exp (a ta - y)))
              (-ε * Real.exp (a ta - a t₀)) (a t₀) :=
            (((hd_ex (a t₀)).const_add (2 * α * t₀)).const_mul ε).congr_deriv (by ring)
          have hd_tot : HasDerivWithinAt (fun y ↦ w y t₀) (-ε * Real.exp (a ta - a t₀))
              (Set.Icc (a t₀) (b t₀)) (a t₀) := by
            have h := hneu.add hd_e.hasDerivWithinAt; rwa [zero_add] at h
          have hnn := derivWithin_Icc_left_nonneg_of_isMinOn
            (hab t₀ (Ioo_subset_Icc_self ht₀_Ioo)) (fun y hy ↦ by
              rw [hx_a]; exact hmin_pt y t₀ hp₀.1 hy) hd_tot
          linarith [mul_pos hε (Real.exp_pos (a ta - a t₀))]
      · exfalso
        have hx₀_Ioo : x₀ ∈ Set.Ioo (a t₀) (b t₀) := ⟨ha_lt, hx_lt_b⟩
        have hwx1 : ∀ y ∈ Set.Ioo (a t₀) (b t₀), HasDerivAt (fun z ↦ w z t₀)
            (ux y t₀ - ε * Real.exp (a ta - y)) y := fun y hy ↦
          ((hu_pde t₀ ht₀_Ioo y hy).1.add
            (((hd_ex y).const_add (2 * α * t₀)).const_mul ε)).congr_deriv (by ring)
        have hwx2 : HasDerivAt (fun y ↦ ux y t₀ - ε * Real.exp (a ta - y))
            (uxx x₀ t₀ + ε * Real.exp (a ta - x₀)) x₀ :=
          ((hu_pde t₀ ht₀_Ioo x₀ hx₀_Ioo).2.1.sub ((hd_ex x₀).const_mul ε)).congr_deriv (by ring)
        have hxx_nn := second_deriv_nonneg_of_isMinOn_Ioo hx₀_Ioo
          (fun y hy ↦ hmin_pt y t₀ hp₀.1 (Ioo_subset_Icc_self hy)) hwx1 hwx2
        obtain ⟨ut, hut_hd, hut_le⟩ := (hu_pde t₀ ht₀_Ioo x₀ hx₀_Ioo).2.2
        have ha_at := (ha_cont t₀ (Ioo_subset_Icc_self ht₀_Ioo)).continuousAt
          (Icc_mem_nhds ht₀_Ioo.1 ht₀_Ioo.2)
        have hb_at := (hb_cont t₀ (Ioo_subset_Icc_self ht₀_Ioo)).continuousAt
          (Icc_mem_nhds ht₀_Ioo.1 ht₀_Ioo.2)
        have hge_l : ∀ᶠ r in 𝓝[<] t₀, w x₀ t₀ ≤ w x₀ r := by
          filter_upwards [Ioo_mem_nhdsLT ht_pos,
            nhdsWithin_le_nhds (ha_at.eventually (Iio_mem_nhds hx₀_Ioo.1)),
            nhdsWithin_le_nhds (hb_at.eventually (Ioi_mem_nhds hx₀_Ioo.2))] with r hr har hbr
          exact hmin_pt x₀ r ⟨hr.1.le, hr.2.le.trans hp₀.1.2⟩ ⟨har.le, hbr.le⟩
        have hw_dt : HasDerivAt (fun r ↦ w x₀ r) (ut + 2 * α * ε) t₀ :=
          hut_hd.add (((((hasDerivAt_id' t₀).const_mul (2 * α)).add_const
            (Real.exp (a ta - x₀))).const_mul ε).congr_deriv (by ring))
        have ht_np : ut + 2 * α * ε ≤ 0 := by
          refine le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hw_dt).1 ?_
          filter_upwards [self_mem_nhdsWithin, hge_l] with r hr hgr
          rw [slope_def_field]
          exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hgr) (sub_neg.mpr hr).le
        have hexp_le : Real.exp (a ta - x₀) ≤ 1 := Real.exp_le_one_iff.mpr <| by
          linarith [isMinOn_iff.mp hmina t₀ hp₀.1, ha_lt]
        nlinarith [mul_pos hα hε]
    by_contra! hu_lt
    set D : ℝ := 2 * α * t + Real.exp (a ta - x)
    have hD : 0 < D := by dsimp [D]; have := ht_mem.1; positivity
    have hspec := hw_ge ((c - u x t) / (2 * D)) (div_pos (sub_pos.mpr hu_lt) (by positivity))
    have hmul : (c - u x t) / (2 * D) * D = (c - u x t) / 2 := by field_simp [hD.ne']
    dsimp only [D] at hmul; linarith
  have hT_int : ∀ y ∈ Set.Ioo (a T) (b T), c ≤ u y T := fun y hy ↦ by
    have hlt_Icc : Tendsto (fun r : ℝ ↦ r) (𝓝[<] T) (𝓝[Set.Icc 0 T] T) :=
      tendsto_nhdsWithin_iff.mpr ⟨nhdsWithin_le_nhds,
        mem_of_superset (Ioo_mem_nhdsLT hT) Ioo_subset_Icc_self⟩
    have hab_ev := ((ha_cont T (right_mem_Icc.mpr hT.le)).tendsto.comp hlt_Icc |>.eventually
      (Iio_mem_nhds hy.1)).and ((hb_cont T (right_mem_Icc.mpr hT.le)).tendsto.comp hlt_Icc
        |>.eventually (Ioi_mem_nhds hy.2))
    have hpair : Tendsto (fun r : ℝ ↦ (y, r)) (𝓝[<] T)
        (𝓝[{p : ℝ × ℝ | p.2 ∈ Set.Icc 0 T ∧ p.1 ∈ Set.Icc (a p.2) (b p.2)}] (y, T)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds, ?_⟩
      filter_upwards [Ioo_mem_nhdsLT hT, hab_ev] with r hr h
      exact ⟨Ioo_subset_Icc_self hr, h.1.le, h.2.le⟩
    refine ge_of_tendsto ((hu_cont (y, T) ⟨right_mem_Icc.mpr hT.le,
      Ioo_subset_Icc_self hy⟩).tendsto.comp hpair) ?_
    filter_upwards [Ioo_mem_nhdsLT hT, hab_ev] with r hr h
    exact htrunc r hr r ⟨hr.1.le, le_rfl⟩ y ⟨h.1.le, h.2.le⟩
  intro t ht_mem x hx_mem
  rcases eq_or_lt_of_le ht_mem.2 with rfl | ht_lt
  · rcases eq_or_lt_of_le hx_mem.1 with rfl | hx_gt
    · rcases hu_left t ⟨hT, le_rfl⟩ with hdir | _
      · exact hdir
      · have hne : (𝓝[Set.Ioo (a t) (b t)] (a t)).NeBot :=
          mem_closure_iff_nhdsWithin_neBot.mp
            (closure_Ioo (hab t ht_mem).ne ▸ left_mem_Icc.mpr (hab t ht_mem).le)
        refine ge_of_tendsto ((hu_cont (a t, t) ⟨ht_mem, hx_mem⟩).tendsto.comp
          (tendsto_nhdsWithin_iff.mpr
            ⟨(continuous_id'.prodMk continuous_const).continuousAt.tendsto.mono_left
              nhdsWithin_le_nhds, Filter.mem_of_superset self_mem_nhdsWithin fun _ hy ↦
                ⟨ht_mem, Ioo_subset_Icc_self hy⟩⟩))
          (Filter.eventually_of_mem self_mem_nhdsWithin hT_int)
    · rcases eq_or_lt_of_le hx_mem.2 with rfl | hx_lt
      · exact hu_right t ⟨hT, le_rfl⟩
      · exact hT_int x ⟨hx_gt, hx_lt⟩
  · rcases eq_or_lt_of_le ht_mem.1 with rfl | ht_pos
    · exact hc.trans (hu_init x hx_mem)
    · exact htrunc ((t + T) / 2) ⟨by linarith, by linarith⟩ t ⟨ht_pos.le, by linarith⟩ x hx_mem

end MovingStripMinPrinciple

/-! ### 3. Time-Scaled Single-Phase Layer Potentials -/

section PhaseLayerPotentials

/-- Time-scaled single-phase heat layer potential for thermal diffusivity `α` on `[0, T]`. -/
@[expose] noncomputable def phaseLayerTemp (α T r₀ : ℝ) (u₀ q r v : ℝ → ℝ) (x t : ℝ) : ℝ :=
  stefanLayerTemp (α * T) r₀ u₀ (fun σ ↦ q (σ / α)) (fun σ ↦ r (σ / α)) (fun σ ↦ v (σ / α))
    x (α * t)

/-- First spatial derivative integral of `phaseLayerTemp`. -/
@[expose] noncomputable def phaseLayerTempX (α T r₀ : ℝ) (u₀ q r v : ℝ → ℝ) (x t : ℝ) : ℝ :=
  stefanLayerTempX (α * T) r₀ u₀ (fun σ ↦ q (σ / α)) (fun σ ↦ r (σ / α)) (fun σ ↦ v (σ / α))
    x (α * t)

/-- Second spatial derivative integral of `phaseLayerTemp`. -/
@[expose] noncomputable def phaseLayerTempXX (α T r₀ : ℝ) (u₀ q r v : ℝ → ℝ) (x t : ℝ) : ℝ :=
  stefanLayerTempXX (α * T) r₀ u₀ (fun σ ↦ q (σ / α)) (fun σ ↦ r (σ / α)) (fun σ ↦ v (σ / α))
    x (α * t)

/-- Unit-diffusivity specialization of `phaseLayerTemp` recovers `stefanLayerTemp`. -/
@[simp] theorem phaseLayerTemp_one (T r₀ : ℝ) (u₀ q r v : ℝ → ℝ) (x t : ℝ) :
    phaseLayerTemp 1 T r₀ u₀ q r v x t = stefanLayerTemp T r₀ u₀ q r v x t := by
  simp [phaseLayerTemp]

/-- Unit-diffusivity specialization of `phaseLayerTempX` recovers `stefanLayerTempX`. -/
@[simp] theorem phaseLayerTempX_one (T r₀ : ℝ) (u₀ q r v : ℝ → ℝ) (x t : ℝ) :
    phaseLayerTempX 1 T r₀ u₀ q r v x t = stefanLayerTempX T r₀ u₀ q r v x t := by
  simp [phaseLayerTempX]

/-- Unit-diffusivity specialization of `phaseLayerTempXX` recovers `stefanLayerTempXX`. -/
@[simp] theorem phaseLayerTempXX_one (T r₀ : ℝ) (u₀ q r v : ℝ → ℝ) (x t : ℝ) :
    phaseLayerTempXX 1 T r₀ u₀ q r v x t = stefanLayerTempXX T r₀ u₀ q r v x t := by
  simp [phaseLayerTempXX]

/-- Time-scaling representation of `phaseLayerTemp` in terms of unit-diffusivity
`stefanLayerTemp`. -/
theorem phaseLayerTemp_eq_stefanLayerTemp (α T r₀ : ℝ) (u₀ q r v : ℝ → ℝ) (x t : ℝ) :
    phaseLayerTemp α T r₀ u₀ q r v x t =
      stefanLayerTemp (α * T) r₀ u₀ (fun σ ↦ q (σ / α)) (fun σ ↦ r (σ / α))
        (fun σ ↦ v (σ / α)) x (α * t) := rfl

/-- Time-scaling representation of `phaseLayerTempX` in terms of unit-diffusivity
`stefanLayerTempX`. -/
theorem phaseLayerTempX_eq_stefanLayerTempX (α T r₀ : ℝ) (u₀ q r v : ℝ → ℝ) (x t : ℝ) :
    phaseLayerTempX α T r₀ u₀ q r v x t =
      stefanLayerTempX (α * T) r₀ u₀ (fun σ ↦ q (σ / α)) (fun σ ↦ r (σ / α))
        (fun σ ↦ v (σ / α)) x (α * t) := rfl

private theorem unitLayer_meas {T Lr : ℝ} {q r v : ℝ → ℝ} (hT : 0 < T)
    (hq : ContinuousOn q (Set.Icc 0 T))
    (hr_lip : ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T, |r t₁ - r t₂| ≤ Lr * |t₁ - t₂|)
    (hv_cont : ContinuousOn v (Set.Ioc 0 T)) :
    (∃ Mq ≥ 0, ∀ τ ∈ Set.Icc 0 T, |q τ| ≤ Mq) ∧
    AEStronglyMeasurable q (volume.restrict (Set.Ioc 0 T)) ∧
    AEStronglyMeasurable v (volume.restrict (Set.Ioc 0 T)) ∧
    ContinuousOn r (Set.Icc 0 T) := by
  obtain ⟨τq, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hT.le⟩
    (continuous_abs.comp_continuousOn hq)
  exact ⟨⟨|q τq|, abs_nonneg _, fun τ hτ ↦ isMaxOn_iff.mp hmax τ hτ⟩,
    (hq.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc,
    hv_cont.aestronglyMeasurable measurableSet_Ioc, continuousOn_of_lipschitz_Icc hr_lip⟩

private theorem unitLayer_core {T r₀ Lr Mv : ℝ} {u₀ q r v : ℝ → ℝ}
    (hT : 0 < T) (hr₀ : 0 < r₀) (hu₀ : ContinuousOn u₀ (Set.Icc 0 r₀)) (hbc : u₀ r₀ = 0)
    (hq : ContinuousOn q (Set.Icc 0 T))
    (hr_lip : ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T, |r t₁ - r t₂| ≤ Lr * |t₁ - t₂|)
    (hr_pos : ∀ t ∈ Set.Icc 0 T, 0 < r t)
    (hv_cont : ContinuousOn v (Set.Ioc 0 T)) (hv_bdd : ∀ τ ∈ Set.Icc 0 T, |v τ| ≤ Mv)
    (hvolt : ∀ t ∈ Set.Ioc 0 T, v t = 2 * stefanLayerTempX T r₀ u₀ q r v (r t) t) :
    ContinuousOn (fun p : ℝ × ℝ ↦ stefanLayerTemp T r₀ u₀ q r v p.1 p.2) {p | p.2 ≤ T} ∧
    (∀ t₀ ∈ Set.Ioc 0 T, ∀ x₀, x₀ ≠ 0 → x₀ ≠ r t₀ → x₀ ≠ -r t₀ →
      (ContinuousAt (fun p : ℝ × ℝ ↦ stefanLayerTempX T r₀ u₀ q r v p.1 p.2) (x₀, t₀) ∧
       ContinuousAt (fun p : ℝ × ℝ ↦ stefanLayerTempXX T r₀ u₀ q r v p.1 p.2) (x₀, t₀)) ∧
      HasDerivAt (fun y ↦ stefanLayerTemp T r₀ u₀ q r v y t₀)
        (stefanLayerTempX T r₀ u₀ q r v x₀ t₀) x₀ ∧
      HasDerivAt (fun y ↦ stefanLayerTempX T r₀ u₀ q r v y t₀)
        (stefanLayerTempXX T r₀ u₀ q r v x₀ t₀) x₀ ∧
      HasDerivAt (fun τ ↦ stefanLayerTemp T r₀ u₀ q r v x₀ τ)
        (stefanLayerTempXX T r₀ u₀ q r v x₀ t₀) t₀) ∧
    (∀ t₀ ∈ Set.Ioc 0 T,
      Tendsto (fun p : ℝ × ℝ ↦ stefanLayerTempX T r₀ u₀ q r v p.1 p.2)
        (𝓝[{p : ℝ × ℝ | p.2 ∈ Set.Icc 0 T ∧ p.1 < r p.2}] (r t₀, t₀)) (𝓝 (v t₀)) ∧
      Tendsto (fun p : ℝ × ℝ ↦ stefanLayerTempX T r₀ u₀ q r v p.1 p.2)
        (𝓝[{p : ℝ × ℝ | p.2 ∈ Set.Icc 0 T ∧ r p.2 < p.1}] (r t₀, t₀)) (𝓝 0) ∧
      Tendsto (fun p : ℝ × ℝ ↦ stefanLayerTempX T r₀ u₀ q r v p.1 p.2)
        (𝓝[{p : ℝ × ℝ | p.2 ∈ Set.Icc 0 T ∧ 0 < p.1}] (0, t₀)) (𝓝 (-q t₀))) := by
  obtain ⟨⟨Mq, _, hMq⟩, hq_m, hv_m, hr_c⟩ := unitLayer_meas hT hq hr_lip hv_cont
  refine ⟨((((continuous_initPotential hr₀.le hu₀ hbc).continuousOn.add
    (continuousOn_const.mul (continuousOn_curvePotential (γ := fun _ ↦ 0) hT.le continuousOn_const
      hq_m hMq))).add (continuousOn_curvePotential hT.le hr_c hv_m hv_bdd)).add
    (continuousOn_curvePotential (γ := fun τ ↦ -r τ) hT.le hr_c.neg hv_m hv_bdd)).congr
      (fun p _ ↦ stefanLayerTemp_def T r₀ u₀ q r v p.1 p.2),
    fun t₀ ht₀ x₀ hx0 hxr hxnr ↦ ?_, fun t₀ ht₀ ↦ ?_⟩
  · have ht_Icc : t₀ ∈ Set.Icc 0 T := ⟨ht₀.1.le, ht₀.2⟩
    obtain ⟨hci1, hci2⟩ := continuousAt_initPotential_derivs_pos hr₀.le hu₀ hbc x₀ ht₀.1
    obtain ⟨hdi1, hdi2, hdit⟩ := hasDerivAt_initPotential_pos hr₀.le hu₀ hbc x₀ ht₀.1
    obtain ⟨⟨hc0_1, hc0_2⟩, hd0_1, hd0_2, hd0_t⟩ :=
      offCurve_c21_curvePotential (γ := fun _ ↦ 0) continuousOn_const hq_m hMq ht_Icc hx0
    obtain ⟨⟨hcr_1, hcr_2⟩, hdr_1, hdr_2, hdr_t⟩ :=
      offCurve_c21_curvePotential hr_c hv_m hv_bdd ht_Icc hxr
    obtain ⟨⟨hcnr_1, hcnr_2⟩, hdnr_1, hdnr_2, hdnr_t⟩ :=
      offCurve_c21_curvePotential (γ := fun τ ↦ -r τ) hr_c.neg hv_m hv_bdd ht_Icc hxnr
    refine ⟨⟨(((hci1.add (continuousAt_const.mul hc0_1)).add hcr_1).add hcnr_1).congr
        (Eventually.of_forall fun p ↦ (stefanLayerTempX_def T r₀ u₀ q r v p.1 p.2).symm),
        (((hci2.add (continuousAt_const.mul hc0_2)).add hcr_2).add hcnr_2).congr
        (Eventually.of_forall fun p ↦ (stefanLayerTempXX_def T r₀ u₀ q r v p.1 p.2).symm)⟩,
      ((((hdi1.add (hd0_1.const_mul 2)).add hdr_1).add hdnr_1).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ stefanLayerTemp_def T r₀ u₀ q r v y t₀)).congr_deriv
        (stefanLayerTempX_def T r₀ u₀ q r v x₀ t₀).symm,
      ((((hdi2.add (hd0_2.const_mul 2)).add hdr_2).add hdnr_2).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ stefanLayerTempX_def T r₀ u₀ q r v y t₀)).congr_deriv
        (stefanLayerTempXX_def T r₀ u₀ q r v x₀ t₀).symm,
      ((((hdit.add (hd0_t.const_mul 2)).add hdr_t).add hdnr_t).congr_of_eventuallyEq
        (Eventually.of_forall fun τ ↦ stefanLayerTemp_def T r₀ u₀ q r v x₀ τ)).congr_deriv
        (stefanLayerTempXX_def T r₀ u₀ q r v x₀ t₀).symm⟩
  · have ht_Icc : t₀ ∈ Set.Icc 0 T := ⟨ht₀.1.le, ht₀.2⟩
    have hc_sm : ContinuousAt (fun p : ℝ × ℝ ↦
        initPotentialX r₀ u₀ p.1 p.2 + 2 * curvePotentialX T (fun _ ↦ 0) q p.1 p.2 +
          curvePotentialX T (fun τ ↦ -r τ) v p.1 p.2) (r t₀, t₀) :=
      ((continuousAt_initPotential_derivs_pos hr₀.le hu₀ hbc (r t₀) ht₀.1).1.add
        (continuousAt_const.mul (offCurve_c21_curvePotential (γ := fun _ ↦ 0) continuousOn_const
          hq_m hMq ht_Icc (hr_pos t₀ ht_Icc).ne').1.1)).add
        (offCurve_c21_curvePotential (γ := fun τ ↦ -r τ) hr_c.neg hv_m hv_bdd
          ht_Icc (by linarith [hr_pos t₀ ht_Icc])).1.1
    have hv_cw : ContinuousWithinAt v (Set.Icc 0 T) t₀ :=
      (hv_cont t₀ ht₀).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr ⟨Set.Ioi 0, isOpen_Ioi, ht₀.1,
        fun _ hτ ↦ ⟨hτ.1, hτ.2.2⟩⟩)
    have hsum_lt := (hc_sm.tendsto.mono_left nhdsWithin_le_nhds).add
      (tendsto_curvePotentialX_lt hr_lip hv_m hv_bdd ht₀ hv_cw)
    have hsum_gt := (hc_sm.tendsto.mono_left nhdsWithin_le_nhds).add
      (tendsto_curvePotentialX_gt hr_lip hv_m hv_bdd ht₀ hv_cw)
    have hvt₀ := hvolt t₀ ht₀; rw [stefanLayerTempX_def] at hvt₀
    have hcongr : (fun p : ℝ × ℝ ↦ (initPotentialX r₀ u₀ p.1 p.2 +
        2 * curvePotentialX T (fun _ ↦ 0) q p.1 p.2 +
        curvePotentialX T (fun τ ↦ -r τ) v p.1 p.2) + curvePotentialX T r v p.1 p.2) =
        fun p : ℝ × ℝ ↦ stefanLayerTempX T r₀ u₀ q r v p.1 p.2 :=
      funext fun p ↦ by rw [stefanLayerTempX_def]; ring
    rw [hcongr] at hsum_lt hsum_gt
    have hcomb := ((((continuousAt_initPotential_derivs_pos hr₀.le hu₀ hbc 0
        ht₀.1).1.tendsto.mono_left nhdsWithin_le_nhds).add
        ((tendsto_curvePotentialX_gt (L := 0) (γ := fun _ ↦ 0) (fun _ _ _ _ ↦ by simp)
          hq_m hMq ht₀ (hq t₀ ht_Icc)).const_mul 2)).add
        ((offCurve_c21_curvePotential hr_c hv_m hv_bdd ht_Icc
          (hr_pos t₀ ht_Icc).ne).1.1.tendsto.mono_left nhdsWithin_le_nhds)).add
        ((offCurve_c21_curvePotential (γ := fun τ ↦ -r τ) hr_c.neg hv_m hv_bdd ht_Icc
          (by linarith [hr_pos t₀ ht_Icc])).1.1.tendsto.mono_left nhdsWithin_le_nhds)
    have hodd := curvePotentialX_neg_x T r v 0 t₀; rw [neg_zero] at hodd
    have hval0 : initPotentialX r₀ u₀ 0 t₀ +
        2 * (-(1 / 2) * q t₀ + curvePotentialX T (fun _ ↦ 0) q 0 t₀) +
        curvePotentialX T r v 0 t₀ + curvePotentialX T (fun τ ↦ -r τ) v 0 t₀ = -q t₀ := by
      rw [initPotentialX_zero_left, curvePotentialX_zero_curve_zero]; linarith
    rw [hval0] at hcomb
    exact ⟨by convert hsum_lt using 2; linarith, by convert hsum_gt using 2; linarith,
      hcomb.congr fun p ↦ (stefanLayerTempX_def T r₀ u₀ q r v p.1 p.2).symm⟩

private theorem derivWithin_continuousOn_of_boundary_limits {T : ℝ} {q r v : ℝ → ℝ}
    {u uX : ℝ → ℝ → ℝ} (hq : ContinuousOn q (Set.Icc 0 T)) (hr_c : ContinuousOn r (Set.Icc 0 T))
    (hr_pos : ∀ t ∈ Set.Icc 0 T, 0 < r t) (hv_c : ContinuousOn v (Set.Ioc 0 T))
    (huX_int : ∀ t ∈ Set.Ioc 0 T, ∀ x ∈ Set.Ioo 0 (r t),
      ContinuousAt (fun p : ℝ × ℝ ↦ uX p.1 p.2) (x, t))
    (huX_0 : ∀ t₀ ∈ Set.Ioc 0 T, Tendsto (fun p : ℝ × ℝ ↦ uX p.1 p.2)
      (𝓝[{p : ℝ × ℝ | p.2 ∈ Set.Icc 0 T ∧ 0 < p.1}] (0, t₀)) (𝓝 (-q t₀)))
    (huX_r : ∀ t₀ ∈ Set.Ioc 0 T, Tendsto (fun p : ℝ × ℝ ↦ uX p.1 p.2)
      (𝓝[{p : ℝ × ℝ | p.2 ∈ Set.Icc 0 T ∧ p.1 < r p.2}] (r t₀, t₀)) (𝓝 (v t₀)))
    (hdw_0 : ∀ t ∈ Set.Ioc 0 T, derivWithin (fun y ↦ u y t) (Set.Icc 0 (r t)) 0 = -q t)
    (hdw_r : ∀ t ∈ Set.Ioc 0 T, derivWithin (fun y ↦ u y t) (Set.Icc 0 (r t)) (r t) = v t)
    (hdw_int : ∀ t ∈ Set.Ioc 0 T, ∀ x ∈ Set.Ioo 0 (r t),
      derivWithin (fun y ↦ u y t) (Set.Icc 0 (r t)) x = uX x t) :
    ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin (fun y ↦ u y p.2) (Set.Icc 0 (r p.2)) p.1)
      {p : ℝ × ℝ | p.2 ∈ Set.Ioc 0 T ∧ p.1 ∈ Set.Icc 0 (r p.2)} := by
  let S : Set (ℝ × ℝ) := {p | p.2 ∈ Set.Ioc 0 T ∧ p.1 ∈ Set.Icc 0 (r p.2)}
  have hmapS : MapsTo Prod.snd S (Set.Icc 0 T) := fun _ hp ↦ ⟨hp.1.1.le, hp.1.2⟩
  have hr_sub : ContinuousOn (fun p : ℝ × ℝ ↦ r p.2 - p.1) S :=
    (hr_c.comp continuousOn_snd hmapS).sub continuousOn_fst
  intro ⟨x₀, t₀⟩ hp₀
  rcases eq_or_lt_of_le hp₀.2.1 with rfl | hx₀_pos
  · rw [Metric.continuousWithinAt_iff]; intro ε hε; rw [hdw_0 t₀ hp₀.1]
    obtain ⟨δ₁, hδ₁, hq_osc⟩ :=
      Metric.continuousWithinAt_iff.mp (hq t₀ ⟨hp₀.1.1.le, hp₀.1.2⟩).neg ε hε
    obtain ⟨δ₂, hδ₂, huX_osc⟩ := Metric.tendsto_nhdsWithin_nhds.mp (huX_0 t₀ hp₀.1) ε hε
    obtain ⟨δ₃, hδ₃, hr_osc⟩ := Metric.continuousWithinAt_iff.mp
      (hr_c t₀ ⟨hp₀.1.1.le, hp₀.1.2⟩) (r t₀ / 2) (half_pos (hr_pos t₀ ⟨hp₀.1.1.le, hp₀.1.2⟩))
    refine ⟨min δ₁ (min δ₂ (min δ₃ (r t₀ / 2))),
      lt_min hδ₁ (lt_min hδ₂ (lt_min hδ₃ (half_pos (hr_pos t₀ ⟨hp₀.1.1.le, hp₀.1.2⟩)))), ?_⟩
    intro ⟨x, t⟩ hp hdist
    have hdt := (le_max_right (dist x 0) (dist t t₀)).trans_lt hdist
    have hdx := (le_max_left (dist x 0) (dist t t₀)).trans_lt hdist
    rcases eq_or_lt_of_le hp.2.1 with rfl | hx_pos
    · rw [hdw_0 t hp.1]; exact hq_osc ⟨hp.1.1.le, hp.1.2⟩ (hdt.trans_le (min_le_left _ _))
    · have hrt_hi : r t₀ / 2 < r t := by
        have h := hr_osc ⟨hp.1.1.le, hp.1.2⟩
          (hdt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
        rw [Real.dist_eq] at h; linarith [(abs_lt.mp h).1]
      have hx_lt_rt : x < r t := by
        have h := hdx.trans_le
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
        rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos] at h; linarith
      rw [hdw_int t hp.1 x ⟨hx_pos, hx_lt_rt⟩]
      exact huX_osc ⟨⟨hp.1.1.le, hp.1.2⟩, hx_pos⟩
        (hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  · rcases eq_or_lt_of_le hp₀.2.2 with hx₀_eq | hx₀_lt
    · dsimp only at hx₀_eq; subst hx₀_eq
      rw [Metric.continuousWithinAt_iff]; intro ε hε; rw [hdw_r t₀ hp₀.1]
      obtain ⟨δ₁, hδ₁, hv_osc⟩ := Metric.continuousWithinAt_iff.mp (hv_c t₀ hp₀.1) ε hε
      obtain ⟨δ₂, hδ₂, huX_osc⟩ := Metric.tendsto_nhdsWithin_nhds.mp (huX_r t₀ hp₀.1) ε hε
      refine ⟨min δ₁ (min δ₂ (r t₀ / 2)),
        lt_min hδ₁ (lt_min hδ₂ (half_pos (hr_pos t₀ ⟨hp₀.1.1.le, hp₀.1.2⟩))), ?_⟩
      intro ⟨x, t⟩ hp hdist
      have hdt := (le_max_right (dist x (r t₀)) (dist t t₀)).trans_lt hdist
      have hdx := (le_max_left (dist x (r t₀)) (dist t t₀)).trans_lt hdist
      rcases eq_or_lt_of_le hp.2.2 with hx_eq | hx_lt
      · dsimp only at hx_eq; rw [hx_eq, hdw_r t hp.1]
        exact hv_osc hp.1 (hdt.trans_le (min_le_left _ _))
      · have hx_pos : 0 < x := by
          have h := hdx.trans_le ((min_le_right _ _).trans (min_le_right _ _))
          rw [Real.dist_eq] at h; linarith [(abs_lt.mp h).1, hr_pos t₀ ⟨hp₀.1.1.le, hp₀.1.2⟩]
        rw [hdw_int t hp.1 x ⟨hx_pos, hx_lt⟩]
        exact huX_osc ⟨⟨hp.1.1.le, hp.1.2⟩, hx_lt⟩
          (hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    · have hopen_int : {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < r p.2} ∈ 𝓝[S] (x₀, t₀) := by
        filter_upwards [nhdsWithin_le_nhds ((isOpen_lt continuous_const continuous_fst).mem_nhds
          hx₀_pos), (hr_sub (x₀, t₀) hp₀).eventually (Ioi_mem_nhds (sub_pos.mpr hx₀_lt))]
          with p hp1 hp2
        exact ⟨hp1, sub_pos.mp hp2⟩
      refine ((huX_int t₀ hp₀.1 x₀ ⟨hx₀_pos, hx₀_lt⟩).continuousWithinAt
        (s := S)).congr_of_eventuallyEq ?_ (hdw_int t₀ hp₀.1 x₀ ⟨hx₀_pos, hx₀_lt⟩)
      filter_upwards [self_mem_nhdsWithin, hopen_int] with p hp hpi
      exact hdw_int p.2 hp.1 p.1 hpi

private theorem rescale_layer_inputs {α T Lr Mv : ℝ} {r₀ : ℝ} {u₀ q r v : ℝ → ℝ}
    (hα : 0 < α) (hT : 0 < T) (hq : ContinuousOn q (Set.Icc 0 T))
    (hr_lip : ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T, |r t₁ - r t₂| ≤ Lr * |t₁ - t₂|)
    (hr_pos : ∀ t ∈ Set.Icc 0 T, 0 < r t)
    (hv_cont : ContinuousOn v (Set.Ioc 0 T)) (hv_bdd : ∀ τ ∈ Set.Icc 0 T, |v τ| ≤ Mv)
    (hvolt : ∀ t ∈ Set.Ioc 0 T, v t = 2 * phaseLayerTempX α T r₀ u₀ q r v (r t) t) :
    0 < α * T ∧
    ContinuousOn (fun σ ↦ q (σ / α)) (Set.Icc 0 (α * T)) ∧
    (∀ σ₁ ∈ Set.Icc 0 (α * T), ∀ σ₂ ∈ Set.Icc 0 (α * T),
      |r (σ₁ / α) - r (σ₂ / α)| ≤ (Lr / α) * |σ₁ - σ₂|) ∧
    (∀ σ ∈ Set.Icc 0 (α * T), 0 < r (σ / α)) ∧
    ContinuousOn (fun σ ↦ v (σ / α)) (Set.Ioc 0 (α * T)) ∧
    (∀ σ ∈ Set.Icc 0 (α * T), |v (σ / α)| ≤ Mv) ∧
    (∀ σ ∈ Set.Ioc 0 (α * T), v (σ / α) = 2 * stefanLayerTempX (α * T) r₀ u₀
      (fun τ ↦ q (τ / α)) (fun τ ↦ r (τ / α)) (fun τ ↦ v (τ / α)) (r (σ / α)) σ) := by
  have hIcc : MapsTo (fun σ : ℝ ↦ σ / α) (Set.Icc 0 (α * T)) (Set.Icc 0 T) := fun σ hσ ↦
    ⟨div_nonneg hσ.1 hα.le, (div_le_iff₀ hα).mpr (by linarith [hσ.2])⟩
  have hIoc : MapsTo (fun σ : ℝ ↦ σ / α) (Set.Ioc 0 (α * T)) (Set.Ioc 0 T) := fun σ hσ ↦
    ⟨div_pos hσ.1 hα, (div_le_iff₀ hα).mpr (by linarith [hσ.2])⟩
  exact ⟨mul_pos hα hT, hq.comp (continuous_id.div_const α).continuousOn hIcc,
    fun σ₁ hσ₁ σ₂ hσ₂ ↦ by
      have h := hr_lip (σ₁ / α) (hIcc hσ₁) (σ₂ / α) (hIcc hσ₂)
      rw [← sub_div, abs_div, abs_of_pos hα] at h; exact h.trans_eq (by ring),
    fun σ hσ ↦ hr_pos (σ / α) (hIcc hσ),
    hv_cont.comp (continuous_id.div_const α).continuousOn hIoc,
    fun σ hσ ↦ hv_bdd (σ / α) (hIcc hσ),
    fun σ hσ ↦ by
      have h := hvolt (σ / α) (hIoc hσ)
      rwa [phaseLayerTempX, mul_div_cancel₀ σ hα.ne'] at h⟩

/-- Exterior vanishing of the time-scaled phase layer potential: for every `t ∈ [0, T]` and
`x ≥ r(t)`, `phaseLayerTemp α T r₀ u₀ q r v x t = 0`. -/
theorem phaseLayerTemp_eq_zero_of_ge {α T r₀ Lr Mv : ℝ} {u₀ q r v : ℝ → ℝ}
    (hα : 0 < α) (hT : 0 < T) (hr₀ : 0 < r₀)
    (hu₀ : ContinuousOn u₀ (Set.Icc 0 r₀)) (hbc : u₀ r₀ = 0)
    (hq : ContinuousOn q (Set.Icc 0 T))
    (hr_lip : ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T, |r t₁ - r t₂| ≤ Lr * |t₁ - t₂|)
    (hr0 : r 0 = r₀) (hr_pos : ∀ t ∈ Set.Icc 0 T, 0 < r t)
    (hv_cont : ContinuousOn v (Set.Ioc 0 T)) (hv_bdd : ∀ τ ∈ Set.Icc 0 T, |v τ| ≤ Mv)
    (hvolt : ∀ t ∈ Set.Ioc 0 T, v t = 2 * phaseLayerTempX α T r₀ u₀ q r v (r t) t) :
    ∀ t ∈ Set.Icc 0 T, ∀ x ≥ r t, phaseLayerTemp α T r₀ u₀ q r v x t = 0 := by
  obtain ⟨hT', hq', hr'_lip, hr'_pos, hv'_c, hv'_bdd, hvolt'⟩ :=
    rescale_layer_inputs hα hT hq hr_lip hr_pos hv_cont hv_bdd hvolt
  set T' := α * T; set q' := fun σ ↦ q (σ / α)
  set r' := fun σ ↦ r (σ / α); set v' := fun σ ↦ v (σ / α)
  obtain ⟨⟨Mq, hMq_nn, hMq⟩, _, _, hr'_c⟩ := unitLayer_meas hT' hq' hr'_lip hv'_c
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := exists_abs_evenSupportExt_le hr₀.le hu₀
  have hMv_nn : 0 ≤ Mv := (abs_nonneg _).trans (hv'_bdd 0 ⟨le_rfl, hT'.le⟩)
  obtain ⟨τr, _, hmax_r⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hT'.le⟩
    (continuous_abs.comp_continuousOn hr'_c)
  set R : ℝ := max r₀ |r' τr|
  have hR_r₀ : r₀ ≤ R := le_max_left _ _
  have hR_r : |r' τr| ≤ R := le_max_right _ _
  have hR_nn : 0 ≤ R := hr₀.le.trans hR_r₀
  set C_dec : ℝ := (2 * r₀ * M₀ + 2 * T' * Mq + 2 * T' * Mv) / Real.sqrt Real.pi
  have hC_nn : 0 ≤ C_dec := by positivity
  obtain ⟨hu_c, hc21, hlim⟩ :=
    unitLayer_core hT' hr₀ hu₀ hbc hq' hr'_lip hr'_pos hv'_c hv'_bdd hvolt'
  have hdecay : ∀ τ ∈ Set.Icc 0 T', ∀ y > R,
      |stefanLayerTemp T' r₀ u₀ q' r' v' y τ| ≤ C_dec / (y - R) := fun τ _ y hy ↦ by
    have hsp : 0 < y - R := sub_pos.mpr hy
    have hb_i := (abs_initPotential_le_div_sub hr₀.le hu₀ hbc hM₀ (hR_r₀.trans_lt hy) τ).trans
      (div_le_div_of_nonneg_left (by positivity) hsp (by linarith))
    have hb_0 : |curvePotential T' (fun _ ↦ 0) q' y τ| ≤ (T' * Mq / Real.sqrt Real.pi) / (y - R) :=
      (abs_curvePotential_le_div_sub hT'.le (Γ := 0) (fun _ _ ↦ by simp) hMq
        (hR_nn.trans_lt hy) τ).trans (div_le_div_of_nonneg_left (by positivity) hsp (by linarith))
    have hb_r := (abs_curvePotential_le_div_sub hT'.le (γ := r') (Γ := |r' τr|)
      (fun a ha ↦ isMaxOn_iff.mp hmax_r a ha) hv'_bdd (hR_r.trans_lt hy) τ).trans
      (div_le_div_of_nonneg_left (by positivity) hsp (by linarith))
    have hb_nr := (abs_curvePotential_le_div_sub hT'.le (γ := fun a ↦ -r' a) (Γ := |r' τr|)
      (fun a ha ↦ by rw [abs_neg]; exact isMaxOn_iff.mp hmax_r a ha) hv'_bdd
      (hR_r.trans_lt hy) τ).trans (div_le_div_of_nonneg_left (by positivity) hsp (by linarith))
    rw [stefanLayerTemp_def]
    have ht1 := abs_add_le
      (initPotential r₀ u₀ y τ + 2 * curvePotential T' (fun _ ↦ 0) q' y τ +
        curvePotential T' r' v' y τ) (curvePotential T' (fun a ↦ -r' a) v' y τ)
    have ht2 := abs_add_le
      (initPotential r₀ u₀ y τ + 2 * curvePotential T' (fun _ ↦ 0) q' y τ)
      (curvePotential T' r' v' y τ)
    have ht3 := abs_add_le (initPotential r₀ u₀ y τ) (2 * curvePotential T' (fun _ ↦ 0) q' y τ)
    rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)] at ht3
    have hsum : (2 * r₀ * M₀ / Real.sqrt Real.pi) / (y - R) +
        2 * ((T' * Mq / Real.sqrt Real.pi) / (y - R)) + (T' * Mv / Real.sqrt Real.pi) / (y - R) +
        (T' * Mv / Real.sqrt Real.pi) / (y - R) = C_dec / (y - R) := by simp only [C_dec]; ring
    linarith
  have hbc_ext : ∀ τ ∈ Set.Ioc 0 T', ∀ X > r' τ,
      HasDerivWithinAt (fun z ↦ stefanLayerTemp T' r₀ u₀ q' r' v' z τ) 0 (Set.Icc (r' τ) X)
        (r' τ) := fun τ hτ X hX ↦ by
    have hlim_z : Tendsto (fun z ↦ stefanLayerTempX T' r₀ u₀ q' r' v' z τ) (𝓝[>] (r' τ)) (𝓝 0) :=
      ((hlim τ hτ).2.1.comp (tendsto_nhdsWithin_iff.mpr
        ⟨((continuous_id'.prodMk continuous_const).tendsto (r' τ)).mono_left nhdsWithin_le_nhds,
          Filter.mem_of_superset self_mem_nhdsWithin fun _ hz ↦ ⟨⟨hτ.1.le, hτ.2⟩, hz⟩⟩)).congr
        fun _ ↦ rfl
    exact hasDerivWithinAt_Icc_left_of_tendsto_deriv hX
      ((hu_c.comp (continuousOn_id.prodMk continuousOn_const) fun _ _ ↦ hτ.2).congr fun _ _ ↦ rfl)
      (fun z hz ↦ (hc21 τ hτ z ((hr'_pos τ ⟨hτ.1.le, hτ.2⟩).trans hz.1).ne' hz.1.ne'
        (by linarith [hr'_pos τ ⟨hτ.1.le, hτ.2⟩, hz.1])).2.1) hlim_z
  intro t ht x hx
  have hαt : α * t ∈ Set.Icc 0 T' := ⟨mul_nonneg hα.le ht.1, mul_le_mul_of_nonneg_left ht.2 hα.le⟩
  have hrx : r' (α * t) ≤ x := by dsimp [r']; rwa [mul_div_cancel_left₀ t hα.ne']
  have hsign : ∀ sgn : ℝ, |sgn| = 1 → ∀ ε > 0,
      -ε ≤ sgn * stefanLayerTemp T' r₀ u₀ q' r' v' x (α * t) := by
    intro sgn hsgn ε hε
    obtain ⟨tm, _, hmax_tm⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hT'.le⟩ hr'_c
    set X : ℝ := max (max x (r' tm + 1)) (R + C_dec / ε + 1)
    have hr_lt_X : ∀ τ ∈ Set.Icc 0 T', r' τ < X := fun τ hτ ↦ by
      have := isMaxOn_iff.mp hmax_tm τ hτ
      have := (le_max_right x (r' tm + 1)).trans (le_max_left _ (R + C_dec / ε + 1)); linarith
    have hX_gt_R : R < X := by
      have : R + C_dec / ε + 1 ≤ X := le_max_right _ _
      have : 0 ≤ C_dec / ε := div_nonneg hC_nn hε.le; linarith
    refine moving_strip_min_principle (α := 1) (c := -ε) (a := r') (b := fun _ ↦ X)
      (u := fun y τ ↦ sgn * stefanLayerTemp T' r₀ u₀ q' r' v' y τ)
      (ux := fun y τ ↦ sgn * stefanLayerTempX T' r₀ u₀ q' r' v' y τ)
      (uxx := fun y τ ↦ sgn * stefanLayerTempXX T' r₀ u₀ q' r' v' y τ)
      one_pos hT' (by linarith) hr'_c continuousOn_const hr_lt_X
      (continuousOn_const.mul (hu_c.mono fun _ hp ↦ hp.1.2))
      (fun y hy ↦ by
        have hy0 : r₀ ≤ y := by
          have hr'0 : r' 0 = r₀ := by dsimp [r']; rw [zero_div, hr0]
          linarith [hy.1]
        rw [(stefanLayerTemp_zero hT'.le hbc).2 y hy0, mul_zero])
      (fun τ hτ ↦ Or.inr (by
        have h := (hbc_ext τ hτ X (hr_lt_X τ ⟨hτ.1.le, hτ.2⟩)).const_mul sgn; rwa [mul_zero] at h))
      (fun τ hτ ↦ by
        have hdiv : C_dec / (X - R) ≤ ε := by
          rw [div_le_iff₀ (sub_pos.mpr hX_gt_R)]
          have h1 : C_dec = (C_dec / ε) * ε := (div_mul_cancel₀ C_dec hε.ne').symm
          have h2 : R + C_dec / ε + 1 ≤ X := le_max_right _ _; nlinarith
        have habs : |sgn * stefanLayerTemp T' r₀ u₀ q' r' v' X τ| ≤ ε := by
          rw [abs_mul, hsgn, one_mul]; exact (hdecay τ ⟨hτ.1.le, hτ.2⟩ X hX_gt_R).trans hdiv
        exact (abs_le.mp habs).1)
      (fun τ hτ y hy ↦ by
        have h := (hc21 τ ⟨hτ.1, hτ.2.le⟩ y ((hr'_pos τ ⟨hτ.1.le, hτ.2.le⟩).trans hy.1).ne'
          hy.1.ne' (by linarith [hr'_pos τ ⟨hτ.1.le, hτ.2.le⟩, hy.1])).2
        exact ⟨h.1.const_mul sgn, h.2.1.const_mul sgn, _, h.2.2.const_mul sgn, by
          ring_nf; exact le_rfl⟩)
      (α * t) hαt x ⟨hrx, (le_max_left x _).trans (le_max_left _ _)⟩
  have hge0 : 0 ≤ stefanLayerTemp T' r₀ u₀ q' r' v' x (α * t) := by
    by_contra! hlt
    have h := hsign 1 (by norm_num) (-stefanLayerTemp T' r₀ u₀ q' r' v' x (α * t) / 2) (by linarith)
    linarith
  have hle0 : stefanLayerTemp T' r₀ u₀ q' r' v' x (α * t) ≤ 0 := by
    by_contra! hgt
    have h := hsign (-1) (by norm_num) (stefanLayerTemp T' r₀ u₀ q' r' v' x (α * t) / 2)
      (by linarith)
    linarith
  exact le_antisymm hle0 hge0

private theorem timeScale_boundary_traces {α T : ℝ} {q r v : ℝ → ℝ}
    {u uX uXX : ℝ → ℝ → ℝ} (hα : 0 < α)
    (hq : ContinuousOn q (Set.Icc 0 T)) (hr_c : ContinuousOn r (Set.Icc 0 T))
    (hr_pos : ∀ t ∈ Set.Icc 0 T, 0 < r t) (hv_c : ContinuousOn v (Set.Ioc 0 T))
    (hu'_c : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) {p | p.2 ≤ α * T})
    (hc21' : ∀ σ ∈ Set.Ioc 0 (α * T), ∀ x₀, x₀ ≠ 0 → x₀ ≠ r (σ / α) → x₀ ≠ -r (σ / α) →
      (ContinuousAt (fun p : ℝ × ℝ ↦ uX p.1 p.2) (x₀, σ) ∧
       ContinuousAt (fun p : ℝ × ℝ ↦ uXX p.1 p.2) (x₀, σ)) ∧
      HasDerivAt (fun y ↦ u y σ) (uX x₀ σ) x₀ ∧
      HasDerivAt (fun y ↦ uX y σ) (uXX x₀ σ) x₀ ∧
      HasDerivAt (fun τ ↦ u x₀ τ) (uXX x₀ σ) σ)
    (hlim' : ∀ σ ∈ Set.Ioc 0 (α * T),
      Tendsto (fun p : ℝ × ℝ ↦ uX p.1 p.2)
        (𝓝[{p : ℝ × ℝ | p.2 ∈ Set.Icc 0 (α * T) ∧ p.1 < r (p.2 / α)}] (r (σ / α), σ))
        (𝓝 (v (σ / α))) ∧
      Tendsto (fun p : ℝ × ℝ ↦ uX p.1 p.2)
        (𝓝[{p : ℝ × ℝ | p.2 ∈ Set.Icc 0 (α * T) ∧ 0 < p.1}] (0, σ)) (𝓝 (-q (σ / α)))) :
    ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 (α * p.2)) (Set.univ ×ˢ Set.Icc 0 T) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ uX p.1 (α * p.2))
      {p : ℝ × ℝ | p.2 ∈ Set.Ioc 0 T ∧ p.1 ∈ Set.Ioo 0 (r p.2)} ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ uXX p.1 (α * p.2))
      {p : ℝ × ℝ | p.2 ∈ Set.Ioc 0 T ∧ p.1 ∈ Set.Ioo 0 (r p.2)} ∧
    (∀ t ∈ Set.Ioc 0 T, ∀ x ∈ Set.Ioo 0 (r t),
      HasDerivAt (fun y ↦ u y (α * t)) (uX x (α * t)) x ∧
      HasDerivAt (fun y ↦ uX y (α * t)) (uXX x (α * t)) x ∧
      HasDerivAt (fun τ ↦ u x (α * τ)) (α * uXX x (α * t)) t) ∧
    (∀ t ∈ Set.Ioc 0 T, DifferentiableOn ℝ (fun y ↦ u y (α * t)) (Set.Icc 0 (r t))) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin (fun y ↦ u y (α * p.2)) (Set.Icc 0 (r p.2)) p.1)
      {p : ℝ × ℝ | p.2 ∈ Set.Ioc 0 T ∧ p.1 ∈ Set.Icc 0 (r p.2)} ∧
    (∀ t ∈ Set.Ioc 0 T, derivWithin (fun y ↦ u y (α * t)) (Set.Icc 0 (r t)) 0 = -q t) ∧
    (∀ t ∈ Set.Ioc 0 T, derivWithin (fun y ↦ u y (α * t)) (Set.Icc 0 (r t)) (r t) = v t) := by
  have hscale : Continuous fun p : ℝ × ℝ ↦ (p.1, α * p.2) :=
    continuous_fst.prodMk (continuous_const.mul continuous_snd)
  have hα_Ioc : ∀ {t}, t ∈ Set.Ioc 0 T → α * t ∈ Set.Ioc 0 (α * T) := fun ht ↦
    ⟨mul_pos hα ht.1, mul_le_mul_of_nonneg_left ht.2 hα.le⟩
  have hu_c : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 (α * p.2)) (Set.univ ×ˢ Set.Icc 0 T) :=
    hu'_c.comp hscale.continuousOn fun _ hp ↦ mul_le_mul_of_nonneg_left hp.2.2 hα.le
  have hc21 : ∀ t ∈ Set.Ioc 0 T, ∀ x ∈ Set.Ioo 0 (r t),
      (ContinuousAt (fun p : ℝ × ℝ ↦ uX p.1 (α * p.2)) (x, t) ∧
       ContinuousAt (fun p : ℝ × ℝ ↦ uXX p.1 (α * p.2)) (x, t)) ∧
      HasDerivAt (fun y ↦ u y (α * t)) (uX x (α * t)) x ∧
      HasDerivAt (fun y ↦ uX y (α * t)) (uXX x (α * t)) x ∧
      HasDerivAt (fun τ ↦ u x (α * τ)) (α * uXX x (α * t)) t := fun t ht x hx ↦ by
    have h := hc21' (α * t) (hα_Ioc ht) x hx.1.ne'
      (by rw [mul_div_cancel_left₀ t hα.ne']; exact hx.2.ne)
      (by rw [mul_div_cancel_left₀ t hα.ne']; linarith [hx.1, hx.2])
    exact ⟨⟨h.1.1.comp_of_eq hscale.continuousAt rfl, h.1.2.comp_of_eq hscale.continuousAt rfl⟩,
      h.2.1, h.2.2.1, (h.2.2.2.comp t ((hasDerivAt_id' t).const_mul α)).congr_deriv (by ring)⟩
  have hlim_0 : ∀ t₀ ∈ Set.Ioc 0 T, Tendsto (fun p : ℝ × ℝ ↦ uX p.1 (α * p.2))
      (𝓝[{p : ℝ × ℝ | p.2 ∈ Set.Icc 0 T ∧ 0 < p.1}] (0, t₀)) (𝓝 (-q t₀)) := fun t₀ ht₀ ↦ by
    have h := (hlim' (α * t₀) (hα_Ioc ht₀)).2; rw [mul_div_cancel_left₀ t₀ hα.ne'] at h
    have hmap : Tendsto (fun p : ℝ × ℝ ↦ (p.1, α * p.2))
        (𝓝[{p : ℝ × ℝ | p.2 ∈ Set.Icc 0 T ∧ 0 < p.1}] (0, t₀))
        (𝓝[{p : ℝ × ℝ | p.2 ∈ Set.Icc 0 (α * T) ∧ 0 < p.1}] (0, α * t₀)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hscale.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        Filter.eventually_of_mem self_mem_nhdsWithin fun p hp ↦
          ⟨⟨mul_nonneg hα.le hp.1.1, mul_le_mul_of_nonneg_left hp.1.2 hα.le⟩, hp.2⟩⟩
    exact h.comp hmap
  have hlim_r : ∀ t₀ ∈ Set.Ioc 0 T, Tendsto (fun p : ℝ × ℝ ↦ uX p.1 (α * p.2))
      (𝓝[{p : ℝ × ℝ | p.2 ∈ Set.Icc 0 T ∧ p.1 < r p.2}] (r t₀, t₀)) (𝓝 (v t₀)) := fun t₀ ht₀ ↦ by
    have h := (hlim' (α * t₀) (hα_Ioc ht₀)).1; rw [mul_div_cancel_left₀ t₀ hα.ne'] at h
    have hmap : Tendsto (fun p : ℝ × ℝ ↦ (p.1, α * p.2))
        (𝓝[{p : ℝ × ℝ | p.2 ∈ Set.Icc 0 T ∧ p.1 < r p.2}] (r t₀, t₀))
        (𝓝[{p : ℝ × ℝ | p.2 ∈ Set.Icc 0 (α * T) ∧ p.1 < r (p.2 / α)}] (r t₀, α * t₀)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hscale.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        Filter.eventually_of_mem self_mem_nhdsWithin fun p hp ↦
          ⟨⟨mul_nonneg hα.le hp.1.1, mul_le_mul_of_nonneg_left hp.1.2 hα.le⟩,
            by simpa only [mul_div_cancel_left₀ _ hα.ne'] using hp.2⟩⟩
    exact h.comp hmap
  have hhd_0 : ∀ t ∈ Set.Ioc 0 T,
      HasDerivWithinAt (fun y ↦ u y (α * t)) (-q t) (Set.Icc 0 (r t)) 0 := fun t ht ↦
    hasDerivWithinAt_Icc_left_of_tendsto_deriv (hr_pos t ⟨ht.1.le, ht.2⟩)
      (hu_c.comp (continuousOn_id.prodMk continuousOn_const) fun _ _ ↦ ⟨trivial, ht.1.le, ht.2⟩)
      (fun y hy ↦ (hc21 t ht y hy).2.1) ((hlim_0 t ht).comp (tendsto_nhdsWithin_iff.mpr
        ⟨((continuous_id'.prodMk continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds,
          Filter.mem_of_superset self_mem_nhdsWithin fun _ hy ↦ ⟨⟨ht.1.le, ht.2⟩, hy⟩⟩))
  have hhd_r : ∀ t ∈ Set.Ioc 0 T,
      HasDerivWithinAt (fun y ↦ u y (α * t)) (v t) (Set.Icc 0 (r t)) (r t) := fun t ht ↦
    hasDerivWithinAt_Icc_right_of_tendsto_deriv (hr_pos t ⟨ht.1.le, ht.2⟩)
      (hu_c.comp (continuousOn_id.prodMk continuousOn_const) fun _ _ ↦ ⟨trivial, ht.1.le, ht.2⟩)
      (fun y hy ↦ (hc21 t ht y hy).2.1) ((hlim_r t ht).comp (tendsto_nhdsWithin_iff.mpr
        ⟨((continuous_id'.prodMk continuous_const).tendsto (r t)).mono_left nhdsWithin_le_nhds,
          Filter.mem_of_superset self_mem_nhdsWithin fun _ hy ↦ ⟨⟨ht.1.le, ht.2⟩, hy⟩⟩))
  have hdw_0 : ∀ t ∈ Set.Ioc 0 T, derivWithin (fun y ↦ u y (α * t)) (Set.Icc 0 (r t)) 0 = -q t :=
    fun t ht ↦ (hhd_0 t ht).derivWithin
      (uniqueDiffOn_Icc (hr_pos t ⟨ht.1.le, ht.2⟩) 0 (left_mem_Icc.mpr (hr_pos t ⟨ht.1.le,
        ht.2⟩).le))
  have hdw_r : ∀ t ∈ Set.Ioc 0 T, derivWithin (fun y ↦ u y (α * t)) (Set.Icc 0 (r t)) (r t) = v t :=
    fun t ht ↦ (hhd_r t ht).derivWithin
      (uniqueDiffOn_Icc (hr_pos t ⟨ht.1.le, ht.2⟩) (r t)
        (right_mem_Icc.mpr (hr_pos t ⟨ht.1.le, ht.2⟩).le))
  refine ⟨hu_c, fun p hp ↦ (hc21 p.2 hp.1 p.1 hp.2).1.1.continuousWithinAt,
    fun p hp ↦ (hc21 p.2 hp.1 p.1 hp.2).1.2.continuousWithinAt,
    fun t ht x hx ↦ (hc21 t ht x hx).2, fun t ht x hx ↦ ?_,
    derivWithin_continuousOn_of_boundary_limits (u := fun y t ↦ u y (α * t))
      (uX := fun y t ↦ uX y (α * t)) hq hr_c hr_pos hv_c (fun t ht x hx ↦ (hc21 t ht x hx).1.1)
      hlim_0 hlim_r hdw_0 hdw_r (fun t ht x hx ↦ (hc21 t ht x hx).2.1.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc (hr_pos t ⟨ht.1.le, ht.2⟩) x (Ioo_subset_Icc_self hx))),
    hdw_0, hdw_r⟩
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · exact (hhd_0 t ht).differentiableWithinAt
  · rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
    · exact (hhd_r t ht).differentiableWithinAt
    · exact (hc21 t ht x ⟨hx_pos, hx_lt⟩).2.1.differentiableAt.differentiableWithinAt

/-- Full regularity and lateral boundary traces of `phaseLayerTemp`: joint continuity on
`ℝ × [0, T]`, initial trace `u₀` on `[0, r₀]`, interior `C^{2,1}` heat equation
`∂_t u = α ∂_{xx} u` on `{(x, t) | t ∈ (0, T], x ∈ (0, r(t))}`, spatial differentiability and
jointly continuous `derivWithin (u · t) [0, r(t)]` on `{(x, t) | t ∈ (0, T], x ∈ [0, r(t)]}`, and
lateral derivatives `-q(t)` at `x = 0` and `v(t)` at `x = r(t)`. -/
theorem phaseLayerTemp_boundary_traces {α T r₀ Lr Mv : ℝ} {u₀ q r v : ℝ → ℝ}
    (hα : 0 < α) (hT : 0 < T) (hr₀ : 0 < r₀)
    (hu₀ : ContinuousOn u₀ (Set.Icc 0 r₀)) (hbc : u₀ r₀ = 0)
    (hq : ContinuousOn q (Set.Icc 0 T))
    (hr_lip : ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T, |r t₁ - r t₂| ≤ Lr * |t₁ - t₂|)
    (hr_pos : ∀ t ∈ Set.Icc 0 T, 0 < r t)
    (hv_cont : ContinuousOn v (Set.Ioc 0 T)) (hv_bdd : ∀ τ ∈ Set.Icc 0 T, |v τ| ≤ Mv)
    (hvolt : ∀ t ∈ Set.Ioc 0 T, v t = 2 * phaseLayerTempX α T r₀ u₀ q r v (r t) t) :
    ContinuousOn (fun p : ℝ × ℝ ↦ phaseLayerTemp α T r₀ u₀ q r v p.1 p.2)
      (Set.univ ×ˢ Set.Icc 0 T) ∧
    (∀ x ∈ Set.Icc 0 r₀, phaseLayerTemp α T r₀ u₀ q r v x 0 = u₀ x) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ phaseLayerTempX α T r₀ u₀ q r v p.1 p.2)
      {p : ℝ × ℝ | p.2 ∈ Set.Ioc 0 T ∧ p.1 ∈ Set.Ioo 0 (r p.2)} ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ phaseLayerTempXX α T r₀ u₀ q r v p.1 p.2)
      {p : ℝ × ℝ | p.2 ∈ Set.Ioc 0 T ∧ p.1 ∈ Set.Ioo 0 (r p.2)} ∧
    (∀ t ∈ Set.Ioc 0 T, ∀ x ∈ Set.Ioo 0 (r t),
      HasDerivAt (fun y ↦ phaseLayerTemp α T r₀ u₀ q r v y t)
        (phaseLayerTempX α T r₀ u₀ q r v x t) x ∧
      HasDerivAt (fun y ↦ phaseLayerTempX α T r₀ u₀ q r v y t)
        (phaseLayerTempXX α T r₀ u₀ q r v x t) x ∧
      HasDerivAt (fun τ ↦ phaseLayerTemp α T r₀ u₀ q r v x τ)
        (α * phaseLayerTempXX α T r₀ u₀ q r v x t) t) ∧
    (∀ t ∈ Set.Ioc 0 T,
      DifferentiableOn ℝ (fun y ↦ phaseLayerTemp α T r₀ u₀ q r v y t) (Set.Icc 0 (r t))) ∧
    ContinuousOn
      (fun p : ℝ × ℝ ↦
        derivWithin (fun y ↦ phaseLayerTemp α T r₀ u₀ q r v y p.2) (Set.Icc 0 (r p.2)) p.1)
      {p : ℝ × ℝ | p.2 ∈ Set.Ioc 0 T ∧ p.1 ∈ Set.Icc 0 (r p.2)} ∧
    (∀ t ∈ Set.Ioc 0 T,
      derivWithin (fun y ↦ phaseLayerTemp α T r₀ u₀ q r v y t) (Set.Icc 0 (r t)) 0 = -q t) ∧
    (∀ t ∈ Set.Ioc 0 T,
      derivWithin (fun y ↦ phaseLayerTemp α T r₀ u₀ q r v y t) (Set.Icc 0 (r t)) (r t) = v t) := by
  obtain ⟨hT', hq', hr'_lip, hr'_pos, hv'_c, hv'_bdd, hvolt'⟩ :=
    rescale_layer_inputs hα hT hq hr_lip hr_pos hv_cont hv_bdd hvolt
  obtain ⟨hu'_c, hc21', hlim'⟩ :=
    unitLayer_core hT' hr₀ hu₀ hbc hq' hr'_lip hr'_pos hv'_c hv'_bdd hvolt'
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := timeScale_boundary_traces hα hq
    (continuousOn_of_lipschitz_Icc hr_lip) hr_pos hv_cont hu'_c hc21'
    (fun σ hσ ↦ ⟨(hlim' σ hσ).1, (hlim' σ hσ).2.2⟩)
  exact ⟨h1, fun x hx ↦ by
      dsimp only [phaseLayerTemp]; rw [mul_zero]; exact (stefanLayerTemp_zero hT'.le hbc).1 x hx,
    h2, h3, h4, h5, h6, h7, h8⟩

end PhaseLayerPotentials

end PaperLib.StefanProblem
