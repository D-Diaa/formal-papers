/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import PaperLib.Analysis.PDE.OnePhaseStefan.HeatKernelBounds
public import PaperLib.Analysis.PDE.OnePhaseStefan.InitialPotential

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import PaperLib.Analysis.PDE.OnePhaseStefan.SingleLayerPotential

/-!
# Off-Diagonal Stefan Volterra Forcing Regularity and Weakly Singular Integral Bounds

We establish kernel time-derivative estimates, weighted weakly singular fractional integral
bounds, a uniform-convergence `C^1` criterion via right difference quotients, and `C^1`
regularity of the off-diagonal initial, fixed-wall, and reflected single-layer Volterra forcing
terms appearing in the one-dimensional one-phase and two-phase classical Stefan problems.

## Main definitions

- `PaperLib.StefanProblem.causalHeatKernelXT`: time derivative `K_{xt}(z, σ)` of the causal
  heat-kernel spatial derivative `K_x(z, σ)`.

## Main results

- `PaperLib.StefanProblem.hasDerivAt_causalHeatKernelX_t`: time derivative `K_{xt}(z, σ)` of
  `causalHeatKernelX` for `σ > 0`.
- `PaperLib.StefanProblem.abs_causalHeatKernelXT_le_of_abs_le`: on-curve bound on `|K_{xt}(z, σ)|`
  when `|z| ≤ Λ σ`.
- `PaperLib.StefanProblem.integral_sub_rpow_three_quarters_le`: inner integral bound
  `∫_0^σ (u - ρ)^(-3/4) dρ ≤ 4 u^(-3/4) σ`.
- `PaperLib.StefanProblem.integral_inv_sqrt_mul_sub_rpow_le`: weighted beta-type integral bound
  `u^(3/4) ∫_0^u (√σ)⁻¹ (u - σ)^(-3/4) dσ ≤ 12 √u`.
- `PaperLib.StefanProblem.hasDerivAt_of_tendstoUniformlyOn_diffQuot`: `C^1` criterion from uniform
  convergence of right difference quotients on `[c, d]`.
- `PaperLib.StefanProblem.phase_volterra_forcing_c1`: `C^1` regularity of the off-diagonal initial,
  fixed-wall, and reflected moving-boundary Stefan Volterra forcing terms.

## References

- J. R. Cannon, *The One-Dimensional Heat Equation*, Encyclopedia of Mathematics and its
  Applications, Vol. 23, Addison-Wesley, Reading, MA, 1984.
- A. Friedman, *Partial Differential Equations of Parabolic Type*, Prentice-Hall, Englewood Cliffs,
  NJ, 1964.
- J. R. Cannon and M. Primicerio, *A two phase Stefan problem with flux boundary conditions*,
  Annali di Matematica Pura ed Applicata 88 (1971), 193–205.
- A. Fasano and M. Primicerio, *General free-boundary problems for the heat equation, I*,
  Journal of Mathematical Analysis and Applications 57 (1977), 694–723.
-/

public section

namespace PaperLib.StefanProblem

open Filter MeasureTheory Topology
open PaperLib.PDE

/-! ### 1. Kernel Time-Derivative Bounds and Weighted Weakly Singular Integrals -/

/-- Time derivative `K_{xt}(z, σ)` of the causal heat-kernel spatial derivative `K_x(z, σ)`. -/
noncomputable def causalHeatKernelXT (z σ : ℝ) : ℝ :=
  if 0 < σ then (z / (2 * σ)) * (3 / (2 * σ) - z ^ 2 / (4 * σ ^ 2)) * causalHeatKernel z σ else 0

/-- Explicit formula for `causalHeatKernelXT z σ` when `σ > 0`. -/
theorem causalHeatKernelXT_of_pos (z : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    causalHeatKernelXT z σ =
      (z / (2 * σ)) * (3 / (2 * σ) - z ^ 2 / (4 * σ ^ 2)) * causalHeatKernel z σ :=
  ite_eq_left_iff.mpr fun h ↦ (h hσ).elim

/-- Vanishing of `causalHeatKernelXT z σ` for nonpositive time `σ ≤ 0`. -/
theorem causalHeatKernelXT_of_nonpos (z : ℝ) {σ : ℝ} (hσ : σ ≤ 0) :
    causalHeatKernelXT z σ = 0 :=
  ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hσ h).elim

private theorem sqrt_four_eq : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Time derivative of the spatial heat-kernel derivative `r ↦ K_x(z, r)` at every `σ > 0`. -/
theorem hasDerivAt_causalHeatKernelX_t (z : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    HasDerivAt (fun r ↦ causalHeatKernelX z r)
      ((z / (2 * σ)) * (3 / (2 * σ) - z ^ 2 / (4 * σ ^ 2)) * causalHeatKernel z σ) σ := by
  have hev : (fun r ↦ causalHeatKernelX z r) =ᶠ[𝓝 σ]
      fun r ↦ -(z / (2 * r)) * causalHeatKernel z r := by
    filter_upwards [Ioi_mem_nhds hσ] with r hr; exact causalHeatKernelX_of_pos z hr
  have h1 : HasDerivAt (fun r : ℝ ↦ -(z / (2 * r))) (z / (2 * σ ^ 2)) σ := by
    have hinv : HasDerivAt (fun r : ℝ ↦ (2 * r)⁻¹) (-2 / (2 * σ) ^ 2) σ :=
      (by simpa using (hasDerivAt_id σ).const_mul (2 : ℝ) : HasDerivAt (fun r : ℝ ↦ 2 * r) 2 σ).inv
        (by positivity)
    refine ((hinv.const_mul (-z)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun r ↦ by ring)).congr_deriv ?_
    field_simp [hσ.ne']
  refine ((h1.mul (hasDerivAt_causalHeatKernel_t_pos z hσ)).congr_of_eventuallyEq
    hev).congr_deriv ?_
  rw [causalHeatKernelXX_of_pos z hσ]; field_simp [hσ.ne']; ring

/-- On-curve bound on `K_{xt}(z, σ)` whenever `|z| ≤ Λ * σ` (`σ > 0`, `Λ ≥ 0`). -/
theorem abs_causalHeatKernelXT_le_of_abs_le {z σ Λ : ℝ} (hσ : 0 < σ) (hΛ : 0 ≤ Λ)
    (hz : |z| ≤ Λ * σ) :
    |(z / (2 * σ)) * (3 / (2 * σ) - z ^ 2 / (4 * σ ^ 2)) * causalHeatKernel z σ| ≤
      (5 * Λ / (8 * Real.sqrt Real.pi)) * (σ * Real.sqrt σ)⁻¹ := by
  set w : ℝ := z ^ 2 / (4 * σ)
  have hw_nn : 0 ≤ w := by positivity
  have hexp_le : Real.exp (-w) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hw_exp_le : w * Real.exp (-w) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp w] : w ≤ Real.exp w)
      (Real.exp_pos (-w)).le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
  have hfactor : |(3 / 2 - w) * Real.exp (-w)| ≤ 5 / 2 := by
    rw [abs_mul, abs_of_pos (Real.exp_pos (-w))]
    have habs : |3 / 2 - w| ≤ 3 / 2 + w := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith [mul_le_mul_of_nonneg_right habs (Real.exp_pos (-w)).le]
  have heq : (z / (2 * σ)) * (3 / (2 * σ) - z ^ 2 / (4 * σ ^ 2)) * causalHeatKernel z σ =
      (z / (2 * σ)) * ((3 / 2 - w) * Real.exp (-w)) *
        ((2 * Real.sqrt Real.pi)⁻¹ * (σ * Real.sqrt σ)⁻¹) := by
    rw [causalHeatKernel_of_pos z hσ, Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity), sqrt_four_eq, show -z ^ 2 / (4 * σ) = -w by simp [w, neg_div]]
    have hsq := (Real.sqrt_pos.mpr hσ).ne'
    have hpi := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    dsimp only [w]; field_simp [hσ.ne', hsq, hpi]
  have hz_div : |z / (2 * σ)| ≤ Λ / 2 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * σ)]
    have h := div_le_div_of_nonneg_right hz (by positivity : (0 : ℝ) ≤ 2 * σ)
    rwa [mul_div_mul_right Λ 2 hσ.ne'] at h
  rw [heq, abs_mul, abs_mul,
    abs_of_nonneg (show 0 ≤ (2 * Real.sqrt Real.pi)⁻¹ * (σ * Real.sqrt σ)⁻¹ by positivity)]
  calc |z / (2 * σ)| * |(3 / 2 - w) * Real.exp (-w)| *
        ((2 * Real.sqrt Real.pi)⁻¹ * (σ * Real.sqrt σ)⁻¹)
      ≤ (Λ / 2) * (5 / 2) * ((2 * Real.sqrt Real.pi)⁻¹ * (σ * Real.sqrt σ)⁻¹) := by gcongr
    _ = (5 * Λ / (8 * Real.sqrt Real.pi)) * (σ * Real.sqrt σ)⁻¹ := by ring

private theorem intervalIntegrable_rpow_neg_three_quarters {a b : ℝ} :
    IntervalIntegrable (fun x : ℝ ↦ x ^ (-(3 / 4 : ℝ))) volume a b :=
  intervalIntegral.intervalIntegrable_rpow' (by norm_num : -(1 : ℝ) < -(3 / 4 : ℝ))

private theorem integral_rpow_neg_three_quarters {a b : ℝ} :
    ∫ x in a..b, x ^ (-(3 / 4 : ℝ)) = 4 * (b ^ (1 / 4 : ℝ) - a ^ (1 / 4 : ℝ)) := by
  rw [integral_rpow (Or.inl (by norm_num : -(1 : ℝ) < -(3 / 4 : ℝ)))]; norm_num; ring

/-- Interval integrability of `σ ↦ (√σ)⁻¹` on `[0, b]` for `b ≥ 0`. -/
theorem intervalIntegrable_inv_sqrt {b : ℝ} (hb : 0 ≤ b) :
    IntervalIntegrable (fun σ : ℝ ↦ (Real.sqrt σ)⁻¹) volume 0 b := by
  simpa only [sub_self, sub_zero, sub_sub_cancel] using
    ((intervalIntegrable_inv_sqrt_sub hb).comp_sub_left b).symm

/-- Evaluation `∫ σ in 0..b, (√σ)⁻¹ = 2 √b` for `b ≥ 0`. -/
theorem integral_inv_sqrt_zero {b : ℝ} (hb : 0 ≤ b) :
    ∫ σ in (0 : ℝ)..b, (Real.sqrt σ)⁻¹ = 2 * Real.sqrt b := by
  have h1 := integral_inv_sqrt_sub (a := (0 : ℝ)) (b := b) hb
  rw [sub_zero] at h1
  rw [← h1]
  simpa only [sub_self, sub_zero] using
    (intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ (Real.sqrt x)⁻¹) b
      (a := (0 : ℝ)) (b := b)).symm

/-- Inner weakly singular integral bound `∫_0^σ (u - ρ)^(-3/4) dρ ≤ 4 u^(-3/4) σ` for
`0 ≤ σ ≤ u` and `u > 0`. -/
theorem integral_sub_rpow_three_quarters_le {u σ : ℝ} (hu : 0 < u) (hσ0 : 0 ≤ σ) (hσu : σ ≤ u) :
    IntervalIntegrable (fun ρ : ℝ ↦ (u - ρ) ^ (-(3 / 4 : ℝ))) volume 0 σ ∧
      (∫ ρ in (0 : ℝ)..σ, (u - ρ) ^ (-(3 / 4 : ℝ))) ≤ 4 * u ^ (-(3 / 4 : ℝ)) * σ := by
  refine ⟨by simpa only [sub_self, sub_sub_cancel] using
    (intervalIntegrable_rpow_neg_three_quarters (a := u - σ) (b := u)).comp_sub_left u |>.symm, ?_⟩
  rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ (-(3 / 4 : ℝ))) u, sub_zero,
    integral_rpow_neg_three_quarters]
  set y : ℝ := (u - σ) / u
  have hy0 : 0 ≤ y := div_nonneg (by linarith) hu.le
  have hy_le : y ≤ y ^ (1 / 4 : ℝ) := by
    by_cases hyz : y = 0
    · simp [hyz]
    · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
        (lt_of_le_of_ne hy0 (Ne.symm hyz)) ((div_le_one hu).mpr (by linarith))
        (by norm_num : (1 / 4 : ℝ) ≤ 1)
  have hfac : (u - σ) ^ (1 / 4 : ℝ) = u ^ (1 / 4 : ℝ) * y ^ (1 / 4 : ℝ) := by
    rw [← Real.mul_rpow hu.le hy0]; congr 1; dsimp only [y]; field_simp [hu.ne']
  have h3 : 1 - y = σ / u := by dsimp only [y]; field_simp [hu.ne']; ring
  have h2 := mul_le_mul_of_nonneg_left (show 1 - y ^ (1 / 4 : ℝ) ≤ σ / u by linarith)
    (Real.rpow_nonneg hu.le (1 / 4 : ℝ))
  have hpow : u ^ (1 / 4 : ℝ) * (σ / u) = u ^ (-(3 / 4 : ℝ)) * σ := by
    rw [show u ^ (-(3 / 4 : ℝ)) = u ^ (1 / 4 : ℝ) * u ^ (-(1 : ℝ)) by
      rw [← Real.rpow_add hu]; norm_num, Real.rpow_neg_one]; ring
  linarith [hfac, h2, hpow]

/-- Weighted weakly singular integral bound
`u^(3/4) * ∫_0^u (√σ)⁻¹ * (u - σ)^(-3/4) dσ ≤ 12 √u` for `u > 0`. -/
theorem integral_inv_sqrt_mul_sub_rpow_le {u : ℝ} (hu : 0 < u) :
    IntervalIntegrable (fun σ : ℝ ↦ (Real.sqrt σ)⁻¹ * (u - σ) ^ (-(3 / 4 : ℝ))) volume 0 u ∧
      u ^ (3 / 4 : ℝ) *
        (∫ σ in (0 : ℝ)..u, (Real.sqrt σ)⁻¹ * (u - σ) ^ (-(3 / 4 : ℝ))) ≤
      12 * Real.sqrt u := by
  have hu2 : 0 < u / 2 := half_pos hu
  have hint1 : IntervalIntegrable (fun σ : ℝ ↦ (Real.sqrt σ)⁻¹ * (u - σ) ^ (-(3 / 4 : ℝ)))
      volume 0 (u / 2) := (intervalIntegrable_inv_sqrt hu2.le).mul_continuousOn (by
    rw [Set.uIcc_of_le hu2.le]
    exact fun σ hσ ↦ ((continuousAt_const.sub continuousAt_id).rpow continuousAt_const
      (Or.inl (by change u - σ ≠ 0; linarith [hσ.2]))).continuousWithinAt)
  have hrpow2 : IntervalIntegrable (fun σ : ℝ ↦ (u - σ) ^ (-(3 / 4 : ℝ))) volume (u / 2) u := by
    simpa only [sub_zero, show u - u / 2 = u / 2 by ring] using
      ((intervalIntegrable_rpow_neg_three_quarters (a := (0 : ℝ)) (b := u / 2)).comp_sub_left
        u).symm
  have hint2 : IntervalIntegrable (fun σ : ℝ ↦ (Real.sqrt σ)⁻¹ * (u - σ) ^ (-(3 / 4 : ℝ)))
      volume (u / 2) u := hrpow2.continuousOn_mul (by
    rw [Set.uIcc_of_le (by linarith)]
    exact fun σ hσ ↦ (Real.continuous_sqrt.continuousAt.inv₀
      (Real.sqrt_pos.mpr (by linarith [hσ.1])).ne').continuousWithinAt)
  refine ⟨hint1.trans hint2, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have h2pow : (2 : ℝ) ^ (3 / 4 : ℝ) ≤ 2 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (3 / 4 : ℝ) ≤ 1)
  have hpart1 : ∫ σ in (0 : ℝ)..(u / 2), (Real.sqrt σ)⁻¹ * (u - σ) ^ (-(3 / 4 : ℝ)) ≤
      4 * u ^ (-(3 / 4 : ℝ)) * Real.sqrt u := by
    have hle := intervalIntegral.integral_mono_on hu2.le hint1
      ((intervalIntegrable_inv_sqrt hu2.le).mul_const (2 * u ^ (-(3 / 4 : ℝ)))) fun σ hσ ↦ by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h1 : (u - σ) ^ (-(3 / 4 : ℝ)) ≤ (u / 2) ^ (-(3 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hu2 (by linarith [hσ.2]) (by norm_num)
        rw [div_eq_mul_inv u 2, Real.mul_rpow hu.le (by norm_num : (0 : ℝ) ≤ 2⁻¹),
          Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          inv_inv, mul_comm] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right h2pow (Real.rpow_nonneg hu.le _))
    rw [intervalIntegral.integral_mul_const, integral_inv_sqrt_zero hu2.le] at hle
    have hsq : Real.sqrt (u / 2) ≤ Real.sqrt u := Real.sqrt_le_sqrt (by linarith)
    calc _ ≤ 2 * Real.sqrt (u / 2) * (2 * u ^ (-(3 / 4 : ℝ))) := hle
      _ ≤ 2 * Real.sqrt u * (2 * u ^ (-(3 / 4 : ℝ))) := by gcongr
      _ = 4 * u ^ (-(3 / 4 : ℝ)) * Real.sqrt u := by ring
  have hpart2 : ∫ σ in (u / 2)..u, (Real.sqrt σ)⁻¹ * (u - σ) ^ (-(3 / 4 : ℝ)) ≤
      8 * (Real.sqrt u)⁻¹ * u ^ (1 / 4 : ℝ) := by
    have hsq2 : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    have hle := intervalIntegral.integral_mono_on (by linarith) hint2
      (hrpow2.const_mul (2 * (Real.sqrt u)⁻¹)) fun σ hσ ↦ by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by linarith [hσ.2]) _)
        have h1 := inv_anti₀ (Real.sqrt_pos.mpr hu2) (Real.sqrt_le_sqrt hσ.1)
        rw [Real.sqrt_div hu.le, inv_div, div_eq_mul_inv] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right hsq2 (by positivity))
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ (-(3 / 4 : ℝ))) u, sub_self,
      show u - u / 2 = u / 2 by ring, integral_rpow_neg_three_quarters] at hle
    simp only [Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0), sub_zero] at hle
    have hpow_le := Real.rpow_le_rpow hu2.le (by linarith : u / 2 ≤ u)
      (by norm_num : (0 : ℝ) ≤ 1 / 4)
    calc _ ≤ 2 * (Real.sqrt u)⁻¹ * (4 * (u / 2) ^ (1 / 4 : ℝ)) := hle
      _ ≤ 2 * (Real.sqrt u)⁻¹ * (4 * u ^ (1 / 4 : ℝ)) := by gcongr
      _ = 8 * (Real.sqrt u)⁻¹ * u ^ (1 / 4 : ℝ) := by ring
  have h1 : u ^ (3 / 4 : ℝ) * (4 * u ^ (-(3 / 4 : ℝ)) * Real.sqrt u) = 4 * Real.sqrt u := by
    have hm : u ^ (3 / 4 : ℝ) * u ^ (-(3 / 4 : ℝ)) = 1 := by rw [← Real.rpow_add hu]; norm_num
    linear_combination (4 * Real.sqrt u) * hm
  have h2 : u ^ (3 / 4 : ℝ) * (8 * (Real.sqrt u)⁻¹ * u ^ (1 / 4 : ℝ)) = 8 * Real.sqrt u := by
    have hm : u ^ (3 / 4 : ℝ) * u ^ (1 / 4 : ℝ) = u := by rw [← Real.rpow_add hu]; norm_num
    have hsq : u * (Real.sqrt u)⁻¹ = Real.sqrt u := by
      have hne := (Real.sqrt_pos.mpr hu).ne'; field_simp [hne]; exact (Real.sq_sqrt hu.le).symm
    calc u ^ (3 / 4 : ℝ) * (8 * (Real.sqrt u)⁻¹ * u ^ (1 / 4 : ℝ))
        = 8 * ((u ^ (3 / 4 : ℝ) * u ^ (1 / 4 : ℝ)) * (Real.sqrt u)⁻¹) := by ring
      _ = 8 * Real.sqrt u := by rw [hm, hsq]
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add hpart1 hpart2)
    (Real.rpow_nonneg hu.le (3 / 4 : ℝ))]

/-! ### 2. `C^1` Criterion via Uniform Convergence of Right Difference Quotients -/

/-- If `f` is continuous on `[c, d + h₀]` (`h₀ > 0`), `g` is continuous on `[c, d]`, and the right
difference quotients `(f (t + h) - f t) / h` converge uniformly to `g` on `[c, d]` as `h → 0+`,
then `f` has two-sided derivative `g t` at every `t ∈ (c, d)`. -/
theorem hasDerivAt_of_tendstoUniformlyOn_diffQuot {c d h₀ : ℝ} {f g : ℝ → ℝ}
    (hcd : c < d) (hh₀ : 0 < h₀)
    (hf : ContinuousOn f (Set.Icc c (d + h₀)))
    (hg : ContinuousOn g (Set.Icc c d))
    (htend : TendstoUniformlyOn (fun h t ↦ (f (t + h) - f t) / h) g (𝓝[>] 0) (Set.Icc c d)) :
    ∀ t ∈ Set.Ioo c d, HasDerivAt f (g t) t := by
  have hint_f : ∀ {a b : ℝ}, c ≤ a → a ≤ b → b ≤ d + h₀ → IntervalIntegrable f volume a b :=
    fun ha hab hb ↦ (hf.mono (by rw [Set.uIcc_of_le hab]; exact fun t ht ↦
      ⟨le_trans ha ht.1, le_trans ht.2 hb⟩)).intervalIntegrable
  have h_avg : ∀ x ∈ Set.Icc c d,
      Tendsto (fun h : ℝ ↦ h⁻¹ * ∫ t in x..(x + h), f t) (𝓝[>] 0) (𝓝 (f x)) := by
    intro x hx
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hδ_b⟩ := Metric.continuousWithinAt_iff.mp (hf x ⟨hx.1, by linarith [hx.2]⟩)
      (ε / 2) (half_pos hε)
    filter_upwards [Ioo_mem_nhdsGT (lt_min hh₀ hδ)] with h hh
    have hh_pos := hh.1
    have hfx_eq : f x = h⁻¹ * ∫ _ in x..(x + h), f x := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; field_simp [hh_pos.ne']; ring
    rw [Real.dist_eq, hfx_eq, ← mul_sub,
      ← intervalIntegral.integral_sub (hint_f hx.1 (by linarith)
        (by linarith [hx.2, lt_of_lt_of_le hh.2 (min_le_left _ _)])) intervalIntegrable_const,
      abs_mul, abs_of_pos (inv_pos.mpr hh_pos)]
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := x + h)
      (f := fun t ↦ f t - f x) (C := ε / 2) fun t ht ↦ by
        rw [Set.uIoc_of_le (by linarith)] at ht
        have hlt := hδ_b (x := t) ⟨by linarith [hx.1, ht.1],
          by linarith [hx.2, ht.2, lt_of_lt_of_le hh.2 (min_le_left _ _)]⟩
          (by rw [Real.dist_eq, abs_of_pos (by linarith [ht.1])]
              linarith [ht.2, lt_of_lt_of_le hh.2 (min_le_right _ _)])
        rw [Real.dist_eq] at hlt; simpa only [Real.norm_eq_abs] using hlt.le
    rw [Real.norm_eq_abs, show |x + h - x| = h by rw [add_sub_cancel_left, abs_of_pos hh_pos]]
      at hint_le
    calc h⁻¹ * |∫ t in x..(x + h), (f t - f x)| ≤ h⁻¹ * (ε / 2 * h) :=
          mul_le_mul_of_nonneg_left hint_le (inv_pos.mpr hh_pos).le
      _ = ε / 2 := by field_simp [hh_pos.ne']
      _ < ε := half_lt_self hε
  have hftc : ∀ x ∈ Set.Icc c d, f x = f c + ∫ t in c..x, g t := by
    intro x hx
    have h_lhs : Tendsto (fun h : ℝ ↦ ∫ t in c..x, (f (t + h) - f t) / h) (𝓝[>] 0)
        (𝓝 (∫ t in c..x, g t)) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      set L : ℝ := max (x - c) 1
      have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp htend (ε / (2 * L)) (by positivity),
        Ioo_mem_nhdsGT hh₀] with h hh hh0
      have hf_sh : ContinuousOn (fun t ↦ f (t + h)) (Set.uIcc c x) :=
        hf.comp (continuous_id.add continuous_const).continuousOn (by
          rw [Set.uIcc_of_le hx.1]
          exact fun t ht ↦ ⟨by dsimp only; linarith [ht.1, hh0.1],
            by dsimp only; linarith [ht.2, hx.2, hh0.2]⟩)
      have hq_int : IntervalIntegrable (fun t ↦ (f (t + h) - f t) / h) volume c x :=
        ((hf_sh.sub (hf.mono (by rw [Set.uIcc_of_le hx.1]; exact fun t ht ↦
          ⟨ht.1, by linarith [ht.2, hx.2]⟩))).div_const h).intervalIntegrable
      have hg_int : IntervalIntegrable g volume c x :=
        (hg.mono (by
          rw [Set.uIcc_of_le hx.1]
          exact fun t ht ↦ ⟨ht.1, le_trans ht.2 hx.2⟩)).intervalIntegrable
      rw [Real.dist_eq, ← intervalIntegral.integral_sub hq_int hg_int]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := x)
        (f := fun t ↦ (f (t + h) - f t) / h - g t) (C := ε / (2 * L)) fun t ht ↦ by
          rw [Set.uIoc_of_le hx.1] at ht
          have hlt := hh t ⟨ht.1.le, le_trans ht.2 hx.2⟩
          rw [Real.dist_eq, abs_sub_comm] at hlt; simpa only [Real.norm_eq_abs] using hlt.le
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx.1)] at hle
      calc |∫ t in c..x, ((f (t + h) - f t) / h - g t)| ≤ ε / (2 * L) * (x - c) := hle
        _ ≤ ε / (2 * L) * L := mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
        _ = ε / 2 := by field_simp [hL.ne']
        _ < ε := half_lt_self hε
    have h_eq : (fun h : ℝ ↦ ∫ t in c..x, (f (t + h) - f t) / h) =ᶠ[𝓝[>] 0]
        fun h : ℝ ↦ (h⁻¹ * ∫ t in x..(x + h), f t) - (h⁻¹ * ∫ t in c..(c + h), f t) := by
      filter_upwards [Ioo_mem_nhdsGT hh₀] with h hh
      have hf1 : IntervalIntegrable (fun t ↦ f (t + h)) volume c x := by
        simpa only [add_sub_cancel_right] using (hint_f (a := c + h) (b := x + h)
          (by linarith [hh.1]) (by linarith [hx.1]) (by linarith [hx.2, hh.2])).comp_add_right h
      have hf2 := hint_f le_rfl hx.1 (by linarith [hx.2])
      have hdiv : (∫ t in c..x, (f (t + h) - f t) / h) =
          h⁻¹ * ((∫ t in c..x, f (t + h)) - ∫ t in c..x, f t) := by
        simp_rw [div_eq_inv_mul]
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hf1 hf2]
      rw [hdiv, intervalIntegral.integral_comp_add_right]
      have hadj1 := intervalIntegral.integral_add_adjacent_intervals
        (hint_f (a := c) (b := c + h) le_rfl (by linarith [hh.1]) (by linarith [hh.2]))
        (hint_f (a := c + h) (b := x + h)
          (by linarith [hh.1]) (by linarith [hx.1]) (by linarith [hx.2, hh.2]))
      have hadj2 := intervalIntegral.integral_add_adjacent_intervals
        hf2 (hint_f (a := x) (b := x + h) hx.1 (by linarith [hh.1]) (by linarith [hx.2, hh.2]))
      have hdiff : (∫ t in (c + h)..(x + h), f t) - (∫ t in c..x, f t) =
          (∫ t in x..(x + h), f t) - (∫ t in c..(c + h), f t) := by linarith
      rw [hdiff]; ring
    linarith [tendsto_nhds_unique (h_lhs.congr' h_eq) ((h_avg x hx).sub (h_avg c ⟨le_rfl, hcd.le⟩))]
  intro t ht
  have hev : f =ᶠ[𝓝 t] fun x ↦ f c + ∫ τ in c..x, g τ := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx; exact hftc x ⟨hx.1.le, hx.2.le⟩
  have hg_int : IntervalIntegrable g volume c t := (hg.mono (by
    rw [Set.uIcc_of_le ht.1.le]; exact fun y hy ↦ ⟨hy.1, le_trans hy.2 ht.2.le⟩)).intervalIntegrable
  have hg_sm : StronglyMeasurableAtFilter g (𝓝 t) volume :=
    (hg.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
  exact ((intervalIntegral.integral_hasDerivAt_right hg_int hg_sm
    (hg.continuousAt (Icc_mem_nhds ht.1 ht.2))).const_add (f c)).congr_of_eventuallyEq hev

/-! ### 3. Off-Diagonal Kernel Smoothness and Volterra Forcing Regularity -/

private theorem pow_mul_exp_neg_le_factorial {u : ℝ} (hu : 0 ≤ u) (k : ℕ) :
    u ^ k * Real.exp (-u) ≤ (k.factorial : ℝ) := by
  have h2 : u ^ k ≤ (k.factorial : ℝ) * Real.exp u := by
    rw [mul_comm]
    exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp
      (Real.pow_div_factorial_le_exp u hu k)
  calc u ^ k * Real.exp (-u) ≤ (k.factorial : ℝ) * Real.exp u * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-u)).le
    _ = (k.factorial : ℝ) := by
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

private theorem inv_sqrt_four_pi_mul_eq {z σ : ℝ} (hz : z ≠ 0) (hσ : 0 < σ) :
    (Real.sqrt (4 * Real.pi * σ))⁻¹ =
      Real.sqrt (z ^ 2 / (4 * σ)) / (Real.sqrt Real.pi * |z|) := by
  have hz_pos : 0 < |z| := abs_pos.mpr hz
  rw [Real.sqrt_div (sq_nonneg z), Real.sqrt_sq_eq_abs,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), Real.sqrt_mul (by positivity),
    Real.sqrt_mul (by positivity), sqrt_four_eq]
  have hpi := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hs := (Real.sqrt_pos.mpr hσ).ne'
  field_simp [hz_pos.ne', hpi, hs]

/-- Chain rule for `r ↦ K_x(g r, σ r)` whenever `σ t > 0`. -/
theorem hasDerivAt_causalHeatKernelX_comp_pos {g σ : ℝ → ℝ} {g' σ' t : ℝ}
    (hg : HasDerivAt g g' t) (hσ : HasDerivAt σ σ' t) (hσ_pos : 0 < σ t) :
    HasDerivAt (fun r ↦ causalHeatKernelX (g r) (σ r))
      (causalHeatKernelXX (g t) (σ t) * g' + causalHeatKernelXT (g t) (σ t) * σ') t := by
  have hev : (fun r ↦ causalHeatKernelX (g r) (σ r)) =ᶠ[𝓝 t]
      fun r ↦ -(g r / (2 * σ r)) *
        ((Real.sqrt (4 * Real.pi * σ r))⁻¹ * Real.exp (-(g r) ^ 2 / (4 * σ r))) := by
    filter_upwards [hσ.continuousAt.eventually (Ioi_mem_nhds hσ_pos)] with r hr
    rw [causalHeatKernelX_of_pos _ hr, causalHeatKernel_of_pos _ hr]
  have h4πσ_pos : 0 < 4 * Real.pi * σ t := by positivity
  have hf1 := (hg.div (hσ.const_mul 2) (by positivity)).neg
  have hf2 := ((hσ.const_mul (4 * Real.pi)).sqrt h4πσ_pos.ne').inv
    (Real.sqrt_pos.mpr h4πσ_pos).ne'
  have hf3 := (((hg.pow 2).neg).div (hσ.const_mul 4) (by positivity)).exp
  refine ((hf1.mul (hf2.mul hf3)).congr_of_eventuallyEq hev).congr_deriv ?_
  simp only [Pi.mul_apply, Pi.div_apply, Pi.neg_apply, Pi.pow_apply, Pi.inv_apply,
    Nat.reduceSub, pow_one]
  rw [causalHeatKernelXX_of_pos _ hσ_pos, causalHeatKernelXT_of_pos _ hσ_pos,
    causalHeatKernel_of_pos _ hσ_pos, Real.sq_sqrt h4πσ_pos.le]
  have hsq_ne := (Real.sqrt_pos.mpr h4πσ_pos).ne'
  field_simp [hσ_pos.ne', hsq_ne, Real.pi_pos.ne']; ring

private theorem abs_causalHeatKernelXT_eq_u {z σ : ℝ} (hz : z ≠ 0) (hσ : 0 < σ) :
    |causalHeatKernelXT z σ| =
      (2 / (Real.sqrt Real.pi * |z| ^ 4)) *
        (Real.sqrt (z ^ 2 / (4 * σ)) * (z ^ 2 / (4 * σ)) *
          |6 * (z ^ 2 / (4 * σ)) - 4 * (z ^ 2 / (4 * σ)) ^ 2| *
          Real.exp (-(z ^ 2 / (4 * σ)))) := by
  rw [causalHeatKernelXT_of_pos z hσ, causalHeatKernel_of_pos z hσ, inv_sqrt_four_pi_mul_eq hz hσ]
  set u : ℝ := z ^ 2 / (4 * σ)
  have hu_pos : 0 < u := by positivity
  have hz_pos : 0 < |z| := abs_pos.mpr hz
  rw [show -z ^ 2 / (4 * σ) = -u by simp [u, neg_div],
    show z / (2 * σ) = 2 * u / z by dsimp only [u]; field_simp [hσ.ne', hz]; ring,
    show 3 / (2 * σ) - z ^ 2 / (4 * σ ^ 2) = (6 * u - 4 * u ^ 2) / z ^ 2 by
      dsimp only [u]; field_simp [hσ.ne', hz]; ring]
  simp only [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2),
    abs_of_pos hu_pos, abs_of_pos (Real.sqrt_pos.mpr hu_pos),
    abs_of_pos (Real.sqrt_pos.mpr Real.pi_pos), abs_of_pos (Real.exp_pos (-u)), abs_sq, abs_abs]
  have hpi := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [← sq_abs z]; field_simp [hz_pos.ne', hpi]

private theorem abs_causalHeatKernelXT_offDiag_le {δ₀ z : ℝ} (hδ₀ : 0 < δ₀) (hz : δ₀ ≤ |z|)
    (σ : ℝ) : |causalHeatKernelXT z σ| ≤ 336 / (Real.sqrt Real.pi * δ₀ ^ 4) := by
  by_cases hσ : 0 < σ
  · rw [abs_causalHeatKernelXT_eq_u (abs_pos.mp (lt_of_lt_of_le hδ₀ hz)) hσ]
    set u : ℝ := z ^ 2 / (4 * σ)
    have hu : 0 ≤ u := by positivity
    have hpoly : Real.sqrt u * u * |6 * u - 4 * u ^ 2| * Real.exp (-u) ≤ 168 := by
      have habs : |6 * u - 4 * u ^ 2| ≤ 6 * u + 4 * u ^ 2 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
      have hsq : Real.sqrt u ≤ 1 + u := (Real.sqrt_le_left (by linarith)).mpr (by nlinarith)
      have hmul : Real.sqrt u * u * |6 * u - 4 * u ^ 2| ≤ (1 + u) * u * (6 * u + 4 * u ^ 2) := by
        gcongr
      have h2 := pow_mul_exp_neg_le_factorial hu 2
      have h3 := pow_mul_exp_neg_le_factorial hu 3
      have h4 := pow_mul_exp_neg_le_factorial hu 4
      norm_num [Nat.factorial] at h2 h3 h4
      linarith [mul_le_mul_of_nonneg_right hmul (Real.exp_pos (-u)).le]
    have hden : Real.sqrt Real.pi * δ₀ ^ 4 ≤ Real.sqrt Real.pi * |z| ^ 4 := by gcongr
    calc _ ≤ (2 / (Real.sqrt Real.pi * δ₀ ^ 4)) * 168 := by gcongr
      _ = 336 / (Real.sqrt Real.pi * δ₀ ^ 4) := by ring
  · rw [causalHeatKernelXT_of_nonpos z (not_lt.mp hσ), abs_zero]; positivity

private theorem abs_causalHeatKernelXT_le_mul_sigma_offDiag {δ₀ z σ : ℝ} (hδ₀ : 0 < δ₀)
    (hz : δ₀ ≤ |z|) (hσ : 0 < σ) :
    |causalHeatKernelXT z σ| ≤ (6048 / (Real.sqrt Real.pi * δ₀ ^ 6)) * σ := by
  have hz_ne : z ≠ 0 := abs_pos.mp (lt_of_lt_of_le hδ₀ hz)
  rw [abs_causalHeatKernelXT_eq_u hz_ne hσ]
  set u : ℝ := z ^ 2 / (4 * σ)
  have hu : 0 ≤ u := by positivity
  have hu_eq : 4 * σ * u / |z| ^ 2 = 1 := by rw [sq_abs]; dsimp only [u]; field_simp [hσ.ne', hz_ne]
  have hpoly : Real.sqrt u * u ^ 2 * |6 * u - 4 * u ^ 2| * Real.exp (-u) ≤ 756 := by
    have habs : |6 * u - 4 * u ^ 2| ≤ 6 * u + 4 * u ^ 2 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have hsq : Real.sqrt u ≤ 1 + u := (Real.sqrt_le_left (by linarith)).mpr (by nlinarith)
    have hmul : Real.sqrt u * u ^ 2 * |6 * u - 4 * u ^ 2| ≤
        (1 + u) * u ^ 2 * (6 * u + 4 * u ^ 2) := by gcongr
    have h3 := pow_mul_exp_neg_le_factorial hu 3
    have h4 := pow_mul_exp_neg_le_factorial hu 4
    have h5 := pow_mul_exp_neg_le_factorial hu 5
    norm_num [Nat.factorial] at h3 h4 h5
    linarith [mul_le_mul_of_nonneg_right hmul (Real.exp_pos (-u)).le]
  have hrew : (2 / (Real.sqrt Real.pi * |z| ^ 4)) *
      (Real.sqrt u * u * |6 * u - 4 * u ^ 2| * Real.exp (-u)) =
      (8 * σ / (Real.sqrt Real.pi * |z| ^ 6)) *
        (Real.sqrt u * u ^ 2 * |6 * u - 4 * u ^ 2| * Real.exp (-u)) := by
    calc _ = (2 / (Real.sqrt Real.pi * |z| ^ 4)) * (4 * σ * u / |z| ^ 2) *
          (Real.sqrt u * u * |6 * u - 4 * u ^ 2| * Real.exp (-u)) := by rw [hu_eq, mul_one]
      _ = _ := by ring
  rw [hrew]
  have hden : Real.sqrt Real.pi * δ₀ ^ 6 ≤ Real.sqrt Real.pi * |z| ^ 6 := by gcongr
  calc _ ≤ (8 * σ / (Real.sqrt Real.pi * δ₀ ^ 6)) * 756 := by gcongr
    _ = (6048 / (Real.sqrt Real.pi * δ₀ ^ 6)) * σ := by ring

private theorem abs_causalHeatKernelX_le_mul_sq_offDiag {δ₀ z σ : ℝ} (hδ₀ : 0 < δ₀)
    (hz : δ₀ ≤ |z|) (hσ : 0 < σ) :
    |causalHeatKernelX z σ| ≤ (960 / (Real.sqrt Real.pi * δ₀ ^ 6)) * σ ^ 2 := by
  have hz_pos : 0 < |z| := lt_of_lt_of_le hδ₀ hz
  have hz_ne : z ≠ 0 := abs_pos.mp hz_pos
  rw [causalHeatKernelX_of_pos z hσ, causalHeatKernel_of_pos z hσ, inv_sqrt_four_pi_mul_eq hz_ne hσ]
  set u : ℝ := z ^ 2 / (4 * σ)
  have hu_pos : 0 < u := by positivity
  have hid : |-(z / (2 * σ)) * (Real.sqrt u / (Real.sqrt Real.pi * |z|) *
      Real.exp (-z ^ 2 / (4 * σ)))| =
      (32 * σ ^ 2 / (Real.sqrt Real.pi * |z| ^ 6)) * (Real.sqrt u * u ^ 3 * Real.exp (-u)) := by
    have hd : 0 < Real.sqrt u / (Real.sqrt Real.pi * |z|) :=
      div_pos (Real.sqrt_pos.mpr hu_pos) (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) hz_pos)
    rw [show -z ^ 2 / (4 * σ) = -u by simp [u, neg_div], abs_mul, abs_neg, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * σ), abs_mul, abs_of_pos hd,
      abs_of_pos (Real.exp_pos (-u))]
    have hpi := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hu_eq : 4 * σ * u = |z| ^ 2 := by rw [sq_abs]; dsimp only [u]; field_simp [hσ.ne']
    have hu3 : (4 * σ * u) ^ 3 = (|z| ^ 2) ^ 3 := congrArg (· ^ 3) hu_eq
    field_simp [hz_pos.ne', hpi, hσ.ne']; nlinarith [hu3]
  rw [hid]
  have hpoly : Real.sqrt u * u ^ 3 * Real.exp (-u) ≤ 30 := by
    have hsq : Real.sqrt u ≤ 1 + u := (Real.sqrt_le_left (by linarith)).mpr (by nlinarith)
    have h3 := pow_mul_exp_neg_le_factorial hu_pos.le 3
    have h4 := pow_mul_exp_neg_le_factorial hu_pos.le 4
    norm_num [Nat.factorial] at h3 h4
    linarith [show Real.sqrt u * u ^ 3 * Real.exp (-u) ≤ (1 + u) * u ^ 3 * Real.exp (-u) by gcongr]
  have hden : Real.sqrt Real.pi * δ₀ ^ 6 ≤ Real.sqrt Real.pi * |z| ^ 6 := by gcongr
  calc _ ≤ (32 * σ ^ 2 / (Real.sqrt Real.pi * δ₀ ^ 6)) * 30 := by gcongr
    _ = (960 / (Real.sqrt Real.pi * δ₀ ^ 6)) * σ ^ 2 := by ring

/-- Joint continuity of `(z, σ) ↦ K_{xt}(z, σ)` at any point with `σ₀ > 0`. -/
theorem continuousAt_causalHeatKernelXT_pos (z₀ : ℝ) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) :
    ContinuousAt (fun p : ℝ × ℝ ↦ causalHeatKernelXT p.1 p.2) (z₀, σ₀) := by
  have hev : (fun p : ℝ × ℝ ↦ causalHeatKernelXT p.1 p.2) =ᶠ[𝓝 (z₀, σ₀)]
      fun p : ℝ × ℝ ↦ (p.1 / (2 * p.2)) * (3 / (2 * p.2) - p.1 ^ 2 / (4 * p.2 ^ 2)) *
        causalHeatKernel p.1 p.2 := by
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hσ₀] with p hp
    exact causalHeatKernelXT_of_pos p.1 hp
  have h2ne : 2 * σ₀ ≠ 0 := mul_ne_zero two_ne_zero hσ₀.ne'
  have h4ne : 4 * σ₀ ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hσ₀.ne')
  have h1 : ContinuousAt (fun p : ℝ × ℝ ↦ p.1 / (2 * p.2)) (z₀, σ₀) :=
    continuousAt_fst.div (continuousAt_const.mul continuousAt_snd) h2ne
  have h2 : ContinuousAt (fun p : ℝ × ℝ ↦ 3 / (2 * p.2) - p.1 ^ 2 / (4 * p.2 ^ 2)) (z₀, σ₀) :=
    (continuousAt_const.div (continuousAt_const.mul continuousAt_snd) h2ne).sub
      ((continuousAt_fst.pow 2).div (continuousAt_const.mul (continuousAt_snd.pow 2)) h4ne)
  exact ((h1.mul h2).mul (continuousAt_causalHeatKernel_of_pos z₀ hσ₀).1).congr hev.symm

private theorem continuousAt_causalHeatKernelXT_offDiag {z₀ : ℝ} (hz₀ : z₀ ≠ 0) (σ₀ : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ ↦ causalHeatKernelXT p.1 p.2) (z₀, σ₀) := by
  rcases lt_trichotomy σ₀ 0 with hneg | rfl | hpos
  · rw [ContinuousAt, causalHeatKernelXT_of_nonpos z₀ hneg.le]
    exact tendsto_const_nhds.congr' (by
      filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hneg] with p hp
      exact (causalHeatKernelXT_of_nonpos p.1 hp.le).symm)
  · rw [ContinuousAt, causalHeatKernelXT_of_nonpos z₀ le_rfl]
    set δ₀ : ℝ := |z₀| / 2
    have hδ₀ : 0 < δ₀ := half_pos (abs_pos.mpr hz₀)
    have hc : ContinuousAt (fun p : ℝ × ℝ ↦ (6048 / (Real.sqrt Real.pi * δ₀ ^ 6)) * |p.2|)
        (z₀, (0 : ℝ)) := continuousAt_const.mul (continuous_abs.comp continuous_snd).continuousAt
    refine squeeze_zero_norm' ?_ (by simpa only [abs_zero, mul_zero] using hc.tendsto)
    filter_upwards [(isOpen_lt continuous_const (continuous_abs.comp continuous_fst)).mem_nhds
      (half_lt_self (abs_pos.mpr hz₀))] with p hp
    rw [Real.norm_eq_abs]
    by_cases hp2 : 0 < p.2
    · rw [abs_of_pos hp2]; exact abs_causalHeatKernelXT_le_mul_sigma_offDiag hδ₀ hp.le hp2
    · rw [causalHeatKernelXT_of_nonpos p.1 (not_lt.mp hp2), abs_zero]; positivity
  · exact continuousAt_causalHeatKernelXT_pos z₀ hpos

private theorem hasDerivAt_causalHeatKernelX_comp_offDiag {g : ℝ → ℝ} {g' α t τ : ℝ}
    (hα : 0 < α) (hg : HasDerivAt g g' t) (hgt : g t ≠ 0) :
    HasDerivAt (fun r ↦ causalHeatKernelX (g r) (α * (r - τ)))
      (causalHeatKernelXX (g t) (α * (t - τ)) * g' +
        causalHeatKernelXT (g t) (α * (t - τ)) * α) t := by
  rcases lt_trichotomy t τ with hlt | rfl | hgt_τ
  · have hnp : α * (t - τ) ≤ 0 := by nlinarith
    rw [causalHeatKernelXX_of_nonpos _ hnp, causalHeatKernelXT_of_nonpos _ hnp,
      zero_mul, zero_mul, add_zero]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (by
      filter_upwards [Iio_mem_nhds hlt] with r (hr : r < τ)
      exact causalHeatKernelX_of_nonpos (g r) (by nlinarith))
  · rw [sub_self, mul_zero, causalHeatKernelXX_of_nonpos _ le_rfl,
      causalHeatKernelXT_of_nonpos _ le_rfl, zero_mul, zero_mul, add_zero,
      hasDerivAt_iff_tendsto_slope]
    set δ₀ : ℝ := |g t| / 2
    have hδ₀ : 0 < δ₀ := half_pos (abs_pos.mpr hgt)
    have hc : ContinuousAt
        (fun r : ℝ ↦ (960 / (Real.sqrt Real.pi * δ₀ ^ 6)) * α ^ 2 * |r - t|) t :=
      continuousAt_const.mul
        (continuous_abs.comp (continuous_id.sub continuous_const)).continuousAt
    refine squeeze_zero_norm' ?_
      (by simpa only [sub_self, abs_zero, mul_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [nhdsWithin_le_nhds (hg.continuousAt.abs.eventually
      (Ioi_mem_nhds (half_lt_self (abs_pos.mpr hgt))))] with r hr
    rw [slope_def_field, sub_self, mul_zero, causalHeatKernelX_of_nonpos _ le_rfl, sub_zero,
      Real.norm_eq_abs, abs_div]
    by_cases hrt : t < r
    · have hle := abs_causalHeatKernelX_le_mul_sq_offDiag hδ₀ hr.le (by nlinarith : 0 < α * (r - t))
      have hne := (abs_pos.mpr (sub_pos.mpr hrt).ne').ne'
      calc |causalHeatKernelX (g r) (α * (r - t))| / |r - t|
          ≤ ((960 / (Real.sqrt Real.pi * δ₀ ^ 6)) * (α * (r - t)) ^ 2) / |r - t| :=
            div_le_div_of_nonneg_right hle (abs_nonneg _)
        _ = (960 / (Real.sqrt Real.pi * δ₀ ^ 6)) * α ^ 2 * |r - t| := by
            rw [mul_pow, ← sq_abs (r - t)]; field_simp [hne]
    · rw [causalHeatKernelX_of_nonpos _ (by nlinarith), abs_zero, zero_div]; positivity
  · exact hasDerivAt_causalHeatKernelX_comp_pos hg
      (by simpa only [mul_one] using ((hasDerivAt_id' t).sub_const τ).const_mul α) (by nlinarith)

private theorem initPotentialX_comp_c1 {a₀ b₀ α s₀ : ℝ} {u₀ s s' : ℝ → ℝ}
    (ha₀ : 0 < a₀) (hα : 0 < α) (hs₀ : 0 < s₀)
    (hu₀_cont : ContinuousOn u₀ (Set.Icc 0 s₀)) (hu₀_bc : u₀ s₀ = 0)
    (hs_cont : ContinuousOn s (Set.Icc a₀ b₀)) (hs'_cont : ContinuousOn s' (Set.Icc a₀ b₀))
    (hs_deriv : ∀ t ∈ Set.Ioo a₀ b₀, HasDerivAt s (s' t) t) :
    ∃ f' : ℝ → ℝ, ContinuousOn f' (Set.Icc a₀ b₀) ∧
      ∀ t ∈ Set.Ioo a₀ b₀, HasDerivAt (fun r ↦ initPotentialX s₀ u₀ (s r) (α * r)) (f' t) t := by
  obtain ⟨M₀, _, hM₀⟩ := exists_abs_evenSupportExt_le hs₀.le hu₀_cont
  have hge_cont := continuous_evenSupportExt hs₀.le hu₀_cont hu₀_bc
  obtain ⟨Ms, hMs⟩ := isCompact_Icc.exists_bound_of_continuousOn hs_cont
  obtain ⟨Ms', hMs'⟩ := isCompact_Icc.exists_bound_of_continuousOn hs'_cont
  set σ₀ : ℝ := α * a₀
  have hσ₀ : 0 < σ₀ := by positivity
  set R : ℝ := max Ms 0 + s₀
  set Λ : ℝ := R / σ₀
  have hΛ_nn : 0 ≤ Λ := by positivity
  set Bxx : ℝ := 1 / (2 * Real.sqrt Real.pi * σ₀ * Real.sqrt σ₀)
  set Bxt : ℝ := (5 * Λ / (8 * Real.sqrt Real.pi)) * (σ₀ * Real.sqrt σ₀)⁻¹
  set C : ℝ := (Bxx * max Ms' 0 + Bxt * α) * M₀
  let F : ℝ → ℝ → ℝ := fun r z ↦ causalHeatKernelX (s r - z) (α * r) * evenSupportExt s₀ u₀ z
  let F' : ℝ → ℝ → ℝ := fun r z ↦
    (causalHeatKernelXX (s r - z) (α * r) * s' r +
      causalHeatKernelXT (s r - z) (α * r) * α) * evenSupportExt s₀ u₀ z
  have hbound : ∀ r ∈ Set.Icc a₀ b₀, ∀ z ∈ Set.uIoc (-s₀) s₀, ‖F' r z‖ ≤ C := by
    intro r hr z hz
    rw [Set.uIoc_of_le (by linarith : -s₀ ≤ s₀)] at hz
    have hαr : σ₀ ≤ α * r := mul_le_mul_of_nonneg_left hr.1 hα.le
    have hαr_pos : 0 < α * r := lt_of_lt_of_le hσ₀ hαr
    have hs_le : |s r| ≤ max Ms 0 :=
      (show |s r| ≤ Ms by simpa only [Real.norm_eq_abs] using hMs r hr).trans (le_max_left _ _)
    have hs'_le : |s' r| ≤ max Ms' 0 :=
      (show |s' r| ≤ Ms' by simpa only [Real.norm_eq_abs] using hMs' r hr).trans (le_max_left _ _)
    have hz_abs : |z| ≤ s₀ := abs_le.mpr ⟨hz.1.le, hz.2⟩
    have hsz : |s r - z| ≤ Λ * (α * r) := by
      have h1 : |s r - z| ≤ R := by linarith [abs_sub (s r) z]
      exact (by rwa [show Λ * σ₀ = R by dsimp only [Λ]; field_simp [hσ₀.ne']] :
        |s r - z| ≤ Λ * σ₀).trans (mul_le_mul_of_nonneg_left hαr hΛ_nn)
    have hden : σ₀ * Real.sqrt σ₀ ≤ (α * r) * Real.sqrt (α * r) :=
      mul_le_mul hαr (Real.sqrt_le_sqrt hαr) (by positivity) (by positivity)
    have hxx : |causalHeatKernelXX (s r - z) (α * r)| ≤ Bxx :=
      (abs_causalHeatKernelXX_le (s r - z) hαr_pos).trans
        (div_le_div_of_nonneg_left zero_le_one (by positivity)
          (by nlinarith [Real.sqrt_pos.mpr Real.pi_pos, hden]))
    have hxt : |causalHeatKernelXT (s r - z) (α * r)| ≤ Bxt := by
      rw [causalHeatKernelXT_of_pos _ hαr_pos]
      exact (abs_causalHeatKernelXT_le_of_abs_le hαr_pos hΛ_nn hsz).trans
        (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hden) (by positivity))
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul ?_ (hM₀ z) (abs_nonneg _) (by positivity)
    calc |causalHeatKernelXX (s r - z) (α * r) * s' r + causalHeatKernelXT (s r - z) (α * r) * α|
        ≤ |causalHeatKernelXX (s r - z) (α * r)| * |s' r| +
            |causalHeatKernelXT (s r - z) (α * r)| * α := by
          simpa only [abs_mul, abs_of_pos hα] using abs_add_le
            (causalHeatKernelXX (s r - z) (α * r) * s' r)
            (causalHeatKernelXT (s r - z) (α * r) * α)
      _ ≤ Bxx * max Ms' 0 + Bxt * α := by gcongr
  have hF'_meas : ∀ r ∈ Set.Icc a₀ b₀,
      AEStronglyMeasurable (F' r) (volume.restrict (Set.uIoc (-s₀) s₀)) := fun r hr ↦ by
    have hαr_pos : 0 < α * r := lt_of_lt_of_le hσ₀ (mul_le_mul_of_nonneg_left hr.1 hα.le)
    have hc1 : Continuous (fun z : ℝ ↦ causalHeatKernelXX (s r - z) (α * r)) :=
      continuous_iff_continuousAt.mpr fun z ↦
        (continuousAt_causalHeatKernel_of_pos (s r - z) hαr_pos).2.2.comp_of_eq
          ((continuous_const.sub continuous_id).prodMk continuous_const).continuousAt rfl
    have hc2 : Continuous (fun z : ℝ ↦ causalHeatKernelXT (s r - z) (α * r)) :=
      continuous_iff_continuousAt.mpr fun z ↦
        (continuousAt_causalHeatKernelXT_pos (s r - z) hαr_pos).comp_of_eq
          ((continuous_const.sub continuous_id).prodMk continuous_const).continuousAt rfl
    exact (((hc1.mul continuous_const).add (hc2.mul continuous_const)).mul
      hge_cont).aestronglyMeasurable
  refine ⟨fun r ↦ ∫ z in (-s₀)..s₀, F' r z, ?_, ?_⟩
  · intro t ht
    refine intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _ ↦ C)
      (by filter_upwards [self_mem_nhdsWithin] with r hr; exact hF'_meas r hr)
      (by filter_upwards [self_mem_nhdsWithin] with r hr; exact ae_of_all _ (hbound r hr))
      intervalIntegrable_const (ae_of_all _ fun z _ ↦ ?_)
    have hαt_pos : 0 < α * t := lt_of_lt_of_le hσ₀ (mul_le_mul_of_nonneg_left ht.1 hα.le)
    have hpair : ContinuousWithinAt (fun r : ℝ ↦ (s r - z, α * r)) (Set.Icc a₀ b₀) t :=
      ((hs_cont t ht).sub continuousWithinAt_const).prodMk
        (continuousWithinAt_const.mul continuousWithinAt_id)
    exact ((((continuousAt_causalHeatKernel_of_pos (s t - z)
        hαt_pos).2.2.tendsto.comp hpair.tendsto).mul
        (hs'_cont t ht)).add
      (((continuousAt_causalHeatKernelXT_pos (s t - z) hαt_pos).tendsto.comp hpair.tendsto).mul
        continuousWithinAt_const)).mul continuousWithinAt_const
  · intro t ht
    have hmem : Set.Ioo a₀ b₀ ∈ 𝓝 t := Ioo_mem_nhds ht.1 ht.2
    rw [show (fun r ↦ initPotentialX s₀ u₀ (s r) (α * r)) = fun r ↦ ∫ z in (-s₀)..s₀, F r z from
      funext fun r ↦ initPotentialX_def s₀ u₀ (s r) (α * r)]
    have hcF : ∀ r ∈ Set.Ioo a₀ b₀, Continuous (F r) := fun r hr ↦
      (continuous_iff_continuousAt.mpr fun z ↦
        (continuousAt_causalHeatKernel_of_pos (s r - z)
          (lt_of_lt_of_le hσ₀ (mul_le_mul_of_nonneg_left hr.1.le hα.le))).2.1.comp_of_eq
            ((continuous_const.sub continuous_id).prodMk continuous_const).continuousAt rfl).mul
        hge_cont
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := F') (bound := fun _ ↦ C) hmem
      (by filter_upwards [hmem] with r hr; exact (hcF r hr).aestronglyMeasurable)
      ((hcF t ht).intervalIntegrable (-s₀) s₀) (hF'_meas t ⟨ht.1.le, ht.2.le⟩)
      (ae_of_all _ fun z hz r hr ↦ hbound r ⟨hr.1.le, hr.2.le⟩ z hz)
      intervalIntegrable_const (ae_of_all _ fun z _ r hr ↦ ?_)).2
    have hαr_pos : 0 < α * r := lt_of_lt_of_le hσ₀ (mul_le_mul_of_nonneg_left hr.1.le hα.le)
    exact (hasDerivAt_causalHeatKernelX_comp_pos ((hs_deriv r hr).sub_const z)
      (by simpa only [mul_one] using (hasDerivAt_id' r).const_mul α) hαr_pos).mul_const _

private theorem offDiag_curvePotentialX_c1 {a₀ b₀ T α δ M : ℝ} {γ μ s s' : ℝ → ℝ}
    (ha₀ : 0 < a₀) (hab : a₀ < b₀) (hbT : b₀ ≤ T) (hα : 0 < α) (hδ : 0 < δ)
    (hγ_cont : ContinuousOn γ (Set.Icc 0 T))
    (hμ_meas : AEStronglyMeasurable μ (volume.restrict (Set.Ioc 0 T)))
    (hμ_bdd : ∀ τ ∈ Set.Icc 0 T, |μ τ| ≤ M)
    (hs_cont : ContinuousOn s (Set.Icc a₀ b₀)) (hs'_cont : ContinuousOn s' (Set.Icc a₀ b₀))
    (hs_deriv : ∀ t ∈ Set.Ioo a₀ b₀, HasDerivAt s (s' t) t)
    (hsep : ∀ r ∈ Set.Icc a₀ b₀, ∀ τ ∈ Set.Icc 0 T, δ ≤ |s r - γ τ|) :
    ∃ f' : ℝ → ℝ, ContinuousOn f' (Set.Icc a₀ b₀) ∧
      ∀ t ∈ Set.Ioo a₀ b₀, HasDerivAt (fun r ↦ ∫ τ in (0 : ℝ)..r,
          causalHeatKernelX (s r - γ τ) (α * (r - τ)) * (α * μ τ)) (f' t) t := by
  have hT : 0 ≤ T := by linarith
  obtain ⟨B, _, hB⟩ := exists_causalHeatKernel_offDiag_bounds hδ
  obtain ⟨Ms, hMs⟩ := isCompact_Icc.exists_bound_of_continuousOn hs_cont
  obtain ⟨Ms', hMs'⟩ := isCompact_Icc.exists_bound_of_continuousOn hs'_cont
  obtain ⟨Mγ, hMγ⟩ := isCompact_Icc.exists_bound_of_continuousOn hγ_cont
  set R : ℝ := max Ms 0 + max Mγ 0
  set Cxx : ℝ := B * (1 + R ^ 2)
  set Cxt : ℝ := 336 / (Real.sqrt Real.pi * δ ^ 4)
  set M_nn : ℝ := max M 0
  set C : ℝ := (Cxx * max Ms' 0 + Cxt * α) * (α * M_nn)
  set Cx : ℝ := B * R * (α * M_nn)
  let F : ℝ → ℝ → ℝ := fun r τ ↦ causalHeatKernelX (s r - γ τ) (α * (r - τ)) * (α * μ τ)
  let F' : ℝ → ℝ → ℝ := fun r τ ↦
    (causalHeatKernelXX (s r - γ τ) (α * (r - τ)) * s' r +
      causalHeatKernelXT (s r - γ τ) (α * (r - τ)) * α) * (α * μ τ)
  have hpair_τ : ∀ r τ, τ ∈ Set.Icc 0 T →
      ContinuousWithinAt (fun u : ℝ ↦ (s r - γ u, α * (r - u))) (Set.Icc 0 T) τ := fun r τ hτ ↦
    (continuousWithinAt_const.sub (hγ_cont τ hτ)).prodMk
      (continuousWithinAt_const.mul (continuousWithinAt_const.sub continuousWithinAt_id))
  have hF_meas : ∀ r ∈ Set.Icc a₀ b₀,
      AEStronglyMeasurable (F r) (volume.restrict (Set.uIoc 0 T)) := fun r hr ↦ by
    rw [Set.uIoc_of_le hT]
    have hc : ContinuousOn (fun τ : ℝ ↦ causalHeatKernelX (s r - γ τ) (α * (r - τ)))
        (Set.Icc 0 T) := fun τ hτ ↦
      (continuousAt_causalHeatKernel_offDiag (abs_pos.mp (lt_of_lt_of_le hδ (hsep r hr τ hτ)))
        (α * (r - τ))).2.1.tendsto.comp (hpair_τ r τ hτ).tendsto
    exact ((hc.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).mul
      (hμ_meas.const_mul α)
  have hF'_meas : ∀ r ∈ Set.Icc a₀ b₀,
      AEStronglyMeasurable (F' r) (volume.restrict (Set.uIoc 0 T)) := fun r hr ↦ by
    rw [Set.uIoc_of_le hT]
    have hc : ContinuousOn (fun τ : ℝ ↦
        causalHeatKernelXX (s r - γ τ) (α * (r - τ)) * s' r +
          causalHeatKernelXT (s r - γ τ) (α * (r - τ)) * α) (Set.Icc 0 T) := fun τ hτ ↦
      let hne := abs_pos.mp (lt_of_lt_of_le hδ (hsep r hr τ hτ))
      (((continuousAt_causalHeatKernel_offDiag hne (α * (r - τ))).2.2.tendsto.comp
            (hpair_τ r τ hτ).tendsto).mul
          continuousWithinAt_const).add
        (((continuousAt_causalHeatKernelXT_offDiag hne (α * (r - τ))).tendsto.comp
          (hpair_τ r τ hτ).tendsto).mul continuousWithinAt_const)
    exact ((hc.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).mul
      (hμ_meas.const_mul α)
  have hsz_hi : ∀ r ∈ Set.Icc a₀ b₀, ∀ τ ∈ Set.Icc 0 T, |s r - γ τ| ≤ R := fun r hr τ hτ ↦ by
    have h1 : |s r| ≤ max Ms 0 :=
      (show |s r| ≤ Ms by simpa only [Real.norm_eq_abs] using hMs r hr).trans (le_max_left _ _)
    have h2 : |γ τ| ≤ max Mγ 0 :=
      (show |γ τ| ≤ Mγ by simpa only [Real.norm_eq_abs] using hMγ τ hτ).trans (le_max_left _ _)
    linarith [abs_sub (s r) (γ τ)]
  have hF_bound : ∀ r ∈ Set.Icc a₀ b₀, ∀ τ ∈ Set.uIoc 0 T, ‖F r τ‖ ≤ Cx := fun r hr τ hτ ↦ by
    rw [Set.uIoc_of_le hT] at hτ
    have hτ' : τ ∈ Set.Icc 0 T := ⟨hτ.1.le, hτ.2⟩
    have hx := (hB (hsep r hr τ hτ') (α * (r - τ))).2.1
    have hR := hsz_hi r hr τ hτ'
    have hμ_le : |μ τ| ≤ M_nn := (hμ_bdd τ hτ').trans (le_max_left _ _)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hα]
    calc |causalHeatKernelX (s r - γ τ) (α * (r - τ))| * (α * |μ τ|)
        ≤ (B * |s r - γ τ|) * (α * M_nn) := by gcongr
      _ ≤ Cx := by dsimp only [Cx]; gcongr
  have hF'_bound : ∀ r ∈ Set.Icc a₀ b₀, ∀ τ ∈ Set.uIoc 0 T, ‖F' r τ‖ ≤ C := fun r hr τ hτ ↦ by
    rw [Set.uIoc_of_le hT] at hτ
    have hτ' : τ ∈ Set.Icc 0 T := ⟨hτ.1.le, hτ.2⟩
    have hsz_lo := hsep r hr τ hτ'
    have hs'_le : |s' r| ≤ max Ms' 0 :=
      (show |s' r| ≤ Ms' by simpa only [Real.norm_eq_abs] using hMs' r hr).trans (le_max_left _ _)
    have hsq_le : (s r - γ τ) ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs (s r - γ τ)]; exact pow_le_pow_left₀ (abs_nonneg _) (hsz_hi r hr τ hτ') 2
    have hxx : |causalHeatKernelXX (s r - γ τ) (α * (r - τ))| ≤ Cxx :=
      ((hB hsz_lo (α * (r - τ))).2.2).trans (by dsimp only [Cxx]; nlinarith)
    have hxt := abs_causalHeatKernelXT_offDiag_le hδ hsz_lo (α * (r - τ))
    have hμ_le : |μ τ| ≤ M_nn := (hμ_bdd τ hτ').trans (le_max_left _ _)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hα]
    refine mul_le_mul ?_ (mul_le_mul_of_nonneg_left hμ_le hα.le) (by positivity) (by positivity)
    calc |causalHeatKernelXX (s r - γ τ) (α * (r - τ)) * s' r +
            causalHeatKernelXT (s r - γ τ) (α * (r - τ)) * α|
        ≤ |causalHeatKernelXX (s r - γ τ) (α * (r - τ))| * |s' r| +
            |causalHeatKernelXT (s r - γ τ) (α * (r - τ))| * α := by
          simpa only [abs_mul, abs_of_pos hα] using abs_add_le
            (causalHeatKernelXX (s r - γ τ) (α * (r - τ)) * s' r)
            (causalHeatKernelXT (s r - γ τ) (α * (r - τ)) * α)
      _ ≤ Cxx * max Ms' 0 + Cxt * α := by gcongr
  have hF_int : ∀ r ∈ Set.Icc a₀ b₀, IntervalIntegrable (F r) volume 0 T := fun r hr ↦
    (intervalIntegrable_const (c := Cx)).mono_fun' (hF_meas r hr)
      ((ae_restrict_iff' measurableSet_uIoc).mpr (ae_of_all _ (hF_bound r hr)))
  have heq_int : ∀ r ∈ Set.Icc a₀ b₀, (∫ τ in (0 : ℝ)..r, F r τ) = ∫ τ in (0 : ℝ)..T, F r τ := by
    intro r hr
    have hr_mem : r ∈ Set.uIcc 0 T := by
      rw [Set.uIcc_of_le hT]; exact ⟨by linarith [hr.1], le_trans hr.2 hbT⟩
    have hzero : ∫ τ in r..T, F r τ = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun τ hτ ↦ by
        rw [Set.uIcc_of_le (le_trans hr.2 hbT)] at hτ
        dsimp only [F]; rw [causalHeatKernelX_of_nonpos _ (by nlinarith [hτ.1]), zero_mul],
        intervalIntegral.integral_zero]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((hF_int r hr).mono_set (Set.uIcc_subset_uIcc_left hr_mem))
      ((hF_int r hr).mono_set (Set.uIcc_subset_uIcc_right hr_mem)), hzero, add_zero]
  refine ⟨fun r ↦ ∫ τ in (0 : ℝ)..T, F' r τ, ?_, ?_⟩
  · intro t ht
    refine intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _ ↦ C)
      (by filter_upwards [self_mem_nhdsWithin] with r hr; exact hF'_meas r hr)
      (by filter_upwards [self_mem_nhdsWithin] with r hr; exact ae_of_all _ (hF'_bound r hr))
      intervalIntegrable_const (ae_of_all _ fun τ hτ ↦ ?_)
    rw [Set.uIoc_of_le hT] at hτ
    have hne := abs_pos.mp (lt_of_lt_of_le hδ (hsep t ht τ ⟨hτ.1.le, hτ.2⟩))
    have hpair : ContinuousWithinAt (fun r : ℝ ↦ (s r - γ τ, α * (r - τ))) (Set.Icc a₀ b₀) t :=
      ((hs_cont t ht).sub continuousWithinAt_const).prodMk
        (continuousWithinAt_const.mul (continuousWithinAt_id.sub continuousWithinAt_const))
    exact ((((continuousAt_causalHeatKernel_offDiag hne
        (α * (t - τ))).2.2.tendsto.comp hpair.tendsto).mul
        (hs'_cont t ht)).add
      (((continuousAt_causalHeatKernelXT_offDiag hne (α * (t - τ))).tendsto.comp hpair.tendsto).mul
        continuousWithinAt_const)).mul continuousWithinAt_const
  · intro t ht
    have hmem : Set.Ioo a₀ b₀ ∈ 𝓝 t := Ioo_mem_nhds ht.1 ht.2
    have hd : HasDerivAt (fun r ↦ ∫ τ in (0 : ℝ)..T, F r τ) (∫ τ in (0 : ℝ)..T, F' t τ) t :=
      (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := F) (F' := F') (bound := fun _ ↦ C) hmem
        (by filter_upwards [hmem] with r hr; exact hF_meas r ⟨hr.1.le, hr.2.le⟩)
        (hF_int t ⟨ht.1.le, ht.2.le⟩) (hF'_meas t ⟨ht.1.le, ht.2.le⟩)
        (ae_of_all _ fun τ hτ r hr ↦ hF'_bound r ⟨hr.1.le, hr.2.le⟩ τ hτ)
        intervalIntegrable_const (ae_of_all _ fun τ hτ r hr ↦ by
          rw [Set.uIoc_of_le hT] at hτ
          have hne := abs_pos.mp (lt_of_lt_of_le hδ (hsep r ⟨hr.1.le, hr.2.le⟩ τ ⟨hτ.1.le, hτ.2⟩))
          exact (hasDerivAt_causalHeatKernelX_comp_offDiag hα
            ((hs_deriv r hr).sub_const (γ τ)) hne).mul_const (α * μ τ))).2
    exact hd.congr_of_eventuallyEq
      (by filter_upwards [hmem] with r hr; exact heq_int r ⟨hr.1.le, hr.2.le⟩)

/-- Smoothness (`C^1` on `(a₀, b₀)` with derivative continuous on `[a₀, b₀]`) of the off-diagonal
Stefan Volterra forcing combining the initial potential, fixed-wall single-layer potential, and
reflected moving-boundary single-layer potential. -/
theorem phase_volterra_forcing_c1
    {a₀ b₀ T α s₀ δ Mq Mv L : ℝ} {u₀ q v s s' : ℝ → ℝ}
    (ha₀ : 0 < a₀) (hab : a₀ < b₀) (hbT : b₀ ≤ T)
    (hα : 0 < α) (hs₀ : 0 < s₀) (hδ : 0 < δ)
    (hu₀_cont : ContinuousOn u₀ (Set.Icc 0 s₀)) (hu₀_bc : u₀ s₀ = 0)
    (hq_meas : MeasureTheory.AEStronglyMeasurable q (MeasureTheory.volume.restrict (Set.Ioc 0 T)))
    (hq_bdd : ∀ τ ∈ Set.Icc 0 T, |q τ| ≤ Mq)
    (hv_meas : MeasureTheory.AEStronglyMeasurable v (MeasureTheory.volume.restrict (Set.Ioc 0 T)))
    (hv_bdd : ∀ τ ∈ Set.Icc 0 T, |v τ| ≤ Mv)
    (hs_lip : ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T, |s t₁ - s t₂| ≤ L * |t₁ - t₂|)
    (hs_lo : ∀ τ ∈ Set.Icc 0 T, δ ≤ s τ)
    (hs'_cont : ContinuousOn s' (Set.Icc a₀ b₀))
    (hs_deriv : ∀ t ∈ Set.Ioo a₀ b₀, HasDerivAt s (s' t) t) :
    ∃ f' : ℝ → ℝ,
      ContinuousOn f' (Set.Icc a₀ b₀) ∧
      ∀ t ∈ Set.Ioo a₀ b₀,
        HasDerivAt
          (fun r ↦
            2 * initPotentialX s₀ u₀ (s r) (α * r) +
            4 * (∫ τ in (0 : ℝ)..r,
              causalHeatKernelX (s r) (α * (r - τ)) * (α * q τ)) +
            2 * (∫ τ in (0 : ℝ)..r,
              causalHeatKernelX (s r + s τ) (α * (r - τ)) * (α * v τ)))
          (f' t) t := by
  have hs_cont_T : ContinuousOn s (Set.Icc 0 T) := continuousOn_of_lipschitz_Icc hs_lip
  have hsub : Set.Icc a₀ b₀ ⊆ Set.Icc 0 T := fun r hr ↦ ⟨by linarith [hr.1], le_trans hr.2 hbT⟩
  have hs_cont : ContinuousOn s (Set.Icc a₀ b₀) := hs_cont_T.mono hsub
  obtain ⟨f₁', hf₁'_cont, hf₁_deriv⟩ :=
    initPotentialX_comp_c1 ha₀ hα hs₀ hu₀_cont hu₀_bc hs_cont hs'_cont hs_deriv
  obtain ⟨f₂', hf₂'_cont, hf₂_deriv⟩ :=
    offDiag_curvePotentialX_c1 (γ := fun _ ↦ (0 : ℝ)) (μ := q)
      ha₀ hab hbT hα hδ continuousOn_const hq_meas hq_bdd hs_cont hs'_cont hs_deriv
      (fun r hr _ _ ↦ by
        rw [sub_zero, abs_of_pos (lt_of_lt_of_le hδ (hs_lo r (hsub hr)))]; exact hs_lo r (hsub hr))
  obtain ⟨f₃', hf₃'_cont, hf₃_deriv⟩ :=
    offDiag_curvePotentialX_c1 (γ := fun τ ↦ -s τ) (μ := v)
      ha₀ hab hbT hα hδ hs_cont_T.neg hv_meas hv_bdd hs_cont hs'_cont hs_deriv
      (fun r hr τ hτ ↦ by
        rw [sub_neg_eq_add, abs_of_pos (by linarith [hs_lo r (hsub hr), hs_lo τ hτ])]
        linarith [hs_lo r (hsub hr), hs_lo τ hτ])
  refine ⟨fun t ↦ 2 * f₁' t + 4 * f₂' t + 2 * f₃' t,
    ((continuousOn_const.mul hf₁'_cont).add (continuousOn_const.mul hf₂'_cont)).add
      (continuousOn_const.mul hf₃'_cont), fun t ht ↦ ?_⟩
  have h1 := (hf₁_deriv t ht).const_mul 2
  have h2 : HasDerivAt (fun r ↦ 4 * ∫ τ in (0 : ℝ)..r,
      causalHeatKernelX (s r) (α * (r - τ)) * (α * q τ)) (4 * f₂' t) t := by
    simpa only [sub_zero] using (hf₂_deriv t ht).const_mul 4
  have h3 : HasDerivAt (fun r ↦ 2 * ∫ τ in (0 : ℝ)..r,
      causalHeatKernelX (s r + s τ) (α * (r - τ)) * (α * v τ)) (2 * f₃' t) t := by
    simpa only [sub_neg_eq_add] using (hf₃_deriv t ht).const_mul 2
  exact (h1.add h2).add h3


end PaperLib.StefanProblem
