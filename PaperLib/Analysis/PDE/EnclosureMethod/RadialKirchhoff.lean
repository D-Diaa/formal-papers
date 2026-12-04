/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Radial 3D Kirchhoff Wave Solution, Strong Huygens' Principle, and Time-Reversed Laplace Transform

Explicit spherical-symmetry Kirchhoff solution of the scaled three-dimensional wave equation
$(\partial_t^2 - \tau \Delta) v = 0$ with vanishing initial position and radial initial velocity
$g(\|x - p\|)$, together with:

1. Exact initial conditions $v(x, 0) = 0$ and $\partial_t v(x, 0) = g(\|x - p\|)$ for any
   continuous radial velocity profile `g : ℝ → ℝ`, plus continuity at the origin `r = 0` and the
   exact one-dimensional radial and three-dimensional Euclidean wave equations on `x ≠ p` for
   `ContDiff ℝ 1 g`.
2. Strong Huygens' principle in both radial and three-dimensional Euclidean form: for compactly
   supported radial initial velocity `g` vanishing on `[η, ∞)` and $\sqrt{\tau} t > \eta$, both
   $v(x, t)$ and $\partial_t v(x, t)$ vanish identically in the interior lacuna
   $B_{\sqrt{\tau} t - \eta}(p)$ and in the exterior region $\mathbb{R}^3 \setminus
   \overline{B}_{\sqrt{\tau} t + \eta}(p)$.
3. The time-reversed finite Laplace transform
   $w^*(x; \tau) = \int_0^T e^{-\tau t} v(x, T - t)\,dt$ and its first- and second-order
   integration-by-parts identities relating $\int_0^T e^{-\tau t} \partial_s^2 v(x, T - t)\,dt$
   to $\tau^2 w^*(x; \tau)$ and the endpoint traces at $t = 0$ and $t = T$.
4. Specialization to the radial cone velocity profile $g_\eta(r) = \max(\eta - r, 0)$, with
   closed-form polynomial evaluation and time derivative on the active spherical shell
   $\sqrt{\tau} t - \eta < r < \sqrt{\tau} t + \eta$, strict positivity witnesses on the active
   shell, and vanishing witnesses in the Huygens lacuna.

## Main declarations
* `PaperLib.EnclosureMethod.radialWaveSolution`, `PaperLib.EnclosureMethod.spatialRadialWave`,
  `PaperLib.EnclosureMethod.radialWaveSolution_def`,
  `PaperLib.EnclosureMethod.spatialRadialWave_def`,
  `PaperLib.EnclosureMethod.radialWaveSolution_zero_radius`,
  `PaperLib.EnclosureMethod.radialWaveSolution_of_ne_zero`,
  `PaperLib.EnclosureMethod.radialWaveSolution_eval_zero`,
  `PaperLib.EnclosureMethod.spatialRadialWave_eval_zero`,
  `PaperLib.EnclosureMethod.tendsto_radialWaveSolution_zero_radius`,
  `PaperLib.EnclosureMethod.hasDerivAt_radialWaveSolution_zero`,
  `PaperLib.EnclosureMethod.hasDerivAt_spatialRadialWave_zero`,
  `PaperLib.EnclosureMethod.radialWaveSolution_radialWaveEq`,
  `PaperLib.EnclosureMethod.spatialRadialWave_waveEq`
* `PaperLib.EnclosureMethod.radialWaveSolution_eq_zero_of_lt_inner`,
  `PaperLib.EnclosureMethod.radialWaveSolution_eq_zero_of_gt_outer`,
  `PaperLib.EnclosureMethod.hasDerivAt_radialWaveSolution_eq_zero_of_lt_inner`,
  `PaperLib.EnclosureMethod.hasDerivAt_radialWaveSolution_eq_zero_of_gt_outer`,
  `PaperLib.EnclosureMethod.deriv_radialWaveSolution_eq_zero_of_lt_inner`,
  `PaperLib.EnclosureMethod.deriv_radialWaveSolution_eq_zero_of_gt_outer`,
  `PaperLib.EnclosureMethod.spatialRadialWave_eq_zero_of_mem_ball`,
  `PaperLib.EnclosureMethod.spatialRadialWave_eq_zero_of_notMem_closedBall`,
  `PaperLib.EnclosureMethod.hasDerivAt_spatialRadialWave_eq_zero_of_mem_ball`,
  `PaperLib.EnclosureMethod.hasDerivAt_spatialRadialWave_eq_zero_of_notMem_closedBall`,
  `PaperLib.EnclosureMethod.deriv_spatialRadialWave_eq_zero_of_mem_ball`,
  `PaperLib.EnclosureMethod.deriv_spatialRadialWave_eq_zero_of_notMem_closedBall`
* `PaperLib.EnclosureMethod.timeReversedWaveLaplace`,
  `PaperLib.EnclosureMethod.timeReversedWaveLaplace_def`,
  `PaperLib.EnclosureMethod.timeReversedWaveLaplace_eq_integral_sub`,
  `PaperLib.EnclosureMethod.integral_exp_mul_deriv_timeReversed`,
  `PaperLib.EnclosureMethod.integral_exp_mul_secondDeriv_timeReversed`,
  `PaperLib.EnclosureMethod.timeReversedWaveLaplace_pde_identity`
* `PaperLib.EnclosureMethod.coneInitialVelocity`,
  `PaperLib.EnclosureMethod.coneInitialVelocity_def`,
  `PaperLib.EnclosureMethod.coneInitialVelocity_of_lt`,
  `PaperLib.EnclosureMethod.coneInitialVelocity_of_le`,
  `PaperLib.EnclosureMethod.coneInitialVelocity_nonneg`,
  `PaperLib.EnclosureMethod.continuous_coneInitialVelocity`,
  `PaperLib.EnclosureMethod.radialWaveSolution_coneInitialVelocity_eq`,
  `PaperLib.EnclosureMethod.radialWaveSolution_coneInitialVelocity_eq_factored`,
  `PaperLib.EnclosureMethod.hasDerivAt_radialWaveSolution_coneInitialVelocity`,
  `PaperLib.EnclosureMethod.radialWaveSolution_coneInitialVelocity_pos`,
  `PaperLib.EnclosureMethod.radialWaveSolution_coneInitialVelocity_midshell`,
  `PaperLib.EnclosureMethod.radialWaveSolution_coneInitialVelocity_zero_at_origin`

## References
- V. Isakov, *Inverse Problems for Partial Differential Equations*, Applied Mathematical Sciences
  127, Springer, 1998. DOI: `10.1007/978-1-4899-0030-2`.
- M. Ikehata, *The enclosure method for inverse obstacle scattering problems with dynamical data
  over a finite time interval*, Inverse Problems 26 (2010), no. 5, 055010.
  DOI: `10.1088/0266-5611/26/5/055010`.
- M. Ikehata, *The framework of the enclosure method with dynamical data and its applications*,
  Inverse Problems 27 (2011), no. 6, 065005. DOI: `10.1088/0266-5611/27/6/065005`.
- M. Ikehata, *The enclosure method for inverse obstacle scattering problems with dynamical data
  over a finite time interval: II. Obstacles with a dissipative boundary or finite refractive index
  and back-scattering data*, Inverse Problems 28 (2012), no. 4, 045010.
  DOI: `10.1088/0266-5611/28/4/045010`.
-/

public section
noncomputable section

namespace PaperLib.EnclosureMethod

open EuclideanSpace Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set Topology
open scoped Gradient RealInnerProductSpace

/-! ### Section 1: Radial 3D Kirchhoff Wave Solution and PDE Verification -/

section RadialWave

/-- Explicit radial 3D Kirchhoff solution of the scaled wave equation
$(\partial_t^2 - \tau \Delta) v = 0$ with initial data $v(\cdot, 0) = 0$ and
$\partial_t v(\cdot, 0) = g(\|\cdot - p\|)$, evaluated at radius `r` and time `t`. -/
def radialWaveSolution (g : ℝ → ℝ) (τ r t : ℝ) : ℝ :=
  if r = 0 then t * g (Real.sqrt τ * t)
  else (1 / (2 * Real.sqrt τ * r)) *
    ∫ ρ in |r - Real.sqrt τ * t|..(r + Real.sqrt τ * t), ρ * g ρ

/-- Definitional unfolding lemma for `radialWaveSolution`. -/
theorem radialWaveSolution_def (g : ℝ → ℝ) (τ r t : ℝ) :
    radialWaveSolution g τ r t =
      if r = 0 then t * g (Real.sqrt τ * t)
      else (1 / (2 * Real.sqrt τ * r)) *
        ∫ ρ in |r - Real.sqrt τ * t|..(r + Real.sqrt τ * t), ρ * g ρ := by
  rfl

/-- At radius `r = 0`, `radialWaveSolution` evaluates to `t * g (√τ * t)`. -/
@[simp, grind =]
theorem radialWaveSolution_zero_radius (g : ℝ → ℝ) (τ t : ℝ) :
    radialWaveSolution g τ 0 t = t * g (Real.sqrt τ * t) := by
  simp [radialWaveSolution_def]

/-- For nonzero radius `r ≠ 0`, `radialWaveSolution` equals the Kirchhoff radial integral. -/
theorem radialWaveSolution_of_ne_zero (g : ℝ → ℝ) (τ : ℝ) {r : ℝ} (hr : r ≠ 0) (t : ℝ) :
    radialWaveSolution g τ r t =
      (1 / (2 * Real.sqrt τ * r)) *
        ∫ ρ in |r - Real.sqrt τ * t|..(r + Real.sqrt τ * t), ρ * g ρ := by
  simp [radialWaveSolution_def, hr]

/-- Three-dimensional Euclidean lift of `radialWaveSolution` centered at `p ∈ ℝ³`. -/
def spatialRadialWave (g : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) (τ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  radialWaveSolution g τ ‖x - p‖ t

/-- Definitional unfolding lemma for `spatialRadialWave`. -/
theorem spatialRadialWave_def (g : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) (τ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    spatialRadialWave g p τ x t = radialWaveSolution g τ ‖x - p‖ t := by
  rfl

/-- At `t = 0` and any nonnegative radius `r ≥ 0`, the radial Kirchhoff wave vanishes. -/
@[simp, grind =]
theorem radialWaveSolution_eval_zero (g : ℝ → ℝ) (τ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    radialWaveSolution g τ r 0 = 0 := by
  by_cases h0 : r = 0
  · subst h0; simp
  · rw [radialWaveSolution_of_ne_zero g τ h0]; simp [abs_of_nonneg hr]

/-- At `t = 0`, the 3D radial Kirchhoff wave vanishes identically on `ℝ³`. -/
@[simp, grind =]
theorem spatialRadialWave_eval_zero (g : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) (τ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    spatialRadialWave g p τ x 0 = 0 :=
  radialWaveSolution_eval_zero g τ (norm_nonneg _)

/-- Odd-integrand primitive $H_g(u) = \int_0^u \rho\, g(|\rho|)\, d\rho$, which is even in `u`
and removes the absolute-value corner at `r = √τ * t` in Kirchhoff's formula. -/
private def oddRadialPrimitive (g : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ ρ in (0 : ℝ)..u, ρ * g |ρ|

private theorem oddRadialPrimitive_neg (g : ℝ → ℝ) (u : ℝ) :
    oddRadialPrimitive g (-u) = oddRadialPrimitive g u := by
  unfold oddRadialPrimitive
  have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := u) (fun ρ ↦ ρ * g |ρ|)
  simp only [neg_zero, neg_mul, abs_neg, intervalIntegral.integral_neg] at hcomp
  have hsymm := intervalIntegral.integral_symm (μ := volume) (0 : ℝ) (-u) (f := fun ρ ↦ ρ * g |ρ|)
  linarith

private theorem oddRadialPrimitive_abs (g : ℝ → ℝ) (u : ℝ) :
    oddRadialPrimitive g |u| = oddRadialPrimitive g u := by
  rcases le_or_gt 0 u with hu | hu
  · rw [abs_of_nonneg hu]
  · rw [abs_of_neg hu, oddRadialPrimitive_neg]

private theorem integral_mul_eq_sub_oddRadialPrimitive {g : ℝ → ℝ} (hg : Continuous g)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∫ ρ in a..b, ρ * g ρ = oddRadialPrimitive g b - oddRadialPrimitive g a := by
  have hcont : Continuous (fun ρ : ℝ ↦ ρ * g |ρ|) := continuous_id.mul (hg.comp continuous_abs)
  have heq : ∫ ρ in a..b, ρ * g ρ = ∫ ρ in a..b, ρ * g |ρ| := by
    refine intervalIntegral.integral_congr fun ρ hρ ↦ ?_
    have hρ0 : 0 ≤ ρ := by
      rcases Set.mem_uIcc.mp hρ with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact ha.trans h1
      · exact hb.trans h1
    rw [abs_of_nonneg hρ0]
  rw [heq, oddRadialPrimitive, oddRadialPrimitive]
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (a := (0 : ℝ)) (b := a) (c := b)
    (hcont.intervalIntegrable (0 : ℝ) a) (hcont.intervalIntegrable a b)
  linarith

private theorem radialWaveSolution_eq_sub_oddRadialPrimitive {g : ℝ → ℝ} (hg : Continuous g)
    {τ r : ℝ} (hr : 0 < r) {t : ℝ} (hrt : 0 ≤ r + Real.sqrt τ * t) :
    radialWaveSolution g τ r t =
      (1 / (2 * Real.sqrt τ * r)) *
        (oddRadialPrimitive g (r + Real.sqrt τ * t) -
          oddRadialPrimitive g (r - Real.sqrt τ * t)) := by
  rw [radialWaveSolution_of_ne_zero g τ hr.ne',
    integral_mul_eq_sub_oddRadialPrimitive hg (abs_nonneg _) hrt, oddRadialPrimitive_abs]

private theorem hasDerivAt_oddRadialPrimitive {g : ℝ → ℝ} (hg : Continuous g) (u : ℝ) :
    HasDerivAt (oddRadialPrimitive g) (u * g |u|) u := by
  have hcont : Continuous (fun ρ : ℝ ↦ ρ * g |ρ|) := continuous_id.mul (hg.comp continuous_abs)
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 u)
    (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt

private theorem hasDerivAt_oddRadialIntegrand {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (u : ℝ) :
    HasDerivAt (fun ρ : ℝ ↦ ρ * g |ρ|) (g |u| + |u| * deriv g |u|) u := by
  by_cases hu : u = 0
  · subst hu
    rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [abs_zero, zero_mul, sub_zero, add_zero, zero_add, smul_eq_mul]
    have h0 : Tendsto (fun t : ℝ ↦ g |t|) (𝓝 0) (𝓝 (g |(0 : ℝ)|)) :=
      (hg.continuous.comp continuous_abs).continuousAt.tendsto
    rw [abs_zero] at h0
    refine (h0.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hne : t ≠ 0 := ht
    field_simp [hne]
  · rcases lt_or_gt_of_ne hu with hlt | hgt
    · have hev : (fun ρ : ℝ ↦ ρ * g |ρ|) =ᶠ[𝓝 u] fun ρ : ℝ ↦ ρ * g (-ρ) := by
        filter_upwards [Iio_mem_nhds hlt] with ρ hρ; rw [abs_of_neg hρ]
      have hcomp : HasDerivAt (fun ρ : ℝ ↦ g (-ρ)) (deriv g (-u) * (-1)) u :=
        HasDerivAt.comp u (hg.differentiable one_ne_zero (-u)).hasDerivAt (hasDerivAt_neg u)
      refine (((hasDerivAt_id' u).fun_mul hcomp).congr_of_eventuallyEq hev).congr_deriv ?_
      rw [abs_of_neg hlt]; ring
    · have hev : (fun ρ : ℝ ↦ ρ * g |ρ|) =ᶠ[𝓝 u] fun ρ : ℝ ↦ ρ * g ρ := by
        filter_upwards [Ioi_mem_nhds hgt] with ρ hρ; rw [abs_of_pos hρ]
      have hmul := (hasDerivAt_id' u).fun_mul (hg.differentiable one_ne_zero u).hasDerivAt
      refine (hmul.congr_of_eventuallyEq hev).congr_deriv ?_
      rw [abs_of_pos hgt]; ring

private theorem contDiff_two_oddRadialPrimitive {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 2 (oddRadialPrimitive g) := by
  have h1 : ContDiff ℝ 1 (fun u : ℝ ↦ u * g |u|) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun u ↦ (hasDerivAt_oddRadialIntegrand hg u).differentiableAt, ?_⟩
    have hderiv : deriv (fun ρ : ℝ ↦ ρ * g |ρ|) = fun u ↦ g |u| + |u| * deriv g |u| :=
      funext fun u ↦ (hasDerivAt_oddRadialIntegrand hg u).deriv
    rw [hderiv]
    exact (hg.continuous.comp continuous_abs).add
      (continuous_abs.mul ((hg.continuous_deriv le_rfl).comp continuous_abs))
  have hderivH : deriv (oddRadialPrimitive g) = fun u : ℝ ↦ u * g |u| :=
    funext fun u ↦ (hasDerivAt_oddRadialPrimitive hg.continuous u).deriv
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun u ↦ (hasDerivAt_oddRadialPrimitive hg.continuous u).differentiableAt, by simp, ?_⟩
  rwa [hderivH]

/-- Continuity of `radialWaveSolution` at `r = 0` from the right: as `r → 0⁺`, the radial
Kirchhoff integral converges to `t * g (√τ * t)`. -/
theorem tendsto_radialWaveSolution_zero_radius {g : ℝ → ℝ} (hg : Continuous g)
    {τ : ℝ} (hτ : 0 < τ) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun r ↦ radialWaveSolution g τ r t) (𝓝[>] 0)
      (𝓝 (radialWaveSolution g τ 0 t)) := by
  have hc : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have hplus : HasDerivAt (fun r ↦ oddRadialPrimitive g (r + Real.sqrt τ * t))
      ((Real.sqrt τ * t) * g |Real.sqrt τ * t|) 0 := by
    have hH := hasDerivAt_oddRadialPrimitive hg (0 + Real.sqrt τ * t)
    have hlin : HasDerivAt (fun r : ℝ ↦ r + Real.sqrt τ * t) 1 0 :=
      (hasDerivAt_id 0).add_const (Real.sqrt τ * t)
    refine (HasDerivAt.comp (0 : ℝ) hH hlin).congr_deriv ?_
    simp [abs_of_nonneg (mul_nonneg hc.le ht)]
  have hminus : HasDerivAt (fun r ↦ oddRadialPrimitive g (r - Real.sqrt τ * t))
      (-(Real.sqrt τ * t) * g |Real.sqrt τ * t|) 0 := by
    have hHneg := hasDerivAt_oddRadialPrimitive hg (0 - Real.sqrt τ * t)
    have hlin : HasDerivAt (fun r : ℝ ↦ r - Real.sqrt τ * t) 1 0 :=
      (hasDerivAt_id 0).sub_const (Real.sqrt τ * t)
    refine (HasDerivAt.comp (0 : ℝ) hHneg hlin).congr_deriv ?_
    simp [abs_neg]
  have hdiff : HasDerivAt
      (fun r ↦ oddRadialPrimitive g (r + Real.sqrt τ * t) -
        oddRadialPrimitive g (r - Real.sqrt τ * t))
      (2 * Real.sqrt τ * t * g |Real.sqrt τ * t|) 0 := by
    refine (hplus.fun_sub hminus).congr_deriv ?_; ring
  have hval0 : oddRadialPrimitive g (0 + Real.sqrt τ * t) -
      oddRadialPrimitive g (0 - Real.sqrt τ * t) = 0 := by simp [oddRadialPrimitive_neg]
  have hsub : Set.Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun _ hr ↦ ne_of_gt hr
  have hlim := ((hasDerivAt_iff_tendsto_slope_zero.mp hdiff).mono_left
    (nhdsWithin_mono 0 hsub)).const_mul (1 / (2 * Real.sqrt τ))
  have htarget : (1 / (2 * Real.sqrt τ)) * (2 * Real.sqrt τ * t * g |Real.sqrt τ * t|) =
      radialWaveSolution g τ 0 t := by
    rw [radialWaveSolution_zero_radius, abs_of_nonneg (mul_nonneg hc.le ht)]
    field_simp [hc.ne']
  rw [htarget] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hrpos : 0 < r := hr
  have hrt : 0 ≤ r + Real.sqrt τ * t := add_nonneg hrpos.le (mul_nonneg hc.le ht)
  rw [radialWaveSolution_eq_sub_oddRadialPrimitive hg hrpos hrt, hval0]
  simp only [zero_add, sub_zero, smul_eq_mul]
  field_simp [hc.ne', hrpos.ne']

/-- Exact initial time derivative of `radialWaveSolution`: for `τ > 0`, `r ≥ 0`, and continuous
`g`, $\partial_t v_{\mathrm{rad}}(r, 0) = g(r)$. -/
theorem hasDerivAt_radialWaveSolution_zero {g : ℝ → ℝ} (hg : Continuous g)
    {τ : ℝ} (hτ : 0 < τ) {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt (fun t ↦ radialWaveSolution g τ r t) (g r) 0 := by
  have hc : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · simp only [radialWaveSolution_zero_radius]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have h0 : Tendsto (fun t : ℝ ↦ g (Real.sqrt τ * t)) (𝓝 0) (𝓝 (g (Real.sqrt τ * 0))) :=
      (hg.comp (continuous_const.mul continuous_id)).continuousAt.tendsto
    rw [mul_zero] at h0
    refine (h0.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [smul_eq_mul, inv_mul_cancel_left₀ ht]
  · have hopen : IsOpen {t : ℝ | 0 < r + Real.sqrt τ * t} :=
      isOpen_lt continuous_const
        (Continuous.add continuous_const (Continuous.mul continuous_const continuous_id))
    have hev : (fun t ↦ radialWaveSolution g τ r t) =ᶠ[𝓝 (0 : ℝ)]
        fun t ↦ (1 / (2 * Real.sqrt τ * r)) *
          (oddRadialPrimitive g (r + Real.sqrt τ * t) -
            oddRadialPrimitive g (r - Real.sqrt τ * t)) := by
      filter_upwards [hopen.mem_nhds (by simp [hrpos])] with t ht
      exact radialWaveSolution_eq_sub_oddRadialPrimitive hg hrpos (le_of_lt ht)
    have hplus : HasDerivAt (fun t ↦ oddRadialPrimitive g (r + Real.sqrt τ * t))
        (r * g |r| * Real.sqrt τ) 0 := by
      have hH := hasDerivAt_oddRadialPrimitive hg (r + Real.sqrt τ * 0)
      have hlin : HasDerivAt (fun t : ℝ ↦ r + Real.sqrt τ * t) (Real.sqrt τ) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (Real.sqrt τ)).const_add r
      refine (HasDerivAt.comp (0 : ℝ) hH hlin).congr_deriv ?_
      simp
    have hminus : HasDerivAt (fun t ↦ oddRadialPrimitive g (r - Real.sqrt τ * t))
        (r * g |r| * (-Real.sqrt τ)) 0 := by
      have hH := hasDerivAt_oddRadialPrimitive hg (r - Real.sqrt τ * 0)
      have hlin : HasDerivAt (fun t : ℝ ↦ r - Real.sqrt τ * t) (-Real.sqrt τ) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) r).fun_sub
          ((hasDerivAt_id (0 : ℝ)).const_mul (Real.sqrt τ))
      refine (HasDerivAt.comp (0 : ℝ) hH hlin).congr_deriv ?_
      simp
    have hfull := (hplus.fun_sub hminus).const_mul (1 / (2 * Real.sqrt τ * r))
    refine (hfull.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_pos hrpos]
    field_simp [hc.ne', hrpos.ne']; ring

/-- Exact initial time derivative of `spatialRadialWave`: for `τ > 0` and continuous `g`,
$\partial_t v(x, 0) = g(\|x - p\|)$ at every point `x ∈ ℝ³`. -/
theorem hasDerivAt_spatialRadialWave_zero {g : ℝ → ℝ} (hg : Continuous g)
    (p : EuclideanSpace ℝ (Fin 3)) {τ : ℝ} (hτ : 0 < τ) (x : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun t ↦ spatialRadialWave g p τ x t) (g ‖x - p‖) 0 :=
  hasDerivAt_radialWaveSolution_zero hg hτ (norm_nonneg _)

/-- Helper for the 1D radial wave operator acting on `f(r, t) = (H(r + ct) - H(r - ct)) / (2cr)`. -/
private theorem oddRadialQuotient_radialWaveEq {H : ℝ → ℝ} (hH : ContDiff ℝ 2 H)
    {c r : ℝ} (hc : 0 < c) (hr : 0 < r) (t : ℝ) :
    let F : ℝ → ℝ → ℝ := fun ρ s ↦ (1 / (2 * c * ρ)) * (H (ρ + c * s) - H (ρ - c * s))
    deriv (deriv (fun s ↦ F r s)) t =
      c ^ 2 * (deriv (deriv (fun ρ ↦ F ρ t)) r + (2 / r) * deriv (fun ρ ↦ F ρ t) r) := by
  intro F
  have hH1 : Differentiable ℝ H := hH.differentiable (by norm_num)
  have hH'd : Differentiable ℝ (deriv H) := hH.deriv'.differentiable one_ne_zero
  have hFt1 : ∀ s, HasDerivAt (fun s' ↦ F r s')
      ((1 / (2 * c * r)) * (deriv H (r + c * s) * c - deriv H (r - c * s) * (-c))) s := fun s ↦ by
    have hlin_p : HasDerivAt (fun s' : ℝ ↦ r + c * s') c s := by
      simpa using ((hasDerivAt_id s).const_mul c).const_add r
    have hlin_m : HasDerivAt (fun s' : ℝ ↦ r - c * s') (-c) s := by
      simpa using (hasDerivAt_const s r).fun_sub ((hasDerivAt_id s).const_mul c)
    have hp : HasDerivAt (fun s' ↦ H (r + c * s')) (deriv H (r + c * s) * c) s :=
      HasDerivAt.comp s (hH1 (r + c * s)).hasDerivAt hlin_p
    have hm : HasDerivAt (fun s' ↦ H (r - c * s')) (deriv H (r - c * s) * (-c)) s :=
      HasDerivAt.comp s (hH1 (r - c * s)).hasDerivAt hlin_m
    exact (hp.fun_sub hm).const_mul (1 / (2 * c * r))
  have hFt1_eq : deriv (fun s' ↦ F r s') =
      fun s ↦ (1 / (2 * r)) * (deriv H (r + c * s) + deriv H (r - c * s)) := by
    ext s; rw [(hFt1 s).deriv]; field_simp [hc.ne', hr.ne']; ring
  have hFt2 : HasDerivAt (deriv (fun s' ↦ F r s'))
      ((1 / (2 * r)) * (deriv (deriv H) (r + c * t) * c +
        deriv (deriv H) (r - c * t) * (-c))) t := by
    rw [hFt1_eq]
    have hlin_p : HasDerivAt (fun s' : ℝ ↦ r + c * s') c t := by
      simpa using ((hasDerivAt_id t).const_mul c).const_add r
    have hlin_m : HasDerivAt (fun s' : ℝ ↦ r - c * s') (-c) t := by
      simpa using (hasDerivAt_const t r).fun_sub ((hasDerivAt_id t).const_mul c)
    have hp : HasDerivAt (fun s' ↦ deriv H (r + c * s')) (deriv (deriv H) (r + c * t) * c) t :=
      HasDerivAt.comp (h₂ := deriv H) t (hH'd (r + c * t)).hasDerivAt hlin_p
    have hm : HasDerivAt (fun s' ↦ deriv H (r - c * s')) (deriv (deriv H) (r - c * t) * (-c)) t :=
      HasDerivAt.comp (h₂ := deriv H) t (hH'd (r - c * t)).hasDerivAt hlin_m
    exact (hp.fun_add hm).const_mul (1 / (2 * r))
  set D : ℝ → ℝ := fun ρ ↦ H (ρ + c * t) - H (ρ - c * t)
  have hD1 : ∀ ρ, HasDerivAt D (deriv H (ρ + c * t) - deriv H (ρ - c * t)) ρ := fun ρ ↦ by
    have hlin_p : HasDerivAt (fun ρ' : ℝ ↦ ρ' + c * t) 1 ρ :=
      (hasDerivAt_id ρ).add_const (c * t)
    have hlin_m : HasDerivAt (fun ρ' : ℝ ↦ ρ' - c * t) 1 ρ :=
      (hasDerivAt_id ρ).sub_const (c * t)
    have hp : HasDerivAt (fun ρ' ↦ H (ρ' + c * t)) (deriv H (ρ + c * t)) ρ :=
      (HasDerivAt.comp (h₂ := H) ρ (hH1 (ρ + c * t)).hasDerivAt hlin_p).congr_deriv (mul_one _)
    have hm : HasDerivAt (fun ρ' ↦ H (ρ' - c * t)) (deriv H (ρ - c * t)) ρ :=
      (HasDerivAt.comp (h₂ := H) ρ (hH1 (ρ - c * t)).hasDerivAt hlin_m).congr_deriv (mul_one _)
    exact hp.fun_sub hm
  have hD2 : HasDerivAt (fun ρ ↦ deriv H (ρ + c * t) - deriv H (ρ - c * t))
      (deriv (deriv H) (r + c * t) - deriv (deriv H) (r - c * t)) r := by
    have hlin_p : HasDerivAt (fun ρ' : ℝ ↦ ρ' + c * t) 1 r :=
      (hasDerivAt_id r).add_const (c * t)
    have hlin_m : HasDerivAt (fun ρ' : ℝ ↦ ρ' - c * t) 1 r :=
      (hasDerivAt_id r).sub_const (c * t)
    have hp : HasDerivAt (fun ρ' ↦ deriv H (ρ' + c * t)) (deriv (deriv H) (r + c * t)) r :=
      (HasDerivAt.comp (h₂ := deriv H) r (hH'd (r + c * t)).hasDerivAt hlin_p).congr_deriv
        (mul_one _)
    have hm : HasDerivAt (fun ρ' ↦ deriv H (ρ' - c * t)) (deriv (deriv H) (r - c * t)) r :=
      (HasDerivAt.comp (h₂ := deriv H) r (hH'd (r - c * t)).hasDerivAt hlin_m).congr_deriv
        (mul_one _)
    exact hp.fun_sub hm
  have hFr1 : ∀ ρ ≠ 0, HasDerivAt (fun ρ' ↦ F ρ' t)
      ((1 / (2 * c)) *
        ((-ρ⁻¹ ^ 2) * D ρ + ρ⁻¹ * (deriv H (ρ + c * t) - deriv H (ρ - c * t)))) ρ := fun ρ hρ ↦ by
    have hmul : HasDerivAt (fun ρ' ↦ ρ'⁻¹ * D ρ')
        ((-ρ⁻¹ ^ 2) * D ρ + ρ⁻¹ * (deriv H (ρ + c * t) - deriv H (ρ - c * t))) ρ :=
      ((hasDerivAt_inv hρ).fun_mul (hD1 ρ)).congr_deriv (by rw [inv_pow])
    refine (hmul.const_mul (1 / (2 * c))).congr_of_eventuallyEq ?_
    filter_upwards with ρ'; dsimp only [F, D]; ring
  have hFr1_ev : deriv (fun ρ' ↦ F ρ' t) =ᶠ[𝓝 r]
      fun ρ ↦ (1 / (2 * c)) *
        ((-ρ⁻¹ ^ 2) * D ρ + ρ⁻¹ * (deriv H (ρ + c * t) - deriv H (ρ - c * t))) := by
    filter_upwards [Ioi_mem_nhds hr] with ρ hρ; exact (hFr1 ρ hρ.ne').deriv
  have hinv : HasDerivAt (fun ρ : ℝ ↦ ρ⁻¹) (-(r ^ 2)⁻¹) r := hasDerivAt_inv hr.ne'
  have hinv2 : HasDerivAt (fun ρ : ℝ ↦ -ρ⁻¹ ^ 2) (2 * r⁻¹ ^ 3) r := by
    refine ((hinv.pow 2).fun_neg).congr_deriv ?_
    norm_num
    field_simp [hr.ne']
  have hFr2 := ((((hinv2.fun_mul (hD1 r)).fun_add (hinv.fun_mul hD2))).const_mul
    (1 / (2 * c))).congr_of_eventuallyEq hFr1_ev
  rw [hFt2.deriv, hFr2.deriv, (hFr1 r hr.ne').deriv]
  field_simp [hc.ne', hr.ne']; ring

/-- One-dimensional radial wave equation: for `g ∈ C¹(ℝ)`, `τ > 0`, `r > 0`, and `r + √τ t > 0`,
`radialWaveSolution g τ` satisfies
$\partial_t^2 v = \tau (\partial_r^2 v + \frac{2}{r} \partial_r v)$. -/
theorem radialWaveSolution_radialWaveEq {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    {τ r : ℝ} (hτ : 0 < τ) (hr : 0 < r) {t : ℝ} (hrt : 0 < r + Real.sqrt τ * t) :
    deriv (deriv (fun s ↦ radialWaveSolution g τ r s)) t =
      τ * (deriv (deriv (fun ρ ↦ radialWaveSolution g τ ρ t)) r +
        (2 / r) * deriv (fun ρ ↦ radialWaveSolution g τ ρ t) r) := by
  have hc : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  set H := oddRadialPrimitive g
  set F : ℝ → ℝ → ℝ := fun ρ s ↦ (1 / (2 * Real.sqrt τ * ρ)) *
    (H (ρ + Real.sqrt τ * s) - H (ρ - Real.sqrt τ * s))
  have hev_t : (fun s ↦ radialWaveSolution g τ r s) =ᶠ[𝓝 t] fun s ↦ F r s := by
    have hopen : IsOpen {s : ℝ | 0 < r + Real.sqrt τ * s} :=
      isOpen_lt continuous_const
        (Continuous.add continuous_const (Continuous.mul continuous_const continuous_id))
    filter_upwards [hopen.mem_nhds hrt] with s hs
    exact radialWaveSolution_eq_sub_oddRadialPrimitive hg.continuous hr hs.le
  have hev_r : (fun ρ ↦ radialWaveSolution g τ ρ t) =ᶠ[𝓝 r] fun ρ ↦ F ρ t := by
    have hopen : IsOpen {ρ : ℝ | 0 < ρ ∧ 0 < ρ + Real.sqrt τ * t} :=
      (isOpen_lt continuous_const continuous_id).inter
        (isOpen_lt continuous_const (Continuous.add continuous_id continuous_const))
    filter_upwards [hopen.mem_nhds ⟨hr, hrt⟩] with ρ hρ
    exact radialWaveSolution_eq_sub_oddRadialPrimitive hg.continuous hρ.1 hρ.2.le
  rw [(hev_t.deriv.deriv).eq_of_nhds, hev_r.deriv.eq_of_nhds, (hev_r.deriv.deriv).eq_of_nhds]
  simpa [F, Real.sq_sqrt hτ.le] using
    oddRadialQuotient_radialWaveEq (contDiff_two_oddRadialPrimitive hg) hc hr t

/-- Laplacian of a `C²` radial function `x ↦ f ‖x - p‖` on `ℝ³` away from `p`:
$\Delta_x(f(\|x - p\|)) = f''(\|x - p\|) + \frac{2}{\|x - p\|} f'(\|x - p\|)$. -/
private theorem laplacian_comp_norm_sub_fin3 {f : ℝ → ℝ} {p x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ≠ p) (hf : ContDiffAt ℝ 2 f ‖x - p‖) :
    Δ (fun y : EuclideanSpace ℝ (Fin 3) ↦ f ‖y - p‖) x =
      deriv (deriv f) ‖x - p‖ + (2 / ‖x - p‖) * deriv f ‖x - p‖ := by
  have hr : 0 < ‖x - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have htrans : Δ (fun y : EuclideanSpace ℝ (Fin 3) ↦ f ‖y - p‖) x =
      Δ (fun z : EuclideanSpace ℝ (Fin 3) ↦ f ‖z‖) (x - p) := by
    have hfun : (fun y : EuclideanSpace ℝ (Fin 3) ↦ f ‖y - p‖) =
        fun y ↦ (fun z ↦ f ‖z‖) (y + -p) := funext fun y ↦ by simp [sub_eq_add_neg]
    rw [hfun]
    simpa [sub_eq_add_neg] using congrFun
      (TauCeti.laplacian_comp_add_right (fun z : EuclideanSpace ℝ (Fin 3) ↦ f ‖z‖) (-p)) x
  rw [htrans]
  set z : EuclideanSpace ℝ (Fin 3) := x - p
  set q : EuclideanSpace ℝ (Fin 3) → ℝ := fun w ↦ ‖w‖ ^ 2
  set F : ℝ → ℝ := f ∘ Real.sqrt
  have hz2 : 0 < q z := sq_pos_of_pos hr
  have hF : ContDiffAt ℝ 2 F (q z) :=
    ContDiffAt.comp (q z) (by simpa [q, Real.sqrt_sq hr.le] using hf)
      (contDiffAt_sqrt (ne_of_gt hz2))
  have hcomp : (fun w : EuclideanSpace ℝ (Fin 3) ↦ f ‖w‖) = F ∘ q :=
    funext fun w ↦ by simp [F, q, Function.comp_apply, Real.sqrt_sq (norm_nonneg w)]
  rw [hcomp, ContDiffAt.laplacian_comp (q := q) hF (contDiff_norm_sq ℝ).contDiffAt]
  have hlap_sq : Δ q z = 6 := by
    dsimp only [q]; rw [TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin]; norm_num
  have hgrad_sq : ‖∇ q z‖ ^ 2 = 4 * ‖z‖ ^ 2 := by
    have hfderiv : fderiv ℝ q z = (2 : ℝ) • innerSL ℝ z := by
      dsimp only [q]; rw [(hasStrictFDerivAt_norm_sq z).hasFDerivAt.fderiv, two_smul, two_smul]
    have hgrad : ∇ q z = (2 : ℝ) • z := by
      rw [gradient, hfderiv, map_smul]; congr 1
      exact ext_inner_right ℝ fun v ↦ by rw [toDual_symm_apply, innerSL_apply_apply]
    rw [hgrad, norm_smul, Real.norm_ofNat]; ring
  have hf_ev : ∀ᶠ s in 𝓝 (q z), ContDiffAt ℝ 2 f (Real.sqrt s) :=
    (Real.continuous_sqrt.continuousAt.eventually
      (by simpa [q, Real.sqrt_sq hr.le] using hf.eventually (by simp))).mono fun _ hs ↦ hs
  have hderiv1 : deriv F =ᶠ[𝓝 (q z)] fun s ↦ deriv f (Real.sqrt s) * (2 * Real.sqrt s)⁻¹ := by
    filter_upwards [Ioi_mem_nhds hz2, hf_ev] with s hs hfs
    simpa [F, one_div] using (HasDerivAt.comp s (hfs.differentiableAt (by norm_num)).hasDerivAt
      (Real.hasDerivAt_sqrt hs.ne')).deriv
  have hderiv1_at : deriv F (q z) = deriv f ‖z‖ * (2 * ‖z‖)⁻¹ := by
    simpa [q, Real.sqrt_sq hr.le] using hderiv1.eq_of_nhds
  have hderiv2_at : deriv (deriv F) (q z) =
      deriv (deriv f) ‖z‖ * (2 * ‖z‖)⁻¹ ^ 2 - deriv f ‖z‖ * (4 * ‖z‖ ^ 3)⁻¹ := by
    have hf' : HasDerivAt (deriv f) (deriv (deriv f) (Real.sqrt (q z))) (Real.sqrt (q z)) := by
      simpa [q, Real.sqrt_sq hr.le] using
        ((hf.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
    have hsq : HasDerivAt Real.sqrt (2 * ‖z‖)⁻¹ (q z) := by
      simpa [q, Real.sqrt_sq hr.le, one_div] using Real.hasDerivAt_sqrt hz2.ne'
    have hcomp' : HasDerivAt (fun s ↦ deriv f (Real.sqrt s))
        (deriv (deriv f) ‖z‖ * (2 * ‖z‖)⁻¹) (q z) :=
      (HasDerivAt.comp (h₂ := deriv f) (q z) hf' hsq).congr_deriv
        (by simp [q, Real.sqrt_sq hr.le])
    have hinv_s : HasDerivAt (fun s ↦ (2 * Real.sqrt s)⁻¹)
        (-(2 * (2 * ‖z‖)⁻¹) / (2 * ‖z‖) ^ 2) (q z) :=
      ((hsq.const_mul 2).inv
        (by dsimp only [q]; rw [Real.sqrt_sq hr.le]; positivity)).congr_deriv
        (by simp [q, Real.sqrt_sq hr.le])
    rw [hderiv1.deriv_eq, (hcomp'.fun_mul hinv_s).deriv]; dsimp only [q]
    rw [Real.sqrt_sq hr.le]; field_simp [hr.ne']; ring
  rw [hlap_sq, hgrad_sq, hderiv1_at, hderiv2_at]; field_simp [hr.ne']; ring

/-- Three-dimensional Euclidean wave equation away from the center: for `g ∈ C¹(ℝ)`, `τ > 0`,
`x ≠ p`, and `‖x - p‖ + √τ t > 0`, `spatialRadialWave g p τ` satisfies
$\partial_t^2 V(x, t) = \tau \, \Delta_x V(x, t)$. -/
theorem spatialRadialWave_waveEq {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (p : EuclideanSpace ℝ (Fin 3)) {τ : ℝ} (hτ : 0 < τ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ p) {t : ℝ}
    (hxt : 0 < ‖x - p‖ + Real.sqrt τ * t) :
    deriv (deriv (fun s ↦ spatialRadialWave g p τ x s)) t =
      τ * Δ (fun y ↦ spatialRadialWave g p τ y t) x := by
  have hr : 0 < ‖x - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have _hc : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have hf_c2 : ContDiffAt ℝ 2 (fun ρ ↦ radialWaveSolution g τ ρ t) ‖x - p‖ := by
    have hH : ContDiff ℝ 2 (oddRadialPrimitive g) := contDiff_two_oddRadialPrimitive hg
    have h1 : ContDiffAt ℝ 2 (fun ρ : ℝ ↦ 1 / (2 * Real.sqrt τ * ρ)) ‖x - p‖ :=
      contDiffAt_const.div (contDiffAt_const.mul contDiffAt_id) (by positivity)
    have h2 : ContDiffAt ℝ 2
        (fun ρ : ℝ ↦ oddRadialPrimitive g (ρ + Real.sqrt τ * t)) ‖x - p‖ :=
      hH.contDiffAt.comp _ (contDiffAt_id.add contDiffAt_const)
    have h3 : ContDiffAt ℝ 2
        (fun ρ : ℝ ↦ oddRadialPrimitive g (ρ - Real.sqrt τ * t)) ‖x - p‖ :=
      hH.contDiffAt.comp _ (contDiffAt_id.sub contDiffAt_const)
    refine (h1.mul (h2.sub h3)).congr_of_eventuallyEq ?_
    have hopen : IsOpen {ρ : ℝ | 0 < ρ ∧ 0 < ρ + Real.sqrt τ * t} :=
      (isOpen_lt continuous_const continuous_id).inter
        (isOpen_lt continuous_const (Continuous.add continuous_id continuous_const))
    filter_upwards [hopen.mem_nhds ⟨hr, hxt⟩] with ρ hρ
    exact radialWaveSolution_eq_sub_oddRadialPrimitive hg.continuous hρ.1 hρ.2.le
  simp only [spatialRadialWave_def]
  rw [laplacian_comp_norm_sub_fin3 hx hf_c2]
  exact radialWaveSolution_radialWaveEq hg hτ hr hxt

end RadialWave

/-! ### Section 2: Strong Huygens' Principle -/

section StrongHuygens

private theorem radialWaveSolution_eventuallyEq_zero_of_lt_inner {g : ℝ → ℝ} {η τ r t : ℝ}
    (hg : ∀ ρ, η ≤ ρ → g ρ = 0) (hη : 0 < η) (hr : 0 ≤ r)
    (hinner : r < Real.sqrt τ * t - η) :
    (fun s ↦ radialWaveSolution g τ r s) =ᶠ[𝓝 t] 0 := by
  have hopen : IsOpen {s : ℝ | r < Real.sqrt τ * s - η} :=
    isOpen_lt continuous_const
      (Continuous.sub (Continuous.mul continuous_const continuous_id) continuous_const)
  filter_upwards [hopen.mem_nhds hinner] with s hs
  have hcts : η < Real.sqrt τ * s := by linarith
  by_cases h0 : r = 0
  · subst h0; simp [radialWaveSolution_zero_radius, hg _ hcts.le]
  · rw [radialWaveSolution_of_ne_zero g τ h0]
    have habs : |r - Real.sqrt τ * s| = Real.sqrt τ * s - r := by
      rw [abs_of_neg (by linarith)]; ring
    have hle : |r - Real.sqrt τ * s| ≤ r + Real.sqrt τ * s := by rw [habs]; linarith
    have hcongr : ∫ ρ in |r - Real.sqrt τ * s|..(r + Real.sqrt τ * s), ρ * g ρ =
        ∫ _ in |r - Real.sqrt τ * s|..(r + Real.sqrt τ * s), (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun ρ hρ ↦ ?_
      rw [Set.uIcc_of_le hle] at hρ
      simp [hg ρ (by linarith [hρ.1, habs])]
    simp [hcongr]

private theorem radialWaveSolution_eventuallyEq_zero_of_gt_outer {g : ℝ → ℝ} {η τ r t : ℝ}
    (hg : ∀ ρ, η ≤ ρ → g ρ = 0) (hη : 0 < η) (ht : 0 < t)
    (houter : Real.sqrt τ * t + η < r) :
    (fun s ↦ radialWaveSolution g τ r s) =ᶠ[𝓝 t] 0 := by
  have hopen : IsOpen {s : ℝ | 0 < s ∧ Real.sqrt τ * s + η < r} :=
    (isOpen_lt continuous_const continuous_id).inter
      (isOpen_lt (Continuous.add (Continuous.mul continuous_const continuous_id) continuous_const)
        continuous_const)
  filter_upwards [hopen.mem_nhds ⟨ht, houter⟩] with s ⟨hspos, hs⟩
  have hcts0 : 0 ≤ Real.sqrt τ * s := mul_nonneg (Real.sqrt_nonneg τ) hspos.le
  have hrpos : 0 < r := by linarith
  rw [radialWaveSolution_of_ne_zero g τ hrpos.ne']
  have habs : |r - Real.sqrt τ * s| = r - Real.sqrt τ * s := abs_of_pos (by linarith)
  have hle : |r - Real.sqrt τ * s| ≤ r + Real.sqrt τ * s := by rw [habs]; linarith
  have hcongr : ∫ ρ in |r - Real.sqrt τ * s|..(r + Real.sqrt τ * s), ρ * g ρ =
      ∫ _ in |r - Real.sqrt τ * s|..(r + Real.sqrt τ * s), (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun ρ hρ ↦ ?_
    rw [Set.uIcc_of_le hle] at hρ
    simp [hg ρ (by linarith [hρ.1, habs])]
  simp [hcongr]

/-- Strong Huygens' principle (interior lacuna, value): if `g` vanishes on `[η, ∞)` with `η > 0`
and `0 ≤ r < √τ t - η`, then `radialWaveSolution g τ r t = 0`. -/
theorem radialWaveSolution_eq_zero_of_lt_inner {g : ℝ → ℝ} {η τ r t : ℝ}
    (hg : ∀ ρ, η ≤ ρ → g ρ = 0) (hη : 0 < η) (hr : 0 ≤ r)
    (hinner : r < Real.sqrt τ * t - η) :
    radialWaveSolution g τ r t = 0 :=
  (radialWaveSolution_eventuallyEq_zero_of_lt_inner hg hη hr hinner).eq_of_nhds

/-- Strong Huygens' principle (exterior region, value): if `g` vanishes on `[η, ∞)` with `η > 0`,
`t > 0`, and `r > √τ t + η`, then `radialWaveSolution g τ r t = 0`. -/
theorem radialWaveSolution_eq_zero_of_gt_outer {g : ℝ → ℝ} {η τ r t : ℝ}
    (hg : ∀ ρ, η ≤ ρ → g ρ = 0) (hη : 0 < η) (ht : 0 < t)
    (houter : Real.sqrt τ * t + η < r) :
    radialWaveSolution g τ r t = 0 :=
  (radialWaveSolution_eventuallyEq_zero_of_gt_outer hg hη ht houter).eq_of_nhds

/-- Strong Huygens' principle (interior lacuna, time derivative): if `g` vanishes on `[η, ∞)`
with `η > 0` and `0 ≤ r < √τ t - η`, then `radialWaveSolution g τ r` has time derivative `0`
at `t`. -/
theorem hasDerivAt_radialWaveSolution_eq_zero_of_lt_inner {g : ℝ → ℝ} {η τ r t : ℝ}
    (hg : ∀ ρ, η ≤ ρ → g ρ = 0) (hη : 0 < η) (hr : 0 ≤ r)
    (hinner : r < Real.sqrt τ * t - η) :
    HasDerivAt (fun s ↦ radialWaveSolution g τ r s) 0 t :=
  (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
    (radialWaveSolution_eventuallyEq_zero_of_lt_inner hg hη hr hinner)

/-- Strong Huygens' principle (exterior region, time derivative): if `g` vanishes on `[η, ∞)`
with `η > 0`, `t > 0`, and `r > √τ t + η`, then `radialWaveSolution g τ r` has time
derivative `0` at `t`. -/
theorem hasDerivAt_radialWaveSolution_eq_zero_of_gt_outer {g : ℝ → ℝ} {η τ r t : ℝ}
    (hg : ∀ ρ, η ≤ ρ → g ρ = 0) (hη : 0 < η) (ht : 0 < t)
    (houter : Real.sqrt τ * t + η < r) :
    HasDerivAt (fun s ↦ radialWaveSolution g τ r s) 0 t :=
  (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
    (radialWaveSolution_eventuallyEq_zero_of_gt_outer hg hη ht houter)

/-- Strong Huygens' principle (interior lacuna, `deriv` form). -/
theorem deriv_radialWaveSolution_eq_zero_of_lt_inner {g : ℝ → ℝ} {η τ r t : ℝ}
    (hg : ∀ ρ, η ≤ ρ → g ρ = 0) (hη : 0 < η) (hr : 0 ≤ r)
    (hinner : r < Real.sqrt τ * t - η) :
    deriv (fun s ↦ radialWaveSolution g τ r s) t = 0 :=
  (hasDerivAt_radialWaveSolution_eq_zero_of_lt_inner hg hη hr hinner).deriv

/-- Strong Huygens' principle (exterior region, `deriv` form). -/
theorem deriv_radialWaveSolution_eq_zero_of_gt_outer {g : ℝ → ℝ} {η τ r t : ℝ}
    (hg : ∀ ρ, η ≤ ρ → g ρ = 0) (hη : 0 < η) (ht : 0 < t)
    (houter : Real.sqrt τ * t + η < r) :
    deriv (fun s ↦ radialWaveSolution g τ r s) t = 0 :=
  (hasDerivAt_radialWaveSolution_eq_zero_of_gt_outer hg hη ht houter).deriv

/-- Three-dimensional strong Huygens' principle (interior ball): `spatialRadialWave g p τ x t = 0`
for all `x ∈ Metric.ball p (√τ * t - η)`. -/
theorem spatialRadialWave_eq_zero_of_mem_ball {g : ℝ → ℝ}
    {p x : EuclideanSpace ℝ (Fin 3)} {η τ t : ℝ}
    (hg : ∀ ρ, η ≤ ρ → g ρ = 0) (hη : 0 < η)
    (hx : x ∈ Metric.ball p (Real.sqrt τ * t - η)) :
    spatialRadialWave g p τ x t = 0 :=
  radialWaveSolution_eq_zero_of_lt_inner hg hη (norm_nonneg _)
    (by simpa [Metric.mem_ball, dist_eq_norm] using hx)

/-- Three-dimensional strong Huygens' principle (exterior region): `spatialRadialWave g p τ x t = 0`
for all `x ∉ Metric.closedBall p (√τ * t + η)`. -/
theorem spatialRadialWave_eq_zero_of_notMem_closedBall {g : ℝ → ℝ}
    {p x : EuclideanSpace ℝ (Fin 3)} {η τ t : ℝ}
    (hg : ∀ ρ, η ≤ ρ → g ρ = 0) (hη : 0 < η) (ht : 0 < t)
    (hx : x ∉ Metric.closedBall p (Real.sqrt τ * t + η)) :
    spatialRadialWave g p τ x t = 0 :=
  radialWaveSolution_eq_zero_of_gt_outer hg hη ht
    (by simpa [Metric.mem_closedBall, dist_eq_norm, not_le] using hx)

/-- Three-dimensional strong Huygens' principle (interior ball, time derivative). -/
theorem hasDerivAt_spatialRadialWave_eq_zero_of_mem_ball {g : ℝ → ℝ}
    {p x : EuclideanSpace ℝ (Fin 3)} {η τ t : ℝ}
    (hg : ∀ ρ, η ≤ ρ → g ρ = 0) (hη : 0 < η)
    (hx : x ∈ Metric.ball p (Real.sqrt τ * t - η)) :
    HasDerivAt (fun s ↦ spatialRadialWave g p τ x s) 0 t :=
  hasDerivAt_radialWaveSolution_eq_zero_of_lt_inner hg hη (norm_nonneg _)
    (by simpa [Metric.mem_ball, dist_eq_norm] using hx)

/-- Three-dimensional strong Huygens' principle (exterior region, time derivative). -/
theorem hasDerivAt_spatialRadialWave_eq_zero_of_notMem_closedBall {g : ℝ → ℝ}
    {p x : EuclideanSpace ℝ (Fin 3)} {η τ t : ℝ}
    (hg : ∀ ρ, η ≤ ρ → g ρ = 0) (hη : 0 < η) (ht : 0 < t)
    (hx : x ∉ Metric.closedBall p (Real.sqrt τ * t + η)) :
    HasDerivAt (fun s ↦ spatialRadialWave g p τ x s) 0 t :=
  hasDerivAt_radialWaveSolution_eq_zero_of_gt_outer hg hη ht
    (by simpa [Metric.mem_closedBall, dist_eq_norm, not_le] using hx)

/-- Three-dimensional strong Huygens' principle (interior ball, `deriv` form). -/
theorem deriv_spatialRadialWave_eq_zero_of_mem_ball {g : ℝ → ℝ}
    {p x : EuclideanSpace ℝ (Fin 3)} {η τ t : ℝ}
    (hg : ∀ ρ, η ≤ ρ → g ρ = 0) (hη : 0 < η)
    (hx : x ∈ Metric.ball p (Real.sqrt τ * t - η)) :
    deriv (fun s ↦ spatialRadialWave g p τ x s) t = 0 :=
  (hasDerivAt_spatialRadialWave_eq_zero_of_mem_ball hg hη hx).deriv

/-- Three-dimensional strong Huygens' principle (exterior region, `deriv` form). -/
theorem deriv_spatialRadialWave_eq_zero_of_notMem_closedBall {g : ℝ → ℝ}
    {p x : EuclideanSpace ℝ (Fin 3)} {η τ t : ℝ}
    (hg : ∀ ρ, η ≤ ρ → g ρ = 0) (hη : 0 < η) (ht : 0 < t)
    (hx : x ∉ Metric.closedBall p (Real.sqrt τ * t + η)) :
    deriv (fun s ↦ spatialRadialWave g p τ x s) t = 0 :=
  (hasDerivAt_spatialRadialWave_eq_zero_of_notMem_closedBall hg hη ht hx).deriv

end StrongHuygens

/-! ### Section 3: Time-Reversed Finite Laplace Transform and Wave PDE Identity -/

section TimeReversedLaplace

/-- Finite-horizon time-reversed Laplace transform of a time-dependent field `v`:
$w^*(x; \tau) = \int_0^T e^{-\tau t} v(x, T - t)\, dt$. -/
def timeReversedWaveLaplace {α : Type*} (T : ℝ) (v : α → ℝ → ℝ) (x : α) (τ : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, Real.exp (-τ * t) * v x (T - t)

/-- Definitional unfolding lemma for `timeReversedWaveLaplace`. -/
theorem timeReversedWaveLaplace_def {α : Type*} (T : ℝ) (v : α → ℝ → ℝ) (x : α) (τ : ℝ) :
    timeReversedWaveLaplace T v x τ = ∫ t in (0 : ℝ)..T, Real.exp (-τ * t) * v x (T - t) := by
  rfl

/-- Substitution $s = T - t$ rewrites `timeReversedWaveLaplace` in forward time `s ∈ [0, T]`. -/
theorem timeReversedWaveLaplace_eq_integral_sub {α : Type*} (T : ℝ) (v : α → ℝ → ℝ)
    (x : α) (τ : ℝ) :
    timeReversedWaveLaplace T v x τ =
      ∫ s in (0 : ℝ)..T, Real.exp (-τ * (T - s)) * v x s := by
  rw [timeReversedWaveLaplace_def]
  have h := intervalIntegral.integral_comp_sub_left
    (fun s ↦ Real.exp (-τ * (T - s)) * v x s) T (a := (0 : ℝ)) (b := T)
  rw [sub_zero, sub_self] at h; rw [← h]
  exact intervalIntegral.integral_congr fun t _ ↦ by rw [sub_sub_cancel]

/-- First integration-by-parts identity for the time-reversed finite Laplace transform:
$\int_0^T e^{-\tau t} (\partial_s f)(T - t)\, dt = f(T) - e^{-\tau T} f(0) - \tau
\int_0^T e^{-\tau t} f(T - t)\, dt$. -/
theorem integral_exp_mul_deriv_timeReversed {T τ : ℝ} {f f' : ℝ → ℝ}
    (hf : ∀ s ∈ uIcc (0 : ℝ) T, HasDerivAt f (f' s) s)
    (hf'_int : IntervalIntegrable f' volume 0 T) :
    ∫ t in (0 : ℝ)..T, Real.exp (-τ * t) * f' (T - t) =
      f T - Real.exp (-τ * T) * f 0 - τ * ∫ t in (0 : ℝ)..T, Real.exp (-τ * t) * f (T - t) := by
  have hu : ∀ t ∈ uIcc (0 : ℝ) T,
      HasDerivAt (fun t ↦ Real.exp (-τ * t)) (-τ * Real.exp (-τ * t)) t := fun t _ ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ -τ * t) (-τ) t := by
      simpa using (hasDerivAt_id t).const_mul (-τ)
    simpa [mul_comm] using hlin.exp
  have hv : ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt (fun t ↦ f (T - t)) (-f' (T - t)) t := fun t ht ↦ by
    have hmem : T - t ∈ uIcc (0 : ℝ) T := by
      rcases Set.mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)
      · exact Set.mem_uIcc.mpr (Or.inr ⟨by linarith, by linarith⟩)
    have hsub : HasDerivAt (fun t : ℝ ↦ T - t) (-1) t := by
      simpa using (hasDerivAt_const t T).fun_sub (hasDerivAt_id t)
    exact (HasDerivAt.comp t (hf (T - t) hmem) hsub).congr_deriv (by ring)
  have hu'_int : IntervalIntegrable (fun t : ℝ ↦ -τ * Real.exp (-τ * t)) volume 0 T :=
    (Continuous.mul continuous_const
      (Real.continuous_exp.comp (Continuous.mul continuous_const continuous_id)))
      |>.intervalIntegrable 0 T
  have hv'_int : IntervalIntegrable (fun t : ℝ ↦ -f' (T - t)) volume 0 T :=
    (by simpa [sub_zero, sub_self] using hf'_int.comp_sub_left T :
      IntervalIntegrable (fun t : ℝ ↦ f' (T - t)) volume T 0).symm.neg
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'_int hv'_int
  have h1 : ∫ x in (0 : ℝ)..T, Real.exp (-τ * x) * -f' (T - x) =
      -∫ t in (0 : ℝ)..T, Real.exp (-τ * t) * f' (T - t) := by
    simp_rw [mul_neg, intervalIntegral.integral_neg]
  have h2 : ∫ x in (0 : ℝ)..T, (-τ * Real.exp (-τ * x)) * f (T - x) =
      -τ * ∫ t in (0 : ℝ)..T, Real.exp (-τ * t) * f (T - t) := by
    simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
  rw [h1, h2] at hibp
  simp only [sub_zero, sub_self, mul_zero, Real.exp_zero, one_mul] at hibp
  linarith

/-- Second integration-by-parts identity for the time-reversed finite Laplace transform:
$\int_0^T e^{-\tau t} f''(T - t)\, dt = \tau^2 \int_0^T e^{-\tau t} f(T - t)\, dt - \tau f(T)
+ f'(T) - e^{-\tau T} f'(0) + \tau e^{-\tau T} f(0)$. -/
theorem integral_exp_mul_secondDeriv_timeReversed {T τ : ℝ} {f f' f'' : ℝ → ℝ}
    (hf : ∀ s ∈ uIcc (0 : ℝ) T, HasDerivAt f (f' s) s)
    (hf' : ∀ s ∈ uIcc (0 : ℝ) T, HasDerivAt f' (f'' s) s)
    (hf'_int : IntervalIntegrable f' volume 0 T)
    (hf''_int : IntervalIntegrable f'' volume 0 T) :
    ∫ t in (0 : ℝ)..T, Real.exp (-τ * t) * f'' (T - t) =
      τ ^ 2 * (∫ t in (0 : ℝ)..T, Real.exp (-τ * t) * f (T - t)) -
        τ * f T + f' T - Real.exp (-τ * T) * f' 0 + τ * Real.exp (-τ * T) * f 0 := by
  rw [integral_exp_mul_deriv_timeReversed (τ := τ) hf' hf''_int,
    integral_exp_mul_deriv_timeReversed (τ := τ) hf hf'_int]; ring

/-- Time-reversed finite Laplace PDE identity: if a wave solution `v(x, ·)` satisfies
$v(x, 0) = 0$ and $\partial_s^2 v(x, s) = \tau L(x, s)$ on $[0, T]$ (where $L(x, s) = \Delta_x
v(x, s)$), and $w^*(x; \tau)$ denotes `timeReversedWaveLaplace T v x τ`, then
$\int_0^T e^{-\tau t} L(x, T - t)\, dt - \tau w^*(x; \tau) + \tau^{-1} (\tau v(x, T) -
\partial_t v(x, T)) = -\tau^{-1} e^{-\tau T} \partial_t v(x, 0)$. -/
theorem timeReversedWaveLaplace_pde_identity {α : Type*} {T τ : ℝ} (hτ : τ ≠ 0)
    {v v' L : α → ℝ → ℝ} {x : α}
    (hv0 : v x 0 = 0)
    (hv : ∀ s ∈ uIcc (0 : ℝ) T, HasDerivAt (v x) (v' x s) s)
    (hv' : ∀ s ∈ uIcc (0 : ℝ) T, HasDerivAt (v' x) (τ * L x s) s)
    (hv'_int : IntervalIntegrable (v' x) volume 0 T)
    (hL_int : IntervalIntegrable (L x) volume 0 T) :
    (∫ t in (0 : ℝ)..T, Real.exp (-τ * t) * L x (T - t)) -
      τ * timeReversedWaveLaplace T v x τ +
      τ⁻¹ * (τ * v x T - v' x T) =
      -τ⁻¹ * Real.exp (-τ * T) * v' x 0 := by
  have h2 := integral_exp_mul_secondDeriv_timeReversed (τ := τ) hv hv' hv'_int
    (hL_int.const_mul τ)
  have hpull : ∫ t in (0 : ℝ)..T, Real.exp (-τ * t) * (τ * L x (T - t)) =
      τ * ∫ t in (0 : ℝ)..T, Real.exp (-τ * t) * L x (T - t) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [hpull, hv0, mul_zero, add_zero] at h2
  set IL := ∫ t in (0 : ℝ)..T, Real.exp (-τ * t) * L x (T - t)
  set Iv := timeReversedWaveLaplace T v x τ
  change τ * IL = τ ^ 2 * Iv - τ * v x T + v' x T - Real.exp (-τ * T) * v' x 0 at h2
  have hmul : τ * (IL - τ * Iv + τ⁻¹ * (τ * v x T - v' x T) -
      (-τ⁻¹ * Real.exp (-τ * T) * v' x 0)) = 0 := by
    have hinv : τ * τ⁻¹ = 1 := mul_inv_cancel₀ hτ
    calc
      τ * (IL - τ * Iv + τ⁻¹ * (τ * v x T - v' x T) -
          (-τ⁻¹ * Real.exp (-τ * T) * v' x 0))
        = τ * IL - τ ^ 2 * Iv + (τ * τ⁻¹) * (τ * v x T - v' x T) +
            (τ * τ⁻¹) * Real.exp (-τ * T) * v' x 0 := by ring
      _ = τ * IL - τ ^ 2 * Iv + 1 * (τ * v x T - v' x T) +
            1 * Real.exp (-τ * T) * v' x 0 := by rw [hinv]
      _ = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hτ)

end TimeReversedLaplace

/-! ### Section 4: Cone Initial Velocity Specialization and Active-Shell Witnesses -/

section ConeInitialVelocity

/-- Compactly supported radial cone initial velocity profile $g_\eta(r) = \max(\eta - r, 0)$. -/
def coneInitialVelocity (η r : ℝ) : ℝ := max (η - r) 0

/-- Definitional unfolding lemma for `coneInitialVelocity`. -/
theorem coneInitialVelocity_def (η r : ℝ) :
    coneInitialVelocity η r = max (η - r) 0 := by
  rfl

/-- Inside the support radius `r < η`, `coneInitialVelocity η r = η - r`. -/
@[simp, grind =]
theorem coneInitialVelocity_of_lt {η r : ℝ} (h : r < η) :
    coneInitialVelocity η r = η - r := by
  rw [coneInitialVelocity_def, max_eq_left (by linarith)]

/-- Outside the support radius `η ≤ r`, `coneInitialVelocity η r = 0`. -/
@[simp, grind =]
theorem coneInitialVelocity_of_le {η r : ℝ} (h : η ≤ r) :
    coneInitialVelocity η r = 0 := by
  rw [coneInitialVelocity_def, max_eq_right (by linarith)]

/-- `coneInitialVelocity η r` is always nonnegative. -/
theorem coneInitialVelocity_nonneg (η r : ℝ) : 0 ≤ coneInitialVelocity η r := le_max_right _ _

/-- `coneInitialVelocity η` is continuous on `ℝ`. -/
theorem continuous_coneInitialVelocity (η : ℝ) : Continuous (coneInitialVelocity η) :=
  (Continuous.sub continuous_const continuous_id).max continuous_const

/-- Exact closed-form evaluation of `radialWaveSolution (coneInitialVelocity η)` on the active
spherical shell `√τ t - η < r < √τ t + η` (when `√τ t > η`). -/
theorem radialWaveSolution_coneInitialVelocity_eq {η τ r t : ℝ}
    (hct : η < Real.sqrt τ * t)
    (hlo : Real.sqrt τ * t - η < r) (hhi : r < Real.sqrt τ * t + η) :
    radialWaveSolution (coneInitialVelocity η) τ r t =
      (1 / (2 * Real.sqrt τ * r)) *
        (η ^ 3 / 6 - (η / 2) * (r - Real.sqrt τ * t) ^ 2 +
          (1 / 3) * |r - Real.sqrt τ * t| ^ 3) := by
  have hrpos : 0 < r := by linarith
  set a := |r - Real.sqrt τ * t|
  have ha_lt : a < η := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hη_le : η ≤ r + Real.sqrt τ * t := by linarith
  rw [radialWaveSolution_of_ne_zero _ τ hrpos.ne']
  have hcont : Continuous (fun ρ : ℝ ↦ ρ * coneInitialVelocity η ρ) :=
    continuous_id.mul (continuous_coneInitialVelocity η)
  rw [(intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (a := a) (b := η) (c := r + Real.sqrt τ * t)
    (hcont.intervalIntegrable a η) (hcont.intervalIntegrable η (r + Real.sqrt τ * t))).symm]
  have htail : ∫ ρ in η..(r + Real.sqrt τ * t), ρ * coneInitialVelocity η ρ = 0 := by
    have hcongr : ∫ ρ in η..(r + Real.sqrt τ * t), ρ * coneInitialVelocity η ρ =
        ∫ _ in η..(r + Real.sqrt τ * t), (0 : ℝ) :=
      intervalIntegral.integral_congr fun ρ hρ ↦ by
        rw [Set.uIcc_of_le hη_le] at hρ; rw [coneInitialVelocity_of_le hρ.1, mul_zero]
    rw [hcongr, intervalIntegral.integral_zero]
  rw [htail, add_zero]
  have hhead : ∫ ρ in a..η, ρ * coneInitialVelocity η ρ = ∫ ρ in a..η, (η * ρ - ρ ^ 2) :=
    intervalIntegral.integral_congr fun ρ hρ ↦ by
      rw [Set.uIcc_of_le ha_lt.le] at hρ
      rw [coneInitialVelocity_def, max_eq_left (by linarith [hρ.2])]; ring
  rw [hhead]
  have hderiv : ∀ ρ ∈ uIcc a η,
      HasDerivAt (fun x : ℝ ↦ (η / 2) * x ^ 2 - (1 / 3) * x ^ 3) (η * ρ - ρ ^ 2) ρ := fun ρ _ ↦
    (((hasDerivAt_pow 2 ρ).const_mul (η / 2)).fun_sub
      ((hasDerivAt_pow 3 ρ).const_mul (1 / 3))).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun ρ : ℝ ↦ η * ρ - ρ ^ 2) volume a η :=
    (Continuous.sub (Continuous.mul continuous_const continuous_id)
      (continuous_id.pow 2)).intervalIntegrable a η
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    show a ^ 2 = (r - Real.sqrt τ * t) ^ 2 from sq_abs (r - Real.sqrt τ * t)]; ring

/-- Factored form of `radialWaveSolution (coneInitialVelocity η)` on the active spherical shell:
$v_{\mathrm{rad}}(r, t) = \frac{(\eta - |r - \sqrt{\tau} t|)^2 (\eta + 2|r - \sqrt{\tau} t|)}
{12 \sqrt{\tau} r}$. -/
theorem radialWaveSolution_coneInitialVelocity_eq_factored {η τ r t : ℝ}
    (hct : η < Real.sqrt τ * t)
    (hlo : Real.sqrt τ * t - η < r) (hhi : r < Real.sqrt τ * t + η) :
    radialWaveSolution (coneInitialVelocity η) τ r t =
      (η - |r - Real.sqrt τ * t|) ^ 2 * (η + 2 * |r - Real.sqrt τ * t|) /
        (12 * Real.sqrt τ * r) := by
  rw [radialWaveSolution_coneInitialVelocity_eq hct hlo hhi, ← sq_abs (r - Real.sqrt τ * t)]
  ring

/-- Closed-form time derivative of `radialWaveSolution (coneInitialVelocity η)` on the active
spherical shell `√τ t - η < r < √τ t + η`:
$\partial_t v_{\mathrm{rad}}(r, t) = \frac{(r - \sqrt{\tau} t)(\eta - |r - \sqrt{\tau} t|)}{2 r}$.
Note that the derivative extends continuously across the shell midpoint `r = √τ t`. -/
theorem hasDerivAt_radialWaveSolution_coneInitialVelocity {η τ r t : ℝ}
    (hτ : 0 < τ) (hct : η < Real.sqrt τ * t)
    (hlo : Real.sqrt τ * t - η < r) (hhi : r < Real.sqrt τ * t + η) :
    HasDerivAt (fun s ↦ radialWaveSolution (coneInitialVelocity η) τ r s)
      ((r - Real.sqrt τ * t) * (η - |r - Real.sqrt τ * t|) / (2 * r)) t := by
  have hc : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have hrpos : 0 < r := by linarith
  have ho1 : IsOpen {s : ℝ | η < Real.sqrt τ * s} :=
    isOpen_lt continuous_const (Continuous.mul continuous_const continuous_id)
  have ho2 : IsOpen {s : ℝ | Real.sqrt τ * s - η < r} :=
    isOpen_lt (Continuous.sub (Continuous.mul continuous_const continuous_id) continuous_const)
      continuous_const
  have ho3 : IsOpen {s : ℝ | r < Real.sqrt τ * s + η} :=
    isOpen_lt continuous_const
      (Continuous.add (Continuous.mul continuous_const continuous_id) continuous_const)
  have hev : (fun s ↦ radialWaveSolution (coneInitialVelocity η) τ r s) =ᶠ[𝓝 t]
      fun s ↦ (1 / (2 * Real.sqrt τ * r)) *
        (η ^ 3 / 6 - (η / 2) * (r - Real.sqrt τ * s) ^ 2 +
          (1 / 3) * |r - Real.sqrt τ * s| ^ 3) := by
    filter_upwards [ho1.mem_nhds hct, ho2.mem_nhds hlo, ho3.mem_nhds hhi] with s hs1 hs2 hs3
    exact radialWaveSolution_coneInitialVelocity_eq hs1 hs2 hs3
  have habs3 : ∀ u : ℝ, HasDerivAt (fun x : ℝ ↦ |x| ^ 3) (3 * u * |u|) u := fun u ↦ by
    have hodd := hasDerivAt_oddRadialIntegrand contDiff_id u
    have hprod := hodd.fun_mul (hasDerivAt_id' u)
    have hfun : (fun x : ℝ ↦ |x| ^ 3) = fun x : ℝ ↦ (x * id |x|) * x := by
      ext x; simp only [id_eq]
      calc |x| ^ 3 = |x| ^ 2 * |x| := by ring
        _ = x ^ 2 * |x| := by rw [sq_abs]
        _ = (x * |x|) * x := by ring
    rw [hfun]
    exact hprod.congr_deriv (by simp only [id_eq, deriv_id]; ring)
  have hlin : HasDerivAt (fun s : ℝ ↦ r - Real.sqrt τ * s) (-Real.sqrt τ) t := by
    simpa using (hasDerivAt_const t r).fun_sub ((hasDerivAt_id t).const_mul (Real.sqrt τ))
  have hterm1 : HasDerivAt (fun s : ℝ ↦ (η / 2) * (r - Real.sqrt τ * s) ^ 2)
      ((η / 2) * (2 * (r - Real.sqrt τ * t) ^ 1 * (-Real.sqrt τ))) t :=
    (hlin.pow 2).const_mul (η / 2)
  have hterm2 : HasDerivAt (fun s : ℝ ↦ (1 / 3) * |r - Real.sqrt τ * s| ^ 3)
      ((1 / 3) * (3 * (r - Real.sqrt τ * t) * |r - Real.sqrt τ * t| * (-Real.sqrt τ))) t :=
    (HasDerivAt.comp t (habs3 (r - Real.sqrt τ * t)) hlin).const_mul (1 / 3)
  have hcomb := (((hasDerivAt_const t (η ^ 3 / 6)).fun_sub hterm1).fun_add hterm2).const_mul
    (1 / (2 * Real.sqrt τ * r))
  refine (hcomb.congr_of_eventuallyEq hev).congr_deriv ?_
  field_simp [hc.ne', hrpos.ne']; ring

/-- Strict positivity of `radialWaveSolution (coneInitialVelocity η)` throughout the active
spherical shell `√τ t - η < r < √τ t + η`. -/
theorem radialWaveSolution_coneInitialVelocity_pos {η τ r t : ℝ}
    (hη : 0 < η) (hτ : 0 < τ) (hct : η < Real.sqrt τ * t)
    (hlo : Real.sqrt τ * t - η < r) (hhi : r < Real.sqrt τ * t + η) :
    0 < radialWaveSolution (coneInitialVelocity η) τ r t := by
  rw [radialWaveSolution_coneInitialVelocity_eq_factored hct hlo hhi]
  have hrpos : 0 < r := by linarith
  have _hc : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have habs : |r - Real.sqrt τ * t| < η := abs_lt.mpr ⟨by linarith, by linarith⟩
  have _h1 : 0 < (η - |r - Real.sqrt τ * t|) ^ 2 := sq_pos_of_pos (by linarith)
  have _h2 : 0 < η + 2 * |r - Real.sqrt τ * t| := by linarith [abs_nonneg (r - Real.sqrt τ * t)]
  positivity

/-- Explicit mid-shell non-vacuity witness: at `r = √τ * T` (for `η > 0`, `τ > 0`, `√τ * T > η`),
`radialWaveSolution (coneInitialVelocity η) τ (√τ * T) T = η ^ 3 / (12 * τ * T) > 0`. -/
theorem radialWaveSolution_coneInitialVelocity_midshell {η τ T : ℝ}
    (hη : 0 < η) (hτ : 0 < τ) (hT : η < Real.sqrt τ * T) :
    radialWaveSolution (coneInitialVelocity η) τ (Real.sqrt τ * T) T =
      η ^ 3 / (12 * τ * T) := by
  rw [radialWaveSolution_coneInitialVelocity_eq_factored hT (by linarith) (by linarith)]
  simp only [sub_self, abs_zero, sub_zero, mul_zero, add_zero]
  have hsq : Real.sqrt τ * Real.sqrt τ = τ := Real.mul_self_sqrt hτ.le
  calc
    η ^ 2 * η / (12 * Real.sqrt τ * (Real.sqrt τ * T))
      = η ^ 3 / (12 * (Real.sqrt τ * Real.sqrt τ) * T) := by ring
    _ = η ^ 3 / (12 * τ * T) := by rw [hsq]

/-- Explicit vanishing witness in the interior Huygens lacuna: at `r = 0` with `√τ * t > η`,
`radialWaveSolution (coneInitialVelocity η) τ 0 t = 0`. -/
theorem radialWaveSolution_coneInitialVelocity_zero_at_origin {η τ t : ℝ}
    (hη : 0 < η) (hct : η < Real.sqrt τ * t) :
    radialWaveSolution (coneInitialVelocity η) τ 0 t = 0 :=
  radialWaveSolution_eq_zero_of_lt_inner (fun _ h ↦ coneInitialVelocity_of_le h)
    hη le_rfl (by linarith)

end ConeInitialVelocity

end PaperLib.EnclosureMethod

end
