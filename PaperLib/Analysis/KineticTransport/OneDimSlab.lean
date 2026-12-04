/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# One-Dimensional Slab Radiative Transport

Stationary one-dimensional radiative and kinetic transport on a finite specular slab
$[0, B] \times [-1, 1]$: angular moments and Cauchy–Schwarz dissipation on $[-1, 1]$, finite-slab
specular mild solutions (`slabMildSol`), linearity, maximum/comparison principles, characteristic
ODE and boundary-value uniqueness, spatial continuity of angular moments, concrete radiative flux
witnesses, and grazing-angle joint discontinuity sharpness at $(0, 0)$.

## Main declarations

* Angular moments: `slabAngleAvg`, `slabFlux`, `slabAngleAvg_eq_setIntegral_Icc`,
  `slabAngleAvg_eq_setIntegral_Ioo`, `slabAngleAvg_eq_neg_add_pos`, `slabFlux_eq_pos_sub_neg`,
  `slabAngleAvg_const`, `slabAngleAvg_id`, `slabAngleAvg_sq`, `slabFlux_const`, `slabFlux_id`,
  `sq_slabAngleAvg_le`, `sq_slabFlux_le_sub_const`, `slabAngleAvg_sub_sq_eq`.
* Finite-slab mild solution: `slabMildSol`, `slabMildSol_zero_left`, `slabMildSol_specular`,
  `slabMildSol_const`, `slabMildSol_eq_add`, `slabMildSol_add`, `slabMildSol_sub`,
  `slabMildSol_nonneg`, `slabMildSol_mono`, `slabMildSol_mem_Icc`,
  `slabMildSol_eq_exp_mul_primitive`, `hasDerivWithinAt_slabMildSol`, `hasDerivAt_slabMildSol`,
  `slabMildSol_char_ode`, `contDiffOn_slabMildSol`, `slabMildSol_unique`,
  `continuousOn_slabMildSol_x_of_integrableOn`, `aestronglyMeasurable_slabMildSol`,
  `aestronglyMeasurable_uncurry_slabMildSol`, `abs_slabMildSol_le`,
  `continuousOn_slabAngleAvg_slabMildSol`, `continuousOn_slabFlux_slabMildSol`.
* Witnesses & grazing sharpness: `slabFlux_slabMildSol_witness`,
  `tendsto_slabMildSol_grazing_neg`, `not_continuousWithinAt_slabMildSol_grazing`,
  `not_continuousOn_slabMildSol_grazing`, `not_contDiffOn_slabMildSol_grazing`.
-/

public section
noncomputable section

namespace KineticTransport

open Filter MeasureTheory Set Topology

/-! ### 1. Slab angular moments on `[-1, 1]` -/

section SlabMoments

/-- Zeroth angular moment $\int_{-1}^1 f(\mu)\,d\mu$ over $[-1, 1]$. -/
def slabAngleAvg (f : ℝ → ℝ) : ℝ := ∫ μ in (-1 : ℝ)..1, f μ

theorem slabAngleAvg_def (f : ℝ → ℝ) : slabAngleAvg f = ∫ μ in (-1 : ℝ)..1, f μ := by
  rw [slabAngleAvg]

/-- First angular moment (radiative flux) $\int_{-1}^1 \mu f(\mu)\,d\mu$ over $[-1, 1]$. -/
def slabFlux (f : ℝ → ℝ) : ℝ := ∫ μ in (-1 : ℝ)..1, μ * f μ

theorem slabFlux_def (f : ℝ → ℝ) : slabFlux f = ∫ μ in (-1 : ℝ)..1, μ * f μ := by rw [slabFlux]

/-- Set-integral representation of `slabAngleAvg` over `Icc (-1) 1`. -/
theorem slabAngleAvg_eq_setIntegral_Icc (f : ℝ → ℝ) :
    slabAngleAvg f = ∫ μ in Icc (-1 : ℝ) 1, f μ := by
  rw [slabAngleAvg_def, intervalIntegral.integral_of_le (by norm_num), integral_Icc_eq_integral_Ioc]

/-- Set-integral representation of `slabAngleAvg` over `Ioo (-1) 1`. -/
theorem slabAngleAvg_eq_setIntegral_Ioo (f : ℝ → ℝ) :
    slabAngleAvg f = ∫ μ in Ioo (-1 : ℝ) 1, f μ := by
  rw [slabAngleAvg_def, intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]

/-- Set-integral representation of `slabFlux` over `Icc (-1) 1`. -/
theorem slabFlux_eq_setIntegral_Icc (f : ℝ → ℝ) : slabFlux f = ∫ μ in Icc (-1 : ℝ) 1, μ * f μ := by
  rw [slabFlux_def, ← slabAngleAvg_def, slabAngleAvg_eq_setIntegral_Icc]

/-- Set-integral representation of `slabFlux` over `Ioo (-1) 1`. -/
theorem slabFlux_eq_setIntegral_Ioo (f : ℝ → ℝ) : slabFlux f = ∫ μ in Ioo (-1 : ℝ) 1, μ * f μ := by
  rw [slabFlux_def, ← slabAngleAvg_def, slabAngleAvg_eq_setIntegral_Ioo]

/-- Reflection invariance $\int_{-1}^1 f(-\mu)\,d\mu = \int_{-1}^1 f(\mu)\,d\mu$. -/
@[simp] theorem slabAngleAvg_comp_neg (f : ℝ → ℝ) :
    slabAngleAvg (fun μ ↦ f (-μ)) = slabAngleAvg f := by
  rw [slabAngleAvg_def, slabAngleAvg_def, intervalIntegral.integral_comp_neg, neg_neg]

@[simp] theorem slabAngleAvg_neg (f : ℝ → ℝ) : slabAngleAvg (fun μ ↦ -f μ) = -slabAngleAvg f := by
  rw [slabAngleAvg_def, slabAngleAvg_def, intervalIntegral.integral_neg]

@[simp] theorem slabFlux_neg (f : ℝ → ℝ) : slabFlux (fun μ ↦ -f μ) = -slabFlux f := by
  simp only [slabFlux_def, mul_neg, intervalIntegral.integral_neg]

/-- Antisymmetry of `slabFlux` under angular reflection $\mu \mapsto -\mu$. -/
@[simp] theorem slabFlux_comp_neg (f : ℝ → ℝ) : slabFlux (fun μ ↦ f (-μ)) = -slabFlux f := by
  have h := slabAngleAvg_comp_neg (fun μ ↦ (-μ) * f (-μ))
  simp only [neg_neg, neg_mul, slabAngleAvg_neg] at h
  rw [slabFlux_def, slabFlux_def, ← slabAngleAvg_def, ← slabAngleAvg_def]; linarith

/-- If `f` is even on $[-1, 1]$, its angular flux `slabFlux f` vanishes. -/
theorem slabFlux_eq_zero_of_even {f : ℝ → ℝ} (hf : ∀ μ ∈ Icc (-1 : ℝ) 1, f (-μ) = f μ) :
    slabFlux f = 0 := by
  have hcongr : slabFlux (fun μ ↦ f (-μ)) = slabFlux f := by
    rw [slabFlux_def, slabFlux_def]; refine intervalIntegral.integral_congr fun μ hμ ↦ ?_
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hμ; exact congrArg (μ * ·) (hf μ hμ)
  linarith [slabFlux_comp_neg f]

/-- Splitting `slabAngleAvg f` into `[-1, 0]` and `[0, 1]` integrals. -/
theorem slabAngleAvg_eq_add_intervalIntegral {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-1) 1) :
    slabAngleAvg f = (∫ μ in (-1 : ℝ)..0, f μ) + ∫ μ in (0 : ℝ)..1, f μ := by
  rw [slabAngleAvg_def]; exact (intervalIntegral.integral_add_adjacent_intervals
    (hf.mono_set (uIcc_subset_uIcc_left (by norm_num)))
    (hf.mono_set (uIcc_subset_uIcc_right (by norm_num)))).symm

/-- Hemisphere folding of `slabAngleAvg f` onto $[0, 1]$. -/
theorem slabAngleAvg_eq_neg_add_pos {f : ℝ → ℝ} (hf : IntervalIntegrable f volume (-1) 1) :
    slabAngleAvg f = (∫ μ in (0 : ℝ)..1, f (-μ)) + ∫ μ in (0 : ℝ)..1, f μ := by
  rw [slabAngleAvg_eq_add_intervalIntegral hf, intervalIntegral.integral_comp_neg, neg_zero]

/-- Hemisphere folding of `slabFlux f` onto $[0, 1]$. -/
theorem slabFlux_eq_pos_sub_neg {f : ℝ → ℝ}
    (hf : IntervalIntegrable (fun μ ↦ μ * f μ) volume (-1) 1) :
    slabFlux f = (∫ μ in (0 : ℝ)..1, μ * f μ) - ∫ μ in (0 : ℝ)..1, μ * f (-μ) := by
  rw [slabFlux_def, ← slabAngleAvg_def, slabAngleAvg_eq_neg_add_pos hf]
  simp only [neg_mul, intervalIntegral.integral_neg]; ring

@[simp, grind =] theorem slabAngleAvg_zero : slabAngleAvg 0 = 0 := by simp [slabAngleAvg_def]

@[simp, grind =] theorem slabFlux_zero : slabFlux 0 = 0 := by simp [slabFlux_def]

@[simp] theorem slabAngleAvg_const_mul (c : ℝ) (f : ℝ → ℝ) :
    slabAngleAvg (fun μ ↦ c * f μ) = c * slabAngleAvg f := by
  rw [slabAngleAvg_def, slabAngleAvg_def, intervalIntegral.integral_const_mul]

@[simp] theorem slabFlux_const_mul (c : ℝ) (f : ℝ → ℝ) :
    slabFlux (fun μ ↦ c * f μ) = c * slabFlux f := by
  simp_rw [slabFlux_def, mul_left_comm _ c, intervalIntegral.integral_const_mul]

/-- Linearity of `slabAngleAvg` under addition. -/
theorem slabAngleAvg_add {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume (-1) 1)
    (hg : IntervalIntegrable g volume (-1) 1) :
    slabAngleAvg (fun μ ↦ f μ + g μ) = slabAngleAvg f + slabAngleAvg g := by
  rw [slabAngleAvg_def, slabAngleAvg_def, slabAngleAvg_def, intervalIntegral.integral_add hf hg]

/-- Linearity of `slabAngleAvg` under subtraction. -/
theorem slabAngleAvg_sub {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume (-1) 1)
    (hg : IntervalIntegrable g volume (-1) 1) :
    slabAngleAvg (fun μ ↦ f μ - g μ) = slabAngleAvg f - slabAngleAvg g := by
  rw [slabAngleAvg_def, slabAngleAvg_def, slabAngleAvg_def, intervalIntegral.integral_sub hf hg]

/-- Linearity of `slabFlux` under addition. -/
theorem slabFlux_add {f g : ℝ → ℝ} (hf : IntervalIntegrable (fun μ ↦ μ * f μ) volume (-1) 1)
    (hg : IntervalIntegrable (fun μ ↦ μ * g μ) volume (-1) 1) :
    slabFlux (fun μ ↦ f μ + g μ) = slabFlux f + slabFlux g := by
  simp_rw [slabFlux_def, mul_add]; exact intervalIntegral.integral_add hf hg

/-- Linearity of `slabFlux` under subtraction. -/
theorem slabFlux_sub {f g : ℝ → ℝ} (hf : IntervalIntegrable (fun μ ↦ μ * f μ) volume (-1) 1)
    (hg : IntervalIntegrable (fun μ ↦ μ * g μ) volume (-1) 1) :
    slabFlux (fun μ ↦ f μ - g μ) = slabFlux f - slabFlux g := by
  simp_rw [slabFlux_def, mul_sub]; exact intervalIntegral.integral_sub hf hg

/-- Nonnegativity of `slabAngleAvg` for profiles nonnegative on `[-1, 1]`. -/
theorem slabAngleAvg_nonneg {f : ℝ → ℝ} (hf : ∀ μ ∈ Icc (-1 : ℝ) 1, 0 ≤ f μ) :
    0 ≤ slabAngleAvg f := by
  rw [slabAngleAvg_def]; exact intervalIntegral.integral_nonneg (by norm_num) hf

/-- Monotonicity of `slabAngleAvg` on `[-1, 1]`. -/
theorem slabAngleAvg_mono {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume (-1) 1)
    (hg : IntervalIntegrable g volume (-1) 1) (hfg : ∀ μ ∈ Icc (-1 : ℝ) 1, f μ ≤ g μ) :
    slabAngleAvg f ≤ slabAngleAvg g := by
  rw [slabAngleAvg_def, slabAngleAvg_def]
  exact intervalIntegral.integral_mono_on (by norm_num) hf hg hfg

@[simp] theorem slabAngleAvg_const (c : ℝ) : slabAngleAvg (fun _ ↦ c) = 2 * c := by
  rw [slabAngleAvg_def, intervalIntegral.integral_const]; simp only [smul_eq_mul]; ring

@[simp, grind =] theorem slabAngleAvg_id : slabAngleAvg id = 0 := by
  have h1 := slabAngleAvg_neg (fun μ ↦ μ); have h2 := slabAngleAvg_comp_neg (fun μ ↦ μ)
  change slabAngleAvg (fun μ ↦ -μ) = -slabAngleAvg id at h1
  change slabAngleAvg (fun μ ↦ -μ) = slabAngleAvg id at h2; linarith

@[simp] theorem slabAngleAvg_sq : slabAngleAvg (fun μ ↦ μ ^ 2) = 2 / 3 := by
  rw [slabAngleAvg_def, integral_pow]; norm_num

@[simp] theorem slabFlux_const (c : ℝ) : slabFlux (fun _ ↦ c) = 0 := by
  rw [slabFlux_def, show (fun μ : ℝ ↦ μ * c) = fun μ ↦ c * id μ by ext; simp [mul_comm],
    ← slabAngleAvg_def, slabAngleAvg_const_mul, slabAngleAvg_id, mul_zero]

@[simp, grind =] theorem slabFlux_id : slabFlux id = 2 / 3 := by
  rw [slabFlux_def, ← slabAngleAvg_def]; simpa [sq] using slabAngleAvg_sq

/-- Angular Cauchy–Schwarz inequality:
$\bigl(\int_{-1}^1 f(\mu)\,d\mu\bigr)^2 \le 2 \int_{-1}^1 f(\mu)^2\,d\mu$. -/
theorem sq_slabAngleAvg_le {f : ℝ → ℝ} (hf : IntervalIntegrable f volume (-1) 1)
    (hf2 : IntervalIntegrable (fun μ ↦ (f μ) ^ 2) volume (-1) 1) :
    (slabAngleAvg f) ^ 2 ≤ 2 * slabAngleAvg (fun μ ↦ (f μ) ^ 2) := by
  have h0 : 0 ≤ slabAngleAvg (fun μ ↦ (f μ - (1 / 2) * slabAngleAvg f) ^ 2) :=
    slabAngleAvg_nonneg fun μ _ ↦ sq_nonneg _
  have hi := hf.const_mul (slabAngleAvg f)
  rw [show (fun μ ↦ (f μ - (1 / 2) * slabAngleAvg f) ^ 2) =
      fun μ ↦ (f μ) ^ 2 - slabAngleAvg f * f μ + ((1 / 2) * slabAngleAvg f) ^ 2 by ext; ring,
    slabAngleAvg_add (hf2.sub hi) intervalIntegrable_const, slabAngleAvg_sub hf2 hi,
    slabAngleAvg_const_mul, slabAngleAvg_const] at h0
  nlinarith

/-- Shifted angular flux Cauchy–Schwarz inequality: for every $c \in \mathbb{R}$,
$\bigl(\int_{-1}^1 \mu f(\mu)\,d\mu\bigr)^2 \le \frac{2}{3}\int_{-1}^1 (f(\mu) - c)^2\,d\mu$. -/
theorem sq_slabFlux_le_sub_const {f : ℝ → ℝ} (hf : IntervalIntegrable f volume (-1) 1)
    (hf2 : IntervalIntegrable (fun μ ↦ (f μ) ^ 2) volume (-1) 1) (c : ℝ) :
    (slabFlux f) ^ 2 ≤ (2 / 3) * slabAngleAvg (fun μ ↦ (f μ - c) ^ 2) := by
  have hmul : ∀ {g : ℝ → ℝ}, IntervalIntegrable g volume (-1) 1 →
      IntervalIntegrable (fun μ ↦ μ * g μ) volume (-1) 1 :=
    fun hg ↦ hg.continuousOn_mul continuousOn_id
  have hg2 : IntervalIntegrable (fun μ ↦ (f μ - c) ^ 2) volume (-1) 1 := by
    rw [show (fun μ ↦ (f μ - c) ^ 2) = fun μ ↦ (f μ) ^ 2 - (2 * c) * f μ + c ^ 2 by ext; ring]
    exact (hf2.sub (hf.const_mul (2 * c))).add intervalIntegrable_const
  have hμg := hmul (hf.sub (intervalIntegrable_const (c := c)))
  have hflux : slabAngleAvg (fun μ ↦ μ * (f μ - c)) = slabFlux f := by
    rw [slabAngleAvg_def, ← slabFlux_def,
      slabFlux_sub (hmul hf) (hmul (intervalIntegrable_const (c := c))), slabFlux_const, sub_zero]
  have h0 : 0 ≤ slabAngleAvg (fun μ ↦ (f μ - c - ((3 / 2) * slabFlux f) * μ) ^ 2) :=
    slabAngleAvg_nonneg fun μ _ ↦ sq_nonneg _
  rw [show (fun μ ↦ (f μ - c - ((3 / 2) * slabFlux f) * μ) ^ 2) =
      fun μ ↦ (f μ - c) ^ 2 - (3 * slabFlux f) * (μ * (f μ - c)) +
        ((3 / 2) * slabFlux f) ^ 2 * μ ^ 2 by ext; ring,
    slabAngleAvg_add (hg2.sub (hμg.const_mul (3 * slabFlux f)))
      (((continuous_pow 2).intervalIntegrable _ _).const_mul (((3 / 2) * slabFlux f) ^ 2)),
    slabAngleAvg_sub hg2 (hμg.const_mul (3 * slabFlux f)), slabAngleAvg_const_mul,
    slabAngleAvg_const_mul, hflux, slabAngleAvg_sq] at h0
  nlinarith

/-- Quadratic angular dissipation identity: for every $u \in \mathbb{R}$,
$\int_{-1}^1 (f(\mu) - u)^2\,d\mu = \int_{-1}^1 f(\mu)(f(\mu) - u)\,d\mu -
u\bigl(\int_{-1}^1 f(\mu)\,d\mu - 2u\bigr)$. -/
theorem slabAngleAvg_sub_sq_eq {f : ℝ → ℝ} (hf : IntervalIntegrable f volume (-1) 1)
    (hf2 : IntervalIntegrable (fun μ ↦ (f μ) ^ 2) volume (-1) 1) (u : ℝ) :
    slabAngleAvg (fun μ ↦ (f μ - u) ^ 2) =
      slabAngleAvg (fun μ ↦ f μ * (f μ - u)) - u * (slabAngleAvg f - 2 * u) := by
  have hprod : IntervalIntegrable (fun μ ↦ f μ * (f μ - u)) volume (-1) 1 := by
    rw [show (fun μ ↦ f μ * (f μ - u)) = fun μ ↦ (f μ) ^ 2 - u * f μ by ext; ring]
    exact hf2.sub (hf.const_mul u)
  rw [show (fun μ ↦ (f μ - u) ^ 2) = fun μ ↦ f μ * (f μ - u) - u * f μ + u ^ 2 by ext; ring,
    slabAngleAvg_add (hprod.sub (hf.const_mul u)) intervalIntegrable_const,
    slabAngleAvg_sub hprod (hf.const_mul u), slabAngleAvg_const_mul, slabAngleAvg_const]; ring

end SlabMoments

/-! ### 2. Finite-slab mild solution with incoming data and specular reflection -/

section SlabMildSol

/-- Mild solution of $\mu \partial_x \psi(x, \mu) + \psi(x, \mu) = h(x, \mu)$ on
$[0, B] \times [-1, 1]$ with incoming data $\psi(0, \mu) = \psi_b(\mu)$ ($\mu > 0$) and specular
reflection $\psi(B, \mu) = \psi(B, -\mu)$ at $x = B$. -/
def slabMildSol (B : ℝ) (ψ_b : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x μ : ℝ) : ℝ :=
  if 0 < μ then
    ψ_b μ * Real.exp (-x / μ) +
      ∫ s in (0 : ℝ)..x, (1 / μ) * h s μ * Real.exp (-(x - s) / μ)
  else if μ < 0 then
    ψ_b (-μ) * Real.exp ((2 * B - x) / μ) +
      (∫ s in (0 : ℝ)..B, (-1 / μ) * h s (-μ) * Real.exp ((2 * B - x - s) / μ)) +
      ∫ s in x..B, (-1 / μ) * h s μ * Real.exp ((s - x) / μ)
  else
    h x 0

theorem slabMildSol_def (B : ℝ) (ψ_b : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x μ : ℝ) :
    slabMildSol B ψ_b h x μ =
      if 0 < μ then
        ψ_b μ * Real.exp (-x / μ) +
          ∫ s in (0 : ℝ)..x, (1 / μ) * h s μ * Real.exp (-(x - s) / μ)
      else if μ < 0 then
        ψ_b (-μ) * Real.exp ((2 * B - x) / μ) +
          (∫ s in (0 : ℝ)..B, (-1 / μ) * h s (-μ) * Real.exp ((2 * B - x - s) / μ)) +
          ∫ s in x..B, (-1 / μ) * h s μ * Real.exp ((s - x) / μ)
      else
        h x 0 := by rw [slabMildSol]

/-- Positive-velocity branch ($\mu > 0$) of `slabMildSol`. -/
theorem slabMildSol_of_pos {B : ℝ} {ψ_b : ℝ → ℝ} {h : ℝ → ℝ → ℝ} {x μ : ℝ} (hμ : 0 < μ) :
    slabMildSol B ψ_b h x μ =
      ψ_b μ * Real.exp (-x / μ) +
        ∫ s in (0 : ℝ)..x, (1 / μ) * h s μ * Real.exp (-(x - s) / μ) := by
  rw [slabMildSol_def]; simp only [hμ, ↓reduceIte]

/-- Negative-velocity branch ($\mu < 0$) of `slabMildSol`. -/
theorem slabMildSol_of_neg {B : ℝ} {ψ_b : ℝ → ℝ} {h : ℝ → ℝ → ℝ} {x μ : ℝ} (hμ : μ < 0) :
    slabMildSol B ψ_b h x μ =
      ψ_b (-μ) * Real.exp ((2 * B - x) / μ) +
        (∫ s in (0 : ℝ)..B, (-1 / μ) * h s (-μ) * Real.exp ((2 * B - x - s) / μ)) +
        ∫ s in x..B, (-1 / μ) * h s μ * Real.exp ((s - x) / μ) := by
  rw [slabMildSol_def]; simp only [not_lt.mpr hμ.le, hμ, ↓reduceIte]

/-- Grazing-angle branch ($\mu = 0$) of `slabMildSol`. -/
@[simp, grind =]
theorem slabMildSol_zero (B : ℝ) (ψ_b : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x : ℝ) :
    slabMildSol B ψ_b h x 0 = h x 0 := by rw [slabMildSol_def]; simp

/-- Incoming boundary condition at $x = 0$: for $\mu > 0$, `slabMildSol B ψ_b h 0 μ = ψ_b μ`. -/
@[simp]
theorem slabMildSol_zero_left {B : ℝ} {ψ_b : ℝ → ℝ} {h : ℝ → ℝ → ℝ} {μ : ℝ} (hμ : 0 < μ) :
    slabMildSol B ψ_b h 0 μ = ψ_b μ := by
  rw [slabMildSol_of_pos hμ, neg_zero, zero_div, Real.exp_zero, mul_one,
    intervalIntegral.integral_same, add_zero]

/-- Specular reflection boundary condition at $x = B$: for all $\mu \in \mathbb{R}$,
`slabMildSol B ψ_b h B μ = slabMildSol B ψ_b h B (-μ)`. -/
theorem slabMildSol_specular (B : ℝ) (ψ_b : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (μ : ℝ) :
    slabMildSol B ψ_b h B μ = slabMildSol B ψ_b h B (-μ) := by
  have neg_case : ∀ ν < 0, slabMildSol B ψ_b h B ν = slabMildSol B ψ_b h B (-ν) := by
    intro ν hν
    rw [slabMildSol_of_neg hν, slabMildSol_of_pos (neg_pos.mpr hν),
      intervalIntegral.integral_same, add_zero]
    congr 1
    · congr 2; ring
    · refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [show -1 / ν = 1 / -ν by ring, show (2 * B - B - s) / ν = -(B - s) / -ν by ring]
  rcases lt_trichotomy 0 μ with hμ | rfl | hμ
  · simpa [neg_neg] using (neg_case (-μ) (neg_lt_zero.mpr hμ)).symm
  · simp
  · exact neg_case μ hμ

theorem integral_exp_sub_div (a b c z μ : ℝ) :
    ∫ s in a..b, c * ((-1 / μ) * Real.exp ((z - s) / μ)) =
      c * (Real.exp ((z - b) / μ) - Real.exp ((z - a) / μ)) := by
  have hderiv : ∀ s ∈ uIcc a b,
      HasDerivAt (fun t ↦ c * Real.exp ((z - t) / μ))
        (c * ((-1 / μ) * Real.exp ((z - s) / μ))) s := by
    intro s _
    exact ((((hasDerivAt_const s z).sub (hasDerivAt_id s)).div_const μ).exp.const_mul c).congr_deriv
      (by dsimp; ring)
  have hint : IntervalIntegrable (fun s ↦ c * ((-1 / μ) * Real.exp ((z - s) / μ))) volume a b :=
    (continuous_const.mul (continuous_const.mul (Real.continuous_exp.comp
      ((continuous_const.sub continuous_id).div_const μ)))).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; ring

/-- Equilibrium conservation: constant incoming data $c$ and constant interior source $c$ produce
the constant mild solution $c$. -/
@[simp]
theorem slabMildSol_const (B c x μ : ℝ) :
    slabMildSol B (fun _ ↦ c) (fun _ _ ↦ c) x μ = c := by
  rcases lt_trichotomy 0 μ with hμ | rfl | hμ
  · rw [slabMildSol_of_pos hμ,
      show (fun s ↦ (1 / μ) * c * Real.exp (-(x - s) / μ)) =
        fun s ↦ c * ((-1 / (-μ)) * Real.exp ((x - s) / (-μ))) by
        ext s; rw [show -(x - s) / μ = (x - s) / (-μ) by ring]; ring,
      integral_exp_sub_div, sub_self, zero_div, Real.exp_zero, sub_zero,
      show x / -μ = -x / μ by ring]; ring
  · simp
  · rw [slabMildSol_of_neg hμ,
      show (fun s ↦ (-1 / μ) * c * Real.exp ((2 * B - x - s) / μ)) =
        fun s ↦ c * ((-1 / μ) * Real.exp ((2 * B - x - s) / μ)) by ext; ring,
      show (fun s ↦ (-1 / μ) * c * Real.exp ((s - x) / μ)) =
        fun s ↦ (-c) * ((-1 / (-μ)) * Real.exp ((x - s) / (-μ))) by
        ext s; rw [show (s - x) / μ = (x - s) / (-μ) by ring]; ring,
      integral_exp_sub_div, integral_exp_sub_div, sub_self, zero_div, Real.exp_zero, sub_zero,
      show (2 * B - x - B) / μ = (B - x) / μ by ring,
      show (x - B) / -μ = (B - x) / μ by ring]; ring

@[simp, grind =]
theorem slabMildSol_zero_data (B x μ : ℝ) :
    slabMildSol B 0 (fun _ _ ↦ 0) x μ = 0 :=
  slabMildSol_const B 0 x μ

/-- Exact superposition splitting of `slabMildSol` into its source-free boundary propagation part
and its zero-incoming-data interior source part. -/
theorem slabMildSol_eq_add (B : ℝ) (ψ_b : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x μ : ℝ) :
    slabMildSol B ψ_b h x μ =
      slabMildSol B ψ_b (fun _ _ ↦ 0) x μ + slabMildSol B 0 h x μ := by
  rcases lt_trichotomy 0 μ with hμ | rfl | hμ
  · simp [slabMildSol_of_pos hμ]
  · simp
  · simp [slabMildSol_of_neg hμ, add_assoc]

/-- Scalar homogeneity of `slabMildSol`. -/
@[simp]
theorem slabMildSol_const_mul (B c : ℝ) (ψ_b : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x μ : ℝ) :
    slabMildSol B (fun ν ↦ c * ψ_b ν) (fun s ν ↦ c * h s ν) x μ =
      c * slabMildSol B ψ_b h x μ := by
  rcases lt_trichotomy 0 μ with hμ | rfl | hμ
  · rw [slabMildSol_of_pos hμ, slabMildSol_of_pos hμ, mul_add,
      ← intervalIntegral.integral_const_mul]
    exact congrArg₂ _ (by ring) (intervalIntegral.integral_congr fun _ _ ↦ by ring)
  · simp
  · rw [slabMildSol_of_neg hμ, slabMildSol_of_neg hμ, mul_add, mul_add,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine congrArg₂ _ (congrArg₂ _ (by ring) ?_) ?_ <;>
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring

@[simp]
theorem slabMildSol_neg (B : ℝ) (ψ_b : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (x μ : ℝ) :
    slabMildSol B (fun ν ↦ -ψ_b ν) (fun s ν ↦ -h s ν) x μ = -slabMildSol B ψ_b h x μ := by
  simpa using slabMildSol_const_mul B (-1) ψ_b h x μ

private theorem intervalIntegrable_mul_exp {f e : ℝ → ℝ} {a b : ℝ} (c : ℝ)
    (hf : IntervalIntegrable f volume a b) (he : Continuous e) :
    IntervalIntegrable (fun s ↦ c * f s * Real.exp (e s)) volume a b :=
  (hf.continuousOn_mul ((continuousOn_const (c := c)).mul
    (Real.continuous_exp.comp he).continuousOn) (g := fun s ↦ c * Real.exp (e s))).congr
    fun _ _ ↦ by ring

/-- Linearity of `slabMildSol` under addition on `Icc 0 B`. -/
theorem slabMildSol_add {B x μ : ℝ} {ψ₁ ψ₂ : ℝ → ℝ} {h₁ h₂ : ℝ → ℝ → ℝ}
    (hx : x ∈ Icc 0 B)
    (hh₁ : IntervalIntegrable (fun s ↦ h₁ s μ) volume 0 B)
    (hh₂ : IntervalIntegrable (fun s ↦ h₂ s μ) volume 0 B)
    (hh₁_neg : IntervalIntegrable (fun s ↦ h₁ s (-μ)) volume 0 B)
    (hh₂_neg : IntervalIntegrable (fun s ↦ h₂ s (-μ)) volume 0 B) :
    slabMildSol B (fun ν ↦ ψ₁ ν + ψ₂ ν) (fun s ν ↦ h₁ s ν + h₂ s ν) x μ =
      slabMildSol B ψ₁ h₁ x μ + slabMildSol B ψ₂ h₂ x μ := by
  rcases lt_trichotomy 0 μ with hμ | rfl | hμ
  · rw [slabMildSol_of_pos hμ, slabMildSol_of_pos hμ, slabMildSol_of_pos hμ]
    have hsub : uIcc 0 x ⊆ uIcc 0 B :=
      uIcc_subset_uIcc_left (by rw [uIcc_of_le (hx.1.trans hx.2)]; exact hx)
    have he : Continuous (fun s ↦ -(x - s) / μ) :=
      ((continuous_const.sub continuous_id).neg).div_const μ
    rw [show (fun s ↦ (1 / μ) * (h₁ s μ + h₂ s μ) * Real.exp (-(x - s) / μ)) =
        fun s ↦ (1 / μ) * h₁ s μ * Real.exp (-(x - s) / μ) +
          (1 / μ) * h₂ s μ * Real.exp (-(x - s) / μ) by ext; ring,
      intervalIntegral.integral_add (intervalIntegrable_mul_exp (1 / μ) (hh₁.mono_set hsub) he)
        (intervalIntegrable_mul_exp (1 / μ) (hh₂.mono_set hsub) he)]; ring
  · simp
  · rw [slabMildSol_of_neg hμ, slabMildSol_of_neg hμ, slabMildSol_of_neg hμ]
    have hsub : uIcc x B ⊆ uIcc 0 B :=
      uIcc_subset_uIcc_right (by rw [uIcc_of_le (hx.1.trans hx.2)]; exact hx)
    have he1 : Continuous (fun s ↦ (2 * B - x - s) / μ) :=
      (continuous_const.sub continuous_id).div_const μ
    have he2 : Continuous (fun s ↦ (s - x) / μ) :=
      (continuous_id.sub continuous_const).div_const μ
    rw [show (fun s ↦ (-1 / μ) * (h₁ s (-μ) + h₂ s (-μ)) * Real.exp ((2 * B - x - s) / μ)) =
        fun s ↦ (-1 / μ) * h₁ s (-μ) * Real.exp ((2 * B - x - s) / μ) +
          (-1 / μ) * h₂ s (-μ) * Real.exp ((2 * B - x - s) / μ) by ext; ring,
      show (fun s ↦ (-1 / μ) * (h₁ s μ + h₂ s μ) * Real.exp ((s - x) / μ)) =
        fun s ↦ (-1 / μ) * h₁ s μ * Real.exp ((s - x) / μ) +
          (-1 / μ) * h₂ s μ * Real.exp ((s - x) / μ) by ext; ring,
      intervalIntegral.integral_add (intervalIntegrable_mul_exp (-1 / μ) hh₁_neg he1)
        (intervalIntegrable_mul_exp (-1 / μ) hh₂_neg he1),
      intervalIntegral.integral_add (intervalIntegrable_mul_exp (-1 / μ) (hh₁.mono_set hsub) he2)
        (intervalIntegrable_mul_exp (-1 / μ) (hh₂.mono_set hsub) he2)]; ring

/-- Linearity of `slabMildSol` under subtraction on `Icc 0 B`. -/
theorem slabMildSol_sub {B x μ : ℝ} {ψ₁ ψ₂ : ℝ → ℝ} {h₁ h₂ : ℝ → ℝ → ℝ}
    (hx : x ∈ Icc 0 B)
    (hh₁ : IntervalIntegrable (fun s ↦ h₁ s μ) volume 0 B)
    (hh₂ : IntervalIntegrable (fun s ↦ h₂ s μ) volume 0 B)
    (hh₁_neg : IntervalIntegrable (fun s ↦ h₁ s (-μ)) volume 0 B)
    (hh₂_neg : IntervalIntegrable (fun s ↦ h₂ s (-μ)) volume 0 B) :
    slabMildSol B (fun ν ↦ ψ₁ ν - ψ₂ ν) (fun s ν ↦ h₁ s ν - h₂ s ν) x μ =
      slabMildSol B ψ₁ h₁ x μ - slabMildSol B ψ₂ h₂ x μ := by
  simp_rw [sub_eq_add_neg]
  rw [slabMildSol_add hx hh₁ hh₂.neg hh₁_neg hh₂_neg.neg, slabMildSol_neg]

/-- Nonnegativity of `slabMildSol` on `Icc 0 B` for nonnegative boundary data and source. -/
theorem slabMildSol_nonneg {B x μ : ℝ} {ψ_b : ℝ → ℝ} {h : ℝ → ℝ → ℝ}
    (hx : x ∈ Icc 0 B) (hψ : ∀ ν > 0, 0 ≤ ψ_b ν)
    (hh : ∀ s ∈ Icc 0 B, 0 ≤ h s μ ∧ 0 ≤ h s (-μ)) :
    0 ≤ slabMildSol B ψ_b h x μ := by
  rcases lt_trichotomy 0 μ with hμ | rfl | hμ
  · rw [slabMildSol_of_pos hμ]
    exact add_nonneg (mul_nonneg (hψ μ hμ) (Real.exp_pos _).le)
      (intervalIntegral.integral_nonneg hx.1 fun s hs ↦
        mul_nonneg (mul_nonneg (one_div_nonneg.mpr hμ.le)
          (hh s ⟨hs.1, hs.2.trans hx.2⟩).1) (Real.exp_pos _).le)
  · simpa using (hh x hx).1
  · rw [slabMildSol_of_neg hμ]
    have hν : 0 ≤ -1 / μ := div_nonneg_of_nonpos (by norm_num) hμ.le
    exact add_nonneg (add_nonneg (mul_nonneg (hψ (-μ) (neg_pos.mpr hμ)) (Real.exp_pos _).le)
      (intervalIntegral.integral_nonneg (hx.1.trans hx.2) fun s hs ↦
        mul_nonneg (mul_nonneg hν (hh s hs).2) (Real.exp_pos _).le))
      (intervalIntegral.integral_nonneg hx.2 fun s hs ↦
        mul_nonneg (mul_nonneg hν (hh s ⟨hx.1.trans hs.1, hs.2⟩).1) (Real.exp_pos _).le)

/-- Comparison principle (monotonicity) for `slabMildSol` on `Icc 0 B`. -/
theorem slabMildSol_mono {B x μ : ℝ} {ψ₁ ψ₂ : ℝ → ℝ} {h₁ h₂ : ℝ → ℝ → ℝ}
    (hx : x ∈ Icc 0 B) (hψ : ∀ ν > 0, ψ₁ ν ≤ ψ₂ ν)
    (hh₁ : IntervalIntegrable (fun s ↦ h₁ s μ) volume 0 B)
    (hh₂ : IntervalIntegrable (fun s ↦ h₂ s μ) volume 0 B)
    (hh₁_neg : IntervalIntegrable (fun s ↦ h₁ s (-μ)) volume 0 B)
    (hh₂_neg : IntervalIntegrable (fun s ↦ h₂ s (-μ)) volume 0 B)
    (hh : ∀ s ∈ Icc 0 B, h₁ s μ ≤ h₂ s μ ∧ h₁ s (-μ) ≤ h₂ s (-μ)) :
    slabMildSol B ψ₁ h₁ x μ ≤ slabMildSol B ψ₂ h₂ x μ := by
  rw [← sub_nonneg, ← slabMildSol_sub hx hh₂ hh₁ hh₂_neg hh₁_neg]
  exact slabMildSol_nonneg hx (fun ν hν ↦ sub_nonneg.mpr (hψ ν hν))
    fun s hs ↦ ⟨sub_nonneg.mpr (hh s hs).1, sub_nonneg.mpr (hh s hs).2⟩

/-- Two-sided `[a, γ]` box invariance of `slabMildSol` on `Icc 0 B`. -/
theorem slabMildSol_mem_Icc {B x μ a γ : ℝ} {ψ_b : ℝ → ℝ} {h : ℝ → ℝ → ℝ}
    (hx : x ∈ Icc 0 B) (hψ : ∀ ν > 0, ψ_b ν ∈ Icc a γ)
    (hh_int : IntervalIntegrable (fun s ↦ h s μ) volume 0 B)
    (hh_neg_int : IntervalIntegrable (fun s ↦ h s (-μ)) volume 0 B)
    (hh : ∀ s ∈ Icc 0 B, h s μ ∈ Icc a γ ∧ h s (-μ) ∈ Icc a γ) :
    slabMildSol B ψ_b h x μ ∈ Icc a γ :=
  ⟨by simpa [slabMildSol_const] using slabMildSol_mono (h₁ := fun _ _ ↦ a) hx
        (fun ν hν ↦ (hψ ν hν).1) intervalIntegrable_const hh_int intervalIntegrable_const
        hh_neg_int fun s hs ↦ ⟨(hh s hs).1.1, (hh s hs).2.1⟩,
   by simpa [slabMildSol_const] using slabMildSol_mono (h₂ := fun _ _ ↦ γ) hx
        (fun ν hν ↦ (hψ ν hν).2) hh_int intervalIntegrable_const hh_neg_int
        intervalIntegrable_const fun s hs ↦ ⟨(hh s hs).1.2, (hh s hs).2.2⟩⟩

/-- Factored integrating-factor primitive representation of `slabMildSol B ψ_b h x μ`. -/
theorem slabMildSol_eq_exp_mul_primitive {B : ℝ} {ψ_b : ℝ → ℝ} {h : ℝ → ℝ → ℝ} {x μ : ℝ} :
    slabMildSol B ψ_b h x μ =
      if 0 < μ then
        Real.exp (-x / μ) *
          (ψ_b μ + ∫ s in (0 : ℝ)..x, (1 / μ) * h s μ * Real.exp (s / μ))
      else if μ < 0 then
        Real.exp (-x / μ) *
          (ψ_b (-μ) * Real.exp (2 * B / μ) +
            (∫ s in (0 : ℝ)..B, (-1 / μ) * h s (-μ) * Real.exp ((2 * B - s) / μ)) +
            ∫ s in B..x, (1 / μ) * h s μ * Real.exp (s / μ))
      else h x 0 := by
  rcases lt_trichotomy 0 μ with hpos | rfl | hneg
  · simp only [hpos, ↓reduceIte, slabMildSol_of_pos hpos]
    rw [mul_add]; congr 1
    · ring
    · rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [show -(x - s) / μ = -x / μ + s / μ by ring, Real.exp_add]; ring
  · simp
  · simp only [not_lt.mpr hneg.le, hneg, ↓reduceIte, slabMildSol_of_neg hneg]
    rw [mul_add, mul_add]
    congr 1
    · congr 1
      · rw [show (2 * B - x) / μ = -x / μ + 2 * B / μ by ring, Real.exp_add]; ring
      · rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        rw [show (2 * B - x - s) / μ = -x / μ + (2 * B - s) / μ by ring, Real.exp_add]; ring
    · rw [intervalIntegral.integral_symm x B, ← intervalIntegral.integral_neg,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [show (s - x) / μ = -x / μ + s / μ by ring, Real.exp_add]; ring

theorem slabMildSol_eq_exp_mul_primitive_pos {B : ℝ} {ψ_b : ℝ → ℝ} {h : ℝ → ℝ → ℝ}
    {x μ : ℝ} (hμ : 0 < μ) :
    slabMildSol B ψ_b h x μ =
      Real.exp (-x / μ) * (ψ_b μ + ∫ s in (0 : ℝ)..x, (1 / μ) * h s μ * Real.exp (s / μ)) := by
  rw [slabMildSol_eq_exp_mul_primitive]; simp only [hμ, ↓reduceIte]

theorem hasDerivWithinAt_exp_primitive_Icc {B a C μ : ℝ} {g : ℝ → ℝ}
    (ha : a ∈ Icc 0 B) (hg : ContinuousOn g (Icc 0 B)) {x : ℝ} (hx : x ∈ Icc 0 B) :
    HasDerivWithinAt
      (fun y ↦ Real.exp (-y / μ) * (C + ∫ s in a..y, (1 / μ) * g s * Real.exp (s / μ)))
      ((-1 / μ) * (Real.exp (-x / μ) * (C + ∫ s in a..x, (1 / μ) * g s * Real.exp (s / μ))) +
        (1 / μ) * g x)
      (Icc 0 B) x := by
  let f : ℝ → ℝ := fun s ↦ (1 / μ) * g s * Real.exp (s / μ)
  have hf_cont : ContinuousOn f (Icc 0 B) :=
    (continuousOn_const.mul hg).mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_id.div_const μ))
  have hf_int : IntervalIntegrable f volume a x :=
    (hf_cont.mono (uIcc_subset_Icc ha hx)).intervalIntegrable
  have : Fact (x ∈ Icc 0 B) := ⟨hx⟩
  have hd_int : HasDerivWithinAt (fun y ↦ C + ∫ s in a..y, f s) (f x) (Icc 0 B) x := by
    simpa using (intervalIntegral.integral_hasDerivWithinAt_right hf_int
      (hf_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x)
      (hf_cont x hx)).const_add C
  have hd_exp : HasDerivWithinAt (fun y ↦ Real.exp (-y / μ))
      ((-1 / μ) * Real.exp (-x / μ)) (Icc 0 B) x := by
    simpa [neg_div, mul_comm] using (((hasDerivAt_id x).neg.div_const μ).exp).hasDerivWithinAt
  refine (hd_exp.mul hd_int).congr_deriv ?_
  dsimp [f]
  have hexp : Real.exp (-x / μ) * Real.exp (x / μ) = 1 := by
    rw [← Real.exp_add, show -x / μ + x / μ = 0 by ring, Real.exp_zero]
  linear_combination (1 / μ) * g x * hexp

/-- Within-slab derivative of `x ↦ slabMildSol B ψ_b h x μ` on `Icc 0 B` for `μ ≠ 0`. -/
theorem hasDerivWithinAt_slabMildSol {B : ℝ} {ψ_b : ℝ → ℝ} {h : ℝ → ℝ → ℝ} {x μ : ℝ}
    (hB : 0 < B) (hμ : μ ≠ 0) (hh : ContinuousOn (fun s ↦ h s μ) (Icc 0 B))
    (hx : x ∈ Icc 0 B) :
    HasDerivWithinAt (fun y ↦ slabMildSol B ψ_b h y μ)
      ((-1 / μ) * slabMildSol B ψ_b h x μ + (1 / μ) * h x μ) (Icc 0 B) x := by
  rcases lt_or_gt_of_ne hμ with hneg | hpos
  · let φ : ℝ → ℝ := fun y ↦ Real.exp (-y / μ) *
      (ψ_b (-μ) * Real.exp (2 * B / μ) +
        (∫ s in (0 : ℝ)..B, (-1 / μ) * h s (-μ) * Real.exp ((2 * B - s) / μ)) +
        ∫ s in B..y, (1 / μ) * h s μ * Real.exp (s / μ))
    have hfun : ∀ y, slabMildSol B ψ_b h y μ = φ y := fun y ↦ by
      rw [slabMildSol_eq_exp_mul_primitive]; simp only [not_lt.mpr hneg.le, hneg, ↓reduceIte]; rfl
    rw [hfun x]
    exact (hasDerivWithinAt_exp_primitive_Icc (B := B) (a := B) (μ := μ)
      (C := ψ_b (-μ) * Real.exp (2 * B / μ) +
        ∫ s in (0 : ℝ)..B, (-1 / μ) * h s (-μ) * Real.exp ((2 * B - s) / μ))
      (right_mem_Icc.mpr hB.le) hh hx).congr (fun y _ ↦ hfun y) (hfun x)
  · let φ : ℝ → ℝ := fun y ↦ Real.exp (-y / μ) *
      (ψ_b μ + ∫ s in (0 : ℝ)..y, (1 / μ) * h s μ * Real.exp (s / μ))
    have hfun : ∀ y, slabMildSol B ψ_b h y μ = φ y := fun y ↦ by
      rw [slabMildSol_eq_exp_mul_primitive]; simp only [hpos, ↓reduceIte]; rfl
    rw [hfun x]
    exact (hasDerivWithinAt_exp_primitive_Icc (B := B) (a := 0) (μ := μ) (C := ψ_b μ)
      (left_mem_Icc.mpr hB.le) hh hx).congr (fun y _ ↦ hfun y) (hfun x)

/-- Two-sided derivative of `x ↦ slabMildSol B ψ_b h x μ` on `Ioo 0 B` (`μ ≠ 0`). -/
theorem hasDerivAt_slabMildSol {B : ℝ} {ψ_b : ℝ → ℝ} {h : ℝ → ℝ → ℝ} {x μ : ℝ}
    (hB : 0 < B) (hμ : μ ≠ 0) (hh : ContinuousOn (fun s ↦ h s μ) (Icc 0 B))
    (hx : x ∈ Ioo 0 B) :
    HasDerivAt (fun y ↦ slabMildSol B ψ_b h y μ)
      ((-1 / μ) * slabMildSol B ψ_b h x μ + (1 / μ) * h x μ) x :=
  (hasDerivWithinAt_slabMildSol hB hμ hh (Ioo_subset_Icc_self hx)).hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)

/-- Characteristic ODE on `Icc 0 B`: for `0 < B`, `μ ≠ 0`, and continuous `s ↦ h s μ` on
`Icc 0 B`, `μ * derivWithin (slabMildSol B ψ_b h · μ) (Icc 0 B) x + slabMildSol B ψ_b h x μ =
h x μ`. -/
theorem slabMildSol_char_ode {B : ℝ} {ψ_b : ℝ → ℝ} {h : ℝ → ℝ → ℝ} {x μ : ℝ}
    (hB : 0 < B) (hμ : μ ≠ 0) (hh : ContinuousOn (fun s ↦ h s μ) (Icc 0 B))
    (hx : x ∈ Icc 0 B) :
    μ * derivWithin (fun y ↦ slabMildSol B ψ_b h y μ) (Icc 0 B) x +
      slabMildSol B ψ_b h x μ = h x μ := by
  rw [(hasDerivWithinAt_slabMildSol hB hμ hh hx).derivWithin (uniqueDiffOn_Icc hB x hx)]
  field_simp [hμ]; ring

/-- Fiberwise $C^1$ regularity of `x ↦ slabMildSol B ψ_b h x μ` on `Icc 0 B` (`0 < B`, `μ ≠ 0`). -/
theorem contDiffOn_slabMildSol {B : ℝ} {ψ_b : ℝ → ℝ} {h : ℝ → ℝ → ℝ} {μ : ℝ}
    (hB : 0 < B) (hμ : μ ≠ 0) (hh : ContinuousOn (fun s ↦ h s μ) (Icc 0 B)) :
    ContDiffOn ℝ 1 (fun x ↦ slabMildSol B ψ_b h x μ) (Icc 0 B) := by
  have hs : UniqueDiffOn ℝ (Icc 0 B) := uniqueDiffOn_Icc hB
  rw [contDiffOn_one_iff_derivWithin hs]
  have hdiff : DifferentiableOn ℝ (fun x ↦ slabMildSol B ψ_b h x μ) (Icc 0 B) :=
    fun x hx ↦ (hasDerivWithinAt_slabMildSol hB hμ hh hx).differentiableWithinAt
  exact ⟨hdiff, ((continuousOn_const.mul hdiff.continuousOn).add
    (continuousOn_const.mul hh)).congr fun x hx ↦
    (hasDerivWithinAt_slabMildSol hB hμ hh hx).derivWithin (hs x hx)⟩

theorem exp_mul_const_of_homog_ode {a b μ : ℝ} {δ : ℝ → ℝ} (hab : a ≤ b) (hμ : μ ≠ 0)
    (hδ : ContDiffOn ℝ 1 δ (Icc a b))
    (hode : ∀ x ∈ Ioo a b, μ * derivWithin δ (Icc a b) x + δ x = 0) :
    Real.exp (b / μ) * δ b = Real.exp (a / μ) * δ a := by
  rcases hab.eq_or_lt with rfl | hlt
  · rfl
  · have hs : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hlt
    have hw_cont : ContinuousOn (fun x ↦ Real.exp (x / μ) * δ x) (Icc a b) :=
      (Real.continuous_exp.comp_continuousOn (continuousOn_id.div_const μ)).mul hδ.continuousOn
    have hw_deriv : ∀ x ∈ Ioo a b, HasDerivAt (fun y ↦ Real.exp (y / μ) * δ y) 0 x := by
      intro x hx
      have hδx : HasDerivAt δ (derivWithin δ (Icc a b) x) x :=
        ((((contDiffOn_one_iff_derivWithin hs).mp hδ).1 x
          (Ioo_subset_Icc_self hx)).hasDerivWithinAt).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
      have hexp : HasDerivAt (fun y ↦ Real.exp (y / μ)) ((1 / μ) * Real.exp (x / μ)) x := by
        simpa [one_div, mul_comm] using ((hasDerivAt_id x).div_const μ).exp
      refine (hexp.mul hδx).congr_deriv ?_
      have h0 := hode x hx
      have hlin : derivWithin δ (Icc a b) x = -(δ x / μ) := by
        field_simp [hμ]; linarith
      rw [hlin]; field_simp [hμ]; ring
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hw_cont hw_deriv
      intervalIntegrable_const
    simp only [intervalIntegral.integral_zero] at hsub
    linarith

/-- Uniqueness of fiberwise $C^1([0, B])$ solutions to the slab transport boundary-value problem
with incoming data at $x = 0$ and specular reflection at $x = B$. -/
theorem slabMildSol_unique {B : ℝ} {ψ_b : ℝ → ℝ} {h ψ : ℝ → ℝ → ℝ} (hB : 0 < B)
    (hreg : ∀ μ ≠ 0, ContDiffOn ℝ 1 (fun x ↦ ψ x μ) (Icc 0 B))
    (hode : ∀ μ ≠ 0, ∀ x ∈ Icc 0 B,
      μ * derivWithin (fun y ↦ ψ y μ) (Icc 0 B) x + ψ x μ = h x μ)
    (hzero : ∀ x ∈ Icc 0 B, ψ x 0 = h x 0)
    (hleft : ∀ μ > 0, ψ 0 μ = ψ_b μ)
    (hspec : ∀ μ > 0, ψ B μ = ψ B (-μ)) :
    ∀ x ∈ Icc 0 B, ∀ μ, ψ x μ = slabMildSol B ψ_b h x μ := by
  have hs : UniqueDiffOn ℝ (Icc 0 B) := uniqueDiffOn_Icc hB
  have hh_cont : ∀ μ ≠ 0, ContinuousOn (fun s ↦ h s μ) (Icc 0 B) := fun μ hμ ↦
    ((continuousOn_const.mul ((contDiffOn_one_iff_derivWithin hs).mp (hreg μ hμ)).2).add
      (hreg μ hμ).continuousOn).congr fun x hx ↦ (hode μ hμ x hx).symm
  let δ : ℝ → ℝ → ℝ := fun x μ ↦ ψ x μ - slabMildSol B ψ_b h x μ
  have hδ_const : ∀ μ ≠ 0, ∀ a b, a ∈ Icc 0 B → b ∈ Icc 0 B → a ≤ b →
      Real.exp (b / μ) * δ b μ = Real.exp (a / μ) * δ a μ := by
    intro μ hμ a b ha hb hab
    rcases hab.eq_or_lt with rfl | hlt
    · rfl
    · have hsub : Icc a b ⊆ Icc 0 B := Icc_subset_Icc ha.1 hb.2
      have hδ_reg : ContDiffOn ℝ 1 (fun x ↦ δ x μ) (Icc 0 B) :=
        (hreg μ hμ).sub (contDiffOn_slabMildSol hB hμ (hh_cont μ hμ))
      refine exp_mul_const_of_homog_ode hab hμ (hδ_reg.mono hsub) fun y hy ↦ ?_
      have hd := (((contDiffOn_one_iff_derivWithin hs).mp hδ_reg).1 y
        (hsub (Ioo_subset_Icc_self hy))).hasDerivWithinAt
      rw [(hd.mono hsub).derivWithin (uniqueDiffOn_Icc hlt y (Ioo_subset_Icc_self hy))]
      have hd1 := (((contDiffOn_one_iff_derivWithin hs).mp (hreg μ hμ)).1 y
        (hsub (Ioo_subset_Icc_self hy))).hasDerivWithinAt
      have hd2 := hasDerivWithinAt_slabMildSol (ψ_b := ψ_b) hB hμ (hh_cont μ hμ)
        (hsub (Ioo_subset_Icc_self hy))
      have hsub_d : derivWithin (fun x ↦ δ x μ) (Icc 0 B) y =
          derivWithin (fun x ↦ ψ x μ) (Icc 0 B) y -
            derivWithin (fun x ↦ slabMildSol B ψ_b h x μ) (Icc 0 B) y := by
        rw [hd1.derivWithin (hs y (hsub (Ioo_subset_Icc_self hy))),
          hd2.derivWithin (hs y (hsub (Ioo_subset_Icc_self hy)))]
        exact (hd1.sub hd2).derivWithin (hs y (hsub (Ioo_subset_Icc_self hy)))
      rw [hsub_d]
      linarith [hode μ hμ y (hsub (Ioo_subset_Icc_self hy)),
        slabMildSol_char_ode (ψ_b := ψ_b) hB hμ (hh_cont μ hμ) (hsub (Ioo_subset_Icc_self hy))]
  have pos_zero : ∀ μ > 0, ∀ x ∈ Icc 0 B, δ x μ = 0 := by
    intro μ hμ x hx
    have h0 : Real.exp (x / μ) * δ x μ = 0 := by
      rw [hδ_const μ hμ.ne' 0 x ⟨le_rfl, hB.le⟩ hx hx.1]
      simp [δ, hleft μ hμ, slabMildSol_zero_left hμ]
    exact (mul_eq_zero.mp h0).resolve_left (Real.exp_pos _).ne'
  intro x hx μ
  rcases lt_trichotomy 0 μ with hμ | rfl | hμ
  · exact sub_eq_zero.mp (pos_zero μ hμ x hx)
  · rw [hzero x hx, slabMildSol_zero]
  · have hB0 : δ B μ = 0 := by
      have hsp := slabMildSol_specular B ψ_b h (-μ)
      have hsp2 := hspec (-μ) (neg_pos.mpr hμ)
      rw [neg_neg] at hsp hsp2
      have hposB := pos_zero (-μ) (neg_pos.mpr hμ) B ⟨hB.le, le_rfl⟩
      dsimp [δ] at hposB ⊢
      linarith
    have hx0 : Real.exp (x / μ) * δ x μ = 0 := by
      rw [← hδ_const μ hμ.ne x B hx ⟨hB.le, le_rfl⟩ hx.2, hB0, mul_zero]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hx0).resolve_left (Real.exp_pos _).ne')

/-- Fiberwise spatial continuity of `x ↦ slabMildSol B ψ_b h x μ` on `Icc 0 B` for `μ ≠ 0` when
`s ↦ h s μ` is integrable on `Icc 0 B`. -/
theorem continuousOn_slabMildSol_x_of_integrableOn {B μ : ℝ} {ψ_b : ℝ → ℝ}
    {h : ℝ → ℝ → ℝ} (hμ : μ ≠ 0) (hh : IntegrableOn (fun s ↦ h s μ) (Icc 0 B) volume) :
    ContinuousOn (fun x ↦ slabMildSol B ψ_b h x μ) (Icc 0 B) := by
  by_cases hB : 0 ≤ B
  · have hf : IntegrableOn (fun s ↦ (1 / μ) * h s μ * Real.exp (s / μ)) (uIcc 0 B) volume := by
      rw [uIcc_of_le hB]
      have hcont : ContinuousOn (fun s ↦ (1 / μ) * Real.exp (s / μ)) (Icc 0 B) :=
        (continuous_const.mul (Real.continuous_exp.comp (continuous_id.div_const μ))).continuousOn
      rw [show (fun s ↦ (1 / μ) * h s μ * Real.exp (s / μ)) =
        fun s ↦ ((1 / μ) * Real.exp (s / μ)) * h s μ by ext; ring]
      exact hh.continuousOn_mul hcont isCompact_Icc
    have hexp_cont : ContinuousOn (fun x ↦ Real.exp (-x / μ)) (Icc 0 B) :=
      (Real.continuous_exp.comp (continuous_id.neg.div_const μ)).continuousOn
    rcases lt_or_gt_of_ne hμ with hneg | hpos
    · have hprim : ContinuousOn (fun x ↦ ∫ s in B..x, (1 / μ) * h s μ * Real.exp (s / μ))
          (Icc 0 B) := by
        have hp := (intervalIntegral.continuousOn_primitive_interval_left hf).neg
        rw [uIcc_of_le hB] at hp
        exact hp.congr fun x _ ↦ by dsimp; rw [intervalIntegral.integral_symm B x, neg_neg]
      refine (hexp_cont.mul ((continuousOn_const (c := ψ_b (-μ) * Real.exp (2 * B / μ) +
        ∫ s in (0 : ℝ)..B, (-1 / μ) * h s (-μ) * Real.exp ((2 * B - s) / μ))).add hprim)).congr
        fun x _ ↦ ?_
      rw [slabMildSol_eq_exp_mul_primitive]; simp only [not_lt.mpr hneg.le, hneg, ↓reduceIte]; rfl
    · have hprim : ContinuousOn (fun x ↦ ∫ s in (0 : ℝ)..x, (1 / μ) * h s μ * Real.exp (s / μ))
          (Icc 0 B) := by
        have hp := intervalIntegral.continuousOn_primitive_interval hf
        rwa [uIcc_of_le hB] at hp
      refine (hexp_cont.mul ((continuousOn_const (c := ψ_b μ)).add hprim)).congr fun x _ ↦ ?_
      rw [slabMildSol_eq_exp_mul_primitive]; simp only [hpos, ↓reduceIte]; rfl
  · rw [Icc_eq_empty hB]; exact continuousOn_empty _

private theorem exists_stronglyMeasurable_slabMildSol {B : ℝ} {ψ_b : ℝ → ℝ} {h : ℝ → ℝ → ℝ}
    (hψ : AEStronglyMeasurable ψ_b (volume.restrict (Ioc 0 1)))
    (hh : AEStronglyMeasurable (Function.uncurry h)
      ((volume.restrict (Icc 0 B)).prod (volume.restrict (Icc (-1) 1)))) :
    ∃ G : ℝ × ℝ → ℝ, StronglyMeasurable G ∧
      ∀ᵐ μ ∂(volume.restrict (Ioo (-1 : ℝ) 1)), ∀ x ∈ Icc 0 B,
        slabMildSol B ψ_b h x μ = G (x, μ) := by
  let ψ₀ : ℝ → ℝ := (Ioc 0 1).indicator ψ_b
  let H : ℝ × ℝ → ℝ := (Icc 0 B ×ˢ Icc (-1) 1).indicator (Function.uncurry h)
  have hψ₀ : AEStronglyMeasurable ψ₀ volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_Ioc).mpr hψ
  have hH : AEStronglyMeasurable H (volume.prod volume) :=
    (aestronglyMeasurable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).mpr
      (by rwa [Measure.prod_restrict] at hh)
  let ψ' : ℝ → ℝ := hψ₀.mk ψ₀; let H' : ℝ × ℝ → ℝ := hH.mk H
  have hm_ψ : Measurable ψ' := hψ₀.stronglyMeasurable_mk.measurable
  have hm_H : Measurable H' := hH.stronglyMeasurable_mk.measurable
  have hker : ∀ (S : Set ((ℝ × ℝ) × ℝ)) (c : ℝ) (g e : (ℝ × ℝ) × ℝ → ℝ),
      MeasurableSet S → Measurable g → Measurable e →
      StronglyMeasurable (fun p : ℝ × ℝ ↦
        ∫ s, S.indicator (fun q ↦ (c / q.1.2) * g q * Real.exp (e q)) (p, s)) :=
    fun S c g e hS hg he ↦ (((((measurable_const.div (measurable_snd.comp measurable_fst)).mul
      hg).mul (Real.measurable_exp.comp he)).indicator hS).stronglyMeasurable).integral_prod_right'
  let S_pos : Set ((ℝ × ℝ) × ℝ) := {q | 0 < q.2 ∧ q.2 ≤ q.1.1}
  let S_full : Set ((ℝ × ℝ) × ℝ) := {q | 0 < q.2 ∧ q.2 ≤ B}
  let S_neg : Set ((ℝ × ℝ) × ℝ) := {q | q.1.1 < q.2 ∧ q.2 ≤ B}
  let G_pos : ℝ × ℝ → ℝ := fun p ↦ ψ' p.2 * Real.exp (-p.1 / p.2) +
    ∫ s, S_pos.indicator (fun q ↦ (1 / q.1.2) * H' (q.2, q.1.2) *
      Real.exp (-(q.1.1 - q.2) / q.1.2)) (p, s)
  let G_neg : ℝ × ℝ → ℝ := fun p ↦ ψ' (-p.2) * Real.exp ((2 * B - p.1) / p.2) +
    (∫ s, S_full.indicator (fun q ↦ (-1 / q.1.2) * H' (q.2, -q.1.2) *
      Real.exp ((2 * B - q.1.1 - q.2) / q.1.2)) (p, s)) +
    ∫ s, S_neg.indicator (fun q ↦ (-1 / q.1.2) * H' (q.2, q.1.2) *
      Real.exp ((q.2 - q.1.1) / q.1.2)) (p, s)
  have hm_Gpos : StronglyMeasurable G_pos :=
    ((hm_ψ.comp measurable_snd).mul
      (Real.measurable_exp.comp (measurable_fst.neg.div measurable_snd))).stronglyMeasurable.add
      (hker S_pos 1 _ _ ((measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst)))
        (hm_H.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
        ((((measurable_fst.comp measurable_fst).sub measurable_snd).neg).div
          (measurable_snd.comp measurable_fst)))
  have hm_Gneg : StronglyMeasurable G_neg :=
    (((hm_ψ.comp measurable_snd.neg).mul (Real.measurable_exp.comp
        ((measurable_const.sub measurable_fst).div measurable_snd))).stronglyMeasurable.add
      (hker S_full (-1) _ _ ((measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_le measurable_snd measurable_const))
        (hm_H.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst).neg))
        (((measurable_const.sub (measurable_fst.comp measurable_fst)).sub measurable_snd).div
          (measurable_snd.comp measurable_fst)))).add
      (hker S_neg (-1) _ _ ((measurableSet_lt (measurable_fst.comp measurable_fst)
          measurable_snd).inter (measurableSet_le measurable_snd measurable_const))
        (hm_H.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
        ((measurable_snd.sub (measurable_fst.comp measurable_fst)).div
          (measurable_snd.comp measurable_fst)))
  classical
  refine ⟨{p : ℝ × ℝ | 0 < p.2}.piecewise G_pos G_neg,
    hm_Gpos.piecewise (measurableSet_lt measurable_const measurable_snd) hm_Gneg, ?_⟩
  have hae_H_pos : ∀ᵐ μ : ℝ ∂volume, ∀ᵐ s : ℝ ∂volume, H (s, μ) = H' (s, μ) :=
    Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp hH.ae_eq_mk)
  have hmp_neg : MeasurePreserving Neg.neg (volume : Measure ℝ) (volume : Measure ℝ) :=
    Measure.measurePreserving_neg volume
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae (ae_iff.mpr (by simp) : ∀ᵐ μ : ℝ ∂volume, μ ≠ 0),
      ae_restrict_of_ae hψ₀.ae_eq_mk,
      ae_restrict_of_ae (hmp_neg.quasiMeasurePreserving.ae_eq_comp hψ₀.ae_eq_mk),
      ae_restrict_of_ae hae_H_pos,
      ae_restrict_of_ae (hmp_neg.quasiMeasurePreserving.ae hae_H_pos)]
    with μ hμ hμ0 hψ_eq hψn_eq hHp hHn x hx
  have hind_eq : ∀ (a b c : ℝ) (ha : 0 ≤ a) (hb : b ≤ B) (ν : ℝ) (hν : ν ∈ Icc (-1 : ℝ) 1)
      (hae_s : ∀ᵐ s : ℝ ∂volume, H (s, ν) = H' (s, ν)) (e : ℝ → ℝ),
      ∫ s in Ioc a b, (c / μ) * h s ν * Real.exp (e s) =
        ∫ s, (Ioc a b).indicator (fun s ↦ (c / μ) * H' (s, ν) * Real.exp (e s)) s := by
    intro a b c ha hb ν hν hae_s e; rw [integral_indicator measurableSet_Ioc]
    refine setIntegral_congr_ae measurableSet_Ioc (hae_s.mono fun s hs_eq hs_mem ↦ ?_)
    have hm : (s, ν) ∈ Icc 0 B ×ˢ Icc (-1) 1 := ⟨⟨ha.trans hs_mem.1.le, hs_mem.2.trans hb⟩, hν⟩
    rw [show h s ν = H' (s, ν) from by rw [← hs_eq]; dsimp only [H]; rw [indicator_of_mem hm]; rfl]
  rcases lt_or_gt_of_ne hμ0 with hneg | hpos
  · rw [piecewise_eq_of_notMem _ _ _ (not_lt.mpr hneg.le), slabMildSol_of_neg hneg,
      intervalIntegral.integral_of_le (hx.1.trans hx.2), intervalIntegral.integral_of_le hx.2]
    dsimp only [G_neg]
    change ψ₀ (-μ) = ψ' (-μ) at hψn_eq
    rw [show ψ_b (-μ) = ψ' (-μ) from by
        rw [← hψn_eq]
        exact (indicator_of_mem (s := Ioc (0 : ℝ) 1)
          ⟨neg_pos.mpr hneg, by linarith [hμ.1]⟩ ψ_b).symm,
      hind_eq 0 B (-1) le_rfl le_rfl (-μ) ⟨by linarith [hμ.2], by linarith [hμ.1]⟩ hHn _,
      hind_eq x B (-1) hx.1 le_rfl μ ⟨hμ.1.le, hμ.2.le⟩ hHp _]; rfl
  · rw [piecewise_eq_of_mem _ _ _ hpos, slabMildSol_of_pos hpos,
      intervalIntegral.integral_of_le hx.1]
    dsimp only [G_pos]
    change ψ₀ μ = ψ' μ at hψ_eq
    rw [show ψ_b μ = ψ' μ from by
        rw [← hψ_eq]
        exact (indicator_of_mem (s := Ioc (0 : ℝ) 1) ⟨hpos, hμ.2.le⟩ ψ_b).symm,
      hind_eq 0 x 1 le_rfl hx.2 μ ⟨hμ.1.le, hμ.2.le⟩ hHp _]; rfl

/-- Angular a.e.-strong measurability of `μ ↦ slabMildSol B ψ_b h x μ` on `Ioo (-1) 1` for
`x ∈ Icc 0 B`, measurable incoming data `ψ_b`, and jointly measurable source `h`. -/
theorem aestronglyMeasurable_slabMildSol {B x : ℝ} {ψ_b : ℝ → ℝ} {h : ℝ → ℝ → ℝ}
    (hx : x ∈ Icc 0 B) (hψ : AEStronglyMeasurable ψ_b (volume.restrict (Ioc 0 1)))
    (hh : AEStronglyMeasurable (Function.uncurry h)
      ((volume.restrict (Icc 0 B)).prod (volume.restrict (Icc (-1) 1)))) :
    AEStronglyMeasurable (slabMildSol B ψ_b h x) (volume.restrict (Ioo (-1 : ℝ) 1)) := by
  obtain ⟨G, hG, hae⟩ := exists_stronglyMeasurable_slabMildSol hψ hh
  refine (hG.comp_measurable ((measurable_const (a := x)).prodMk
    measurable_id)).aestronglyMeasurable.congr ?_
  filter_upwards [hae] with μ hμ using (hμ x hx).symm

/-- Joint a.e.-strong measurability of `(x, μ) ↦ slabMildSol B ψ_b h x μ` on
`Icc 0 B × Ioo (-1) 1`. -/
theorem aestronglyMeasurable_uncurry_slabMildSol {B : ℝ} {ψ_b : ℝ → ℝ} {h : ℝ → ℝ → ℝ}
    (hψ : AEStronglyMeasurable ψ_b (volume.restrict (Ioc 0 1)))
    (hh : AEStronglyMeasurable (Function.uncurry h)
      ((volume.restrict (Icc 0 B)).prod (volume.restrict (Icc (-1) 1)))) :
    AEStronglyMeasurable (fun p : ℝ × ℝ ↦ slabMildSol B ψ_b h p.1 p.2)
      ((volume.restrict (Icc 0 B)).prod (volume.restrict (Ioo (-1 : ℝ) 1))) := by
  obtain ⟨G, hG, hae⟩ := exists_stronglyMeasurable_slabMildSol hψ hh
  refine hG.aestronglyMeasurable.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc),
    Measure.quasiMeasurePreserving_snd.ae hae] with p hp1 hp2 using (hp2 p.1 hp1).symm

/-- Pointwise $L^\infty$ bound `|slabMildSol B ψ_b h x μ| ≤ M` on `Icc 0 B × Ioo (-1) 1` when
`|ψ_b| ≤ M` on `Ioc 0 1` and `|h · (±μ)| ≤ M` on `Icc 0 B`. -/
theorem abs_slabMildSol_le {B x μ M : ℝ} {ψ_b : ℝ → ℝ} {h : ℝ → ℝ → ℝ}
    (hx : x ∈ Icc 0 B) (hμ : μ ∈ Ioo (-1 : ℝ) 1) (hM : 0 ≤ M)
    (hψ : ∀ ν ∈ Ioc (0 : ℝ) 1, |ψ_b ν| ≤ M)
    (hh_int : IntervalIntegrable (fun s ↦ h s μ) volume 0 B)
    (hh_neg_int : IntervalIntegrable (fun s ↦ h s (-μ)) volume 0 B)
    (hh : ∀ s ∈ Icc 0 B, |h s μ| ≤ M ∧ |h s (-μ)| ≤ M) :
    |slabMildSol B ψ_b h x μ| ≤ M := by
  have hcongr : slabMildSol B ψ_b h x μ = slabMildSol B ((Ioc 0 1).indicator ψ_b) h x μ := by
    rcases lt_trichotomy 0 μ with hpos | rfl | hneg
    · rw [slabMildSol_of_pos hpos, slabMildSol_of_pos hpos,
        indicator_of_mem (s := Ioc (0 : ℝ) 1) ⟨hpos, hμ.2.le⟩]
    · simp
    · rw [slabMildSol_of_neg hneg, slabMildSol_of_neg hneg,
        indicator_of_mem (s := Ioc (0 : ℝ) 1) ⟨neg_pos.mpr hneg, by linarith [hμ.1]⟩]
  rw [hcongr]
  refine abs_le.mpr (slabMildSol_mem_Icc hx (fun ν _ ↦ ?_) hh_int hh_neg_int
    fun s hs ↦ ⟨abs_le.mp (hh s hs).1, abs_le.mp (hh s hs).2⟩)
  by_cases hν1 : ν ∈ Ioc (0 : ℝ) 1
  · rw [indicator_of_mem hν1]; exact abs_le.mp (hψ ν hν1)
  · rw [indicator_of_notMem hν1]; exact ⟨neg_nonpos.mpr hM, hM⟩

private theorem continuousOn_weighted_slabMildSol {B : ℝ} {ψ_b w : ℝ → ℝ} {h : ℝ → ℝ → ℝ}
    (hw : ContinuousOn w (Icc (-1) 1))
    (hψ_meas : AEStronglyMeasurable ψ_b (volume.restrict (Ioc 0 1)))
    (hψ_bdd : ∃ M, ∀ μ ∈ Ioc (0 : ℝ) 1, |ψ_b μ| ≤ M)
    (hh : ContinuousOn (Function.uncurry h) (Icc 0 B ×ˢ Icc (-1) 1)) :
    ContinuousOn (fun x ↦ slabAngleAvg (fun μ ↦ w μ * slabMildSol B ψ_b h x μ)) (Icc 0 B) := by
  by_cases hB : 0 ≤ B
  · obtain ⟨M₁, hM₁⟩ := hψ_bdd
    obtain ⟨M₂, hM₂⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hh
    obtain ⟨Mw, hMw⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
    set M : ℝ := max (|M₁|) (|M₂|)
    have hh_meas : AEStronglyMeasurable (Function.uncurry h)
        ((volume.restrict (Icc 0 B)).prod (volume.restrict (Icc (-1) 1))) := by
      rw [Measure.prod_restrict]
      exact hh.aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Icc)
    have hdom : ContinuousOn
        (fun x ↦ ∫ μ in Ioo (-1 : ℝ) 1, w μ * slabMildSol B ψ_b h x μ) (Icc 0 B) := by
      refine continuousOn_of_dominated ?_ ?_
        (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := |Mw| * M)) ?_
      · intro x hx
        exact ((hw.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).mul
          (aestronglyMeasurable_slabMildSol hx hψ_meas hh_meas)
      · intro x hx
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with μ hμ
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul ((hMw μ ⟨hμ.1.le, hμ.2.le⟩).trans (le_abs_self Mw))
          (abs_slabMildSol_le hx hμ (le_max_of_le_left (abs_nonneg M₁))
            (fun ν hν ↦ (hM₁ ν hν).trans ((le_abs_self M₁).trans (le_max_left _ _)))
            ((hh.comp (ContinuousOn.prodMk continuousOn_id continuousOn_const)
              fun s hs ↦ ⟨hs, ⟨hμ.1.le, hμ.2.le⟩⟩).intervalIntegrable_of_Icc hB)
            ((hh.comp (ContinuousOn.prodMk continuousOn_id continuousOn_const)
              fun s hs ↦ ⟨hs, ⟨by linarith [hμ.2], by linarith [hμ.1]⟩⟩).intervalIntegrable_of_Icc
              hB)
            fun s hs ↦ ⟨(hM₂ (s, μ) ⟨hs, ⟨hμ.1.le, hμ.2.le⟩⟩).trans
                ((le_abs_self M₂).trans (le_max_right _ _)),
              (hM₂ (s, -μ) ⟨hs, ⟨by linarith [hμ.2], by linarith [hμ.1]⟩⟩).trans
                ((le_abs_self M₂).trans (le_max_right _ _))⟩)
          (abs_nonneg _) (abs_nonneg Mw)
      · have hae0 : ∀ᵐ μ : ℝ ∂volume, μ ≠ 0 := ae_iff.mpr (by simp)
        filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hae0] with μ hμ hμ0
        exact continuousOn_const.mul (continuousOn_slabMildSol_x_of_integrableOn hμ0
          ((hh.comp (ContinuousOn.prodMk continuousOn_id continuousOn_const)
            fun s hs ↦ ⟨hs, ⟨hμ.1.le, hμ.2.le⟩⟩).integrableOn_Icc))
    simpa [slabAngleAvg_eq_setIntegral_Ioo] using hdom
  · rw [Icc_eq_empty hB]; exact continuousOn_empty _

/-- Spatial continuity of `x ↦ slabAngleAvg (slabMildSol B ψ_b h x)` on `Icc 0 B` for bounded
measurable incoming data `ψ_b` on `(0, 1]` and continuous source `h` on `[0, B] × [-1, 1]`. -/
theorem continuousOn_slabAngleAvg_slabMildSol {B : ℝ} {ψ_b : ℝ → ℝ} {h : ℝ → ℝ → ℝ}
    (hψ_meas : AEStronglyMeasurable ψ_b (volume.restrict (Ioc 0 1)))
    (hψ_bdd : ∃ M, ∀ μ ∈ Ioc (0 : ℝ) 1, |ψ_b μ| ≤ M)
    (hh : ContinuousOn (Function.uncurry h) (Icc 0 B ×ˢ Icc (-1) 1)) :
    ContinuousOn (fun x ↦ slabAngleAvg (slabMildSol B ψ_b h x)) (Icc 0 B) := by
  simpa using
    continuousOn_weighted_slabMildSol continuousOn_const hψ_meas hψ_bdd hh (w := fun _ ↦ 1)

/-- Spatial continuity of `x ↦ slabFlux (slabMildSol B ψ_b h x)` on `Icc 0 B` for bounded
measurable incoming data `ψ_b` on `(0, 1]` and continuous source `h` on `[0, B] × [-1, 1]`. -/
theorem continuousOn_slabFlux_slabMildSol {B : ℝ} {ψ_b : ℝ → ℝ} {h : ℝ → ℝ → ℝ}
    (hψ_meas : AEStronglyMeasurable ψ_b (volume.restrict (Ioc 0 1)))
    (hψ_bdd : ∃ M, ∀ μ ∈ Ioc (0 : ℝ) 1, |ψ_b μ| ≤ M)
    (hh : ContinuousOn (Function.uncurry h) (Icc 0 B ×ˢ Icc (-1) 1)) :
    ContinuousOn (fun x ↦ slabFlux (slabMildSol B ψ_b h x)) (Icc 0 B) := by
  simpa [slabFlux_def, ← slabAngleAvg_def] using
    continuousOn_weighted_slabMildSol continuousOn_id hψ_meas hψ_bdd hh

end SlabMildSol

/-! ### 3. Concrete witnesses and grazing-angle sharpness -/

section WitnessesAndSharpness

private theorem integrable_of_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (C : ℝ) (hf : AEStronglyMeasurable f μ)
    (hb : ∀ᵐ x ∂μ, |f x| ≤ C) : Integrable f μ :=
  (integrable_const (|C|)).mono' hf (hb.mono fun x hx ↦ by
    rw [Real.norm_eq_abs]; exact hx.trans (le_abs_self C))

/-- Non-vacuity witness: on $[0, 1]$ with incoming data $\psi_b = 1$ and zero interior source,
the left-boundary radiative flux is strictly positive while the right-boundary radiative flux
vanishes by specular reflection. -/
theorem slabFlux_slabMildSol_witness :
    0 < slabFlux (slabMildSol 1 (fun _ ↦ 1) (fun _ _ ↦ 0) 0) ∧
      slabFlux (slabMildSol 1 (fun _ ↦ 1) (fun _ _ ↦ 0) 1) = 0 := by
  have : Fact (volume (Ioo (-1 : ℝ) 1) < ⊤) := ⟨measure_Ioo_lt_top⟩
  have : Fact (volume (Ioc (0 : ℝ) 1) < ⊤) := ⟨measure_Ioc_lt_top⟩
  refine ⟨?_, slabFlux_eq_zero_of_even fun μ _ ↦ by rw [slabMildSol_specular 1 _ _ (-μ), neg_neg]⟩
  have hcont_flux : IntervalIntegrable
      (fun μ ↦ μ * slabMildSol 1 (fun _ ↦ 1) (fun _ _ ↦ 0) 0 μ) volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr
      (integrable_of_bdd 1 (measurable_id.aestronglyMeasurable.mul
        (aestronglyMeasurable_slabMildSol ⟨le_rfl, zero_le_one⟩ aestronglyMeasurable_const
          aestronglyMeasurable_zero))
        ((ae_restrict_mem measurableSet_Ioo).mono fun μ hμ ↦ by
          rw [abs_mul]; have hμ1 : |μ| ≤ 1 := abs_le.mpr ⟨hμ.1.le, hμ.2.le⟩
          have hψ1 := abs_slabMildSol_le (B := 1) (ψ_b := fun _ ↦ 1) (h := fun _ _ ↦ 0)
            ⟨le_rfl, zero_le_one⟩ hμ zero_le_one (fun _ _ ↦ by norm_num)
            intervalIntegrable_const intervalIntegrable_const (fun _ _ ↦ ⟨by norm_num, by norm_num⟩)
          nlinarith [abs_nonneg μ]))
  rw [slabFlux_eq_pos_sub_neg hcont_flux]
  have hpos_int : (∫ μ in (0 : ℝ)..1, μ * slabMildSol 1 (fun _ ↦ 1) (fun _ _ ↦ 0) 0 μ) = 1 / 2 := by
    rw [show (∫ μ in (0 : ℝ)..1, μ * slabMildSol 1 (fun _ ↦ 1) (fun _ _ ↦ 0) 0 μ) =
        ∫ μ in (0 : ℝ)..1, μ ^ 1 by
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
      exact setIntegral_congr_fun measurableSet_Ioc fun μ hμ ↦ by
        rw [slabMildSol_zero_left hμ.1]; ring, integral_pow]; norm_num
  have hneg_int : ∫ μ in (0 : ℝ)..1, μ * slabMildSol 1 (fun _ ↦ 1) (fun _ _ ↦ 0) 0 (-μ) ≤
      (1 / 2) * Real.exp (-2) := by
    have heq : (∫ μ in (0 : ℝ)..1, μ * slabMildSol 1 (fun _ ↦ 1) (fun _ _ ↦ 0) 0 (-μ)) =
        ∫ μ in Ioc (0 : ℝ) 1, μ * Real.exp (-2 / μ) := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      refine setIntegral_congr_fun measurableSet_Ioc fun μ hμ ↦ ?_
      rw [slabMildSol_of_neg (neg_lt_zero.mpr hμ.1)]
      simp only [mul_zero, zero_mul, intervalIntegral.integral_zero, add_zero, one_mul]
      congr 2; ring
    have hdom : (∫ μ in Ioc (0 : ℝ) 1, μ * Real.exp (-2 / μ)) ≤
        ∫ μ in Ioc (0 : ℝ) 1, μ * Real.exp (-2) := by
      refine setIntegral_mono_on ?_ (continuous_id.mul continuous_const).integrableOn_Ioc
        measurableSet_Ioc fun μ hμ ↦ mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr ((div_le_iff₀ hμ.1).mpr (by nlinarith [hμ.2]))) hμ.1.le
      exact integrable_of_bdd 1
        (measurable_id.mul (Real.measurable_exp.comp
          (measurable_const.div measurable_id))).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioc).mono fun μ hμ ↦ by
          rw [abs_mul, abs_of_pos hμ.1, abs_of_pos (Real.exp_pos _)]
          have he1 : Real.exp (-2 / μ) ≤ 1 := Real.exp_le_one_iff.mpr
            (div_nonpos_of_nonpos_of_nonneg (by norm_num) hμ.1.le)
          nlinarith [hμ.2, Real.exp_pos (-2 / μ)])
    have hrhs : (∫ μ in Ioc (0 : ℝ) 1, μ * Real.exp (-2)) = (1 / 2) * Real.exp (-2) := by
      rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_mul_const,
        show (fun μ : ℝ ↦ μ) = fun μ ↦ μ ^ 1 by ext; ring, integral_pow]; norm_num
    linarith [heq, hdom, hrhs]
  linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-2 : ℝ) < 0)]

/-- Grazing-angle jump from the outgoing side: for `B > 0`, as `ν → 0⁺`,
`slabMildSol B (fun _ ↦ 1) (fun _ _ ↦ 0) 0 (-ν) = exp (-2 * B / ν) → 0`, whereas
`slabMildSol B (fun _ ↦ 1) (fun _ _ ↦ 0) 0 ν = 1` for every `ν > 0`. -/
theorem tendsto_slabMildSol_grazing_neg {B : ℝ} (hB : 0 < B) :
    Tendsto (fun ν ↦ slabMildSol B (fun _ ↦ 1) (fun _ _ ↦ 0) 0 (-ν)) (𝓝[>] 0) (𝓝 0) := by
  have hlin : Tendsto (fun ν : ℝ ↦ (-2 * B) * ν⁻¹) (𝓝[>] 0) atBot :=
    tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg (by linarith)
  refine (Real.tendsto_exp_atBot.comp hlin).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ν (hν : 0 < ν)
  dsimp
  rw [slabMildSol_of_neg (neg_lt_zero.mpr hν)]
  simp only [mul_zero, zero_mul, intervalIntegral.integral_zero, add_zero, one_mul]
  congr 1; ring

/-- Failure of joint continuity of `slabMildSol` within `[0, B] × [-1, 1]` at the grazing left
boundary point `(0, 0)` even for smooth constant data `ψ_b = 1` and `h = 0` (`B > 0`). -/
theorem not_continuousWithinAt_slabMildSol_grazing {B : ℝ} (hB : 0 < B) :
    ¬ ContinuousWithinAt
      (fun p : ℝ × ℝ ↦ slabMildSol B (fun _ ↦ 1) (fun _ _ ↦ 0) p.1 p.2)
      (Icc 0 B ×ˢ Icc (-1) 1) (0, 0) := by
  intro hcont
  let pseq : ℕ → ℝ × ℝ := fun n ↦ (0, 1 / ((n : ℝ) + 1))
  have hp_mem : ∀ n, pseq n ∈ Icc 0 B ×ˢ Icc (-1) 1 := fun n ↦
    ⟨⟨le_rfl, hB.le⟩, le_trans (by norm_num : (-1 : ℝ) ≤ 0) (by positivity),
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)⟩
  have hp_nhds : Tendsto pseq atTop (𝓝[Icc 0 B ×ˢ Icc (-1) 1] (0, 0)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_const_nhds.prodMk_nhds tendsto_one_div_add_atTop_nhds_zero_nat,
        Filter.Eventually.of_forall hp_mem⟩
  have hval := hcont.tendsto.comp hp_nhds
  have heq1 : (fun n ↦ slabMildSol B (fun _ ↦ 1) (fun _ _ ↦ 0) (pseq n).1 (pseq n).2) =
      fun _ ↦ (1 : ℝ) := funext fun n ↦
    slabMildSol_zero_left (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
  have hlim1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 (0 : ℝ)) := by
    simp only [Function.comp_def, heq1, slabMildSol_zero] at hval; exact hval
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim1)

/-- Failure of joint `ContinuousOn` of `slabMildSol` on `[0, B] × [-1, 1]` for `B > 0`. -/
theorem not_continuousOn_slabMildSol_grazing {B : ℝ} (hB : 0 < B) :
    ¬ ContinuousOn
      (fun p : ℝ × ℝ ↦ slabMildSol B (fun _ ↦ 1) (fun _ _ ↦ 0) p.1 p.2)
      (Icc 0 B ×ˢ Icc (-1) 1) :=
  fun hcont ↦ not_continuousWithinAt_slabMildSol_grazing hB
    (hcont (0, 0) ⟨⟨le_rfl, hB.le⟩, by norm_num, by norm_num⟩)

/-- Failure of joint `ContDiffOn ℝ n` regularity of `slabMildSol` on `[0, B] × [-1, 1]` (`B > 0`)
for every smoothness order `n`. -/
theorem not_contDiffOn_slabMildSol_grazing {B : ℝ} (hB : 0 < B) (n : WithTop ℕ∞) :
    ¬ ContDiffOn ℝ n
      (fun p : ℝ × ℝ ↦ slabMildSol B (fun _ ↦ 1) (fun _ _ ↦ 0) p.1 p.2)
      (Icc 0 B ×ˢ Icc (-1) 1) :=
  fun hdiff ↦ not_continuousOn_slabMildSol_grazing hB hdiff.continuousOn

end WitnessesAndSharpness

end KineticTransport

end
end
