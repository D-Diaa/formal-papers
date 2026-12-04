/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.HeatKernel.PlanarLaplace
public import PaperLib.Analysis.PDE.HeatKernel.Smoothing

import TauCeti.Analysis.PDE.HeatKernel.Smoothing

/-!
# Planar Chemotactic Drift and Divergence-Heat Operators

This module defines the planar Newtonian drift kernel, chemoattractant gradient convolution, and
integrated-by-parts divergence-heat propagator underlying the two-dimensional parabolic–elliptic
Patlak–Keller–Segel chemotaxis system on `EuclideanSpace ℝ (Fin 2)`:
$$\partial_t n = \Delta n - \nabla \cdot (n \nabla c), \qquad (-\Delta) c = n.$$

## Main declarations

* `PatlakKellerSegel.planarDriftKernel`: the planar Newtonian gradient kernel
  $-(2\pi \|x\|^2)^{-1} x$ for $-\Delta c = n$ (`0` at `0`), with symmetry, norm, measurability,
  and off-origin continuity lemmas (`planarDriftKernel_zero`, `planarDriftKernel_neg`,
  `norm_planarDriftKernel`, `measurable_planarDriftKernel`, `continuousOn_planarDriftKernel`).
* `PatlakKellerSegel.chemotacticGrad`: the chemoattractant gradient
  $\nabla c(x) = \int_{\mathbb{R}^2} u(y)\, \mathrm{planarDriftKernel}(x - y)\,\mathrm{d}y$,
  with zero evaluation and translation covariance (`chemotacticGrad_zero_fun`,
  `chemotacticGrad_translate`).
* `PatlakKellerSegel.heatDivConvolution`: the integrated-by-parts divergence-heat operator
  $e^{\tau\Delta} \nabla \cdot F(x) = \int_{\mathbb{R}^2} D K_\tau(x - y)(F(y))\,\mathrm{d}y$,
  with zero evaluation, inner-product formula, and translation covariance
  (`heatDivConvolution_zero_fun`, `heatDivConvolution_eq_integral_inner`,
  `heatDivConvolution_translate`).
* `PatlakKellerSegel.norm_fderiv_heatKernel_le`,
  `PatlakKellerSegel.norm_fderiv_heatKernel_sub_le`,
  `PatlakKellerSegel.norm_heatDivConvolution_le`,
  `PatlakKellerSegel.integrable_fderiv_heatKernel_sub`,
  `PatlakKellerSegel.memLp_fderiv_heatKernel`,
  `PatlakKellerSegel.integrable_fderiv_heatKernel_sub_of_memLp`:
  pointwise Gaussian gradient bounds, $(4\pi\tau^{3/2})^{-1}\|F\|_{L^1}$ estimate for
  `heatDivConvolution`, $L^{q'}$ membership of `fderiv ℝ (heatKernel τ)`, and $L^1$/$L^q$
  integrability of `y ↦ fderiv ℝ (heatKernel τ) (x - y) (F y)`.
-/

public section

noncomputable section

namespace PatlakKellerSegel

open Filter MeasureTheory Module Real Set Topology TauCeti
open scoped Convolution ENNReal InnerProductSpace NNReal

/-! ### Chemotactic Drift Kernel and Divergence-Heat Convolution -/

section Operators

/-- Planar Newtonian gradient kernel `-(2 * π * ‖x‖ ^ 2)⁻¹ • x` on `EuclideanSpace ℝ (Fin 2)`
satisfying `∇(-(2π)⁻¹ log ‖x‖) = planarDriftKernel x` away from `0` (and `0` at `0`). -/
def planarDriftKernel (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (-(2 * π * ‖x‖ ^ 2)⁻¹) • x

theorem planarDriftKernel_def (x : EuclideanSpace ℝ (Fin 2)) :
    planarDriftKernel x = (-(2 * π * ‖x‖ ^ 2)⁻¹) • x := by rfl

@[simp, grind =]
theorem planarDriftKernel_zero : planarDriftKernel 0 = 0 := by
  simp [planarDriftKernel]

@[simp, grind =]
theorem planarDriftKernel_neg (x : EuclideanSpace ℝ (Fin 2)) :
    planarDriftKernel (-x) = -planarDriftKernel x := by
  simp [planarDriftKernel, norm_neg, smul_neg]

/-- Norm of `planarDriftKernel x` for `x ≠ 0`: `(2 * π * ‖x‖)⁻¹`. -/
theorem norm_planarDriftKernel {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    ‖planarDriftKernel x‖ = (2 * π * ‖x‖)⁻¹ := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [planarDriftKernel, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (inv_nonneg.mpr (by positivity))]
  have hpi : π ≠ 0 := pi_ne_zero
  have hxne : ‖x‖ ≠ 0 := hxpos.ne'
  field_simp

/-- Measurability of `planarDriftKernel`. -/
theorem measurable_planarDriftKernel : Measurable planarDriftKernel := by
  unfold planarDriftKernel
  fun_prop

/-- Continuity of `planarDriftKernel` away from the origin. -/
theorem continuousOn_planarDriftKernel :
    ContinuousOn planarDriftKernel {(0 : EuclideanSpace ℝ (Fin 2))}ᶜ := by
  have hf : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ -(2 * π * ‖x‖ ^ 2)⁻¹)
      {(0 : EuclideanSpace ℝ (Fin 2))}ᶜ := by
    refine ContinuousOn.neg ?_
    refine ContinuousOn.inv₀
      (continuous_const.mul (continuous_norm.pow 2)).continuousOn ?_
    intro x hx
    have hxne : x ≠ 0 := by simpa using hx
    have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hxne
    positivity
  exact hf.smul continuousOn_id

/-- Chemoattractant gradient `∇c(x) = -(2π)⁻¹ ∫ ((x - y) / ‖x - y‖²) u(y) dy` associated to
`(-Δ) c = u` on `EuclideanSpace ℝ (Fin 2)`. -/
def chemotacticGrad (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ∫ y : EuclideanSpace ℝ (Fin 2), u y • planarDriftKernel (x - y)

theorem chemotacticGrad_def (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    chemotacticGrad u x =
      ∫ y : EuclideanSpace ℝ (Fin 2), u y • planarDriftKernel (x - y) := by rfl

@[simp, grind =]
theorem chemotacticGrad_zero_fun (x : EuclideanSpace ℝ (Fin 2)) :
    chemotacticGrad (0 : EuclideanSpace ℝ (Fin 2) → ℝ) x = 0 := by
  simp [chemotacticGrad]

/-- Spatial translation covariance of `chemotacticGrad`. -/
theorem chemotacticGrad_translate (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z₀ x : EuclideanSpace ℝ (Fin 2)) :
    chemotacticGrad (fun y ↦ u (y + z₀)) x = chemotacticGrad u (x + z₀) := by
  unfold chemotacticGrad
  have heq :
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ u (y + z₀) • planarDriftKernel (x - y)) =
        fun y ↦ u (y + z₀) • planarDriftKernel ((x + z₀) - (y + z₀)) := by
    ext y
    rw [add_sub_add_right_eq_sub]
  rw [heq,
    integral_add_right_eq_self
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ u y • planarDriftKernel ((x + z₀) - y)) z₀]

/-- Weak/integrated-by-parts formulation of the divergence-heat operator `e^{τΔ} (div F)(x)`:
`∫ y, fderiv ℝ (heatKernel τ) (x - y) (F y)` for `τ > 0`. -/
def heatDivConvolution (τ : ℝ)
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ y : EuclideanSpace ℝ (Fin 2), fderiv ℝ (heatKernel τ) (x - y) (F y)

theorem heatDivConvolution_def (τ : ℝ)
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    heatDivConvolution τ F x =
      ∫ y : EuclideanSpace ℝ (Fin 2), fderiv ℝ (heatKernel τ) (x - y) (F y) := by rfl

@[simp, grind =]
theorem heatDivConvolution_zero_fun (τ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    heatDivConvolution τ (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x = 0 := by
  simp [heatDivConvolution]

/-- Explicit inner-product expression of `heatDivConvolution τ F x` for `0 < τ`. -/
theorem heatDivConvolution_eq_integral_inner {τ : ℝ} (hτ : 0 < τ)
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    heatDivConvolution τ F x =
      ∫ y : EuclideanSpace ℝ (Fin 2),
        -(2 * τ)⁻¹ * heatKernel τ (x - y) * ⟪x - y, F y⟫_ℝ := by
  unfold heatDivConvolution
  congr 1
  ext y
  exact fderiv_heatKernel_apply hτ (x - y) (F y)

/-- Spatial translation covariance of `heatDivConvolution`. -/
theorem heatDivConvolution_translate (τ : ℝ)
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (z₀ x : EuclideanSpace ℝ (Fin 2)) :
    heatDivConvolution τ (fun y ↦ F (y + z₀)) x = heatDivConvolution τ F (x + z₀) := by
  unfold heatDivConvolution
  have heq :
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ (heatKernel τ) (x - y) (F (y + z₀))) =
        fun y ↦ fderiv ℝ (heatKernel τ) ((x + z₀) - (y + z₀)) (F (y + z₀)) := by
    ext y
    rw [add_sub_add_right_eq_sub]
  rw [heq,
    integral_add_right_eq_self
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ (heatKernel τ) ((x + z₀) - y) (F y)) z₀]

private lemma mul_exp_neg_sq_div_four_le_one (u : ℝ) : u * exp (-(u ^ 2 / 4)) ≤ 1 := by
  by_cases hu : u ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hu (exp_pos _).le).trans zero_le_one
  · push Not at hu
    have hu2 : u ≤ u ^ 2 / 4 + 1 := by nlinarith [sq_nonneg (u - 2)]
    have hexp : u ^ 2 / 4 + 1 ≤ exp (u ^ 2 / 4) := by
      linarith [add_one_le_exp (u ^ 2 / 4)]
    rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
    exact hu2.trans hexp

private lemma continuous_fderiv_heatKernel {τ : ℝ} (hτ : 0 < τ) :
    Continuous (fderiv ℝ (heatKernel τ : EuclideanSpace ℝ (Fin 2) → ℝ)) := by
  have heq : fderiv ℝ (heatKernel τ : EuclideanSpace ℝ (Fin 2) → ℝ) =
      fun y ↦ (-(2 * τ)⁻¹ * heatKernel τ y) • innerSL ℝ y :=
    funext fun y ↦ fderiv_heatKernel hτ y
  rw [heq]
  exact (continuous_const.mul (contDiff_heatKernel (k := ⊤) τ).continuous).smul
    (innerSL ℝ).continuous

/-- Pointwise operator-norm bound on the spatial Fréchet derivative of the planar heat kernel for
`0 < τ`: `‖fderiv ℝ (heatKernel τ) w‖ ≤ (4 * π * τ ^ (3 / 2 : ℝ))⁻¹`. -/
theorem norm_fderiv_heatKernel_le {τ : ℝ} (hτ : 0 < τ) (w : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ (heatKernel τ) w‖ ≤ (4 * π * τ ^ (3 / 2 : ℝ))⁻¹ := by
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  have h4πτ : (4 * π * τ) ^ (-(finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) / 2) =
      (4 * π * τ)⁻¹ := by
    rw [hdim]
    norm_num [rpow_neg_one]
  have hsqrt : 0 < √τ := sqrt_pos.2 hτ
  have hrpow : τ ^ (3 / 2 : ℝ) = τ * √τ := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add hτ, rpow_one, sqrt_eq_rpow]
  have hr_bound : ‖w‖ * exp (-‖w‖ ^ 2 / (4 * τ)) ≤ √τ := by
    have hpow : -(‖w‖ ^ 2 / (4 * τ)) = -((‖w‖ / √τ) ^ 2 / 4) := by
      rw [div_pow, sq_sqrt hτ.le]
      ring
    rw [neg_div, hpow]
    calc ‖w‖ * exp (-((‖w‖ / √τ) ^ 2 / 4))
        = √τ * ((‖w‖ / √τ) * exp (-((‖w‖ / √τ) ^ 2 / 4))) := by field_simp
      _ ≤ √τ * 1 := mul_le_mul_of_nonneg_left (mul_exp_neg_sq_div_four_le_one _) hsqrt.le
      _ = √τ := mul_one _
  have h8π : (2 * τ)⁻¹ * ‖w‖ * heatKernel τ w ≤ (8 * π * τ ^ (3 / 2 : ℝ))⁻¹ := by
    rw [heatKernel_apply, h4πτ]
    calc (2 * τ)⁻¹ * ‖w‖ * ((4 * π * τ)⁻¹ * exp (-‖w‖ ^ 2 / (4 * τ)))
        = (2 * τ)⁻¹ * (4 * π * τ)⁻¹ * (‖w‖ * exp (-‖w‖ ^ 2 / (4 * τ))) := by ring
      _ ≤ (2 * τ)⁻¹ * (4 * π * τ)⁻¹ * √τ := mul_le_mul_of_nonneg_left hr_bound (by positivity)
      _ = (8 * π * (τ * √τ))⁻¹ := by
          have hτne : τ ≠ 0 := hτ.ne'
          have hsne : √τ ≠ 0 := hsqrt.ne'
          have hπne : π ≠ 0 := pi_ne_zero
          field_simp
          rw [sq_sqrt hτ.le]
          ring
      _ = (8 * π * τ ^ (3 / 2 : ℝ))⁻¹ := by rw [hrpow]
  rw [norm_fderiv_heatKernel hτ w]
  refine h8π.trans ?_
  gcongr
  linarith [pi_pos, show (0 : ℝ) < τ ^ (3 / 2 : ℝ) by positivity]

/-- Pointwise norm bound for `fderiv ℝ (heatKernel τ) (x - y) (F y)` at `0 < τ` against
`(4 * π * τ ^ (3 / 2 : ℝ))⁻¹ * ‖F y‖`. -/
theorem norm_fderiv_heatKernel_sub_le {τ : ℝ} (hτ : 0 < τ)
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ (heatKernel τ) (x - y) (F y)‖ ≤ (4 * π * τ ^ (3 / 2 : ℝ))⁻¹ * ‖F y‖ :=
  (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_heatKernel_le hτ (x - y)) (norm_nonneg _))

/-- For `0 < τ`, if `F` is integrable on `EuclideanSpace ℝ (Fin 2)`, then
`y ↦ fderiv ℝ (heatKernel τ) (x - y) (F y)` is integrable at every `x`. -/
theorem integrable_fderiv_heatKernel_sub {τ : ℝ} (hτ : 0 < τ)
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hF : Integrable F)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Integrable fun y : EuclideanSpace ℝ (Fin 2) ↦
      fderiv ℝ (heatKernel τ) (x - y) (F y) := by
  refine (hF.norm.const_mul ((4 * π * τ ^ (3 / 2 : ℝ))⁻¹)).mono' ?_ ?_
  · exact isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable₂
      ((continuous_fderiv_heatKernel hτ).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable
      hF.aestronglyMeasurable
  · filter_upwards with y
    exact norm_fderiv_heatKernel_sub_le hτ F x y

/-- Pointwise `L¹ → L∞` operator estimate for `heatDivConvolution τ` when `0 < τ` and
`Integrable F`: `‖heatDivConvolution τ F x‖ ≤ (4 * π * τ ^ (3 / 2 : ℝ))⁻¹ * ∫ y, ‖F y‖`. -/
theorem norm_heatDivConvolution_le {τ : ℝ} (hτ : 0 < τ)
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hF : Integrable F)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ‖heatDivConvolution τ F x‖ ≤
      (4 * π * τ ^ (3 / 2 : ℝ))⁻¹ * ∫ y : EuclideanSpace ℝ (Fin 2), ‖F y‖ := by
  rw [heatDivConvolution_def]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc ∫ y : EuclideanSpace ℝ (Fin 2), ‖fderiv ℝ (heatKernel τ) (x - y) (F y)‖
      ≤ ∫ y : EuclideanSpace ℝ (Fin 2), (4 * π * τ ^ (3 / 2 : ℝ))⁻¹ * ‖F y‖ :=
        integral_mono (integrable_fderiv_heatKernel_sub hτ hF x).norm
          (hF.norm.const_mul _) (fun y ↦ norm_fderiv_heatKernel_sub_le hτ F x y)
    _ = (4 * π * τ ^ (3 / 2 : ℝ))⁻¹ * ∫ y : EuclideanSpace ℝ (Fin 2), ‖F y‖ :=
        integral_const_mul _ _

/-- For `0 < τ` and any `1 ≤ q'`, `y ↦ fderiv ℝ (heatKernel τ) y` belongs to `L^{q'}` on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem memLp_fderiv_heatKernel {τ : ℝ} (hτ : 0 < τ) {q' : ℝ≥0∞} (hq' : 1 ≤ q') :
    MemLp (fun y : EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ (heatKernel τ) y) q' volume := by
  let _ := hq'
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  have hrpow (t : ℝ) : (4 * π * t) ^ (-(finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) / 2) =
      (4 * π * t)⁻¹ := by
    rw [hdim]
    norm_num [rpow_neg_one]
  have h2τ : 0 < 2 * τ := by positivity
  have hsqrt : 0 < √(2 * τ) := sqrt_pos.2 h2τ
  set C' : ℝ := τ⁻¹ * √(2 * τ)
  refine MemLp.of_le_mul (c := C') (memLp_heatKernel h2τ)
    (continuous_fderiv_heatKernel hτ).aestronglyMeasurable ?_
  filter_upwards with y
  rw [norm_fderiv_heatKernel hτ y, heatKernel_apply, heatKernel_apply, hrpow, hrpow,
    Real.norm_of_nonneg (by positivity)]
  have hexp : -‖y‖ ^ 2 / (4 * τ) =
      -((‖y‖ / √(2 * τ)) ^ 2 / 4) + (-‖y‖ ^ 2 / (4 * (2 * τ))) := by
    rw [div_pow, sq_sqrt h2τ.le]
    ring
  have hr_bound : ‖y‖ * exp (-((‖y‖ / √(2 * τ)) ^ 2 / 4)) ≤ √(2 * τ) := by
    calc ‖y‖ * exp (-((‖y‖ / √(2 * τ)) ^ 2 / 4))
        = √(2 * τ) * ((‖y‖ / √(2 * τ)) * exp (-((‖y‖ / √(2 * τ)) ^ 2 / 4))) := by field_simp
      _ ≤ √(2 * τ) * 1 := mul_le_mul_of_nonneg_left (mul_exp_neg_sq_div_four_le_one _) hsqrt.le
      _ = √(2 * τ) := mul_one _
  calc (2 * τ)⁻¹ * ‖y‖ * ((4 * π * τ)⁻¹ * exp (-‖y‖ ^ 2 / (4 * τ)))
      = (τ⁻¹ * (4 * π * (2 * τ))⁻¹) *
          (‖y‖ * exp (-((‖y‖ / √(2 * τ)) ^ 2 / 4))) * exp (-‖y‖ ^ 2 / (4 * (2 * τ))) := by
          rw [hexp, exp_add]
          ring
    _ ≤ (τ⁻¹ * (4 * π * (2 * τ))⁻¹) * √(2 * τ) * exp (-‖y‖ ^ 2 / (4 * (2 * τ))) := by
          gcongr
    _ = C' * ((4 * π * (2 * τ))⁻¹ * exp (-‖y‖ ^ 2 / (4 * (2 * τ)))) := by
          dsimp only [C']
          ring

/-- For `0 < τ` and any `1 ≤ q`, if `MemLp F q volume` on `EuclideanSpace ℝ (Fin 2)`, then
`y ↦ fderiv ℝ (heatKernel τ) (x - y) (F y)` is integrable at every `x`. -/
theorem integrable_fderiv_heatKernel_sub_of_memLp {τ : ℝ} (hτ : 0 < τ) {q : ℝ≥0∞} (hq : 1 ≤ q)
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hF : MemLp F q volume)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Integrable fun y : EuclideanSpace ℝ (Fin 2) ↦
      fderiv ℝ (heatKernel τ) (x - y) (F y) := by
  have hconj : q.HolderConjugate q.conjExponent := ENNReal.HolderConjugate.conjExponent hq
  have hconj' : q.conjExponent.HolderConjugate q := hconj.symm
  have hq' : 1 ≤ q.conjExponent := ENNReal.HolderConjugate.one_le q.conjExponent q
  have hker := memLp_fderiv_heatKernel hτ hq'
  have hint := (ConvolutionExists.of_memLp_memLp
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
    hker hF x).integrable.comp_sub_left x
  simpa only [ContinuousLinearMap.id_apply, sub_sub_cancel] using hint

end Operators

end PatlakKellerSegel

end
