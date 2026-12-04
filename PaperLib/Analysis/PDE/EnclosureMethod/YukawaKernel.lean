/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Group.Integral
import TauCeti.Probability.Distributions.Beta.Uniform
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Yukawa Radial Kernel and Three-Dimensional Volume Potential

This module develops the radial modified Helmholtz function `ψ_κ(r) = sinh(κ r) / r` (extended
continuously by `κ` at `r = 0`), its spatial lift `x ↦ ψ_κ(‖x - p‖)` on `ℝ³`, the one-dimensional
Yukawa radial kernel and radial ball moments with their two-step integration-by-parts recurrence,
and the three-dimensional Yukawa volume potential together with its exact spherical-mean reduction
for continuous radial densities.

The spherical-mean reduction evaluates the three-dimensional Bochner set integral over `ball p R`
by translating to the origin (`TauCeti.setIntegral_ball_eq_setIntegral_ball_zero_add`), passing to
polar coordinates (`TauCeti.setIntegral_ball_zero_eq_integral_Ioo`), reducing the inner sphere
integral to a one-dimensional zonal integral via the uniform sphere coordinate distribution in
dimension three (`TauCeti.Probability.map_inner_uniformSphereMeasure` and
`TauCeti.Probability.betaMeasure_one_one`), and integrating explicitly by the fundamental theorem
of calculus.

## Main declarations

* `PaperLib.EnclosureMethod.sinhOverRadius`, `PaperLib.EnclosureMethod.sinhOverRadiusDeriv`: the
  modified Helmholtz radial profile `sinh(κ r) / r` (continuously extended at `r = 0`) and its
  derivative, with differentiability everywhere (`hasDerivAt_sinhOverRadius`), positivity, global
  bound `sinhOverRadiusDeriv_le_sq_mul_exp`, and uniform large-`κ` lower and upper exponential
  bounds on compact positive intervals.
* `PaperLib.EnclosureMethod.sinhOverNorm`: the spatial lift `x ↦ sinhOverRadius κ ‖x - p‖` on
  `EuclideanSpace ℝ (Fin 3)`, with continuity, Fréchet derivative, gradient formula, and exact
  gradient norm away from `p`.
* `PaperLib.EnclosureMethod.yukawaRadialKernel`, `PaperLib.EnclosureMethod.yukawaAuxKernel`,
  `PaperLib.EnclosureMethod.yukawaBallMoment`: the one-dimensional Yukawa radial kernels and radial
  ball moments, satisfying the two-step integration-by-parts recurrence
  `yukawaBallMoment_recurrence` and explicit closed forms for indices `0`, `1`, and `2`.
* `PaperLib.EnclosureMethod.yukawaVolumePotential`: the three-dimensional Yukawa volume potential
  `(1 / (4 π)) ∫ y in S, (exp (-τ ‖x - y‖) / ‖x - y‖) * f y` on `EuclideanSpace ℝ (Fin 3)`, with
  integrability for continuous radial densities (`integrableOn_yukawaKernel_mul_radial`) and inverse
  radial norm (`integrableOn_yukawaKernel_mul_inv_norm`), the spherical-mean reduction
  `yukawaVolumePotential_ball_radial`, power specialization `yukawaVolumePotential_ball_pow`,
  singular `j = -1` evaluation `yukawaVolumePotential_ball_inv` and `j = 1` recurrence
  `yukawaVolumePotential_ball_pow_one_eq`, annulus decomposition
  `yukawaVolumePotential_annulus_radial`, and positivity witness
  `exists_pos_yukawaVolumePotential_ball`.

## References

* D. Colton and R. Kress, *Inverse Acoustic and Electromagnetic Scattering Theory*, Springer,
  2012. DOI: `10.1007/978-1-4614-4942-3`.
* V. Isakov, *Inverse Problems for Partial Differential Equations*, Springer, 1998.
  DOI: `10.1007/978-1-4899-0030-2`.
* M. Ikehata and T. Ohe, *A numerical method for finding the convex hull of polygonal cavities
  using the enclosure method*, Inverse Problems (2002). DOI: `10.1088/0266-5611/18/1/308`.
* M. Ikehata, *The Herglotz wave function, the Vekua transform and the enclosure method*,
  Hiroshima Mathematical Journal (2005). DOI: `10.32917/hmj/1150998324`.
* M. Ikehata, *An inverse source problem for the heat equation and the enclosure method*,
  Inverse Problems (2006). DOI: `10.1088/0266-5611/23/1/009`.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace

namespace PaperLib.EnclosureMethod

/-! ### Modified Helmholtz radial profile -/

/-- The modified Helmholtz radial profile `r ↦ sinh (κ * r) / r`, continuously extended by `κ`
at `r = 0`. -/
def sinhOverRadius (κ r : ℝ) : ℝ :=
  if r = 0 then κ else Real.sinh (κ * r) / r

/-- Unfolding lemma for `PaperLib.EnclosureMethod.sinhOverRadius`. -/
theorem sinhOverRadius_def (κ r : ℝ) :
    sinhOverRadius κ r = if r = 0 then κ else Real.sinh (κ * r) / r :=
  by rfl

@[simp, grind =]
theorem sinhOverRadius_zero (κ : ℝ) : sinhOverRadius κ 0 = κ := by
  simp [sinhOverRadius_def]

@[simp, grind =]
theorem sinhOverRadius_zero_left (r : ℝ) : sinhOverRadius 0 r = 0 := by
  by_cases hr : r = 0 <;> simp [sinhOverRadius_def, hr]

/-- Evaluation of `sinhOverRadius` away from `r = 0`. -/
theorem sinhOverRadius_of_ne_zero (κ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    sinhOverRadius κ r = Real.sinh (κ * r) / r := by
  simp [sinhOverRadius_def, hr]

@[simp, grind =]
theorem sinhOverRadius_neg_right (κ r : ℝ) :
    sinhOverRadius κ (-r) = sinhOverRadius κ r := by
  by_cases hr : r = 0
  · subst hr; simp
  · simp [sinhOverRadius_of_ne_zero, hr, neg_ne_zero.mpr hr, mul_neg, Real.sinh_neg,
      neg_div_neg_eq]

/-- `sinhOverRadius κ r` is strictly positive for `κ > 0` and all `r : ℝ`. -/
theorem sinhOverRadius_pos {κ : ℝ} (hκ : 0 < κ) (r : ℝ) : 0 < sinhOverRadius κ r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [← sinhOverRadius_neg_right, sinhOverRadius_of_ne_zero κ (neg_pos.mpr hr).ne']
    exact div_pos (Real.sinh_pos_iff.mpr (mul_pos hκ (neg_pos.mpr hr))) (neg_pos.mpr hr)
  · simpa using hκ
  · rw [sinhOverRadius_of_ne_zero κ hr.ne']
    exact div_pos (Real.sinh_pos_iff.mpr (mul_pos hκ hr)) hr

/-- `sinhOverRadius κ r` is nonnegative for `κ ≥ 0` and all `r : ℝ`. -/
theorem sinhOverRadius_nonneg {κ : ℝ} (hκ : 0 ≤ κ) (r : ℝ) : 0 ≤ sinhOverRadius κ r := by
  rcases eq_or_lt_of_le hκ with rfl | hκ'
  · simp
  · exact (sinhOverRadius_pos hκ' r).le

/-- The derivative of `sinhOverRadius κ` at `r`, extended continuously by `0` at `r = 0`. -/
def sinhOverRadiusDeriv (κ r : ℝ) : ℝ :=
  if r = 0 then 0 else κ * Real.cosh (κ * r) / r - Real.sinh (κ * r) / r ^ 2

/-- Unfolding lemma for `PaperLib.EnclosureMethod.sinhOverRadiusDeriv`. -/
theorem sinhOverRadiusDeriv_def (κ r : ℝ) :
    sinhOverRadiusDeriv κ r =
      if r = 0 then 0 else κ * Real.cosh (κ * r) / r - Real.sinh (κ * r) / r ^ 2 :=
  by rfl

@[simp, grind =]
theorem sinhOverRadiusDeriv_zero (κ : ℝ) : sinhOverRadiusDeriv κ 0 = 0 := by
  simp [sinhOverRadiusDeriv_def]

/-- Evaluation of `sinhOverRadiusDeriv` away from `r = 0`. -/
theorem sinhOverRadiusDeriv_of_ne_zero (κ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    sinhOverRadiusDeriv κ r = κ * Real.cosh (κ * r) / r - Real.sinh (κ * r) / r ^ 2 := by
  simp [sinhOverRadiusDeriv_def, hr]

/-- `sinhOverRadius κ` has derivative `sinhOverRadiusDeriv κ r` at every `r ≠ 0`. -/
theorem hasDerivAt_sinhOverRadius_of_ne_zero (κ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (sinhOverRadius κ) (sinhOverRadiusDeriv κ r) r := by
  have hev : sinhOverRadius κ =ᶠ[𝓝 r] fun t ↦ Real.sinh (κ * t) / t := by
    filter_upwards [eventually_ne_nhds hr] with t ht
    exact sinhOverRadius_of_ne_zero κ ht
  have hnum : HasDerivAt (fun t : ℝ ↦ Real.sinh (κ * t)) (Real.cosh (κ * r) * κ) r :=
    (Real.hasDerivAt_sinh (κ * r)).comp r (by simpa using (hasDerivAt_id r).const_mul κ)
  refine ((hnum.div (hasDerivAt_id r) hr).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [sinhOverRadiusDeriv_of_ne_zero κ hr]
  simp only [id_eq]
  field_simp

/-- Elementary bound `|sinh x - x| ≤ |x| * (cosh x - 1)` for all `x : ℝ`. -/
private lemma abs_sinh_sub_self_le (x : ℝ) :
    |Real.sinh x - x| ≤ |x| * (Real.cosh x - 1) := by
  have hnonneg : ∀ y : ℝ, 0 ≤ y →
      0 ≤ Real.sinh y - y ∧ Real.sinh y - y ≤ y * (Real.cosh y - 1) := fun y hy ↦ by
    have hftc : ∫ t in (0 : ℝ)..y, (Real.cosh t - 1) = Real.sinh y - y := by
      simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ (Real.hasDerivAt_sinh t).sub (hasDerivAt_id t))
        ((Real.continuous_cosh.sub continuous_const).intervalIntegrable 0 y)
    rw [← hftc]
    have hmono : ∀ t ∈ Icc (0 : ℝ) y,
        0 ≤ Real.cosh t - 1 ∧ Real.cosh t - 1 ≤ Real.cosh y - 1 := fun t ht ↦ by
      refine ⟨sub_nonneg.mpr (Real.one_le_cosh t), sub_le_sub_right ?_ 1⟩
      rw [Real.cosh_eq, Real.cosh_eq]
      have hdiff : Real.exp (-y) + Real.exp y - (Real.exp (-t) + Real.exp t) =
          (Real.exp y - Real.exp t) * (1 - Real.exp (-(y + t))) := by
        rw [Real.exp_neg, Real.exp_neg, Real.exp_neg, Real.exp_add]; field_simp; ring
      linarith [mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr ht.2))
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (add_nonneg hy ht.1))))]
    exact ⟨intervalIntegral.integral_nonneg hy fun t ht ↦ (hmono t ht).1,
      (intervalIntegral.integral_mono_on hy
        ((Real.continuous_cosh.sub continuous_const).intervalIntegrable 0 y)
        intervalIntegrable_const fun t ht ↦ (hmono t ht).2).trans_eq (by simp; ring)⟩
  rcases le_total 0 x with hx | hx
  · obtain ⟨h0, h1⟩ := hnonneg x hx; rwa [abs_of_nonneg h0, abs_of_nonneg hx]
  · obtain ⟨h0, h1⟩ := hnonneg (-x) (neg_nonneg.mpr hx)
    rw [Real.sinh_neg] at h0 h1; rw [Real.cosh_neg] at h1
    rwa [← abs_neg, show -(Real.sinh x - x) = -Real.sinh x - -x by ring,
      abs_of_nonneg h0, abs_of_nonpos hx]

/-- `sinhOverRadius κ` is differentiable everywhere on `ℝ` with derivative
`sinhOverRadiusDeriv κ r`. -/
theorem hasDerivAt_sinhOverRadius (κ r : ℝ) :
    HasDerivAt (sinhOverRadius κ) (sinhOverRadiusDeriv κ r) r := by
  by_cases hr : r = 0
  · subst hr
    rw [sinhOverRadiusDeriv_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hcosh : Tendsto (fun t : ℝ ↦ t⁻¹ * (Real.cosh (κ * t) - 1)) (𝓝[≠] 0) (𝓝 0) := by
      have hd : HasDerivAt (fun t : ℝ ↦ Real.cosh (κ * t)) 0 0 := by
        simpa [Function.comp_def] using
          (Real.hasDerivAt_cosh (κ * 0)).comp 0 ((hasDerivAt_id 0).const_mul κ)
      simpa [smul_eq_mul, zero_add] using hd.tendsto_slope_zero
    have hbound : Tendsto (fun t : ℝ ↦ |κ| * |t⁻¹ * (Real.cosh (κ * t) - 1)|) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (hcosh.abs.const_mul |κ|)
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    simp only [zero_add, sinhOverRadius_zero, sinhOverRadius_of_ne_zero κ ht, smul_eq_mul,
      Real.norm_eq_abs]
    rw [show t⁻¹ * (Real.sinh (κ * t) / t - κ) = (Real.sinh (κ * t) - κ * t) / t ^ 2 by field_simp,
      abs_div, abs_pow]
    calc |Real.sinh (κ * t) - κ * t| / |t| ^ 2
        ≤ (|κ * t| * (Real.cosh (κ * t) - 1)) / |t| ^ 2 := by
          gcongr; exact abs_sinh_sub_self_le (κ * t)
      _ = |κ| * |t⁻¹ * (Real.cosh (κ * t) - 1)| := by
          rw [abs_mul, abs_mul, abs_inv, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_cosh _))]
          have ht' : |t| ≠ 0 := abs_ne_zero.mpr ht
          field_simp
  · exact hasDerivAt_sinhOverRadius_of_ne_zero κ hr

/-- `sinhOverRadius κ` is continuous on `ℝ`. -/
theorem continuous_sinhOverRadius (κ : ℝ) : Continuous (sinhOverRadius κ) :=
  continuous_iff_continuousAt.mpr fun r ↦ (hasDerivAt_sinhOverRadius κ r).continuousAt

/-- `sinhOverRadiusDeriv κ r` is strictly positive for `κ > 0` and `r > 0`. -/
theorem sinhOverRadiusDeriv_pos {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) :
    0 < sinhOverRadiusDeriv κ r := by
  rw [sinhOverRadiusDeriv_of_ne_zero κ hr.ne']
  have hnum : 0 < (κ * r) * Real.cosh (κ * r) - Real.sinh (κ * r) := by
    have hx : 0 < κ * r := mul_pos hκ hr
    set g : ℝ → ℝ := fun t ↦ t * Real.cosh t - Real.sinh t
    have hmono : StrictMonoOn g (Ici 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 0)
        ((continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh).continuousOn
        fun t ht ↦ ?_
      rw [interior_Ici] at ht
      have hd : HasDerivAt g (t * Real.sinh t) t :=
        (((hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)).sub
          (Real.hasDerivAt_sinh t)).congr_deriv (by simp)
      rw [hd.deriv]
      exact mul_pos ht (Real.sinh_pos_iff.mpr ht)
    simpa [g] using hmono (mem_Ici.mpr le_rfl) hx.le hx
  rw [show κ * Real.cosh (κ * r) / r - Real.sinh (κ * r) / r ^ 2 =
      ((κ * r) * Real.cosh (κ * r) - Real.sinh (κ * r)) / r ^ 2 by field_simp]
  exact div_pos hnum (sq_pos_of_pos hr)

/-- Pointwise exponential upper bound on `sinhOverRadiusDeriv κ r` for `κ > 0` and `r > 0`. -/
theorem sinhOverRadiusDeriv_le {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) :
    sinhOverRadiusDeriv κ r ≤ κ * Real.exp (κ * r) / r := by
  rw [sinhOverRadiusDeriv_of_ne_zero κ hr.ne']
  have hsinh : 0 ≤ Real.sinh (κ * r) / r ^ 2 :=
    div_nonneg (Real.sinh_nonneg_iff.mpr (mul_pos hκ hr).le) (sq_nonneg r)
  have hcosh : Real.cosh (κ * r) ≤ Real.exp (κ * r) := by
    rw [Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr (show -(κ * r) ≤ κ * r by linarith [mul_pos hκ hr])]
  exact (sub_le_self _ hsinh).trans (by gcongr)

/-- Uniform lower exponential bound for `sinhOverRadiusDeriv κ r` on `[r₀, R]` for large `κ`. -/
theorem exists_lower_bound_sinhOverRadiusDeriv {r₀ R : ℝ} (hr₀ : 0 < r₀) (hR : r₀ ≤ R) :
    ∃ C > 0, ∃ κ₀ > 0, ∀ κ ≥ κ₀, ∀ r ∈ Set.Icc r₀ R,
      C * κ * Real.exp (κ * r) ≤ sinhOverRadiusDeriv κ r := by
  have hRpos : 0 < R := lt_of_lt_of_le hr₀ hR
  refine ⟨1 / (4 * R), by positivity, 2 / r₀, by positivity, fun κ hκ r hr ↦ ?_⟩
  have hrpos : 0 < r := lt_of_lt_of_le hr₀ hr.1
  have hκpos : 0 < κ := lt_of_lt_of_le (by positivity) hκ
  rw [sinhOverRadiusDeriv_of_ne_zero κ hrpos.ne']
  have hcosh : Real.exp (κ * r) / 2 ≤ Real.cosh (κ * r) := by
    rw [Real.cosh_eq]; linarith [Real.exp_pos (-(κ * r))]
  have hsinh : Real.sinh (κ * r) ≤ Real.exp (κ * r) / 2 := by
    rw [Real.sinh_eq]; linarith [Real.exp_pos (-(κ * r))]
  have hκr : 2 ≤ κ * r := by
    calc (2 : ℝ) = (2 / r₀) * r₀ := by field_simp
      _ ≤ κ * r := mul_le_mul hκ hr.1 hr₀.le hκpos.le
  have hstep1 : κ * (Real.exp (κ * r) / 2) / r - (Real.exp (κ * r) / 2) / r ^ 2 ≤
      κ * Real.cosh (κ * r) / r - Real.sinh (κ * r) / r ^ 2 := by gcongr
  have hstep2 : 1 / (4 * r) * κ * Real.exp (κ * r) ≤
      κ * (Real.exp (κ * r) / 2) / r - (Real.exp (κ * r) / 2) / r ^ 2 := by
    have hdiff : κ * (Real.exp (κ * r) / 2) / r - (Real.exp (κ * r) / 2) / r ^ 2 -
        1 / (4 * r) * κ * Real.exp (κ * r) =
        Real.exp (κ * r) * (κ * r - 2) / (4 * r ^ 2) := by field_simp; ring
    linarith [div_nonneg (mul_nonneg (Real.exp_pos (κ * r)).le (sub_nonneg.mpr hκr))
      (show 0 ≤ 4 * r ^ 2 by positivity)]
  have hinv : 1 / (4 * R) ≤ 1 / (4 * r) :=
    one_div_le_one_div_of_le (by positivity) (by linarith [hr.2])
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hinv hκpos.le)
    (Real.exp_pos _).le).trans (hstep2.trans hstep1)

/-- Uniform upper exponential bound for `sinhOverRadiusDeriv κ r` on `[r₀, R]` for large `κ`. -/
theorem exists_upper_bound_sinhOverRadiusDeriv {r₀ R : ℝ} (hr₀ : 0 < r₀) :
    ∃ C > 0, ∃ κ₀ > 0, ∀ κ ≥ κ₀, ∀ r ∈ Set.Icc r₀ R,
      sinhOverRadiusDeriv κ r ≤ C * κ * Real.exp (κ * r) := by
  refine ⟨1 / r₀, by positivity, 1, zero_lt_one, fun κ hκ r hr ↦ ?_⟩
  have hκpos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  have hrpos : 0 < r := lt_of_lt_of_le hr₀ hr.1
  calc sinhOverRadiusDeriv κ r
      ≤ κ * Real.exp (κ * r) / r := sinhOverRadiusDeriv_le hκpos hrpos
    _ ≤ κ * Real.exp (κ * r) / r₀ := by gcongr; exact hr.1
    _ = 1 / r₀ * κ * Real.exp (κ * r) := by ring

/-- Global nonnegativity and quadratic-`κ` exponential upper bound on `sinhOverRadiusDeriv κ r`
valid for all `0 ≤ κ` and `0 ≤ r` (including `r = 0`). -/
theorem sinhOverRadiusDeriv_le_sq_mul_exp {κ r : ℝ} (hκ : 0 ≤ κ) (hr : 0 ≤ r) :
    0 ≤ sinhOverRadiusDeriv κ r ∧ sinhOverRadiusDeriv κ r ≤ κ ^ 2 * Real.exp (κ * r) := by
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · rw [sinhOverRadiusDeriv_zero]; exact ⟨le_rfl, by positivity⟩
  rcases eq_or_lt_of_le hκ with rfl | hκpos
  · rw [sinhOverRadiusDeriv_of_ne_zero 0 hrpos.ne']; simp
  refine ⟨(sinhOverRadiusDeriv_pos hκpos hrpos).le, ?_⟩
  set u : ℝ := κ * r
  have hu : 0 < u := mul_pos hκpos hrpos
  have hftc : ∫ t in (0 : ℝ)..u, t * Real.sinh t = u * Real.cosh u - Real.sinh u := by
    have hd : ∀ t ∈ uIcc (0 : ℝ) u,
        HasDerivAt (fun s : ℝ ↦ s * Real.cosh s - Real.sinh s) (t * Real.sinh t) t := fun t _ ↦
      (((hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)).sub
        (Real.hasDerivAt_sinh t)).congr_deriv (by simp)
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_id.mul Real.continuous_sinh).intervalIntegrable 0 u)
  have hmono : u * Real.cosh u - Real.sinh u ≤ u ^ 2 * Real.sinh u := by
    rw [← hftc]
    have hle : ∀ t ∈ Set.Icc (0 : ℝ) u, t * Real.sinh t ≤ u * Real.sinh u := fun t ht ↦
      mul_le_mul ht.2 (Real.sinh_le_sinh.mpr ht.2) (Real.sinh_nonneg_iff.mpr ht.1) hu.le
    exact (intervalIntegral.integral_mono_on hu.le
      ((continuous_id.mul Real.continuous_sinh).intervalIntegrable 0 u)
      intervalIntegrable_const hle).trans_eq (by simp; ring)
  have hsinh_exp : Real.sinh u ≤ Real.exp u := by
    rw [Real.sinh_eq]; linarith [Real.exp_pos u, Real.exp_pos (-u)]
  have hnum : u * Real.cosh u - Real.sinh u ≤ u ^ 2 * Real.exp u :=
    hmono.trans (mul_le_mul_of_nonneg_left hsinh_exp (sq_nonneg u))
  rw [sinhOverRadiusDeriv_of_ne_zero κ hrpos.ne',
    show κ * Real.cosh (κ * r) / r - Real.sinh (κ * r) / r ^ 2 =
      (u * Real.cosh u - Real.sinh u) / r ^ 2 by dsimp [u]; field_simp,
    show κ ^ 2 * Real.exp (κ * r) = (u ^ 2 * Real.exp u) / r ^ 2 by dsimp [u]; field_simp]
  exact div_le_div_of_nonneg_right hnum (sq_nonneg r)

/-! ### Spatial lift on `EuclideanSpace ℝ (Fin 3)` -/

/-- The spatial modified Helmholtz radial function `x ↦ sinh(κ ‖x - p‖) / ‖x - p‖` on `ℝ³`,
continuously extended by `κ` at `x = p`. -/
def sinhOverNorm (κ : ℝ) (p x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  sinhOverRadius κ ‖x - p‖

/-- Unfolding lemma for `PaperLib.EnclosureMethod.sinhOverNorm`. -/
theorem sinhOverNorm_def (κ : ℝ) (p x : EuclideanSpace ℝ (Fin 3)) :
    sinhOverNorm κ p x = sinhOverRadius κ ‖x - p‖ :=
  by rfl

@[simp, grind =]
theorem sinhOverNorm_self (κ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    sinhOverNorm κ p p = κ := by
  simp [sinhOverNorm_def]

/-- Evaluation of `sinhOverNorm` away from the center `p`. -/
theorem sinhOverNorm_of_ne (κ : ℝ) {p x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ p) :
    sinhOverNorm κ p x = Real.sinh (κ * ‖x - p‖) / ‖x - p‖ :=
  sinhOverRadius_of_ne_zero κ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx))

/-- `sinhOverNorm κ p` is continuous on `EuclideanSpace ℝ (Fin 3)`. -/
theorem continuous_sinhOverNorm (κ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    Continuous (sinhOverNorm κ p) :=
  (continuous_sinhOverRadius κ).comp (continuous_id.sub continuous_const).norm

/-- Fréchet derivative of `sinhOverNorm κ p` at `x ≠ p`. -/
theorem hasFDerivAt_sinhOverNorm (κ : ℝ) {p x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ p) :
    HasFDerivAt (sinhOverNorm κ p)
      ((sinhOverRadiusDeriv κ ‖x - p‖ / ‖x - p‖) • innerSL ℝ (x - p)) x := by
  have hxp : ‖x - p‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
  have hnorm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y - p‖)
      (‖x - p‖⁻¹ • innerSL ℝ (x - p)) x := by
    have hsqrt := (TauCeti.hasFDerivAt_norm_sq_sub p x).sqrt (pow_ne_zero 2 hxp)
    rw [show (fun y : EuclideanSpace ℝ (Fin 3) ↦ √(‖y - p‖ ^ 2)) =
        fun y ↦ ‖y - p‖ from funext fun _ ↦ Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (norm_nonneg _)] at hsqrt
    refine hsqrt.congr_fderiv ?_
    ext v
    simp only [smul_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
    field_simp
  refine ((hasDerivAt_sinhOverRadius κ ‖x - p‖).comp_hasFDerivAt x hnorm).congr_fderiv ?_
  ext v
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  ring

/-- Gradient of `sinhOverNorm κ p` at `x ≠ p`. -/
theorem hasGradientAt_sinhOverNorm (κ : ℝ) {p x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ p) :
    HasGradientAt (sinhOverNorm κ p)
      ((sinhOverRadiusDeriv κ ‖x - p‖ / ‖x - p‖) • (x - p)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hasFDerivAt_sinhOverNorm κ hx).congr_fderiv ?_
  ext v
  simp [InnerProductSpace.toDual_apply_apply]

/-- Exact formula for `gradient (sinhOverNorm κ p) x` away from `p`. -/
theorem gradient_sinhOverNorm (κ : ℝ) {p x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ p) :
    gradient (sinhOverNorm κ p) x =
      (sinhOverRadiusDeriv κ ‖x - p‖ / ‖x - p‖) • (x - p) :=
  (hasGradientAt_sinhOverNorm κ hx).gradient

/-- Exact norm of `gradient (sinhOverNorm κ p) x` away from `p`. -/
theorem norm_gradient_sinhOverNorm (κ : ℝ) {p x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ p) :
    ‖gradient (sinhOverNorm κ p) x‖ = |sinhOverRadiusDeriv κ ‖x - p‖| := by
  have hxp : 0 < ‖x - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  rw [gradient_sinhOverNorm κ hx, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hxp,
    div_mul_cancel₀ _ hxp.ne']

/-! ### One-dimensional Yukawa radial kernels and ball moments -/

/-- The one-dimensional Yukawa radial kernel `(e^{-τ|r - s|} - e^{-τ(r + s)}) / (2 τ)` arising
from the spherical average of the three-dimensional Yukawa fundamental solution. -/
def yukawaRadialKernel (τ r s : ℝ) : ℝ :=
  (Real.exp (-τ * |r - s|) - Real.exp (-τ * (r + s))) / (2 * τ)

/-- Unfolding lemma for `PaperLib.EnclosureMethod.yukawaRadialKernel`. -/
theorem yukawaRadialKernel_def (τ r s : ℝ) :
    yukawaRadialKernel τ r s =
      (Real.exp (-τ * |r - s|) - Real.exp (-τ * (r + s))) / (2 * τ) :=
  by rfl

/-- `yukawaRadialKernel` is symmetric in the two radii. -/
theorem yukawaRadialKernel_symm (τ r s : ℝ) :
    yukawaRadialKernel τ r s = yukawaRadialKernel τ s r := by
  simp only [yukawaRadialKernel_def, abs_sub_comm, add_comm]

/-- Factored form of `yukawaRadialKernel τ r s` when `s ≤ r`. -/
theorem yukawaRadialKernel_of_le (τ : ℝ) {r s : ℝ} (h : s ≤ r) :
    yukawaRadialKernel τ r s = Real.exp (-τ * r) * Real.sinh (τ * s) / τ := by
  rw [yukawaRadialKernel_def, abs_of_nonneg (sub_nonneg.mpr h), Real.sinh_eq,
    show -τ * (r - s) = -τ * r + τ * s by ring, show -τ * (r + s) = -τ * r + -(τ * s) by ring,
    Real.exp_add, Real.exp_add]
  ring

/-- Factored form of `yukawaRadialKernel τ r s` when `r ≤ s`. -/
theorem yukawaRadialKernel_of_ge (τ : ℝ) {r s : ℝ} (h : r ≤ s) :
    yukawaRadialKernel τ r s = Real.sinh (τ * r) * Real.exp (-τ * s) / τ := by
  rw [yukawaRadialKernel_symm, yukawaRadialKernel_of_le τ h, mul_comm]

/-- `yukawaRadialKernel τ r s` is nonnegative for `τ > 0` and `r, s ≥ 0`. -/
theorem yukawaRadialKernel_nonneg {τ r s : ℝ} (hτ : 0 < τ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    0 ≤ yukawaRadialKernel τ r s := by
  rcases le_total s r with h | h
  · rw [yukawaRadialKernel_of_le τ h]
    exact div_nonneg (mul_nonneg (Real.exp_pos _).le
      (Real.sinh_nonneg_iff.mpr (mul_nonneg hτ.le hs))) hτ.le
  · rw [yukawaRadialKernel_of_ge τ h]
    exact div_nonneg (mul_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg hτ.le hr))
      (Real.exp_pos _).le) hτ.le

/-- The auxiliary symmetric Yukawa kernel `(e^{-τ|r - s|} + e^{-τ(r + s)}) / (2 τ)`. -/
def yukawaAuxKernel (τ r s : ℝ) : ℝ :=
  (Real.exp (-τ * |r - s|) + Real.exp (-τ * (r + s))) / (2 * τ)

/-- Unfolding lemma for `PaperLib.EnclosureMethod.yukawaAuxKernel`. -/
theorem yukawaAuxKernel_def (τ r s : ℝ) :
    yukawaAuxKernel τ r s =
      (Real.exp (-τ * |r - s|) + Real.exp (-τ * (r + s))) / (2 * τ) :=
  by rfl

/-- `yukawaAuxKernel` is symmetric in the two radii. -/
theorem yukawaAuxKernel_symm (τ r s : ℝ) :
    yukawaAuxKernel τ r s = yukawaAuxKernel τ s r := by
  simp only [yukawaAuxKernel_def, abs_sub_comm, add_comm]

/-- The `j`-th radial Yukawa ball moment on a ball of radius `R` evaluated at distance `r` from
the center, continuously extended at `r = 0`. -/
def yukawaBallMoment (τ R : ℝ) (j : ℕ) (r : ℝ) : ℝ :=
  if r = 0 then
    ∫ s in (0 : ℝ)..R, s ^ (j + 1) * Real.exp (-τ * s)
  else
    (1 / r) * ∫ s in (0 : ℝ)..R, s ^ (j + 1) * yukawaRadialKernel τ r s

/-- Unfolding lemma for `PaperLib.EnclosureMethod.yukawaBallMoment`. -/
theorem yukawaBallMoment_def (τ R : ℝ) (j : ℕ) (r : ℝ) :
    yukawaBallMoment τ R j r =
      if r = 0 then
        ∫ s in (0 : ℝ)..R, s ^ (j + 1) * Real.exp (-τ * s)
      else
        (1 / r) * ∫ s in (0 : ℝ)..R, s ^ (j + 1) * yukawaRadialKernel τ r s :=
  by rfl

@[simp, grind =]
theorem yukawaBallMoment_zero (τ R : ℝ) (j : ℕ) :
    yukawaBallMoment τ R j 0 = ∫ s in (0 : ℝ)..R, s ^ (j + 1) * Real.exp (-τ * s) := by
  simp [yukawaBallMoment_def]

/-- Evaluation of `yukawaBallMoment` away from `r = 0`. -/
theorem yukawaBallMoment_of_ne_zero (τ R : ℝ) (j : ℕ) {r : ℝ} (hr : r ≠ 0) :
    yukawaBallMoment τ R j r =
      (1 / r) * ∫ s in (0 : ℝ)..R, s ^ (j + 1) * yukawaRadialKernel τ r s := by
  simp [yukawaBallMoment_def, hr]

private lemma exp_neg_mul_cosh_add_sinh (x : ℝ) :
    Real.exp (-x) * Real.cosh x + Real.sinh x * Real.exp (-x) = 1 := by
  have h : Real.exp (-x) * (Real.cosh x + Real.sinh x) = 1 := by
    rw [Real.cosh_add_sinh, ← Real.exp_add]; simp
  linarith

private lemma hasDerivAt_neg_exp_div {τ : ℝ} (hτ : τ ≠ 0) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -Real.exp (-τ * t) / τ) (Real.exp (-τ * s)) s :=
  ((((Real.hasDerivAt_exp (-τ * s)).comp s ((hasDerivAt_id s).const_mul (-τ))).neg).div_const
    τ).congr_deriv (by simp only [mul_one, mul_neg, neg_neg]; field_simp)

private lemma hasDerivAt_cosh_div {τ : ℝ} (hτ : τ ≠ 0) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cosh (τ * t) / τ) (Real.sinh (τ * s)) s :=
  (((Real.hasDerivAt_cosh (τ * s)).comp s ((hasDerivAt_id s).const_mul τ)).div_const τ).congr_deriv
    (by simp [mul_div_cancel_right₀ _ hτ])

private lemma hasDerivAt_sinh_div {τ : ℝ} (hτ : τ ≠ 0) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sinh (τ * t) / τ) (Real.cosh (τ * s)) s :=
  (((Real.hasDerivAt_sinh (τ * s)).comp s ((hasDerivAt_id s).const_mul τ)).div_const τ).congr_deriv
    (by simp [mul_div_cancel_right₀ _ hτ])

private lemma integral_exp_neg {τ : ℝ} (hτ : τ ≠ 0) (a b : ℝ) :
    ∫ s in a..b, Real.exp (-τ * s) = (Real.exp (-τ * a) - Real.exp (-τ * b)) / τ := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hasDerivAt_neg_exp_div hτ s)
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable a b)]
  ring

/-- General integration by parts for `∫_a^b s ^ (k + 1) * v' s ds`. -/
private lemma integral_pow_succ_mul_ibp {v v' : ℝ → ℝ} (k : ℕ) (a b : ℝ)
    (hv : ∀ s ∈ uIcc a b, HasDerivAt v (v' s) s) (hv' : Continuous v') :
    ∫ s in a..b, s ^ (k + 1) * v' s =
      b ^ (k + 1) * v b - a ^ (k + 1) * v a -
        (k + 1 : ℝ) * ∫ s in a..b, s ^ k * v s := by
  have hu : ∀ s ∈ uIcc a b,
      HasDerivAt (fun t : ℝ ↦ t ^ (k + 1)) (((k : ℝ) + 1) * s ^ k) s := fun s _ ↦ by
    simpa [Nat.add_sub_cancel] using hasDerivAt_pow (k + 1) s
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    ((continuous_const.mul (continuous_pow k)).intervalIntegrable a b)
    (hv'.intervalIntegrable a b), ← intervalIntegral.integral_const_mul]
  congr 1; congr 1 with s; ring

private lemma integral_pow_mul_sinh_ibp {τ : ℝ} (hτ : τ ≠ 0) (k : ℕ) (r : ℝ) :
    ∫ s in (0 : ℝ)..r, s ^ (k + 1) * Real.sinh (τ * s) =
      r ^ (k + 1) * Real.cosh (τ * r) / τ -
        ((k + 1 : ℝ) / τ) * ∫ s in (0 : ℝ)..r, s ^ k * Real.cosh (τ * s) := by
  rw [integral_pow_succ_mul_ibp k 0 r (fun s _ ↦ hasDerivAt_cosh_div hτ s) (by fun_prop),
    zero_pow (Nat.succ_ne_zero k), zero_mul, sub_zero,
    show (∫ s in (0 : ℝ)..r, s ^ k * (Real.cosh (τ * s) / τ)) =
      (1 / τ) * ∫ s in (0 : ℝ)..r, s ^ k * Real.cosh (τ * s) by
      rw [← intervalIntegral.integral_const_mul]; congr 1 with s; ring]
  ring

private lemma integral_pow_mul_cosh_ibp {τ : ℝ} (hτ : τ ≠ 0) (k : ℕ) (r : ℝ) :
    ∫ s in (0 : ℝ)..r, s ^ (k + 1) * Real.cosh (τ * s) =
      r ^ (k + 1) * Real.sinh (τ * r) / τ -
        ((k + 1 : ℝ) / τ) * ∫ s in (0 : ℝ)..r, s ^ k * Real.sinh (τ * s) := by
  rw [integral_pow_succ_mul_ibp k 0 r (fun s _ ↦ hasDerivAt_sinh_div hτ s) (by fun_prop),
    zero_pow (Nat.succ_ne_zero k), zero_mul, sub_zero,
    show (∫ s in (0 : ℝ)..r, s ^ k * (Real.sinh (τ * s) / τ)) =
      (1 / τ) * ∫ s in (0 : ℝ)..r, s ^ k * Real.sinh (τ * s) by
      rw [← intervalIntegral.integral_const_mul]; congr 1 with s; ring]
  ring

private lemma integral_pow_mul_exp_neg_ibp {τ : ℝ} (hτ : τ ≠ 0) (k : ℕ) (a b : ℝ) :
    ∫ s in a..b, s ^ (k + 1) * Real.exp (-τ * s) =
      (a ^ (k + 1) * Real.exp (-τ * a) - b ^ (k + 1) * Real.exp (-τ * b)) / τ +
        ((k + 1 : ℝ) / τ) * ∫ s in a..b, s ^ k * Real.exp (-τ * s) := by
  rw [integral_pow_succ_mul_ibp k a b (fun s _ ↦ hasDerivAt_neg_exp_div hτ s) (by fun_prop),
    show (∫ s in a..b, s ^ k * (-Real.exp (-τ * s) / τ)) =
      -(1 / τ) * ∫ s in a..b, s ^ k * Real.exp (-τ * s) by
      rw [← intervalIntegral.integral_const_mul]; congr 1 with s; ring]
  ring

/-- Splitting the 1D Yukawa moment integral at `r ∈ [0, R]`. -/
private lemma integral_pow_mul_yukawaRadialKernel_split (τ : ℝ) (j : ℕ) {r R : ℝ}
    (hr : 0 ≤ r) (hrR : r ≤ R) :
    ∫ s in (0 : ℝ)..R, s ^ (j + 1) * yukawaRadialKernel τ r s =
      (Real.exp (-τ * r) / τ) * (∫ s in (0 : ℝ)..r, s ^ (j + 1) * Real.sinh (τ * s)) +
        (Real.sinh (τ * r) / τ) * (∫ s in r..R, s ^ (j + 1) * Real.exp (-τ * s)) := by
  have hcont : Continuous (fun s : ℝ ↦ s ^ (j + 1) * yukawaRadialKernel τ r s) := by
    unfold yukawaRadialKernel; fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 r) (hcont.intervalIntegrable r R)]
  congr 1
  · rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hr] at hs; rw [yukawaRadialKernel_of_le τ hs.2]; ring
  · rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hrR] at hs; rw [yukawaRadialKernel_of_ge τ hs.1]; ring

/-- First integration-by-parts identity for the Yukawa radial integral on `[0, R]`. -/
private lemma integral_pow_mul_yukawaRadialKernel_step1 {τ r R : ℝ} (hτ : 0 < τ)
    (hr : 0 ≤ r) (hrR : r ≤ R) (j : ℕ) :
    ∫ s in (0 : ℝ)..R, s ^ (j + 1) * yukawaRadialKernel τ r s =
      (r ^ (j + 1) - R ^ (j + 1) * Real.exp (-τ * R) * Real.sinh (τ * r)) / τ ^ 2 +
        ((j + 1 : ℝ) / τ ^ 2) *
          (-Real.exp (-τ * r) * (∫ s in (0 : ℝ)..r, s ^ j * Real.cosh (τ * s)) +
            Real.sinh (τ * r) * (∫ s in r..R, s ^ j * Real.exp (-τ * s))) := by
  have hτ0 := hτ.ne'
  rw [integral_pow_mul_yukawaRadialKernel_split τ j hr hrR,
    integral_pow_mul_sinh_ibp hτ0 j r, integral_pow_mul_exp_neg_ibp hτ0 j r R]
  have hcs := exp_neg_mul_cosh_add_sinh (τ * r)
  field_simp
  linear_combination r ^ (j + 1) * hcs

/-- Two-step integration-by-parts recurrence for the radial Yukawa ball moments. -/
theorem yukawaBallMoment_recurrence {τ R r : ℝ} (hτ : 0 < τ) (hr : 0 ≤ r) (hrR : r ≤ R)
    (j : ℕ) :
    τ ^ 2 * yukawaBallMoment τ R (j + 2) r =
      ((j + 2 : ℝ) * (j + 3 : ℝ)) * yukawaBallMoment τ R j r -
        (R + (j + 3 : ℝ) / τ) * R ^ (j + 2) * Real.exp (-τ * R) * sinhOverRadius τ r +
        r ^ (j + 2) := by
  have hτ0 : τ ≠ 0 := hτ.ne'
  by_cases hr0 : r = 0
  · subst hr0
    simp only [yukawaBallMoment_zero, sinhOverRadius_zero, zero_pow (Nat.succ_ne_zero _), add_zero]
    rw [integral_pow_mul_exp_neg_ibp hτ0 (j + 2) 0 R,
      integral_pow_mul_exp_neg_ibp hτ0 (j + 1) 0 R]
    simp only [zero_pow (Nat.succ_ne_zero _), zero_mul, zero_sub]
    push_cast; field_simp; ring
  · rw [yukawaBallMoment_of_ne_zero τ R (j + 2) hr0, yukawaBallMoment_of_ne_zero τ R j hr0,
      sinhOverRadius_of_ne_zero τ hr0,
      integral_pow_mul_yukawaRadialKernel_step1 hτ hr hrR (j + 2),
      integral_pow_mul_cosh_ibp hτ0 (j + 1) r, integral_pow_mul_exp_neg_ibp hτ0 (j + 1) r R,
      integral_pow_mul_yukawaRadialKernel_split τ j hr hrR]
    push_cast; field_simp; ring

/-- Explicit closed form for the zeroth Yukawa ball moment `yukawaBallMoment τ R 0 r`. -/
theorem yukawaBallMoment_zero_idx {τ R r : ℝ} (hτ : 0 < τ) (hr : 0 ≤ r) (hrR : r ≤ R) :
    τ ^ 2 * yukawaBallMoment τ R 0 r =
      1 - (R + 1 / τ) * Real.exp (-τ * R) * sinhOverRadius τ r := by
  have hτ0 : τ ≠ 0 := hτ.ne'
  by_cases hr0 : r = 0
  · subst hr0
    simp only [yukawaBallMoment_zero, sinhOverRadius_zero]
    rw [integral_pow_mul_exp_neg_ibp hτ0 0 0 R]
    simp only [pow_zero, one_mul, integral_exp_neg hτ0 0 R, mul_zero, Real.exp_zero]
    field_simp; ring
  · rw [yukawaBallMoment_of_ne_zero τ R 0 hr0, sinhOverRadius_of_ne_zero τ hr0,
      integral_pow_mul_yukawaRadialKernel_step1 hτ hr hrR 0]
    have hcosh0 : ∫ s in (0 : ℝ)..r, Real.cosh (τ * s) = Real.sinh (τ * r) / τ := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hasDerivAt_sinh_div hτ0 s)
        ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 r)]
      simp
    simp only [pow_zero, one_mul, pow_one, Nat.cast_zero, zero_add, hcosh0,
      integral_exp_neg hτ0 r R]
    field_simp; ring

/-- Explicit closed form for the first Yukawa ball moment `yukawaBallMoment τ R 1 r`. -/
theorem yukawaBallMoment_one_idx {τ R r : ℝ} (hτ : 0 < τ) (hr : 0 ≤ r) (hrR : r ≤ R) :
    τ ^ 2 * yukawaBallMoment τ R 1 r =
      r + (if r = 0 then 2 / τ else 2 * (1 - Real.exp (-τ * r)) / (τ ^ 2 * r)) -
        (R ^ 2 + 2 * R / τ + 2 / τ ^ 2) * Real.exp (-τ * R) * sinhOverRadius τ r := by
  have hτ0 : τ ≠ 0 := hτ.ne'
  by_cases hr0 : r = 0
  · subst hr0
    simp only [yukawaBallMoment_zero, sinhOverRadius_zero, ↓reduceIte, zero_add]
    rw [integral_pow_mul_exp_neg_ibp hτ0 1 0 R, integral_pow_mul_exp_neg_ibp hτ0 0 0 R]
    simp only [pow_zero, one_mul, zero_pow (Nat.succ_ne_zero _), zero_mul, zero_sub,
      integral_exp_neg hτ0 0 R, mul_zero, Real.exp_zero, Nat.cast_one, Nat.cast_zero, zero_add]
    field_simp; ring
  · simp only [hr0, ↓reduceIte]
    rw [yukawaBallMoment_of_ne_zero τ R 1 hr0, sinhOverRadius_of_ne_zero τ hr0,
      integral_pow_mul_yukawaRadialKernel_step1 hτ hr hrR 1,
      integral_pow_mul_cosh_ibp hτ0 0 r, integral_pow_mul_exp_neg_ibp hτ0 0 r R]
    have hsinh0 : ∫ s in (0 : ℝ)..r, Real.sinh (τ * s) = (Real.cosh (τ * r) - 1) / τ := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hasDerivAt_cosh_div hτ0 s)
        ((Real.continuous_sinh.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 r)]
      simp [sub_div]
    have hcs_sum := exp_neg_mul_cosh_add_sinh (τ * r)
    simp only [pow_zero, one_mul, pow_one, hsinh0, integral_exp_neg hτ0 r R, Nat.cast_one,
      Nat.cast_zero, zero_add]
    field_simp
    linear_combination 2 * hcs_sum

/-- Explicit closed form for the second Yukawa ball moment `yukawaBallMoment τ R 2 r`. -/
theorem yukawaBallMoment_two_idx {τ R r : ℝ} (hτ : 0 < τ) (hr : 0 ≤ r) (hrR : r ≤ R) :
    τ ^ 2 * yukawaBallMoment τ R 2 r =
      r ^ 2 + 6 / τ ^ 2 -
        (R ^ 3 + 3 * R ^ 2 / τ + 6 * R / τ ^ 2 + 6 / τ ^ 3) *
          Real.exp (-τ * R) * sinhOverRadius τ r := by
  have hτ0 : τ ≠ 0 := hτ.ne'
  have hrec := yukawaBallMoment_recurrence hτ hr hrR 0
  have h0' : yukawaBallMoment τ R 0 r =
      (1 - (R + 1 / τ) * Real.exp (-τ * R) * sinhOverRadius τ r) / τ ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hτ0), mul_comm]
    exact yukawaBallMoment_zero_idx hτ hr hrR
  rw [h0'] at hrec
  rw [hrec]
  field_simp; ring

/-! ### Three-dimensional Yukawa volume potential and spherical-mean reduction -/

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The three-dimensional Yukawa volume potential of a density `f` supported on `S ⊆ ℝ³`,
normalized by `(4 π)⁻¹` so that `(-Δ + τ²) u = f` on `S`. -/
def yukawaVolumePotential (τ : ℝ) (S : Set (EuclideanSpace ℝ (Fin 3)))
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / (4 * Real.pi)) * ∫ y in S, (Real.exp (-τ * ‖x - y‖) / ‖x - y‖) * f y

/-- Unfolding lemma for `PaperLib.EnclosureMethod.yukawaVolumePotential`. -/
theorem yukawaVolumePotential_def (τ : ℝ) (S : Set (EuclideanSpace ℝ (Fin 3)))
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    yukawaVolumePotential τ S f x =
      (1 / (4 * Real.pi)) * ∫ y in S, (Real.exp (-τ * ‖x - y‖) / ‖x - y‖) * f y :=
  by rfl

/-- Additivity of `yukawaVolumePotential` in the density. -/
theorem yukawaVolumePotential_add {τ : ℝ} {S : Set (EuclideanSpace ℝ (Fin 3))}
    {f g : EuclideanSpace ℝ (Fin 3) → ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hf : IntegrableOn (fun y ↦ (Real.exp (-τ * ‖x - y‖) / ‖x - y‖) * f y) S)
    (hg : IntegrableOn (fun y ↦ (Real.exp (-τ * ‖x - y‖) / ‖x - y‖) * g y) S) :
    yukawaVolumePotential τ S (fun y ↦ f y + g y) x =
      yukawaVolumePotential τ S f x + yukawaVolumePotential τ S g x := by
  simp only [yukawaVolumePotential_def, mul_add]
  rw [integral_add hf hg, mul_add]

/-- Homogeneity of `yukawaVolumePotential` under scalar multiplication of the density. -/
theorem yukawaVolumePotential_smul (τ c : ℝ) (S : Set (EuclideanSpace ℝ (Fin 3)))
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    yukawaVolumePotential τ S (fun y ↦ c * f y) x = c * yukawaVolumePotential τ S f x := by
  simp only [yukawaVolumePotential_def]
  rw [show (fun y : E3 ↦ (Real.exp (-τ * ‖x - y‖) / ‖x - y‖) * (c * f y)) =
      fun y ↦ c * ((Real.exp (-τ * ‖x - y‖) / ‖x - y‖) * f y) from funext fun _ ↦ by ring,
    integral_const_mul]
  ring

/-- Set-difference decomposition for `yukawaVolumePotential` on measurable nested domains. -/
theorem yukawaVolumePotential_sdiff {τ : ℝ} {S₁ S₂ : Set (EuclideanSpace ℝ (Fin 3))}
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hS₁ : MeasurableSet S₁) (hsub : S₁ ⊆ S₂)
    (hf : IntegrableOn (fun y ↦ (Real.exp (-τ * ‖x - y‖) / ‖x - y‖) * f y) S₂) :
    yukawaVolumePotential τ (S₂ \ S₁) f x =
      yukawaVolumePotential τ S₂ f x - yukawaVolumePotential τ S₁ f x := by
  simp only [yukawaVolumePotential_def]
  rw [setIntegral_sdiff hS₁ hf hsub, mul_sub]

/-- The Yukawa kernel multiplied by a continuous radial profile is integrable on any ball in `ℝ³`
for `τ ≥ 0`. -/
theorem integrableOn_yukawaKernel_mul_radial {τ R : ℝ} (hτ : 0 ≤ τ)
    (p x : EuclideanSpace ℝ (Fin 3)) {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 R)) :
    IntegrableOn (fun y ↦ (Real.exp (-τ * ‖x - y‖) / ‖x - y‖) * g ‖y - p‖)
      (Metric.ball p R) := by
  rcases le_or_gt R 0 with hR | _hR
  · rw [Metric.ball_eq_empty.mpr hR]; exact integrableOn_empty
  · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
    set M' : ℝ := max M 0
    have _hM' : 0 ≤ M' := le_max_right M 0
    have hinv_ball : IntegrableOn (fun y : E3 ↦ M' * ‖y - x‖⁻¹)
        (Metric.ball x (‖x - p‖ + R)) := by
      refine Integrable.const_mul ?_ M'
      change IntegrableOn (fun y : E3 ↦ ‖y - x‖⁻¹) (Metric.ball x (‖x - p‖ + R))
      rw [TauCeti.integrableOn_fun_norm_sub_addHaar]
      simp only [finrank_euclideanSpace_fin, Nat.reduceSub, smul_eq_mul]
      refine ((continuousOn_id.integrableOn_compact isCompact_Icc).mono_set
        Ioo_subset_Icc_self).congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
      dsimp; have hs0 : s ≠ 0 := hs.1.ne'; field_simp
    have hsub : Metric.ball p R ⊆ Metric.ball x (‖x - p‖ + R) := fun y hy ↦ by
      rw [Metric.mem_ball] at hy ⊢
      calc dist y x ≤ dist y p + dist p x := dist_triangle y p x
        _ = dist y p + ‖x - p‖ := by rw [dist_comm p x, dist_eq_norm x p]
        _ < ‖x - p‖ + R := by linarith
    have haesm : AEStronglyMeasurable
        (fun y : E3 ↦ (Real.exp (-τ * ‖x - y‖) / ‖x - y‖) * g ‖y - p‖)
        (volume.restrict (Metric.ball p R)) := by
      have h1 : Measurable (fun y : E3 ↦ Real.exp (-τ * ‖x - y‖) / ‖x - y‖) := by fun_prop
      have h2 : ContinuousOn (fun y : E3 ↦ g ‖y - p‖) (Metric.ball p R) :=
        hg.comp (continuous_id.sub continuous_const).norm.continuousOn fun y hy ↦
          ⟨norm_nonneg _, by rw [Metric.mem_ball, dist_eq_norm] at hy; exact hy.le⟩
      exact h1.aestronglyMeasurable.mul (h2.aestronglyMeasurable measurableSet_ball)
    refine (hinv_ball.mono_set hsub).mono' haesm ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    have hyIcc : ‖y - p‖ ∈ Set.Icc 0 R :=
      ⟨norm_nonneg _, by rw [Metric.mem_ball, dist_eq_norm] at hy; exact hy.le⟩
    have hexp : Real.exp (-τ * ‖y - x‖) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [norm_nonneg (y - x)])
    rw [norm_mul, norm_div, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (norm_nonneg _), norm_sub_rev x y]
    calc Real.exp (-τ * ‖y - x‖) / ‖y - x‖ * ‖g ‖y - p‖‖
        ≤ (1 / ‖y - x‖) * M' := by gcongr; exact (hM _ hyIcc).trans (le_max_left M 0)
      _ = M' * ‖y - x‖⁻¹ := by ring

private lemma toSphere_volume_fin3_univ :
    (volume : Measure E3).toSphere Set.univ = ENNReal.ofReal (4 * Real.pi) := by
  rw [TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin]
  congr 1
  have hG : Real.Gamma ((3 : ℝ) / 2) = (1 / 2) * √Real.pi := by
    rw [show ((3 : ℝ) / 2) = (1 / 2 : ℝ) + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have hpow : Real.pi ^ ((3 : ℝ) / 2) = Real.pi * √Real.pi := by
    rw [show ((3 : ℝ) / 2) = (1 : ℝ) + 1 / 2 by norm_num,
      Real.rpow_add Real.pi_pos, Real.rpow_one, Real.sqrt_eq_rpow]
  have hsq : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [Nat.cast_ofNat, hG, hpow]; field_simp; ring

private lemma integral_toSphere_comp_inner_fin3 (v : E3) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ u : Metric.sphere (0 : E3) 1, f ⟪v, (u : E3)⟫ ∂(volume : Measure E3).toSphere =
      2 * Real.pi * ∫ t in (-1 : ℝ)..1, f (‖v‖ * t) := by
  have hsurf : (volume : Measure E3).toSphere =
      ENNReal.ofReal (4 * Real.pi) • TauCeti.Probability.uniformSphereMeasure E3 := by
    rw [TauCeti.Probability.uniformSphereMeasure_def, smul_smul, toSphere_volume_fin3_univ,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top,
      one_smul]
  rw [hsurf, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  have hmap := TauCeti.Probability.map_inner_uniformSphereMeasure
    (by rw [finrank_euclideanSpace_fin]; norm_num : 2 ≤ Module.finrank ℝ E3) v
  rw [finrank_euclideanSpace_fin, show (((3 : ℕ) : ℝ) - 1) / 2 = 1 by norm_num,
    TauCeti.Probability.betaMeasure_one_one] at hmap
  have hmeas_inner : Measurable (fun u : Metric.sphere (0 : E3) 1 ↦ ⟪v, (u : E3)⟫) :=
    (continuous_const.inner continuous_subtype_val).measurable
  have hmeas_aff : Measurable (fun z : ℝ ↦ ‖v‖ * (-1 + 2 * z)) := by fun_prop
  have hint : ∫ u : Metric.sphere (0 : E3) 1, f ⟪v, (u : E3)⟫
      ∂TauCeti.Probability.uniformSphereMeasure E3 =
      ∫ z in (0 : ℝ)..1, f (‖v‖ * (-1 + 2 * z)) := by
    calc _ = ∫ y, f y ∂((TauCeti.Probability.uniformSphereMeasure E3).map
            (fun u : Metric.sphere (0 : E3) 1 ↦ ⟪v, (u : E3)⟫)) :=
          (integral_map hmeas_inner.aemeasurable hf.aestronglyMeasurable).symm
      _ = ∫ y, f y ∂((TauCeti.Probability.uniformMeasure 0 1).map
            (fun z ↦ ‖v‖ * (-1 + 2 * z))) := by rw [hmap]
      _ = ∫ z, f (‖v‖ * (-1 + 2 * z)) ∂TauCeti.Probability.uniformMeasure 0 1 :=
          integral_map hmeas_aff.aemeasurable hf.aestronglyMeasurable
      _ = ∫ z in (0 : ℝ)..1, f (‖v‖ * (-1 + 2 * z)) := by
          rw [TauCeti.Probability.integral_uniformMeasure zero_le_one]; simp
  have hcomp : ∫ z in (0 : ℝ)..1, f (‖v‖ * (2 * z + (-1))) =
      (1 / 2 : ℝ) * ∫ t in (-1 : ℝ)..1, f (‖v‖ * t) := by
    have h := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
      (f := fun t ↦ f (‖v‖ * t)) (c := (2 : ℝ)) two_ne_zero (-1)
    norm_num at h; exact h
  rw [hint, show (fun z : ℝ ↦ f (‖v‖ * (-1 + 2 * z))) = fun z : ℝ ↦ f (‖v‖ * (2 * z + (-1))) by
      ext z; congr 2; ring, hcomp]
  ring

private lemma integral_yukawa_zonal {τ r s : ℝ} (hτ : 0 < τ) (hr : 0 < r) (hs : 0 < s)
    (hne : s ≠ r) :
    ∫ t in (-1 : ℝ)..1,
        Real.exp (-τ * √(r ^ 2 + s ^ 2 - 2 * r * s * t)) / √(r ^ 2 + s ^ 2 - 2 * r * s * t) =
      (2 / (r * s)) * yukawaRadialKernel τ r s := by
  have hpos : ∀ t ∈ uIcc (-1 : ℝ) 1, 0 < r ^ 2 + s ^ 2 - 2 * r * s * t := fun t ht ↦ by
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    have hsq : 0 < (r - s) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm)
    have _hsub : r ^ 2 + s ^ 2 - 2 * r * s * t - (r - s) ^ 2 = 2 * r * s * (1 - t) := by ring
    linarith [mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hr.le) hs.le) (sub_nonneg.mpr ht.2)]
  have hd : ∀ t ∈ uIcc (-1 : ℝ) 1,
      HasDerivAt (fun u : ℝ ↦ Real.exp (-τ * √(r ^ 2 + s ^ 2 - 2 * r * s * u)) / (τ * r * s))
        (Real.exp (-τ * √(r ^ 2 + s ^ 2 - 2 * r * s * t)) / √(r ^ 2 + s ^ 2 - 2 * r * s * t)) t :=
    fun t ht ↦ by
      have hpt := hpos t ht
      have hlin : HasDerivAt (fun u : ℝ ↦ r ^ 2 + s ^ 2 - 2 * r * s * u) (-(2 * r * s)) t := by
        simpa using ((hasDerivAt_id t).const_mul (2 * r * s)).const_sub (r ^ 2 + s ^ 2)
      refine ((((hlin.sqrt hpt.ne').const_mul (-τ)).exp).div_const (τ * r * s)).congr_deriv ?_
      have hτ0 := hτ.ne'; have hr0 := hr.ne'; have hs0 := hs.ne'
      have _hsq0 := (Real.sqrt_pos.mpr hpt).ne'; field_simp
  have hcont : ContinuousOn (fun t : ℝ ↦ Real.exp (-τ * √(r ^ 2 + s ^ 2 - 2 * r * s * t)) /
      √(r ^ 2 + s ^ 2 - 2 * r * s * t)) (uIcc (-1 : ℝ) 1) :=
    ContinuousOn.div
      (Real.continuous_exp.comp (continuous_const.mul (Real.continuous_sqrt.comp
        (continuous_const.sub (continuous_const.mul continuous_id))))).continuousOn
      (Real.continuous_sqrt.comp
        (continuous_const.sub (continuous_const.mul continuous_id))).continuousOn
      (fun t ht ↦ (Real.sqrt_pos.mpr (hpos t ht)).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable,
    show r ^ 2 + s ^ 2 - 2 * r * s * 1 = (r - s) ^ 2 by ring,
    show r ^ 2 + s ^ 2 - 2 * r * s * (-1) = (r + s) ^ 2 by ring,
    Real.sqrt_sq_eq_abs, Real.sqrt_sq (by linarith : 0 ≤ r + s), yukawaRadialKernel_def]
  have hτ0 := hτ.ne'; have hr0 := hr.ne'; have hs0 := hs.ne'; field_simp

/-- **Three-dimensional Yukawa spherical-mean reduction.** For `τ > 0`, `R ≥ 0`, and any radial
density `y ↦ g ‖y - p‖` with `g` continuous on `[0, R]`, the three-dimensional Yukawa volume
potential over `Metric.ball p R` reduces to a one-dimensional radial integral against
`yukawaRadialKernel`. -/
theorem yukawaVolumePotential_ball_radial {τ R : ℝ} (hτ : 0 < τ) (hR : 0 ≤ R)
    (p x : EuclideanSpace ℝ (Fin 3))
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 R)) :
    yukawaVolumePotential τ (Metric.ball p R) (fun y ↦ g ‖y - p‖) x =
      if ‖x - p‖ = 0 then
        ∫ s in (0 : ℝ)..R, s * Real.exp (-τ * s) * g s
      else
        (1 / ‖x - p‖) * ∫ s in (0 : ℝ)..R, s * yukawaRadialKernel τ ‖x - p‖ s * g s := by
  rcases eq_or_lt_of_le hR with rfl | hRpos
  · simp [yukawaVolumePotential_def]
  · rw [yukawaVolumePotential_def, TauCeti.setIntegral_ball_eq_setIntegral_ball_zero_add _ p R]
    set x₀ : E3 := x - p with hx₀_def
    simp_rw [show ∀ y : E3, x - (y + p) = x₀ - y from fun y ↦ by rw [hx₀_def]; abel,
      add_sub_cancel_right]
    have hint0 : IntegrableOn (fun y : E3 ↦ (Real.exp (-τ * ‖x₀ - y‖) / ‖x₀ - y‖) * g ‖y‖)
        (Metric.ball 0 R) := by
      simpa only [sub_zero] using integrableOn_yukawaKernel_mul_radial hτ.le 0 x₀ hg
    rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo hint0, finrank_euclideanSpace_fin]
    simp only [Nat.reduceSub, smul_eq_mul]
    have hpi : (4 * Real.pi) ≠ 0 := by positivity
    by_cases hr0 : ‖x₀‖ = 0
    · simp only [hr0, ↓reduceIte]
      have hx0 : x₀ = 0 := norm_eq_zero.mp hr0
      have hcongr : ∀ s ∈ Ioo (0 : ℝ) R,
          s ^ 2 * ∫ u : Metric.sphere (0 : E3) 1,
              (Real.exp (-τ * ‖x₀ - s • (u : E3)‖) / ‖x₀ - s • (u : E3)‖) * g ‖s • (u : E3)‖
            ∂(volume : Measure E3).toSphere = (4 * Real.pi) * (s * Real.exp (-τ * s) * g s) := by
        intro s hs
        have hsnorm : ∀ u : Metric.sphere (0 : E3) 1, ‖s • (u : E3)‖ = s := fun u ↦ by
          rw [norm_smul, Real.norm_of_nonneg hs.1.le, norm_eq_of_mem_sphere u, mul_one]
        simp_rw [hx0, zero_sub, norm_neg, hsnorm]
        rw [integral_const, Measure.real, toSphere_volume_fin3_univ,
          ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
        have hs0 := hs.1.ne'; field_simp
      rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul, ← mul_assoc,
        one_div_mul_cancel hpi, one_mul, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le hRpos.le]
    · simp only [hr0, ↓reduceIte]
      have hrpos : 0 < ‖x₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr0)
      have hae_ne : ∀ᵐ s : ℝ, s ≠ ‖x₀‖ := by
        rw [ae_iff, show {s : ℝ | ¬s ≠ ‖x₀‖} = {‖x₀‖} by ext s; simp]; exact measure_singleton _
      have hcongr_ae : ∀ᵐ s : ℝ, s ∈ Ioo (0 : ℝ) R →
          s ^ 2 * ∫ u : Metric.sphere (0 : E3) 1,
              (Real.exp (-τ * ‖x₀ - s • (u : E3)‖) / ‖x₀ - s • (u : E3)‖) * g ‖s • (u : E3)‖
            ∂(volume : Measure E3).toSphere =
          (4 * Real.pi * (1 / ‖x₀‖)) * (s * yukawaRadialKernel τ ‖x₀‖ s * g s) := by
        filter_upwards [hae_ne] with s hne hs
        have hsnorm : ∀ u : Metric.sphere (0 : E3) 1, ‖s • (u : E3)‖ = s := fun u ↦ by
          rw [norm_smul, Real.norm_of_nonneg hs.1.le, norm_eq_of_mem_sphere u, mul_one]
        have hdist : ∀ u : Metric.sphere (0 : E3) 1, ‖x₀ - s • (u : E3)‖ =
            √(‖x₀‖ ^ 2 + s ^ 2 - 2 * s * ⟪x₀, (u : E3)⟫) := fun u ↦ by
          rw [← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real, inner_smul_right, hsnorm u]
          congr 1; ring
        simp_rw [hsnorm, hdist]; rw [integral_mul_const]
        set F : ℝ → ℝ := fun y ↦
          Real.exp (-τ * √(‖x₀‖ ^ 2 + s ^ 2 - 2 * s * y)) / √(‖x₀‖ ^ 2 + s ^ 2 - 2 * s * y)
        have hF : Measurable F := by unfold F; fun_prop
        change s ^ 2 * ((∫ u : Metric.sphere (0 : E3) 1, F ⟪x₀, (u : E3)⟫
          ∂(volume : Measure E3).toSphere) * g s) = _
        rw [integral_toSphere_comp_inner_fin3 x₀ hF,
          show (fun t : ℝ ↦ F (‖x₀‖ * t)) = fun t ↦
            Real.exp (-τ * √(‖x₀‖ ^ 2 + s ^ 2 - 2 * ‖x₀‖ * s * t)) /
              √(‖x₀‖ ^ 2 + s ^ 2 - 2 * ‖x₀‖ * s * t) from funext fun t ↦ by
            dsimp [F]; rw [show ‖x₀‖ ^ 2 + s ^ 2 - 2 * s * (‖x₀‖ * t) =
              ‖x₀‖ ^ 2 + s ^ 2 - 2 * ‖x₀‖ * s * t by ring],
          integral_yukawa_zonal hτ hrpos hs.1 hne]
        have hs0 := hs.1.ne'; field_simp; ring
      rw [setIntegral_congr_ae measurableSet_Ioo hcongr_ae, integral_const_mul, ← mul_assoc,
        show (1 / (4 * Real.pi)) * (4 * Real.pi * (1 / ‖x₀‖)) = 1 / ‖x₀‖ by field_simp,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hRpos.le]

/-- Specialization of `yukawaVolumePotential_ball_radial` to radial power densities
`y ↦ ‖y - p‖ ^ j`. -/
theorem yukawaVolumePotential_ball_pow {τ R : ℝ} (hτ : 0 < τ) (hR : 0 ≤ R)
    (p x : EuclideanSpace ℝ (Fin 3)) (j : ℕ) :
    yukawaVolumePotential τ (Metric.ball p R) (fun y ↦ ‖y - p‖ ^ j) x =
      yukawaBallMoment τ R j ‖x - p‖ := by
  rw [yukawaVolumePotential_ball_radial hτ hR p x (continuous_pow j).continuousOn,
    yukawaBallMoment_def]
  split_ifs
  · congr 1 with s; rw [pow_succ']; ring
  · congr 2 with s; rw [pow_succ']; ring

/-- Integrability of the Yukawa kernel multiplied by the inverse radial distance `‖y - p‖⁻¹`
on any ball `Metric.ball p R` in `ℝ³` for `τ ≥ 0`. -/
theorem integrableOn_yukawaKernel_mul_inv_norm {τ R : ℝ} (hτ : 0 ≤ τ)
    (p x : EuclideanSpace ℝ (Fin 3)) :
    IntegrableOn (fun y ↦ (Real.exp (-τ * ‖x - y‖) / ‖x - y‖) * ‖y - p‖⁻¹)
      (Metric.ball p R) := by
  rcases le_or_gt R 0 with hR | hR
  · rw [Metric.ball_eq_empty.mpr hR]; exact integrableOn_empty
  · have hinv_sq : ∀ c : E3, ∀ r > 0, IntegrableOn (fun y : E3 ↦ (‖y - c‖ ^ 2)⁻¹)
        (Metric.ball c r) := fun c r _hr ↦ by
      refine (TauCeti.integrableOn_fun_norm_sub_addHaar
        (f := fun t : ℝ ↦ (t ^ 2)⁻¹) (c := c) (r := r) (μ := volume)).mpr ?_
      simp only [finrank_euclideanSpace_fin, Nat.reduceSub, smul_eq_mul]
      refine (((continuousOn_const (c := (1 : ℝ))).integrableOn_compact isCompact_Icc).mono_set
        Ioo_subset_Icc_self).congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
      dsimp; have hs0 : s ≠ 0 := hs.1.ne'; field_simp
    have hsub : Metric.ball p R ⊆ Metric.ball x (‖x - p‖ + R) := fun y hy ↦ by
      rw [Metric.mem_ball] at hy ⊢
      calc dist y x ≤ dist y p + dist p x := dist_triangle y p x
        _ = dist y p + ‖x - p‖ := by rw [dist_comm p x, dist_eq_norm x p]
        _ < ‖x - p‖ + R := by linarith
    have hdom : IntegrableOn (fun y : E3 ↦ (‖y - x‖ ^ 2)⁻¹ + (‖y - p‖ ^ 2)⁻¹)
        (Metric.ball p R) :=
      ((hinv_sq x (‖x - p‖ + R) (by linarith [norm_nonneg (x - p)])).mono_set hsub).add
        (hinv_sq p R hR)
    have haesm : AEStronglyMeasurable
        (fun y : E3 ↦ (Real.exp (-τ * ‖x - y‖) / ‖x - y‖) * ‖y - p‖⁻¹)
        (volume.restrict (Metric.ball p R)) :=
      (by fun_prop : Measurable fun y : E3 ↦
        (Real.exp (-τ * ‖x - y‖) / ‖x - y‖) * ‖y - p‖⁻¹).aestronglyMeasurable
    refine hdom.mono' haesm ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with y _
    have hexp : Real.exp (-τ * ‖y - x‖) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [norm_nonneg (y - x)])
    rw [norm_mul, norm_div, norm_inv, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (norm_nonneg _), norm_sub_rev x y]
    have hamgm : ‖y - x‖⁻¹ * ‖y - p‖⁻¹ ≤ (‖y - x‖ ^ 2)⁻¹ + (‖y - p‖ ^ 2)⁻¹ := by
      have _hsq : 0 ≤ (‖y - x‖⁻¹ - ‖y - p‖⁻¹) ^ 2 := sq_nonneg _
      have _hnn : 0 ≤ ‖y - x‖⁻¹ * ‖y - p‖⁻¹ := by positivity
      nlinarith [inv_pow ‖y - x‖ 2, inv_pow ‖y - p‖ 2]
    calc Real.exp (-τ * ‖y - x‖) / ‖y - x‖ * ‖y - p‖⁻¹
        ≤ (1 / ‖y - x‖) * ‖y - p‖⁻¹ := by gcongr
      _ = ‖y - x‖⁻¹ * ‖y - p‖⁻¹ := by rw [one_div]
      _ ≤ (‖y - x‖ ^ 2)⁻¹ + (‖y - p‖ ^ 2)⁻¹ := hamgm

/-- Closed-form evaluation of the three-dimensional Yukawa volume potential of the inverse-distance
density `y ↦ ‖y - p‖⁻¹` (`j = -1` radial moment) on `Metric.ball p R` for `‖x - p‖ ≤ R`. -/
theorem yukawaVolumePotential_ball_inv {τ R : ℝ} (hτ : 0 < τ)
    {p x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x - p‖ ≤ R) :
    yukawaVolumePotential τ (Metric.ball p R) (fun y ↦ ‖y - p‖⁻¹) x =
      (if ‖x - p‖ = 0 then (1 - Real.exp (-τ * R)) / τ
        else ((1 - Real.exp (-τ * ‖x - p‖)) / ‖x - p‖ -
          Real.exp (-τ * R) * sinhOverRadius τ ‖x - p‖) / τ ^ 2) := by
  have hR : 0 ≤ R := (norm_nonneg _).trans hx
  rcases eq_or_lt_of_le hR with rfl | hRpos
  · have hx0 : ‖x - p‖ = 0 := le_antisymm hx (norm_nonneg _)
    simp [yukawaVolumePotential_def, hx0]
  · rw [yukawaVolumePotential_def, TauCeti.setIntegral_ball_eq_setIntegral_ball_zero_add _ p R]
    set x₀ : E3 := x - p with hx₀_def
    simp_rw [show ∀ y : E3, x - (y + p) = x₀ - y from fun y ↦ by rw [hx₀_def]; abel,
      add_sub_cancel_right]
    have hint0 : IntegrableOn (fun y : E3 ↦ (Real.exp (-τ * ‖x₀ - y‖) / ‖x₀ - y‖) * ‖y‖⁻¹)
        (Metric.ball 0 R) := by
      simpa only [sub_zero] using integrableOn_yukawaKernel_mul_inv_norm hτ.le 0 x₀
    rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo hint0, finrank_euclideanSpace_fin]
    simp only [Nat.reduceSub, smul_eq_mul]
    have hpi : (4 * Real.pi) ≠ 0 := by positivity
    have hτ0 : τ ≠ 0 := hτ.ne'
    by_cases hr0 : ‖x₀‖ = 0
    · simp only [hr0, ↓reduceIte]
      have hx0 : x₀ = 0 := norm_eq_zero.mp hr0
      have hcongr : ∀ s ∈ Ioo (0 : ℝ) R,
          s ^ 2 * ∫ u : Metric.sphere (0 : E3) 1,
              (Real.exp (-τ * ‖x₀ - s • (u : E3)‖) / ‖x₀ - s • (u : E3)‖) * ‖s • (u : E3)‖⁻¹
            ∂(volume : Measure E3).toSphere = (4 * Real.pi) * Real.exp (-τ * s) := by
        intro s hs
        have hsnorm : ∀ u : Metric.sphere (0 : E3) 1, ‖s • (u : E3)‖ = s := fun u ↦ by
          rw [norm_smul, Real.norm_of_nonneg hs.1.le, norm_eq_of_mem_sphere u, mul_one]
        simp_rw [hx0, zero_sub, norm_neg, hsnorm]
        rw [integral_const, Measure.real, toSphere_volume_fin3_univ,
          ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
        have hs0 := hs.1.ne'; field_simp
      rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul, ← mul_assoc,
        one_div_mul_cancel hpi, one_mul, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le hRpos.le, integral_exp_neg hτ0 0 R, mul_zero,
        Real.exp_zero]
    · simp only [hr0, ↓reduceIte]
      have hrpos : 0 < ‖x₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr0)
      have hae_ne : ∀ᵐ s : ℝ, s ≠ ‖x₀‖ := by
        rw [ae_iff, show {s : ℝ | ¬s ≠ ‖x₀‖} = {‖x₀‖} by ext s; simp]; exact measure_singleton _
      have hcongr_ae : ∀ᵐ s : ℝ, s ∈ Ioo (0 : ℝ) R →
          s ^ 2 * ∫ u : Metric.sphere (0 : E3) 1,
              (Real.exp (-τ * ‖x₀ - s • (u : E3)‖) / ‖x₀ - s • (u : E3)‖) * ‖s • (u : E3)‖⁻¹
            ∂(volume : Measure E3).toSphere =
          (4 * Real.pi * (1 / ‖x₀‖)) * yukawaRadialKernel τ ‖x₀‖ s := by
        filter_upwards [hae_ne] with s hne hs
        have hsnorm : ∀ u : Metric.sphere (0 : E3) 1, ‖s • (u : E3)‖ = s := fun u ↦ by
          rw [norm_smul, Real.norm_of_nonneg hs.1.le, norm_eq_of_mem_sphere u, mul_one]
        have hdist : ∀ u : Metric.sphere (0 : E3) 1, ‖x₀ - s • (u : E3)‖ =
            √(‖x₀‖ ^ 2 + s ^ 2 - 2 * s * ⟪x₀, (u : E3)⟫) := fun u ↦ by
          rw [← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real, inner_smul_right, hsnorm u]
          congr 1; ring
        simp_rw [hsnorm, hdist]; rw [integral_mul_const]
        set F : ℝ → ℝ := fun y ↦
          Real.exp (-τ * √(‖x₀‖ ^ 2 + s ^ 2 - 2 * s * y)) / √(‖x₀‖ ^ 2 + s ^ 2 - 2 * s * y)
        have hF : Measurable F := by unfold F; fun_prop
        change s ^ 2 * ((∫ u : Metric.sphere (0 : E3) 1, F ⟪x₀, (u : E3)⟫
          ∂(volume : Measure E3).toSphere) * s⁻¹) = _
        rw [integral_toSphere_comp_inner_fin3 x₀ hF,
          show (fun t : ℝ ↦ F (‖x₀‖ * t)) = fun t ↦
            Real.exp (-τ * √(‖x₀‖ ^ 2 + s ^ 2 - 2 * ‖x₀‖ * s * t)) /
              √(‖x₀‖ ^ 2 + s ^ 2 - 2 * ‖x₀‖ * s * t) from funext fun t ↦ by
            dsimp [F]; rw [show ‖x₀‖ ^ 2 + s ^ 2 - 2 * s * (‖x₀‖ * t) =
              ‖x₀‖ ^ 2 + s ^ 2 - 2 * ‖x₀‖ * s * t by ring],
          integral_yukawa_zonal hτ hrpos hs.1 hne]
        have hs0 := hs.1.ne'; field_simp; ring
      rw [setIntegral_congr_ae measurableSet_Ioo hcongr_ae, integral_const_mul, ← mul_assoc,
        show (1 / (4 * Real.pi)) * (4 * Real.pi * (1 / ‖x₀‖)) = 1 / ‖x₀‖ by field_simp,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hRpos.le]
      have hcontK : Continuous (yukawaRadialKernel τ ‖x₀‖) := by
        unfold yukawaRadialKernel; fun_prop
      rw [← intervalIntegral.integral_add_adjacent_intervals
          (hcontK.intervalIntegrable 0 ‖x₀‖) (hcontK.intervalIntegrable ‖x₀‖ R)]
      have hint1 : ∫ s in (0 : ℝ)..‖x₀‖, yukawaRadialKernel τ ‖x₀‖ s =
          (Real.exp (-τ * ‖x₀‖) / τ) * ((Real.cosh (τ * ‖x₀‖) - 1) / τ) := by
        calc ∫ s in (0 : ℝ)..‖x₀‖, yukawaRadialKernel τ ‖x₀‖ s
            = ∫ s in (0 : ℝ)..‖x₀‖, (Real.exp (-τ * ‖x₀‖) / τ) * Real.sinh (τ * s) :=
              intervalIntegral.integral_congr fun s hs ↦ by
                rw [uIcc_of_le hrpos.le] at hs; rw [yukawaRadialKernel_of_le τ hs.2]; ring
          _ = (Real.exp (-τ * ‖x₀‖) / τ) * ∫ s in (0 : ℝ)..‖x₀‖, Real.sinh (τ * s) :=
              intervalIntegral.integral_const_mul _ _
          _ = (Real.exp (-τ * ‖x₀‖) / τ) * ((Real.cosh (τ * ‖x₀‖) - 1) / τ) := by
              rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
                (fun s _ ↦ hasDerivAt_cosh_div hτ0 s)
                ((Real.continuous_sinh.comp
                  (continuous_const.mul continuous_id)).intervalIntegrable 0 ‖x₀‖)]
              simp [sub_div]
      have hint2 : ∫ s in ‖x₀‖..R, yukawaRadialKernel τ ‖x₀‖ s =
          (Real.sinh (τ * ‖x₀‖) / τ) *
            ((Real.exp (-τ * ‖x₀‖) - Real.exp (-τ * R)) / τ) := by
        calc ∫ s in ‖x₀‖..R, yukawaRadialKernel τ ‖x₀‖ s
            = ∫ s in ‖x₀‖..R, (Real.sinh (τ * ‖x₀‖) / τ) * Real.exp (-τ * s) :=
              intervalIntegral.integral_congr fun s hs ↦ by
                rw [uIcc_of_le hx] at hs; rw [yukawaRadialKernel_of_ge τ hs.1]; ring
          _ = (Real.sinh (τ * ‖x₀‖) / τ) * ∫ s in ‖x₀‖..R, Real.exp (-τ * s) :=
              intervalIntegral.integral_const_mul _ _
          _ = (Real.sinh (τ * ‖x₀‖) / τ) *
                ((Real.exp (-τ * ‖x₀‖) - Real.exp (-τ * R)) / τ) := by
              rw [integral_exp_neg hτ0 ‖x₀‖ R]
      rw [hint1, hint2, sinhOverRadius_of_ne_zero τ hr0]
      have hcs := exp_neg_mul_cosh_add_sinh (‖x₀‖ * τ)
      field_simp
      linear_combination (1 : ℝ) * hcs

/-- Exact `j = 1` Yukawa ball moment recurrence expressing the first moment potential
`yukawaVolumePotential τ (Metric.ball p R) (fun y ↦ ‖y - p‖) x` in terms of the `j = -1`
inverse-distance potential `yukawaVolumePotential τ (Metric.ball p R) (fun y ↦ ‖y - p‖⁻¹) x`. -/
theorem yukawaVolumePotential_ball_pow_one_eq {τ R : ℝ} (hτ : 0 < τ)
    {p x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x - p‖ ≤ R) :
    yukawaVolumePotential τ (Metric.ball p R) (fun y ↦ ‖y - p‖) x =
      (2 / τ ^ 2) * yukawaVolumePotential τ (Metric.ball p R) (fun y ↦ ‖y - p‖⁻¹) x +
        (‖x - p‖ - (R + 2 / τ) * R * Real.exp (-τ * R) * sinhOverRadius τ ‖x - p‖) / τ ^ 2 := by
  have hR : 0 ≤ R := (norm_nonneg _).trans hx
  have hτ0 : τ ≠ 0 := hτ.ne'
  have h1 := yukawaVolumePotential_ball_pow hτ hR p x 1
  simp only [pow_one] at h1
  rw [h1, yukawaVolumePotential_ball_inv hτ hx]
  have hm1 := yukawaBallMoment_one_idx hτ (norm_nonneg _) hx
  apply mul_left_cancel₀ (pow_ne_zero 2 hτ0)
  rw [hm1]
  by_cases hr0 : ‖x - p‖ = 0
  · simp only [hr0, ↓reduceIte, sinhOverRadius_zero]
    field_simp; ring
  · simp only [hr0, ↓reduceIte]
    field_simp; ring

/-- Annulus decomposition of the Yukawa volume potential for continuous radial densities. -/
theorem yukawaVolumePotential_annulus_radial {τ R₁ R₂ : ℝ} (hτ : 0 ≤ τ) (hR : R₁ ≤ R₂)
    (p x : EuclideanSpace ℝ (Fin 3))
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 R₂)) :
    yukawaVolumePotential τ (Metric.ball p R₂ \ Metric.ball p R₁) (fun y ↦ g ‖y - p‖) x =
      yukawaVolumePotential τ (Metric.ball p R₂) (fun y ↦ g ‖y - p‖) x -
        yukawaVolumePotential τ (Metric.ball p R₁) (fun y ↦ g ‖y - p‖) x :=
  yukawaVolumePotential_sdiff measurableSet_ball (Metric.ball_subset_ball hR)
    (integrableOn_yukawaKernel_mul_radial hτ p x hg)

/-- Non-vacuity witness: there exist `τ > 0`, `R > 0`, and `p, x ∈ ℝ³` such that the Yukawa
volume potential of the constant unit density on `Metric.ball p R` is strictly positive. -/
theorem exists_pos_yukawaVolumePotential_ball :
    ∃ (τ R : ℝ) (p x : EuclideanSpace ℝ (Fin 3)),
      0 < τ ∧ 0 < R ∧ 0 < yukawaVolumePotential τ (Metric.ball p R) (fun _ ↦ 1) x := by
  refine ⟨1, 1, 0, 0, zero_lt_one, zero_lt_one, ?_⟩
  have h := yukawaVolumePotential_ball_pow (τ := 1) (R := 1) zero_lt_one zero_le_one 0 0 0
  simp only [pow_zero, sub_self, norm_zero, yukawaBallMoment_zero, zero_add, pow_one,
    neg_mul, one_mul] at h
  rw [h]
  exact intervalIntegral.integral_pos zero_lt_one
    (continuous_id.mul (Real.continuous_exp.comp continuous_neg)).continuousOn
    (fun s hs ↦ mul_nonneg hs.1.le (Real.exp_pos _).le)
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, mul_pos (by norm_num) (Real.exp_pos _)⟩

end PaperLib.EnclosureMethod
