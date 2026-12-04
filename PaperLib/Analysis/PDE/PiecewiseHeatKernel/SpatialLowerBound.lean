module

public import PaperLib.Analysis.PDE.PiecewiseHeatKernel.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Spatial Increment $L^2$ Lower Bound for the Piecewise-Constant Heat Kernel

This module establishes the Zili–Zougar condition $H_1(I)$ — a uniform linear lower bound for
the space-time $L^2$ norm of spatial increments of the Chen–Zili fundamental solution
`TauCeti.PDE.piecewiseHeatKernel` on compact half-line intervals $I \subset [0, \infty)$ and
$I \subset (-\infty, 0]$ — via an elementary direct Gaussian calculation without Fourier methods.

## Main declarations

* `TauCeti.PDE.piecewiseCoord_of_nonneg`, `TauCeti.PDE.piecewiseCoord_swap_neg`,
  `TauCeti.PDE.piecewiseHeatKernel_swap_neg`: nonnegativity formula for the travel-time coordinate
  and exact left–right reflection symmetry exchanging $(a_1, \rho_1) \leftrightarrow (a_2, \rho_2)$.
* `TauCeti.PDE.integrable_piecewiseHeatKernel_sub_sq`: spatial square-integrability of
  $z \mapsto (G(s, x, z) - G(s, y, z))^2$ for every $s > 0$ and $x, y \in \mathbb{R}$.
* `TauCeti.PDE.intervalIntegrable_integral_piecewiseHeatKernel_sub_sq`: interval integrability of
  $s \mapsto \int_{\mathbb{R}} (G(s, x, z) - G(s, y, z))^2\,\mathrm{d}z$ on $[0, T]$.
* `TauCeti.PDE.integral_piecewiseHeatKernel_sub_sq_lower_bound_nonneg`: explicit pointwise-in-time
  spatial $L^2$ lower bound
  $c\,s^{-1/2}(1 - \exp(-(x - y)^2 / (4 a_2 s))) \le
  \int_{\mathbb{R}} (G(s, x, z) - G(s, y, z))^2\,\mathrm{d}z$
  for all $s > 0$ and $x, y \ge 0$.
* `TauCeti.PDE.exists_spatialIncrementL2_lower_bound_nonneg`,
  `TauCeti.PDE.exists_spatialIncrementL2_lower_bound_nonpos`: condition $H_1(I)$ on any compact
  interval $I = [c, d]$ contained in $[0, \infty)$ or $(-\infty, 0]$:
  $c_0 |x - y| \le \int_0^{T_1} \int_{\mathbb{R}}
  (G(s, x, z) - G(s, y, z))^2\,\mathrm{d}z\,\mathrm{d}s$.
* `TauCeti.PDE.exists_spatialIncrementL2_lower_bound_of_ge_nonneg`,
  `TauCeti.PDE.exists_spatialIncrementL2_lower_bound_of_ge_nonpos`: time-reversed form
  $c_0 |x - y| \le \int_0^t \int_{\mathbb{R}}
  (G(t - r, x, z) - G(t - r, y, z))^2\,\mathrm{d}z\,\mathrm{d}r$
  holding uniformly for all $t \ge T_1$ and $x, y \in [c, d]$.
-/

@[expose] public section

namespace TauCeti.PDE

open MeasureTheory Real Set

/-! ### Nonnegative Travel-Time Coordinate and Reflection Symmetry -/

/-- For $x \ge 0$, the travel-time coordinate satisfies $f(x) = x / \sqrt{a_2}$ (including at
$x = 0$). -/
lemma piecewiseCoord_of_nonneg {a₁ a₂ x : ℝ} (hx : 0 ≤ x) :
    piecewiseCoord a₁ a₂ x = x / Real.sqrt a₂ := by
  rcases hx.eq_or_lt with rfl | hx'
  · rw [piecewiseCoord_zero, zero_div]
  · exact piecewiseCoord_of_pos hx'

/-- Nonnegativity of the travel-time coordinate on $[0, \infty)$. -/
lemma piecewiseCoord_nonneg {a₁ a₂ x : ℝ} (hx : 0 ≤ x) :
    0 ≤ piecewiseCoord a₁ a₂ x := by
  rw [piecewiseCoord_of_nonneg hx]
  exact div_nonneg hx (Real.sqrt_nonneg _)

/-- Reflection antisymmetry of the skew parameter under exchanging the two phases. -/
lemma piecewiseSkewBeta_swap (a₁ a₂ ρ₁ ρ₂ : ℝ) :
    piecewiseSkewBeta a₂ a₁ ρ₂ ρ₁ = -piecewiseSkewBeta a₁ a₂ ρ₁ ρ₂ := by
  rw [piecewiseSkewBeta_def, piecewiseSkewBeta_def, ← neg_div]
  congr 1 <;> ring

/-- Reflection antisymmetry of the travel-time coordinate under negating $x$ and swapping
$(a_1, a_2)$. -/
lemma piecewiseCoord_swap_neg (a₁ a₂ x : ℝ) :
    piecewiseCoord a₂ a₁ (-x) = -piecewiseCoord a₁ a₂ x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [piecewiseCoord_of_pos (neg_pos.mpr hx), piecewiseCoord_of_nonpos hx.le, neg_div]
  · simp
  · rw [piecewiseCoord_of_nonpos (neg_nonpos.mpr hx.le), piecewiseCoord_of_pos hx, neg_div]

/-- Exact reflection symmetry of the Chen–Zili fundamental solution away from $y = 0$:
$G_{a_1,a_2,\rho_1,\rho_2}(t, x, y) = G_{a_2,a_1,\rho_2,\rho_1}(t, -x, -y)$. -/
theorem piecewiseHeatKernel_swap_neg {a₁ a₂ ρ₁ ρ₂ t x y : ℝ} (hy : y ≠ 0) :
    piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ t x y =
      piecewiseHeatKernel a₂ a₁ ρ₂ ρ₁ t (-x) (-y) := by
  by_cases ht : 0 < t
  · rw [piecewiseHeatKernel_of_pos ht, piecewiseHeatKernel_of_pos ht,
      piecewiseCoord_swap_neg, piecewiseCoord_swap_neg, piecewiseSkewBeta_swap,
      Real.sign_neg, abs_neg, abs_neg]
    have hcoeff : piecewiseCoeff a₂ a₁ (-y) = piecewiseCoeff a₁ a₂ y := by
      rcases lt_or_gt_of_ne hy with hy' | hy'
      · rw [piecewiseCoeff_of_pos (neg_pos.mpr hy'), piecewiseCoeff_of_nonpos hy'.le]
      · rw [piecewiseCoeff_of_nonpos (neg_nonpos.mpr hy'.le), piecewiseCoeff_of_pos hy']
    rw [hcoeff]
    congr 2
    · congr 2; ring
    · ring
  · rw [piecewiseHeatKernel_of_nonpos (not_lt.mp ht),
      piecewiseHeatKernel_of_nonpos (not_lt.mp ht)]

/-- Reflection invariance of the spatial $L^2$ increment integral under negating $(x, y)$ and
swapping the two phases $(a_1, \rho_1) \leftrightarrow (a_2, \rho_2)$. -/
theorem integral_piecewiseHeatKernel_sub_sq_swap_neg (a₁ a₂ ρ₁ ρ₂ s x y : ℝ) :
    (∫ z : ℝ, (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ s x z -
      piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ s y z) ^ 2) =
      ∫ z : ℝ, (piecewiseHeatKernel a₂ a₁ ρ₂ ρ₁ s (-x) z -
        piecewiseHeatKernel a₂ a₁ ρ₂ ρ₁ s (-y) z) ^ 2 := by
  rw [← integral_neg_eq_self (fun z : ℝ ↦
    (piecewiseHeatKernel a₂ a₁ ρ₂ ρ₁ s (-x) z -
      piecewiseHeatKernel a₂ a₁ ρ₂ ρ₁ s (-y) z) ^ 2)]
  refine integral_congr_ae ?_
  have hne : ∀ᵐ z : ℝ ∂volume, z ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [hne] with z hz
  rw [piecewiseHeatKernel_swap_neg hz, piecewiseHeatKernel_swap_neg hz]

/-! ### Integrability of Spatial Increment $L^2$ Norms -/

/-- Spatial square-integrability of $z \mapsto (G(s, x, z) - G(s, y, z))^2$ for $s > 0$. -/
theorem integrable_piecewiseHeatKernel_sub_sq {a₁ a₂ ρ₁ ρ₂ s : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hs : 0 < s) (x y : ℝ) :
    Integrable fun z : ℝ ↦
      (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ s x z - piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ s y z) ^ 2 := by
  have hdom : Integrable fun z : ℝ ↦
      2 * ((piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ s x z) ^ 2 +
        (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ s y z) ^ 2) :=
    ((integrable_piecewiseHeatKernel_sq ha₁ ha₂ hρ₁ hρ₂ hs x).add
      (integrable_piecewiseHeatKernel_sq ha₁ ha₂ hρ₁ hρ₂ hs y)).const_mul 2
  refine hdom.mono' (((measurable_piecewiseHeatKernel_right a₁ a₂ ρ₁ ρ₂ s x).sub
    (measurable_piecewiseHeatKernel_right a₁ a₂ ρ₁ ρ₂ s y)).pow_const 2).aestronglyMeasurable
    (.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [sq_nonneg (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ s x z +
    piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ s y z)]

/-- Interval integrability of the spatial increment $L^2$ norm
$s \mapsto \int_{\mathbb{R}} (G(s, x, z) - G(s, y, z))^2\,\mathrm{d}z$ on $[0, T]$. -/
theorem intervalIntegrable_integral_piecewiseHeatKernel_sub_sq {a₁ a₂ ρ₁ ρ₂ T : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hT : 0 ≤ T) (x y : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ ∫ z : ℝ,
      (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ s x z - piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ s y z) ^ 2)
      volume 0 T := by
  obtain ⟨C, hC, hbound⟩ := integral_piecewiseHeatKernel_sq_le_rpow ha₁ ha₂ hρ₁ hρ₂
  have hmeas : StronglyMeasurable fun s : ℝ ↦ ∫ z : ℝ,
      (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ s x z - piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ s y z) ^ 2 :=
    ((((measurable_piecewiseHeatKernel_prod a₁ a₂ ρ₁ ρ₂ x).sub
      (measurable_piecewiseHeatKernel_prod a₁ a₂ ρ₁ ρ₂ y)).pow_const
        2).stronglyMeasurable).integral_prod_right'
  have hrpow : IntervalIntegrable (fun s : ℝ ↦
      (4 * C * (2 * Real.sqrt Real.pi)⁻¹) * s ^ (-(1 / 2 : ℝ))) volume 0 T :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))).const_mul _
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT] at hrpow ⊢
  refine hrpow.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hs_pos : 0 < s := hs.1
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  have h1 : (∫ z : ℝ, (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ s x z -
      piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ s y z) ^ 2) ≤
      2 * ((∫ z : ℝ, (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ s x z) ^ 2) +
        ∫ z : ℝ, (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ s y z) ^ 2) := by
    rw [← integral_add (integrable_piecewiseHeatKernel_sq ha₁ ha₂ hρ₁ hρ₂ hs_pos x)
      (integrable_piecewiseHeatKernel_sq ha₁ ha₂ hρ₁ hρ₂ hs_pos y), ← integral_const_mul]
    refine integral_mono (integrable_piecewiseHeatKernel_sub_sq ha₁ ha₂ hρ₁ hρ₂ hs_pos x y)
      (((integrable_piecewiseHeatKernel_sq ha₁ ha₂ hρ₁ hρ₂ hs_pos x).add
        (integrable_piecewiseHeatKernel_sq ha₁ ha₂ hρ₁ hρ₂ hs_pos y)).const_mul 2) fun z ↦ ?_
    nlinarith [sq_nonneg (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ s x z +
      piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ s y z)]
  have hx := hbound s hs_pos x
  have hy := hbound s hs_pos y
  linarith

/-! ### Elementary Gaussian Helpers and Pointwise Spatial Lower Bound -/

private lemma integral_Ioi_comp_div_pos (h : ℝ → ℝ) {c : ℝ} (hc : 0 < c) :
    (∫ y in Ioi (0 : ℝ), h (y / c)) = c * ∫ u in Ioi (0 : ℝ), h u := by
  have hsub := integral_comp_mul_left_Ioi h (0 : ℝ) (inv_pos.mpr hc)
  simp only [mul_zero, inv_inv, smul_eq_mul] at hsub
  have heq : (fun y : ℝ ↦ h (y / c)) = fun y ↦ h (c⁻¹ * y) :=
    funext fun y ↦ by rw [div_eq_inv_mul]
  rw [heq, hsub]

private lemma integral_Iic_comp_div_pos (h : ℝ → ℝ) {c : ℝ} (hc : 0 < c) :
    (∫ y in Iic (0 : ℝ), h (y / c)) = c * ∫ u in Iic (0 : ℝ), h u := by
  have h1 : (∫ y in Iic (0 : ℝ), h (y / c)) = ∫ y in Ioi (0 : ℝ), h (-y / c) := by
    simpa [neg_div] using (integral_comp_neg_Ioi (0 : ℝ) (fun y ↦ h (y / c))).symm
  have h2 : (∫ u in Iic (0 : ℝ), h u) = ∫ u in Ioi (0 : ℝ), h (-u) := by
    have hneg := (integral_comp_neg_Ioi (0 : ℝ) h).symm
    rwa [neg_zero] at hneg
  rw [h1, h2]
  simpa [neg_div] using integral_Ioi_comp_div_pos (fun u ↦ h (-u)) hc

private lemma integral_eq_Iic_add_Ioi {f : ℝ → ℝ}
    (h1 : IntegrableOn f (Iic 0)) (h2 : IntegrableOn f (Ioi 0)) :
    (∫ y : ℝ, f y) = (∫ y in Iic (0 : ℝ), f y) + ∫ y in Ioi (0 : ℝ), f y := by
  rw [← setIntegral_univ, ← Iic_union_Ioi,
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi h1 h2]

private lemma integrable_exp_neg_sub_sq_div_single {s : ℝ} (hs : 0 < s) (c : ℝ) :
    Integrable fun u : ℝ ↦ Real.exp (-((c - u) ^ 2) / s) :=
  ((integrable_exp_neg_mul_sq (b := s⁻¹) (inv_pos.mpr hs)).comp_sub_right c).congr
    (.of_forall fun u ↦ by dsimp only; congr 1; ring)

private lemma integral_exp_neg_sub_sq_div_single {s : ℝ} (hs : 0 < s) (c : ℝ) :
    (∫ u : ℝ, Real.exp (-((c - u) ^ 2) / s)) = Real.sqrt (Real.pi * s) := by
  rw [show (fun u : ℝ ↦ Real.exp (-((c - u) ^ 2) / s)) =
      fun u ↦ Real.exp (-s⁻¹ * (u - c) ^ 2) from funext fun u ↦ by congr 1; ring,
    integral_sub_right_eq_self (fun u : ℝ ↦ Real.exp (-s⁻¹ * u ^ 2)) c, integral_gaussian]
  congr 1; field_simp

private lemma integral_gaussian_diff_sq {s : ℝ} (hs : 0 < s) (a b : ℝ) :
    (∫ u : ℝ, (Real.exp (-((a - u) ^ 2) / (2 * s)) -
      Real.exp (-((b - u) ^ 2) / (2 * s))) ^ 2) =
      2 * Real.sqrt (Real.pi * s) * (1 - Real.exp (-((a - b) ^ 2) / (4 * s))) := by
  have h1 : Integrable fun u : ℝ ↦ Real.exp (-((a - u) ^ 2) / s) :=
    integrable_exp_neg_sub_sq_div_single hs a
  have h2 : Integrable fun u : ℝ ↦ Real.exp (-((b - u) ^ 2) / s) :=
    integrable_exp_neg_sub_sq_div_single hs b
  have h3 : Integrable fun u : ℝ ↦
      2 * Real.exp (-((a - b) ^ 2) / (4 * s)) *
        Real.exp (-(((a + b) / 2 - u) ^ 2) / s) :=
    (integrable_exp_neg_sub_sq_div_single hs ((a + b) / 2)).const_mul _
  have hexpand : (fun u : ℝ ↦ (Real.exp (-((a - u) ^ 2) / (2 * s)) -
      Real.exp (-((b - u) ^ 2) / (2 * s))) ^ 2) = fun u : ℝ ↦
      Real.exp (-((a - u) ^ 2) / s) + Real.exp (-((b - u) ^ 2) / s) -
        2 * Real.exp (-((a - b) ^ 2) / (4 * s)) *
          Real.exp (-(((a + b) / 2 - u) ^ 2) / s) := by
    ext u
    have hsqA : (Real.exp (-((a - u) ^ 2) / (2 * s))) ^ 2 = Real.exp (-((a - u) ^ 2) / s) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hsqB : (Real.exp (-((b - u) ^ 2) / (2 * s))) ^ 2 = Real.exp (-((b - u) ^ 2) / s) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hcross : Real.exp (-((a - u) ^ 2) / (2 * s)) * Real.exp (-((b - u) ^ 2) / (2 * s)) =
        Real.exp (-((a - b) ^ 2) / (4 * s)) * Real.exp (-(((a + b) / 2 - u) ^ 2) / s) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    linear_combination hsqA + hsqB - 2 * hcross
  have h12 : Integrable fun u : ℝ ↦
      Real.exp (-((a - u) ^ 2) / s) + Real.exp (-((b - u) ^ 2) / s) := h1.add h2
  rw [hexpand, integral_sub h12 h3, integral_add h1 h2, integral_const_mul,
    integral_exp_neg_sub_sq_div_single hs a, integral_exp_neg_sub_sq_div_single hs b,
    integral_exp_neg_sub_sq_div_single hs ((a + b) / 2)]
  ring

private lemma quadratic_skew_lower_bound {β : ℝ} (hβ : β ≠ 1) (p q : ℝ) :
    p ^ 2 + q ^ 2 ≤
      max 2 ((2 * β ^ 2 + 1) / (1 - β) ^ 2) * ((p + β * q) ^ 2 + (1 - β) ^ 2 * q ^ 2) := by
  have h1β : 0 < (1 - β) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hβ.symm)
  set K := max 2 ((2 * β ^ 2 + 1) / (1 - β) ^ 2)
  have hK1 : 2 ≤ K := le_max_left _ _
  have hK2 : 2 * β ^ 2 + 1 ≤ K * (1 - β) ^ 2 :=
    (div_le_iff₀ h1β).mp (le_max_right _ _)
  have hbase : p ^ 2 ≤ 2 * (p + β * q) ^ 2 + 2 * β ^ 2 * q ^ 2 := by
    nlinarith [sq_nonneg (p + 2 * β * q)]
  have hA : 2 * (p + β * q) ^ 2 ≤ K * (p + β * q) ^ 2 :=
    mul_le_mul_of_nonneg_right hK1 (sq_nonneg _)
  have hB : (2 * β ^ 2 + 1) * q ^ 2 ≤ K * (1 - β) ^ 2 * q ^ 2 :=
    mul_le_mul_of_nonneg_right hK2 (sq_nonneg _)
  nlinarith

/-- Explicit pointwise-in-time spatial $L^2$ increment lower bound for $x, y \ge 0$ and $s > 0$:
$c\,s^{-1/2}\bigl(1 - \exp(-(x - y)^2 / (4 a_2 s))\bigr) \le
\int_{\mathbb{R}} (G(s, x, z) - G(s, y, z))^2\,\mathrm{d}z$. -/
theorem integral_piecewiseHeatKernel_sub_sq_lower_bound_nonneg {a₁ a₂ ρ₁ ρ₂ s x y : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hs : 0 < s)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    min (Real.sqrt a₁)⁻¹ (Real.sqrt a₂)⁻¹ *
        (max 2 ((2 * (piecewiseSkewBeta a₁ a₂ ρ₁ ρ₂) ^ 2 + 1) /
          (1 - piecewiseSkewBeta a₁ a₂ ρ₁ ρ₂) ^ 2))⁻¹ *
        (Real.sqrt Real.pi)⁻¹ * (Real.sqrt s)⁻¹ *
        (1 - Real.exp (-((x - y) ^ 2) / (4 * a₂ * s))) ≤
      ∫ z : ℝ, (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ s x z -
        piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ s y z) ^ 2 := by
  set β := piecewiseSkewBeta a₁ a₂ ρ₁ ρ₂
  set a := piecewiseCoord a₁ a₂ x
  set b := piecewiseCoord a₁ a₂ y
  set K := max 2 ((2 * β ^ 2 + 1) / (1 - β) ^ 2)
  set cmin := min (Real.sqrt a₁)⁻¹ (Real.sqrt a₂)⁻¹
  set h : ℝ → ℝ := fun u ↦
    Real.exp (-((a - u) ^ 2) / (2 * s)) - Real.exp (-((b - u) ^ 2) / (2 * s))
  have hβ_lt : |β| < 1 := abs_piecewiseSkewBeta_lt_one ha₁ ha₂ hρ₁ hρ₂
  have hβ_ne : β ≠ 1 := ne_of_lt (abs_lt.mp hβ_lt).2
  have hK_pos : 0 < K := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have ha_nn : 0 ≤ a := piecewiseCoord_nonneg hx
  have hb_nn : 0 ≤ b := piecewiseCoord_nonneg hy
  have hs₁ : 0 < Real.sqrt a₁ := Real.sqrt_pos.mpr ha₁
  have hs₂ : 0 < Real.sqrt a₂ := Real.sqrt_pos.mpr ha₂
  have hh_sq : Integrable fun u : ℝ ↦ (h u) ^ 2 := by
    have hdom : Integrable fun u : ℝ ↦
        2 * (Real.exp (-((a - u) ^ 2) / s) + Real.exp (-((b - u) ^ 2) / s)) :=
      ((integrable_exp_neg_sub_sq_div_single hs a).add
        (integrable_exp_neg_sub_sq_div_single hs b)).const_mul 2
    refine hdom.mono' (by fun_prop) (.of_forall fun u ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hA : (Real.exp (-((a - u) ^ 2) / (2 * s))) ^ 2 = Real.exp (-((a - u) ^ 2) / s) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hB : (Real.exp (-((b - u) ^ 2) / (2 * s))) ^ 2 = Real.exp (-((b - u) ^ 2) / s) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    nlinarith [sq_nonneg (Real.exp (-((a - u) ^ 2) / (2 * s)) +
      Real.exp (-((b - u) ^ 2) / (2 * s)))]
  have hh_neg_sq : Integrable fun u : ℝ ↦ (h (-u)) ^ 2 := hh_sq.comp_neg
  have hh_comb_sq : Integrable fun u : ℝ ↦ (h u + β * h (-u)) ^ 2 := by
    have hdom : Integrable fun u : ℝ ↦ 2 * ((h u) ^ 2 + β ^ 2 * (h (-u)) ^ 2) :=
      (hh_sq.add (hh_neg_sq.const_mul (β ^ 2))).const_mul 2
    refine hdom.mono' (by fun_prop) (.of_forall fun u ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (h u - β * h (-u))]
  have hint := integrable_piecewiseHeatKernel_sub_sq ha₁ ha₂ hρ₁ hρ₂ hs x y
  rw [integral_eq_Iic_add_Ioi hint.integrableOn hint.integrableOn]
  have hL : (∫ z in Iic (0 : ℝ), (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ s x z -
      piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ s y z) ^ 2) =
      (2 * Real.pi * s)⁻¹ * (Real.sqrt a₁)⁻¹ *
        ((1 - β) ^ 2 * ∫ u in Ioi (0 : ℝ), (h (-u)) ^ 2) := by
    rw [integral_Iic_eq_integral_Iio]
    have hcongr : EqOn (fun z : ℝ ↦ (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ s x z -
        piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ s y z) ^ 2)
        (fun z : ℝ ↦ ((Real.sqrt (2 * Real.pi * s))⁻¹ * (Real.sqrt a₁)⁻¹ * (1 - β)) ^ 2 *
          (h (z / Real.sqrt a₁)) ^ 2) (Iio 0) := fun z hz ↦ by
      dsimp only
      rw [piecewiseHeatKernel_of_pos_of_neg hs hz, piecewiseHeatKernel_of_pos_of_neg hs hz]
      have hz_div : z / Real.sqrt a₁ < 0 := div_neg_of_neg_of_pos hz hs₁
      have h1 : |a| + |z / Real.sqrt a₁| = a - z / Real.sqrt a₁ := by
        rw [abs_of_nonneg ha_nn, abs_of_neg hz_div]; ring
      have h2 : |b| + |z / Real.sqrt a₁| = b - z / Real.sqrt a₁ := by
        rw [abs_of_nonneg hb_nn, abs_of_neg hz_div]; ring
      simp only [a, b, β, h] at h1 h2 ⊢
      rw [h1, h2]
      ring
    rw [setIntegral_congr_fun measurableSet_Iio hcongr, ← integral_Iic_eq_integral_Iio,
      integral_const_mul, integral_Iic_comp_div_pos (fun u ↦ (h u) ^ 2) hs₁]
    have hneg : (∫ u in Iic (0 : ℝ), (h u) ^ 2) = ∫ u in Ioi (0 : ℝ), (h (-u)) ^ 2 := by
      simpa [neg_zero] using (integral_comp_neg_Ioi (0 : ℝ) (fun u ↦ (h u) ^ 2)).symm
    rw [hneg, mul_pow, mul_pow, inv_pow, inv_pow,
      Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi * s)]
    have hne : Real.sqrt a₁ ≠ 0 := hs₁.ne'
    field_simp [hne]
  have hR : (∫ z in Ioi (0 : ℝ), (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ s x z -
      piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ s y z) ^ 2) =
      (2 * Real.pi * s)⁻¹ * (Real.sqrt a₂)⁻¹ * ∫ u in Ioi (0 : ℝ), (h u + β * h (-u)) ^ 2 := by
    have hcongr : EqOn (fun z : ℝ ↦ (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ s x z -
        piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ s y z) ^ 2)
        (fun z : ℝ ↦ ((Real.sqrt (2 * Real.pi * s))⁻¹ * (Real.sqrt a₂)⁻¹) ^ 2 *
          (h (z / Real.sqrt a₂) + β * h (-(z / Real.sqrt a₂))) ^ 2) (Ioi 0) := fun z hz ↦ by
      dsimp only
      rw [piecewiseHeatKernel_of_pos_of_pos hs hz, piecewiseHeatKernel_of_pos_of_pos hs hz]
      have hz_div : 0 < z / Real.sqrt a₂ := div_pos hz hs₂
      have h1 : (|a| + |z / Real.sqrt a₂|) ^ 2 = (a - -(z / Real.sqrt a₂)) ^ 2 := by
        rw [abs_of_nonneg ha_nn, abs_of_pos hz_div]; ring
      have h2 : (|b| + |z / Real.sqrt a₂|) ^ 2 = (b - -(z / Real.sqrt a₂)) ^ 2 := by
        rw [abs_of_nonneg hb_nn, abs_of_pos hz_div]; ring
      simp only [a, b, β, h] at h1 h2 ⊢
      rw [h1, h2]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      integral_Ioi_comp_div_pos (fun u ↦ (h u + β * h (-u)) ^ 2) hs₂, mul_pow, inv_pow, inv_pow,
      Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi * s)]
    have hne : Real.sqrt a₂ ≠ 0 := hs₂.ne'
    field_simp [hne]
  rw [hL, hR]
  have hq_int : (∫ u : ℝ, (h u) ^ 2) ≤
      K * ((∫ u in Ioi (0 : ℝ), (h u + β * h (-u)) ^ 2) +
        (1 - β) ^ 2 * ∫ u in Ioi (0 : ℝ), (h (-u)) ^ 2) := by
    have htot : (∫ u : ℝ, (h u) ^ 2) =
        ∫ u in Ioi (0 : ℝ), ((h u) ^ 2 + (h (-u)) ^ 2) := by
      rw [integral_eq_Iic_add_Ioi hh_sq.integrableOn hh_sq.integrableOn,
        integral_add hh_sq.integrableOn hh_neg_sq.integrableOn, add_comm]
      congr 1
      simpa [neg_zero] using (integral_comp_neg_Ioi (0 : ℝ) (fun u ↦ (h u) ^ 2)).symm
    rw [htot, ← integral_const_mul, ← integral_add hh_comb_sq.integrableOn
      (hh_neg_sq.const_mul ((1 - β) ^ 2)).integrableOn, ← integral_const_mul]
    exact integral_mono (hh_sq.integrableOn.add hh_neg_sq.integrableOn)
      ((hh_comb_sq.integrableOn.add (hh_neg_sq.const_mul ((1 - β) ^ 2)).integrableOn).const_mul K)
      fun u ↦ quadratic_skew_lower_bound hβ_ne (h u) (h (-u))
  have hsum_ge : (2 * Real.pi * s)⁻¹ * cmin *
      ((∫ u in Ioi (0 : ℝ), (h u + β * h (-u)) ^ 2) +
        (1 - β) ^ 2 * ∫ u in Ioi (0 : ℝ), (h (-u)) ^ 2) ≤
      (2 * Real.pi * s)⁻¹ * (Real.sqrt a₁)⁻¹ * ((1 - β) ^ 2 * ∫ u in Ioi (0 : ℝ), (h (-u)) ^ 2) +
        (2 * Real.pi * s)⁻¹ * (Real.sqrt a₂)⁻¹ * ∫ u in Ioi (0 : ℝ), (h u + β * h (-u)) ^ 2 := by
    have hnn1 : 0 ≤ (1 - β) ^ 2 * ∫ u in Ioi (0 : ℝ), (h (-u)) ^ 2 :=
      mul_nonneg (sq_nonneg _) (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ sq_nonneg _)
    have hnn2 : 0 ≤ ∫ u in Ioi (0 : ℝ), (h u + β * h (-u)) ^ 2 :=
      setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ sq_nonneg _
    have hc1 : cmin ≤ (Real.sqrt a₁)⁻¹ := min_le_left _ _
    have hc2 : cmin ≤ (Real.sqrt a₂)⁻¹ := min_le_right _ _
    have h1 : (2 * Real.pi * s)⁻¹ * cmin * ((1 - β) ^ 2 * ∫ u in Ioi (0 : ℝ), (h (-u)) ^ 2) ≤
        (2 * Real.pi * s)⁻¹ * (Real.sqrt a₁)⁻¹ *
          ((1 - β) ^ 2 * ∫ u in Ioi (0 : ℝ), (h (-u)) ^ 2) := by gcongr
    have h2 : (2 * Real.pi * s)⁻¹ * cmin * (∫ u in Ioi (0 : ℝ), (h u + β * h (-u)) ^ 2) ≤
        (2 * Real.pi * s)⁻¹ * (Real.sqrt a₂)⁻¹ *
          (∫ u in Ioi (0 : ℝ), (h u + β * h (-u)) ^ 2) := by gcongr
    linarith
  have hK_div : K⁻¹ * (∫ u : ℝ, (h u) ^ 2) ≤
      (∫ u in Ioi (0 : ℝ), (h u + β * h (-u)) ^ 2) +
        (1 - β) ^ 2 * ∫ u in Ioi (0 : ℝ), (h (-u)) ^ 2 := by
    rw [inv_mul_le_iff₀ hK_pos]
    exact hq_int
  have hab : -((a - b) ^ 2) / (4 * s) = -((x - y) ^ 2) / (4 * a₂ * s) := by
    simp only [a, b]
    rw [piecewiseCoord_of_nonneg hx, piecewiseCoord_of_nonneg hy, ← sub_div, div_pow,
      Real.sq_sqrt ha₂.le]
    field_simp
  have hval : (2 * Real.pi * s)⁻¹ * cmin * (K⁻¹ * (∫ u : ℝ, (h u) ^ 2)) =
      cmin * K⁻¹ * (Real.sqrt Real.pi)⁻¹ * (Real.sqrt s)⁻¹ *
        (1 - Real.exp (-((x - y) ^ 2) / (4 * a₂ * s))) := by
    rw [integral_gaussian_diff_sq hs a b, hab, Real.sqrt_mul Real.pi_pos.le]
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hs' : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
    have h1 : (2 * Real.pi * s)⁻¹ * (2 * (Real.sqrt Real.pi * Real.sqrt s)) =
        (Real.sqrt Real.pi)⁻¹ * (Real.sqrt s)⁻¹ := by
      have hpi_sq : Real.pi = Real.sqrt Real.pi * Real.sqrt Real.pi :=
        (Real.mul_self_sqrt Real.pi_pos.le).symm
      have hs_sq : s = Real.sqrt s * Real.sqrt s := (Real.mul_self_sqrt hs.le).symm
      rw [mul_inv, mul_inv]
      nth_rw 1 [hpi_sq]
      nth_rw 1 [hs_sq]
      field_simp [hpi, hs']
    calc (2 * Real.pi * s)⁻¹ * cmin *
          (K⁻¹ * (2 * (Real.sqrt Real.pi * Real.sqrt s) *
            (1 - Real.exp (-((x - y) ^ 2) / (4 * a₂ * s)))))
        = ((2 * Real.pi * s)⁻¹ * (2 * (Real.sqrt Real.pi * Real.sqrt s))) *
            (cmin * K⁻¹ * (1 - Real.exp (-((x - y) ^ 2) / (4 * a₂ * s)))) := by ring
      _ = (Real.sqrt Real.pi)⁻¹ * (Real.sqrt s)⁻¹ *
            (cmin * K⁻¹ * (1 - Real.exp (-((x - y) ^ 2) / (4 * a₂ * s)))) := by rw [h1]
      _ = _ := by ring
  calc cmin * K⁻¹ * (Real.sqrt Real.pi)⁻¹ * (Real.sqrt s)⁻¹ *
        (1 - Real.exp (-((x - y) ^ 2) / (4 * a₂ * s)))
      = (2 * Real.pi * s)⁻¹ * cmin * (K⁻¹ * (∫ u : ℝ, (h u) ^ 2)) := hval.symm
    _ ≤ (2 * Real.pi * s)⁻¹ * cmin *
          ((∫ u in Ioi (0 : ℝ), (h u + β * h (-u)) ^ 2) +
            (1 - β) ^ 2 * ∫ u in Ioi (0 : ℝ), (h (-u)) ^ 2) := by
        have hcmin_nn : 0 ≤ cmin := le_min (inv_nonneg.mpr hs₁.le) (inv_nonneg.mpr hs₂.le)
        gcongr
    _ ≤ _ := hsum_ge

/-! ### Condition $H_1(I)$ on Compact Half-Line Intervals -/

/-- Condition $H_1(I)$ of Zili–Zougar on any compact interval $I = [c, d] \subset [0, \infty)$:
for every $T_1 > 0$, there exists $c_0 > 0$ depending only on
$(a_1, a_2, \rho_1, \rho_2, T_1, c, d)$ such that
$c_0 |x - y| \le \int_0^{T_1} \int_{\mathbb{R}}
(G(s, x, z) - G(s, y, z))^2\,\mathrm{d}z\,\mathrm{d}s$
for all $x, y \in [c, d]$. -/
theorem exists_spatialIncrementL2_lower_bound_nonneg {a₁ a₂ ρ₁ ρ₂ T₁ c d : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hT₁ : 0 < T₁)
    (hc : 0 ≤ c) :
    ∃ c₀ > 0, ∀ x ∈ Icc c d, ∀ y ∈ Icc c d,
      c₀ * |x - y| ≤ ∫ s in (0 : ℝ)..T₁, ∫ z : ℝ,
        (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ s x z - piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ s y z) ^ 2 := by
  set β := piecewiseSkewBeta a₁ a₂ ρ₁ ρ₂
  set K := max 2 ((2 * β ^ 2 + 1) / (1 - β) ^ 2)
  set c_sp := min (Real.sqrt a₁)⁻¹ (Real.sqrt a₂)⁻¹ * K⁻¹ * (Real.sqrt Real.pi)⁻¹
  set lam := T₁ / ((d - c) ^ 2 / a₂ + 1)
  have hK_pos : 0 < K := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hc_sp_pos : 0 < c_sp := by
    have hmin : 0 < min (Real.sqrt a₁)⁻¹ (Real.sqrt a₂)⁻¹ :=
      lt_min (inv_pos.mpr (Real.sqrt_pos.mpr ha₁)) (inv_pos.mpr (Real.sqrt_pos.mpr ha₂))
    positivity
  have hlam_pos : 0 < lam := by positivity
  have hexp_pos : 0 < 1 - Real.exp (-(1 / (4 * lam))) := by
    have hlt : Real.exp (-(1 / (4 * lam))) < 1 :=
      Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
    linarith
  refine ⟨c_sp * (1 - Real.exp (-(1 / (4 * lam)))) * (2 * Real.sqrt lam / Real.sqrt a₂),
    by positivity, fun x hx y hy ↦ ?_⟩
  set F : ℝ → ℝ := fun s ↦ ∫ z : ℝ,
    (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ s x z - piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ s y z) ^ 2
  have hF_nn : ∀ s, 0 ≤ F s := fun s ↦ integral_nonneg fun _ ↦ sq_nonneg _
  by_cases hxy : x = y
  · subst hxy
    simp only [sub_self, abs_zero, mul_zero]
    exact intervalIntegral.integral_nonneg hT₁.le fun s _ ↦ hF_nn s
  · have hx_nn : 0 ≤ x := hc.trans hx.1
    have hy_nn : 0 ≤ y := hc.trans hy.1
    have hdist_pos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
    have hdist_le : |x - y| ≤ d - c := by
      rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    set L := |x - y| / Real.sqrt a₂
    have hL_pos : 0 < L := div_pos hdist_pos (Real.sqrt_pos.mpr ha₂)
    set b := lam * L ^ 2
    have hb_pos : 0 < b := by positivity
    have hLsq : L ^ 2 = (x - y) ^ 2 / a₂ := by
      rw [div_pow, sq_abs, Real.sq_sqrt ha₂.le]
    have hb_le : b ≤ T₁ := by
      have hsq_le : (x - y) ^ 2 ≤ (d - c) ^ 2 := by
        calc (x - y) ^ 2 = |x - y| ^ 2 := (sq_abs _).symm
          _ ≤ (d - c) ^ 2 := by gcongr
      have hLsq_le : L ^ 2 ≤ (d - c) ^ 2 / a₂ + 1 := by
        rw [hLsq]; linarith [div_le_div_of_nonneg_right hsq_le ha₂.le]
      calc b = T₁ * (L ^ 2 / ((d - c) ^ 2 / a₂ + 1)) := by simp only [b, lam]; ring
        _ ≤ T₁ * 1 := by
            gcongr; exact (div_le_one (by positivity)).mpr hLsq_le
        _ = T₁ := mul_one _
    have hF_int : IntervalIntegrable F volume 0 T₁ :=
      intervalIntegrable_integral_piecewiseHeatKernel_sub_sq ha₁ ha₂ hρ₁ hρ₂ hT₁.le x y
    have hF_int1 : IntervalIntegrable F volume 0 b :=
      hF_int.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hT₁.le]; exact ⟨hb_pos.le, hb_le⟩))
    have hF_int2 : IntervalIntegrable F volume b T₁ :=
      hF_int.mono_set (uIcc_subset_uIcc_right (by rw [uIcc_of_le hT₁.le]; exact ⟨hb_pos.le, hb_le⟩))
    have hsplit : (∫ s in (0 : ℝ)..b, F s) ≤ ∫ s in (0 : ℝ)..T₁, F s := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hF_int1 hF_int2]
      have htail : 0 ≤ ∫ s in b..T₁, F s :=
        intervalIntegral.integral_nonneg hb_le fun s _ ↦ hF_nn s
      linarith
    have hrpow_int : IntervalIntegrable
        (fun s : ℝ ↦ c_sp * (1 - Real.exp (-(1 / (4 * lam)))) * s ^ (-(1 / 2 : ℝ))) volume 0 b :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))).const_mul _
    have hmono : (∫ s in (0 : ℝ)..b,
        c_sp * (1 - Real.exp (-(1 / (4 * lam)))) * s ^ (-(1 / 2 : ℝ))) ≤
          ∫ s in (0 : ℝ)..b, F s := by
      rw [intervalIntegral.integral_of_le hb_pos.le, intervalIntegral.integral_of_le hb_pos.le]
      refine setIntegral_mono_on (hrpow_int.1) (hF_int1.1) measurableSet_Ioc fun s hs ↦ ?_
      have hs_pos : 0 < s := hs.1
      have hs_le : s ≤ b := hs.2
      have hexp_le : Real.exp (-((x - y) ^ 2) / (4 * a₂ * s)) ≤
          Real.exp (-(1 / (4 * lam))) := by
        apply Real.exp_le_exp.mpr
        rw [neg_div, neg_le_neg_iff]
        have h1 : 1 / (4 * lam) ≤ L ^ 2 / (4 * s) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [show b = lam * L ^ 2 from rfl]
        have h2 : L ^ 2 / (4 * s) = (x - y) ^ 2 / (4 * a₂ * s) := by
          rw [hLsq]; field_simp
        linarith
      have hrpow_eq : s ^ (-(1 / 2 : ℝ)) = (Real.sqrt s)⁻¹ := by
        rw [Real.rpow_neg hs_pos.le, ← Real.sqrt_eq_rpow]
      have hpt := integral_piecewiseHeatKernel_sub_sq_lower_bound_nonneg ha₁ ha₂ hρ₁ hρ₂ hs_pos
        hx_nn hy_nn
      calc c_sp * (1 - Real.exp (-(1 / (4 * lam)))) * s ^ (-(1 / 2 : ℝ))
          = c_sp * (Real.sqrt s)⁻¹ * (1 - Real.exp (-(1 / (4 * lam)))) := by rw [hrpow_eq]; ring
        _ ≤ c_sp * (Real.sqrt s)⁻¹ * (1 - Real.exp (-((x - y) ^ 2) / (4 * a₂ * s))) := by
            gcongr
        _ ≤ F s := hpt
    have heval : (∫ s in (0 : ℝ)..b,
        c_sp * (1 - Real.exp (-(1 / (4 * lam)))) * s ^ (-(1 / 2 : ℝ))) =
        c_sp * (1 - Real.exp (-(1 / (4 * lam)))) * (2 * Real.sqrt lam / Real.sqrt a₂) *
          |x - y| := by
      rw [intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2)))]
      have hexp1 : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
      rw [hexp1, Real.zero_rpow (by norm_num), sub_zero, ← Real.sqrt_eq_rpow,
        show Real.sqrt b = Real.sqrt lam * L by
          rw [Real.sqrt_mul hlam_pos.le, Real.sqrt_sq hL_pos.le]]
      simp only [L]; ring
    linarith

/-- Condition $H_1(I)$ on any compact interval $I = [c, d] \subset (-\infty, 0]$, obtained by
left–right phase-reflection symmetry from `exists_spatialIncrementL2_lower_bound_nonneg`. -/
theorem exists_spatialIncrementL2_lower_bound_nonpos {a₁ a₂ ρ₁ ρ₂ T₁ c d : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hT₁ : 0 < T₁)
    (hd : d ≤ 0) :
    ∃ c₀ > 0, ∀ x ∈ Icc c d, ∀ y ∈ Icc c d,
      c₀ * |x - y| ≤ ∫ s in (0 : ℝ)..T₁, ∫ z : ℝ,
        (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ s x z - piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ s y z) ^ 2 := by
  obtain ⟨c₀, hc₀, hbound⟩ := exists_spatialIncrementL2_lower_bound_nonneg
    ha₂ ha₁ hρ₂ hρ₁ hT₁ (neg_nonneg.mpr hd) (d := -c)
  refine ⟨c₀, hc₀, fun x hx y hy ↦ ?_⟩
  have hx' : -x ∈ Icc (-d) (-c) := ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩
  have hy' : -y ∈ Icc (-d) (-c) := ⟨neg_le_neg hy.2, neg_le_neg hy.1⟩
  have h := hbound (-x) hx' (-y) hy'
  rw [show |-x - -y| = |x - y| by rw [show -x - -y = -(x - y) by ring, abs_neg]] at h
  simpa only [integral_piecewiseHeatKernel_sub_sq_swap_neg a₁ a₂ ρ₁ ρ₂ _ x y] using h

/-- Uniform time-reversed spatial increment $L^2$ lower bound on $[c, d] \subset [0, \infty)$:
for all $t \ge T_1 > 0$ and $x, y \in [c, d]$,
$c_0 |x - y| \le \int_0^t \int_{\mathbb{R}}
(G(t - r, x, z) - G(t - r, y, z))^2\,\mathrm{d}z\,\mathrm{d}r$. -/
theorem exists_spatialIncrementL2_lower_bound_of_ge_nonneg {a₁ a₂ ρ₁ ρ₂ T₁ c d : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hT₁ : 0 < T₁)
    (hc : 0 ≤ c) :
    ∃ c₀ > 0, ∀ t ≥ T₁, ∀ x ∈ Icc c d, ∀ y ∈ Icc c d,
      c₀ * |x - y| ≤ ∫ r in (0 : ℝ)..t, ∫ z : ℝ,
        (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ (t - r) x z -
          piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ (t - r) y z) ^ 2 := by
  obtain ⟨c₀, hc₀, hbound⟩ := exists_spatialIncrementL2_lower_bound_nonneg
    ha₁ ha₂ hρ₁ hρ₂ hT₁ hc (d := d)
  refine ⟨c₀, hc₀, fun t ht x hx y hy ↦ ?_⟩
  set F : ℝ → ℝ := fun s ↦ ∫ z : ℝ,
    (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ s x z - piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ s y z) ^ 2
  have hrev : (∫ r in (0 : ℝ)..t, F (t - r)) = ∫ s in (0 : ℝ)..t, F s := by
    have h0 := intervalIntegral.integral_comp_sub_left F t (a := 0) (b := t)
    simp only [sub_self, sub_zero] at h0
    exact h0
  have ht_nn : 0 ≤ t := hT₁.le.trans ht
  have hF_int : IntervalIntegrable F volume 0 t :=
    intervalIntegrable_integral_piecewiseHeatKernel_sub_sq ha₁ ha₂ hρ₁ hρ₂ ht_nn x y
  have hF_int1 : IntervalIntegrable F volume 0 T₁ :=
    hF_int.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le ht_nn]; exact ⟨hT₁.le, ht⟩))
  have hF_int2 : IntervalIntegrable F volume T₁ t :=
    hF_int.mono_set (uIcc_subset_uIcc_right (by rw [uIcc_of_le ht_nn]; exact ⟨hT₁.le, ht⟩))
  rw [hrev, ← intervalIntegral.integral_add_adjacent_intervals hF_int1 hF_int2]
  have htail : 0 ≤ ∫ s in T₁..t, F s :=
    intervalIntegral.integral_nonneg ht fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  linarith [hbound x hx y hy]

/-- Uniform time-reversed spatial increment $L^2$ lower bound on $[c, d] \subset (-\infty, 0]$:
for all $t \ge T_1 > 0$ and $x, y \in [c, d]$,
$c_0 |x - y| \le \int_0^t \int_{\mathbb{R}}
(G(t - r, x, z) - G(t - r, y, z))^2\,\mathrm{d}z\,\mathrm{d}r$. -/
theorem exists_spatialIncrementL2_lower_bound_of_ge_nonpos {a₁ a₂ ρ₁ ρ₂ T₁ c d : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hT₁ : 0 < T₁)
    (hd : d ≤ 0) :
    ∃ c₀ > 0, ∀ t ≥ T₁, ∀ x ∈ Icc c d, ∀ y ∈ Icc c d,
      c₀ * |x - y| ≤ ∫ r in (0 : ℝ)..t, ∫ z : ℝ,
        (piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ (t - r) x z -
          piecewiseHeatKernel a₁ a₂ ρ₁ ρ₂ (t - r) y z) ^ 2 := by
  obtain ⟨c₀, hc₀, hbound⟩ := exists_spatialIncrementL2_lower_bound_of_ge_nonneg
    ha₂ ha₁ hρ₂ hρ₁ hT₁ (neg_nonneg.mpr hd) (d := -c)
  refine ⟨c₀, hc₀, fun t ht x hx y hy ↦ ?_⟩
  have hx' : -x ∈ Icc (-d) (-c) := ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩
  have hy' : -y ∈ Icc (-d) (-c) := ⟨neg_le_neg hy.2, neg_le_neg hy.1⟩
  have h := hbound t ht (-x) hx' (-y) hy'
  rw [show |-x - -y| = |x - y| by rw [show -x - -y = -(x - y) by ring, abs_neg]] at h
  simpa only [integral_piecewiseHeatKernel_sub_sq_swap_neg a₁ a₂ ρ₁ ρ₂ _ x y] using h

/-- Nontriviality witness: distinct spatial points in $[0, 1]$ yield a strictly positive space-time
$L^2$ increment norm for the two-phase kernel $(a_1, a_2, \rho_1, \rho_2) = (1, 4, 1, 1)$. -/
theorem spatialIncrementL2_pos_witness :
    0 < ∫ s in (0 : ℝ)..(1 : ℝ), ∫ z : ℝ,
      (piecewiseHeatKernel 1 4 1 1 s 0 z - piecewiseHeatKernel 1 4 1 1 s 1 z) ^ 2 := by
  obtain ⟨c₀, hc₀, hbound⟩ := exists_spatialIncrementL2_lower_bound_nonneg
    (a₁ := 1) (a₂ := 4) (ρ₁ := 1) (ρ₂ := 1) (T₁ := 1) (c := 0) (d := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
  have h := hbound 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩
  have hpos : 0 < c₀ * |(0 : ℝ) - 1| := by norm_num; exact hc₀
  exact lt_of_lt_of_le hpos h

end TauCeti.PDE
