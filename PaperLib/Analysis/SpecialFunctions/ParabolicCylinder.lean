/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Weber's Negative-Order Parabolic Cylinder Function and Gaussian--Laplace Integrals

This module defines Weber's negative-order real parabolic cylinder function $D_{-\nu}(z)$ for
$\nu > 0$ and $z \in \mathbb{R}$ via its canonical Mellin--Laplace integral representation
(Gradshteyn and Ryzhik 2007, 9.241.2):
$$D_{-\nu}(z) = \frac{e^{-z^2 / 4}}{\Gamma(\nu)}
  \int_0^\infty t^{\nu - 1} e^{-t^2 / 2 - z t}\,dt.$$
We establish integrability and strict positivity for all $\nu > 0$ and $z \in \mathbb{R}$, the
general quadratic-exponential Mellin transform formula (Gradshteyn and Ryzhik 2007, 3.462.1)
$$\int_0^\infty y^{\nu - 1} e^{-\beta y^2 - \gamma y}\,dy
  = (2\beta)^{-\nu / 2} \Gamma(\nu) \exp\left(\frac{\gamma^2}{8\beta}\right)
    D_{-\nu}\left(\frac{\gamma}{\sqrt{2\beta}}\right) \qquad (\nu > 0,\ \beta > 0),$$
the evaluation $D_{-\nu}(0) = 2^{\nu / 2 - 1} \Gamma(\nu / 2) / \Gamma(\nu)$ at $z = 0$, and the
closed-form error-function representation at $\nu = 1$ (Gradshteyn and Ryzhik 2007, 9.254.1)
$$D_{-1}(z) = \sqrt{\frac{\pi}{2}}\, e^{z^2 / 4}
  \left(1 - \mathrm{erf}\left(\frac{z}{\sqrt{2}}\right)\right)
  = \sqrt{\frac{\pi}{2}}\, e^{z^2 / 4}\, \mathrm{erfc}\left(\frac{z}{\sqrt{2}}\right).$$

## Main declarations

* `Real.parabolicCylinderDNeg`, `Real.parabolicCylinderDNeg_def`: Weber's parabolic cylinder
  function $D_{-\nu}(z)$ for $\nu > 0$ and $z \in \mathbb{R}$.
* `Real.integrableOn_rpow_mul_exp_neg_sq_sub`, `Real.integrableOn_parabolicCylinderDNeg`,
  `Real.integral_rpow_mul_exp_neg_sq_sub_pos`, `Real.parabolicCylinderDNeg_pos`: integrability and
  strict positivity of the quadratic-exponential Mellin integral and of $D_{-\nu}(z)$ for $\nu > 0$.
* `Real.integral_rpow_mul_exp_neg_sq_sub`, `Real.integral_rpow_mul_exp_sub_sq`: Gradshteyn and
  Ryzhik (2007) equation 3.462.1 in both $-\beta y^2 - \gamma y$ and $a y - b y^2$ sign
  conventions.
* `Real.parabolicCylinderDNeg_zero`: closed-form value
  $D_{-\nu}(0) = 2^{\nu / 2 - 1} \Gamma(\nu / 2) / \Gamma(\nu)$ for $\nu > 0$.
* `Real.parabolicCylinderDNeg_one_eq_erf`, `Real.parabolicCylinderDNeg_one_eq_erfc`,
  `Real.parabolicCylinderDNeg_one_zero`: closed-form representation of $D_{-1}(z)$ in terms of
  `TauCeti.Real.erf` and `TauCeti.Real.erfc` (Gradshteyn and Ryzhik 2007, 9.254.1) and evaluation
  $D_{-1}(0) = \sqrt{\pi / 2}$.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace Real

/-! ### 1. Definition and integrability of Weber's negative-order parabolic cylinder function -/

/-- Weber's negative-order real parabolic cylinder function $D_{-\nu}(z)$, defined by its
Mellin--Laplace integral representation (Gradshteyn and Ryzhik 2007, 9.241.2)
$$D_{-\nu}(z) = \frac{e^{-z^2 / 4}}{\Gamma(\nu)}
  \int_0^\infty t^{\nu - 1} e^{-t^2 / 2 - z t}\,dt.$$ -/
def parabolicCylinderDNeg (ν z : ℝ) : ℝ :=
  Real.exp (-z ^ 2 / 4) / Real.Gamma ν *
    ∫ t in Ioi (0 : ℝ), t ^ (ν - 1) * Real.exp (-t ^ 2 / 2 - z * t)

/-- Unfolding lemma for `Real.parabolicCylinderDNeg`. -/
theorem parabolicCylinderDNeg_def (ν z : ℝ) :
    parabolicCylinderDNeg ν z =
      Real.exp (-z ^ 2 / 4) / Real.Gamma ν *
        ∫ t in Ioi (0 : ℝ), t ^ (ν - 1) * Real.exp (-t ^ 2 / 2 - z * t) := by
  rfl

/-- For $\nu > 0$, $\beta > 0$, and $\gamma \in \mathbb{R}$, the quadratic-exponential Mellin
integrand $y \mapsto y^{\nu - 1} e^{-\beta y^2 - \gamma y}$ is integrable on $(0, \infty)$. -/
theorem integrableOn_rpow_mul_exp_neg_sq_sub {ν β : ℝ} (hν : 0 < ν) (hβ : 0 < β) (γ : ℝ) :
    IntegrableOn (fun y : ℝ ↦ y ^ (ν - 1) * Real.exp (-β * y ^ 2 - γ * y)) (Ioi 0) := by
  have hdom : IntegrableOn
      (fun y : ℝ ↦ Real.exp (γ ^ 2 / (2 * β)) * (y ^ (ν - 1) * Real.exp (-(β / 2) * y ^ 2)))
      (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_sq (by linarith) (by linarith)).const_mul _
  refine hdom.mono' ?_ ?_
  · exact ((measurable_id.pow_const (ν - 1)).mul
      (Real.measurable_exp.comp
        ((measurable_const.mul (measurable_id.pow_const 2)).sub
          (measurable_const.mul measurable_id)))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : 0 < y := hy
    have hpos : 0 ≤ y ^ (ν - 1) * Real.exp (-β * y ^ 2 - γ * y) :=
      mul_nonneg (rpow_nonneg hy0.le _) (exp_pos _).le
    rw [Real.norm_of_nonneg hpos]
    have hsq : -β * y ^ 2 - γ * y ≤ γ ^ 2 / (2 * β) + -(β / 2) * y ^ 2 := by
      have hnonneg : 0 ≤ (β * y + γ) ^ 2 / (2 * β) := by positivity
      linarith [show γ ^ 2 / (2 * β) + -(β / 2) * y ^ 2 - (-β * y ^ 2 - γ * y) =
        (β * y + γ) ^ 2 / (2 * β) by field_simp; ring]
    calc
      y ^ (ν - 1) * Real.exp (-β * y ^ 2 - γ * y)
        ≤ y ^ (ν - 1) * Real.exp (γ ^ 2 / (2 * β) + -(β / 2) * y ^ 2) :=
          mul_le_mul_of_nonneg_left (exp_le_exp.mpr hsq) (rpow_nonneg hy0.le _)
      _ = Real.exp (γ ^ 2 / (2 * β)) * (y ^ (ν - 1) * Real.exp (-(β / 2) * y ^ 2)) := by
          rw [Real.exp_add]; ring

/-- For $\nu > 0$ and $z \in \mathbb{R}$, the defining Mellin--Laplace integrand
$t \mapsto t^{\nu - 1} e^{-t^2 / 2 - z t}$ of $D_{-\nu}(z)$ is integrable on $(0, \infty)$. -/
theorem integrableOn_parabolicCylinderDNeg {ν : ℝ} (hν : 0 < ν) (z : ℝ) :
    IntegrableOn (fun t : ℝ ↦ t ^ (ν - 1) * Real.exp (-t ^ 2 / 2 - z * t)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_sq_sub hν (by norm_num : (0 : ℝ) < 1 / 2) z
  refine h.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  ring_nf

/-- For $\nu > 0$, $\beta > 0$, and $\gamma \in \mathbb{R}$, the quadratic-exponential Mellin
integral $\int_0^\infty y^{\nu - 1} e^{-\beta y^2 - \gamma y}\,dy$ is strictly positive. -/
theorem integral_rpow_mul_exp_neg_sq_sub_pos {ν β : ℝ} (hν : 0 < ν) (hβ : 0 < β) (γ : ℝ) :
    0 < ∫ y in Ioi (0 : ℝ), y ^ (ν - 1) * Real.exp (-β * y ^ 2 - γ * y) := by
  have hint := integrableOn_rpow_mul_exp_neg_sq_sub hν hβ γ
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsub : Ioi (0 : ℝ) ⊆
        Function.support (fun y : ℝ ↦ y ^ (ν - 1) * Real.exp (-β * y ^ 2 - γ * y)) := by
      intro y hy
      rw [Function.mem_support]
      exact mul_ne_zero (rpow_pos_of_pos hy _).ne' (exp_pos _).ne'
    have h12 : (0 : ENNReal) < volume (Ioo (1 : ℝ) 2) := by simp
    refine h12.trans_le (measure_mono ?_)
    intro y hy
    exact ⟨hsub (zero_lt_one.trans hy.1), zero_lt_one.trans hy.1⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact mul_nonneg (rpow_nonneg (LT.lt.le hy) _) (exp_pos _).le
  · exact hint

/-- Weber's negative-order parabolic cylinder function $D_{-\nu}(z)$ is strictly positive for all
$\nu > 0$ and $z \in \mathbb{R}$. -/
theorem parabolicCylinderDNeg_pos {ν : ℝ} (hν : 0 < ν) (z : ℝ) :
    0 < parabolicCylinderDNeg ν z := by
  rw [parabolicCylinderDNeg_def]
  have hGamma : 0 < Real.Gamma ν := Real.Gamma_pos_of_pos hν
  have hint : (∫ t in Ioi (0 : ℝ), t ^ (ν - 1) * Real.exp (-t ^ 2 / 2 - z * t)) =
      ∫ t in Ioi (0 : ℝ), t ^ (ν - 1) * Real.exp (-(1 / 2) * t ^ 2 - z * t) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    ring_nf
  rw [hint]
  exact mul_pos (div_pos (exp_pos _) hGamma)
    (integral_rpow_mul_exp_neg_sq_sub_pos hν (by norm_num) z)

/-! ### 2. Gradshteyn and Ryzhik equation 3.462.1 -/

/-- **Gradshteyn and Ryzhik (2007), Equation 3.462.1**: for $\nu > 0$, $\beta > 0$, and
$\gamma \in \mathbb{R}$,
$$\int_0^\infty y^{\nu - 1} e^{-\beta y^2 - \gamma y}\,dy
  = (2\beta)^{-\nu / 2} \Gamma(\nu) \exp\left(\frac{\gamma^2}{8\beta}\right)
    D_{-\nu}\left(\frac{\gamma}{\sqrt{2\beta}}\right).$$ -/
theorem integral_rpow_mul_exp_neg_sq_sub {ν β : ℝ} (hν : 0 < ν) (hβ : 0 < β) (γ : ℝ) :
    (∫ y in Ioi (0 : ℝ), y ^ (ν - 1) * Real.exp (-β * y ^ 2 - γ * y)) =
      (2 * β) ^ (-ν / 2) * Real.Gamma ν * Real.exp (γ ^ 2 / (8 * β)) *
        parabolicCylinderDNeg ν (γ / √(2 * β)) := by
  set c : ℝ := √(2 * β)
  have hc2 : c ^ 2 = 2 * β := Real.sq_sqrt (by positivity)
  have hc : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hGamma : Real.Gamma ν ≠ 0 := (Real.Gamma_pos_of_pos hν).ne'
  have hsub := integral_comp_mul_left_Ioi'
    (fun t : ℝ ↦ t ^ (ν - 1) * Real.exp (-t ^ 2 / 2 - (γ / c) * t)) 0 hc
  simp only [mul_zero, smul_eq_mul] at hsub
  have hcongr :
      (∫ y in Ioi (0 : ℝ),
        (c * y) ^ (ν - 1) * Real.exp (-(c * y) ^ 2 / 2 - (γ / c) * (c * y))) =
      c ^ (ν - 1) * ∫ y in Ioi (0 : ℝ), y ^ (ν - 1) * Real.exp (-β * y ^ 2 - γ * y) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    have hy0 : 0 < y := hy
    rw [mul_rpow hc.le hy0.le]
    have hexp : -(c * y) ^ 2 / 2 - (γ / c) * (c * y) = -β * y ^ 2 - γ * y := by
      calc
        -(c * y) ^ 2 / 2 - (γ / c) * (c * y)
          = -(c ^ 2 / 2) * y ^ 2 - (γ / c * c) * y := by ring
        _ = -β * y ^ 2 - γ * y := by
            rw [hc2, div_mul_cancel₀ γ hc.ne']
            ring
    rw [hexp, mul_assoc]
  have hc_pow : c * c ^ (ν - 1) = (2 * β) ^ (ν / 2) := by
    calc
      c * c ^ (ν - 1) = c ^ (1 : ℝ) * c ^ (ν - 1) := by rw [rpow_one]
      _ = c ^ (1 + (ν - 1)) := (rpow_add hc 1 (ν - 1)).symm
      _ = (√(2 * β)) ^ ν := by simp [c]
      _ = ((2 * β) ^ (1 / 2 : ℝ)) ^ ν := by rw [Real.sqrt_eq_rpow]
      _ = (2 * β) ^ (ν / 2) := by
          rw [← rpow_mul (by positivity)]
          ring_nf
  have hint_eq :
      (∫ t in Ioi (0 : ℝ), t ^ (ν - 1) * Real.exp (-t ^ 2 / 2 - (γ / c) * t)) =
        (2 * β) ^ (ν / 2) * ∫ y in Ioi (0 : ℝ), y ^ (ν - 1) * Real.exp (-β * y ^ 2 - γ * y) := by
    rw [← hsub, hcongr, ← mul_assoc, hc_pow]
  rw [parabolicCylinderDNeg_def, hint_eq]
  have hexp_cancel :
      Real.exp (γ ^ 2 / (8 * β)) * Real.exp (-(γ / c) ^ 2 / 4) = 1 := by
    rw [← Real.exp_add]
    have hzero : γ ^ 2 / (8 * β) + -(γ / c) ^ 2 / 4 = 0 := by
      rw [div_pow, hc2]
      field_simp [hβ.ne']
      ring
    rw [hzero, Real.exp_zero]
  have hrpow_cancel : (2 * β) ^ (-ν / 2) * (2 * β) ^ (ν / 2) = 1 := by
    rw [← rpow_add (by positivity)]
    have hzero : -ν / 2 + ν / 2 = 0 := by ring
    rw [hzero, rpow_zero]
  calc
    (∫ y in Ioi (0 : ℝ), y ^ (ν - 1) * Real.exp (-β * y ^ 2 - γ * y))
      = ((2 * β) ^ (-ν / 2) * (2 * β) ^ (ν / 2)) *
          (Real.exp (γ ^ 2 / (8 * β)) * Real.exp (-(γ / c) ^ 2 / 4)) *
          (Real.Gamma ν / Real.Gamma ν) *
          (∫ y in Ioi (0 : ℝ), y ^ (ν - 1) * Real.exp (-β * y ^ 2 - γ * y)) := by
        rw [hrpow_cancel, hexp_cancel, div_self hGamma]
        ring
    _ = (2 * β) ^ (-ν / 2) * Real.Gamma ν * Real.exp (γ ^ 2 / (8 * β)) *
          (Real.exp (-(γ / c) ^ 2 / 4) / Real.Gamma ν *
            ((2 * β) ^ (ν / 2) *
              ∫ y in Ioi (0 : ℝ), y ^ (ν - 1) * Real.exp (-β * y ^ 2 - γ * y))) := by
        ring

/-- Form of Gradshteyn and Ryzhik (2007) equation 3.462.1 with exponent
$a y - b y^2$ ($\gamma = -a$, $\beta = b > 0$):
$$\int_0^\infty y^{\nu - 1} e^{a y - b y^2}\,dy
  = (2 b)^{-\nu / 2} \Gamma(\nu) \exp\left(\frac{a^2}{8 b}\right)
    D_{-\nu}\left(\frac{-a}{\sqrt{2 b}}\right).$$ -/
theorem integral_rpow_mul_exp_sub_sq {ν b : ℝ} (hν : 0 < ν) (hb : 0 < b) (a : ℝ) :
    (∫ y in Ioi (0 : ℝ), y ^ (ν - 1) * Real.exp (a * y - b * y ^ 2)) =
      (2 * b) ^ (-ν / 2) * Real.Gamma ν * Real.exp (a ^ 2 / (8 * b)) *
        parabolicCylinderDNeg ν (-a / √(2 * b)) := by
  have h := integral_rpow_mul_exp_neg_sq_sub hν hb (-a)
  have hcongr :
      (∫ y in Ioi (0 : ℝ), y ^ (ν - 1) * Real.exp (a * y - b * y ^ 2)) =
        ∫ y in Ioi (0 : ℝ), y ^ (ν - 1) * Real.exp (-b * y ^ 2 - (-a) * y) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    ring_nf
  rw [hcongr, h, neg_sq]

/-! ### 3. Special values at $z = 0$ and $\nu = 1$ ($\mathrm{erf}$ / $\mathrm{erfc}$) -/

/-- Closed-form value of $D_{-\nu}(0)$ for $\nu > 0$:
$$D_{-\nu}(0) = \frac{2^{\nu / 2 - 1}\,\Gamma(\nu / 2)}{\Gamma(\nu)}.$$ -/
theorem parabolicCylinderDNeg_zero {ν : ℝ} (hν : 0 < ν) :
    parabolicCylinderDNeg ν 0 = 2 ^ (ν / 2 - 1) * Real.Gamma (ν / 2) / Real.Gamma ν := by
  rw [parabolicCylinderDNeg_def]
  have hcongr :
      (∫ t in Ioi (0 : ℝ), t ^ (ν - 1) * Real.exp (-t ^ 2 / 2 - 0 * t)) =
        ∫ t in Ioi (0 : ℝ), t ^ (ν - 1) * Real.exp (-(1 / 2) * t ^ (2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [rpow_two]
    congr 2
    ring
  rw [hcongr, integral_rpow_mul_exp_neg_mul_rpow (by norm_num : (0 : ℝ) < 2) (by linarith)
    (by norm_num : (0 : ℝ) < 1 / 2)]
  have hpow : ((1 / 2 : ℝ) ^ (-((ν - 1) + 1) / 2)) * (1 / 2 : ℝ) = 2 ^ (ν / 2 - 1) := by
    have h1 : (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
    rw [h1, inv_rpow (by positivity), ← rpow_neg (by positivity)]
    have h2 : (2 : ℝ)⁻¹ = (2 : ℝ) ^ (-1 : ℝ) := by rw [rpow_neg_one]
    rw [h2, ← rpow_add (by positivity)]
    congr 1
    ring
  have harg : (ν - 1 + 1) / 2 = ν / 2 := by ring
  rw [harg]
  calc
    Real.exp (-(0 : ℝ) ^ 2 / 4) / Real.Gamma ν *
        ((1 / 2 : ℝ) ^ (-(ν - 1 + 1) / 2) * (1 / 2) * Real.Gamma (ν / 2))
      = 1 / Real.Gamma ν * (((1 / 2 : ℝ) ^ (-(ν - 1 + 1) / 2) * (1 / 2)) *
          Real.Gamma (ν / 2)) := by
        simp [mul_assoc]
    _ = 1 / Real.Gamma ν * (2 ^ (ν / 2 - 1) * Real.Gamma (ν / 2)) := by rw [hpow]
    _ = 2 ^ (ν / 2 - 1) * Real.Gamma (ν / 2) / Real.Gamma ν := by ring

/-- Shifting a set integral over $(0, \infty)$ by a constant $c \in \mathbb{R}$. -/
private theorem setIntegral_Ioi_comp_add_right (g : ℝ → ℝ) (c : ℝ) :
    (∫ x in Ioi (0 : ℝ), g (x + c)) = ∫ u in Ioi c, g u := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  have hfun : (fun x : ℝ ↦ (Ioi (0 : ℝ)).indicator (fun y ↦ g (y + c)) x) =
      fun x : ℝ ↦ (Ioi c).indicator g (x + c) := by
    funext x
    by_cases hx : 0 < x
    · have hxc : c < x + c := by linarith
      simp [Set.indicator_of_mem, hx, hxc]
    · have hxc : ¬ c < x + c := by linarith
      simp [Set.indicator_of_notMem, hx, hxc]
  rw [hfun]
  exact integral_add_right_eq_self (fun u ↦ (Ioi c).indicator g u) c

/-- Helper identity expressing the shifted Gaussian half-line integral
$\int_0^\infty e^{-t^2 / 2 - z t}\,dt$ in terms of `TauCeti.Real.erf`. -/
private theorem integral_exp_neg_half_sq_sub (z : ℝ) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 2 / 2 - z * t)) =
      √(Real.pi / 2) * Real.exp (z ^ 2 / 2) * (1 - TauCeti.Real.erf (z / √2)) := by
  have hsqrt2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr two_pos
  have hinv : (0 : ℝ) < (√2)⁻¹ := inv_pos.mpr hsqrt2
  have hcomplete :
      (∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 2 / 2 - z * t)) =
        Real.exp (z ^ 2 / 2) *
          ∫ t in Ioi (0 : ℝ), Real.exp (-(((√2)⁻¹ * t + z / √2) ^ 2)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [← Real.exp_add]
    congr 1
    have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt two_pos.le
    have hinv2 : ((√2 : ℝ)⁻¹) ^ 2 = 1 / 2 := by
      rw [inv_pow, h2, one_div]
    calc
      -t ^ 2 / 2 - z * t
        = z ^ 2 / 2 + -(((√2)⁻¹) ^ 2 * t ^ 2 + 2 * ((√2)⁻¹ * (z / √2)) * t + (z / √2) ^ 2) := by
            rw [hinv2, div_pow, h2]
            have hmul : (√2)⁻¹ * (z / √2) = z / 2 := by
              calc
                (√2)⁻¹ * (z / √2) = z / (√2 * √2) := by ring
                _ = z / 2 := by rw [Real.mul_self_sqrt two_pos.le]
            rw [hmul]
            ring
      _ = z ^ 2 / 2 + -(((√2)⁻¹ * t + z / √2) ^ 2) := by ring
  have hscale := integral_comp_mul_left_Ioi
    (fun s : ℝ ↦ Real.exp (-((s + z / √2) ^ 2))) 0 hinv
  simp only [mul_zero, smul_eq_mul, inv_inv] at hscale
  have hshift :
      (∫ s in Ioi (0 : ℝ), Real.exp (-((s + z / √2) ^ 2))) =
        ∫ u in Ioi (z / √2), Real.exp (-u ^ 2) :=
    setIntegral_Ioi_comp_add_right (fun u : ℝ ↦ Real.exp (-u ^ 2)) (z / √2)
  have hsplit :
      (∫ u in Ioi (z / √2), Real.exp (-u ^ 2)) =
        (∫ u in Ioi (0 : ℝ), Real.exp (-u ^ 2)) -
          ∫ u in (0 : ℝ)..(z / √2), Real.exp (-u ^ 2) := by
    have hint : Integrable (fun u : ℝ ↦ Real.exp (-u ^ 2)) := by
      simpa using integrable_exp_neg_mul_sq (b := 1) one_pos
    rcases le_total 0 (z / √2) with hz | hz
    · rw [intervalIntegral.integral_of_le hz]
      have hunion : Ioi (0 : ℝ) = Ioc 0 (z / √2) ∪ Ioi (z / √2) :=
        (Ioc_union_Ioi_eq_Ioi hz).symm
      rw [hunion, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint.integrableOn hint.integrableOn]
      ring
    · rw [intervalIntegral.integral_of_ge hz]
      have hunion : Ioi (z / √2) = Ioc (z / √2) 0 ∪ Ioi 0 :=
        (Ioc_union_Ioi_eq_Ioi hz).symm
      rw [hunion, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint.integrableOn hint.integrableOn]
      ring
  have hgauss : (∫ u in Ioi (0 : ℝ), Real.exp (-u ^ 2)) = √Real.pi / 2 := by
    simpa using integral_gaussian_Ioi 1
  have herf :
      (∫ u in (0 : ℝ)..(z / √2), Real.exp (-u ^ 2)) =
        √Real.pi / 2 * TauCeti.Real.erf (z / √2) := by
    have hπ : √Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    rw [TauCeti.Real.erf_def]
    field_simp
  rw [hcomplete, hscale, hshift, hsplit, hgauss, herf, Real.sqrt_div Real.pi_pos.le]
  have h2 : √2 ≠ 0 := hsqrt2.ne'
  field_simp
  rw [Real.sq_sqrt two_pos.le]

/-- **Gradshteyn and Ryzhik (2007), Equation 9.254.1** (in terms of `TauCeti.Real.erf`):
$$D_{-1}(z) = \sqrt{\frac{\pi}{2}}\, e^{z^2 / 4}
  \left(1 - \mathrm{erf}\left(\frac{z}{\sqrt{2}}\right)\right).$$ -/
theorem parabolicCylinderDNeg_one_eq_erf (z : ℝ) :
    parabolicCylinderDNeg 1 z =
      √(Real.pi / 2) * Real.exp (z ^ 2 / 4) * (1 - TauCeti.Real.erf (z / √2)) := by
  rw [parabolicCylinderDNeg_def, Real.Gamma_one, div_one]
  have hcongr :
      (∫ t in Ioi (0 : ℝ), t ^ ((1 : ℝ) - 1) * Real.exp (-t ^ 2 / 2 - z * t)) =
        ∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 2 / 2 - z * t) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp
  rw [hcongr, integral_exp_neg_half_sq_sub]
  have hexp : Real.exp (-z ^ 2 / 4) * Real.exp (z ^ 2 / 2) = Real.exp (z ^ 2 / 4) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    Real.exp (-z ^ 2 / 4) *
        (√(Real.pi / 2) * Real.exp (z ^ 2 / 2) * (1 - TauCeti.Real.erf (z / √2)))
      = √(Real.pi / 2) * (Real.exp (-z ^ 2 / 4) * Real.exp (z ^ 2 / 2)) *
          (1 - TauCeti.Real.erf (z / √2)) := by ring
    _ = √(Real.pi / 2) * Real.exp (z ^ 2 / 4) * (1 - TauCeti.Real.erf (z / √2)) := by
        rw [hexp]

/-- **Gradshteyn and Ryzhik (2007), Equation 9.254.1** (in terms of `TauCeti.Real.erfc`):
$$D_{-1}(z) = \sqrt{\frac{\pi}{2}}\, e^{z^2 / 4}\,
  \mathrm{erfc}\left(\frac{z}{\sqrt{2}}\right).$$ -/
theorem parabolicCylinderDNeg_one_eq_erfc (z : ℝ) :
    parabolicCylinderDNeg 1 z =
      √(Real.pi / 2) * Real.exp (z ^ 2 / 4) * TauCeti.Real.erfc (z / √2) := by
  rw [parabolicCylinderDNeg_one_eq_erf, TauCeti.Real.erfc_def]

/-- Special value $D_{-1}(0) = \sqrt{\pi / 2}$ at the origin. -/
@[simp]
theorem parabolicCylinderDNeg_one_zero :
    parabolicCylinderDNeg 1 0 = √(Real.pi / 2) := by
  rw [parabolicCylinderDNeg_one_eq_erf]
  simp

end Real
