module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Negative-Order Parabolic Cylinder Function

This module develops the real negative-order parabolic cylinder function
`Real.parabolicCylinderNeg` ($D_{-p}(x)$ for $p > 0$), defined via its standard Laplace–Gaussian
integral representation
$$D_{-p}(x) = \frac{e^{-x^2/4}}{\Gamma(p)} \int_0^\infty t^{p-1} e^{-(t^2/2 + xt)}\,dt$$
(extended by $0$ for $p \le 0$).

## Main declarations

* `Real.parabolicCylinderNeg`, `Real.parabolicCylinderNeg_def`,
  `Real.parabolicCylinderNeg_of_pos`, `Real.parabolicCylinderNeg_of_nonpos`,
  `Real.parabolicCylinderNeg_zero_left`: core definition, unfolding lemmas, and boundary value at
  $p = 0$.
* `Real.integrableOn_rpow_mul_exp_neg_sq_add_mul`,
  `Real.not_integrableOn_rpow_mul_exp_neg_sq_add_mul`, `Real.parabolicCylinderNeg_pos`,
  `Real.parabolicCylinderNeg_nonneg`: sharp half-line integrability of the kernel and strict
  positivity for $p > 0$.
* `Real.integral_rpow_mul_exp_neg_sq_add_mul`: evaluation of the Gaussian–Laplace moment integral
  $\int_0^\infty t^{p-1} e^{-(b t^2 + g t)}\,dt$ in terms of `Real.parabolicCylinderNeg`.
* `Real.parabolicCylinderNeg_zero_right`, `Real.parabolicCylinderNeg_zero_right_eq_sqrt_pi`,
  `Real.parabolicCylinderNeg_one_zero`: closed-form value at $x = 0$, its Legendre duplication
  form, and the order-$-1$ benchmark $D_{-1}(0) = \sqrt{\pi / 2}$.
* `Real.hasDerivAt_parabolicCylinderNeg`, `Real.deriv_parabolicCylinderNeg`,
  `Real.differentiable_parabolicCylinderNeg`, `Real.continuous_parabolicCylinderNeg`,
  `Real.parabolicCylinderNeg_recurrence`, `Real.parabolicCylinderNeg_ode`: first derivative,
  regularity, three-term contiguous recurrence, and Weber's differential equation.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace Real

/-! ### Core definition and unfolding API -/

/-- The negative-order parabolic cylinder function `D_{-p}(x)` for real `p, x : ℝ`, given for
`0 < p` by
`(exp (-(x ^ 2 / 4)) / Gamma p) * ∫ t in Ioi 0, t ^ (p - 1) * exp (-(t ^ 2 / 2 + x * t))`
and extended by `0` for `p ≤ 0`. -/
def parabolicCylinderNeg (p x : ℝ) : ℝ :=
  if 0 < p then
    (Real.exp (-(x ^ 2 / 4)) / Real.Gamma p) *
      ∫ t in Set.Ioi (0 : ℝ), t ^ (p - 1) * Real.exp (-(t ^ 2 / 2 + x * t))
  else 0

/-- Unfolding lemma for `Real.parabolicCylinderNeg`. -/
theorem parabolicCylinderNeg_def (p x : ℝ) :
    parabolicCylinderNeg p x =
      if 0 < p then
        (Real.exp (-(x ^ 2 / 4)) / Real.Gamma p) *
          ∫ t in Set.Ioi (0 : ℝ), t ^ (p - 1) * Real.exp (-(t ^ 2 / 2 + x * t))
      else 0 := by
  rfl

/-- Integral formula for `Real.parabolicCylinderNeg p x` when `0 < p`. -/
theorem parabolicCylinderNeg_of_pos {p : ℝ} (hp : 0 < p) (x : ℝ) :
    parabolicCylinderNeg p x =
      (Real.exp (-(x ^ 2 / 4)) / Real.Gamma p) *
        ∫ t in Set.Ioi (0 : ℝ), t ^ (p - 1) * Real.exp (-(t ^ 2 / 2 + x * t)) := by
  rw [parabolicCylinderNeg_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hp h

/-- Outside the positive-order domain (`p ≤ 0`), `Real.parabolicCylinderNeg p x = 0`. -/
theorem parabolicCylinderNeg_of_nonpos {p : ℝ} (hp : p ≤ 0) (x : ℝ) :
    parabolicCylinderNeg p x = 0 := by
  rw [parabolicCylinderNeg_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_ge hp)

/-- At the boundary `p = 0` (outside the integral domain `0 < p`), the piecewise extension
defines `Real.parabolicCylinderNeg 0 x = 0` (rather than the analytic continuation
`Real.exp (-(x ^ 2 / 4))`). -/
theorem parabolicCylinderNeg_zero_left (x : ℝ) :
    parabolicCylinderNeg 0 x = 0 :=
  parabolicCylinderNeg_of_nonpos le_rfl x

/-! ### Sharp integrability and strict positivity -/

private lemma neg_quad_add_mul_le {b : ℝ} (hb : 0 < b) (g t : ℝ) :
    -(b * t ^ 2 + g * t) ≤ -(b / 2) * t ^ 2 + g ^ 2 / (2 * b) := by
  have hsq : 0 ≤ (b * t + g) ^ 2 / (2 * b) := div_nonneg (sq_nonneg _) (by positivity)
  have halg : -(b / 2) * t ^ 2 + g ^ 2 / (2 * b) - (-(b * t ^ 2 + g * t)) =
      (b * t + g) ^ 2 / (2 * b) := by
    field_simp [hb.ne']
    ring
  linarith

/-- For `0 < p`, `0 < b`, and any `g : ℝ`, the Gaussian–Laplace kernel
`t ↦ t ^ (p - 1) * Real.exp (-(b * t ^ 2 + g * t))` is integrable on `Set.Ioi 0`. -/
theorem integrableOn_rpow_mul_exp_neg_sq_add_mul {p b : ℝ} (hp : 0 < p) (hb : 0 < b) (g : ℝ) :
    IntegrableOn (fun t : ℝ ↦ t ^ (p - 1) * Real.exp (-(b * t ^ 2 + g * t))) (Set.Ioi 0) := by
  have hbase : IntegrableOn
      (fun t : ℝ ↦ Real.exp (g ^ 2 / (2 * b)) * (t ^ (p - 1) * Real.exp (-(b / 2) * t ^ 2)))
      (Set.Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_sq (half_pos hb) (by linarith : -1 < p - 1)).const_mul _
  refine hbase.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have hnonneg : 0 ≤ t ^ (p - 1) * Real.exp (-(b * t ^ 2 + g * t)) :=
    mul_nonneg (rpow_nonneg ht.le _) (exp_nonneg _)
  rw [Real.norm_of_nonneg hnonneg]
  calc t ^ (p - 1) * Real.exp (-(b * t ^ 2 + g * t))
      ≤ t ^ (p - 1) * Real.exp (-(b / 2) * t ^ 2 + g ^ 2 / (2 * b)) :=
        mul_le_mul_of_nonneg_left (exp_le_exp.2 (neg_quad_add_mul_le hb g t))
          (rpow_nonneg ht.le _)
    _ = Real.exp (g ^ 2 / (2 * b)) * (t ^ (p - 1) * Real.exp (-(b / 2) * t ^ 2)) := by
        rw [exp_add]; ring

/-- Converse integrability guard: when `p ≤ 0`, `t ↦ t ^ (p - 1) * exp (-(b * t ^ 2 + g * t))`
is not integrable on `Set.Ioi 0` for any `b, g : ℝ`. -/
theorem not_integrableOn_rpow_mul_exp_neg_sq_add_mul {p : ℝ} (hp : p ≤ 0) (b g : ℝ) :
    ¬ IntegrableOn (fun t : ℝ ↦ t ^ (p - 1) * Real.exp (-(b * t ^ 2 + g * t))) (Set.Ioi 0) := by
  intro hint
  have hIoo : IntegrableOn (fun t : ℝ ↦ t ^ (p - 1) * Real.exp (-(b * t ^ 2 + g * t)))
      (Ioo (0 : ℝ) 1) :=
    hint.mono_set Ioo_subset_Ioi_self
  have hII : IntervalIntegrable (fun t : ℝ ↦ t ^ (p - 1) * Real.exp (-(b * t ^ 2 + g * t)))
      volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hIoo
  have hcont : ContinuousOn (fun t : ℝ ↦ Real.exp (b * t ^ 2 + g * t)) [[0, 1]] :=
    (Real.continuous_exp.comp (by fun_prop)).continuousOn
  have hrpow : IntegrableOn (fun t : ℝ ↦ t ^ (p - 1)) (Ioo (0 : ℝ) 1) := by
    have hprod := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
      (hII.mul_continuousOn hcont)
    refine hprod.congr_fun (fun t _ ↦ ?_) measurableSet_Ioo
    simp only [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one] at hrpow
  linarith

/-- For every `0 < p` and `x : ℝ`, `Real.parabolicCylinderNeg p x` is strictly positive. -/
theorem parabolicCylinderNeg_pos {p : ℝ} (hp : 0 < p) (x : ℝ) :
    0 < parabolicCylinderNeg p x := by
  rw [parabolicCylinderNeg_of_pos hp]
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (p - 1) * Real.exp (-(t ^ 2 / 2 + x * t)))
      (Set.Ioi 0) := by
    simpa only [one_div, inv_mul_eq_div] using
      integrableOn_rpow_mul_exp_neg_sq_add_mul hp (by norm_num : (0 : ℝ) < 1 / 2) x
  have hf_pos : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < t ^ (p - 1) * Real.exp (-(t ^ 2 / 2 + x * t)) :=
    fun t (ht : 0 < t) ↦ mul_pos (rpow_pos_of_pos ht _) (exp_pos _)
  have hint_pos :
      0 < ∫ t in Set.Ioi (0 : ℝ), t ^ (p - 1) * Real.exp (-(t ^ 2 / 2 + x * t)) := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hint).2 ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using (hf_pos t ht).le
    · have hsup : Function.support
          (fun t : ℝ ↦ t ^ (p - 1) * Real.exp (-(t ^ 2 / 2 + x * t))) ∩ Set.Ioi 0 = Set.Ioi 0 :=
        Set.ext fun t ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨(hf_pos t h).ne', h⟩⟩
      rw [hsup, Real.volume_Ioi]
      exact ENNReal.zero_lt_top
  exact mul_pos (div_pos (exp_pos _) (Gamma_pos_of_pos hp)) hint_pos

/-- For all `p, x : ℝ`, `0 ≤ Real.parabolicCylinderNeg p x`. -/
theorem parabolicCylinderNeg_nonneg (p x : ℝ) : 0 ≤ parabolicCylinderNeg p x := by
  rcases le_or_gt p 0 with hp | hp
  · rw [parabolicCylinderNeg_of_nonpos hp]
  · exact (parabolicCylinderNeg_pos hp x).le

/-! ### Gaussian–Laplace moment integral -/

/-- Evaluation of the Gaussian–Laplace moment integral on `(0, ∞)`:
for `0 < p`, `0 < b`, and `g : ℝ`,
`∫ t in Ioi 0, t ^ (p - 1) * exp (-(b * t ^ 2 + g * t))` equals
`(2 * b) ^ (-(p / 2)) * Gamma p * exp (g ^ 2 / (8 * b)) *`
`parabolicCylinderNeg p (g / √(2 * b))`. -/
theorem integral_rpow_mul_exp_neg_sq_add_mul {p b : ℝ} (hp : 0 < p) (hb : 0 < b) (g : ℝ) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ (p - 1) * Real.exp (-(b * t ^ 2 + g * t)) =
      (2 * b) ^ (-(p / 2)) * Real.Gamma p * Real.exp (g ^ 2 / (8 * b)) *
        parabolicCylinderNeg p (g / √(2 * b)) := by
  have h2b : 0 < 2 * b := by positivity
  set c : ℝ := √(2 * b)
  have hc : 0 < c := sqrt_pos.2 h2b
  have hcsq : c ^ 2 = 2 * b := sq_sqrt h2b.le
  have hscale :
      c * ∫ t in Set.Ioi (0 : ℝ), (c * t) ^ (p - 1) *
          Real.exp (-((c * t) ^ 2 / 2 + (g / c) * (c * t))) =
        ∫ u in Set.Ioi (0 : ℝ), u ^ (p - 1) * Real.exp (-(u ^ 2 / 2 + (g / c) * u)) := by
    simpa only [smul_eq_mul, mul_zero] using
      integral_comp_mul_left_Ioi'
        (fun u : ℝ ↦ u ^ (p - 1) * Real.exp (-(u ^ 2 / 2 + (g / c) * u))) 0 hc
  have hcongr :
      ∫ t in Set.Ioi (0 : ℝ), (c * t) ^ (p - 1) *
          Real.exp (-((c * t) ^ 2 / 2 + (g / c) * (c * t))) =
        c ^ (p - 1) * ∫ t in Set.Ioi (0 : ℝ), t ^ (p - 1) * Real.exp (-(b * t ^ 2 + g * t)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [mul_rpow hc.le ht.le]
    have hexp : (c * t) ^ 2 / 2 + (g / c) * (c * t) = b * t ^ 2 + g * t := by
      have hc0 : c ≠ 0 := hc.ne'
      calc (c * t) ^ 2 / 2 + (g / c) * (c * t)
          = c ^ 2 * t ^ 2 / 2 + g * t := by field_simp [hc0]
        _ = (2 * b) * t ^ 2 / 2 + g * t := by rw [hcsq]
        _ = b * t ^ 2 + g * t := by ring
    rw [hexp]
    ring
  have hcpow : c * c ^ (p - 1) = (2 * b) ^ (p / 2) := by
    calc c * c ^ (p - 1)
        = c ^ (1 : ℝ) * c ^ (p - 1) := by rw [rpow_one]
      _ = c ^ (1 + (p - 1)) := by rw [← rpow_add hc]
      _ = c ^ p := by ring_nf
      _ = ((2 * b) ^ (1 / 2 : ℝ)) ^ p := by dsimp only [c]; rw [sqrt_eq_rpow]
      _ = (2 * b) ^ ((1 / 2 : ℝ) * p) := by rw [← rpow_mul h2b.le]
      _ = (2 * b) ^ (p / 2) := by ring_nf
  have hmain :
      (2 * b) ^ (p / 2) * ∫ t in Set.Ioi (0 : ℝ), t ^ (p - 1) * Real.exp (-(b * t ^ 2 + g * t)) =
        ∫ u in Set.Ioi (0 : ℝ), u ^ (p - 1) * Real.exp (-(u ^ 2 / 2 + (g / c) * u)) := by
    rw [← hcpow, mul_assoc, ← hcongr, hscale]
  rw [parabolicCylinderNeg_of_pos hp, ← hmain]
  have hpow_inv : (2 * b) ^ (-(p / 2)) * (2 * b) ^ (p / 2) = 1 := by
    rw [← rpow_add h2b, neg_add_cancel, rpow_zero]
  have hexp_inv : Real.exp (g ^ 2 / (8 * b)) * Real.exp (-((g / c) ^ 2 / 4)) = 1 := by
    rw [← exp_add]
    have harg : g ^ 2 / (8 * b) + -((g / c) ^ 2 / 4) = 0 := by
      rw [div_pow, hcsq]
      field_simp [hb.ne']
      ring
    rw [harg, exp_zero]
  have hG0 : Real.Gamma p ≠ 0 := (Gamma_pos_of_pos hp).ne'
  set I0 : ℝ := ∫ t in Set.Ioi (0 : ℝ), t ^ (p - 1) * Real.exp (-(b * t ^ 2 + g * t))
  calc I0
      = 1 * 1 * 1 * I0 := by ring
    _ = ((2 * b) ^ (-(p / 2)) * (2 * b) ^ (p / 2)) *
          (Real.Gamma p / Real.Gamma p) *
          (Real.exp (g ^ 2 / (8 * b)) * Real.exp (-((g / c) ^ 2 / 4))) * I0 := by
        rw [hpow_inv, div_self hG0, hexp_inv]
    _ = (2 * b) ^ (-(p / 2)) * Real.Gamma p * Real.exp (g ^ 2 / (8 * b)) *
          (Real.exp (-((g / c) ^ 2 / 4)) / Real.Gamma p * ((2 * b) ^ (p / 2) * I0)) := by
        ring

/-! ### Special values at `x = 0` and Legendre duplication bridge -/

/-- Closed-form value at `x = 0` for `0 < p`:
`parabolicCylinderNeg p 0 = 2 ^ (p / 2 - 1) * Gamma (p / 2) / Gamma p`. -/
theorem parabolicCylinderNeg_zero_right {p : ℝ} (hp : 0 < p) :
    parabolicCylinderNeg p 0 = (2 : ℝ) ^ (p / 2 - 1) * Real.Gamma (p / 2) / Real.Gamma p := by
  have hsub :
      2 * ∫ t in Set.Ioi (0 : ℝ), t ^ (p - 1) * Real.exp (-(t ^ 2 / 2)) =
        ∫ y in Set.Ioi (0 : ℝ), y ^ (p / 2 - 1) * Real.exp (-((1 / 2 : ℝ) * y)) := by
    have hcov := integral_comp_rpow_Ioi_of_pos
      (g := fun y : ℝ ↦ y ^ (p / 2 - 1) * Real.exp (-((1 / 2 : ℝ) * y))) (p := 2) zero_lt_two
    rw [← hcov, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    simp only [smul_eq_mul]
    have hpow : t ^ (2 - 1 : ℝ) * (t ^ (2 : ℝ)) ^ (p / 2 - 1) = t ^ (p - 1) := by
      rw [← rpow_mul ht.le, show (2 : ℝ) - 1 = 1 by norm_num, ← rpow_add ht]
      congr 1
      ring
    have hexp : -((1 / 2 : ℝ) * t ^ (2 : ℝ)) = -(t ^ 2 / 2) := by
      rw [rpow_two]; ring
    rw [hexp]
    calc 2 * (t ^ (p - 1) * Real.exp (-(t ^ 2 / 2)))
        = 2 * t ^ (p - 1) * Real.exp (-(t ^ 2 / 2)) := by ring
      _ = 2 * (t ^ (2 - 1 : ℝ) * (t ^ (2 : ℝ)) ^ (p / 2 - 1)) * Real.exp (-(t ^ 2 / 2)) := by
          rw [hpow]
      _ = 2 * t ^ (2 - 1 : ℝ) * ((t ^ (2 : ℝ)) ^ (p / 2 - 1) * Real.exp (-(t ^ 2 / 2))) := by
          ring
  have hgam :
      ∫ y in Set.Ioi (0 : ℝ), y ^ (p / 2 - 1) * Real.exp (-((1 / 2 : ℝ) * y)) =
        (2 : ℝ) ^ (p / 2) * Real.Gamma (p / 2) := by
    simpa only [one_div, inv_inv] using
      integral_rpow_mul_exp_neg_mul_Ioi (half_pos hp) (by norm_num : (0 : ℝ) < 1 / 2)
  have hpow2 : (2 : ℝ)⁻¹ * (2 : ℝ) ^ (p / 2) = (2 : ℝ) ^ (p / 2 - 1) := by
    rw [← rpow_neg_one, ← rpow_add zero_lt_two]
    congr 1
    ring
  have hint :
      ∫ t in Set.Ioi (0 : ℝ), t ^ (p - 1) * Real.exp (-(t ^ 2 / 2 + 0 * t)) =
        (2 : ℝ) ^ (p / 2 - 1) * Real.Gamma (p / 2) := by
    calc ∫ t in Set.Ioi (0 : ℝ), t ^ (p - 1) * Real.exp (-(t ^ 2 / 2 + 0 * t))
        = ∫ t in Set.Ioi (0 : ℝ), t ^ (p - 1) * Real.exp (-(t ^ 2 / 2)) := by
            simp only [zero_mul, add_zero]
      _ = (2 : ℝ)⁻¹ * (2 * ∫ t in Set.Ioi (0 : ℝ), t ^ (p - 1) * Real.exp (-(t ^ 2 / 2))) := by
            ring
      _ = (2 : ℝ)⁻¹ * ((2 : ℝ) ^ (p / 2) * Real.Gamma (p / 2)) := by rw [hsub, hgam]
      _ = (2 : ℝ) ^ (p / 2 - 1) * Real.Gamma (p / 2) := by rw [← mul_assoc, hpow2]
  rw [parabolicCylinderNeg_of_pos hp, hint]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
    exp_zero]
  ring

/-- Legendre duplication form of the `x = 0` value for `0 < p`:
`parabolicCylinderNeg p 0 = √π / (2 ^ (p / 2) * Gamma ((p + 1) / 2))`. -/
theorem parabolicCylinderNeg_zero_right_eq_sqrt_pi {p : ℝ} (hp : 0 < p) :
    parabolicCylinderNeg p 0 = √Real.pi / (2 ^ (p / 2) * Real.Gamma ((p + 1) / 2)) := by
  rw [parabolicCylinderNeg_zero_right hp]
  have hdup := Real.Gamma_mul_Gamma_add_half (p / 2)
  rw [show p / 2 + 1 / 2 = (p + 1) / 2 by ring, show 2 * (p / 2) = p by ring] at hdup
  have hGp : Real.Gamma p ≠ 0 := (Gamma_pos_of_pos hp).ne'
  have hGp1 : Real.Gamma ((p + 1) / 2) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
  have hpow : (2 : ℝ) ^ (p / 2 - 1) * (2 : ℝ) ^ (1 - p) * (2 : ℝ) ^ (p / 2) = 1 := by
    rw [← rpow_add zero_lt_two, ← rpow_add zero_lt_two]
    have hexp : p / 2 - 1 + (1 - p) + p / 2 = 0 := by ring
    rw [hexp, rpow_zero]
  have h2pos : (2 : ℝ) ^ (p / 2) ≠ 0 := (rpow_pos_of_pos zero_lt_two _).ne'
  rw [div_eq_div_iff hGp (mul_ne_zero h2pos hGp1)]
  calc (2 : ℝ) ^ (p / 2 - 1) * Real.Gamma (p / 2) * ((2 : ℝ) ^ (p / 2) * Real.Gamma ((p + 1) / 2))
      = (2 : ℝ) ^ (p / 2 - 1) * (2 : ℝ) ^ (p / 2) *
          (Real.Gamma (p / 2) * Real.Gamma ((p + 1) / 2)) := by ring
    _ = (2 : ℝ) ^ (p / 2 - 1) * (2 : ℝ) ^ (p / 2) *
          (Real.Gamma p * (2 : ℝ) ^ (1 - p) * √Real.pi) := by rw [hdup]
    _ = ((2 : ℝ) ^ (p / 2 - 1) * (2 : ℝ) ^ (1 - p) * (2 : ℝ) ^ (p / 2)) *
          (√Real.pi * Real.Gamma p) := by ring
    _ = √Real.pi * Real.Gamma p := by rw [hpow, one_mul]

/-- Closed-form benchmark at `p = 1`, `x = 0`: `parabolicCylinderNeg 1 0 = √(π / 2)`. -/
theorem parabolicCylinderNeg_one_zero :
    parabolicCylinderNeg 1 0 = √(Real.pi / 2) := by
  rw [parabolicCylinderNeg_zero_right_eq_sqrt_pi zero_lt_one]
  norm_num [Gamma_one, ← sqrt_eq_rpow, sqrt_div pi_nonneg 2]

/-! ### Derivative, regularity, contiguous recurrence, and Weber ODE -/

private def pcIntegral (p x : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), t ^ (p - 1) * Real.exp (-(t ^ 2 / 2 + x * t))

private lemma hasDerivAt_pcIntegral {p : ℝ} (hp : 0 < p) (x₀ : ℝ) :
    HasDerivAt (pcIntegral p) (-pcIntegral (p + 1) x₀) x₀ := by
  let μ : Measure ℝ := volume.restrict (Set.Ioi 0)
  let F : ℝ → ℝ → ℝ := fun x t ↦ t ^ (p - 1) * Real.exp (-(t ^ 2 / 2 + x * t))
  let F' : ℝ → ℝ → ℝ := fun x t ↦ -(t ^ p * Real.exp (-(t ^ 2 / 2 + x * t)))
  let bound : ℝ → ℝ := fun t ↦
    t ^ ((p + 1) - 1) * Real.exp (-((1 / 2 : ℝ) * t ^ 2 + (x₀ - 1) * t))
  have hs : Metric.ball x₀ 1 ∈ 𝓝 x₀ := Metric.ball_mem_nhds x₀ zero_lt_one
  have hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) μ :=
    Eventually.of_forall fun x ↦ Measurable.aestronglyMeasurable (by fun_prop)
  have hF_int : Integrable (F x₀) μ := by
    dsimp only [μ, F]
    change IntegrableOn (fun t : ℝ ↦ t ^ (p - 1) * Real.exp (-(t ^ 2 / 2 + x₀ * t))) (Set.Ioi 0)
    refine (integrableOn_rpow_mul_exp_neg_sq_add_mul hp
      (by norm_num : (0 : ℝ) < 1 / 2) x₀).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    simp only [one_div, inv_mul_eq_div]
  have hF'_meas : AEStronglyMeasurable (F' x₀) μ :=
    Measurable.aestronglyMeasurable (by fun_prop)
  have h_bound : ∀ᵐ t ∂μ, ∀ x ∈ Metric.ball x₀ 1, ‖F' x t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    intro x hx
    have hx_dist : |x - x₀| < 1 := by simpa only [Metric.mem_ball, Real.dist_eq] using hx
    have hx_ge : x₀ - 1 ≤ x := by linarith [(abs_lt.1 hx_dist).1]
    have hnn : 0 ≤ t ^ p * Real.exp (-(t ^ 2 / 2 + x * t)) :=
      mul_nonneg (rpow_nonneg ht.le _) (exp_nonneg _)
    simp only [F', norm_neg, Real.norm_of_nonneg hnn, bound, add_sub_cancel_right]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (rpow_nonneg ht.le _)
    nlinarith
  have hbound_int : Integrable bound μ := by
    dsimp only [μ, bound]
    exact integrableOn_rpow_mul_exp_neg_sq_add_mul (by linarith : 0 < p + 1)
      (by norm_num : (0 : ℝ) < 1 / 2) (x₀ - 1)
  have h_diff : ∀ᵐ t ∂μ, ∀ x ∈ Metric.ball x₀ 1, HasDerivAt (F · t) (F' x t) x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    intro x _
    have hlin : HasDerivAt (fun y : ℝ ↦ -(t ^ 2 / 2 + y * t)) (-t) x := by
      have h := (hasDerivAt_neg (t ^ 2 / 2 + x * t)).comp x
        (((hasDerivAt_id x).mul_const t).const_add (t ^ 2 / 2))
      refine h.congr_deriv ?_
      ring
    have hd := (hlin.exp).const_mul (t ^ (p - 1))
    refine hd.congr_deriv ?_
    have hrpow : t ^ (p - 1) * t = t ^ p := by
      have h := rpow_add_one ht.ne' (p - 1)
      simpa only [sub_add_cancel] using h.symm
    calc t ^ (p - 1) * (Real.exp (-(t ^ 2 / 2 + x * t)) * -t)
        = -(t ^ (p - 1) * t * Real.exp (-(t ^ 2 / 2 + x * t))) := by ring
      _ = -(t ^ p * Real.exp (-(t ^ 2 / 2 + x * t))) := by rw [hrpow]
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
    h_bound hbound_int h_diff).2
  refine key.congr_deriv ?_
  calc ∫ t in Set.Ioi (0 : ℝ), F' x₀ t
      = -∫ t in Set.Ioi (0 : ℝ), t ^ p * Real.exp (-(t ^ 2 / 2 + x₀ * t)) := integral_neg _
    _ = -pcIntegral (p + 1) x₀ := by simp only [pcIntegral, add_sub_cancel_right]

/-- First derivative of `Real.parabolicCylinderNeg p` for `0 < p`:
`-(x / 2) * parabolicCylinderNeg p x - p * parabolicCylinderNeg (p + 1) x`. -/
theorem hasDerivAt_parabolicCylinderNeg {p : ℝ} (hp : 0 < p) (x : ℝ) :
    HasDerivAt (parabolicCylinderNeg p)
      (-(x / 2) * parabolicCylinderNeg p x - p * parabolicCylinderNeg (p + 1) x) x := by
  have hgauss : HasDerivAt (fun y : ℝ ↦ Real.exp (-(y ^ 2 / 4)) / Real.Gamma p)
      (-(x / 2) * (Real.exp (-(x ^ 2 / 4)) / Real.Gamma p)) x := by
    have harg : HasDerivAt (fun y : ℝ ↦ -(y ^ 2 / 4)) (-(x / 2)) x := by
      have h := (hasDerivAt_neg (x ^ 2 / 4)).comp x ((hasDerivAt_pow 2 x).div_const 4)
      refine h.congr_deriv ?_
      ring
    refine (harg.exp.div_const (Real.Gamma p)).congr_deriv ?_
    ring
  have hev : (fun y : ℝ ↦ (Real.exp (-(y ^ 2 / 4)) / Real.Gamma p) * pcIntegral p y) =ᶠ[𝓝 x]
      parabolicCylinderNeg p :=
    Eventually.of_forall fun y ↦ (parabolicCylinderNeg_of_pos hp y).symm
  have hprod := (hgauss.mul (hasDerivAt_pcIntegral hp x)).congr_of_eventuallyEq hev.symm
  refine hprod.congr_deriv ?_
  have hp1 : 0 < p + 1 := by linarith
  have hGp : Real.Gamma (p + 1) = p * Real.Gamma p := Gamma_add_one hp.ne'
  rw [parabolicCylinderNeg_of_pos hp x, parabolicCylinderNeg_of_pos hp1 x, hGp]
  change -(x / 2) * (Real.exp (-(x ^ 2 / 4)) / Real.Gamma p) * pcIntegral p x +
      (Real.exp (-(x ^ 2 / 4)) / Real.Gamma p) * (-pcIntegral (p + 1) x) =
    -(x / 2) * ((Real.exp (-(x ^ 2 / 4)) / Real.Gamma p) * pcIntegral p x) -
      p * ((Real.exp (-(x ^ 2 / 4)) / (p * Real.Gamma p)) * pcIntegral (p + 1) x)
  have hp0 : p ≠ 0 := hp.ne'
  field_simp [hp0]
  ring

/-- Pointwise derivative formula for `Real.parabolicCylinderNeg p` when `0 < p`. -/
theorem deriv_parabolicCylinderNeg {p : ℝ} (hp : 0 < p) (x : ℝ) :
    deriv (parabolicCylinderNeg p) x =
      -(x / 2) * parabolicCylinderNeg p x - p * parabolicCylinderNeg (p + 1) x :=
  (hasDerivAt_parabolicCylinderNeg hp x).deriv

/-- For every `p : ℝ`, `Real.parabolicCylinderNeg p` is everywhere differentiable on `ℝ`. -/
theorem differentiable_parabolicCylinderNeg (p : ℝ) :
    Differentiable ℝ (parabolicCylinderNeg p) := by
  rcases le_or_gt p 0 with hp | hp
  · intro x
    have hzero : parabolicCylinderNeg p = fun _ ↦ 0 :=
      funext (parabolicCylinderNeg_of_nonpos hp)
    rw [hzero]
    exact differentiableAt_const 0
  · exact fun x ↦ (hasDerivAt_parabolicCylinderNeg hp x).differentiableAt

/-- For every `p : ℝ`, `Real.parabolicCylinderNeg p` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_parabolicCylinderNeg (p : ℝ) :
    Continuous (parabolicCylinderNeg p) :=
  (differentiable_parabolicCylinderNeg p).continuous

/-- Three-term contiguous recurrence for `0 < p`:
`D_{-p}(x) - x * D_{-(p + 1)}(x) - (p + 1) * D_{-(p + 2)}(x) = 0`. -/
theorem parabolicCylinderNeg_recurrence {p : ℝ} (hp : 0 < p) (x : ℝ) :
    parabolicCylinderNeg p x - x * parabolicCylinderNeg (p + 1) x -
      (p + 1) * parabolicCylinderNeg (p + 2) x = 0 := by
  let u : ℝ → ℝ := fun t ↦ t ^ p
  let u' : ℝ → ℝ := fun t ↦ p * t ^ (p - 1)
  let v : ℝ → ℝ := fun t ↦ Real.exp (-(t ^ 2 / 2 + x * t))
  let v' : ℝ → ℝ := fun t ↦ -(t + x) * Real.exp (-(t ^ 2 / 2 + x * t))
  have hu : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt u (u' t) t :=
    fun t (ht : 0 < t) ↦ hasDerivAt_rpow_const (Or.inl ht.ne')
  have hv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt v (v' t) t := by
    intro t _
    have harg : HasDerivAt (fun s : ℝ ↦ -(s ^ 2 / 2 + x * s)) (-(t + x)) t := by
      have h := (hasDerivAt_neg (t ^ 2 / 2 + x * t)).comp t
        (((hasDerivAt_pow 2 t).div_const 2).add ((hasDerivAt_id t).const_mul x))
      refine h.congr_deriv ?_
      ring
    simpa only [v', mul_comm] using harg.exp
  have hi0 : IntegrableOn (fun t : ℝ ↦ t ^ (p - 1) * v t) (Set.Ioi 0) := by
    simpa only [v, one_div, inv_mul_eq_div] using
      integrableOn_rpow_mul_exp_neg_sq_add_mul hp (by norm_num : (0 : ℝ) < 1 / 2) x
  have hi1 : IntegrableOn (fun t : ℝ ↦ t ^ ((p + 1) - 1) * v t) (Set.Ioi 0) := by
    simpa only [v, one_div, inv_mul_eq_div] using
      integrableOn_rpow_mul_exp_neg_sq_add_mul (by linarith : 0 < p + 1)
        (by norm_num : (0 : ℝ) < 1 / 2) x
  have hi2 : IntegrableOn (fun t : ℝ ↦ t ^ ((p + 2) - 1) * v t) (Set.Ioi 0) := by
    simpa only [v, one_div, inv_mul_eq_div] using
      integrableOn_rpow_mul_exp_neg_sq_add_mul (by linarith : 0 < p + 2)
        (by norm_num : (0 : ℝ) < 1 / 2) x
  have huv_eq : Set.EqOn (fun t : ℝ ↦ u' t * v t + u t * v' t)
      (fun t : ℝ ↦ p * (t ^ (p - 1) * v t) - t ^ ((p + 2) - 1) * v t -
        x * (t ^ ((p + 1) - 1) * v t)) (Set.Ioi 0) := by
    intro t (ht : 0 < t)
    have hrpow1 : t ^ p * t = t ^ (p + 1) := (rpow_add_one ht.ne' p).symm
    have hexp2 : p + 2 - 1 = p + 1 := by ring
    dsimp only [u, u', v, v']
    rw [hexp2, add_sub_cancel_right]
    calc p * t ^ (p - 1) * Real.exp (-(t ^ 2 / 2 + x * t)) +
          t ^ p * (-(t + x) * Real.exp (-(t ^ 2 / 2 + x * t)))
        = p * (t ^ (p - 1) * Real.exp (-(t ^ 2 / 2 + x * t))) -
            (t ^ p * t) * Real.exp (-(t ^ 2 / 2 + x * t)) -
            x * (t ^ p * Real.exp (-(t ^ 2 / 2 + x * t))) := by ring
      _ = p * (t ^ (p - 1) * Real.exp (-(t ^ 2 / 2 + x * t))) -
            t ^ (p + 1) * Real.exp (-(t ^ 2 / 2 + x * t)) -
            x * (t ^ p * Real.exp (-(t ^ 2 / 2 + x * t))) := by rw [hrpow1]
  have hlin_int : IntegrableOn
      (fun t : ℝ ↦ p * (t ^ (p - 1) * v t) - t ^ ((p + 2) - 1) * v t -
        x * (t ^ ((p + 1) - 1) * v t)) (Set.Ioi 0) :=
    ((hi0.const_mul p).sub hi2).sub (hi1.const_mul x)
  have huv : IntegrableOn (u' * v + u * v') (Set.Ioi 0) :=
    hlin_int.congr_fun huv_eq.symm measurableSet_Ioi
  have h_zero : Tendsto (u * v) (𝓝[>] 0) (𝓝 0) := by
    have hu_cont : ContinuousAt u 0 := (continuous_rpow_const hp.le).continuousAt
    have hv_cont : ContinuousAt v 0 := (Real.continuous_exp.comp (by fun_prop)).continuousAt
    have huv0 : (u * v) 0 = 0 := by
      simp [u, v, Real.zero_rpow hp.ne']
    have hlim : Tendsto (u * v) (𝓝 0) (𝓝 0) := by
      simpa only [huv0] using (hu_cont.mul hv_cont).tendsto
    exact hlim.mono_left nhdsWithin_le_nhds
  have h_infty : Tendsto (u * v) atTop (𝓝 0) := by
    have hupper : Tendsto (fun t : ℝ ↦ Real.exp ((x - 1) ^ 2 / 2) * (t ^ p * Real.exp (-1 * t)))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p 1 zero_lt_one).const_mul _
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact mul_nonneg (rpow_nonneg ht _) (exp_nonneg _)
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have harg : -(t ^ 2 / 2 + x * t) ≤ -1 * t + (x - 1) ^ 2 / 2 := by
        nlinarith [sq_nonneg (t + (x - 1))]
      calc (u * v) t
          = t ^ p * Real.exp (-(t ^ 2 / 2 + x * t)) := rfl
        _ ≤ t ^ p * Real.exp (-1 * t + (x - 1) ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left (exp_le_exp.2 harg) (rpow_nonneg ht _)
        _ = Real.exp ((x - 1) ^ 2 / 2) * (t ^ p * Real.exp (-1 * t)) := by
            rw [exp_add]; ring
  have hibp : ∫ t in Set.Ioi (0 : ℝ), u' t * v t + u t * v' t = 0 := by
    simpa only [sub_zero] using integral_Ioi_deriv_mul_eq_sub hu hv huv h_zero h_infty
  have hsum :
      ∫ t in Set.Ioi (0 : ℝ), u' t * v t + u t * v' t =
        p * pcIntegral p x - pcIntegral (p + 2) x - x * pcIntegral (p + 1) x := by
    have hsub12 : IntegrableOn (fun t : ℝ ↦ p * (t ^ (p - 1) * v t) - t ^ ((p + 2) - 1) * v t)
        (Set.Ioi 0) := (hi0.const_mul p).sub hi2
    have hi0m : IntegrableOn (fun t : ℝ ↦ p * (t ^ (p - 1) * v t)) (Set.Ioi 0) :=
      hi0.const_mul p
    have hi1m : IntegrableOn (fun t : ℝ ↦ x * (t ^ ((p + 1) - 1) * v t)) (Set.Ioi 0) :=
      hi1.const_mul x
    rw [setIntegral_congr_fun measurableSet_Ioi huv_eq, integral_sub hsub12 hi1m,
      integral_sub hi0m hi2, integral_const_mul, integral_const_mul]
    simp only [pcIntegral, v, add_sub_cancel_right, show p + 2 - 1 = p + 1 by ring]
  have hpc : p * pcIntegral p x - x * pcIntegral (p + 1) x - pcIntegral (p + 2) x = 0 := by
    linarith [hibp, hsum]
  have hp1 : 0 < p + 1 := by linarith
  have hp2 : 0 < p + 2 := by linarith
  rw [parabolicCylinderNeg_of_pos hp, parabolicCylinderNeg_of_pos hp1,
    parabolicCylinderNeg_of_pos hp2]
  change (Real.exp (-(x ^ 2 / 4)) / Real.Gamma p) * pcIntegral p x -
      x * ((Real.exp (-(x ^ 2 / 4)) / Real.Gamma (p + 1)) * pcIntegral (p + 1) x) -
      (p + 1) * ((Real.exp (-(x ^ 2 / 4)) / Real.Gamma (p + 2)) * pcIntegral (p + 2) x) = 0
  have hGp1 : Real.Gamma (p + 1) = p * Real.Gamma p := Gamma_add_one hp.ne'
  have hGp2 : Real.Gamma (p + 2) = (p + 1) * Real.Gamma (p + 1) := by
    rw [show p + 2 = (p + 1) + 1 by ring]
    exact Gamma_add_one hp1.ne'
  rw [hGp2, hGp1]
  have hp0 : p ≠ 0 := hp.ne'
  have hp10 : p + 1 ≠ 0 := hp1.ne'
  have hG0 : Real.Gamma p ≠ 0 := (Gamma_pos_of_pos hp).ne'
  field_simp [hp0, hp10, hG0]
  linear_combination Real.exp (-(x ^ 2 / 4)) * hpc

/-- **Weber's differential equation** for `Real.parabolicCylinderNeg p` (`0 < p`):
`deriv (deriv (parabolicCylinderNeg p)) x +`
`(-(p - 1 / 2) - x ^ 2 / 4) * parabolicCylinderNeg p x = 0`. -/
theorem parabolicCylinderNeg_ode {p : ℝ} (hp : 0 < p) (x : ℝ) :
    deriv (deriv (parabolicCylinderNeg p)) x +
      (-(p - 1 / 2) - x ^ 2 / 4) * parabolicCylinderNeg p x = 0 := by
  have hp1 : 0 < p + 1 := by linarith
  have hd_eq : deriv (parabolicCylinderNeg p) =
      fun y : ℝ ↦ -(y / 2) * parabolicCylinderNeg p y - p * parabolicCylinderNeg (p + 1) y :=
    funext (deriv_parabolicCylinderNeg hp)
  have hhalf : HasDerivAt (fun y : ℝ ↦ -(y / 2)) (-(1 / 2 : ℝ)) x := by
    have h := (hasDerivAt_neg (x / 2)).comp x ((hasDerivAt_id x).div_const 2)
    refine h.congr_deriv ?_
    ring
  have hd1 := hhalf.mul (hasDerivAt_parabolicCylinderNeg hp x)
  have hd2 := (hasDerivAt_parabolicCylinderNeg hp1 x).const_mul p
  have hd2' : deriv (fun y : ℝ ↦
      -(y / 2) * parabolicCylinderNeg p y - p * parabolicCylinderNeg (p + 1) y) x =
      -(1 / 2) * parabolicCylinderNeg p x +
        -(x / 2) * (-(x / 2) * parabolicCylinderNeg p x - p * parabolicCylinderNeg (p + 1) x) -
        p * (-(x / 2) * parabolicCylinderNeg (p + 1) x -
          (p + 1) * parabolicCylinderNeg (p + 1 + 1) x) :=
    (hd1.sub hd2).deriv
  rw [show p + 1 + 1 = p + 2 by ring] at hd2'
  rw [hd_eq, hd2']
  have hrec := parabolicCylinderNeg_recurrence hp x
  set D0 := parabolicCylinderNeg p x
  set D1 := parabolicCylinderNeg (p + 1) x
  set D2 := parabolicCylinderNeg (p + 2) x
  linear_combination (-p) * hrec

end Real
