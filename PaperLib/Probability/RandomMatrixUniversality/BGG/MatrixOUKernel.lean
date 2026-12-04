/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BGG.HoffmanWielandt

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi

/-!
# 1D Ornstein-Uhlenbeck Mehler Kernel and Flow Density

This module develops the 1D analytic foundations for the Ornstein-Uhlenbeck (OU) flow relative to
a centered Gaussian reference measure `gaussianReal 0 (Real.toNNReal v)`:

1. The 1D Mehler kernel `ouKernel1D v t x z`, including symmetry, completed-square global upper
   and Gaussian lower bounds, Gaussian PDF factorization, the Mehler semigroup identity, exact
   spatial/temporal derivatives, the 1D OU heat equation, and the exact Gaussian KL divergence.
2. The 1D OU density `ouDensity1D v t ν₀ x` relative to `gaussianReal 0 (Real.toNNReal v)`,
   including strict positivity, uniform bounds, logarithmic growth, Radon-Nikodym density
   representation, `C¹` regularity, spatial/temporal derivatives and growth bounds, the 1D Mehler
   semigroup law, the 1D KL entropy bound via Jensen's inequality, and 1D Gaussian integration by
   parts for the OU generator.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology Matrix

namespace ProbabilityTheory

/-! ## Section 1: 1D Ornstein-Uhlenbeck Mehler Kernel -/

/-- The 1D Ornstein-Uhlenbeck Mehler kernel at variance `v > 0` and time `t > 0`, giving the
Radon-Nikodym density of `N(e^{-t/2} z, v (1 - e^{-t}))` with respect to `N(0, v)`. -/
def ouKernel1D (v t x z : ℝ) : ℝ :=
  (Real.sqrt (1 - Real.exp (-t)))⁻¹ *
    Real.exp (-(x - Real.exp (-t / 2) * z) ^ 2 / (2 * v * (1 - Real.exp (-t))) +
      x ^ 2 / (2 * v))

/-- Definitional expansion of `ProbabilityTheory.ouKernel1D`. -/
theorem ouKernel1D_def (v t x z : ℝ) :
    ouKernel1D v t x z =
      (Real.sqrt (1 - Real.exp (-t)))⁻¹ *
        Real.exp (-(x - Real.exp (-t / 2) * z) ^ 2 / (2 * v * (1 - Real.exp (-t))) +
          x ^ 2 / (2 * v)) := (rfl)

private theorem one_sub_exp_neg_pos {t : ℝ} (ht : 0 < t) : 0 < 1 - Real.exp (-t) := by
  linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)]

private theorem exp_neg_half_sq (t : ℝ) : Real.exp (-t / 2) ^ 2 = Real.exp (-t) := by
  rw [sq, ← Real.exp_add]
  congr 1; ring

theorem ouKernel1D_pos {t : ℝ} (ht : 0 < t) (v x z : ℝ) : 0 < ouKernel1D v t x z := by
  rw [ouKernel1D_def]
  have hs : 0 < 1 - Real.exp (-t) := one_sub_exp_neg_pos ht
  positivity

theorem ouKernel1D_nonneg (v t x z : ℝ) : 0 ≤ ouKernel1D v t x z := by
  rw [ouKernel1D_def]
  positivity

/-- Symmetric form of the 1D Mehler kernel exponent. -/
theorem ouKernel1D_eq_symm_form {v t : ℝ} (hv : 0 < v) (ht : 0 < t) (x z : ℝ) :
    ouKernel1D v t x z =
      (Real.sqrt (1 - Real.exp (-t)))⁻¹ *
        Real.exp ((-Real.exp (-t) * (x ^ 2 + z ^ 2) +
          2 * Real.exp (-t / 2) * x * z) / (2 * v * (1 - Real.exp (-t)))) := by
  rw [ouKernel1D_def]
  congr 2
  set e := Real.exp (-t)
  set a := Real.exp (-t / 2)
  have hs : 1 - e ≠ 0 := (one_sub_exp_neg_pos ht).ne'
  have hv' : v ≠ 0 := hv.ne'
  have ha : a ^ 2 = e := exp_neg_half_sq t
  field_simp [hs, hv']
  linear_combination -(z ^ 2) * ha

/-- Symmetry of the 1D Mehler kernel: `ouKernel1D v t x z = ouKernel1D v t z x`. -/
theorem ouKernel1D_symm {v t : ℝ} (hv : 0 < v) (ht : 0 < t) (x z : ℝ) :
    ouKernel1D v t x z = ouKernel1D v t z x := by
  rw [ouKernel1D_eq_symm_form hv ht x z, ouKernel1D_eq_symm_form hv ht z x]
  congr 2; ring

/-- Completed-square representation showing `x ↦ ouKernel1D v t x z` decays like a Gaussian. -/
theorem ouKernel1D_eq_complete_sq {v t : ℝ} (hv : 0 < v) (ht : 0 < t) (x z : ℝ) :
    ouKernel1D v t x z =
      (Real.sqrt (1 - Real.exp (-t)))⁻¹ *
        Real.exp (-(Real.exp (-t) / (2 * v * (1 - Real.exp (-t)))) *
          (x - Real.exp (t / 2) * z) ^ 2 + z ^ 2 / (2 * v)) := by
  rw [ouKernel1D_eq_symm_form hv ht x z]
  congr 2
  set e := Real.exp (-t)
  set a := Real.exp (-t / 2)
  set ap := Real.exp (t / 2)
  have hs : 1 - e ≠ 0 := (one_sub_exp_neg_pos ht).ne'
  have hv' : v ≠ 0 := hv.ne'
  have h1 : e * ap = a := by
    dsimp only [e, ap, a]; rw [← Real.exp_add]; congr 1; ring
  have h2 : e * ap ^ 2 = 1 := by
    rw [sq, ← mul_assoc, h1]; dsimp only [a, ap]
    rw [← Real.exp_add, show -t / 2 + t / 2 = 0 by ring, Real.exp_zero]
  field_simp [hs, hv']
  have hexp : ∀ u w : ℝ, -(e * (u - ap * w) ^ 2) + w ^ 2 * (1 - e) =
      -e * (u ^ 2 + w ^ 2) + 2 * (e * ap) * u * w + w ^ 2 * (1 - e * ap ^ 2) := fun u w ↦ by ring
  rw [h1, h2] at hexp
  have hclean : -(e * (x - ap * z) ^ 2) + z ^ 2 * (1 - e) =
      -e * (x ^ 2 + z ^ 2) + 2 * a * x * z := by linarith [hexp x z]
  linear_combination -hclean

/-- Global upper bound on `ouKernel1D v t x z` when `|z| ≤ B`. -/
theorem ouKernel1D_le_of_abs_le {v t x z B : ℝ} (hv : 0 < v) (ht : 0 < t) (hz : |z| ≤ B) :
    ouKernel1D v t x z ≤ (Real.sqrt (1 - Real.exp (-t)))⁻¹ * Real.exp (B ^ 2 / (2 * v)) := by
  rw [ouKernel1D_eq_complete_sq hv ht x z]
  have hs : 0 < 1 - Real.exp (-t) := one_sub_exp_neg_pos ht
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hq : 0 ≤ (Real.exp (-t) / (2 * v * (1 - Real.exp (-t)))) *
      (x - Real.exp (t / 2) * z) ^ 2 := by positivity
  have hz2 : z ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs z]; exact sq_le_sq' (by linarith [abs_nonneg z]) hz
  have hdiv : z ^ 2 / (2 * v) ≤ B ^ 2 / (2 * v) := by gcongr
  linarith

/-- Explicit positive Gaussian lower bound on `ouKernel1D v t x z` when `|z| ≤ B`. -/
theorem ouKernel1D_ge_of_abs_le {v t x z B : ℝ} (hv : 0 < v) (ht : 0 < t) (hz : |z| ≤ B) :
    (Real.sqrt (1 - Real.exp (-t)))⁻¹ *
      Real.exp (-(Real.exp (-t) * x ^ 2 + B ^ 2) / (v * (1 - Real.exp (-t)))) ≤
        ouKernel1D v t x z := by
  rw [ouKernel1D_eq_symm_form hv ht x z]
  have hs : 0 < 1 - Real.exp (-t) := one_sub_exp_neg_pos ht
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have ha : Real.exp (-t / 2) ^ 2 = Real.exp (-t) := exp_neg_half_sq t
  have he : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hz2 : z ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs z]; exact sq_le_sq' (by linarith [abs_nonneg z]) hz
  have hnum : -(2 * (Real.exp (-t) * x ^ 2 + B ^ 2)) ≤
      -Real.exp (-t) * (x ^ 2 + z ^ 2) + 2 * Real.exp (-t / 2) * x * z := by
    have hsq : 0 ≤ (Real.exp (-t / 2) * x + z) ^ 2 := sq_nonneg _
    have hB : 0 ≤ (1 - Real.exp (-t)) * z ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    nlinarith [ha, hz2, hsq, hB]
  rw [show -(Real.exp (-t) * x ^ 2 + B ^ 2) / (v * (1 - Real.exp (-t))) =
      -(2 * (Real.exp (-t) * x ^ 2 + B ^ 2)) / (2 * v * (1 - Real.exp (-t))) by
    field_simp [hv.ne', hs.ne']]
  exact div_le_div_of_nonneg_right hnum (by positivity)

/-- `ouKernel1D` times the stationary Gaussian density gives the OU transition Gaussian density. -/
theorem ouKernel1D_mul_gaussianPDFReal {v t : ℝ} (hv : 0 < v) (ht : 0 < t) (x z : ℝ) :
    ouKernel1D v t x z * gaussianPDFReal 0 (Real.toNNReal v) x =
      gaussianPDFReal (Real.exp (-t / 2) * z)
        (Real.toNNReal (v * (1 - Real.exp (-t)))) x := by
  have hs : 0 < 1 - Real.exp (-t) := one_sub_exp_neg_pos ht
  rw [ouKernel1D_def, gaussianPDFReal_def, gaussianPDFReal_def]
  simp only [sub_zero, Real.coe_toNNReal _ hv.le, Real.coe_toNNReal _ (mul_pos hv hs).le]
  set E1 := -(x - Real.exp (-t / 2) * z) ^ 2 / (2 * v * (1 - Real.exp (-t))) + x ^ 2 / (2 * v)
  set E2 := -x ^ 2 / (2 * v)
  calc (Real.sqrt (1 - Real.exp (-t)))⁻¹ * Real.exp E1 *
        ((Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp E2)
      = ((Real.sqrt (1 - Real.exp (-t)))⁻¹ * (Real.sqrt (2 * Real.pi * v))⁻¹) *
          (Real.exp E1 * Real.exp E2) := by ring
    _ = (Real.sqrt (2 * Real.pi * (v * (1 - Real.exp (-t)))))⁻¹ * Real.exp (E1 + E2) := by
          rw [← mul_inv, ← Real.sqrt_mul hs.le, ← Real.exp_add]
          congr 1; congr 1; congr 1; ring
    _ = _ := by
          congr 2; dsimp only [E1, E2]; ring

/-- Helper Gaussian integral `∫ y, exp (-b * y^2 + c * y + d)`. -/
private theorem integral_exp_quad {b : ℝ} (hb : 0 < b) (c d : ℝ) :
    ∫ y : ℝ, Real.exp (-b * y ^ 2 + c * y + d) =
      Real.exp (d + c ^ 2 / (4 * b)) * Real.sqrt (Real.pi / b) := by
  have h1 : (fun y : ℝ ↦ Real.exp (-b * y ^ 2 + c * y + d)) =
      fun y ↦ Real.exp (d + c ^ 2 / (4 * b)) * Real.exp (-b * (y - c / (2 * b)) ^ 2) := by
    funext y
    rw [← Real.exp_add]
    congr 1
    field_simp [hb.ne']
    ring
  rw [h1, integral_const_mul, integral_sub_right_eq_self (fun y ↦ Real.exp (-b * y ^ 2)),
    integral_gaussian]

/-- Exact 1D Mehler semigroup identity for `ouKernel1D`. -/
theorem integral_ouKernel1D_mehler {v t s : ℝ} (hv : 0 < v) (ht : 0 < t) (hs : 0 < s)
    (x z : ℝ) :
    ∫ y, ouKernel1D v t (Real.exp (-s / 2) * x + Real.sqrt (1 - Real.exp (-s)) * y) z
        ∂(gaussianReal 0 (Real.toNNReal v)) =
      ouKernel1D v (t + s) x z := by
  have hst : 0 < 1 - Real.exp (-t) := one_sub_exp_neg_pos ht
  have hss : 0 < 1 - Real.exp (-s) := one_sub_exp_neg_pos hs
  have hsts : 0 < 1 - Real.exp (-(t + s)) := one_sub_exp_neg_pos (add_pos ht hs)
  have hvv : Real.toNNReal v ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero]; linarith
  rw [integral_gaussianReal_eq_integral_smul hvv]
  simp_rw [smul_eq_mul, gaussianPDFReal_def, Real.coe_toNNReal _ hv.le, sub_zero]
  set et := Real.exp (-t)
  set es := Real.exp (-s)
  set at_ := Real.exp (-t / 2)
  set as_ := Real.exp (-s / 2)
  set rs := Real.sqrt (1 - es)
  have hat : at_ ^ 2 = et := exp_neg_half_sq t
  have has : as_ ^ 2 = es := exp_neg_half_sq s
  have hrs : rs ^ 2 = 1 - es := Real.sq_sqrt hss.le
  have hets : Real.exp (-(t + s)) = et * es := by rw [neg_add, Real.exp_add]
  have hats : Real.exp (-(t + s) / 2) = at_ * as_ := by
    rw [show -(t + s) / 2 = -t / 2 + -s / 2 by ring, Real.exp_add]
  have hdenom : 1 - et * es = 1 - Real.exp (-(t + s)) := by rw [hets]
  have hb_pos : 0 < (1 - et * es) / (2 * v * (1 - et)) := by
    rw [hdenom]; exact div_pos hsts (by positivity)
  set b := (1 - et * es) / (2 * v * (1 - et))
  set c := at_ * rs * (z - at_ * as_ * x) / (v * (1 - et))
  set d := (-et * (es * x ^ 2 + z ^ 2) + 2 * at_ * as_ * x * z) / (2 * v * (1 - et))
  have hrew : (fun y : ℝ ↦ ((Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-y ^ 2 / (2 * v))) *
      ouKernel1D v t (as_ * x + rs * y) z) =
      fun y ↦ ((Real.sqrt (2 * Real.pi * v))⁻¹ * (Real.sqrt (1 - et))⁻¹) *
        Real.exp (-b * y ^ 2 + c * y + d) := by
    funext y
    rw [ouKernel1D_eq_symm_form hv ht (as_ * x + rs * y) z]
    set Eu := (-et * ((as_ * x + rs * y) ^ 2 + z ^ 2) +
      2 * at_ * (as_ * x + rs * y) * z) / (2 * v * (1 - et))
    have hmul : (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-y ^ 2 / (2 * v)) *
        ((Real.sqrt (1 - et))⁻¹ * Real.exp Eu) =
        ((Real.sqrt (2 * Real.pi * v))⁻¹ * (Real.sqrt (1 - et))⁻¹) *
          Real.exp (-y ^ 2 / (2 * v) + Eu) := by
      rw [Real.exp_add]; ring
    rw [hmul]
    congr 2
    dsimp only [Eu, b, c, d]
    field_simp [hv.ne', hst.ne']
    linear_combination (-et * y ^ 2) * hrs + (-et * x ^ 2) * has + (2 * as_ * rs * x * y) * hat
  rw [hrew, integral_const_mul, integral_exp_quad hb_pos c d]
  rw [ouKernel1D_eq_symm_form hv (add_pos ht hs) x z]
  have hcoeff : ((Real.sqrt (2 * Real.pi * v))⁻¹ * (Real.sqrt (1 - et))⁻¹) *
      Real.sqrt (Real.pi / b) = (Real.sqrt (1 - Real.exp (-(t + s))))⁻¹ := by
    have h1 : Real.pi / b = (2 * Real.pi * v * (1 - et)) / (1 - Real.exp (-(t + s))) := by
      rw [← hdenom]; dsimp only [b]; field_simp [hv.ne', hst.ne', (hdenom ▸ hsts).ne']
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity) (1 - et)]
    have hsq1 : Real.sqrt (2 * Real.pi * v) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hsq2 : Real.sqrt (1 - et) ≠ 0 := (Real.sqrt_pos.mpr hst).ne'
    field_simp [hsq1, hsq2]
  rw [show ((Real.sqrt (2 * Real.pi * v))⁻¹ * (Real.sqrt (1 - et))⁻¹) *
      (Real.exp (d + c ^ 2 / (4 * b)) * Real.sqrt (Real.pi / b)) =
      (((Real.sqrt (2 * Real.pi * v))⁻¹ * (Real.sqrt (1 - et))⁻¹) * Real.sqrt (Real.pi / b)) *
        Real.exp (d + c ^ 2 / (4 * b)) by ring, hcoeff]
  congr 2
  dsimp only [b, c, d]
  have h1ts : 1 - et * es ≠ 0 := hdenom ▸ hsts.ne'
  rw [hets, hats]
  field_simp [hv.ne', hst.ne', h1ts]
  rw [← hat, ← has, show rs ^ 2 = 1 - as_ ^ 2 by rw [hrs, has]]
  ring

/-- Spatial first derivative of `ouKernel1D v t · z`. -/
def ouKernel1DDerivX (v t x z : ℝ) : ℝ :=
  ouKernel1D v t x z *
    ((Real.exp (-t / 2) * z - Real.exp (-t) * x) / (v * (1 - Real.exp (-t))))

/-- Definitional expansion of `ProbabilityTheory.ouKernel1DDerivX`. -/
theorem ouKernel1DDerivX_def (v t x z : ℝ) :
    ouKernel1DDerivX v t x z =
      ouKernel1D v t x z *
        ((Real.exp (-t / 2) * z - Real.exp (-t) * x) / (v * (1 - Real.exp (-t)))) := (rfl)

/-- Spatial second derivative of `ouKernel1D v t · z`. -/
def ouKernel1DDerivXX (v t x z : ℝ) : ℝ :=
  ouKernel1D v t x z *
    (((Real.exp (-t / 2) * z - Real.exp (-t) * x) / (v * (1 - Real.exp (-t)))) ^ 2 -
      Real.exp (-t) / (v * (1 - Real.exp (-t))))

/-- Definitional expansion of `ProbabilityTheory.ouKernel1DDerivXX`. -/
theorem ouKernel1DDerivXX_def (v t x z : ℝ) :
    ouKernel1DDerivXX v t x z =
      ouKernel1D v t x z *
        (((Real.exp (-t / 2) * z - Real.exp (-t) * x) / (v * (1 - Real.exp (-t)))) ^ 2 -
          Real.exp (-t) / (v * (1 - Real.exp (-t)))) := (rfl)

/-- Exact first spatial derivative of `ouKernel1D`. -/
theorem hasDerivAt_ouKernel1D_x {v t : ℝ} (hv : 0 < v) (ht : 0 < t) (x z : ℝ) :
    HasDerivAt (fun u ↦ ouKernel1D v t u z) (ouKernel1DDerivX v t x z) x := by
  have hs : 0 < 1 - Real.exp (-t) := one_sub_exp_neg_pos ht
  have heq : (fun u ↦ ouKernel1D v t u z) =
      fun u ↦ (Real.sqrt (1 - Real.exp (-t)))⁻¹ *
        Real.exp ((-Real.exp (-t) * (u ^ 2 + z ^ 2) +
          2 * Real.exp (-t / 2) * u * z) / (2 * v * (1 - Real.exp (-t)))) :=
    funext fun u ↦ ouKernel1D_eq_symm_form hv ht u z
  rw [heq]
  have hpow : HasDerivAt (fun u : ℝ ↦
      (-Real.exp (-t) * (u ^ 2 + z ^ 2) + 2 * Real.exp (-t / 2) * u * z) /
        (2 * v * (1 - Real.exp (-t))))
      ((Real.exp (-t / 2) * z - Real.exp (-t) * x) / (v * (1 - Real.exp (-t)))) x := by
    have h1 : HasDerivAt (fun u : ℝ ↦
        -Real.exp (-t) * (u ^ 2 + z ^ 2) + 2 * Real.exp (-t / 2) * u * z)
        (-Real.exp (-t) * (2 * x) + 2 * Real.exp (-t / 2) * z) x := by
      have hu2 : HasDerivAt (fun u : ℝ ↦ u ^ 2 + z ^ 2) (2 * x) x := by
        simpa using ((hasDerivAt_pow 2 x).add_const (z ^ 2))
      have hu1 : HasDerivAt (fun u : ℝ ↦ 2 * Real.exp (-t / 2) * u * z)
          (2 * Real.exp (-t / 2) * z) x := by
        have := ((hasDerivAt_id x).const_mul (2 * Real.exp (-t / 2))).mul_const z
        simpa [mul_comm, mul_left_comm, mul_assoc] using this
      exact (hu2.const_mul (-Real.exp (-t))).add hu1
    convert h1.div_const (2 * v * (1 - Real.exp (-t))) using 1
    field_simp [hv.ne', hs.ne']; ring
  convert (hpow.exp.const_mul (Real.sqrt (1 - Real.exp (-t)))⁻¹) using 1
  rw [ouKernel1DDerivX_def, ouKernel1D_eq_symm_form hv ht x z]
  ring

/-- Exact second spatial derivative of `ouKernel1D`. -/
theorem hasDerivAt_ouKernel1DDerivX_x {v t : ℝ} (hv : 0 < v) (ht : 0 < t) (x z : ℝ) :
    HasDerivAt (fun u ↦ ouKernel1DDerivX v t u z) (ouKernel1DDerivXX v t x z) x := by
  have hs : 0 < 1 - Real.exp (-t) := one_sub_exp_neg_pos ht
  have h1 := hasDerivAt_ouKernel1D_x hv ht x z
  have h2 : HasDerivAt (fun u : ℝ ↦
      (Real.exp (-t / 2) * z - Real.exp (-t) * u) / (v * (1 - Real.exp (-t))))
      (-Real.exp (-t) / (v * (1 - Real.exp (-t)))) x := by
    have ha : HasDerivAt (fun u : ℝ ↦ Real.exp (-t / 2) * z - Real.exp (-t) * u)
        (-Real.exp (-t)) x := by
      simpa using ((hasDerivAt_id x).const_mul (Real.exp (-t))).const_sub (Real.exp (-t / 2) * z)
    exact ha.div_const (v * (1 - Real.exp (-t)))
  have hm := h1.mul h2
  have hfun : (fun u ↦ ouKernel1DDerivX v t u z) =
      (fun u ↦ ouKernel1D v t u z) *
        fun u ↦ (Real.exp (-t / 2) * z - Real.exp (-t) * u) / (v * (1 - Real.exp (-t))) := by
    funext u; exact ouKernel1DDerivX_def v t u z
  rw [hfun]
  convert hm using 1
  rw [ouKernel1DDerivXX_def, ouKernel1DDerivX_def]
  ring

/-- Exact temporal derivative of `ouKernel1D` satisfying the 1D OU heat equation
`∂_t k = (v / 2) ∂_x^2 k - (x / 2) ∂_x k`. -/
theorem hasDerivAt_ouKernel1D_t {v t : ℝ} (hv : 0 < v) (ht : 0 < t) (x z : ℝ) :
    HasDerivAt (fun τ ↦ ouKernel1D v τ x z)
      ((v / 2) * ouKernel1DDerivXX v t x z - (x / 2) * ouKernel1DDerivX v t x z) t := by
  have hs : 0 < 1 - Real.exp (-t) := one_sub_exp_neg_pos ht
  have heq : (fun τ ↦ ouKernel1D v τ x z) =ᶠ[𝓝 t]
      fun τ ↦ (Real.sqrt (1 - Real.exp (-τ)))⁻¹ *
        Real.exp ((-Real.exp (-τ) * (x ^ 2 + z ^ 2) +
          2 * Real.exp (-τ / 2) * x * z) / (2 * v * (1 - Real.exp (-τ)))) := by
    filter_upwards [eventually_gt_nhds ht] with τ hτ
    exact ouKernel1D_eq_symm_form hv hτ x z
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have hd_e : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_neg t).exp
  have hd_a : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ / 2))
      (-(1 / 2) * Real.exp (-t / 2)) t := by
    have hlin : HasDerivAt (fun τ : ℝ ↦ -τ / 2) (-(1 / 2)) t := by
      simpa [div_eq_mul_inv] using (hasDerivAt_neg t).div_const 2
    simpa [mul_comm] using hlin.exp
  have hd_s : HasDerivAt (fun τ : ℝ ↦ 1 - Real.exp (-τ)) (Real.exp (-t)) t := by
    simpa using hd_e.const_sub 1
  have hd_sqrt : HasDerivAt (fun τ : ℝ ↦ (Real.sqrt (1 - Real.exp (-τ)))⁻¹)
      (-(Real.exp (-t) / (2 * (1 - Real.exp (-t)))) * (Real.sqrt (1 - Real.exp (-t)))⁻¹) t := by
    have hsq := hd_s.sqrt hs.ne'
    have hinv := hsq.inv (Real.sqrt_pos.mpr hs).ne'
    convert hinv using 1
    have hsq_pos : 0 < Real.sqrt (1 - Real.exp (-t)) := Real.sqrt_pos.mpr hs
    have hsq2 : Real.sqrt (1 - Real.exp (-t)) ^ 2 = 1 - Real.exp (-t) := Real.sq_sqrt hs.le
    field_simp [hsq_pos.ne', hs.ne']
    nlinarith [hsq2]
  have hd_num : HasDerivAt (fun τ : ℝ ↦
      -Real.exp (-τ) * (x ^ 2 + z ^ 2) + 2 * Real.exp (-τ / 2) * x * z)
      (Real.exp (-t) * (x ^ 2 + z ^ 2) - Real.exp (-t / 2) * x * z) t := by
    have h1 := (hd_e.neg).mul_const (x ^ 2 + z ^ 2)
    have h2 := ((hd_a.const_mul 2).mul_const x).mul_const z
    convert h1.add h2 using 1
    ring
  have hd_den : HasDerivAt (fun τ : ℝ ↦ 2 * v * (1 - Real.exp (-τ)))
      (2 * v * Real.exp (-t)) t := hd_s.const_mul (2 * v)
  have hd_quot := hd_num.div hd_den (by positivity)
  have hd_exp := hd_quot.exp
  have hprod := hd_sqrt.mul hd_exp
  refine hprod.congr_deriv ?_
  rw [ouKernel1DDerivXX_def, ouKernel1DDerivX_def, ouKernel1D_eq_symm_form hv ht x z]
  dsimp only [Pi.div_apply]
  set e := Real.exp (-t)
  set a := Real.exp (-t / 2)
  set s := 1 - e
  set E := Real.exp ((-e * (x ^ 2 + z ^ 2) + 2 * a * x * z) / (2 * v * s))
  have ha2 : a ^ 2 = e := exp_neg_half_sq t
  have hsq_pos : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  field_simp [hv.ne', hs.ne', hsq_pos]
  dsimp only [s]
  rw [← ha2]
  ring

/-- Exact 1D Gaussian KL divergence of `ouKernel1D v t · z` with respect to `N(0, v)`. -/
theorem integral_ouKernel1D_mul_log {v t : ℝ} (hv : 0 < v) (ht : 0 < t) (z : ℝ) :
    ∫ x, ouKernel1D v t x z * Real.log (ouKernel1D v t x z)
        ∂(gaussianReal 0 (Real.toNNReal v)) =
      -(1 / 2) * Real.log (1 - Real.exp (-t)) - Real.exp (-t) / 2 +
        Real.exp (-t) * z ^ 2 / (2 * v) := by
  have hs : 0 < 1 - Real.exp (-t) := one_sub_exp_neg_pos ht
  set vv := Real.toNNReal v
  set vs := Real.toNNReal (v * (1 - Real.exp (-t)))
  have hvv : vv ≠ 0 := by rw [ne_eq, Real.toNNReal_eq_zero]; linarith
  have hvs : vs ≠ 0 := by rw [ne_eq, Real.toNNReal_eq_zero]; linarith [mul_pos hv hs]
  set μz := Real.exp (-t / 2) * z
  have hlog : ∀ x : ℝ, Real.log (ouKernel1D v t x z) =
      -(1 / 2) * Real.log (1 - Real.exp (-t)) -
        (x - μz) ^ 2 / (2 * v * (1 - Real.exp (-t))) + x ^ 2 / (2 * v) := by
    intro x
    rw [ouKernel1D_def, Real.log_mul (inv_ne_zero (Real.sqrt_pos.mpr hs).ne')
      (Real.exp_pos _).ne', Real.log_inv, Real.log_sqrt hs.le, Real.log_exp]
    ring
  rw [integral_gaussianReal_eq_integral_smul hvv]
  have hrw : (fun x : ℝ ↦ gaussianPDFReal 0 vv x •
      (ouKernel1D v t x z * Real.log (ouKernel1D v t x z))) =
      fun x ↦ gaussianPDFReal μz vs x • Real.log (ouKernel1D v t x z) := by
    funext x
    simp only [smul_eq_mul]
    rw [← mul_assoc, mul_comm (gaussianPDFReal 0 vv x) (ouKernel1D v t x z),
      ouKernel1D_mul_gaussianPDFReal hv ht x z]
  rw [hrw, ← integral_gaussianReal_eq_integral_smul hvs]
  simp_rw [hlog]
  have hint_x : Integrable (fun x : ℝ ↦ x) (gaussianReal μz vs) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hint_x2 : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal μz vs) := by
    have h2 := memLp_id_gaussianReal (μ := μz) (v := vs) 2
    simpa [Real.norm_eq_abs, sq_abs] using h2.integrable_sq
  have hint_sub2 : Integrable (fun x : ℝ ↦ (x - μz) ^ 2) (gaussianReal μz vs) := by
    have : (fun x : ℝ ↦ (x - μz) ^ 2) = fun x ↦ x ^ 2 - 2 * μz * x + μz ^ 2 := by
      funext x; ring
    rw [this]
    exact (hint_x2.sub (hint_x.const_mul (2 * μz))).add (integrable_const _)
  have hint1 : Integrable (fun _ : ℝ ↦ -(1 / 2) * Real.log (1 - Real.exp (-t)))
      (gaussianReal μz vs) := integrable_const _
  have hint2 : Integrable (fun x : ℝ ↦ (x - μz) ^ 2 / (2 * v * (1 - Real.exp (-t))))
      (gaussianReal μz vs) := hint_sub2.div_const _
  have hint3 : Integrable (fun x : ℝ ↦ x ^ 2 / (2 * v))
      (gaussianReal μz vs) := hint_x2.div_const _
  have hint12 : Integrable (fun x : ℝ ↦ -(1 / 2) * Real.log (1 - Real.exp (-t)) -
      (x - μz) ^ 2 / (2 * v * (1 - Real.exp (-t)))) (gaussianReal μz vs) := hint1.sub hint2
  rw [integral_add hint12 hint3, integral_sub hint1 hint2,
    integral_const, probReal_univ, one_smul, integral_div, integral_div]
  have hmean : ∫ x, x ∂(gaussianReal μz vs) = μz := integral_id_gaussianReal
  have hsub : ∫ x, (x - μz) ^ 2 ∂(gaussianReal μz vs) = vs := by
    have hv_eq := variance_id_gaussianReal (μ := μz) (v := vs)
    rw [variance_eq_integral aemeasurable_id] at hv_eq
    simpa [hmean] using hv_eq
  have hsq : ∫ x, x ^ 2 ∂(gaussianReal μz vs) = vs + μz ^ 2 := by
    have hsub' := hsub
    have hexp : (fun x : ℝ ↦ (x - μz) ^ 2) = fun x ↦ (x ^ 2 - 2 * μz * x) + μz ^ 2 := by
      funext x; ring
    have h12 : Integrable (fun x : ℝ ↦ x ^ 2 - 2 * μz * x) (gaussianReal μz vs) :=
      hint_x2.sub (hint_x.const_mul (2 * μz))
    rw [hexp, integral_add h12 (integrable_const _), integral_sub hint_x2 (hint_x.const_mul _),
      integral_const_mul, hmean, integral_const, probReal_univ, one_smul] at hsub'
    linarith
  rw [hsub, hsq]
  simp only [vs, Real.coe_toNNReal _ (mul_pos hv hs).le]
  have ha2 : μz ^ 2 = Real.exp (-t) * z ^ 2 := by
    dsimp only [μz]; rw [mul_pow, exp_neg_half_sq]
  rw [ha2]
  field_simp [hv.ne', hs.ne']
  ring

/-! ## Section 2: 1D Ornstein-Uhlenbeck Flow Density -/

/-- The 1D OU flow density `q_t(x) = ∫ z, ouKernel1D v t x z ∂ν₀` relative to `N(0, v)`. -/
def ouDensity1D (v t : ℝ) (ν₀ : Measure ℝ) (x : ℝ) : ℝ :=
  ∫ z, ouKernel1D v t x z ∂ν₀

/-- Definitional expansion of `ProbabilityTheory.ouDensity1D`. -/
theorem ouDensity1D_def (v t : ℝ) (ν₀ : Measure ℝ) (x : ℝ) :
    ouDensity1D v t ν₀ x = ∫ z, ouKernel1D v t x z ∂ν₀ := (rfl)

theorem continuous_ouKernel1D_z {v t : ℝ} (x : ℝ) :
    Continuous (fun z : ℝ ↦ ouKernel1D v t x z) := by
  simp_rw [ouKernel1D_def]; fun_prop

theorem continuous_ouKernel1D_x {v t : ℝ} (z : ℝ) :
    Continuous (fun x : ℝ ↦ ouKernel1D v t x z) := by
  simp_rw [ouKernel1D_def]; fun_prop

theorem continuous_ouKernel1D_xz (v t : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ ouKernel1D v t p.1 p.2) := by
  simp_rw [ouKernel1D_def]; fun_prop

/-- For fixed `x`, `z ↦ ouKernel1D v t x z` is bounded above by `(√s)⁻¹ exp(x²/(2v))`. -/
theorem ouKernel1D_le_of_x {v t : ℝ} (hv : 0 < v) (ht : 0 < t) (x z : ℝ) :
    ouKernel1D v t x z ≤ (Real.sqrt (1 - Real.exp (-t)))⁻¹ * Real.exp (x ^ 2 / (2 * v)) := by
  rw [ouKernel1D_symm hv ht x z]
  exact (ouKernel1D_le_of_abs_le hv ht (le_refl |x|)).trans_eq (by rw [sq_abs])

@[simp]
theorem ouDensity1D_dirac (v t x z : ℝ) :
    ouDensity1D v t (Measure.dirac z) x = ouKernel1D v t x z := by
  rw [ouDensity1D_def, integral_dirac]

theorem integrable_ouKernel1D_z {v t : ℝ} (hv : 0 < v) (ht : 0 < t)
    (ν₀ : Measure ℝ) [IsFiniteMeasure ν₀] (x : ℝ) :
    Integrable (fun z ↦ ouKernel1D v t x z) ν₀ :=
  Integrable.of_bound (continuous_ouKernel1D_z x).aestronglyMeasurable
    ((Real.sqrt (1 - Real.exp (-t)))⁻¹ * Real.exp (x ^ 2 / (2 * v)))
    (ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg (ouKernel1D_nonneg _ _ _ _)]
      exact ouKernel1D_le_of_x hv ht x z)

theorem ouDensity1D_nonneg (v t : ℝ) (ν₀ : Measure ℝ) (x : ℝ) :
    0 ≤ ouDensity1D v t ν₀ x :=
  integral_nonneg fun z ↦ ouKernel1D_nonneg v t x z

/-- Global upper bound on `ouDensity1D v t ν₀ x` when `|z| ≤ B` a.e. under `ν₀`. -/
theorem ouDensity1D_le {v t B : ℝ} (hv : 0 < v) (ht : 0 < t) {ν₀ : Measure ℝ}
    [IsProbabilityMeasure ν₀] (hbd : ∀ᵐ z ∂ν₀, |z| ≤ B) (x : ℝ) :
    ouDensity1D v t ν₀ x ≤
      (Real.sqrt (1 - Real.exp (-t)))⁻¹ * Real.exp (B ^ 2 / (2 * v)) := by
  rw [ouDensity1D_def]
  calc ∫ z, ouKernel1D v t x z ∂ν₀
      ≤ ∫ _, (Real.sqrt (1 - Real.exp (-t)))⁻¹ * Real.exp (B ^ 2 / (2 * v)) ∂ν₀ := by
        refine integral_mono_ae (integrable_ouKernel1D_z hv ht ν₀ x) (integrable_const _) ?_
        filter_upwards [hbd] with z hz
        exact ouKernel1D_le_of_abs_le hv ht hz
    _ = (Real.sqrt (1 - Real.exp (-t)))⁻¹ * Real.exp (B ^ 2 / (2 * v)) := by
        simp

/-- Explicit positive Gaussian lower bound on `ouDensity1D v t ν₀ x`. -/
theorem ouDensity1D_ge {v t B : ℝ} (hv : 0 < v) (ht : 0 < t) {ν₀ : Measure ℝ}
    [IsProbabilityMeasure ν₀] (hbd : ∀ᵐ z ∂ν₀, |z| ≤ B) (x : ℝ) :
    (Real.sqrt (1 - Real.exp (-t)))⁻¹ *
      Real.exp (-(Real.exp (-t) * x ^ 2 + B ^ 2) / (v * (1 - Real.exp (-t)))) ≤
        ouDensity1D v t ν₀ x := by
  rw [ouDensity1D_def]
  calc (Real.sqrt (1 - Real.exp (-t)))⁻¹ *
          Real.exp (-(Real.exp (-t) * x ^ 2 + B ^ 2) / (v * (1 - Real.exp (-t))))
      = ∫ _, (Real.sqrt (1 - Real.exp (-t)))⁻¹ *
          Real.exp (-(Real.exp (-t) * x ^ 2 + B ^ 2) / (v * (1 - Real.exp (-t)))) ∂ν₀ := by
        simp
    _ ≤ ∫ z, ouKernel1D v t x z ∂ν₀ := by
        refine integral_mono_ae (integrable_const _) (integrable_ouKernel1D_z hv ht ν₀ x) ?_
        filter_upwards [hbd] with z hz
        exact ouKernel1D_ge_of_abs_le hv ht hz

theorem ouDensity1D_pos {v t B : ℝ} (hv : 0 < v) (ht : 0 < t) {ν₀ : Measure ℝ}
    [IsProbabilityMeasure ν₀] (hbd : ∀ᵐ z ∂ν₀, |z| ≤ B) (x : ℝ) :
    0 < ouDensity1D v t ν₀ x := by
  have hs : 0 < 1 - Real.exp (-t) := one_sub_exp_neg_pos ht
  exact lt_of_lt_of_le (by positivity) (ouDensity1D_ge hv ht hbd x)

/-- Quadratic growth bound on `|log (ouDensity1D v t ν₀ x)|`, monotonically decreasing in `t`. -/
theorem abs_log_ouDensity1D_le {v t B : ℝ} (hv : 0 < v) (ht : 0 < t) {ν₀ : Measure ℝ}
    [IsProbabilityMeasure ν₀] (hbd : ∀ᵐ z ∂ν₀, |z| ≤ B) (x : ℝ) :
    |Real.log (ouDensity1D v t ν₀ x)| ≤
      -(1 / 2) * Real.log (1 - Real.exp (-t)) + B ^ 2 / (2 * v) +
        (x ^ 2 + B ^ 2) / (v * (1 - Real.exp (-t))) := by
  have hs : 0 < 1 - Real.exp (-t) := one_sub_exp_neg_pos ht
  have hs1 : 1 - Real.exp (-t) ≤ 1 := by linarith [Real.exp_pos (-t)]
  have hlogs : Real.log (1 - Real.exp (-t)) ≤ 0 := Real.log_nonpos hs.le hs1
  have hpos := ouDensity1D_pos hv ht hbd x
  have hup : Real.log (ouDensity1D v t ν₀ x) ≤
      -(1 / 2) * Real.log (1 - Real.exp (-t)) + B ^ 2 / (2 * v) := by
    calc Real.log (ouDensity1D v t ν₀ x)
        ≤ Real.log ((Real.sqrt (1 - Real.exp (-t)))⁻¹ * Real.exp (B ^ 2 / (2 * v))) :=
          Real.log_le_log hpos (ouDensity1D_le hv ht hbd x)
      _ = -(1 / 2) * Real.log (1 - Real.exp (-t)) + B ^ 2 / (2 * v) := by
          rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_inv,
            Real.log_sqrt hs.le, Real.log_exp]; ring
  have hlo : -((x ^ 2 + B ^ 2) / (v * (1 - Real.exp (-t)))) ≤
      Real.log (ouDensity1D v t ν₀ x) := by
    have he1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h1 : Real.log ((Real.sqrt (1 - Real.exp (-t)))⁻¹ *
        Real.exp (-(Real.exp (-t) * x ^ 2 + B ^ 2) / (v * (1 - Real.exp (-t))))) ≤
        Real.log (ouDensity1D v t ν₀ x) :=
      Real.log_le_log (by positivity) (ouDensity1D_ge hv ht hbd x)
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_inv,
      Real.log_sqrt hs.le, Real.log_exp, neg_div] at h1
    have h2 : Real.exp (-t) * x ^ 2 + B ^ 2 ≤ x ^ 2 + B ^ 2 := by nlinarith [sq_nonneg x]
    have h3 : (Real.exp (-t) * x ^ 2 + B ^ 2) / (v * (1 - Real.exp (-t))) ≤
        (x ^ 2 + B ^ 2) / (v * (1 - Real.exp (-t))) := by gcongr
    linarith
  rw [abs_le]
  have hnn1 : 0 ≤ -(1 / 2) * Real.log (1 - Real.exp (-t)) + B ^ 2 / (2 * v) := by
    nlinarith [div_nonneg (sq_nonneg B) (show 0 ≤ 2 * v by linarith)]
  have hnn2 : 0 ≤ (x ^ 2 + B ^ 2) / (v * (1 - Real.exp (-t))) := by positivity
  constructor <;> linarith

/-- Radon-Nikodym density identity for the 1D OU convolution measure. -/
theorem ouConvMeasure_eq_withDensity_ouDensity1D {v t : ℝ} (hv : 0 < v) (ht : 0 < t)
    (ν₀ : Measure ℝ) [IsProbabilityMeasure ν₀] :
    ouConvMeasure (Real.exp (-t / 2)) (Real.toNNReal (v * (1 - Real.exp (-t)))) ν₀ =
      (gaussianReal 0 (Real.toNNReal v)).withDensity
        (fun x ↦ ENNReal.ofReal (ouDensity1D v t ν₀ x)) := by
  have hs : 0 < 1 - Real.exp (-t) := one_sub_exp_neg_pos ht
  set vv := Real.toNNReal v
  set vs := Real.toNNReal (v * (1 - Real.exp (-t)))
  have hvv : vv ≠ 0 := by rw [ne_eq, Real.toNNReal_eq_zero]; linarith
  have hvs : vs ≠ 0 := by rw [ne_eq, Real.toNNReal_eq_zero]; linarith [mul_pos hv hs]
  have hmeas_q : Measurable (fun x : ℝ ↦ ouDensity1D v t ν₀ x) := by
    simp_rw [ouDensity1D_def]
    exact (continuous_ouKernel1D_xz v t).measurable.stronglyMeasurable
      |>.integral_prod_right.measurable
  ext E hE
  have hadd_m : Measurable (fun p : ℝ × ℝ ↦ Real.exp (-t / 2) * p.1 + p.2) := by fun_prop
  rw [ouConvMeasure_def, Measure.map_apply hadd_m hE,
    withDensity_apply _ hE, Measure.prod_apply (hadd_m hE)]
  rw [gaussianReal_of_var_ne_zero 0 hvv, setLIntegral_withDensity_eq_setLIntegral_mul _
    (measurable_gaussianPDF _ _)
    (show Measurable (fun x ↦ ENNReal.ofReal (ouDensity1D v t ν₀ x)) from
      ENNReal.continuous_ofReal.measurable.comp hmeas_q) hE]
  have hLHS : ∫⁻ z, gaussianReal 0 vs (Prod.mk z ⁻¹' ((fun p : ℝ × ℝ ↦
      Real.exp (-t / 2) * p.1 + p.2) ⁻¹' E)) ∂ν₀ =
      ∫⁻ z, ∫⁻ x in E,
        ENNReal.ofReal (ouKernel1D v t x z) * gaussianPDF 0 vv x ∂volume ∂ν₀ := by
    refine lintegral_congr fun z ↦ ?_
    have hpre : Prod.mk z ⁻¹' ((fun p : ℝ × ℝ ↦ Real.exp (-t / 2) * p.1 + p.2) ⁻¹' E) =
        (fun g : ℝ ↦ Real.exp (-t / 2) * z + g) ⁻¹' E := rfl
    rw [hpre, ← Measure.map_apply (by fun_prop : Measurable fun g : ℝ ↦
        Real.exp (-t / 2) * z + g) hE,
      gaussianReal_map_const_add, zero_add, gaussianReal_of_var_ne_zero _ hvs,
      withDensity_apply _ hE]
    refine setLIntegral_congr_fun hE fun x _ ↦ ?_
    rw [gaussianPDF_def, gaussianPDF_def, ← ENNReal.ofReal_mul (ouKernel1D_nonneg _ _ _ _),
      ouKernel1D_mul_gaussianPDFReal hv ht x z]
  rw [hLHS, lintegral_lintegral_swap (f := fun z x ↦
    ENNReal.ofReal (ouKernel1D v t x z) * gaussianPDF 0 vv x)]
  · refine setLIntegral_congr_fun hE fun x _ ↦ ?_
    have hm : Measurable (fun z ↦ ENNReal.ofReal (ouKernel1D v t x z)) :=
      (ENNReal.continuous_ofReal.comp (continuous_ouKernel1D_z x)).measurable
    rw [lintegral_mul_const _ hm]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_ouKernel1D_z hv ht ν₀ x)
      (ae_of_all _ fun z ↦ ouKernel1D_nonneg _ _ _ _), ← ouDensity1D_def]
    simp [Pi.mul_apply, mul_comm]
  · refine ((ENNReal.continuous_ofReal.measurable.comp
      ((continuous_ouKernel1D_xz v t).measurable.comp measurable_swap)).mul
      ((measurable_gaussianPDF 0 vv).comp measurable_snd)).aemeasurable

/-- `ouDensity1D v t ν₀` integrates to `1` under `gaussianReal 0 (Real.toNNReal v)`. -/
theorem integral_ouDensity1D_eq_one {v t : ℝ} (hv : 0 < v) (ht : 0 < t)
    (ν₀ : Measure ℝ) [IsProbabilityMeasure ν₀] :
    ∫ x, ouDensity1D v t ν₀ x ∂(gaussianReal 0 (Real.toNNReal v)) = 1 := by
  have hmeas : Measurable (fun x : ℝ ↦ ouDensity1D v t ν₀ x) := by
    simp_rw [ouDensity1D_def]
    exact (continuous_ouKernel1D_xz v t).measurable.stronglyMeasurable
      |>.integral_prod_right.measurable
  have hwd := congr_arg (fun m : Measure ℝ ↦ m Set.univ)
    (ouConvMeasure_eq_withDensity_ouDensity1D hv ht ν₀)
  have hadd_m : Measurable (fun p : ℝ × ℝ ↦ Real.exp (-t / 2) * p.1 + p.2) := by fun_prop
  have hprob : IsProbabilityMeasure
      (ouConvMeasure (Real.exp (-t / 2)) (Real.toNNReal (v * (1 - Real.exp (-t)))) ν₀) := by
    rw [ouConvMeasure_def]
    exact (Measure.isProbabilityMeasure_map_iff hadd_m.aemeasurable).mpr inferInstance
  rw [@measure_univ _ _ _ hprob, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at hwd
  have hlin : ∫⁻ x, ENNReal.ofReal (ouDensity1D v t ν₀ x)
      ∂(gaussianReal 0 (Real.toNNReal v)) = 1 := hwd.symm
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (ouDensity1D_nonneg _ _ _))
    hmeas.aestronglyMeasurable, hlin, ENNReal.toReal_one]

/-- First spatial derivative of `ouDensity1D v t ν₀`. -/
def ouDensity1DDerivX (v t : ℝ) (ν₀ : Measure ℝ) (x : ℝ) : ℝ :=
  ∫ z, ouKernel1DDerivX v t x z ∂ν₀

/-- Definitional expansion of `ProbabilityTheory.ouDensity1DDerivX`. -/
theorem ouDensity1DDerivX_def (v t : ℝ) (ν₀ : Measure ℝ) (x : ℝ) :
    ouDensity1DDerivX v t ν₀ x = ∫ z, ouKernel1DDerivX v t x z ∂ν₀ := (rfl)

/-- Second spatial derivative of `ouDensity1D v t ν₀`. -/
def ouDensity1DDerivXX (v t : ℝ) (ν₀ : Measure ℝ) (x : ℝ) : ℝ :=
  ∫ z, ouKernel1DDerivXX v t x z ∂ν₀

/-- Definitional expansion of `ProbabilityTheory.ouDensity1DDerivXX`. -/
theorem ouDensity1DDerivXX_def (v t : ℝ) (ν₀ : Measure ℝ) (x : ℝ) :
    ouDensity1DDerivXX v t ν₀ x = ∫ z, ouKernel1DDerivXX v t x z ∂ν₀ := (rfl)

theorem abs_ouKernel1DDerivX_le {v t x z B : ℝ} (hv : 0 < v) (ht : 0 < t) (hz : |z| ≤ B) :
    |ouKernel1DDerivX v t x z| ≤
      ouKernel1D v t x z * ((B + |x|) / (v * (1 - Real.exp (-t)))) := by
  have hs : 0 < 1 - Real.exp (-t) := one_sub_exp_neg_pos ht
  have ha : 0 < Real.exp (-t / 2) := Real.exp_pos _
  have ha1 : Real.exp (-t / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have he1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [ouKernel1DDerivX_def, abs_mul, abs_of_nonneg (ouKernel1D_nonneg _ _ _ _),
    abs_div, abs_of_pos (mul_pos hv hs)]
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (mul_pos hv hs).le)
    (ouKernel1D_nonneg _ _ _ _)
  calc |Real.exp (-t / 2) * z - Real.exp (-t) * x|
      ≤ |Real.exp (-t / 2) * z| + |Real.exp (-t) * x| := abs_sub _ _
    _ = Real.exp (-t / 2) * |z| + Real.exp (-t) * |x| := by
        rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos (Real.exp_pos _)]
    _ ≤ 1 * B + 1 * |x| := add_le_add
        (mul_le_mul ha1 hz (abs_nonneg _) zero_le_one)
        (mul_le_mul_of_nonneg_right he1 (abs_nonneg _))
    _ = B + |x| := by ring

theorem abs_ouKernel1DDerivXX_le {v t x z B : ℝ} (hv : 0 < v) (ht : 0 < t) (hz : |z| ≤ B) :
    |ouKernel1DDerivXX v t x z| ≤
      ouKernel1D v t x z *
        (((B + |x|) / (v * (1 - Real.exp (-t)))) ^ 2 + 1 / (v * (1 - Real.exp (-t)))) := by
  have hs : 0 < 1 - Real.exp (-t) := one_sub_exp_neg_pos ht
  have h1 : |Real.exp (-t / 2) * z - Real.exp (-t) * x| ≤ B + |x| := by
    have ha1 : Real.exp (-t / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have he1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    calc |Real.exp (-t / 2) * z - Real.exp (-t) * x|
        ≤ |Real.exp (-t / 2) * z| + |Real.exp (-t) * x| := abs_sub _ _
      _ = Real.exp (-t / 2) * |z| + Real.exp (-t) * |x| := by
          rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
      _ ≤ 1 * B + 1 * |x| := add_le_add
          (mul_le_mul ha1 hz (abs_nonneg _) zero_le_one)
          (mul_le_mul_of_nonneg_right he1 (abs_nonneg _))
      _ = B + |x| := by ring
  rw [ouKernel1DDerivXX_def, abs_mul, abs_of_nonneg (ouKernel1D_nonneg _ _ _ _)]
  refine mul_le_mul_of_nonneg_left ?_ (ouKernel1D_nonneg _ _ _ _)
  have hdiv : |(Real.exp (-t / 2) * z - Real.exp (-t) * x) / (v * (1 - Real.exp (-t)))| ≤
      (B + |x|) / (v * (1 - Real.exp (-t))) := by
    rw [abs_div, abs_of_pos (mul_pos hv hs)]
    exact div_le_div_of_nonneg_right h1 (mul_pos hv hs).le
  have hsq : ((Real.exp (-t / 2) * z - Real.exp (-t) * x) / (v * (1 - Real.exp (-t)))) ^ 2 ≤
      ((B + |x|) / (v * (1 - Real.exp (-t)))) ^ 2 := by
    rw [← sq_abs ((Real.exp (-t / 2) * z - Real.exp (-t) * x) / _)]
    exact sq_le_sq' (by linarith [abs_nonneg ((Real.exp (-t / 2) * z - Real.exp (-t) * x) /
      (v * (1 - Real.exp (-t))))]) hdiv
  have he1 : Real.exp (-t) / (v * (1 - Real.exp (-t))) ≤ 1 / (v * (1 - Real.exp (-t))) :=
    div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (by linarith)) (mul_pos hv hs).le
  calc |((Real.exp (-t / 2) * z - Real.exp (-t) * x) / (v * (1 - Real.exp (-t)))) ^ 2 -
          Real.exp (-t) / (v * (1 - Real.exp (-t)))|
      ≤ |((Real.exp (-t / 2) * z - Real.exp (-t) * x) / (v * (1 - Real.exp (-t)))) ^ 2| +
          |Real.exp (-t) / (v * (1 - Real.exp (-t)))| := abs_sub _ _
    _ = ((Real.exp (-t / 2) * z - Real.exp (-t) * x) / (v * (1 - Real.exp (-t)))) ^ 2 +
          Real.exp (-t) / (v * (1 - Real.exp (-t))) := by
        rw [abs_of_nonneg (sq_nonneg _), abs_of_pos (div_pos (Real.exp_pos _) (mul_pos hv hs))]
    _ ≤ ((B + |x|) / (v * (1 - Real.exp (-t)))) ^ 2 + 1 / (v * (1 - Real.exp (-t))) :=
        add_le_add hsq he1

/-- First spatial derivative of `ouDensity1D v t ν₀` under `|z| ≤ B` a.e. -/
theorem hasDerivAt_ouDensity1D_x {v t B : ℝ} (hv : 0 < v) (ht : 0 < t) {ν₀ : Measure ℝ}
    [IsProbabilityMeasure ν₀] (hbd : ∀ᵐ z ∂ν₀, |z| ≤ B) (x : ℝ) :
    HasDerivAt (ouDensity1D v t ν₀) (ouDensity1DDerivX v t ν₀ x) x := by
  have hs : 0 < 1 - Real.exp (-t) := one_sub_exp_neg_pos ht
  have hB : 0 ≤ B := by
    obtain ⟨z, hz⟩ := hbd.exists; exact (abs_nonneg z).trans hz
  let M : ℝ := ((Real.sqrt (1 - Real.exp (-t)))⁻¹ * Real.exp (B ^ 2 / (2 * v))) *
    ((B + (|x| + 1)) / (v * (1 - Real.exp (-t))))
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := ν₀) (F := fun u z ↦ ouKernel1D v t u z) (F' := fun u z ↦ ouKernel1DDerivX v t u z)
    (bound := fun _ ↦ M) (s := Metric.ball x 1) (Metric.ball_mem_nhds x zero_lt_one)
    (Eventually.of_forall fun u ↦ (continuous_ouKernel1D_z u).aestronglyMeasurable)
    (integrable_ouKernel1D_z hv ht ν₀ x)
    (by
      have hc : Continuous (fun z ↦ ouKernel1DDerivX v t x z) := by
        simp_rw [ouKernel1DDerivX_def, ouKernel1D_def]; fun_prop
      exact hc.aestronglyMeasurable)
    (by
      filter_upwards [hbd] with z hz u hu
      rw [Real.norm_eq_abs]
      have hu' : |u| ≤ |x| + 1 := by
        have := Metric.mem_ball.mp hu
        rw [Real.dist_eq] at this
        linarith [abs_sub_abs_le_abs_sub u x]
      calc |ouKernel1DDerivX v t u z|
          ≤ ouKernel1D v t u z * ((B + |u|) / (v * (1 - Real.exp (-t)))) :=
            abs_ouKernel1DDerivX_le hv ht hz
        _ ≤ ((Real.sqrt (1 - Real.exp (-t)))⁻¹ * Real.exp (B ^ 2 / (2 * v))) *
            ((B + (|x| + 1)) / (v * (1 - Real.exp (-t)))) := by
          gcongr
          exact ouKernel1D_le_of_abs_le hv ht hz)
    (integrable_const M)
    (ae_of_all _ fun z u _ ↦ hasDerivAt_ouKernel1D_x hv ht u z)
  exact hres.2

/-- Second spatial derivative of `ouDensity1D v t ν₀` under `|z| ≤ B` a.e. -/
theorem hasDerivAt_ouDensity1DDerivX_x {v t B : ℝ} (hv : 0 < v) (ht : 0 < t) {ν₀ : Measure ℝ}
    [IsProbabilityMeasure ν₀] (hbd : ∀ᵐ z ∂ν₀, |z| ≤ B) (x : ℝ) :
    HasDerivAt (ouDensity1DDerivX v t ν₀) (ouDensity1DDerivXX v t ν₀ x) x := by
  have hs : 0 < 1 - Real.exp (-t) := one_sub_exp_neg_pos ht
  have hB : 0 ≤ B := by obtain ⟨z, hz⟩ := hbd.exists; exact (abs_nonneg z).trans hz
  let K : ℝ := (Real.sqrt (1 - Real.exp (-t)))⁻¹ * Real.exp (B ^ 2 / (2 * v))
  let M : ℝ := K * (((B + (|x| + 1)) / (v * (1 - Real.exp (-t)))) ^ 2 +
    1 / (v * (1 - Real.exp (-t))))
  have hint_x : Integrable (fun z ↦ ouKernel1DDerivX v t x z) ν₀ := by
    refine Integrable.of_bound (by
      have hc : Continuous (fun z ↦ ouKernel1DDerivX v t x z) := by
        simp_rw [ouKernel1DDerivX_def, ouKernel1D_def]; fun_prop
      exact hc.aestronglyMeasurable) (K * ((B + |x|) / (v * (1 - Real.exp (-t))))) ?_
    filter_upwards [hbd] with z hz
    rw [Real.norm_eq_abs]
    exact (abs_ouKernel1DDerivX_le hv ht hz).trans
      (mul_le_mul_of_nonneg_right (ouKernel1D_le_of_abs_le hv ht hz) (by positivity))
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := ν₀) (F := fun u z ↦ ouKernel1DDerivX v t u z)
    (F' := fun u z ↦ ouKernel1DDerivXX v t u z)
    (bound := fun _ ↦ M) (s := Metric.ball x 1) (Metric.ball_mem_nhds x zero_lt_one)
    (Eventually.of_forall fun u ↦ by
      have hc : Continuous (fun z ↦ ouKernel1DDerivX v t u z) := by
        simp_rw [ouKernel1DDerivX_def, ouKernel1D_def]; fun_prop
      exact hc.aestronglyMeasurable)
    hint_x
    (by
      have hc : Continuous (fun z ↦ ouKernel1DDerivXX v t x z) := by
        simp_rw [ouKernel1DDerivXX_def, ouKernel1D_def]; fun_prop
      exact hc.aestronglyMeasurable)
    (by
      filter_upwards [hbd] with z hz u hu
      rw [Real.norm_eq_abs]
      have hu' : |u| ≤ |x| + 1 := by
        have := Metric.mem_ball.mp hu
        rw [Real.dist_eq] at this
        linarith [abs_sub_abs_le_abs_sub u x]
      calc |ouKernel1DDerivXX v t u z|
          ≤ ouKernel1D v t u z *
              (((B + |u|) / (v * (1 - Real.exp (-t)))) ^ 2 + 1 / (v * (1 - Real.exp (-t)))) :=
            abs_ouKernel1DDerivXX_le hv ht hz
        _ ≤ M := by
          dsimp only [M, K]
          refine mul_le_mul (ouKernel1D_le_of_abs_le hv ht hz) ?_ (by positivity) (by positivity)
          gcongr)
    (integrable_const M)
    (ae_of_all _ fun z u _ ↦ hasDerivAt_ouKernel1DDerivX_x hv ht u z)
  exact hres.2

/-- Exact 1D OU heat equation for `ouDensity1D`:
`∂_t q_t(x) = (v / 2) q_t''(x) - (x / 2) q_t'(x)`. -/
theorem hasDerivAt_ouDensity1D_t {v t B : ℝ} (hv : 0 < v) (ht : 0 < t) {ν₀ : Measure ℝ}
    [IsProbabilityMeasure ν₀] (hbd : ∀ᵐ z ∂ν₀, |z| ≤ B) (x : ℝ) :
    HasDerivAt (fun τ ↦ ouDensity1D v τ ν₀ x)
      ((v / 2) * ouDensity1DDerivXX v t ν₀ x - (x / 2) * ouDensity1DDerivX v t ν₀ x) t := by
  have hs_t : 0 < 1 - Real.exp (-t) := one_sub_exp_neg_pos ht
  have hB : 0 ≤ B := by obtain ⟨z, hz⟩ := hbd.exists; exact (abs_nonneg z).trans hz
  have ht2 : 0 < t / 2 := half_pos ht
  have hs_lo : 0 < 1 - Real.exp (-(t / 2)) := one_sub_exp_neg_pos ht2
  let K : ℝ := (Real.sqrt (1 - Real.exp (-(t / 2))))⁻¹ * Real.exp (B ^ 2 / (2 * v))
  have hK_nn : 0 ≤ K := by positivity
  let M : ℝ := (v / 2) * (K * (((B + |x|) / (v * (1 - Real.exp (-(t / 2))))) ^ 2 +
      1 / (v * (1 - Real.exp (-(t / 2)))))) +
    (|x| / 2) * (K * ((B + |x|) / (v * (1 - Real.exp (-(t / 2))))))
  let F' : ℝ → ℝ → ℝ := fun τ z ↦
    (v / 2) * ouKernel1DDerivXX v τ x z - (x / 2) * ouKernel1DDerivX v τ x z
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := ν₀) (F := fun τ z ↦ ouKernel1D v τ x z) (F' := F')
    (bound := fun _ ↦ M) (s := Set.Ioi (t / 2))
    (Ioi_mem_nhds (by linarith))
    (Eventually.of_forall fun τ ↦ (continuous_ouKernel1D_z x).aestronglyMeasurable)
    (integrable_ouKernel1D_z hv ht ν₀ x)
    (by
      have hc : Continuous (fun z ↦ F' t z) := by
        simp_rw [F', ouKernel1DDerivXX_def, ouKernel1DDerivX_def, ouKernel1D_def]; fun_prop
      exact hc.aestronglyMeasurable)
    (by
      filter_upwards [hbd] with z hz τ hτ
      have hτpos : 0 < τ := lt_trans ht2 hτ
      have hsτ : 0 < 1 - Real.exp (-τ) := one_sub_exp_neg_pos hτpos
      have hs_τ : 1 - Real.exp (-(t / 2)) ≤ 1 - Real.exp (-τ) := by
        have : Real.exp (-τ) ≤ Real.exp (-(t / 2)) := Real.exp_le_exp.mpr (by linarith [hτ.le])
        linarith
      have hK : ouKernel1D v τ x z ≤ K := by
        calc ouKernel1D v τ x z
            ≤ (Real.sqrt (1 - Real.exp (-τ)))⁻¹ * Real.exp (B ^ 2 / (2 * v)) :=
              ouKernel1D_le_of_abs_le hv hτpos hz
          _ ≤ K := by
            dsimp only [K]
            gcongr
      have hq : (B + |x|) / (v * (1 - Real.exp (-τ))) ≤
          (B + |x|) / (v * (1 - Real.exp (-(t / 2)))) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos hv hs_lo) (by gcongr)
      have h1 : |ouKernel1DDerivX v τ x z| ≤
          K * ((B + |x|) / (v * (1 - Real.exp (-(t / 2))))) := by
        calc |ouKernel1DDerivX v τ x z|
            ≤ ouKernel1D v τ x z * ((B + |x|) / (v * (1 - Real.exp (-τ)))) :=
              abs_ouKernel1DDerivX_le hv hτpos hz
          _ ≤ K * ((B + |x|) / (v * (1 - Real.exp (-(t / 2))))) :=
              mul_le_mul hK hq (div_nonneg (by positivity) (mul_pos hv hsτ).le) hK_nn
      have h2 : |ouKernel1DDerivXX v τ x z| ≤
          K * (((B + |x|) / (v * (1 - Real.exp (-(t / 2))))) ^ 2 +
            1 / (v * (1 - Real.exp (-(t / 2))))) := by
        calc |ouKernel1DDerivXX v τ x z|
            ≤ ouKernel1D v τ x z * (((B + |x|) / (v * (1 - Real.exp (-τ)))) ^ 2 +
                1 / (v * (1 - Real.exp (-τ)))) := abs_ouKernel1DDerivXX_le hv hτpos hz
          _ ≤ K * (((B + |x|) / (v * (1 - Real.exp (-(t / 2))))) ^ 2 +
                1 / (v * (1 - Real.exp (-(t / 2))))) := by
            refine mul_le_mul hK (add_le_add ?_ ?_)
              (add_nonneg (sq_nonneg _) (div_nonneg zero_le_one (mul_pos hv hsτ).le)) hK_nn
            · exact sq_le_sq' (by
                have hnn : 0 ≤ (B + |x|) / (v * (1 - Real.exp (-τ))) :=
                  div_nonneg (by positivity) (mul_pos hv hsτ).le
                linarith) hq
            · exact div_le_div_of_nonneg_left zero_le_one (mul_pos hv hs_lo) (by gcongr)
      rw [Real.norm_eq_abs]
      calc |F' τ z|
          ≤ |(v / 2) * ouKernel1DDerivXX v τ x z| + |(x / 2) * ouKernel1DDerivX v τ x z| :=
            abs_sub _ _
        _ = (v / 2) * |ouKernel1DDerivXX v τ x z| + (|x| / 2) * |ouKernel1DDerivX v τ x z| := by
            rw [abs_mul, abs_mul, abs_of_pos (half_pos hv), abs_div,
              abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
        _ ≤ M := add_le_add (mul_le_mul_of_nonneg_left h2 (by positivity))
            (mul_le_mul_of_nonneg_left h1 (by positivity)))
    (integrable_const M)
    (ae_of_all _ fun z τ hτ ↦ hasDerivAt_ouKernel1D_t hv (lt_trans ht2 hτ) x z)
  have hint_x : Integrable (fun z ↦ ouKernel1DDerivX v t x z) ν₀ := by
    let C := (Real.sqrt (1 - Real.exp (-t)))⁻¹ * Real.exp (B ^ 2 / (2 * v)) *
      ((B + |x|) / (v * (1 - Real.exp (-t))))
    refine Integrable.of_bound (by
      have hc : Continuous (fun z ↦ ouKernel1DDerivX v t x z) := by
        simp_rw [ouKernel1DDerivX_def, ouKernel1D_def]; fun_prop
      exact hc.aestronglyMeasurable) C ?_
    filter_upwards [hbd] with z hz
    rw [Real.norm_eq_abs]
    exact (abs_ouKernel1DDerivX_le hv ht hz).trans
      (mul_le_mul_of_nonneg_right (ouKernel1D_le_of_abs_le hv ht hz)
        (div_nonneg (by positivity) (mul_pos hv hs_t).le))
  have hint_xx : Integrable (fun z ↦ ouKernel1DDerivXX v t x z) ν₀ := by
    let C := (Real.sqrt (1 - Real.exp (-t)))⁻¹ * Real.exp (B ^ 2 / (2 * v)) *
      (((B + |x|) / (v * (1 - Real.exp (-t)))) ^ 2 + 1 / (v * (1 - Real.exp (-t))))
    refine Integrable.of_bound (by
      have hc : Continuous (fun z ↦ ouKernel1DDerivXX v t x z) := by
        simp_rw [ouKernel1DDerivXX_def, ouKernel1D_def]; fun_prop
      exact hc.aestronglyMeasurable) C ?_
    filter_upwards [hbd] with z hz
    rw [Real.norm_eq_abs]
    exact (abs_ouKernel1DDerivXX_le hv ht hz).trans
      (mul_le_mul_of_nonneg_right (ouKernel1D_le_of_abs_le hv ht hz)
        (add_nonneg (sq_nonneg _) (div_nonneg zero_le_one (mul_pos hv hs_t).le)))
  refine hres.2.congr_deriv ?_
  dsimp only [F']
  rw [integral_sub (hint_xx.const_mul _) (hint_x.const_mul _),
    integral_const_mul, integral_const_mul, ← ouDensity1DDerivXX_def, ← ouDensity1DDerivX_def]

/-- Linear growth bound on `|q_t'(x)| / q_t(x)`. -/
theorem abs_ouDensity1DDerivX_le {v t B : ℝ} (hv : 0 < v) (ht : 0 < t) {ν₀ : Measure ℝ}
    [IsProbabilityMeasure ν₀] (hbd : ∀ᵐ z ∂ν₀, |z| ≤ B) (x : ℝ) :
    |ouDensity1DDerivX v t ν₀ x| ≤
      ouDensity1D v t ν₀ x * ((B + |x|) / (v * (1 - Real.exp (-t)))) := by
  have hs : 0 < 1 - Real.exp (-t) := one_sub_exp_neg_pos ht
  have hB : 0 ≤ B := by obtain ⟨z, hz⟩ := hbd.exists; exact (abs_nonneg z).trans hz
  have hint : Integrable (fun z ↦ ouKernel1DDerivX v t x z) ν₀ := by
    let C := (Real.sqrt (1 - Real.exp (-t)))⁻¹ * Real.exp (B ^ 2 / (2 * v)) *
      ((B + |x|) / (v * (1 - Real.exp (-t))))
    refine Integrable.of_bound (by
      have hc : Continuous (fun z ↦ ouKernel1DDerivX v t x z) := by
        simp_rw [ouKernel1DDerivX_def, ouKernel1D_def]; fun_prop
      exact hc.aestronglyMeasurable) C ?_
    filter_upwards [hbd] with z hz
    rw [Real.norm_eq_abs]
    exact (abs_ouKernel1DDerivX_le hv ht hz).trans
      (mul_le_mul_of_nonneg_right (ouKernel1D_le_of_abs_le hv ht hz)
        (div_nonneg (by positivity) (mul_pos hv hs).le))
  rw [ouDensity1DDerivX_def, ouDensity1D_def, ← integral_mul_const]
  calc |∫ z, ouKernel1DDerivX v t x z ∂ν₀|
      ≤ ∫ z, |ouKernel1DDerivX v t x z| ∂ν₀ := by
        simpa [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun z ↦ ouKernel1DDerivX v t x z)
    _ ≤ ∫ z, ouKernel1D v t x z * ((B + |x|) / (v * (1 - Real.exp (-t)))) ∂ν₀ := by
        refine integral_mono_ae hint.abs ((integrable_ouKernel1D_z hv ht ν₀ x).mul_const _) ?_
        filter_upwards [hbd] with z hz
        exact abs_ouKernel1DDerivX_le hv ht hz

/-- Quadratic growth bound on `|q_t''(x)| / q_t(x)`. -/
theorem abs_ouDensity1DDerivXX_le {v t B : ℝ} (hv : 0 < v) (ht : 0 < t) {ν₀ : Measure ℝ}
    [IsProbabilityMeasure ν₀] (hbd : ∀ᵐ z ∂ν₀, |z| ≤ B) (x : ℝ) :
    |ouDensity1DDerivXX v t ν₀ x| ≤
      ouDensity1D v t ν₀ x *
        (((B + |x|) / (v * (1 - Real.exp (-t)))) ^ 2 + 1 / (v * (1 - Real.exp (-t)))) := by
  have hs : 0 < 1 - Real.exp (-t) := one_sub_exp_neg_pos ht
  have hint : Integrable (fun z ↦ ouKernel1DDerivXX v t x z) ν₀ := by
    let C := (Real.sqrt (1 - Real.exp (-t)))⁻¹ * Real.exp (B ^ 2 / (2 * v)) *
      (((B + |x|) / (v * (1 - Real.exp (-t)))) ^ 2 + 1 / (v * (1 - Real.exp (-t))))
    refine Integrable.of_bound (by
      have hc : Continuous (fun z ↦ ouKernel1DDerivXX v t x z) := by
        simp_rw [ouKernel1DDerivXX_def, ouKernel1D_def]; fun_prop
      exact hc.aestronglyMeasurable) C ?_
    filter_upwards [hbd] with z hz
    rw [Real.norm_eq_abs]
    exact (abs_ouKernel1DDerivXX_le hv ht hz).trans
      (mul_le_mul_of_nonneg_right (ouKernel1D_le_of_abs_le hv ht hz)
        (add_nonneg (sq_nonneg _) (div_nonneg zero_le_one (mul_pos hv hs).le)))
  rw [ouDensity1DDerivXX_def, ouDensity1D_def, ← integral_mul_const]
  calc |∫ z, ouKernel1DDerivXX v t x z ∂ν₀|
      ≤ ∫ z, |ouKernel1DDerivXX v t x z| ∂ν₀ := by
        simpa [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun z ↦ ouKernel1DDerivXX v t x z)
    _ ≤ ∫ z, ouKernel1D v t x z * (((B + |x|) / (v * (1 - Real.exp (-t)))) ^ 2 +
          1 / (v * (1 - Real.exp (-t)))) ∂ν₀ := by
        refine integral_mono_ae hint.abs ((integrable_ouKernel1D_z hv ht ν₀ x).mul_const _) ?_
        filter_upwards [hbd] with z hz
        exact abs_ouKernel1DDerivXX_le hv ht hz

/-- `ouDensity1D v t ν₀` is `C¹` in `x`. -/
theorem contDiff_ouDensity1D {v t B : ℝ} (hv : 0 < v) (ht : 0 < t)
    {ν₀ : Measure ℝ} [IsProbabilityMeasure ν₀] (hbd : ∀ᵐ z ∂ν₀, |z| ≤ B) :
    ContDiff ℝ 1 (ouDensity1D v t ν₀) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_ouDensity1D_x hv ht hbd x).differentiableAt, ?_⟩
  have heq : deriv (ouDensity1D v t ν₀) = ouDensity1DDerivX v t ν₀ :=
    funext fun x ↦ (hasDerivAt_ouDensity1D_x hv ht hbd x).deriv
  rw [heq]
  exact Differentiable.continuous
    (fun x ↦ (hasDerivAt_ouDensity1DDerivX_x hv ht hbd x).differentiableAt)

/-- Exact 1D Mehler semigroup identity for `ouDensity1D`. -/
theorem integral_ouDensity1D_mehler {v t s B : ℝ} (hv : 0 < v) (ht : 0 < t) (hs : 0 < s)
    {ν₀ : Measure ℝ} [IsProbabilityMeasure ν₀] (hbd : ∀ᵐ z ∂ν₀, |z| ≤ B)
    (x : ℝ) :
    ∫ y, ouDensity1D v t ν₀ (Real.exp (-s / 2) * x + Real.sqrt (1 - Real.exp (-s)) * y)
        ∂(gaussianReal 0 (Real.toNNReal v)) =
      ouDensity1D v (t + s) ν₀ x := by
  simp_rw [ouDensity1D_def]
  have hst : 0 < 1 - Real.exp (-t) := one_sub_exp_neg_pos ht
  set M := (Real.sqrt (1 - Real.exp (-t)))⁻¹ * Real.exp (B ^ 2 / (2 * v))
  have hint : Integrable (fun p : ℝ × ℝ ↦
      ouKernel1D v t (Real.exp (-s / 2) * x + Real.sqrt (1 - Real.exp (-s)) * p.1) p.2)
      ((gaussianReal 0 (Real.toNNReal v)).prod ν₀) := by
    refine Integrable.of_bound ?_ M ?_
    · have hc : Continuous (fun p : ℝ × ℝ ↦
          ouKernel1D v t (Real.exp (-s / 2) * x + Real.sqrt (1 - Real.exp (-s)) * p.1) p.2) := by
        exact (continuous_ouKernel1D_xz v t).comp
          ((continuous_const.add (continuous_const.mul continuous_fst)).prodMk continuous_snd)
      exact hc.aestronglyMeasurable
    · have hbd' : ∀ᵐ p : ℝ × ℝ ∂((gaussianReal 0 (Real.toNNReal v)).prod ν₀),
          |p.2| ≤ B := Measure.quasiMeasurePreserving_snd.ae hbd
      filter_upwards [hbd'] with p hp
      rw [Real.norm_of_nonneg (ouKernel1D_nonneg _ _ _ _)]
      exact ouKernel1D_le_of_abs_le hv ht hp
  rw [integral_integral_swap hint]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  exact integral_ouKernel1D_mehler hv ht hs x z

/-- 1D KL entropy upper bound via Jensen's inequality on `u ↦ u * log u`. -/
theorem integral_ouDensity1D_mul_log_le {v t B : ℝ} (hv : 0 < v) (ht : 0 < t)
    {ν₀ : Measure ℝ} [IsProbabilityMeasure ν₀] (hbd : ∀ᵐ z ∂ν₀, |z| ≤ B) :
    ∫ x, ouDensity1D v t ν₀ x * Real.log (ouDensity1D v t ν₀ x)
        ∂(gaussianReal 0 (Real.toNNReal v)) ≤
      -(1 / 2) * Real.log (1 - Real.exp (-t)) + B ^ 2 / (2 * v) := by
  have hs : 0 < 1 - Real.exp (-t) := one_sub_exp_neg_pos ht
  set γ := gaussianReal 0 (Real.toNNReal v)
  have hB : 0 ≤ B := by obtain ⟨z, hz⟩ := hbd.exists; exact (abs_nonneg z).trans hz
  set M := (Real.sqrt (1 - Real.exp (-t)))⁻¹ * Real.exp (B ^ 2 / (2 * v))
  have hC_pos : 0 ≤ -(1 / 2) * Real.log (1 - Real.exp (-t)) + B ^ 2 / (2 * v) := by
    have : Real.log (1 - Real.exp (-t)) ≤ 0 :=
      Real.log_nonpos hs.le (by linarith [Real.exp_pos (-t)])
    nlinarith [div_nonneg (sq_nonneg B) (show 0 ≤ 2 * v by linarith)]
  have hint_x2 : Integrable (fun x : ℝ ↦ x ^ 2) γ := by
    simpa [Real.norm_eq_abs, sq_abs] using (memLp_id_gaussianReal (μ := 0)
      (v := Real.toNNReal v) 2).integrable_sq
  have hmul_log_bd : ∀ x z : ℝ, |z| ≤ B →
      |ouKernel1D v t x z * Real.log (ouKernel1D v t x z)| ≤
        M * (-(1 / 2) * Real.log (1 - Real.exp (-t)) + B ^ 2 / (2 * v) +
          (x ^ 2 + B ^ 2) / (v * (1 - Real.exp (-t)))) := by
    intro x z hz
    have hpos : 0 < ouKernel1D v t x z := ouKernel1D_pos ht v x z
    have hup : ouKernel1D v t x z ≤ M := ouKernel1D_le_of_abs_le hv ht hz
    have hlo : (Real.sqrt (1 - Real.exp (-t)))⁻¹ *
        Real.exp (-(Real.exp (-t) * x ^ 2 + B ^ 2) / (v * (1 - Real.exp (-t)))) ≤
        ouKernel1D v t x z := ouKernel1D_ge_of_abs_le hv ht hz
    have hlog : |Real.log (ouKernel1D v t x z)| ≤
        -(1 / 2) * Real.log (1 - Real.exp (-t)) + B ^ 2 / (2 * v) +
          (x ^ 2 + B ^ 2) / (v * (1 - Real.exp (-t))) := by
      have hlogs : Real.log (1 - Real.exp (-t)) ≤ 0 :=
        Real.log_nonpos hs.le (by linarith [Real.exp_pos (-t)])
      have hu : Real.log (ouKernel1D v t x z) ≤
          -(1 / 2) * Real.log (1 - Real.exp (-t)) + B ^ 2 / (2 * v) := by
        calc Real.log (ouKernel1D v t x z)
            ≤ Real.log M := Real.log_le_log hpos hup
          _ = -(1 / 2) * Real.log (1 - Real.exp (-t)) + B ^ 2 / (2 * v) := by
              dsimp only [M]
              rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_inv,
                Real.log_sqrt hs.le, Real.log_exp]; ring
      have hl : -((x ^ 2 + B ^ 2) / (v * (1 - Real.exp (-t)))) ≤
          Real.log (ouKernel1D v t x z) := by
        have h1 : Real.log ((Real.sqrt (1 - Real.exp (-t)))⁻¹ *
            Real.exp (-(Real.exp (-t) * x ^ 2 + B ^ 2) / (v * (1 - Real.exp (-t))))) ≤
            Real.log (ouKernel1D v t x z) := Real.log_le_log (by positivity) hlo
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_inv,
          Real.log_sqrt hs.le, Real.log_exp, neg_div] at h1
        have he1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have h2 : (Real.exp (-t) * x ^ 2 + B ^ 2) / (v * (1 - Real.exp (-t))) ≤
            (x ^ 2 + B ^ 2) / (v * (1 - Real.exp (-t))) :=
          div_le_div_of_nonneg_right (by nlinarith [sq_nonneg x]) (by positivity)
        linarith
      rw [abs_le]; constructor <;> linarith [div_nonneg (show 0 ≤ x ^ 2 + B ^ 2 by positivity)
        (mul_pos hv hs).le]
    rw [abs_mul, abs_of_pos hpos]
    exact mul_le_mul hup hlog (abs_nonneg _) (by positivity)
  have hjensen : ∀ x : ℝ,
      ouDensity1D v t ν₀ x * Real.log (ouDensity1D v t ν₀ x) ≤
        ∫ z, ouKernel1D v t x z * Real.log (ouKernel1D v t x z) ∂ν₀ := by
    intro x
    have hint_k : Integrable (fun z ↦ ouKernel1D v t x z) ν₀ :=
      integrable_ouKernel1D_z hv ht ν₀ x
    have hint_kl :
        Integrable (fun z ↦ ouKernel1D v t x z * Real.log (ouKernel1D v t x z)) ν₀ := by
      refine Integrable.of_bound ?_
        (M * (-(1 / 2) * Real.log (1 - Real.exp (-t)) + B ^ 2 / (2 * v) +
          (x ^ 2 + B ^ 2) / (v * (1 - Real.exp (-t))))) ?_
      · exact (Real.continuous_mul_log.comp (continuous_ouKernel1D_z x)).aestronglyMeasurable
      · filter_upwards [hbd] with z hz
        rw [Real.norm_eq_abs]; exact hmul_log_bd x z hz
    exact Real.convexOn_mul_log.map_integral_le Real.continuous_mul_log.continuousOn
      isClosed_Ici (ae_of_all _ fun z ↦ ouKernel1D_nonneg _ _ _ _) hint_k hint_kl
  have hint_dom : Integrable (fun x : ℝ ↦
      M * (-(1 / 2) * Real.log (1 - Real.exp (-t)) + B ^ 2 / (2 * v) +
        (x ^ 2 + B ^ 2) / (v * (1 - Real.exp (-t))))) γ := by
    have hlin : Integrable (fun x : ℝ ↦ (x ^ 2 + B ^ 2) / (v * (1 - Real.exp (-t)))) γ :=
      (hint_x2.add (integrable_const (B ^ 2))).div_const _
    exact ((integrable_const _).add hlin).const_mul M
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦
      ouKernel1D v t p.1 p.2 * Real.log (ouKernel1D v t p.1 p.2)) (γ.prod ν₀) := by
    refine Integrable.mono' (hint_dom.comp_fst ν₀)
      (Real.continuous_mul_log.comp (continuous_ouKernel1D_xz v t)).aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hbd] with p hp
    rw [Real.norm_eq_abs]; exact hmul_log_bd p.1 p.2 hp
  have hint_qlog : Integrable (fun x : ℝ ↦
      ouDensity1D v t ν₀ x * Real.log (ouDensity1D v t ν₀ x)) γ := by
    refine Integrable.mono' hint_dom
      (Real.continuous_mul_log.comp
        (contDiff_ouDensity1D hv ht hbd).continuous).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ouDensity1D_nonneg _ _ _ _)]
    exact mul_le_mul (ouDensity1D_le hv ht hbd x) (abs_log_ouDensity1D_le hv ht hbd x)
      (abs_nonneg _) (by positivity)
  calc ∫ x, ouDensity1D v t ν₀ x * Real.log (ouDensity1D v t ν₀ x) ∂γ
      ≤ ∫ x, (∫ z, ouKernel1D v t x z * Real.log (ouKernel1D v t x z) ∂ν₀) ∂γ :=
        integral_mono hint_qlog hint_prod.integral_prod_left hjensen
    _ = ∫ z, (∫ x, ouKernel1D v t x z * Real.log (ouKernel1D v t x z) ∂γ) ∂ν₀ :=
        integral_integral_swap hint_prod
    _ = ∫ z, (-(1 / 2) * Real.log (1 - Real.exp (-t)) - Real.exp (-t) / 2 +
          Real.exp (-t) * z ^ 2 / (2 * v)) ∂ν₀ :=
        integral_congr_ae (ae_of_all _ fun z ↦ integral_ouKernel1D_mul_log hv ht z)
    _ ≤ ∫ _, (-(1 / 2) * Real.log (1 - Real.exp (-t)) + B ^ 2 / (2 * v)) ∂ν₀ := by
        refine integral_mono_ae ?_ (integrable_const _) ?_
        · refine Integrable.of_bound (by fun_prop)
            (|-(1 / 2) * Real.log (1 - Real.exp (-t))| + Real.exp (-t) / 2 + B ^ 2 / (2 * v)) ?_
          filter_upwards [hbd] with z hz
          have hz2 : z ^ 2 ≤ B ^ 2 := by
            rw [← sq_abs z]; exact sq_le_sq' (by linarith [abs_nonneg z]) hz
          have he1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          rw [Real.norm_eq_abs]
          have htri : |-(1 / 2) * Real.log (1 - Real.exp (-t)) - Real.exp (-t) / 2 +
                Real.exp (-t) * z ^ 2 / (2 * v)| ≤
              |-(1 / 2) * Real.log (1 - Real.exp (-t))| + |Real.exp (-t) / 2| +
                |Real.exp (-t) * z ^ 2 / (2 * v)| :=
            (abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)
          have ha1 : |Real.exp (-t) / 2| = Real.exp (-t) / 2 :=
            abs_of_pos (half_pos (Real.exp_pos _))
          have ha2 : |Real.exp (-t) * z ^ 2 / (2 * v)| = Real.exp (-t) * z ^ 2 / (2 * v) :=
            abs_of_nonneg (div_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
              (by linarith))
          have ha3 : Real.exp (-t) * z ^ 2 / (2 * v) ≤ B ^ 2 / (2 * v) := by
            gcongr
            calc Real.exp (-t) * z ^ 2 ≤ 1 * B ^ 2 :=
                  mul_le_mul he1 hz2 (sq_nonneg _) zero_le_one
              _ = B ^ 2 := one_mul _
          linarith
        · filter_upwards [hbd] with z hz
          have hz2 : z ^ 2 ≤ B ^ 2 := by
            rw [← sq_abs z]; exact sq_le_sq' (by linarith [abs_nonneg z]) hz
          have he1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          have hterm : Real.exp (-t) * z ^ 2 / (2 * v) ≤ B ^ 2 / (2 * v) := by
            gcongr
            calc Real.exp (-t) * z ^ 2 ≤ 1 * B ^ 2 :=
                  mul_le_mul he1 hz2 (sq_nonneg _) zero_le_one
              _ = B ^ 2 := one_mul _
          linarith [Real.exp_pos (-t)]
    _ = -(1 / 2) * Real.log (1 - Real.exp (-t)) + B ^ 2 / (2 * v) := by simp

/-- 1D Gaussian integration by parts for the OU generator `L_v g(x) = (v/2) g''(x) - (x/2) g'(x)`
with respect to `gaussianReal 0 (Real.toNNReal v)`. -/
theorem integral_mul_ouGen1D_eq {v : ℝ} (hv : 0 < v) {u u' g' g'' : ℝ → ℝ}
    (hu : ∀ x, HasDerivAt u (u' x) x) (hg' : ∀ x, HasDerivAt g' (g'' x) x)
    (hint1 : Integrable (fun x ↦ u x * g' x) (gaussianReal 0 (Real.toNNReal v)))
    (hint2 : Integrable (fun x ↦ u' x * g' x) (gaussianReal 0 (Real.toNNReal v)))
    (hint3 : Integrable (fun x ↦ u x * ((v / 2) * g'' x - (x / 2) * g' x))
      (gaussianReal 0 (Real.toNNReal v))) :
    ∫ x, u x * ((v / 2) * g'' x - (x / 2) * g' x) ∂(gaussianReal 0 (Real.toNNReal v)) =
      -(v / 2) * ∫ x, u' x * g' x ∂(gaussianReal 0 (Real.toNNReal v)) := by
  set vv := Real.toNNReal v
  have hvv : vv ≠ 0 := by rw [ne_eq, Real.toNNReal_eq_zero]; linarith
  have hcoe : (vv : ℝ) = v := Real.coe_toNNReal v hv.le
  let φ : ℝ → ℝ := gaussianPDFReal 0 vv
  have hφ_deriv : ∀ x, HasDerivAt φ (-(x / v) * φ x) x := fun x ↦ by
    have hdef : φ = fun y ↦
        (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-y ^ 2 / (2 * v)) := by
      funext y; simp [φ, gaussianPDFReal_def, hcoe]
    rw [hdef]
    have h1 : HasDerivAt (fun y : ℝ ↦ -y ^ 2 / (2 * v)) (-(x / v)) x := by
      have hp : HasDerivAt (fun y : ℝ ↦ -(y ^ 2)) (-(2 * x)) x := by
        simpa [neg_one_mul] using (hasDerivAt_pow 2 x).const_mul (-1 : ℝ)
      have hdiv := hp.div_const (2 * v)
      refine hdiv.congr_deriv ?_
      field_simp [hv.ne']
    have he := h1.exp.const_mul (Real.sqrt (2 * Real.pi * v))⁻¹
    refine he.congr_deriv ?_
    ring
  let w : ℝ → ℝ := fun x ↦ g' x * φ x
  let w' : ℝ → ℝ := fun x ↦ (g'' x - (x / v) * g' x) * φ x
  have hw : ∀ x, HasDerivAt w (w' x) x := fun x ↦ by
    have hm := (hg' x).mul (hφ_deriv x)
    refine hm.congr_deriv ?_
    dsimp only [w']; ring
  have hpdf_lt : ∀ᵐ x ∂volume, gaussianPDF 0 vv x < ∞ :=
    ae_of_all _ fun x ↦ by rw [gaussianPDF_def]; exact ENNReal.ofReal_lt_top
  have hpdf_toReal : ∀ x, (gaussianPDF 0 vv x).toReal = φ x := fun x ↦ by
    rw [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)]
  have hto_vol : ∀ {f : ℝ → ℝ}, Integrable f (gaussianReal 0 vv) →
      Integrable (fun x ↦ φ x * f x) volume := fun {f} hf ↦ by
    rw [gaussianReal_of_var_ne_zero 0 hvv,
      integrable_withDensity_iff (measurable_gaussianPDF 0 vv) hpdf_lt] at hf
    simpa [hpdf_toReal, smul_eq_mul, mul_comm] using hf
  have h_ibp_int1 : Integrable (u * w) volume := by
    have h1 := hto_vol hint1
    have heq : (u * w : ℝ → ℝ) = fun x ↦ φ x * (u x * g' x) := by
      funext x; dsimp only [Pi.mul_apply, w]; ring
    rwa [heq]
  have h_ibp_int2 : Integrable (u' * w) volume := by
    have h2 := hto_vol hint2
    have heq : (u' * w : ℝ → ℝ) = fun x ↦ φ x * (u' x * g' x) := by
      funext x; dsimp only [Pi.mul_apply, w]; ring
    rwa [heq]
  have h_ibp_int3 : Integrable (u * w') volume := by
    have h3 := hto_vol (hint3.const_mul (2 / v))
    have heq : (u * w' : ℝ → ℝ) =
        fun x ↦ φ x * ((2 / v) * (u x * ((v / 2) * g'' x - (x / 2) * g' x))) := by
      funext x; dsimp only [Pi.mul_apply, w']; field_simp [hv.ne']
    rwa [heq]
  have hibp := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := u) (u' := u') (v := w) (v' := w')
    (fun x _ ↦ hu x) (fun x _ ↦ hw x) h_ibp_int3 h_ibp_int2 h_ibp_int1
  rw [integral_gaussianReal_eq_integral_smul hvv, integral_gaussianReal_eq_integral_smul hvv]
  have hL : (fun x ↦ φ x • (u x * ((v / 2) * g'' x - (x / 2) * g' x))) =
      fun x ↦ (v / 2) * (u x * w' x) := by
    funext x; simp only [smul_eq_mul, w']; field_simp [hv.ne']
  have hR : (fun x ↦ φ x • (u' x * g' x)) = fun x ↦ u' x * w x := by
    funext x; simp only [smul_eq_mul, w]; ring
  rw [show (fun x ↦ gaussianPDFReal 0 vv x • (u x * ((v / 2) * g'' x - (x / 2) * g' x))) =
      fun x ↦ (v / 2) * (u x * w' x) from hL,
    show (fun x ↦ gaussianPDFReal 0 vv x • (u' x * g' x)) = fun x ↦ u' x * w x from hR,
    integral_const_mul, hibp]
  ring

end ProbabilityTheory
