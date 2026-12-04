/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Half-Integer Toroidal Legendre Functions: Foundations, Recurrence, and Smoothness

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module develops the
foundational real and complex analytic theory of the half-integer toroidal Legendre functions of the
second kind
$$\mathfrak{Q}_{n - 1/2}(\chi) = \int_{-\pi}^{\pi}
  \frac{\cos(n\theta)}{\sqrt{8(\chi - \cos\theta)}}\,d\theta \qquad (\chi > 1),$$
together with their even-extended canonical derivative companion
$$\mathfrak{R}_n(\chi) = \frac{2|n| - 1}{\chi + 1}\bigl(\chi\,\mathfrak{Q}_{n - 1/2}(\chi) -
  \mathfrak{Q}_{|n| - 3/2}(\chi)\bigr) = 2(\chi - 1)\,\frac{\mathrm{d}}{\mathrm{d}\chi}
  \mathfrak{Q}_{n - 1/2}(\chi) \qquad (\chi > 1).$$

## Main definitions

* `PaperLib.Analysis.SpecialFunctions.legendreQHalf`,
  `PaperLib.Analysis.SpecialFunctions.legendreQHalf_def`: half-integer toroidal Legendre function
  $\mathfrak{Q}_{n - 1/2}$ on $(1, \infty)$ (extended via Bochner integral conventions).
* `PaperLib.Analysis.SpecialFunctions.legendreRAux`,
  `PaperLib.Analysis.SpecialFunctions.legendreRAux_def`: even-extended derivative companion
  $\mathfrak{R}_n$.

## Main results

* `PaperLib.Analysis.SpecialFunctions.legendreQHalf_neg`,
  `PaperLib.Analysis.SpecialFunctions.legendreQHalf_abs`,
  `PaperLib.Analysis.SpecialFunctions.legendreQHalf_natAbs`,
  `PaperLib.Analysis.SpecialFunctions.legendreRAux_neg`,
  `PaperLib.Analysis.SpecialFunctions.legendreRAux_abs`,
  `PaperLib.Analysis.SpecialFunctions.legendreRAux_natAbs`,
  `PaperLib.Analysis.SpecialFunctions.legendreRAux_of_nonneg`,
  `PaperLib.Analysis.SpecialFunctions.legendreRAux_natCast`,
  `PaperLib.Analysis.SpecialFunctions.legendreRAux_one_add_sq`,
  `PaperLib.Analysis.SpecialFunctions.legendreQHalf_zero_add_legendreRAux_zero`,
  `PaperLib.Analysis.SpecialFunctions.two_mul_sqrt_two_mul_legendreQHalf_one_add_sq`,
  `PaperLib.Analysis.SpecialFunctions.legendreQHalf_coe_eq_integral_exp`: parity in $n \in
  \mathbb{Z}$, scaling at $\chi = 1 + \delta^2$ ($\delta \neq 0$), zero-mode cancellation, and
  complex exponential integral representation on $(1, \infty)$.
* `PaperLib.Analysis.SpecialFunctions.abs_legendreQHalf_sub_le`,
  `PaperLib.Analysis.SpecialFunctions.continuousOn_legendreQHalf`,
  `PaperLib.Analysis.SpecialFunctions.continuousOn_legendreRAux`: local Lipschitz bound and
  continuity on $(1, \infty)$.
* `PaperLib.Analysis.SpecialFunctions.legendreQHalf_pos`,
  `PaperLib.Analysis.SpecialFunctions.legendreQHalf_nonneg`,
  `PaperLib.Analysis.SpecialFunctions.legendreQHalf_one_add_sq_pos`,
  `PaperLib.Analysis.SpecialFunctions.legendreQHalf_one_add_sq_nonneg`: strict positivity on
  $(1, \infty)$ via the binomial series of $(1 - x)^{-1/2}$.
* `PaperLib.Analysis.SpecialFunctions.legendreQHalf_three_term_recurrence`: exact three-term
  recurrence relation on $(1, \infty)$ for all $n \in \mathbb{Z}$.
* `PaperLib.Analysis.SpecialFunctions.hasDerivAt_legendreQHalf`,
  `PaperLib.Analysis.SpecialFunctions.deriv_legendreQHalf`,
  `PaperLib.Analysis.SpecialFunctions.contDiffOn_legendreQHalf`: exact first derivative and
  $C^\infty$-smoothness on $(1, \infty)$.
* `PaperLib.Analysis.SpecialFunctions.legendreRAux_eq_two_mul_sub_one_mul_deriv`,
  `PaperLib.Analysis.SpecialFunctions.hasDerivAt_legendreQHalf_eq_legendreRAux`,
  `PaperLib.Analysis.SpecialFunctions.deriv_legendreQHalf_eq_legendreRAux_div`: canonical
  derivative-companion identity $\mathfrak{R}_n(\chi) = 2(\chi - 1)\,\mathfrak{Q}'_{n - 1/2}(\chi)$
  on $(1, \infty)$.

## References

* G. E. Andrews, R. Askey, and R. Roy, *Special Functions*, Cambridge Univ. Press, 1999,
  doi:10.1017/cbo9781107325937.
* H. S. Cohl and J. E. Tohline, *A Compact Cylindrical Green's Function Expansion for the Solution
  of Potential Problems*, Astrophys. J. **527** (1999), no. 1, 86–101, doi:10.1086/308062.
* J. Segura and A. Gil, *Evaluation of toroidal harmonics*, Comput. Phys. Commun. **124** (2000),
  no. 1, 104–122, doi:10.1016/s0010-4655(99)00428-2.
* M. Andrews, *Alternative separation of Laplace's equation in toroidal coordinates and its
  application to electrostatics*, J. Electrostat. **64** (2006), no. 10, 664–672,
  doi:10.1016/j.elstat.2005.11.005.
* C. C. Green and J. S. Marshall, *Green's function for the Laplace–Beltrami operator on a toroidal
  surface*, Proc. R. Soc. A **469** (2013), no. 2149, 20120479, doi:10.1098/rspa.2012.0479.
-/

public section

open MeasureTheory Set Filter intervalIntegral Topology
open scoped Interval

namespace PaperLib.Analysis.SpecialFunctions

/-! ### Definitions, parity, and basic integral identities -/

/-- The half-integer toroidal Legendre function of the second kind
$$\mathfrak{Q}_{n - 1/2}(\chi) =
  \int_{-\pi}^{\pi} \frac{\cos(n\theta)}{\sqrt{8(\chi - \cos\theta)}}\,d\theta$$
for $n \in \mathbb{Z}$ and $\chi > 1$ (evaluated for $\chi \le 1$ via Mathlib's Bochner interval
integral and totalized square-root and division conventions). -/
noncomputable def legendreQHalf (n : ℤ) (χ : ℝ) : ℝ :=
  ∫ θ in (-Real.pi)..Real.pi, Real.cos ((n : ℝ) * θ) / Real.sqrt (8 * (χ - Real.cos θ))

/-- Unfolding identity for `PaperLib.Analysis.SpecialFunctions.legendreQHalf`. -/
theorem legendreQHalf_def (n : ℤ) (χ : ℝ) :
    legendreQHalf n χ =
      ∫ θ in (-Real.pi)..Real.pi, Real.cos ((n : ℝ) * θ) / Real.sqrt (8 * (χ - Real.cos θ)) := by
  rfl

/-- The even-extended derivative companion combination of half-integer toroidal Legendre functions
$$\mathfrak{R}_n(\chi) =
  \frac{2|n| - 1}{\chi + 1}\bigl(\chi\,\mathfrak{Q}_{n - 1/2}(\chi) -
    \mathfrak{Q}_{|n| - 3/2}(\chi)\bigr)$$
for $n \in \mathbb{Z}$ and $\chi > 1$, where it equals
$2(\chi - 1)\,\frac{\mathrm{d}}{\mathrm{d}\chi}\mathfrak{Q}_{n - 1/2}(\chi)$. For $n \ge 0$ this
coincides with
$\frac{2n - 1}{\chi + 1}(\chi\,\mathfrak{Q}_{n - 1/2}(\chi) - \mathfrak{Q}_{n - 3/2}(\chi))$,
for all $n \in \mathbb{Z}$ it satisfies $\mathfrak{R}_{-n}(\chi) = \mathfrak{R}_n(\chi)$, and
for $\chi \le 1$ it inherits Mathlib's totalized division and Bochner integral conventions. -/
noncomputable def legendreRAux (n : ℤ) (χ : ℝ) : ℝ :=
  (2 * |(n : ℝ)| - 1) / (χ + 1) * (χ * legendreQHalf n χ - legendreQHalf (|n| - 1) χ)

/-- Unfolding identity for `PaperLib.Analysis.SpecialFunctions.legendreRAux`. -/
theorem legendreRAux_def (n : ℤ) (χ : ℝ) :
    legendreRAux n χ =
      (2 * |(n : ℝ)| - 1) / (χ + 1) * (χ * legendreQHalf n χ - legendreQHalf (|n| - 1) χ) := by
  rfl

private lemma sub_cos_pos {χ : ℝ} (hχ : 1 < χ) (θ : ℝ) : 0 < χ - Real.cos θ := by
  linarith [Real.cos_le_one θ]

private lemma eight_mul_sub_cos_pos {χ : ℝ} (hχ : 1 < χ) (θ : ℝ) : 0 < 8 * (χ - Real.cos θ) := by
  linarith [sub_cos_pos hχ θ]

/-- Evenness in the integer index:
$\mathfrak{Q}_{-n - 1/2}(\chi) = \mathfrak{Q}_{n - 1/2}(\chi)$. -/
@[simp, grind =]
theorem legendreQHalf_neg (n : ℤ) (χ : ℝ) : legendreQHalf (-n) χ = legendreQHalf n χ := by
  rw [legendreQHalf_def, legendreQHalf_def]
  congr 1 with θ; rw [Int.cast_neg, neg_mul, Real.cos_neg]

/-- Absolute-value invariance of the integer index in `legendreQHalf`. -/
@[simp, grind =]
theorem legendreQHalf_abs (n : ℤ) (χ : ℝ) : legendreQHalf |n| χ = legendreQHalf n χ := by
  rcases abs_choice n with h | h <;> simp [h]

/-- Rewriting `legendreQHalf` at `(n.natAbs : ℤ)` back to `n`. -/
theorem legendreQHalf_natAbs (n : ℤ) (χ : ℝ) :
    legendreQHalf (n.natAbs : ℤ) χ = legendreQHalf n χ := by simp

/-- Evenness in the integer index: $\mathfrak{R}_{-n}(\chi) = \mathfrak{R}_n(\chi)$. -/
@[simp, grind =]
theorem legendreRAux_neg (n : ℤ) (χ : ℝ) : legendreRAux (-n) χ = legendreRAux n χ := by
  rw [legendreRAux_def, legendreRAux_def, Int.cast_neg, abs_neg, abs_neg, legendreQHalf_neg]

/-- Absolute-value invariance of the integer index in `legendreRAux`. -/
@[simp, grind =]
theorem legendreRAux_abs (n : ℤ) (χ : ℝ) : legendreRAux |n| χ = legendreRAux n χ := by
  rcases abs_choice n with h | h <;> simp [h]

/-- Rewriting `legendreRAux` at `(n.natAbs : ℤ)` back to `n`. -/
theorem legendreRAux_natAbs (n : ℤ) (χ : ℝ) :
    legendreRAux (n.natAbs : ℤ) χ = legendreRAux n χ := by simp

/-- For $n \ge 0$, `legendreRAux` agrees with the standard formula
$\frac{2n - 1}{\chi + 1}(\chi \mathfrak{Q}_{n - 1/2}(\chi) - \mathfrak{Q}_{n - 3/2}(\chi))$. -/
theorem legendreRAux_of_nonneg {n : ℤ} (hn : 0 ≤ n) (χ : ℝ) :
    legendreRAux n χ =
      (2 * (n : ℝ) - 1) / (χ + 1) * (χ * legendreQHalf n χ - legendreQHalf (n - 1) χ) := by
  rw [legendreRAux_def, abs_of_nonneg (by exact_mod_cast hn), abs_of_nonneg hn]

/-- Formula for `legendreRAux` at a natural-number index `n : ℕ`. -/
theorem legendreRAux_natCast (n : ℕ) (χ : ℝ) :
    legendreRAux (n : ℤ) χ =
      (2 * (n : ℝ) - 1) / (χ + 1) *
        (χ * legendreQHalf (n : ℤ) χ - legendreQHalf ((n : ℤ) - 1) χ) := by
  simpa using legendreRAux_of_nonneg (Int.natCast_nonneg n) χ

/-- Algebraic decomposition of $\mathfrak{R}_n(1 + \delta^2)$ into $\delta^2\mathfrak{Q}_{n - 1/2}$
and the first difference $\mathfrak{Q}_{|n| - 1/2} - \mathfrak{Q}_{|n| - 3/2}$ for
$\delta \neq 0$. -/
theorem legendreRAux_one_add_sq (n : ℤ) {δ : ℝ} (hδ : δ ≠ 0) :
    legendreRAux n (1 + δ ^ 2) =
      (2 * |(n : ℝ)| - 1) / (2 + δ ^ 2) *
        (δ ^ 2 * legendreQHalf n (1 + δ ^ 2) +
          (legendreQHalf n (1 + δ ^ 2) - legendreQHalf (|n| - 1) (1 + δ ^ 2))) := by
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_ne_zero hδ
  rw [legendreRAux_def]
  ring

/-- Zero-mode cancellation identity: for $\chi > 1$,
$\mathfrak{Q}_{-1/2}(\chi) + \mathfrak{R}_0(\chi) =
(\mathfrak{Q}_{-1/2}(\chi) + \mathfrak{Q}_{1/2}(\chi)) / (\chi + 1)$. -/
theorem legendreQHalf_zero_add_legendreRAux_zero {χ : ℝ} (hχ : 1 < χ) :
    legendreQHalf 0 χ + legendreRAux 0 χ =
      (legendreQHalf 0 χ + legendreQHalf 1 χ) / (χ + 1) := by
  have hχ1 : χ + 1 ≠ 0 := by linarith
  rw [legendreRAux_def]
  simp only [Int.cast_zero, abs_zero, mul_zero, zero_sub, legendreQHalf_neg]
  field_simp [hχ1]
  ring

/-- Exact scaling relation between $\mathfrak{Q}_{n - 1/2}(1 + \delta^2)$ and the unnormalized
cosine integral
$\int_{-\pi}^{\pi} \frac{\cos(n\theta)}{\sqrt{\delta^2 + (1 - \cos\theta)}}\,d\theta$ for
$\delta \neq 0$. -/
theorem two_mul_sqrt_two_mul_legendreQHalf_one_add_sq (n : ℤ) {δ : ℝ} (hδ : δ ≠ 0) :
    2 * Real.sqrt 2 * legendreQHalf n (1 + δ ^ 2) =
      ∫ θ in (-Real.pi)..Real.pi,
        Real.cos ((n : ℝ) * θ) / Real.sqrt (δ ^ 2 + (1 - Real.cos θ)) := by
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_ne_zero hδ
  rw [legendreQHalf_def, ← intervalIntegral.integral_const_mul]
  congr 1 with θ
  have h8 : (8 : ℝ) * (1 + δ ^ 2 - Real.cos θ) = 4 * (2 * (δ ^ 2 + (1 - Real.cos θ))) := by ring
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt8 : Real.sqrt (8 * (1 + δ ^ 2 - Real.cos θ)) =
      2 * Real.sqrt 2 * Real.sqrt (δ ^ 2 + (1 - Real.cos θ)) := by
    rw [h8, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), hsqrt4, mul_assoc]
  have hne : 2 * Real.sqrt 2 ≠ 0 := by positivity
  rw [hsqrt8, mul_div_left_comm, div_mul_eq_div_div, div_self hne, one_div, ← div_eq_mul_inv]

/-- Complex exponential integral representation of $\mathfrak{Q}_{n - 1/2}(\chi)$ for
$n \in \mathbb{Z}$ and $\chi > 1$. -/
theorem legendreQHalf_coe_eq_integral_exp (n : ℤ) {χ : ℝ} (hχ : 1 < χ) :
    (legendreQHalf n χ : ℂ) =
      ∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) /
          (Real.sqrt (8 * (χ - Real.cos θ)) : ℂ) := by
  have hsin : (∫ θ in (-Real.pi)..Real.pi,
      Real.sin ((n : ℝ) * θ) / Real.sqrt (8 * (χ - Real.cos θ))) = 0 := by
    have hcomp := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := Real.pi)
      (fun θ ↦ Real.sin ((n : ℝ) * θ) / Real.sqrt (8 * (χ - Real.cos θ)))
    simp only [neg_neg, mul_neg, Real.sin_neg, Real.cos_neg, neg_div,
      intervalIntegral.integral_neg] at hcomp
    linarith
  have h_eq : ∀ θ : ℝ,
      Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) / (Real.sqrt (8 * (χ - Real.cos θ)) : ℂ) =
        ((Real.cos ((n : ℝ) * θ) / Real.sqrt (8 * (χ - Real.cos θ)) : ℝ) : ℂ) +
          Complex.I * ((Real.sin ((n : ℝ) * θ) / Real.sqrt (8 * (χ - Real.cos θ)) : ℝ) : ℂ) := by
    intro θ
    have hexp : Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) =
        (Real.cos ((n : ℝ) * θ) : ℂ) + Complex.I * (Real.sin ((n : ℝ) * θ) : ℂ) := by
      rw [show Complex.I * (n : ℂ) * (θ : ℂ) = (((n : ℝ) * θ : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
      ring
    rw [hexp, add_div, mul_div_assoc]
    push_cast
    rfl
  simp_rw [h_eq]
  have hden : ∀ θ : ℝ, Real.sqrt (8 * (χ - Real.cos θ)) ≠ 0 :=
    fun θ ↦ (Real.sqrt_pos.mpr (eight_mul_sub_cos_pos hχ θ)).ne'
  have hc1 : Continuous fun θ : ℝ ↦
      ((Real.cos ((n : ℝ) * θ) / Real.sqrt (8 * (χ - Real.cos θ)) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (Continuous.div (by fun_prop) (by fun_prop) hden)
  have hc2 : Continuous fun θ : ℝ ↦
      Complex.I * ((Real.sin ((n : ℝ) * θ) / Real.sqrt (8 * (χ - Real.cos θ)) : ℝ) : ℂ) :=
    continuous_const.mul
      (Complex.continuous_ofReal.comp (Continuous.div (by fun_prop) (by fun_prop) hden))
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal, hsin, legendreQHalf_def]
  simp

/-! ### Continuity on `(1, ∞)` -/

private lemma abs_inv_sqrt_sub_inv_sqrt_le {c a b : ℝ} (hc : 0 < c) (ha : c ≤ a) (hb : c ≤ b) :
    |1 / Real.sqrt a - 1 / Real.sqrt b| ≤ |a - b| / (2 * c * Real.sqrt c) := by
  have ha0 : 0 < a := hc.trans_le ha
  have hb0 : 0 < b := hc.trans_le hb
  have hsa : Real.sqrt c ≤ Real.sqrt a := Real.sqrt_le_sqrt ha
  have hsb : Real.sqrt c ≤ Real.sqrt b := Real.sqrt_le_sqrt hb
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hdiff : 1 / Real.sqrt a - 1 / Real.sqrt b =
      (b - a) / (Real.sqrt a * Real.sqrt b * (Real.sqrt a + Real.sqrt b)) := by
    have hsq : (Real.sqrt b - Real.sqrt a) * (Real.sqrt a + Real.sqrt b) = b - a := by
      calc (Real.sqrt b - Real.sqrt a) * (Real.sqrt a + Real.sqrt b)
          = Real.sqrt b ^ 2 - Real.sqrt a ^ 2 := by ring
        _ = b - a := by rw [Real.sq_sqrt hb0.le, Real.sq_sqrt ha0.le]
    rw [div_sub_div _ _ (by positivity) (by positivity),
      div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (Real.sqrt a * Real.sqrt b) * hsq
  have hden : 2 * c * Real.sqrt c ≤ Real.sqrt a * Real.sqrt b * (Real.sqrt a + Real.sqrt b) := by
    calc 2 * c * Real.sqrt c = Real.sqrt c * Real.sqrt c * (Real.sqrt c + Real.sqrt c) := by
          rw [Real.mul_self_sqrt hc.le]; ring
      _ ≤ Real.sqrt a * Real.sqrt b * (Real.sqrt a + Real.sqrt b) := by gcongr
  have hden_pos : 0 < Real.sqrt a * Real.sqrt b * (Real.sqrt a + Real.sqrt b) := by positivity
  rw [hdiff, abs_div, abs_sub_comm b a, abs_of_pos hden_pos]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden

/-- Local Lipschitz bound for $\mathfrak{Q}_{n - 1/2}$ on $[c, \infty)$ for $c > 1$. -/
theorem abs_legendreQHalf_sub_le (n : ℤ) {c χ₁ χ₂ : ℝ} (hc : 1 < c)
    (hχ₁ : c ≤ χ₁) (hχ₂ : c ≤ χ₂) :
    |legendreQHalf n χ₁ - legendreQHalf n χ₂| ≤
      (Real.pi / ((c - 1) * Real.sqrt (8 * (c - 1)))) * |χ₁ - χ₂| := by
  have hc1 : 0 < c - 1 := sub_pos.mpr hc
  have hi (χ : ℝ) (hχ : 1 < χ) : IntervalIntegrable
      (fun θ : ℝ ↦ Real.cos ((n : ℝ) * θ) / Real.sqrt (8 * (χ - Real.cos θ)))
      volume (-Real.pi) Real.pi :=
    (Continuous.div (by fun_prop) (by fun_prop)
      fun θ ↦ (Real.sqrt_pos.mpr (eight_mul_sub_cos_pos hχ θ)).ne').intervalIntegrable _ _
  rw [legendreQHalf_def, legendreQHalf_def,
    ← intervalIntegral.integral_sub (hi χ₁ (hc.trans_le hχ₁)) (hi χ₂ (hc.trans_le hχ₂)),
    ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := -Real.pi) (b := Real.pi)
    (C := |χ₁ - χ₂| / (2 * (c - 1) * Real.sqrt (8 * (c - 1)))) fun θ _ ↦ ?_).trans_eq ?_
  · rw [div_eq_mul_one_div (Real.cos _), div_eq_mul_one_div (Real.cos _),
      ← mul_sub, Real.norm_eq_abs, abs_mul]
    have hlip := abs_inv_sqrt_sub_inv_sqrt_le (a := 8 * (χ₁ - Real.cos θ))
      (b := 8 * (χ₂ - Real.cos θ)) (c := 8 * (c - 1)) (by positivity)
      (by linarith [Real.cos_le_one θ]) (by linarith [Real.cos_le_one θ])
    have hdiff8 : |8 * (χ₁ - Real.cos θ) - 8 * (χ₂ - Real.cos θ)| = 8 * |χ₁ - χ₂| := by
      rw [show 8 * (χ₁ - Real.cos θ) - 8 * (χ₂ - Real.cos θ) = 8 * (χ₁ - χ₂) by ring,
        abs_mul, abs_of_pos (by norm_num)]
    rw [hdiff8] at hlip
    refine (mul_le_mul (Real.abs_cos_le_one _) hlip (abs_nonneg _) zero_le_one).trans_eq ?_
    have : (c - 1) * Real.sqrt (8 * (c - 1)) ≠ 0 := by positivity
    field_simp
  · have hpi : |Real.pi - (-Real.pi)| = 2 * Real.pi := by
      rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
    rw [hpi]
    have : (c - 1) * Real.sqrt (8 * (c - 1)) ≠ 0 := by positivity
    field_simp

/-- Continuity of $\mathfrak{Q}_{n - 1/2}$ on $(1, \infty)$ for every $n \in \mathbb{Z}$. -/
theorem continuousOn_legendreQHalf (n : ℤ) : ContinuousOn (legendreQHalf n) (Ioi 1) := by
  rw [Metric.continuousOn_iff]
  intro χ₀ hχ₀ ε hε
  let c := (1 + χ₀) / 2
  have hc : 1 < c := by dsimp [c]; linarith [mem_Ioi.mp hχ₀]
  have hcχ₀ : c < χ₀ := by dsimp [c]; linarith [mem_Ioi.mp hχ₀]
  have hc1 : 0 < c - 1 := sub_pos.mpr hc
  let K := Real.pi / ((c - 1) * Real.sqrt (8 * (c - 1)))
  have hK : 0 < K := by positivity
  refine ⟨min (χ₀ - c) (ε / K), lt_min (sub_pos.mpr hcχ₀) (div_pos hε hK), fun χ _ hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hχc : c ≤ χ := by linarith [(abs_lt.mp (lt_of_lt_of_le hdist (min_le_left _ _))).left]
  have hχd : |χ - χ₀| < ε / K := lt_of_lt_of_le hdist (min_le_right _ _)
  calc |legendreQHalf n χ - legendreQHalf n χ₀|
      ≤ K * |χ - χ₀| := abs_legendreQHalf_sub_le n hc hχc hcχ₀.le
    _ < K * (ε / K) := mul_lt_mul_of_pos_left hχd hK
    _ = ε := mul_div_cancel₀ ε hK.ne'

/-- Continuity of $\mathfrak{R}_n$ on $(1, \infty)$ for every $n \in \mathbb{Z}$. -/
theorem continuousOn_legendreRAux (n : ℤ) : ContinuousOn (legendreRAux n) (Ioi 1) := by
  have h_eq : legendreRAux n = fun χ ↦
      (2 * |(n : ℝ)| - 1) / (χ + 1) * (χ * legendreQHalf n χ - legendreQHalf (|n| - 1) χ) :=
    funext (legendreRAux_def n)
  rw [h_eq]
  refine (ContinuousOn.div continuousOn_const (continuousOn_id.add continuousOn_const)
    fun χ hχ ↦ ?_).mul ?_
  · change χ + 1 ≠ 0
    linarith [mem_Ioi.mp hχ]
  · exact (continuousOn_id.mul (continuousOn_legendreQHalf n)).sub
      (continuousOn_legendreQHalf (|n| - 1))

/-! ### Strict positivity on `(1, ∞)` via the binomial series -/

private lemma integral_cos_int_mul_nonneg (n : ℤ) :
    0 ≤ ∫ θ in (-Real.pi)..Real.pi, Real.cos ((n : ℝ) * θ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Real.pi_pos.le]
  · have hne : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
    have hderiv : ∀ θ ∈ uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun t : ℝ ↦ Real.sin ((n : ℝ) * t) / (n : ℝ))
          (Real.cos ((n : ℝ) * θ)) θ := fun θ _ ↦ by
      convert ((hasDerivAt_id' θ).const_mul (n : ℝ)).sin.div_const (n : ℝ) using 1
      rw [mul_one, mul_div_cancel_right₀ _ hne]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    simp [Real.sin_neg, Real.sin_int_mul_pi]

private lemma integral_cos_int_mul_cos_pow_nonneg (k : ℕ) (n : ℤ) :
    0 ≤ ∫ θ in (-Real.pi)..Real.pi, Real.cos ((n : ℝ) * θ) * (Real.cos θ) ^ k := by
  induction k generalizing n with
  | zero => simpa using integral_cos_int_mul_nonneg n
  | succ k ih =>
    have htrig : ∀ θ : ℝ,
        Real.cos ((n : ℝ) * θ) * (Real.cos θ) ^ (k + 1) =
          (1 / 2 : ℝ) * (Real.cos (((n + 1 : ℤ) : ℝ) * θ) * (Real.cos θ) ^ k) +
            (1 / 2 : ℝ) * (Real.cos (((n - 1 : ℤ) : ℝ) * θ) * (Real.cos θ) ^ k) := by
      intro θ
      push_cast
      rw [add_mul, sub_mul, one_mul, Real.cos_add, Real.cos_sub, pow_succ]
      ring
    simp_rw [htrig]
    rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    linarith [ih (n + 1), ih (n - 1)]

private lemma integral_cos_nat_mul_cos_pow_self_pos (m : ℕ) :
    0 < ∫ θ in (-Real.pi)..Real.pi, Real.cos ((m : ℝ) * θ) * (Real.cos θ) ^ m := by
  induction m with
  | zero => simp [Real.pi_pos]
  | succ m ih =>
    have htrig : ∀ θ : ℝ,
        Real.cos (((m + 1 : ℕ) : ℝ) * θ) * (Real.cos θ) ^ (m + 1) =
          (1 / 2 : ℝ) * (Real.cos (((m + 2 : ℤ) : ℝ) * θ) * (Real.cos θ) ^ m) +
            (1 / 2 : ℝ) * (Real.cos ((m : ℝ) * θ) * (Real.cos θ) ^ m) := by
      intro θ
      push_cast
      rw [show ((m : ℝ) + 2) * θ = ((m : ℝ) + 1) * θ + θ by ring,
        show (m : ℝ) * θ = ((m : ℝ) + 1) * θ - θ by ring,
        Real.cos_add, Real.cos_sub, pow_succ]
      ring
    simp_rw [htrig]
    rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    linarith [integral_cos_int_mul_cos_pow_nonneg m (m + 2)]

private lemma ringChoose_half_pos_and_le_one (k : ℕ) :
    0 < Ring.choose ((1 / 2 : ℝ) + k - 1) k ∧ Ring.choose ((1 / 2 : ℝ) + k - 1) k ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hrec := Ring.choose_add_smul_choose ((1 / 2 : ℝ) + (k : ℝ) - 1) k 1
    simp only [Nat.cast_one, nsmul_eq_mul, Ring.choose_one_right] at hrec
    have h1 : (1 / 2 : ℝ) + (k : ℝ) - 1 + 1 = (1 / 2 : ℝ) + ((k + 1 : ℕ) : ℝ) - 1 := by
      push_cast; ring
    have h2 : (1 / 2 : ℝ) + (k : ℝ) - 1 + 1 = (1 / 2 : ℝ) + (k : ℝ) := by ring
    have hchoose : (Nat.choose (k + 1) 1 : ℝ) = (k : ℝ) + 1 := by
      rw [Nat.choose_one_right]; push_cast; ring
    have hmul : ((k : ℝ) + 1) * Ring.choose ((1 / 2 : ℝ) + ((k + 1 : ℕ) : ℝ) - 1) (k + 1) =
        ((1 / 2 : ℝ) + k) * Ring.choose ((1 / 2 : ℝ) + k - 1) k := by
      calc ((k : ℝ) + 1) * Ring.choose ((1 / 2 : ℝ) + ((k + 1 : ℕ) : ℝ) - 1) (k + 1)
          = (Nat.choose (k + 1) 1 : ℝ) *
              Ring.choose ((1 / 2 : ℝ) + (k : ℝ) - 1 + 1) (k + 1) := by rw [hchoose, h1]
        _ = ((1 / 2 : ℝ) + (k : ℝ) - 1 + 1) * Ring.choose ((1 / 2 : ℝ) + (k : ℝ) - 1) k := by
            simpa [Nat.choose_one_right] using hrec
        _ = ((1 / 2 : ℝ) + k) * Ring.choose ((1 / 2 : ℝ) + k - 1) k := by rw [h2]
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hstep : Ring.choose ((1 / 2 : ℝ) + ((k + 1 : ℕ) : ℝ) - 1) (k + 1) =
        ((1 / 2 : ℝ) + k) / ((k : ℝ) + 1) * Ring.choose ((1 / 2 : ℝ) + k - 1) k := by
      rw [div_mul_eq_mul_div, eq_div_iff hk1.ne', mul_comm]
      exact hmul
    rw [hstep]
    refine ⟨mul_pos (by positivity) ih.left, ?_⟩
    have hfrac : ((1 / 2 : ℝ) + k) / ((k : ℝ) + 1) ≤ 1 := (div_le_one hk1).mpr (by linarith)
    nlinarith [ih.left, ih.right]

/-- Strict positivity of the half-integer toroidal Legendre function of the second kind:
$\mathfrak{Q}_{n - 1/2}(\chi) > 0$ for every $n \in \mathbb{Z}$ and $\chi > 1$. -/
theorem legendreQHalf_pos (n : ℤ) {χ : ℝ} (hχ : 1 < χ) : 0 < legendreQHalf n χ := by
  rw [← legendreQHalf_natAbs n χ]
  set m := n.natAbs
  have hχ0 : 0 < χ := zero_lt_one.trans hχ
  have hfactor : Real.sqrt (8 * χ) * legendreQHalf (m : ℤ) χ =
      ∫ θ in (-Real.pi)..Real.pi,
        Real.cos ((m : ℝ) * θ) * (1 / (1 - Real.cos θ / χ) ^ (1 / 2 : ℝ)) := by
    rw [legendreQHalf_def, ← intervalIntegral.integral_const_mul, Int.cast_natCast]
    congr 1 with θ
    have h8 : 8 * (χ - Real.cos θ) = (8 * χ) * (1 - Real.cos θ / χ) := by field_simp
    have hsqrt : Real.sqrt (8 * (χ - Real.cos θ)) =
        Real.sqrt (8 * χ) * Real.sqrt (1 - Real.cos θ / χ) := by
      rw [h8, Real.sqrt_mul (by positivity)]
    have hne : Real.sqrt (8 * χ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [hsqrt, mul_div_left_comm, div_mul_eq_div_div, div_self hne, Real.sqrt_eq_rpow, mul_one_div]
  let c : ℕ → ℝ := fun k ↦ Ring.choose ((1 / 2 : ℝ) + k - 1) k
  have hc_pos : ∀ k, 0 < c k := fun k ↦ (ringChoose_half_pos_and_le_one k).left
  have hc_le : ∀ k, c k ≤ 1 := fun k ↦ (ringChoose_half_pos_and_le_one k).right
  let F : ℕ → ℝ → ℝ := fun k θ ↦
    Real.cos ((m : ℝ) * θ) * (c k * (Real.cos θ / χ) ^ k)
  have hsum : HasSum (fun k ↦ ∫ θ in (-Real.pi)..Real.pi, F k θ)
      (∫ θ in (-Real.pi)..Real.pi,
        Real.cos ((m : ℝ) * θ) * (1 / (1 - Real.cos θ / χ) ^ (1 / 2 : ℝ))) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (bound := fun k _ ↦ (1 / χ) ^ k)
      (fun k ↦ (by fun_prop : Continuous (F k)).aestronglyMeasurable)
      (fun k ↦ Filter.Eventually.of_forall fun θ _ ↦ ?_)
      (Filter.Eventually.of_forall fun _ _ ↦
        summable_geometric_of_lt_one (by positivity) ((div_lt_one hχ0).mpr hχ))
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun θ _ ↦ ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (hc_pos k), abs_pow, abs_div,
        abs_of_pos hχ0]
      have hdiv : |Real.cos θ| / χ ≤ 1 / χ :=
        div_le_div_of_nonneg_right (Real.abs_cos_le_one θ) hχ0.le
      have hpow : (|Real.cos θ| / χ) ^ k ≤ (1 / χ) ^ k :=
        pow_le_pow_left₀ (by positivity) hdiv k
      have h1 : c k * (|Real.cos θ| / χ) ^ k ≤ (1 / χ) ^ k :=
        (mul_le_mul (hc_le k) hpow (by positivity) zero_le_one).trans_eq (one_mul _)
      exact (mul_le_mul (Real.abs_cos_le_one _) h1
        (mul_nonneg (hc_pos k).le (by positivity)) zero_le_one).trans_eq (one_mul _)
    · have hmem : Real.cos θ / χ ∈ Metric.eball (0 : ℝ) 1 := by
        rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
        have hlt : ‖Real.cos θ / χ‖ < 1 := by
          rw [Real.norm_eq_abs, abs_div, abs_of_pos hχ0, div_lt_one hχ0]
          exact (Real.abs_cos_le_one θ).trans_lt hχ
        exact_mod_cast hlt
      have hps := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1 / 2)).hasSum hmem
      simp only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq] at hps
      exact hps.mul_left (Real.cos ((m : ℝ) * θ))
  have hterm_eq : ∀ k, (∫ θ in (-Real.pi)..Real.pi, F k θ) =
      (c k / χ ^ k) * ∫ θ in (-Real.pi)..Real.pi, Real.cos ((m : ℝ) * θ) * (Real.cos θ) ^ k := by
    intro k
    rw [← intervalIntegral.integral_const_mul]
    congr 1 with θ
    dsimp [F]
    rw [div_pow]
    ring
  have hterm_nonneg : ∀ k, 0 ≤ ∫ θ in (-Real.pi)..Real.pi, F k θ := fun k ↦ by
    rw [hterm_eq k]
    exact mul_nonneg (div_nonneg (hc_pos k).le (pow_nonneg hχ0.le k))
      (integral_cos_int_mul_cos_pow_nonneg k (m : ℤ))
  have hterm_pos : 0 < ∫ θ in (-Real.pi)..Real.pi, F m θ := by
    rw [hterm_eq m]
    exact mul_pos (div_pos (hc_pos m) (pow_pos hχ0 m)) (integral_cos_nat_mul_cos_pow_self_pos m)
  have hpos_int : 0 < Real.sqrt (8 * χ) * legendreQHalf (m : ℤ) χ := by
    rw [hfactor, ← hsum.tsum_eq]
    exact hsum.summable.tsum_pos hterm_nonneg m hterm_pos
  exact pos_of_mul_pos_right hpos_int (by positivity)

/-- Non-negativity of $\mathfrak{Q}_{n - 1/2}(\chi)$ for every $n \in \mathbb{Z}$ and $\chi > 1$. -/
theorem legendreQHalf_nonneg (n : ℤ) {χ : ℝ} (hχ : 1 < χ) : 0 ≤ legendreQHalf n χ :=
  (legendreQHalf_pos n hχ).le

/-- Strict positivity of $\mathfrak{Q}_{n - 1/2}(1 + \delta^2)$ for $n \in \mathbb{Z}$ and
$\delta > 0$. -/
theorem legendreQHalf_one_add_sq_pos (n : ℤ) {δ : ℝ} (hδ : 0 < δ) :
    0 < legendreQHalf n (1 + δ ^ 2) := legendreQHalf_pos n (by linarith [sq_pos_of_pos hδ])

/-- Non-negativity of $\mathfrak{Q}_{n - 1/2}(1 + \delta^2)$ for $n \in \mathbb{Z}$ and
$\delta > 0$. -/
theorem legendreQHalf_one_add_sq_nonneg (n : ℤ) {δ : ℝ} (hδ : 0 < δ) :
    0 ≤ legendreQHalf n (1 + δ ^ 2) := (legendreQHalf_one_add_sq_pos n hδ).le

/-! ### Three-term recurrence relation on `(1, ∞)` -/

/-- Exact three-term recurrence relation for the half-integer toroidal Legendre functions:
$$(2n - 3)\,\mathfrak{Q}_{n - 5/2}(\chi) =
  4(n - 1)\chi\,\mathfrak{Q}_{n - 3/2}(\chi) - (2n - 1)\,\mathfrak{Q}_{n - 1/2}(\chi)$$
for all $n \in \mathbb{Z}$ and $\chi > 1$. -/
theorem legendreQHalf_three_term_recurrence (n : ℤ) {χ : ℝ} (hχ : 1 < χ) :
    (2 * (n : ℝ) - 3) * legendreQHalf (n - 2) χ =
      4 * ((n : ℝ) - 1) * χ * legendreQHalf (n - 1) χ -
        (2 * (n : ℝ) - 1) * legendreQHalf n χ := by
  let m : ℝ := (n : ℝ) - 1
  let g : ℝ → ℝ := fun θ ↦ Real.sin (m * θ) * Real.sqrt (χ - Real.cos θ)
  let g' : ℝ → ℝ := fun θ ↦
    m * Real.cos (m * θ) * Real.sqrt (χ - Real.cos θ) +
      Real.sin (m * θ) * (Real.sin θ / (2 * Real.sqrt (χ - Real.cos θ)))
  have hderiv : ∀ θ ∈ uIcc (-Real.pi) Real.pi, HasDerivAt g (g' θ) θ := by
    intro θ _
    have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (m * t)) (m * Real.cos (m * θ)) θ := by
      convert ((hasDerivAt_id' θ).const_mul m).sin using 1; ring
    have hsub : HasDerivAt (fun t : ℝ ↦ χ - Real.cos t) (Real.sin θ) θ := by
      convert (hasDerivAt_const θ χ).sub (Real.hasDerivAt_cos θ) using 1; ring
    have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (χ - Real.cos t))
        (Real.sin θ / (2 * Real.sqrt (χ - Real.cos θ))) θ :=
      ((Real.hasDerivAt_sqrt (sub_cos_pos hχ θ).ne').comp θ hsub).congr_deriv (by ring)
    exact hsin.mul hsqrt
  have hg'_cont : Continuous g' :=
    ((by fun_prop : Continuous fun θ : ℝ ↦ m * Real.cos (m * θ) * Real.sqrt (χ - Real.cos θ)).add
      ((by fun_prop : Continuous fun θ : ℝ ↦ Real.sin (m * θ)).mul
        (Continuous.div (by fun_prop) (by fun_prop) fun θ ↦
          (mul_pos two_pos (Real.sqrt_pos.mpr (sub_cos_pos hχ θ))).ne')))
  have hint0 : (∫ θ in (-Real.pi)..Real.pi, g' θ) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hg'_cont.intervalIntegrable _ _)]
    have hpi : Real.sin (m * Real.pi) = 0 := by
      rw [show m = ((n - 1 : ℤ) : ℝ) by push_cast; rfl, Real.sin_int_mul_pi]
    simp [g, hpi]
  have hint_fn (k : ℤ) : IntervalIntegrable
      (fun θ : ℝ ↦ Real.cos ((k : ℝ) * θ) / Real.sqrt (8 * (χ - Real.cos θ)))
      volume (-Real.pi) Real.pi :=
    (Continuous.div (by fun_prop) (by fun_prop) fun θ ↦
      (Real.sqrt_pos.mpr (eight_mul_sub_cos_pos hχ θ)).ne').intervalIntegrable _ _
  have hcomb :
      4 * ((n : ℝ) - 1) * χ * legendreQHalf (n - 1) χ -
        (2 * (n : ℝ) - 1) * legendreQHalf n χ -
        (2 * (n : ℝ) - 3) * legendreQHalf (n - 2) χ =
      Real.sqrt 2 * ∫ θ in (-Real.pi)..Real.pi, g' θ := by
    rw [legendreQHalf_def (n - 1), legendreQHalf_def n, legendreQHalf_def (n - 2),
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((hint_fn (n - 1)).const_mul _) ((hint_fn n).const_mul _),
      ← intervalIntegral.integral_sub
        (((hint_fn (n - 1)).const_mul _).sub ((hint_fn n).const_mul _))
        ((hint_fn (n - 2)).const_mul _)]
    congr 1 with θ
    have hA : 0 < χ - Real.cos θ := sub_cos_pos hχ θ
    have hsqrt8 : Real.sqrt (8 * (χ - Real.cos θ)) =
        2 * Real.sqrt 2 * Real.sqrt (χ - Real.cos θ) := by
      have hsqrt4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [show (8 : ℝ) * (χ - Real.cos θ) = 4 * (2 * (χ - Real.cos θ)) by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_mul zero_le_two, hsqrt4]
      ring
    have hcos_p : Real.cos ((n : ℝ) * θ) =
        Real.cos (m * θ) * Real.cos θ - Real.sin (m * θ) * Real.sin θ := by
      rw [show (n : ℝ) * θ = m * θ + θ by dsimp [m]; ring, Real.cos_add]
    have hcos_m : Real.cos (((n - 2 : ℤ) : ℝ) * θ) =
        Real.cos (m * θ) * Real.cos θ + Real.sin (m * θ) * Real.sin θ := by
      rw [show ((n - 2 : ℤ) : ℝ) * θ = m * θ - θ by push_cast; dsimp [m]; ring, Real.cos_sub]
    have hcos_0 : Real.cos (((n - 1 : ℤ) : ℝ) * θ) = Real.cos (m * θ) := by
      push_cast; rfl
    have hsq_A : Real.sqrt (χ - Real.cos θ) ^ 2 = χ - Real.cos θ := Real.sq_sqrt hA.le
    have hsq_2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hsA_ne : Real.sqrt (χ - Real.cos θ) ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
    have hs2_ne : Real.sqrt 2 ≠ 0 := by positivity
    dsimp [g']
    rw [hsqrt8, hcos_p, hcos_m, hcos_0]
    field_simp
    rw [hsq_A, hsq_2]
    dsimp [m]
    ring
  rw [hint0, mul_zero] at hcomb
  linarith

/-! ### Exact derivative, companion relation, and $C^\infty$-smoothness on `(1, ∞)` -/

private lemma hasDerivAt_legendreQHalf_integral (n : ℤ) {χ₀ : ℝ} (hχ₀ : 1 < χ₀) :
    HasDerivAt (legendreQHalf n)
      (∫ θ in (-Real.pi)..Real.pi,
        -Real.cos ((n : ℝ) * θ) /
          (2 * (χ₀ - Real.cos θ) * Real.sqrt (8 * (χ₀ - Real.cos θ)))) χ₀ := by
  let F : ℝ → ℝ → ℝ := fun χ θ ↦ Real.cos ((n : ℝ) * θ) / Real.sqrt (8 * (χ - Real.cos θ))
  let F' : ℝ → ℝ → ℝ := fun χ θ ↦
    -Real.cos ((n : ℝ) * θ) / (2 * (χ - Real.cos θ) * Real.sqrt (8 * (χ - Real.cos θ)))
  let c : ℝ := (1 + χ₀) / 2
  have hc : 1 < c := by dsimp [c]; linarith
  have hc_lt : c < χ₀ := by dsimp [c]; linarith
  let s : Set ℝ := Ioo c (χ₀ + 1)
  have hs : s ∈ 𝓝 χ₀ := Ioo_mem_nhds hc_lt (by linarith)
  have hF_cont : ∀ χ : ℝ, 1 < χ → Continuous (F χ) := fun χ hχ ↦
    Continuous.div (by fun_prop) (by fun_prop) fun θ ↦
      (Real.sqrt_pos.mpr (eight_mul_sub_cos_pos hχ θ)).ne'
  have hF'_cont : ∀ χ : ℝ, 1 < χ → Continuous (F' χ) := fun χ hχ ↦
    Continuous.div (by fun_prop) ((by fun_prop : Continuous fun θ ↦
      2 * (χ - Real.cos θ)).mul (by fun_prop)) fun θ ↦
      (mul_pos (mul_pos two_pos (sub_cos_pos hχ θ))
        (Real.sqrt_pos.mpr (eight_mul_sub_cos_pos hχ θ))).ne'
  have hF_meas : ∀ᶠ χ in 𝓝 χ₀,
      AEStronglyMeasurable (F χ) (volume.restrict (Ι (-Real.pi) Real.pi)) :=
    Filter.Eventually.mono hs fun χ hχ ↦ (hF_cont χ (hc.trans hχ.left)).aestronglyMeasurable
  have hF_int : IntervalIntegrable (F χ₀) volume (-Real.pi) Real.pi :=
    (hF_cont χ₀ hχ₀).intervalIntegrable _ _
  have hF'_meas : AEStronglyMeasurable (F' χ₀) (volume.restrict (Ι (-Real.pi) Real.pi)) :=
    (hF'_cont χ₀ hχ₀).aestronglyMeasurable
  let B : ℝ := (2 * (c - 1) * Real.sqrt (8 * (c - 1)))⁻¹
  have h_bound : ∀ᵐ θ ∂volume, θ ∈ Ι (-Real.pi) Real.pi → ∀ χ ∈ s, ‖F' χ θ‖ ≤ B := by
    refine Filter.Eventually.of_forall fun θ _ χ hχ ↦ ?_
    have hc1 : 0 < c - 1 := sub_pos.mpr hc
    have hlow : c - 1 ≤ χ - Real.cos θ := by linarith [hχ.left, Real.cos_le_one θ]
    have hsub_pos : 0 < χ - Real.cos θ := hc1.trans_le hlow
    have hden : 2 * (c - 1) * Real.sqrt (8 * (c - 1)) ≤
        2 * (χ - Real.cos θ) * Real.sqrt (8 * (χ - Real.cos θ)) := by
      gcongr
    have hden_pos : 0 < 2 * (χ - Real.cos θ) * Real.sqrt (8 * (χ - Real.cos θ)) := by positivity
    rw [Real.norm_eq_abs]
    dsimp [F', B]
    rw [abs_div, abs_neg, abs_of_pos hden_pos]
    calc |Real.cos ((n : ℝ) * θ)| / (2 * (χ - Real.cos θ) * Real.sqrt (8 * (χ - Real.cos θ)))
        ≤ 1 / (2 * (χ - Real.cos θ) * Real.sqrt (8 * (χ - Real.cos θ))) :=
          div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hden_pos.le
      _ ≤ (2 * (c - 1) * Real.sqrt (8 * (c - 1)))⁻¹ := by
          rw [one_div]; exact inv_anti₀ (by positivity) hden
  have h_diff : ∀ᵐ θ ∂volume, θ ∈ Ι (-Real.pi) Real.pi →
      ∀ χ ∈ s, HasDerivAt (fun x ↦ F x θ) (F' χ θ) χ := by
    refine Filter.Eventually.of_forall fun θ _ χ hχ ↦ ?_
    have hχ1 : 1 < χ := hc.trans hχ.left
    have hpos : 0 < 8 * (χ - Real.cos θ) := eight_mul_sub_cos_pos hχ1 θ
    have hlin : HasDerivAt (fun x : ℝ ↦ 8 * (x - Real.cos θ)) 8 χ := by
      convert ((hasDerivAt_id' χ).sub_const (Real.cos θ)).const_mul (8 : ℝ) using 1; ring
    have hsqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (8 * (x - Real.cos θ)))
        (1 / (2 * Real.sqrt (8 * (χ - Real.cos θ))) * 8) χ :=
      (Real.hasDerivAt_sqrt hpos.ne').comp χ hlin
    have hinv : HasDerivAt (fun x : ℝ ↦ (Real.sqrt (8 * (x - Real.cos θ)))⁻¹)
        (-(1 / (2 * Real.sqrt (8 * (χ - Real.cos θ))) * 8) /
          Real.sqrt (8 * (χ - Real.cos θ)) ^ 2) χ :=
      hsqrt.inv (Real.sqrt_pos.mpr hpos).ne'
    convert hinv.const_mul (Real.cos ((n : ℝ) * θ)) using 1
    · ext x; dsimp [F]; rw [div_eq_mul_inv]
    · dsimp [F']
      have hsq : Real.sqrt (8 * (χ - Real.cos θ)) ^ 2 = 8 * (χ - Real.cos θ) :=
        Real.sq_sqrt hpos.le
      have hs_ne : Real.sqrt (8 * (χ - Real.cos θ)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      have hsub_ne : χ - Real.cos θ ≠ 0 := (sub_cos_pos hχ1 θ).ne'
      rw [hsq]
      field_simp
  have hmain := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas
    hF_int hF'_meas h_bound intervalIntegrable_const h_diff).right
  convert hmain using 1
  ext χ
  exact legendreQHalf_def n χ

private lemma hasDerivAt_legendreQHalf_zero {χ : ℝ} (hχ : 1 < χ) :
    HasDerivAt (legendreQHalf 0)
      (((0 : ℝ) - 1 / 2) * (χ * legendreQHalf 0 χ - legendreQHalf (0 - 1) χ) / (χ ^ 2 - 1))
      χ := by
  have hχ2 : χ ^ 2 - 1 ≠ 0 := by nlinarith
  let h : ℝ → ℝ := fun θ ↦ Real.sin θ / Real.sqrt (8 * (χ - Real.cos θ))
  let h' : ℝ → ℝ := fun θ ↦
    (Real.cos θ * (χ - Real.cos θ) - (1 / 2 : ℝ) * Real.sin θ ^ 2) /
      ((χ - Real.cos θ) * Real.sqrt (8 * (χ - Real.cos θ)))
  have hderiv : ∀ θ ∈ uIcc (-Real.pi) Real.pi, HasDerivAt h (h' θ) θ := by
    intro θ _
    have hA : 0 < χ - Real.cos θ := sub_cos_pos hχ θ
    have h8 : 0 < 8 * (χ - Real.cos θ) := by linarith
    have hsub : HasDerivAt (fun t : ℝ ↦ 8 * (χ - Real.cos t)) (8 * Real.sin θ) θ := by
      convert ((hasDerivAt_const θ χ).sub (Real.hasDerivAt_cos θ)).const_mul (8 : ℝ) using 1
      ring
    have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (8 * (χ - Real.cos t)))
        (1 / (2 * Real.sqrt (8 * (χ - Real.cos θ))) * (8 * Real.sin θ)) θ :=
      (Real.hasDerivAt_sqrt h8.ne').comp θ hsub
    convert (Real.hasDerivAt_sin θ).div hsqrt (Real.sqrt_pos.mpr h8).ne' using 1
    have hsq : Real.sqrt (8 * (χ - Real.cos θ)) ^ 2 = 8 * (χ - Real.cos θ) := Real.sq_sqrt h8.le
    have hsq' : Real.sqrt ((χ - Real.cos θ) * 8) ^ 2 = 8 * (χ - Real.cos θ) := by
      rw [mul_comm, hsq]
    have hs_ne : Real.sqrt (8 * (χ - Real.cos θ)) ≠ 0 := (Real.sqrt_pos.mpr h8).ne'
    dsimp [h']
    field_simp
    rw [hsq']
    ring
  have hh'_cont : Continuous h' :=
    Continuous.div (by fun_prop)
      ((by fun_prop : Continuous fun θ : ℝ ↦ χ - Real.cos θ).mul (by fun_prop))
      fun θ ↦ (mul_pos (sub_cos_pos hχ θ)
        (Real.sqrt_pos.mpr (eight_mul_sub_cos_pos hχ θ))).ne'
  have hint0 : (∫ θ in (-Real.pi)..Real.pi, h' θ) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hh'_cont.intervalIntegrable _ _)]
    simp [h]
  let D0 : ℝ := ∫ θ in (-Real.pi)..Real.pi,
    -Real.cos ((0 : ℤ) * θ) / (2 * (χ - Real.cos θ) * Real.sqrt (8 * (χ - Real.cos θ)))
  have hc1 : IntervalIntegrable
      (fun θ : ℝ ↦ ((χ ^ 2 - 1) / 2) / ((χ - Real.cos θ) * Real.sqrt (8 * (χ - Real.cos θ))))
      volume (-Real.pi) Real.pi :=
    (Continuous.div continuous_const
      ((by fun_prop : Continuous fun θ : ℝ ↦ χ - Real.cos θ).mul (by fun_prop))
      fun θ ↦ (mul_pos (sub_cos_pos hχ θ)
        (Real.sqrt_pos.mpr (eight_mul_sub_cos_pos hχ θ))).ne').intervalIntegrable _ _
  have hc2 : IntervalIntegrable
      (fun θ : ℝ ↦ (χ - Real.cos θ) / (2 * Real.sqrt (8 * (χ - Real.cos θ))))
      volume (-Real.pi) Real.pi :=
    (Continuous.div (by fun_prop) (by fun_prop) fun θ ↦
      (mul_pos two_pos (Real.sqrt_pos.mpr (eight_mul_sub_cos_pos hχ θ))).ne').intervalIntegrable
      _ _
  have hh'_eq : ∀ θ : ℝ, h' θ =
      ((χ ^ 2 - 1) / 2) / ((χ - Real.cos θ) * Real.sqrt (8 * (χ - Real.cos θ))) -
        (χ - Real.cos θ) / (2 * Real.sqrt (8 * (χ - Real.cos θ))) := by
    intro θ
    have hA : 0 < χ - Real.cos θ := sub_cos_pos hχ θ
    have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    have hne1 : χ - Real.cos θ ≠ 0 := hA.ne'
    have hne2 : Real.sqrt (8 * (χ - Real.cos θ)) ≠ 0 :=
      (Real.sqrt_pos.mpr (eight_mul_sub_cos_pos hχ θ)).ne'
    dsimp [h']
    field_simp
    linarith [htrig]
  have hsplit : (∫ θ in (-Real.pi)..Real.pi, h' θ) =
      -(χ ^ 2 - 1) * D0 - (1 / 2) * (χ * legendreQHalf 0 χ - legendreQHalf 1 χ) := by
    simp_rw [hh'_eq]
    rw [intervalIntegral.integral_sub hc1 hc2]
    have hleft : (∫ θ in (-Real.pi)..Real.pi,
        ((χ ^ 2 - 1) / 2) / ((χ - Real.cos θ) * Real.sqrt (8 * (χ - Real.cos θ)))) =
        -(χ ^ 2 - 1) * D0 := by
      dsimp [D0]
      rw [← intervalIntegral.integral_const_mul]
      congr 1 with θ
      simp only [Int.cast_zero, zero_mul, Real.cos_zero]
      have hne1 : χ - Real.cos θ ≠ 0 := (sub_cos_pos hχ θ).ne'
      have hne2 : Real.sqrt (8 * (χ - Real.cos θ)) ≠ 0 :=
        (Real.sqrt_pos.mpr (eight_mul_sub_cos_pos hχ θ)).ne'
      field_simp
    have hright : (∫ θ in (-Real.pi)..Real.pi,
        (χ - Real.cos θ) / (2 * Real.sqrt (8 * (χ - Real.cos θ)))) =
        (1 / 2) * (χ * legendreQHalf 0 χ - legendreQHalf 1 χ) := by
      have hq0 : IntervalIntegrable (fun θ : ℝ ↦ (1 : ℝ) / Real.sqrt (8 * (χ - Real.cos θ)))
          volume (-Real.pi) Real.pi :=
        (Continuous.div continuous_const (by fun_prop) fun θ ↦
          (Real.sqrt_pos.mpr (eight_mul_sub_cos_pos hχ θ)).ne').intervalIntegrable _ _
      have hq1 : IntervalIntegrable (fun θ : ℝ ↦ Real.cos θ / Real.sqrt (8 * (χ - Real.cos θ)))
          volume (-Real.pi) Real.pi :=
        (Continuous.div (by fun_prop) (by fun_prop) fun θ ↦
          (Real.sqrt_pos.mpr (eight_mul_sub_cos_pos hχ θ)).ne').intervalIntegrable _ _
      rw [legendreQHalf_def 0, legendreQHalf_def 1, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub (by simpa using hq0.const_mul χ) (by simpa using hq1),
        ← intervalIntegral.integral_const_mul]
      congr 1 with θ
      simp only [Int.cast_zero, zero_mul, Real.cos_zero, Int.cast_one, one_mul]
      ring
    rw [hleft, hright]
  have hD0_val : D0 =
      ((0 : ℝ) - 1 / 2) * (χ * legendreQHalf 0 χ - legendreQHalf (0 - 1) χ) / (χ ^ 2 - 1) := by
    have hzero : -(χ ^ 2 - 1) * D0 - (1 / 2) * (χ * legendreQHalf 0 χ - legendreQHalf 1 χ) = 0 :=
      hsplit.symm.trans hint0
    have hneg : legendreQHalf (0 - 1) χ = legendreQHalf 1 χ := by
      rw [zero_sub, legendreQHalf_neg]
    rw [hneg]
    field_simp
    linarith
  exact hD0_val ▸ hasDerivAt_legendreQHalf_integral 0 hχ

private lemma hasDerivAt_legendreQHalf_one {χ : ℝ} (hχ : 1 < χ) :
    HasDerivAt (legendreQHalf 1)
      (((1 : ℝ) - 1 / 2) * (χ * legendreQHalf 1 χ - legendreQHalf (1 - 1) χ) / (χ ^ 2 - 1))
      χ := by
  have hχ2 : χ ^ 2 - 1 ≠ 0 := by nlinarith
  let D0 : ℝ := ∫ θ in (-Real.pi)..Real.pi,
    -Real.cos ((0 : ℤ) * θ) / (2 * (χ - Real.cos θ) * Real.sqrt (8 * (χ - Real.cos θ)))
  let D1 : ℝ := ∫ θ in (-Real.pi)..Real.pi,
    -Real.cos ((1 : ℤ) * θ) / (2 * (χ - Real.cos θ) * Real.sqrt (8 * (χ - Real.cos θ)))
  have hcD0 : IntervalIntegrable (fun θ : ℝ ↦
      -Real.cos ((0 : ℤ) * θ) / (2 * (χ - Real.cos θ) * Real.sqrt (8 * (χ - Real.cos θ))))
      volume (-Real.pi) Real.pi :=
    (Continuous.div (by fun_prop) ((by fun_prop : Continuous fun θ : ℝ ↦ 2 * (χ - Real.cos θ)).mul
      (by fun_prop)) fun θ ↦ (mul_pos (mul_pos two_pos (sub_cos_pos hχ θ))
        (Real.sqrt_pos.mpr (eight_mul_sub_cos_pos hχ θ))).ne').intervalIntegrable _ _
  have hcD1 : IntervalIntegrable (fun θ : ℝ ↦
      -Real.cos ((1 : ℤ) * θ) / (2 * (χ - Real.cos θ) * Real.sqrt (8 * (χ - Real.cos θ))))
      volume (-Real.pi) Real.pi :=
    (Continuous.div (by fun_prop) ((by fun_prop : Continuous fun θ : ℝ ↦ 2 * (χ - Real.cos θ)).mul
      (by fun_prop)) fun θ ↦ (mul_pos (mul_pos two_pos (sub_cos_pos hχ θ))
        (Real.sqrt_pos.mpr (eight_mul_sub_cos_pos hχ θ))).ne').intervalIntegrable _ _
  have hdiff : D1 - χ * D0 = (1 / 2) * legendreQHalf 0 χ := by
    dsimp [D1, D0]
    rw [legendreQHalf_def 0, ← intervalIntegral.integral_const_mul χ,
      ← intervalIntegral.integral_sub hcD1 (hcD0.const_mul χ),
      ← intervalIntegral.integral_const_mul (1 / 2 : ℝ)]
    congr 1 with θ
    have hne1 : χ - Real.cos θ ≠ 0 := (sub_cos_pos hχ θ).ne'
    have hne2 : Real.sqrt (8 * (χ - Real.cos θ)) ≠ 0 :=
      (Real.sqrt_pos.mpr (eight_mul_sub_cos_pos hχ θ)).ne'
    simp only [Int.cast_one, one_mul, Int.cast_zero, zero_mul, Real.cos_zero]
    field_simp
    ring
  have hD0_unique : D0 =
      ((0 : ℝ) - 1 / 2) * (χ * legendreQHalf 0 χ - legendreQHalf (0 - 1) χ) / (χ ^ 2 - 1) :=
    (hasDerivAt_legendreQHalf_integral 0 hχ).unique (hasDerivAt_legendreQHalf_zero hχ)
  have hneg : legendreQHalf (0 - 1) χ = legendreQHalf 1 χ := by
    rw [zero_sub, legendreQHalf_neg]
  rw [hneg] at hD0_unique
  have hD1_val : D1 =
      ((1 : ℝ) - 1 / 2) * (χ * legendreQHalf 1 χ - legendreQHalf (1 - 1) χ) / (χ ^ 2 - 1) := by
    rw [sub_self]
    have h1 : D1 = χ * D0 + (1 / 2) * legendreQHalf 0 χ := by linarith
    rw [h1, hD0_unique]
    field_simp
    ring
  exact hD1_val ▸ hasDerivAt_legendreQHalf_integral 1 hχ

private lemma two_mul_sub_one_mul_eq (m : ℤ) {χ : ℝ} (hχ : 1 < χ) :
    (2 * (m : ℝ) - 1) * (χ * legendreQHalf m χ - legendreQHalf (m - 1) χ) =
      (2 * (m : ℝ) + 1) * (legendreQHalf (m + 1) χ - χ * legendreQHalf m χ) := by
  have hrec := legendreQHalf_three_term_recurrence (m + 1) hχ
  push_cast at hrec
  rw [show (m + 1 - 2 : ℤ) = m - 1 by ring, show (m + 1 - 1 : ℤ) = m by ring] at hrec
  linarith

private lemma hasDerivAt_legendreQHalf_nat (k : ℕ) {χ : ℝ} (hχ : 1 < χ) :
    HasDerivAt (legendreQHalf (k : ℤ))
      (((k : ℝ) - 1 / 2) * (χ * legendreQHalf (k : ℤ) χ - legendreQHalf ((k : ℤ) - 1) χ) /
        (χ ^ 2 - 1)) χ := by
  induction k using Nat.strong_induction_on generalizing χ with
  | ind k ih =>
    rcases k with _ | _ | k
    · simpa using hasDerivAt_legendreQHalf_zero hχ
    · simpa using hasDerivAt_legendreQHalf_one hχ
    · let n : ℤ := ((k + 2 : ℕ) : ℤ)
      have hn_ne : 2 * (n : ℝ) - 1 ≠ 0 := by dsimp [n]; push_cast; linarith
      have hχ2 : χ ^ 2 - 1 ≠ 0 := by nlinarith
      have hih1 : HasDerivAt (legendreQHalf (n - 1))
          ((((n - 1 : ℤ) : ℝ) - 1 / 2) *
            (χ * legendreQHalf (n - 1) χ - legendreQHalf (n - 2) χ) / (χ ^ 2 - 1)) χ := by
        have := ih (k + 1) (by omega) hχ
        have hk1_int : ((k + 1 : ℕ) : ℤ) = n - 1 := by dsimp [n]; ring
        have hk1_real : ((k + 1 : ℕ) : ℝ) = ((n - 1 : ℤ) : ℝ) := by exact_mod_cast hk1_int
        rwa [hk1_int, hk1_real, show (n - 1 - 1 : ℤ) = n - 2 by ring] at this
      have hih2 : HasDerivAt (legendreQHalf (n - 2))
          ((((n - 2 : ℤ) : ℝ) - 1 / 2) *
            (χ * legendreQHalf (n - 2) χ - legendreQHalf (n - 3) χ) / (χ ^ 2 - 1)) χ := by
        have := ih k (by omega) hχ
        have hk_int : (k : ℤ) = n - 2 := by dsimp [n]; ring
        have hk_real : (k : ℝ) = ((n - 2 : ℤ) : ℝ) := by exact_mod_cast hk_int
        rwa [hk_int, hk_real, show (n - 2 - 1 : ℤ) = n - 3 by ring] at this
      let rhsFun : ℝ → ℝ := fun t ↦
        (4 * ((n : ℝ) - 1) * t * legendreQHalf (n - 1) t -
          (2 * (n : ℝ) - 3) * legendreQHalf (n - 2) t) / (2 * (n : ℝ) - 1)
      have hev : legendreQHalf n =ᶠ[𝓝 χ] rhsFun := by
        refine Filter.Eventually.mono (Ioi_mem_nhds hχ) fun t ht ↦ ?_
        have hrec := legendreQHalf_three_term_recurrence n ht
        dsimp [rhsFun]
        rw [eq_div_iff hn_ne]
        linarith
      have hrhs_deriv : HasDerivAt rhsFun
          ((4 * ((n : ℝ) - 1) * (1 * legendreQHalf (n - 1) χ +
            χ * ((((n - 1 : ℤ) : ℝ) - 1 / 2) *
              (χ * legendreQHalf (n - 1) χ - legendreQHalf (n - 2) χ) / (χ ^ 2 - 1))) -
            (2 * (n : ℝ) - 3) * ((((n - 2 : ℤ) : ℝ) - 1 / 2) *
              (χ * legendreQHalf (n - 2) χ - legendreQHalf (n - 3) χ) / (χ ^ 2 - 1))) /
            (2 * (n : ℝ) - 1)) χ := by
        have h1 : HasDerivAt (fun t : ℝ ↦ 4 * ((n : ℝ) - 1) * t * legendreQHalf (n - 1) t)
            ((4 * ((n : ℝ) - 1) * 1) * legendreQHalf (n - 1) χ +
              (4 * ((n : ℝ) - 1) * χ) * ((((n - 1 : ℤ) : ℝ) - 1 / 2) *
                (χ * legendreQHalf (n - 1) χ - legendreQHalf (n - 2) χ) / (χ ^ 2 - 1))) χ := by
          have hlin : HasDerivAt (fun t : ℝ ↦ 4 * ((n : ℝ) - 1) * t)
              (4 * ((n : ℝ) - 1) * 1) χ :=
            (hasDerivAt_id' χ).const_mul (4 * ((n : ℝ) - 1))
          exact hlin.mul hih1
        have h2 : HasDerivAt (fun t : ℝ ↦ (2 * (n : ℝ) - 3) * legendreQHalf (n - 2) t)
            ((2 * (n : ℝ) - 3) * ((((n - 2 : ℤ) : ℝ) - 1 / 2) *
              (χ * legendreQHalf (n - 2) χ - legendreQHalf (n - 3) χ) / (χ ^ 2 - 1))) χ :=
          hih2.const_mul (2 * (n : ℝ) - 3)
        convert (h1.sub h2).div_const (2 * (n : ℝ) - 1) using 2
        ring
      have hshift := two_mul_sub_one_mul_eq (n - 2) hχ
      rw [show (n - 2 - 1 : ℤ) = n - 3 by ring, show (n - 2 + 1 : ℤ) = n - 1 by ring] at hshift
      have hterm2 : (((n - 2 : ℤ) : ℝ) - 1 / 2) *
          (χ * legendreQHalf (n - 2) χ - legendreQHalf (n - 3) χ) =
          ((2 * (n : ℝ) - 3) / 2) * (legendreQHalf (n - 1) χ - χ * legendreQHalf (n - 2) χ) := by
        push_cast at hshift ⊢
        linarith
      have hrec := legendreQHalf_three_term_recurrence n hχ
      have hval_eq :
          (4 * ((n : ℝ) - 1) * (1 * legendreQHalf (n - 1) χ +
            χ * ((((n - 1 : ℤ) : ℝ) - 1 / 2) *
              (χ * legendreQHalf (n - 1) χ - legendreQHalf (n - 2) χ) / (χ ^ 2 - 1))) -
            (2 * (n : ℝ) - 3) * ((((n - 2 : ℤ) : ℝ) - 1 / 2) *
              (χ * legendreQHalf (n - 2) χ - legendreQHalf (n - 3) χ) / (χ ^ 2 - 1))) /
            (2 * (n : ℝ) - 1) =
          (((n : ℝ) - 1 / 2) * (χ * legendreQHalf n χ - legendreQHalf (n - 1) χ) /
            (χ ^ 2 - 1)) := by
        rw [hterm2, div_eq_div_iff hn_ne hχ2]
        have hc1 : ((((n - 1 : ℤ) : ℝ) - 1 / 2) *
            (χ * legendreQHalf (n - 1) χ - legendreQHalf (n - 2) χ) / (χ ^ 2 - 1)) *
            (χ ^ 2 - 1) =
            (((n - 1 : ℤ) : ℝ) - 1 / 2) *
              (χ * legendreQHalf (n - 1) χ - legendreQHalf (n - 2) χ) :=
          div_mul_cancel₀ _ hχ2
        have hc2 : (((2 * (n : ℝ) - 3) / 2 *
            (legendreQHalf (n - 1) χ - χ * legendreQHalf (n - 2) χ) / (χ ^ 2 - 1))) *
            (χ ^ 2 - 1) =
            (2 * (n : ℝ) - 3) / 2 *
              (legendreQHalf (n - 1) χ - χ * legendreQHalf (n - 2) χ) :=
          div_mul_cancel₀ _ hχ2
        rw [sub_mul, mul_assoc (4 * ((n : ℝ) - 1)), add_mul, mul_assoc χ, hc1,
          mul_assoc (2 * (n : ℝ) - 3), hc2]
        push_cast
        linear_combination -((2 * (n : ℝ) - 1) / 2) * χ * hrec
      rw [hval_eq] at hrhs_deriv
      exact hrhs_deriv.congr_of_eventuallyEq hev

/-- Exact first derivative of the half-integer toroidal Legendre function on $(1, \infty)$:
$$\frac{\mathrm{d}}{\mathrm{d}\chi} \mathfrak{Q}_{n - 1/2}(\chi) =
  \frac{(n - 1/2)\bigl(\chi\,\mathfrak{Q}_{n - 1/2}(\chi) - \mathfrak{Q}_{n - 3/2}(\chi)\bigr)}
    {\chi^2 - 1}$$
for every $n \in \mathbb{Z}$ and $\chi > 1$. -/
theorem hasDerivAt_legendreQHalf (n : ℤ) {χ : ℝ} (hχ : 1 < χ) :
    HasDerivAt (legendreQHalf n)
      (((n : ℝ) - 1 / 2) * (χ * legendreQHalf n χ - legendreQHalf (n - 1) χ) / (χ ^ 2 - 1))
      χ := by
  by_cases hn : 0 ≤ n
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    exact hasDerivAt_legendreQHalf_nat k hχ
  · have hpos : 0 ≤ -n := by omega
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hpos
    have hfun : legendreQHalf n = legendreQHalf (k : ℤ) := by
      ext t; rw [← hk, legendreQHalf_neg]
    have hderiv := hasDerivAt_legendreQHalf_nat k hχ
    rw [← hfun] at hderiv
    have hk_real : (k : ℝ) = ((-n : ℤ) : ℝ) := by exact_mod_cast hk.symm
    rw [hk_real] at hderiv
    have hshift := two_mul_sub_one_mul_eq (-n) hχ
    rw [show (-n - 1 : ℤ) = -(n + 1) by ring, show (-n + 1 : ℤ) = -(n - 1) by ring,
      legendreQHalf_neg, legendreQHalf_neg, legendreQHalf_neg] at hshift
    have hχ2 : χ ^ 2 - 1 ≠ 0 := by nlinarith
    have hval :
        (((-n : ℤ) : ℝ) - 1 / 2) * (χ * legendreQHalf n χ - legendreQHalf ((k : ℤ) - 1) χ) /
          (χ ^ 2 - 1) =
        ((n : ℝ) - 1 / 2) * (χ * legendreQHalf n χ - legendreQHalf (n - 1) χ) / (χ ^ 2 - 1) := by
      rw [← hk, show (-n - 1 : ℤ) = -(n + 1) by ring, legendreQHalf_neg]
      push_cast at hshift ⊢
      field_simp [hχ2]
      linarith
    rwa [hval] at hderiv

/-- Explicit `deriv` formula for `legendreQHalf` on $(1, \infty)$ for all $n \in \mathbb{Z}$. -/
theorem deriv_legendreQHalf (n : ℤ) {χ : ℝ} (hχ : 1 < χ) :
    deriv (legendreQHalf n) χ =
      ((n : ℝ) - 1 / 2) * (χ * legendreQHalf n χ - legendreQHalf (n - 1) χ) / (χ ^ 2 - 1) :=
  (hasDerivAt_legendreQHalf n hχ).deriv

/-- Canonical derivative-companion identity on $(1, \infty)$:
$\mathfrak{R}_n(\chi) = 2(\chi - 1)\,\frac{\mathrm{d}}{\mathrm{d}\chi}\mathfrak{Q}_{n - 1/2}(\chi)$
for all $n \in \mathbb{Z}$ and $\chi > 1$. -/
theorem legendreRAux_eq_two_mul_sub_one_mul_deriv (n : ℤ) {χ : ℝ} (hχ : 1 < χ) :
    legendreRAux n χ = 2 * (χ - 1) * deriv (legendreQHalf n) χ := by
  set m : ℕ := n.natAbs
  have hfun : legendreQHalf n = legendreQHalf (m : ℤ) := by
    ext t; exact (legendreQHalf_natAbs n t).symm
  rw [← legendreRAux_natAbs n χ, legendreRAux_natCast m χ, hfun, deriv_legendreQHalf (m : ℤ) hχ]
  have h1 : χ - 1 ≠ 0 := by linarith
  have h2 : χ + 1 ≠ 0 := by linarith
  have hfac : χ ^ 2 - 1 = (χ - 1) * (χ + 1) := by ring
  rw [hfac]
  field_simp
  push_cast
  ring

/-- Exact first derivative of $\mathfrak{Q}_{n - 1/2}$ expressed in terms of its companion
$\mathfrak{R}_n$: $\frac{\mathrm{d}}{\mathrm{d}\chi}\mathfrak{Q}_{n - 1/2}(\chi) =
\frac{\mathfrak{R}_n(\chi)}{2(\chi - 1)}$ for all $n \in \mathbb{Z}$ and $\chi > 1$. -/
theorem hasDerivAt_legendreQHalf_eq_legendreRAux (n : ℤ) {χ : ℝ} (hχ : 1 < χ) :
    HasDerivAt (legendreQHalf n) (legendreRAux n χ / (2 * (χ - 1))) χ := by
  have hd := hasDerivAt_legendreQHalf n hχ
  have heq : deriv (legendreQHalf n) χ = legendreRAux n χ / (2 * (χ - 1)) := by
    rw [legendreRAux_eq_two_mul_sub_one_mul_deriv n hχ, mul_div_cancel_left₀ _ (by linarith)]
  rwa [← hd.deriv, heq] at hd

/-- Explicit `deriv` formula in terms of `legendreRAux`:
$\frac{\mathrm{d}}{\mathrm{d}\chi}\mathfrak{Q}_{n - 1/2}(\chi) =
\frac{\mathfrak{R}_n(\chi)}{2(\chi - 1)}$ for all $n \in \mathbb{Z}$ and $\chi > 1$. -/
theorem deriv_legendreQHalf_eq_legendreRAux_div (n : ℤ) {χ : ℝ} (hχ : 1 < χ) :
    deriv (legendreQHalf n) χ = legendreRAux n χ / (2 * (χ - 1)) :=
  (hasDerivAt_legendreQHalf_eq_legendreRAux n hχ).deriv

/-- Higher-order smoothness of $\mathfrak{Q}_{n - 1/2}$ on $(1, \infty)$ for every
$n \in \mathbb{Z}$ and $m \in \mathbb{N} \cup \{\infty\}$. -/
theorem contDiffOn_legendreQHalf (n : ℤ) (m : ℕ∞) :
    ContDiffOn ℝ m (legendreQHalf n) (Ioi 1) := by
  have hnat : ∀ k : ℕ, ∀ n : ℤ, ContDiffOn ℝ (k : ℕ∞) (legendreQHalf n) (Ioi 1) := by
    intro k
    induction k with
    | zero =>
      intro n
      exact contDiffOn_zero.mpr (continuousOn_legendreQHalf n)
    | succ k ih =>
      intro n
      rw [show (((k + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) = (k : ℕ∞) + 1 by norm_cast,
        contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
      refine ⟨fun χ hχ ↦ (hasDerivAt_legendreQHalf n hχ).differentiableAt.differentiableWithinAt,
        by simp, ?_⟩
      refine ContDiffOn.congr ?_ fun χ hχ ↦ deriv_legendreQHalf n hχ
      exact (contDiffOn_const.mul
        ((contDiffOn_id.mul (ih n)).sub (ih (n - 1)))).div
        ((contDiffOn_id.pow 2).sub contDiffOn_const) fun χ hχ ↦ by nlinarith [mem_Ioi.mp hχ]
  exact contDiffOn_all_iff_nat.mpr (fun k ↦ hnat k n) m

end PaperLib.Analysis.SpecialFunctions

end
