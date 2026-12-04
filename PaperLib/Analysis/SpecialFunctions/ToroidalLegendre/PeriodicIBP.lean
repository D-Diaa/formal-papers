/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.ToroidalLegendre.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Half-Integer Toroidal Legendre Functions: Periodic Integration by Parts

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module establishes
explicit first-, second-, and third-order periodic integration-by-parts identities, a periodic
integration-by-parts identity for the first difference $\mathfrak{Q}_{n - 1/2} -
\mathfrak{Q}_{n - 3/2}$, and unified arbitrary-order periodic integration-by-parts bounds for
oscillatory integrals against trigonometric-rational toroidal kernels with denominator
$(\delta^2 + (1 - \cos y))^{m + 3/2}$.

## Main results

* `PaperLib.Analysis.SpecialFunctions.two_mul_sqrt_two_mul_legendreQHalf_eq_first_ibp`,
  `PaperLib.Analysis.SpecialFunctions.two_mul_sqrt_two_mul_legendreQHalf_eq_second_ibp`,
  `PaperLib.Analysis.SpecialFunctions.integral_cos_mul_sin_sq_div_rpow`,
  `PaperLib.Analysis.SpecialFunctions.two_mul_sqrt_two_mul_legendreQHalf_eq_third_ibp`,
  `PaperLib.Analysis.SpecialFunctions.two_mul_sqrt_two_mul_sub_legendreQHalf_eq`: explicit
  periodic integration-by-parts identities for $2\sqrt{2}\,\mathfrak{Q}_{n - 1/2}(1 + \delta^2)$,
  trigonometric-rational kernels, and the first difference.
* `PaperLib.Analysis.SpecialFunctions.integral_one_div_sq_add_one_sub_cos_rpow_three_halves_le`:
  fundamental $O(\delta^{-2})$ bound for $\int_{-\pi}^{\pi} (\delta^2 + (1 - \cos y))^{-3/2}\,dy$.
* `PaperLib.Analysis.SpecialFunctions.exists_abs_integral_sin_trig_div_rpow_le_of_one_le`,
  `PaperLib.Analysis.SpecialFunctions.exists_legendreQHalf_one_add_sq_le_pow_mul_cube`:
  arbitrary-order large-separation bounds $O(|n|^{-k}\delta^{-3})$ for $\delta \ge 1$.
* `PaperLib.Analysis.SpecialFunctions.exists_abs_integral_sin_trig_div_rpow_le_div_sq`,
  `PaperLib.Analysis.SpecialFunctions.exists_abs_integral_cos_trig_div_rpow_le_div_sq`: uniform
  all-$\delta$ arbitrary-order bounds $O(|n|^{-k}\delta^{-2})$ for $\delta > 0$ under the
  invariant $2m + k \le a + 2c$.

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

open MeasureTheory Set intervalIntegral
open scoped Interval

namespace PaperLib.Analysis.SpecialFunctions

/-! ### Periodic integration-by-parts identities -/

private lemma sq_add_one_sub_cos_pos {δ : ℝ} (hδ : 0 < δ) (y : ℝ) :
    0 < δ ^ 2 + (1 - Real.cos y) := by
  have := Real.cos_le_one y
  nlinarith

private lemma hasDerivAt_sq_add_one_sub_cos_rpow {δ : ℝ} (hδ : 0 < δ) (q y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (δ ^ 2 + (1 - Real.cos t)) ^ q)
      (q * Real.sin y * (δ ^ 2 + (1 - Real.cos y)) ^ (q - 1)) y := by
  have hinner : HasDerivAt (fun t : ℝ ↦ δ ^ 2 + (1 - Real.cos t)) (Real.sin y) y := by
    convert (hasDerivAt_const y (δ ^ 2)).add
      ((hasDerivAt_const y (1 : ℝ)).sub (Real.hasDerivAt_cos y)) using 1
    ring
  convert hinner.rpow_const (Or.inl (sq_add_one_sub_cos_pos hδ y).ne') using 1
  ring

private lemma continuous_sq_add_one_sub_cos_rpow {δ : ℝ} (hδ : 0 < δ) (q : ℝ) :
    Continuous fun y : ℝ ↦ (δ ^ 2 + (1 - Real.cos y)) ^ q :=
  Continuous.rpow_const (by fun_prop) fun y ↦ Or.inl (sq_add_one_sub_cos_pos hδ y).ne'

private lemma intervalIntegrable_div_sq_add_one_sub_cos_rpow {g : ℝ → ℝ} (hg : Continuous g)
    {δ : ℝ} (hδ : 0 < δ) (q a b : ℝ) :
    IntervalIntegrable (fun y : ℝ ↦ g y / (δ ^ 2 + (1 - Real.cos y)) ^ q) volume a b :=
  (Continuous.div hg (continuous_sq_add_one_sub_cos_rpow hδ q) fun y ↦
    (Real.rpow_pos_of_pos (sq_add_one_sub_cos_pos hδ y) q).ne').intervalIntegrable a b

private lemma integral_cos_int_mul_eq_neg_div_integral_sin_mul_deriv {f f' : ℝ → ℝ}
    (hf : ∀ y ∈ uIcc (-Real.pi) Real.pi, HasDerivAt f (f' y) y)
    (hf' : Continuous f') (hper : f (-Real.pi) = f Real.pi) {n : ℤ} (hn : n ≠ 0) :
    (∫ y in (-Real.pi)..Real.pi, Real.cos ((n : ℝ) * y) * f y) =
      -(1 / (n : ℝ)) * ∫ y in (-Real.pi)..Real.pi, Real.sin ((n : ℝ) * y) * f' y := by
  have hne : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hv : ∀ y ∈ uIcc (-Real.pi) Real.pi,
      HasDerivAt (fun t : ℝ ↦ Real.sin ((n : ℝ) * t) / (n : ℝ)) (Real.cos ((n : ℝ) * y)) y :=
    fun y _ ↦ by
      convert (((hasDerivAt_id' y).const_mul (n : ℝ)).sin).div_const (n : ℝ) using 1
      rw [mul_one, mul_div_cancel_right₀ _ hne]
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hf hv
    (hf'.intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _)
  rw [show (∫ y in (-Real.pi)..Real.pi, Real.cos ((n : ℝ) * y) * f y) =
      ∫ y in (-Real.pi)..Real.pi, f y * Real.cos ((n : ℝ) * y) by congr 1 with y; ring,
    hibp, hper, mul_neg, Real.sin_neg, Real.sin_int_mul_pi, neg_zero, zero_div, mul_zero,
    sub_self, zero_sub, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
  congr 1 with y
  ring

private lemma integral_sin_int_mul_eq_div_integral_cos_mul_deriv {f f' : ℝ → ℝ}
    (hf : ∀ y ∈ uIcc (-Real.pi) Real.pi, HasDerivAt f (f' y) y)
    (hf' : Continuous f') (hper : f (-Real.pi) = f Real.pi) {n : ℤ} (hn : n ≠ 0) :
    (∫ y in (-Real.pi)..Real.pi, Real.sin ((n : ℝ) * y) * f y) =
      (1 / (n : ℝ)) * ∫ y in (-Real.pi)..Real.pi, Real.cos ((n : ℝ) * y) * f' y := by
  have hne : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hv : ∀ y ∈ uIcc (-Real.pi) Real.pi,
      HasDerivAt (fun t : ℝ ↦ -Real.cos ((n : ℝ) * t) / (n : ℝ)) (Real.sin ((n : ℝ) * y)) y :=
    fun y _ ↦ by
      convert (((hasDerivAt_id' y).const_mul (n : ℝ)).cos.neg).div_const (n : ℝ) using 1
      rw [mul_one, neg_mul, neg_neg, mul_div_cancel_right₀ _ hne]
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hf hv
    (hf'.intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _)
  rw [show (∫ y in (-Real.pi)..Real.pi, Real.sin ((n : ℝ) * y) * f y) =
      ∫ y in (-Real.pi)..Real.pi, f y * Real.sin ((n : ℝ) * y) by congr 1 with y; ring,
    hibp, hper, mul_neg, Real.cos_neg, sub_self, zero_sub,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
  congr 1 with y
  ring

/-- First periodic integration-by-parts identity for
$2\sqrt{2}\,\mathfrak{Q}_{n - 1/2}(1 + \delta^2)$ valid for all $n \neq 0$ and $\delta > 0$. -/
theorem two_mul_sqrt_two_mul_legendreQHalf_eq_first_ibp {n : ℤ} (hn : n ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) :
    2 * Real.sqrt 2 * legendreQHalf n (1 + δ ^ 2) =
      1 / (2 * (n : ℝ)) * ∫ y in (-Real.pi)..Real.pi,
        Real.sin ((n : ℝ) * y) * Real.sin y / (δ ^ 2 + (1 - Real.cos y)) ^ (3 / 2 : ℝ) := by
  rw [two_mul_sqrt_two_mul_legendreQHalf_one_add_sq n hδ.ne']
  have h_eq : (fun y : ℝ ↦ Real.cos ((n : ℝ) * y) / Real.sqrt (δ ^ 2 + (1 - Real.cos y))) =
      fun y : ℝ ↦ Real.cos ((n : ℝ) * y) * (δ ^ 2 + (1 - Real.cos y)) ^ (-1 / 2 : ℝ) := by
    ext y
    rw [div_eq_mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg (sq_add_one_sub_cos_pos hδ y).le,
      neg_div]
  simp_rw [h_eq]
  have hf : ∀ y ∈ uIcc (-Real.pi) Real.pi,
      HasDerivAt (fun t : ℝ ↦ (δ ^ 2 + (1 - Real.cos t)) ^ (-1 / 2 : ℝ))
        ((-1 / 2 : ℝ) * Real.sin y * (δ ^ 2 + (1 - Real.cos y)) ^ (-3 / 2 : ℝ)) y :=
    fun y _ ↦ by
      convert hasDerivAt_sq_add_one_sub_cos_rpow hδ (-1 / 2) y using 2; norm_num
  have hf' : Continuous
      (fun y : ℝ ↦ (-1 / 2 : ℝ) * Real.sin y * (δ ^ 2 + (1 - Real.cos y)) ^ (-3 / 2 : ℝ)) := by
    have := continuous_sq_add_one_sub_cos_rpow hδ (-3 / 2); fun_prop
  rw [integral_cos_int_mul_eq_neg_div_integral_sin_mul_deriv hf hf' (by simp [Real.cos_neg]) hn,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  congr 1 with y
  rw [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num,
    Real.rpow_neg (sq_add_one_sub_cos_pos hδ y).le]
  ring

/-- Second periodic integration-by-parts identity for
$2\sqrt{2}\,\mathfrak{Q}_{n - 1/2}(1 + \delta^2)$ valid for all $n \neq 0$ and $\delta > 0$. -/
theorem two_mul_sqrt_two_mul_legendreQHalf_eq_second_ibp {n : ℤ} (hn : n ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) :
    2 * Real.sqrt 2 * legendreQHalf n (1 + δ ^ 2) =
      1 / (2 * (n : ℝ) ^ 2) * (∫ y in (-Real.pi)..Real.pi,
        Real.cos ((n : ℝ) * y) * Real.cos y / (δ ^ 2 + (1 - Real.cos y)) ^ (3 / 2 : ℝ)) -
      3 / (4 * (n : ℝ) ^ 2) * (∫ y in (-Real.pi)..Real.pi,
        Real.cos ((n : ℝ) * y) * Real.sin y ^ 2 / (δ ^ 2 + (1 - Real.cos y)) ^ (5 / 2 : ℝ)) := by
  rw [two_mul_sqrt_two_mul_legendreQHalf_eq_first_ibp hn hδ]
  have h_eq : (fun y : ℝ ↦
      Real.sin ((n : ℝ) * y) * Real.sin y / (δ ^ 2 + (1 - Real.cos y)) ^ (3 / 2 : ℝ)) =
      fun y : ℝ ↦ Real.sin ((n : ℝ) * y) *
        (Real.sin y * (δ ^ 2 + (1 - Real.cos y)) ^ (-3 / 2 : ℝ)) := by
    ext y
    rw [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num,
      Real.rpow_neg (sq_add_one_sub_cos_pos hδ y).le]
    ring
  simp_rw [h_eq]
  let g' : ℝ → ℝ := fun y ↦
    Real.cos y * (δ ^ 2 + (1 - Real.cos y)) ^ (-3 / 2 : ℝ) +
      Real.sin y * ((-3 / 2 : ℝ) * Real.sin y * (δ ^ 2 + (1 - Real.cos y)) ^ (-5 / 2 : ℝ))
  have hg : ∀ y ∈ uIcc (-Real.pi) Real.pi,
      HasDerivAt (fun t : ℝ ↦ Real.sin t * (δ ^ 2 + (1 - Real.cos t)) ^ (-3 / 2 : ℝ))
        (g' y) y := fun y _ ↦ (Real.hasDerivAt_sin y).mul <| by
    convert hasDerivAt_sq_add_one_sub_cos_rpow hδ (-3 / 2) y using 2; norm_num
  have hg' : Continuous g' := by
    have := continuous_sq_add_one_sub_cos_rpow hδ (-3 / 2)
    have := continuous_sq_add_one_sub_cos_rpow hδ (-5 / 2)
    fun_prop
  rw [integral_sin_int_mul_eq_div_integral_cos_mul_deriv hg hg' (by simp) hn]
  have hc1 := intervalIntegrable_div_sq_add_one_sub_cos_rpow
    (by fun_prop : Continuous fun y : ℝ ↦ Real.cos ((n : ℝ) * y) * Real.cos y)
    hδ (3 / 2) (-Real.pi) Real.pi
  have hc2 := intervalIntegrable_div_sq_add_one_sub_cos_rpow
    (by fun_prop : Continuous fun y : ℝ ↦ Real.cos ((n : ℝ) * y) * Real.sin y ^ 2)
    hδ (5 / 2) (-Real.pi) Real.pi
  rw [← mul_assoc, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul (1 / (2 * (n : ℝ) ^ 2)),
    ← intervalIntegral.integral_const_mul (3 / (4 * (n : ℝ) ^ 2)),
    ← intervalIntegral.integral_sub (hc1.const_mul _) (hc2.const_mul _)]
  congr 1 with y
  dsimp [g']
  rw [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num,
    show (-5 / 2 : ℝ) = -(5 / 2 : ℝ) by norm_num,
    Real.rpow_neg (sq_add_one_sub_cos_pos hδ y).le,
    Real.rpow_neg (sq_add_one_sub_cos_pos hδ y).le]
  ring

/-- Integration-by-parts identity for
$\int_{-\pi}^{\pi} \frac{\cos(ny)\sin^2 y}{(\delta^2 + (1 - \cos y))^q}\,dy$ for $n \neq 0$,
$\delta > 0$, and $q \in \mathbb{R}$. -/
theorem integral_cos_mul_sin_sq_div_rpow {n : ℤ} (hn : n ≠ 0) {δ : ℝ} (hδ : 0 < δ) (q : ℝ) :
    (∫ y in (-Real.pi)..Real.pi,
        Real.cos ((n : ℝ) * y) * Real.sin y ^ 2 / (δ ^ 2 + (1 - Real.cos y)) ^ q) =
      -(2 / (n : ℝ)) * (∫ y in (-Real.pi)..Real.pi,
        Real.sin ((n : ℝ) * y) * Real.sin y * Real.cos y /
          (δ ^ 2 + (1 - Real.cos y)) ^ q) +
      (q / (n : ℝ)) * (∫ y in (-Real.pi)..Real.pi,
        Real.sin ((n : ℝ) * y) * Real.sin y ^ 3 /
          (δ ^ 2 + (1 - Real.cos y)) ^ (q + 1)) := by
  have h_eq : (fun y : ℝ ↦
      Real.cos ((n : ℝ) * y) * Real.sin y ^ 2 / (δ ^ 2 + (1 - Real.cos y)) ^ q) =
      fun y : ℝ ↦ Real.cos ((n : ℝ) * y) *
        (Real.sin y ^ 2 * (δ ^ 2 + (1 - Real.cos y)) ^ (-q)) := by
    ext y; rw [Real.rpow_neg (sq_add_one_sub_cos_pos hδ y).le]; ring
  simp_rw [h_eq]
  let f' : ℝ → ℝ := fun y ↦
    (2 * Real.sin y * Real.cos y) * (δ ^ 2 + (1 - Real.cos y)) ^ (-q) +
      Real.sin y ^ 2 * (-q * Real.sin y * (δ ^ 2 + (1 - Real.cos y)) ^ (-q - 1))
  have hf : ∀ y ∈ uIcc (-Real.pi) Real.pi,
      HasDerivAt (fun t : ℝ ↦ Real.sin t ^ 2 * (δ ^ 2 + (1 - Real.cos t)) ^ (-q))
        (f' y) y := fun y _ ↦ by
    have hsin2 : HasDerivAt (fun t : ℝ ↦ Real.sin t ^ 2) (2 * Real.sin y * Real.cos y) y := by
      convert (Real.hasDerivAt_sin y).pow 2 using 1; ring
    exact hsin2.mul (hasDerivAt_sq_add_one_sub_cos_rpow hδ (-q) y)
  have hf' : Continuous f' := by
    have := continuous_sq_add_one_sub_cos_rpow hδ (-q)
    have := continuous_sq_add_one_sub_cos_rpow hδ (-q - 1)
    fun_prop
  rw [integral_cos_int_mul_eq_neg_div_integral_sin_mul_deriv hf hf' (by simp [Real.cos_neg]) hn]
  have hc1 := intervalIntegrable_div_sq_add_one_sub_cos_rpow
    (by fun_prop : Continuous fun y : ℝ ↦ Real.sin ((n : ℝ) * y) * Real.sin y * Real.cos y)
    hδ q (-Real.pi) Real.pi
  have hc2 := intervalIntegrable_div_sq_add_one_sub_cos_rpow
    (by fun_prop : Continuous fun y : ℝ ↦ Real.sin ((n : ℝ) * y) * Real.sin y ^ 3)
    hδ (q + 1) (-Real.pi) Real.pi
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul (-(2 / (n : ℝ))),
    ← intervalIntegral.integral_const_mul (q / (n : ℝ)),
    ← intervalIntegral.integral_add (hc1.const_mul _) (hc2.const_mul _)]
  congr 1 with y
  dsimp [f']
  rw [show -q - 1 = -(q + 1) by ring, Real.rpow_neg (sq_add_one_sub_cos_pos hδ y).le,
    Real.rpow_neg (sq_add_one_sub_cos_pos hδ y).le]
  ring

/-- Third periodic integration-by-parts identity for
$2\sqrt{2}\,\mathfrak{Q}_{n - 1/2}(1 + \delta^2)$ valid for all $n \neq 0$ and $\delta > 0$. -/
theorem two_mul_sqrt_two_mul_legendreQHalf_eq_third_ibp {n : ℤ} (hn : n ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) :
    2 * Real.sqrt 2 * legendreQHalf n (1 + δ ^ 2) =
      1 / (2 * (n : ℝ) ^ 3) * (∫ y in (-Real.pi)..Real.pi,
        Real.sin ((n : ℝ) * y) * Real.sin y / (δ ^ 2 + (1 - Real.cos y)) ^ (3 / 2 : ℝ)) +
      3 / (4 * (n : ℝ) ^ 3) * (∫ y in (-Real.pi)..Real.pi,
        Real.sin ((n : ℝ) * y) * Real.cos y * Real.sin y /
          (δ ^ 2 + (1 - Real.cos y)) ^ (5 / 2 : ℝ)) +
      3 / (2 * (n : ℝ) ^ 3) * (∫ y in (-Real.pi)..Real.pi,
        Real.sin ((n : ℝ) * y) * Real.sin y * Real.cos y /
          (δ ^ 2 + (1 - Real.cos y)) ^ (5 / 2 : ℝ)) -
      15 / (8 * (n : ℝ) ^ 3) * (∫ y in (-Real.pi)..Real.pi,
        Real.sin ((n : ℝ) * y) * Real.sin y ^ 3 /
          (δ ^ 2 + (1 - Real.cos y)) ^ (7 / 2 : ℝ)) := by
  have hcos : (∫ y in (-Real.pi)..Real.pi,
      Real.cos ((n : ℝ) * y) * Real.cos y / (δ ^ 2 + (1 - Real.cos y)) ^ (3 / 2 : ℝ)) =
      (1 / (n : ℝ)) * (∫ y in (-Real.pi)..Real.pi,
        Real.sin ((n : ℝ) * y) * Real.sin y / (δ ^ 2 + (1 - Real.cos y)) ^ (3 / 2 : ℝ)) +
      (3 / (2 * (n : ℝ))) * (∫ y in (-Real.pi)..Real.pi,
        Real.sin ((n : ℝ) * y) * Real.cos y * Real.sin y /
          (δ ^ 2 + (1 - Real.cos y)) ^ (5 / 2 : ℝ)) := by
    have h_eq : (fun y : ℝ ↦
        Real.cos ((n : ℝ) * y) * Real.cos y / (δ ^ 2 + (1 - Real.cos y)) ^ (3 / 2 : ℝ)) =
        fun y : ℝ ↦ Real.cos ((n : ℝ) * y) *
          (Real.cos y * (δ ^ 2 + (1 - Real.cos y)) ^ (-3 / 2 : ℝ)) := by
      ext y
      rw [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num,
        Real.rpow_neg (sq_add_one_sub_cos_pos hδ y).le]
      ring
    simp_rw [h_eq]
    let f' : ℝ → ℝ := fun y ↦
      -Real.sin y * (δ ^ 2 + (1 - Real.cos y)) ^ (-3 / 2 : ℝ) +
        Real.cos y * ((-3 / 2 : ℝ) * Real.sin y * (δ ^ 2 + (1 - Real.cos y)) ^ (-5 / 2 : ℝ))
    have hf : ∀ y ∈ uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun t : ℝ ↦ Real.cos t * (δ ^ 2 + (1 - Real.cos t)) ^ (-3 / 2 : ℝ))
          (f' y) y := fun y _ ↦ (Real.hasDerivAt_cos y).mul <| by
      convert hasDerivAt_sq_add_one_sub_cos_rpow hδ (-3 / 2) y using 2; norm_num
    have hf' : Continuous f' := by
      have := continuous_sq_add_one_sub_cos_rpow hδ (-3 / 2)
      have := continuous_sq_add_one_sub_cos_rpow hδ (-5 / 2)
      fun_prop
    rw [integral_cos_int_mul_eq_neg_div_integral_sin_mul_deriv hf hf' (by simp [Real.cos_neg]) hn]
    have hc1 := intervalIntegrable_div_sq_add_one_sub_cos_rpow
      (by fun_prop : Continuous fun y : ℝ ↦ Real.sin ((n : ℝ) * y) * Real.sin y)
      hδ (3 / 2) (-Real.pi) Real.pi
    have hc2 := intervalIntegrable_div_sq_add_one_sub_cos_rpow
      (by fun_prop : Continuous fun y : ℝ ↦ Real.sin ((n : ℝ) * y) * Real.cos y * Real.sin y)
      hδ (5 / 2) (-Real.pi) Real.pi
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul (1 / (n : ℝ)),
      ← intervalIntegral.integral_const_mul (3 / (2 * (n : ℝ))),
      ← intervalIntegral.integral_add (hc1.const_mul _) (hc2.const_mul _)]
    congr 1 with y
    dsimp [f']
    rw [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num,
      show (-5 / 2 : ℝ) = -(5 / 2 : ℝ) by norm_num,
      Real.rpow_neg (sq_add_one_sub_cos_pos hδ y).le,
      Real.rpow_neg (sq_add_one_sub_cos_pos hδ y).le]
    ring
  rw [two_mul_sqrt_two_mul_legendreQHalf_eq_second_ibp hn hδ, hcos,
    integral_cos_mul_sin_sq_div_rpow hn hδ (5 / 2), show (5 / 2 : ℝ) + 1 = 7 / 2 by norm_num]
  ring

/-- Periodic integration-by-parts identity for the first difference
$2\sqrt{2}\,n(\mathfrak{Q}_{n - 1/2}(1 + \delta^2) - \mathfrak{Q}_{n - 3/2}(1 + \delta^2))$
valid for all $n \in \mathbb{Z}$ and $\delta > 0$. -/
theorem two_mul_sqrt_two_mul_sub_legendreQHalf_eq (n : ℤ) {δ : ℝ} (hδ : 0 < δ) :
    2 * Real.sqrt 2 * (n : ℝ) *
        (legendreQHalf n (1 + δ ^ 2) - legendreQHalf (n - 1) (1 + δ ^ 2)) =
      -(2 * Real.sqrt 2 * legendreQHalf (n - 1) (1 + δ ^ 2)) +
        (1 / 2 : ℝ) * (∫ θ in (-Real.pi)..Real.pi,
          Real.cos ((n : ℝ) * θ) * Real.sin θ ^ 2 /
            (δ ^ 2 + (1 - Real.cos θ)) ^ (3 / 2 : ℝ)) +
        (1 / 2 : ℝ) * (∫ θ in (-Real.pi)..Real.pi,
          Real.sin ((n : ℝ) * θ) * (1 - Real.cos θ) * Real.sin θ /
            (δ ^ 2 + (1 - Real.cos θ)) ^ (3 / 2 : ℝ)) := by
  have hc (m : ℤ) : IntervalIntegrable
      (fun θ ↦ Real.cos ((m : ℝ) * θ) / Real.sqrt (δ ^ 2 + (1 - Real.cos θ)))
      volume (-Real.pi) Real.pi :=
    (Continuous.div (by fun_prop) (by fun_prop)
      fun θ ↦ (Real.sqrt_pos.mpr (sq_add_one_sub_cos_pos hδ θ)).ne').intervalIntegrable _ _
  have h_lhs : 2 * Real.sqrt 2 * (n : ℝ) *
        (legendreQHalf n (1 + δ ^ 2) - legendreQHalf (n - 1) (1 + δ ^ 2)) +
      2 * Real.sqrt 2 * legendreQHalf (n - 1) (1 + δ ^ 2) =
      ∫ θ in (-Real.pi)..Real.pi,
        (δ ^ 2 + (1 - Real.cos θ)) ^ (-1 / 2 : ℝ) *
          ((n : ℝ) * Real.cos ((n : ℝ) * θ) -
            ((n - 1 : ℤ) : ℝ) * Real.cos (((n - 1 : ℤ) : ℝ) * θ)) := by
    rw [show 2 * Real.sqrt 2 * (n : ℝ) *
          (legendreQHalf n (1 + δ ^ 2) - legendreQHalf (n - 1) (1 + δ ^ 2)) =
        (n : ℝ) * (2 * Real.sqrt 2 * legendreQHalf n (1 + δ ^ 2)) -
          (n : ℝ) * (2 * Real.sqrt 2 * legendreQHalf (n - 1) (1 + δ ^ 2)) by ring,
      two_mul_sqrt_two_mul_legendreQHalf_one_add_sq n hδ.ne',
      two_mul_sqrt_two_mul_legendreQHalf_one_add_sq (n - 1) hδ.ne',
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((hc n).const_mul _) ((hc (n - 1)).const_mul _),
      ← intervalIntegral.integral_add (((hc n).const_mul _).sub ((hc (n - 1)).const_mul _))
        (hc (n - 1))]
    congr 1 with θ
    rw [div_eq_mul_inv (Real.cos _), div_eq_mul_inv (Real.cos _), Real.sqrt_eq_rpow,
      ← Real.rpow_neg (sq_add_one_sub_cos_pos hδ θ).le, ← neg_div]
    push_cast
    ring
  have hu : ∀ θ ∈ uIcc (-Real.pi) Real.pi,
      HasDerivAt (fun t : ℝ ↦ (δ ^ 2 + (1 - Real.cos t)) ^ (-1 / 2 : ℝ))
        ((-1 / 2 : ℝ) * Real.sin θ * (δ ^ 2 + (1 - Real.cos θ)) ^ (-3 / 2 : ℝ)) θ :=
    fun θ _ ↦ by
      convert hasDerivAt_sq_add_one_sub_cos_rpow hδ (-1 / 2) θ using 2; norm_num
  have hv : ∀ θ ∈ uIcc (-Real.pi) Real.pi,
      HasDerivAt (fun t : ℝ ↦ Real.sin ((n : ℝ) * t) - Real.sin (((n - 1 : ℤ) : ℝ) * t))
        ((n : ℝ) * Real.cos ((n : ℝ) * θ) -
          ((n - 1 : ℤ) : ℝ) * Real.cos (((n - 1 : ℤ) : ℝ) * θ)) θ := fun θ _ ↦ by
    convert (((hasDerivAt_id' θ).const_mul (n : ℝ)).sin).sub
      (((hasDerivAt_id' θ).const_mul ((n - 1 : ℤ) : ℝ)).sin) using 1; ring
  have hu' : Continuous
      (fun θ : ℝ ↦ (-1 / 2 : ℝ) * Real.sin θ * (δ ^ 2 + (1 - Real.cos θ)) ^ (-3 / 2 : ℝ)) := by
    have := continuous_sq_add_one_sub_cos_rpow hδ (-3 / 2); fun_prop
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    (hu'.intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _)
  simp only [mul_neg, Real.sin_neg, Real.sin_int_mul_pi, neg_zero, sub_self, mul_zero,
    zero_sub] at hibp
  rw [hibp] at h_lhs
  have hc3 := intervalIntegrable_div_sq_add_one_sub_cos_rpow
    (by fun_prop : Continuous fun θ : ℝ ↦ Real.cos ((n : ℝ) * θ) * Real.sin θ ^ 2)
    hδ (3 / 2) (-Real.pi) Real.pi
  have hc4 := intervalIntegrable_div_sq_add_one_sub_cos_rpow
    (by fun_prop : Continuous fun θ : ℝ ↦ Real.sin ((n : ℝ) * θ) * (1 - Real.cos θ) * Real.sin θ)
    hδ (3 / 2) (-Real.pi) Real.pi
  have h_rhs :
      -(∫ x in (-Real.pi)..Real.pi,
          (-1 / 2 : ℝ) * Real.sin x * (δ ^ 2 + (1 - Real.cos x)) ^ (-3 / 2 : ℝ) *
            (Real.sin ((n : ℝ) * x) - Real.sin (((n - 1 : ℤ) : ℝ) * x))) =
        (1 / 2 : ℝ) * (∫ θ in (-Real.pi)..Real.pi,
          Real.cos ((n : ℝ) * θ) * Real.sin θ ^ 2 / (δ ^ 2 + (1 - Real.cos θ)) ^ (3 / 2 : ℝ)) +
        (1 / 2 : ℝ) * (∫ θ in (-Real.pi)..Real.pi,
          Real.sin ((n : ℝ) * θ) * (1 - Real.cos θ) * Real.sin θ /
            (δ ^ 2 + (1 - Real.cos θ)) ^ (3 / 2 : ℝ)) := by
    rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul (1 / 2 : ℝ),
      ← intervalIntegral.integral_const_mul (1 / 2 : ℝ),
      ← intervalIntegral.integral_add (hc3.const_mul _) (hc4.const_mul _)]
    congr 1 with θ
    have htrig : Real.sin (((n - 1 : ℤ) : ℝ) * θ) =
        Real.sin ((n : ℝ) * θ) * Real.cos θ - Real.cos ((n : ℝ) * θ) * Real.sin θ := by
      push_cast; rw [sub_mul, one_mul, Real.sin_sub]
    rw [htrig, show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num,
      Real.rpow_neg (sq_add_one_sub_cos_pos hδ θ).le]
    ring
  linarith

/-! ### Unified arbitrary-order periodic integration-by-parts bounds -/

private noncomputable def toroidalKernel (a b c m : ℕ) (δ y : ℝ) : ℝ :=
  Real.sin y ^ a * Real.cos y ^ b * (1 - Real.cos y) ^ c *
    (δ ^ 2 + (1 - Real.cos y)) ^ (-(m : ℝ) - 3 / 2 : ℝ)

private noncomputable def toroidalKernelDeriv (a b c m : ℕ) (δ y : ℝ) : ℝ :=
  (a : ℝ) * toroidalKernel (a - 1) (b + 1) c m δ y -
    (b : ℝ) * toroidalKernel (a + 1) (b - 1) c m δ y +
    (c : ℝ) * toroidalKernel (a + 1) b (c - 1) m δ y -
    ((m : ℝ) + 3 / 2) * toroidalKernel (a + 1) b c (m + 1) δ y

private lemma continuous_toroidalKernel {δ : ℝ} (hδ : 0 < δ) (a b c m : ℕ) :
    Continuous (toroidalKernel a b c m δ) :=
  (((by fun_prop : Continuous fun y : ℝ ↦ Real.sin y ^ a).mul (by fun_prop)).mul
    (by fun_prop)).mul (continuous_sq_add_one_sub_cos_rpow hδ _)

private lemma toroidalKernel_neg_pi (a b c m : ℕ) (δ : ℝ) :
    toroidalKernel a b c m δ (-Real.pi) = toroidalKernel a b c m δ Real.pi := by
  simp [toroidalKernel, Real.sin_neg, Real.sin_pi, Real.cos_neg, Real.cos_pi]

private lemma hasDerivAt_toroidalKernel {δ : ℝ} (hδ : 0 < δ) (a b c m : ℕ) (y : ℝ) :
    HasDerivAt (toroidalKernel a b c m δ) (toroidalKernelDeriv a b c m δ y) y := by
  have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin t ^ a)
      ((a : ℝ) * Real.sin y ^ (a - 1) * Real.cos y) y := by
    cases a with
    | zero => simpa using hasDerivAt_const y (1 : ℝ)
    | succ k => convert (Real.hasDerivAt_sin y).pow (k + 1) using 1
  have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos t ^ b)
      (-(b : ℝ) * Real.cos y ^ (b - 1) * Real.sin y) y := by
    cases b with
    | zero => simpa using hasDerivAt_const y (1 : ℝ)
    | succ k =>
      convert (Real.hasDerivAt_cos y).pow (k + 1) using 1
      rw [Nat.add_sub_cancel]; ring
  have h1c : HasDerivAt (fun t : ℝ ↦ (1 - Real.cos t) ^ c)
      ((c : ℝ) * (1 - Real.cos y) ^ (c - 1) * Real.sin y) y := by
    have hsub : HasDerivAt (fun t : ℝ ↦ 1 - Real.cos t) (Real.sin y) y := by
      convert (hasDerivAt_const y (1 : ℝ)).sub (Real.hasDerivAt_cos y) using 1; ring
    cases c with
    | zero => simpa using hasDerivAt_const y (1 : ℝ)
    | succ k => convert hsub.pow (k + 1) using 1
  have hrpow := hasDerivAt_sq_add_one_sub_cos_rpow hδ (-(m : ℝ) - 3 / 2 : ℝ) y
  convert ((hsin.mul hcos).mul h1c).mul hrpow using 1
  · rfl
  · have hexp : -(m : ℝ) - 3 / 2 - 1 = -((m + 1 : ℕ) : ℝ) - 3 / 2 := by push_cast; ring
    simp only [toroidalKernelDeriv, toroidalKernel, Pi.mul_apply, hexp, pow_succ]
    ring

private noncomputable def toroidalIBPConst (B : ℕ → ℕ → ℕ → ℕ → ℝ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℝ
  | 0, a, b, c, m => B a b c m
  | k + 1, a, b, c, m =>
    (a : ℝ) * toroidalIBPConst B k (a - 1) (b + 1) c m +
      (b : ℝ) * toroidalIBPConst B k (a + 1) (b - 1) c m +
      (c : ℝ) * toroidalIBPConst B k (a + 1) b (c - 1) m +
      ((m : ℝ) + 3 / 2) * toroidalIBPConst B k (a + 1) b c (m + 1)

private lemma toroidalIBPConst_nonneg {B : ℕ → ℕ → ℕ → ℕ → ℝ}
    (hB : ∀ a b c m, 0 ≤ B a b c m) (k a b c m : ℕ) :
    0 ≤ toroidalIBPConst B k a b c m := by
  induction k generalizing a b c m with
  | zero => exact hB a b c m
  | succ k ih =>
    simp only [toroidalIBPConst]
    have := ih (a - 1) (b + 1) c m
    have := ih (a + 1) (b - 1) c m
    have := ih (a + 1) b (c - 1) m
    have := ih (a + 1) b c (m + 1)
    positivity

private lemma abs_integral_toroidalKernel_le_of_invariant
    (P : ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (hstep : ∀ k a b c m, P (k + 1) a b c m →
      (a ≠ 0 → P k (a - 1) (b + 1) c m) ∧ P k (a + 1) (b - 1) c m ∧
      (c ≠ 0 → P k (a + 1) b (c - 1) m) ∧ P k (a + 1) b c (m + 1))
    {B : ℕ → ℕ → ℕ → ℕ → ℝ} {δ M : ℝ} (hδ : 0 < δ)
    (hbase : ∀ a b c m, P 0 a b c m → ∀ g : ℝ → ℝ, Continuous g → (∀ y, |g y| ≤ 1) →
      |∫ y in (-Real.pi)..Real.pi, g y * toroidalKernel a b c m δ y| ≤ B a b c m * M)
    {n : ℤ} (hn : n ≠ 0) :
    ∀ k a b c m, P k a b c m → ∀ s : Bool,
      |∫ y in (-Real.pi)..Real.pi,
          (if s then Real.sin ((n : ℝ) * y) else Real.cos ((n : ℝ) * y)) *
            toroidalKernel a b c m δ y| ≤
        toroidalIBPConst B k a b c m * M / |(n : ℝ)| ^ k := by
  have hn_pos : 0 < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
  intro k
  induction k with
  | zero =>
    intro a b c m hP s
    cases s <;> simp only [↓reduceIte, Bool.false_eq_true, toroidalIBPConst, pow_zero, div_one]
    · exact hbase a b c m hP _ (by fun_prop) (fun _ ↦ Real.abs_cos_le_one _)
    · exact hbase a b c m hP _ (by fun_prop) (fun _ ↦ Real.abs_sin_le_one _)
  | succ k ih =>
    intro a b c m hP s
    have hderiv : ∀ y ∈ uIcc (-Real.pi) Real.pi,
        HasDerivAt (toroidalKernel a b c m δ) (toroidalKernelDeriv a b c m δ y) y :=
      fun y _ ↦ hasDerivAt_toroidalKernel hδ a b c m y
    have hc_deriv : Continuous (toroidalKernelDeriv a b c m δ) := by
      unfold toroidalKernelDeriv
      have := continuous_toroidalKernel hδ (a - 1) (b + 1) c m
      have := continuous_toroidalKernel hδ (a + 1) (b - 1) c m
      have := continuous_toroidalKernel hδ (a + 1) b (c - 1) m
      have := continuous_toroidalKernel hδ (a + 1) b c (m + 1)
      fun_prop
    have hst := hstep k a b c m hP
    let g : ℝ → ℝ := fun y ↦ if !s then Real.sin ((n : ℝ) * y) else Real.cos ((n : ℝ) * y)
    have hg : Continuous g := by
      cases s <;> simp only [g, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true] <;>
        fun_prop
    have hibp : |∫ y in (-Real.pi)..Real.pi,
          (if s then Real.sin ((n : ℝ) * y) else Real.cos ((n : ℝ) * y)) *
            toroidalKernel a b c m δ y| =
        (1 / |(n : ℝ)|) * |∫ y in (-Real.pi)..Real.pi, g y * toroidalKernelDeriv a b c m δ y| := by
      cases s <;> simp only [g, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true]
      · rw [integral_cos_int_mul_eq_neg_div_integral_sin_mul_deriv hderiv hc_deriv
          (toroidalKernel_neg_pi a b c m δ) hn, abs_mul, abs_neg, abs_div, abs_one]
      · rw [integral_sin_int_mul_eq_div_integral_cos_mul_deriv hderiv hc_deriv
          (toroidalKernel_neg_pi a b c m δ) hn, abs_mul, abs_div, abs_one]
    have hi (a' b' c' m' : ℕ) : IntervalIntegrable
        (fun y : ℝ ↦ g y * toroidalKernel a' b' c' m' δ y) volume (-Real.pi) Real.pi :=
      (hg.mul (continuous_toroidalKernel hδ a' b' c' m')).intervalIntegrable _ _
    have hexpand : (∫ y in (-Real.pi)..Real.pi, g y * toroidalKernelDeriv a b c m δ y) =
        (a : ℝ) * (∫ y in (-Real.pi)..Real.pi, g y * toroidalKernel (a - 1) (b + 1) c m δ y) -
        (b : ℝ) * (∫ y in (-Real.pi)..Real.pi, g y * toroidalKernel (a + 1) (b - 1) c m δ y) +
        (c : ℝ) * (∫ y in (-Real.pi)..Real.pi, g y * toroidalKernel (a + 1) b (c - 1) m δ y) -
        ((m : ℝ) + 3 / 2) *
          (∫ y in (-Real.pi)..Real.pi, g y * toroidalKernel (a + 1) b c (m + 1) δ y) := by
      have h1 := (hi (a - 1) (b + 1) c m).const_mul (a : ℝ)
      have h2 := (hi (a + 1) (b - 1) c m).const_mul (b : ℝ)
      have h3 := (hi (a + 1) b (c - 1) m).const_mul (c : ℝ)
      have h4 := (hi (a + 1) b c (m + 1)).const_mul ((m : ℝ) + 3 / 2)
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub h1 h2, ← intervalIntegral.integral_add (h1.sub h2) h3,
        ← intervalIntegral.integral_sub ((h1.sub h2).add h3) h4]
      congr 1 with y; simp only [toroidalKernelDeriv]; ring
    have h1 :
        |(a : ℝ) * ∫ y in (-Real.pi)..Real.pi, g y * toroidalKernel (a - 1) (b + 1) c m δ y| ≤
        (a : ℝ) * (toroidalIBPConst B k (a - 1) (b + 1) c m * M / |(n : ℝ)| ^ k) := by
      rcases eq_or_ne a 0 with rfl | ha; · simp
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg a)]
      exact mul_le_mul_of_nonneg_left (ih _ _ _ _ (hst.1 ha) (!s)) (Nat.cast_nonneg a)
    have h2 :
        |(b : ℝ) * ∫ y in (-Real.pi)..Real.pi, g y * toroidalKernel (a + 1) (b - 1) c m δ y| ≤
        (b : ℝ) * (toroidalIBPConst B k (a + 1) (b - 1) c m * M / |(n : ℝ)| ^ k) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg b)]
      exact mul_le_mul_of_nonneg_left (ih _ _ _ _ hst.2.1 (!s)) (Nat.cast_nonneg b)
    have h3 :
        |(c : ℝ) * ∫ y in (-Real.pi)..Real.pi, g y * toroidalKernel (a + 1) b (c - 1) m δ y| ≤
        (c : ℝ) * (toroidalIBPConst B k (a + 1) b (c - 1) m * M / |(n : ℝ)| ^ k) := by
      rcases eq_or_ne c 0 with rfl | hc; · simp
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg c)]
      exact mul_le_mul_of_nonneg_left (ih _ _ _ _ (hst.2.2.1 hc) (!s)) (Nat.cast_nonneg c)
    have h4 : |((m : ℝ) + 3 / 2) *
        ∫ y in (-Real.pi)..Real.pi, g y * toroidalKernel (a + 1) b c (m + 1) δ y| ≤
        ((m : ℝ) + 3 / 2) * (toroidalIBPConst B k (a + 1) b c (m + 1) * M / |(n : ℝ)| ^ k) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (ih _ _ _ _ hst.2.2.2 (!s)) (by positivity)
    have htri : |∫ y in (-Real.pi)..Real.pi, g y * toroidalKernelDeriv a b c m δ y| ≤
        toroidalIBPConst B (k + 1) a b c m * M / |(n : ℝ)| ^ k := by
      rw [hexpand]
      have h4tri : ∀ x₁ x₂ x₃ x₄ : ℝ, |x₁ - x₂ + x₃ - x₄| ≤ |x₁| + |x₂| + |x₃| + |x₄| := by
        intro x₁ x₂ x₃ x₄
        have := abs_add_le (x₁ - x₂ + x₃) (-x₄); have := abs_add_le (x₁ - x₂) x₃
        have := abs_add_le x₁ (-x₂); simp only [abs_neg, ← sub_eq_add_neg] at *; linarith
      refine (h4tri _ _ _ _).trans ?_
      have hrew : toroidalIBPConst B (k + 1) a b c m * M / |(n : ℝ)| ^ k =
          (a : ℝ) * (toroidalIBPConst B k (a - 1) (b + 1) c m * M / |(n : ℝ)| ^ k) +
          (b : ℝ) * (toroidalIBPConst B k (a + 1) (b - 1) c m * M / |(n : ℝ)| ^ k) +
          (c : ℝ) * (toroidalIBPConst B k (a + 1) b (c - 1) m * M / |(n : ℝ)| ^ k) +
          ((m : ℝ) + 3 / 2) *
            (toroidalIBPConst B k (a + 1) b c (m + 1) * M / |(n : ℝ)| ^ k) := by
        simp only [toroidalIBPConst]; ring
      rw [hrew]; linarith
    rw [hibp]
    exact (mul_le_mul_of_nonneg_left htri (by positivity)).trans_eq (by rw [pow_succ']; ring)

private lemma toroidalKernel_eq_div {δ : ℝ} (hδ : 0 < δ) (a b c m : ℕ) (y : ℝ) :
    toroidalKernel a b c m δ y =
      Real.sin y ^ a * Real.cos y ^ b * (1 - Real.cos y) ^ c /
        (δ ^ 2 + (1 - Real.cos y)) ^ ((m : ℝ) + 3 / 2) := by
  rw [toroidalKernel, show (-(m : ℝ) - 3 / 2 : ℝ) = -((m : ℝ) + 3 / 2) by ring,
    Real.rpow_neg (sq_add_one_sub_cos_pos hδ y).le, ← div_eq_mul_inv]

/-- Arbitrary-order periodic integration-by-parts bound for sine oscillatory integrals against
trigonometric-rational toroidal kernels at large separation $\delta \ge 1$. -/
theorem exists_abs_integral_sin_trig_div_rpow_le_of_one_le (k a b c m : ℕ) :
    ∃ C > 0, ∀ n : ℤ, n ≠ 0 → ∀ δ : ℝ, 1 ≤ δ →
      |∫ y in (-Real.pi)..Real.pi,
        Real.sin ((n : ℝ) * y) *
          (Real.sin y ^ a * Real.cos y ^ b * (1 - Real.cos y) ^ c /
            (δ ^ 2 + (1 - Real.cos y)) ^ ((m : ℝ) + 3 / 2))| ≤
        C / (|(n : ℝ)| ^ k * δ ^ 3) := by
  let B : ℕ → ℕ → ℕ → ℕ → ℝ := fun _ _ c _ ↦ 2 * Real.pi * (2 : ℝ) ^ c
  refine ⟨toroidalIBPConst B k a b c m + 1,
    by linarith [toroidalIBPConst_nonneg (B := B) (fun _ _ _ _ ↦ by positivity) k a b c m],
    fun n hn δ hδ ↦ ?_⟩
  have hδ0 : 0 < δ := by positivity
  simp_rw [← toroidalKernel_eq_div hδ0]
  have h := abs_integral_toroidalKernel_le_of_invariant
    (P := fun _ _ _ _ _ ↦ True)
    (fun _ _ _ _ _ _ ↦ ⟨fun _ ↦ trivial, trivial, fun _ ↦ trivial, trivial⟩)
    (B := B) (M := 1 / δ ^ 3) hδ0
    (fun a b c m _ g hg hg_le ↦ ?_) hn k a b c m trivial true
  · simp only [↓reduceIte] at h
    exact (h.trans_eq (by ring)).trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
  · have hint : IntervalIntegrable (fun y : ℝ ↦ |g y * toroidalKernel a b c m δ y|)
        volume (-Real.pi) Real.pi :=
      (hg.mul (continuous_toroidalKernel hδ0 a b c m)).abs.intervalIntegrable _ _
    have h1 := intervalIntegral.abs_integral_le_integral_abs
      (μ := volume) (a := -Real.pi) (b := Real.pi)
      (f := fun y ↦ g y * toroidalKernel a b c m δ y) (by linarith [Real.pi_pos])
    have h2 : (∫ y in (-Real.pi)..Real.pi, |g y * toroidalKernel a b c m δ y|) ≤
        ∫ _ in (-Real.pi)..Real.pi, ((2 : ℝ) ^ c * (1 / δ ^ 3)) := by
      refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) hint
        intervalIntegrable_const fun y _ ↦ ?_
      have hD_ge_sq : δ ^ 2 ≤ δ ^ 2 + (1 - Real.cos y) := by linarith [Real.cos_le_one y]
      have hD_ge_one : 1 ≤ δ ^ 2 + (1 - Real.cos y) := by nlinarith
      have h1c0 : 0 ≤ 1 - Real.cos y := by linarith [Real.cos_le_one y]
      have htrig : |Real.sin y ^ a * Real.cos y ^ b * (1 - Real.cos y) ^ c| ≤ (2 : ℝ) ^ c := by
        rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_nonneg (pow_nonneg h1c0 c)]
        have hs : |Real.sin y| ^ a * |Real.cos y| ^ b ≤ 1 := by
          simpa using mul_le_mul (pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one y))
            (pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one y)) (by positivity) zero_le_one
        have hc : (1 - Real.cos y) ^ c ≤ (2 : ℝ) ^ c :=
          pow_le_pow_left₀ h1c0 (by linarith [Real.neg_one_le_cos y]) c
        nlinarith [pow_nonneg h1c0 c]
      have hrpow : (δ ^ 2 + (1 - Real.cos y)) ^ (-(m : ℝ) - 3 / 2 : ℝ) ≤ 1 / δ ^ 3 := by
        have hle1 : (δ ^ 2 + (1 - Real.cos y)) ^ (-(m : ℝ) - 3 / 2 : ℝ) ≤
            (δ ^ 2 + (1 - Real.cos y)) ^ (-3 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hD_ge_one
            (by linarith [Nat.cast_nonneg (α := ℝ) m])
        refine hle1.trans ?_
        rw [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num, Real.rpow_neg (by positivity), ← one_div]
        refine one_div_le_one_div_of_le (by positivity) ?_
        have h3 : δ ^ 3 = (δ ^ 2) ^ (3 / 2 : ℝ) := by
          rw [show (δ ^ 2 : ℝ) = δ ^ (2 : ℝ) by norm_num, ← Real.rpow_mul hδ0.le]; norm_num
        rw [h3]
        exact Real.rpow_le_rpow (by positivity) hD_ge_sq (by norm_num)
      rw [abs_mul, toroidalKernel, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      exact (mul_le_mul (hg_le y) (mul_le_mul htrig hrpow (Real.rpow_nonneg (by positivity) _)
        (by positivity)) (by positivity) zero_le_one).trans_eq (one_mul _)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_neg_eq_add, ← two_mul] at h2
    exact (h1.trans h2).trans_eq (by dsimp [B]; ring)

/-- Arbitrary-order iterated periodic integration-by-parts bound for
$\mathfrak{Q}_{n - 1/2}(1 + \delta^2)$ at large separation $\delta \ge 1$: for every
$k \in \mathbb{N}$, there exists $C > 0$ such that
$\mathfrak{Q}_{n - 1/2}(1 + \delta^2) \le \frac{C}{|n|^{k + 1} \delta^3}$ for all $n \neq 0$ and
$\delta \ge 1$. -/
theorem exists_legendreQHalf_one_add_sq_le_pow_mul_cube (k : ℕ) :
    ∃ C > 0, ∀ n : ℤ, n ≠ 0 → ∀ δ : ℝ, 1 ≤ δ →
      legendreQHalf n (1 + δ ^ 2) ≤ C / (|(n : ℝ)| ^ (k + 1) * δ ^ 3) := by
  obtain ⟨C, hC, hbd⟩ := exists_abs_integral_sin_trig_div_rpow_le_of_one_le k 1 0 0 0
  refine ⟨C / (4 * Real.sqrt 2), by positivity, fun n hn δ hδ ↦ ?_⟩
  have hδ0 : 0 < δ := by positivity
  have hn_pos : 0 < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
  have h2s2 : 0 < 2 * Real.sqrt 2 := by positivity
  have habs : 2 * Real.sqrt 2 * legendreQHalf n (1 + δ ^ 2) =
      (1 / (2 * |(n : ℝ)|)) * |∫ y in (-Real.pi)..Real.pi,
        Real.sin ((n : ℝ) * y) * (Real.sin y / (δ ^ 2 + (1 - Real.cos y)) ^ (3 / 2 : ℝ))| := by
    have := congr_arg abs (two_mul_sqrt_two_mul_legendreQHalf_eq_first_ibp hn hδ0)
    rw [abs_of_nonneg (mul_nonneg h2s2.le (legendreQHalf_one_add_sq_nonneg n hδ0)),
      abs_mul, abs_div, abs_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
    rw [this]; congr 3 with y; ring
  have hspec := hbd n hn δ hδ
  simp only [pow_one, pow_zero, mul_one, Nat.cast_zero, zero_add] at hspec
  have hmul : 2 * Real.sqrt 2 * legendreQHalf n (1 + δ ^ 2) ≤
      2 * Real.sqrt 2 * ((C / (4 * Real.sqrt 2)) / (|(n : ℝ)| ^ (k + 1) * δ ^ 3)) := by
    rw [habs]
    refine (mul_le_mul_of_nonneg_left hspec (by positivity)).trans_eq ?_
    have hs2 : Real.sqrt 2 ≠ 0 := by positivity
    rw [pow_succ']
    field_simp
    ring
  exact le_of_mul_le_mul_left hmul h2s2

/-- Fundamental bound $\int_{-\pi}^{\pi} \frac{dy}{(\delta^2 + (1 - \cos y))^{3/2}} \le
\frac{2(\pi^2 / 2)^{3/2}}{\delta^2}$ valid for all $\delta > 0$. -/
theorem integral_one_div_sq_add_one_sub_cos_rpow_three_halves_le {δ : ℝ} (hδ : 0 < δ) :
    (∫ y in (-Real.pi)..Real.pi, 1 / (δ ^ 2 + (1 - Real.cos y)) ^ (3 / 2 : ℝ)) ≤
      2 * (Real.pi ^ 2 / 2) ^ (3 / 2 : ℝ) / δ ^ 2 := by
  have hc1 := intervalIntegrable_div_sq_add_one_sub_cos_rpow (g := fun _ ↦ 1) continuous_const
    hδ (3 / 2) (-Real.pi) Real.pi
  have hc2 : IntervalIntegrable
      (fun y : ℝ ↦ (Real.pi ^ 2 / 2) ^ (3 / 2 : ℝ) * (1 / (δ ^ 2 + y ^ 2) ^ (3 / 2 : ℝ)))
      volume (-Real.pi) Real.pi :=
    (Continuous.div continuous_const
      (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity))
      fun _ ↦ (Real.rpow_pos_of_pos (by positivity) _).ne').intervalIntegrable _ _ |>.const_mul _
  have hmono : (∫ y in (-Real.pi)..Real.pi, 1 / (δ ^ 2 + (1 - Real.cos y)) ^ (3 / 2 : ℝ)) ≤
      (Real.pi ^ 2 / 2) ^ (3 / 2 : ℝ) *
        ∫ y in (-Real.pi)..Real.pi, 1 / (δ ^ 2 + y ^ 2) ^ (3 / 2 : ℝ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) hc1 hc2 fun y hy ↦ ?_
    have hcos := Real.cos_le_one_sub_mul_cos_sq (abs_le.mpr hy)
    have hfrac : 2 / Real.pi ^ 2 ≤ 1 :=
      (div_le_one (by positivity)).mpr (by nlinarith [Real.two_le_pi])
    have hlow : 2 / Real.pi ^ 2 * (δ ^ 2 + y ^ 2) ≤ δ ^ 2 + (1 - Real.cos y) := by
      nlinarith [sq_nonneg δ]
    have hpos1 : 0 < δ ^ 2 + y ^ 2 := by positivity
    have hpos2 : 0 < 2 / Real.pi ^ 2 * (δ ^ 2 + y ^ 2) := by positivity
    refine (one_div_le_one_div_of_le (Real.rpow_pos_of_pos hpos2 _)
      (Real.rpow_le_rpow hpos2.le hlow (by norm_num : (0 : ℝ) ≤ 3 / 2))).trans_eq ?_
    rw [Real.mul_rpow (by positivity) hpos1.le, ← one_div_mul_one_div,
      Real.div_rpow (by positivity) (by positivity),
      Real.div_rpow (by positivity) (by positivity), one_div_div]
  have h_eval : (∫ y in (-Real.pi)..Real.pi, 1 / (δ ^ 2 + y ^ 2) ^ (3 / 2 : ℝ)) ≤ 2 / δ ^ 2 := by
    have hderiv : ∀ y ∈ uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun t : ℝ ↦ (t / Real.sqrt (δ ^ 2 + t ^ 2)) / δ ^ 2)
          (1 / (δ ^ 2 + y ^ 2) ^ (3 / 2 : ℝ)) y := fun y _ ↦ by
      have hpos : 0 < δ ^ 2 + y ^ 2 := by positivity
      have h_eq : (fun t : ℝ ↦ t / Real.sqrt (δ ^ 2 + t ^ 2)) =
          fun t : ℝ ↦ t * (δ ^ 2 + t ^ 2) ^ (-1 / 2 : ℝ) := by
        ext t; rw [div_eq_mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity), neg_div]
      have hd1 : HasDerivAt (fun t : ℝ ↦ t / Real.sqrt (δ ^ 2 + t ^ 2))
          (δ ^ 2 / (δ ^ 2 + y ^ 2) ^ (3 / 2 : ℝ)) y := by
        rw [h_eq]
        have hinner : HasDerivAt (fun t : ℝ ↦ δ ^ 2 + t ^ 2) (0 + 2 * y) y :=
          (hasDerivAt_const y (δ ^ 2)).add (by simpa using hasDerivAt_pow 2 y)
        convert (hasDerivAt_id' y).mul (hinner.rpow_const (Or.inl hpos.ne')) using 1
        have hsplit : (δ ^ 2 + y ^ 2) ^ (-1 / 2 : ℝ) =
            (δ ^ 2 + y ^ 2) * (δ ^ 2 + y ^ 2) ^ (-3 / 2 : ℝ) := by
          rw [show (-1 / 2 : ℝ) = 1 + (-3 / 2 : ℝ) by norm_num, Real.rpow_add hpos, Real.rpow_one]
        rw [show (-1 / 2 - 1 : ℝ) = -3 / 2 by norm_num, hsplit,
          show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num, Real.rpow_neg hpos.le]
        ring
      convert hd1.div_const (δ ^ 2) using 1
      rw [div_right_comm, div_self (sq_pos_of_pos hδ).ne']
    have hint : IntervalIntegrable (fun y : ℝ ↦ 1 / (δ ^ 2 + y ^ 2) ^ (3 / 2 : ℝ))
        volume (-Real.pi) Real.pi :=
      (Continuous.div continuous_const
        (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity))
        fun _ ↦ (Real.rpow_pos_of_pos (by positivity) _).ne').intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, neg_sq, neg_div, neg_div,
      sub_neg_eq_add, ← two_mul, mul_div_assoc']
    have hle : Real.pi / Real.sqrt (δ ^ 2 + Real.pi ^ 2) ≤ 1 :=
      (div_le_one (Real.sqrt_pos.mpr (by positivity))).mpr
        (Real.le_sqrt_of_sq_le (by linarith [sq_nonneg δ]))
    gcongr
    linarith
  exact hmono.trans ((mul_le_mul_of_nonneg_left h_eval (by positivity)).trans_eq (by ring))

private lemma abs_sin_pow_mul_one_sub_cos_pow_le (δ y : ℝ) {a c m : ℕ} (hm : 2 * m ≤ a + 2 * c) :
    |Real.sin y| ^ a * (1 - Real.cos y) ^ c ≤
      (2 : ℝ) ^ (a + c) * (δ ^ 2 + (1 - Real.cos y)) ^ m := by
  have h1c0 : 0 ≤ 1 - Real.cos y := by linarith [Real.cos_le_one y]
  have hD0 : 0 ≤ δ ^ 2 + (1 - Real.cos y) := by linarith [sq_nonneg δ]
  induction m generalizing a c with
  | zero =>
    rw [pow_add, pow_zero, mul_one]
    exact mul_le_mul
      (pow_le_pow_left₀ (abs_nonneg _) ((Real.abs_sin_le_one y).trans (by norm_num)) a)
      (pow_le_pow_left₀ h1c0 (by linarith [Real.neg_one_le_cos y]) c)
      (pow_nonneg h1c0 c) (by positivity)
  | succ m ih =>
    cases c with
    | zero =>
      obtain ⟨k, rfl⟩ : ∃ k, a = k + 2 := ⟨a - 2, by omega⟩
      have hih := ih (a := k) (c := 0) (by omega)
      simp only [pow_zero, mul_one, add_zero] at hih ⊢
      have hsin2 : |Real.sin y| ^ 2 ≤ (2 : ℝ) ^ 2 * (δ ^ 2 + (1 - Real.cos y)) := by
        rw [sq_abs, Real.sin_sq]; nlinarith [Real.cos_le_one y, sq_nonneg δ]
      rw [pow_add, pow_add (2 : ℝ), pow_succ]
      exact (mul_le_mul hih hsin2 (by positivity) (by positivity)).trans_eq (by ring)
    | succ c =>
      have hih := ih (a := a) (c := c) (by omega)
      have h1c : 1 - Real.cos y ≤ 2 * (δ ^ 2 + (1 - Real.cos y)) := by linarith [sq_nonneg δ]
      rw [pow_succ (1 - Real.cos y), ← mul_assoc, ← add_assoc, pow_succ (2 : ℝ), pow_succ]
      exact (mul_le_mul hih h1c h1c0 (by positivity)).trans_eq (by ring)

private lemma abs_integral_toroidalKernel_le_div_sq (k a b c m : ℕ)
    (hm : 2 * m + k ≤ a + 2 * c) (s : Bool) {n : ℤ} (hn : n ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    |∫ y in (-Real.pi)..Real.pi,
        (if s then Real.sin ((n : ℝ) * y) else Real.cos ((n : ℝ) * y)) *
          toroidalKernel a b c m δ y| ≤
      toroidalIBPConst
        (fun a _ c _ ↦ 2 * (Real.pi ^ 2 / 2) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (a + c)) k a b c m /
        (|(n : ℝ)| ^ k * δ ^ 2) := by
  refine (abs_integral_toroidalKernel_le_of_invariant
    (P := fun k a _ c m ↦ 2 * m + k ≤ a + 2 * c)
    (fun k a _ c m h ↦ ⟨fun ha ↦ by omega, by omega, fun hc ↦ by omega, by omega⟩)
    (B := fun a _ c _ ↦ 2 * (Real.pi ^ 2 / 2) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (a + c))
    (M := 1 / δ ^ 2) hδ
    (fun a b c m h0 g hg hg_le ↦ ?_) hn k a b c m hm s).trans_eq (by ring)
  have hint : IntervalIntegrable (fun y : ℝ ↦ |g y * toroidalKernel a b c m δ y|)
      volume (-Real.pi) Real.pi :=
    (hg.mul (continuous_toroidalKernel hδ a b c m)).abs.intervalIntegrable _ _
  have hrhs : IntervalIntegrable
      (fun y : ℝ ↦ (2 : ℝ) ^ (a + c) * (1 / (δ ^ 2 + (1 - Real.cos y)) ^ (3 / 2 : ℝ)))
      volume (-Real.pi) Real.pi :=
    (intervalIntegrable_div_sq_add_one_sub_cos_rpow continuous_const hδ (3 / 2)
      (-Real.pi) Real.pi).const_mul _
  have h1 := intervalIntegral.abs_integral_le_integral_abs
    (μ := volume) (a := -Real.pi) (b := Real.pi)
    (f := fun y ↦ g y * toroidalKernel a b c m δ y) (by linarith [Real.pi_pos])
  have h2 : (∫ y in (-Real.pi)..Real.pi, |g y * toroidalKernel a b c m δ y|) ≤
      ∫ y in (-Real.pi)..Real.pi,
        (2 : ℝ) ^ (a + c) * (1 / (δ ^ 2 + (1 - Real.cos y)) ^ (3 / 2 : ℝ)) := by
    refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) hint hrhs fun y _ ↦ ?_
    have hD : 0 < δ ^ 2 + (1 - Real.cos y) := sq_add_one_sub_cos_pos hδ y
    have h1c0 : 0 ≤ 1 - Real.cos y := by linarith [Real.cos_le_one y]
    have htrig : |Real.sin y ^ a * Real.cos y ^ b * (1 - Real.cos y) ^ c| ≤
        (2 : ℝ) ^ (a + c) * (δ ^ 2 + (1 - Real.cos y)) ^ m := by
      rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_nonneg (pow_nonneg h1c0 c)]
      calc |Real.sin y| ^ a * |Real.cos y| ^ b * (1 - Real.cos y) ^ c
          ≤ |Real.sin y| ^ a * 1 * (1 - Real.cos y) ^ c := by
            gcongr; exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one y)
        _ = |Real.sin y| ^ a * (1 - Real.cos y) ^ c := by ring
        _ ≤ (2 : ℝ) ^ (a + c) * (δ ^ 2 + (1 - Real.cos y)) ^ m :=
            abs_sin_pow_mul_one_sub_cos_pow_le δ y (by omega)
    have hrpow : (δ ^ 2 + (1 - Real.cos y)) ^ (-(m : ℝ) - 3 / 2 : ℝ) =
        ((δ ^ 2 + (1 - Real.cos y)) ^ m)⁻¹ * (1 / (δ ^ 2 + (1 - Real.cos y)) ^ (3 / 2 : ℝ)) := by
      rw [show (-(m : ℝ) - 3 / 2 : ℝ) = -(m : ℝ) + -(3 / 2 : ℝ) by ring,
        Real.rpow_add hD, Real.rpow_neg hD.le, Real.rpow_natCast, Real.rpow_neg hD.le, one_div]
    rw [abs_mul, toroidalKernel, abs_mul, abs_of_nonneg (Real.rpow_nonneg hD.le _)]
    refine (mul_le_mul (hg_le y) (mul_le_mul_of_nonneg_right htrig (Real.rpow_nonneg hD.le _))
      (by positivity) zero_le_one).trans_eq ?_
    rw [one_mul, hrpow]; have : (δ ^ 2 + (1 - Real.cos y)) ^ m ≠ 0 := pow_ne_zero m hD.ne'
    field_simp
  rw [intervalIntegral.integral_const_mul] at h2
  exact (h1.trans h2).trans
    ((mul_le_mul_of_nonneg_left (integral_one_div_sq_add_one_sub_cos_rpow_three_halves_le hδ)
      (by positivity)).trans_eq (by ring))

/-- Uniform $O(1 / (|n|^k \delta^2))$ periodic integration-by-parts bound for sine oscillatory
integrals against trigonometric-rational toroidal kernels for all $\delta > 0$ when
$2m + k \le a + 2c$. -/
theorem exists_abs_integral_sin_trig_div_rpow_le_div_sq (k a b c m : ℕ)
    (hm : 2 * m + k ≤ a + 2 * c) :
    ∃ C > 0, ∀ n : ℤ, n ≠ 0 → ∀ δ : ℝ, 0 < δ →
      |∫ y in (-Real.pi)..Real.pi,
        Real.sin ((n : ℝ) * y) *
          (Real.sin y ^ a * Real.cos y ^ b * (1 - Real.cos y) ^ c /
            (δ ^ 2 + (1 - Real.cos y)) ^ ((m : ℝ) + 3 / 2))| ≤
        C / (|(n : ℝ)| ^ k * δ ^ 2) := by
  let B : ℕ → ℕ → ℕ → ℕ → ℝ :=
    fun a _ c _ ↦ 2 * (Real.pi ^ 2 / 2) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (a + c)
  refine ⟨toroidalIBPConst B k a b c m + 1,
    by linarith [toroidalIBPConst_nonneg (B := B) (fun _ _ _ _ ↦ by positivity) k a b c m],
    fun n hn δ hδ ↦ ?_⟩
  simp_rw [← toroidalKernel_eq_div hδ]
  have h := abs_integral_toroidalKernel_le_div_sq k a b c m hm true hn hδ
  simp only [↓reduceIte] at h
  exact h.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))

/-- Uniform $O(1 / (|n|^k \delta^2))$ periodic integration-by-parts bound for cosine oscillatory
integrals against trigonometric-rational toroidal kernels for all $\delta > 0$ when
$2m + k \le a + 2c$. -/
theorem exists_abs_integral_cos_trig_div_rpow_le_div_sq (k a b c m : ℕ)
    (hm : 2 * m + k ≤ a + 2 * c) :
    ∃ C > 0, ∀ n : ℤ, n ≠ 0 → ∀ δ : ℝ, 0 < δ →
      |∫ y in (-Real.pi)..Real.pi,
        Real.cos ((n : ℝ) * y) *
          (Real.sin y ^ a * Real.cos y ^ b * (1 - Real.cos y) ^ c /
            (δ ^ 2 + (1 - Real.cos y)) ^ ((m : ℝ) + 3 / 2))| ≤
        C / (|(n : ℝ)| ^ k * δ ^ 2) := by
  let B : ℕ → ℕ → ℕ → ℕ → ℝ :=
    fun a _ c _ ↦ 2 * (Real.pi ^ 2 / 2) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (a + c)
  refine ⟨toroidalIBPConst B k a b c m + 1,
    by linarith [toroidalIBPConst_nonneg (B := B) (fun _ _ _ _ ↦ by positivity) k a b c m],
    fun n hn δ hδ ↦ ?_⟩
  simp_rw [← toroidalKernel_eq_div hδ]
  have h := abs_integral_toroidalKernel_le_div_sq k a b c m hm false hn hδ
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  exact h.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))

end PaperLib.Analysis.SpecialFunctions

end
