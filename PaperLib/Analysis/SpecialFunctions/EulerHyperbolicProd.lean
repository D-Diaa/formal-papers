/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Euler Infinite Products for Cosine, Hyperbolic Sine, and Hyperbolic Cosine

Extends Mathlib's `Complex.tendsto_euler_sin_prod` and `Real.tendsto_euler_sin_prod` to Euler's
infinite product representations for `cos (π * z)`, `sinh (π * z)`, and `cosh (π * z)` on both
`ℂ` and `ℝ`:

* `cos (π * z) = ∏_{j=0}^∞ (1 - z^2 / (j + 1/2)^2)`
* `sinh (π * z) = π * z * ∏_{j=0}^∞ (1 + z^2 / (j + 1)^2)`
* `cosh (π * z) = ∏_{j=0}^∞ (1 + z^2 / (j + 1/2)^2)`

along with unconditional `HasProd` / `tprod` identities, strict positivity, monotone convergence,
and strict finite partial-product upper bounds for real arguments.

## Main declarations

* `Complex.tendsto_euler_cos_prod`, `Real.tendsto_euler_cos_prod`:
  Euler infinite product formula for `cos (π * z)` on `ℂ` and `ℝ`.
* `Complex.tendsto_euler_sinh_prod`, `Real.tendsto_euler_sinh_prod`:
  Euler infinite product formula for `sinh (π * z)` on `ℂ` and `ℝ`.
* `Complex.tendsto_euler_cosh_prod`, `Real.tendsto_euler_cosh_prod`:
  Euler infinite product formula for `cosh (π * z)` on `ℂ` and `ℝ`.
* `Complex.hasProd_euler_cos_prod`, `Real.hasProd_euler_cos_prod`,
  `Complex.hasProd_euler_cosh_prod`, `Real.hasProd_euler_cosh_prod`,
  `Complex.hasProd_euler_sinh_prod_div`, `Real.hasProd_euler_sinh_prod_div`:
  unconditional `HasProd` formulations of the trigonometric and hyperbolic Euler products.
* `Real.eulerSinhPartialProd`, `Real.eulerCoshPartialProd`:
  partial products with positivity, strict monotonicity, and strict upper bounds.
* `Real.euler_sinh_prod_one_witness`, `Real.euler_cosh_prod_zero_witness`:
  non-vacuity and base-point boundary witnesses.
-/

public section

open Filter Finset Topology
open scoped Real

namespace Complex

/-! ### 1. Euler Product for Complex Cosine, Hyperbolic Sine, and Hyperbolic Cosine -/

private lemma euler_sin_double_factor_eq (z : ℂ) (n : ℕ) :
    (π : ℂ) * (2 * z) *
        ∏ k ∈ Finset.range (2 * n), ((1 : ℂ) - (2 * z) ^ 2 / ((k : ℂ) + 1) ^ 2) =
      2 * ((π : ℂ) * z * ∏ j ∈ Finset.range n, ((1 : ℂ) - z ^ 2 / ((j : ℂ) + 1) ^ 2)) *
        ∏ j ∈ Finset.range n, ((1 : ℂ) - z ^ 2 / ((j : ℂ) + 1 / 2) ^ 2) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring,
      Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ (fun j ↦ (1 : ℂ) - z ^ 2 / ((j : ℂ) + 1) ^ 2),
      Finset.prod_range_succ (fun j ↦ (1 : ℂ) - z ^ 2 / ((j : ℂ) + 1 / 2) ^ 2)]
    have heven : (1 : ℂ) - (2 * z) ^ 2 / (((2 * n : ℕ) : ℂ) + 1) ^ 2 =
        1 - z ^ 2 / ((n : ℂ) + 1 / 2) ^ 2 := by
      push_cast
      have hne : (2 : ℂ) * (n : ℂ) + 1 ≠ 0 := by
        intro h
        have hr := congrArg Complex.re h
        simp only [add_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im, mul_zero,
          sub_zero, one_re, zero_re] at hr
        linarith [Nat.cast_nonneg (α := ℝ) n]
      have hne2 : (n : ℂ) + 1 / 2 ≠ 0 := by
        intro h
        apply hne
        linear_combination 2 * h
      field_simp
    have hodd : (1 : ℂ) - (2 * z) ^ 2 / (((2 * n + 1 : ℕ) : ℂ) + 1) ^ 2 =
        1 - z ^ 2 / ((n : ℂ) + 1) ^ 2 := by
      push_cast
      have hne : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
      have hne2 : 2 * (n : ℂ) + 1 + 1 ≠ 0 := by
        intro h
        apply hne
        linear_combination (1 / 2 : ℂ) * h
      field_simp
      ring
    rw [heven, hodd]
    linear_combination (1 - z ^ 2 / ((n : ℂ) + 1 / 2) ^ 2) *
      (1 - z ^ 2 / ((n : ℂ) + 1) ^ 2) * ih

private lemma add_half_nat_ne_zero (m : ℕ) : (m : ℂ) + 1 / 2 ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  simp only [add_re, natCast_re, div_ofNat_re, one_re, zero_re] at hr
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma cos_euler_factor_nat_ne_zero (k j : ℕ) :
    (1 : ℂ) - (k : ℂ) ^ 2 / ((j : ℂ) + 1 / 2) ^ 2 ≠ 0 := by
  have hden : (j : ℂ) + 1 / 2 ≠ 0 := add_half_nat_ne_zero j
  rw [sub_ne_zero, ne_eq, eq_comm, div_eq_one_iff_eq (pow_ne_zero 2 hden)]
  intro hsq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · have h1 := congrArg (fun w : ℂ ↦ (2 : ℝ) * w.re) h
    have : (2 * (k : ℤ)) = 2 * (j : ℤ) + 1 := by
      have h1' : (2 * (k : ℝ)) = 2 * (j : ℝ) + 1 := by
        simpa [mul_add] using h1
      exact_mod_cast h1'
    omega
  · have h2 := congrArg (fun w : ℂ ↦ (2 : ℝ) * w.re) h
    have : (2 * (k : ℤ)) = -(2 * (j : ℤ) + 1) := by
      have h2' : (2 * (k : ℝ)) = -(2 * (j : ℝ) + 1) := by
        simpa [mul_add] using h2
      exact_mod_cast h2'
    omega

private lemma cos_euler_factor_nat_step_ratio (k j : ℕ) :
    ((1 : ℂ) - ((k + 1 : ℕ) : ℂ) ^ 2 / ((j : ℂ) + 1 / 2) ^ 2) /
        ((1 : ℂ) - (k : ℂ) ^ 2 / ((j : ℂ) + 1 / 2) ^ 2) =
      (((j : ℂ) - k - 1 / 2) / ((j : ℂ) - k + 1 / 2)) *
        (((j : ℂ) + k + 3 / 2) / ((j : ℂ) + k + 1 / 2)) := by
  have hden2 : ((j : ℂ) + 1 / 2) ^ 2 ≠ 0 := pow_ne_zero 2 (add_half_nat_ne_zero j)
  have hnum1 : (1 : ℂ) - ((k + 1 : ℕ) : ℂ) ^ 2 / ((j : ℂ) + 1 / 2) ^ 2 =
      (((j : ℂ) - k - 1 / 2) * ((j : ℂ) + k + 3 / 2)) / ((j : ℂ) + 1 / 2) ^ 2 := by
    rw [eq_div_iff hden2, sub_mul, div_mul_cancel₀ _ hden2]
    push_cast
    ring
  have hden1 : (1 : ℂ) - (k : ℂ) ^ 2 / ((j : ℂ) + 1 / 2) ^ 2 =
      (((j : ℂ) - k + 1 / 2) * ((j : ℂ) + k + 1 / 2)) / ((j : ℂ) + 1 / 2) ^ 2 := by
    rw [eq_div_iff hden2, sub_mul, div_mul_cancel₀ _ hden2]
    ring
  rw [hnum1, hden1, div_div_div_cancel_right₀ hden2, mul_div_mul_comm]

private lemma prod_cos_euler_factor_nat_step (k n : ℕ) :
    (∏ j ∈ Finset.range n, ((1 : ℂ) - ((k + 1 : ℕ) : ℂ) ^ 2 / ((j : ℂ) + 1 / 2) ^ 2)) /
        (∏ j ∈ Finset.range n, ((1 : ℂ) - (k : ℂ) ^ 2 / ((j : ℂ) + 1 / 2) ^ 2)) =
      ((-(k : ℂ) - 1 / 2) / ((n : ℂ) - k - 1 / 2)) *
        (((n : ℂ) + k + 1 / 2) / ((k : ℂ) + 1 / 2)) := by
  rw [← Finset.prod_div_distrib]
  simp_rw [cos_euler_factor_nat_step_ratio]
  rw [Finset.prod_mul_distrib]
  have htel1 : ∀ N : ℕ, ∏ j ∈ Finset.range N, (((j : ℂ) - k - 1 / 2) / ((j : ℂ) - k + 1 / 2)) =
      (-(k : ℂ) - 1 / 2) / ((N : ℂ) - k - 1 / 2) := fun N ↦ by
    induction N with
    | zero =>
      simp only [Finset.prod_range_zero, Nat.cast_zero, zero_sub]
      have hk : -(k : ℂ) - 1 / 2 ≠ 0 := by
        intro h
        have hre := congrArg (fun w : ℂ ↦ 2 * w.re) h
        simp only [sub_re, neg_re, natCast_re, div_ofNat_re, one_re, zero_re, mul_zero] at hre
        have : (k : ℝ) = -(1 / 2 : ℝ) := by linarith
        linarith [Nat.cast_nonneg (α := ℝ) k]
      rw [div_self hk]
    | succ m ih =>
      rw [Finset.prod_range_succ, ih, Nat.cast_succ]
      have hne2 : (m : ℂ) - k - 1 / 2 ≠ 0 := by
        intro h
        have hre : (2 * (m : ℤ) - 2 * (k : ℤ) - 1 : ℤ) = 0 := by
          have h' := congrArg (fun w : ℂ ↦ 2 * w.re) h
          simp only [sub_re, natCast_re, div_ofNat_re, one_re, zero_re, mul_zero] at h'
          have : 2 * (m : ℝ) - 2 * (k : ℝ) - 1 = 0 := by linarith
          exact_mod_cast this
        omega
      rw [show (m : ℂ) + 1 - k - 1 / 2 = (m : ℂ) - k + 1 / 2 by ring,
        div_mul_div_cancel₀ hne2]
  have htel2 : ∀ N : ℕ, ∏ j ∈ Finset.range N, (((j : ℂ) + k + 3 / 2) / ((j : ℂ) + k + 1 / 2)) =
      ((N : ℂ) + k + 1 / 2) / ((k : ℂ) + 1 / 2) := fun N ↦ by
    induction N with
    | zero =>
      simp only [Finset.prod_range_zero, Nat.cast_zero, zero_add]
      rw [div_self (add_half_nat_ne_zero k)]
    | succ m ih =>
      rw [Finset.prod_range_succ, ih, Nat.cast_succ]
      have hne : (m : ℂ) + k + 1 / 2 ≠ 0 := by
        intro h
        have h' := congrArg Complex.re h
        simp only [add_re, natCast_re, div_ofNat_re, one_re, zero_re] at h'
        linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) k]
      rw [show (m : ℂ) + 1 + k + 1 / 2 = (m : ℂ) + k + 3 / 2 by ring,
        mul_comm, div_mul_div_cancel₀ hne]
  rw [htel1 n, htel2 n]

private lemma tendsto_sub_div_add_one (c₁ c₂ : ℂ) :
    Tendsto (fun n : ℕ ↦ ((n : ℂ) + c₁) / ((n : ℂ) + c₂)) atTop (𝓝 1) := by
  have hdiv : (fun n : ℕ ↦ (1 + c₁ / (n : ℂ)) / (1 + c₂ / (n : ℂ))) =ᶠ[atTop]
      fun n : ℕ ↦ ((n : ℂ) + c₁) / ((n : ℂ) + c₂) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  refine Tendsto.congr' hdiv ?_
  have hinvR : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℂ)⁻¹) atTop (𝓝 0) := by
    have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp hinvR
    simpa only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_natCast,
      Complex.ofReal_zero] using hc
  have hnum : Tendsto (fun n : ℕ ↦ 1 + c₁ / (n : ℂ)) atTop (𝓝 1) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
  have hden : Tendsto (fun n : ℕ ↦ 1 + c₂ / (n : ℂ)) atTop (𝓝 1) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
  convert hnum.div hden one_ne_zero using 1
  simp

private lemma tendsto_euler_cos_prod_nat (k : ℕ) :
    Tendsto
      (fun n : ℕ ↦ ∏ j ∈ Finset.range n, ((1 : ℂ) - (k : ℂ) ^ 2 / ((j : ℂ) + 1 / 2) ^ 2))
      atTop (𝓝 (Complex.cos (π * (k : ℂ)))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : ∀ n : ℕ,
        (∏ j ∈ Finset.range n,
          ((1 : ℂ) - ((k + 1 : ℕ) : ℂ) ^ 2 / ((j : ℂ) + 1 / 2) ^ 2)) =
          (((-(k : ℂ) - 1 / 2) / ((k : ℂ) + 1 / 2)) *
            (((n : ℂ) + k + 1 / 2) / ((n : ℂ) - k - 1 / 2))) *
          ∏ j ∈ Finset.range n, ((1 : ℂ) - (k : ℂ) ^ 2 / ((j : ℂ) + 1 / 2) ^ 2) := fun n ↦ by
      have hprod_ne :
          ∏ j ∈ Finset.range n, ((1 : ℂ) - (k : ℂ) ^ 2 / ((j : ℂ) + 1 / 2) ^ 2) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ ↦ cos_euler_factor_nat_ne_zero k j
      have hdiv := prod_cos_euler_factor_nat_step k n
      rw [div_eq_iff hprod_ne] at hdiv
      rw [hdiv]
      ring
    simp_rw [hstep]
    have hk_ne : (k : ℂ) + 1 / 2 ≠ 0 := add_half_nat_ne_zero k
    have hneg1 : (-(k : ℂ) - 1 / 2) / ((k : ℂ) + 1 / 2) = -1 := by
      rw [show -(k : ℂ) - 1 / 2 = -((k : ℂ) + 1 / 2) by ring, neg_div, div_self hk_ne]
    simp_rw [hneg1]
    have hratio : Tendsto (fun n : ℕ ↦ ((n : ℂ) + (k : ℂ) + 1 / 2) / ((n : ℂ) - k - 1 / 2))
        atTop (𝓝 1) := by
      simpa [add_assoc, sub_eq_add_neg] using
        tendsto_sub_div_add_one ((k : ℂ) + 1 / 2) (-(k : ℂ) - 1 / 2)
    have hcos : (-1 : ℂ) * Complex.cos (π * (k : ℂ)) =
        Complex.cos (π * ((k + 1 : ℕ) : ℂ)) := by
      rw [Nat.cast_succ, mul_add, mul_one, Complex.cos_add_pi]
      ring
    rw [← hcos]
    have hm := ((tendsto_const_nhds (x := (-1 : ℂ))).mul hratio).mul ih
    simpa only [neg_one_mul, mul_one, one_mul] using hm

/-- Euler's infinite product formula for the complex cosine function:
`∏_{j=0}^{n-1} (1 - z^2 / (j + 1/2)^2) → cos (π * z)` as `n → ∞` for all `z : ℂ`. -/
theorem tendsto_euler_cos_prod (z : ℂ) :
    Tendsto
      (fun n : ℕ ↦ ∏ j ∈ Finset.range n, ((1 : ℂ) - z ^ 2 / ((j : ℂ) + 1 / 2) ^ 2))
      atTop (𝓝 <| Complex.cos (π * z)) := by
  by_cases hsin : Complex.sin (π * z) = 0
  · obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp hsin
    have hz : z = (k : ℤ) := by
      have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      exact mul_left_cancel₀ hpi (hk.trans (mul_comm (k : ℂ) π))
    subst hz
    rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
    · exact_mod_cast tendsto_euler_cos_prod_nat m
    · have hprod : (fun n : ℕ ↦
          ∏ j ∈ Finset.range n,
            ((1 : ℂ) - ((-(m : ℤ) : ℤ) : ℂ) ^ 2 / ((j : ℂ) + 1 / 2) ^ 2)) =
          fun n : ℕ ↦ ∏ j ∈ Finset.range n, ((1 : ℂ) - (m : ℂ) ^ 2 / ((j : ℂ) + 1 / 2) ^ 2) := by
        ext n; refine Finset.prod_congr rfl fun j _ ↦ ?_; push_cast; ring
      rw [hprod, show π * ((-(m : ℤ) : ℤ) : ℂ) = -(π * (m : ℂ)) by push_cast; ring,
        Complex.cos_neg]
      exact tendsto_euler_cos_prod_nat m
  · have h2 : Tendsto (fun n : ℕ ↦
        (π : ℂ) * (2 * z) *
          ∏ k ∈ Finset.range (2 * n), ((1 : ℂ) - (2 * z) ^ 2 / ((k : ℂ) + 1) ^ 2))
        atTop (𝓝 (Complex.sin (π * (2 * z)))) :=
      (Complex.tendsto_euler_sin_prod (2 * z)).comp (tendsto_id.const_mul_atTop' zero_lt_two)
    have h1 : Tendsto (fun n : ℕ ↦
        2 * ((π : ℂ) * z * ∏ j ∈ Finset.range n, ((1 : ℂ) - z ^ 2 / ((j : ℂ) + 1) ^ 2)))
        atTop (𝓝 (2 * Complex.sin (π * z))) :=
      tendsto_const_nhds.mul (Complex.tendsto_euler_sin_prod z)
    have hdiv := h2.div h1 (mul_ne_zero two_ne_zero hsin)
    have hsimp : Complex.sin (π * (2 * z)) / (2 * Complex.sin (π * z)) = Complex.cos (π * z) := by
      rw [show (π : ℂ) * (2 * z) = 2 * (π * z) by ring, Complex.sin_two_mul]
      field_simp
    rw [hsimp] at hdiv
    have hne : ∀ᶠ n : ℕ in atTop,
        2 * ((π : ℂ) * z *
          ∏ j ∈ Finset.range n, ((1 : ℂ) - z ^ 2 / ((j : ℂ) + 1) ^ 2)) ≠ 0 :=
      h1.eventually_ne (mul_ne_zero two_ne_zero hsin)
    refine Tendsto.congr' ?_ hdiv
    filter_upwards [hne] with n hn
    simp only [Pi.div_apply]
    rw [euler_sin_double_factor_eq, mul_div_cancel_left₀ _ hn]

/-- Euler's infinite product formula for the complex hyperbolic sine function:
`π * z * ∏_{j=0}^{n-1} (1 + z^2 / (j + 1)^2) → sinh (π * z)` as `n → ∞` for all `z : ℂ`. -/
theorem tendsto_euler_sinh_prod (z : ℂ) :
    Tendsto
      (fun n : ℕ ↦ (π : ℂ) * z * ∏ j ∈ Finset.range n, ((1 : ℂ) + z ^ 2 / ((j : ℂ) + 1) ^ 2))
      atTop (𝓝 <| Complex.sinh (π * z)) := by
  have h := (tendsto_const_nhds (x := -I)).mul (Complex.tendsto_euler_sin_prod (I * z))
  have hfun : (fun n : ℕ ↦ -I * ((π : ℂ) * (I * z) *
      ∏ j ∈ Finset.range n, ((1 : ℂ) - (I * z) ^ 2 / ((j : ℂ) + 1) ^ 2))) =
      fun n : ℕ ↦ (π : ℂ) * z * ∏ j ∈ Finset.range n, ((1 : ℂ) + z ^ 2 / ((j : ℂ) + 1) ^ 2) := by
    ext n
    have hprod : ∏ j ∈ Finset.range n, ((1 : ℂ) - (I * z) ^ 2 / ((j : ℂ) + 1) ^ 2) =
        ∏ j ∈ Finset.range n, ((1 : ℂ) + z ^ 2 / ((j : ℂ) + 1) ^ 2) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [mul_pow, I_sq]
      ring
    rw [hprod]
    linear_combination -((π : ℂ) * z *
      ∏ j ∈ Finset.range n, ((1 : ℂ) + z ^ 2 / ((j : ℂ) + 1) ^ 2)) * I_sq
  have hlim : -I * Complex.sin (π * (I * z)) = Complex.sinh (π * z) := by
    rw [show (π : ℂ) * (I * z) = (π * z) * I by ring, Complex.sin_mul_I]
    linear_combination -Complex.sinh (π * z) * I_sq
  rwa [hfun, hlim] at h

/-- Euler's infinite product formula for the complex hyperbolic cosine function:
`∏_{j=0}^{n-1} (1 + z^2 / (j + 1/2)^2) → cosh (π * z)` as `n → ∞` for all `z : ℂ`. -/
theorem tendsto_euler_cosh_prod (z : ℂ) :
    Tendsto
      (fun n : ℕ ↦ ∏ j ∈ Finset.range n, ((1 : ℂ) + z ^ 2 / ((j : ℂ) + 1 / 2) ^ 2))
      atTop (𝓝 <| Complex.cosh (π * z)) := by
  have h := tendsto_euler_cos_prod (I * z)
  have hfun : (fun n : ℕ ↦
      ∏ j ∈ Finset.range n, ((1 : ℂ) - (I * z) ^ 2 / ((j : ℂ) + 1 / 2) ^ 2)) =
      fun n : ℕ ↦ ∏ j ∈ Finset.range n, ((1 : ℂ) + z ^ 2 / ((j : ℂ) + 1 / 2) ^ 2) := by
    ext n
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [mul_pow, I_sq]
    ring
  have hlim : Complex.cos (π * (I * z)) = Complex.cosh (π * z) := by
    rw [show (π : ℂ) * (I * z) = (π * z) * I by ring, Complex.cos_mul_I]
  rwa [hfun, hlim] at h

/-! ### 2. Unconditional `HasProd` Formulations on `ℂ` -/

private lemma summable_norm_div_add_one_sq (c : ℝ) (hc : 0 < c) (z : ℂ) :
    Summable fun j : ℕ ↦ ‖z ^ 2 / ((j : ℂ) + (c : ℂ)) ^ 2‖ := by
  have hinv : Summable fun j : ℕ ↦ (1 : ℝ) / ((j : ℝ) + 1) ^ 2 := by
    simpa only [Function.comp_def, Nat.cast_succ, one_div] using
      (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective Nat.succ_injective
  have hbound : Summable fun j : ℕ ↦ (‖z‖ ^ 2 * (max (1 / c) 1) ^ 2) *
      ((1 : ℝ) / ((j : ℝ) + 1) ^ 2) := hinv.mul_left _
  refine hbound.of_nonneg_of_le (fun j ↦ norm_nonneg _) fun j ↦ ?_
  have hjc : 0 < (j : ℝ) + c := by positivity
  have hj1 : (j : ℝ) + 1 ≤ max (1 / c) 1 * ((j : ℝ) + c) := by
    have hm1 : 1 ≤ max (1 / c) 1 := le_max_right _ _
    have hm2 : 1 ≤ max (1 / c) 1 * c := by
      have := mul_le_mul_of_nonneg_right (le_max_left (1 / c) 1) hc.le
      rwa [one_div_mul_cancel hc.ne'] at this
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have hnorm : ‖z ^ 2 / ((j : ℂ) + (c : ℂ)) ^ 2‖ = ‖z‖ ^ 2 / ((j : ℝ) + c) ^ 2 := by
    rw [norm_div, norm_pow, norm_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_add,
      Complex.norm_real, Real.norm_of_nonneg hjc.le]
  rw [hnorm]
  have hrec : 1 / ((j : ℝ) + c) ^ 2 ≤ (max (1 / c) 1) ^ 2 / ((j : ℝ) + 1) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hj1 2
  calc ‖z‖ ^ 2 / ((j : ℝ) + c) ^ 2
      = ‖z‖ ^ 2 * (1 / ((j : ℝ) + c) ^ 2) := by ring
    _ ≤ ‖z‖ ^ 2 * ((max (1 / c) 1) ^ 2 / ((j : ℝ) + 1) ^ 2) :=
        mul_le_mul_of_nonneg_left hrec (by positivity)
    _ = (‖z‖ ^ 2 * (max (1 / c) 1) ^ 2) * ((1 : ℝ) / ((j : ℝ) + 1) ^ 2) := by ring

private lemma hasProd_of_tendsto_prod_nat_of_multipliable {f : ℕ → ℂ} {a : ℂ}
    (hmul : Multipliable f)
    (htend : Tendsto (fun n : ℕ ↦ ∏ j ∈ Finset.range n, f j) atTop (𝓝 a)) :
    HasProd f a := by
  have heq : ∏' j : ℕ, f j = a :=
    tendsto_nhds_unique hmul.hasProd.tendsto_prod_nat htend
  exact heq ▸ hmul.hasProd

/-- Unconditional `HasProd` Euler product for `Complex.cos (π * z)`. -/
theorem hasProd_euler_cos_prod (z : ℂ) :
    HasProd (fun j : ℕ ↦ (1 : ℂ) - z ^ 2 / ((j : ℂ) + 1 / 2) ^ 2) (Complex.cos (π * z)) := by
  refine hasProd_of_tendsto_prod_nat_of_multipliable ?_ (tendsto_euler_cos_prod z)
  exact _root_.multipliable_one_sub_of_summable
    (by simpa using summable_norm_div_add_one_sq (1 / 2) (by norm_num) z)

/-- Unconditional `HasProd` Euler product for `Complex.cosh (π * z)`. -/
theorem hasProd_euler_cosh_prod (z : ℂ) :
    HasProd (fun j : ℕ ↦ (1 : ℂ) + z ^ 2 / ((j : ℂ) + 1 / 2) ^ 2) (Complex.cosh (π * z)) := by
  refine hasProd_of_tendsto_prod_nat_of_multipliable ?_ (tendsto_euler_cosh_prod z)
  exact _root_.multipliable_one_add_of_summable
    (by simpa using summable_norm_div_add_one_sq (1 / 2) (by norm_num) z)

/-- Unconditional `HasProd` Euler product for `Complex.sinh (π * z) / (π * z)` for `z ≠ 0`. -/
theorem hasProd_euler_sinh_prod_div {z : ℂ} (hz : z ≠ 0) :
    HasProd (fun j : ℕ ↦ (1 : ℂ) + z ^ 2 / ((j : ℂ) + 1) ^ 2)
      (Complex.sinh (π * z) / ((π : ℂ) * z)) := by
  have hpz : (π : ℂ) * z ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hz
  refine hasProd_of_tendsto_prod_nat_of_multipliable ?_ ?_
  · exact _root_.multipliable_one_add_of_summable
      (by simpa using summable_norm_div_add_one_sq 1 zero_lt_one z)
  · have h := (tendsto_euler_sinh_prod z).div_const ((π : ℂ) * z)
    refine h.congr fun n ↦ ?_
    rw [mul_div_cancel_left₀ _ hpz]

end Complex

namespace Real

/-! ### 3. Real Euler Products for Cosine, Hyperbolic Sine, and Hyperbolic Cosine -/

/-- Euler's infinite product formula for the real cosine function:
`∏_{j=0}^{n-1} (1 - x^2 / (j + 1/2)^2) → cos (π * x)` as `n → ∞` for all `x : ℝ`. -/
theorem tendsto_euler_cos_prod (x : ℝ) :
    Tendsto
      (fun n : ℕ ↦ ∏ j ∈ Finset.range n, ((1 : ℝ) - x ^ 2 / ((j : ℝ) + 1 / 2) ^ 2))
      atTop (𝓝 <| Real.cos (π * x)) := by
  convert (Complex.continuous_re.tendsto _).comp (Complex.tendsto_euler_cos_prod x) using 1
  · ext n
    have hcoe : ((∏ j ∈ Finset.range n, ((1 : ℝ) - x ^ 2 / ((j : ℝ) + 1 / 2) ^ 2) : ℝ) : ℂ) =
        ∏ j ∈ Finset.range n, ((1 : ℂ) - (x : ℂ) ^ 2 / ((j : ℂ) + 1 / 2) ^ 2) := by
      push_cast; rfl
    rw [Function.comp_apply, ← hcoe, Complex.ofReal_re]
  · rw [← Complex.ofReal_mul, ← Complex.ofReal_cos, Complex.ofReal_re]

/-- Euler's infinite product formula for the real hyperbolic sine function:
`π * x * ∏_{j=0}^{n-1} (1 + x^2 / (j + 1)^2) → sinh (π * x)` as `n → ∞` for all `x : ℝ`. -/
theorem tendsto_euler_sinh_prod (x : ℝ) :
    Tendsto
      (fun n : ℕ ↦ π * x * ∏ j ∈ Finset.range n, ((1 : ℝ) + x ^ 2 / ((j : ℝ) + 1) ^ 2))
      atTop (𝓝 <| Real.sinh (π * x)) := by
  convert (Complex.continuous_re.tendsto _).comp (Complex.tendsto_euler_sinh_prod x) using 1
  · ext n
    have hcoe : ((π * x *
        ∏ j ∈ Finset.range n, ((1 : ℝ) + x ^ 2 / ((j : ℝ) + 1) ^ 2) : ℝ) : ℂ) =
        (π : ℂ) * (x : ℂ) *
          ∏ j ∈ Finset.range n, ((1 : ℂ) + (x : ℂ) ^ 2 / ((j : ℂ) + 1) ^ 2) := by
      push_cast; rfl
    rw [Function.comp_apply, ← hcoe, Complex.ofReal_re]
  · rw [← Complex.ofReal_mul, ← Complex.ofReal_sinh, Complex.ofReal_re]

/-- Euler's infinite product formula for the real hyperbolic cosine function:
`∏_{j=0}^{n-1} (1 + x^2 / (j + 1/2)^2) → cosh (π * x)` as `n → ∞` for all `x : ℝ`. -/
theorem tendsto_euler_cosh_prod (x : ℝ) :
    Tendsto
      (fun n : ℕ ↦ ∏ j ∈ Finset.range n, ((1 : ℝ) + x ^ 2 / ((j : ℝ) + 1 / 2) ^ 2))
      atTop (𝓝 <| Real.cosh (π * x)) := by
  convert (Complex.continuous_re.tendsto _).comp (Complex.tendsto_euler_cosh_prod x) using 1
  · ext n
    have hcoe : ((∏ j ∈ Finset.range n, ((1 : ℝ) + x ^ 2 / ((j : ℝ) + 1 / 2) ^ 2) : ℝ) : ℂ) =
        ∏ j ∈ Finset.range n, ((1 : ℂ) + (x : ℂ) ^ 2 / ((j : ℂ) + 1 / 2) ^ 2) := by
      push_cast; rfl
    rw [Function.comp_apply, ← hcoe, Complex.ofReal_re]
  · rw [← Complex.ofReal_mul, ← Complex.ofReal_cosh, Complex.ofReal_re]

private lemma hasProd_real_of_tendsto_prod_nat_of_multipliable {f : ℕ → ℝ} {a : ℝ}
    (hmul : Multipliable f)
    (htend : Tendsto (fun n : ℕ ↦ ∏ j ∈ Finset.range n, f j) atTop (𝓝 a)) :
    HasProd f a := by
  have heq : ∏' j : ℕ, f j = a :=
    tendsto_nhds_unique hmul.hasProd.tendsto_prod_nat htend
  exact heq ▸ hmul.hasProd

private lemma summable_real_norm_div_add_one_sq (c : ℝ) (hc : 0 < c) (x : ℝ) :
    Summable fun j : ℕ ↦ ‖x ^ 2 / ((j : ℝ) + c) ^ 2‖ := by
  have hc' := Complex.summable_norm_div_add_one_sq c hc (x : ℂ)
  refine hc'.congr fun j ↦ ?_
  have hcoe : ((x ^ 2 / ((j : ℝ) + c) ^ 2 : ℝ) : ℂ) = (x : ℂ) ^ 2 / ((j : ℂ) + (c : ℂ)) ^ 2 := by
    push_cast; rfl
  rw [← hcoe, Complex.norm_real]

/-- Unconditional `HasProd` Euler product for `Real.cos (π * x)`. -/
theorem hasProd_euler_cos_prod (x : ℝ) :
    HasProd (fun j : ℕ ↦ (1 : ℝ) - x ^ 2 / ((j : ℝ) + 1 / 2) ^ 2) (Real.cos (π * x)) := by
  refine hasProd_real_of_tendsto_prod_nat_of_multipliable ?_ (tendsto_euler_cos_prod x)
  exact _root_.multipliable_one_sub_of_summable
    (by simpa using summable_real_norm_div_add_one_sq (1 / 2) (by norm_num) x)

/-- Unconditional `HasProd` Euler product for `Real.cosh (π * x)`. -/
theorem hasProd_euler_cosh_prod (x : ℝ) :
    HasProd (fun j : ℕ ↦ (1 : ℝ) + x ^ 2 / ((j : ℝ) + 1 / 2) ^ 2) (Real.cosh (π * x)) := by
  refine hasProd_real_of_tendsto_prod_nat_of_multipliable ?_ (tendsto_euler_cosh_prod x)
  exact _root_.multipliable_one_add_of_summable
    (by simpa using summable_real_norm_div_add_one_sq (1 / 2) (by norm_num) x)

/-- Unconditional `HasProd` Euler product for `Real.sinh (π * x) / (π * x)` for `x ≠ 0`. -/
theorem hasProd_euler_sinh_prod_div {x : ℝ} (hx : x ≠ 0) :
    HasProd (fun j : ℕ ↦ (1 : ℝ) + x ^ 2 / ((j : ℝ) + 1) ^ 2) (Real.sinh (π * x) / (π * x)) := by
  have hpx : π * x ≠ 0 := mul_ne_zero Real.pi_ne_zero hx
  refine hasProd_real_of_tendsto_prod_nat_of_multipliable ?_ ?_
  · exact _root_.multipliable_one_add_of_summable
      (by simpa using summable_real_norm_div_add_one_sq 1 zero_lt_one x)
  · have h := (tendsto_euler_sinh_prod x).div_const (π * x)
    refine h.congr fun n ↦ ?_
    rw [mul_div_cancel_left₀ _ hpx]

/-! ### 4. Partial Products, Monotonicity, Positivity, and Sharpness Witnesses -/

/-- The `n`-th Euler partial product `π * x * ∏_{j=0}^{n-1} (1 + x^2 / (j + 1)^2)` for
`Real.sinh (π * x)`. -/
noncomputable def eulerSinhPartialProd (x : ℝ) (n : ℕ) : ℝ :=
  π * x * ∏ j ∈ Finset.range n, ((1 : ℝ) + x ^ 2 / ((j : ℝ) + 1) ^ 2)

/-- The `n`-th Euler partial product `∏_{j=0}^{n-1} (1 + x^2 / (j + 1/2)^2)` for
`Real.cosh (π * x)`. -/
noncomputable def eulerCoshPartialProd (x : ℝ) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, ((1 : ℝ) + x ^ 2 / ((j : ℝ) + 1 / 2) ^ 2)

/-- Definitional unfolding of `Real.eulerSinhPartialProd`. -/
theorem eulerSinhPartialProd_def (x : ℝ) (n : ℕ) :
    eulerSinhPartialProd x n =
      π * x * ∏ j ∈ Finset.range n, ((1 : ℝ) + x ^ 2 / ((j : ℝ) + 1) ^ 2) := by
  rfl

/-- Definitional unfolding of `Real.eulerCoshPartialProd`. -/
theorem eulerCoshPartialProd_def (x : ℝ) (n : ℕ) :
    eulerCoshPartialProd x n =
      ∏ j ∈ Finset.range n, ((1 : ℝ) + x ^ 2 / ((j : ℝ) + 1 / 2) ^ 2) := by
  rfl

@[simp, grind =] theorem eulerSinhPartialProd_zero (x : ℝ) :
    eulerSinhPartialProd x 0 = π * x := by
  simp [eulerSinhPartialProd]

@[simp, grind =] theorem eulerCoshPartialProd_zero (x : ℝ) :
    eulerCoshPartialProd x 0 = 1 := by
  simp [eulerCoshPartialProd]

@[simp, grind =] theorem eulerSinhPartialProd_succ (x : ℝ) (n : ℕ) :
    eulerSinhPartialProd x (n + 1) =
      eulerSinhPartialProd x n * ((1 : ℝ) + x ^ 2 / ((n : ℝ) + 1) ^ 2) := by
  simp only [eulerSinhPartialProd, Finset.prod_range_succ]
  ring

@[simp, grind =] theorem eulerCoshPartialProd_succ (x : ℝ) (n : ℕ) :
    eulerCoshPartialProd x (n + 1) =
      eulerCoshPartialProd x n * ((1 : ℝ) + x ^ 2 / ((n : ℝ) + 1 / 2) ^ 2) := by
  simp only [eulerCoshPartialProd, Finset.prod_range_succ]

/-- Strict positivity of `Real.eulerSinhPartialProd x n` for `0 < x`. -/
theorem eulerSinhPartialProd_pos {x : ℝ} (hx : 0 < x) (n : ℕ) :
    0 < eulerSinhPartialProd x n := by
  rw [eulerSinhPartialProd_def]
  exact mul_pos (mul_pos Real.pi_pos hx)
    (Finset.prod_pos fun j _ ↦ by positivity)

/-- Strict positivity of `Real.eulerCoshPartialProd x n` for all `x : ℝ`. -/
theorem eulerCoshPartialProd_pos (x : ℝ) (n : ℕ) : 0 < eulerCoshPartialProd x n := by
  rw [eulerCoshPartialProd_def]
  exact Finset.prod_pos fun j _ ↦ by positivity

/-- For `0 < x`, the finite Euler `sinh` partial products are strictly increasing in `n`. -/
theorem strictMono_eulerSinhPartialProd {x : ℝ} (hx : 0 < x) :
    StrictMono (eulerSinhPartialProd x) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rw [eulerSinhPartialProd_succ]
  have h1 : 1 < (1 : ℝ) + x ^ 2 / ((n : ℝ) + 1) ^ 2 := by
    have : 0 < x ^ 2 / ((n : ℝ) + 1) ^ 2 := by positivity
    linarith
  exact lt_mul_of_one_lt_right (eulerSinhPartialProd_pos hx n) h1

/-- For `x ≠ 0`, the finite Euler `cosh` partial products are strictly increasing in `n`. -/
theorem strictMono_eulerCoshPartialProd {x : ℝ} (hx : x ≠ 0) :
    StrictMono (eulerCoshPartialProd x) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rw [eulerCoshPartialProd_succ]
  have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  have h1 : 1 < (1 : ℝ) + x ^ 2 / ((n : ℝ) + 1 / 2) ^ 2 := by
    have : 0 < x ^ 2 / ((n : ℝ) + 1 / 2) ^ 2 := by positivity
    linarith
  exact lt_mul_of_one_lt_right (eulerCoshPartialProd_pos x n) h1

/-- Every finite Euler `sinh` partial product at `0 < x` is strictly below `Real.sinh (π * x)`. -/
theorem eulerSinhPartialProd_lt_sinh {x : ℝ} (hx : 0 < x) (n : ℕ) :
    eulerSinhPartialProd x n < Real.sinh (π * x) := by
  have htend : Tendsto (eulerSinhPartialProd x) atTop (𝓝 (Real.sinh (π * x))) :=
    tendsto_euler_sinh_prod x
  have hle : ∀ m : ℕ, eulerSinhPartialProd x m ≤ Real.sinh (π * x) :=
    fun m ↦ (strictMono_eulerSinhPartialProd hx).monotone.ge_of_tendsto htend m
  exact (strictMono_eulerSinhPartialProd hx (Nat.lt_succ_self n)).trans_le (hle (n + 1))

/-- Every finite Euler `cosh` partial product at `x ≠ 0` is strictly below `Real.cosh (π * x)`. -/
theorem eulerCoshPartialProd_lt_cosh {x : ℝ} (hx : x ≠ 0) (n : ℕ) :
    eulerCoshPartialProd x n < Real.cosh (π * x) := by
  have htend : Tendsto (eulerCoshPartialProd x) atTop (𝓝 (Real.cosh (π * x))) :=
    tendsto_euler_cosh_prod x
  have hle : ∀ m : ℕ, eulerCoshPartialProd x m ≤ Real.cosh (π * x) :=
    fun m ↦ (strictMono_eulerCoshPartialProd hx).monotone.ge_of_tendsto htend m
  exact (strictMono_eulerCoshPartialProd hx (Nat.lt_succ_self n)).trans_le (hle (n + 1))

/-- Non-vacuity witness at `x = 1`: exact values at `n = 0, 1` and strict gap below `sinh π`. -/
theorem euler_sinh_prod_one_witness :
    eulerSinhPartialProd 1 0 = π ∧
      eulerSinhPartialProd 1 1 = 2 * π ∧
      2 * π < Real.sinh π := by
  have hlt := eulerSinhPartialProd_lt_sinh zero_lt_one 1
  have hval : eulerSinhPartialProd 1 1 = 2 * π := by
    rw [eulerSinhPartialProd_succ, eulerSinhPartialProd_zero]
    norm_num
    ring
  refine ⟨by simp, hval, ?_⟩
  rw [hval, mul_one] at hlt
  exact hlt

/-- Boundary sharpness witness at `x = 0`: `eulerCoshPartialProd 0 n = 1 = Real.cosh (π * 0)`
for every `n : ℕ`, showing `x ≠ 0` is necessary for strict inequality. -/
theorem euler_cosh_prod_zero_witness (n : ℕ) :
    eulerCoshPartialProd 0 n = 1 ∧ Real.cosh (π * 0) = 1 := by
  simp [eulerCoshPartialProd_def]

end Real
