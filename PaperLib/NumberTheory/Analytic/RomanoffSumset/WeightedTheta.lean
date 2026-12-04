/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Analytic.GaussianTheta

import PaperLib.NumberTheory.Analytic.RomanoffSumset.FareyDissection
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Quaternary Sign Vector, Rational Poisson Transformation, and Truncated Lorentzian Error

This module defines the quaternary sign vector `quatSignInt` (`(1, 1, -1, -1)` on `Fin 4`) and
provides three specialized bridges connecting the general Gaussian-weighted unary theta series
`PaperLib.NumberTheory.Analytic.weightedTheta`, balanced square-root pairing, and Lorentzian
integrability (from `PaperLib.NumberTheory.Analytic.GaussianTheta`) with the shifted Jacobi theta
Poisson summation formula and full-line Lorentzian Fourier integral (from
`PaperLib.NumberTheory.Analytic.RomanoffSumset.FareyDissection`).

The general unary theta series, Gaussian tail estimates, diagonal Parseval identity and lattice-box
lower bound, Lorentzian outer-tail and nonzero-frequency integral bounds, and negative-power
divisor bounds live in `PaperLib.NumberTheory.Analytic.GaussianTheta` and
`PaperLib.NumberTheory.ArithmeticFunction.DivisorPowerBound`. All declarations here are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.NumberTheory.Analytic.RomanoffSumset.quatSignInt`

## Main results

- `PaperLib.NumberTheory.Analytic.RomanoffSumset.quatSignInt_def`
- `PaperLib.NumberTheory.Analytic.RomanoffSumset.quatSignInt_zero`
- `PaperLib.NumberTheory.Analytic.RomanoffSumset.quatSignInt_one`
- `PaperLib.NumberTheory.Analytic.RomanoffSumset.quatSignInt_two`
- `PaperLib.NumberTheory.Analytic.RomanoffSumset.quatSignInt_three`
- `PaperLib.NumberTheory.Analytic.RomanoffSumset.quatSignInt_unit`
- `PaperLib.NumberTheory.Analytic.RomanoffSumset.quatSignInt_abs_le_one`
- `PaperLib.NumberTheory.Analytic.RomanoffSumset.weightedTheta_poisson_at_rational`
- `PaperLib.NumberTheory.Analytic.RomanoffSumset.prod_four_cpow_half_eq_lorentzian`
- `PaperLib.NumberTheory.Analytic.RomanoffSumset.lorentzian_main_err_le`

## References

- R. C. Vaughan, *The Hardy-Littlewood Method*, 2nd ed., Cambridge Tracts in Mathematics 125,
  Cambridge University Press, 1997 (`doi:10.1017/cbo9780511470929`).
-/

public section

namespace PaperLib.NumberTheory.Analytic.RomanoffSumset

open Filter Finset MeasureTheory Real
open scoped Topology
open PaperLib.NumberTheory.Analytic
open PaperLib.NumberTheory.RomanoffSumset (shiftedTheta_poisson integral_lorentzian_cexp)

/-! ### 1. Quaternary Sign Vector -/

/-- Sign vector `(1, 1, -1, -1)` for the quaternary form `x₀² + x₁² - x₂² - x₃²`. -/
def quatSignInt (j : Fin 4) : ℤ :=
  if j.val < 2 then 1 else -1

/-- Definitional unfolding of `quatSignInt`. -/
theorem quatSignInt_def (j : Fin 4) : quatSignInt j = if j.val < 2 then 1 else -1 := by rfl

/-- Value of `quatSignInt` at index `0`. -/
@[simp] theorem quatSignInt_zero : quatSignInt 0 = 1 := by rfl

/-- Value of `quatSignInt` at index `1`. -/
@[simp] theorem quatSignInt_one : quatSignInt 1 = 1 := by rfl

/-- Value of `quatSignInt` at index `2`. -/
@[simp] theorem quatSignInt_two : quatSignInt 2 = -1 := by rfl

/-- Value of `quatSignInt` at index `3`. -/
@[simp] theorem quatSignInt_three : quatSignInt 3 = -1 := by rfl

/-- Every coordinate of `quatSignInt` equals `1` or `-1`. -/
theorem quatSignInt_unit (j : Fin 4) : quatSignInt j = 1 ∨ quatSignInt j = -1 := by
  by_cases hj : j.val < 2
  · exact Or.inl (by simp [quatSignInt, hj])
  · exact Or.inr (by simp [quatSignInt, hj])

/-- Every coordinate of `quatSignInt` has absolute value at most `1`. -/
theorem quatSignInt_abs_le_one (j : Fin 4) : |quatSignInt j| ≤ 1 := by
  rcases quatSignInt_unit j with h | h <;> simp [h]

/-! ### 2. Poisson Transformation at Rational Points and Square-Root Pairing -/

private lemma cpow_half_ofReal_sq_mul {D : ℕ} (hD : 1 ≤ D) (z : ℂ) :
    (((D : ℂ) ^ 2) * z) ^ (1 / 2 : ℂ) = (D : ℂ) * z ^ (1 / 2 : ℂ) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hcast : ((D : ℂ) ^ 2) = (((D : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.mul_cpow]
  · congr 1
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hhalf, ← Complex.ofReal_cpow (sq_nonneg (D : ℝ))]
    norm_cast
    rw [← Real.sqrt_eq_rpow, Nat.cast_pow, Real.sqrt_sq hD_pos.le]
  · rw [Complex.arg_ofReal_of_nonneg (sq_nonneg (D : ℝ)), zero_add]
    exact ⟨Complex.neg_pi_lt_arg z, Complex.arg_le_pi z⟩

/-- Poisson transformation of `weightedTheta D Y` at `ε * (a / q + β)` for any integer `ε : ℤ`,
deduced from `shiftedTheta_poisson`. -/
theorem weightedTheta_poisson_at_rational
    {D : ℕ} (hD : 1 ≤ D) {Y : ℝ} (hY : 0 < Y) {q : ℕ} (hq : 1 ≤ q)
    (a : ℤ) (ε : ℤ) (β : ℝ) :
    weightedTheta D Y ((ε : ℝ) * ((a : ℝ) / (q : ℝ) + β)) =
      (1 / ((q : ℂ) * (D : ℂ) *
        ((((Y ^ (-2 : ℤ) : ℝ) : ℂ) - 2 * Complex.I * (ε : ℂ) * (β : ℂ)) ^ (1 / 2 : ℂ)))) *
        ∑' h : ℤ,
          (∑ r ∈ Finset.range q,
            Complex.exp (2 * Real.pi * Complex.I *
              ((ε * a * (D : ℤ) ^ 2 * (r : ℤ) ^ 2 + h * (r : ℤ) : ℤ) : ℂ) / (q : ℂ))) *
          Complex.exp (-(Real.pi : ℂ) * (h : ℂ) ^ 2 /
            ((q : ℂ) ^ 2 * (D : ℂ) ^ 2 *
              (((Y ^ (-2 : ℤ) : ℝ) : ℂ) - 2 * Complex.I * (ε : ℂ) * (β : ℂ)))) := by
  let z : ℂ := ((Y ^ (-2 : ℤ) : ℝ) : ℂ) - 2 * Complex.I * (ε : ℂ) * (β : ℂ)
  let w : ℂ := (D : ℂ) ^ 2 * z
  have hz_re : 0 < z.re := by
    have hre : z.re = Y ^ (-2 : ℤ) := by
      simp only [z, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_im,
        Complex.intCast_re, Complex.intCast_im]
      ring
    rw [hre]
    positivity
  have hw_re : 0 < w.re := by
    have hre : w.re = (D : ℝ) ^ 2 * z.re := by
      have hc : (D : ℂ) ^ 2 = (((D : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [show w = (((D : ℝ) ^ 2 : ℝ) : ℂ) * z from by rw [← hc], Complex.re_ofReal_mul]
    rw [hre]
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
    positivity
  have hterm_eq : ∀ n : ℤ,
      Complex.exp (-(Real.pi : ℂ) *
        (((Y ^ (-2 : ℤ) : ℝ) : ℂ) -
          2 * Complex.I * (((ε : ℝ) * ((a : ℝ) / (q : ℝ) + β) : ℝ) : ℂ)) *
        (((D : ℤ) * n : ℤ) : ℂ) ^ 2) =
      Complex.exp
          (2 * Real.pi * Complex.I * ((ε * a * (D : ℤ) ^ 2 * n ^ 2 : ℤ) : ℂ) / (q : ℂ)) *
        Complex.exp (-(Real.pi : ℂ) * w * (n : ℂ) ^ 2) := fun n ↦ by
    rw [← Complex.exp_add]
    congr 1
    simp only [w, z, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Complex.ofReal_mul,
      Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_natCast]
    ring
  have hsum_all : Summable (fun n : ℤ ↦
      Complex.exp
          (2 * Real.pi * Complex.I * ((ε * a * (D : ℤ) ^ 2 * n ^ 2 : ℤ) : ℂ) / (q : ℂ)) *
        Complex.exp (-(Real.pi : ℂ) * w * (n : ℂ) ^ 2)) :=
    (summable_weightedTheta_term hD hY ((ε : ℝ) * ((a : ℝ) / (q : ℝ) + β))).congr hterm_eq
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hqC0 : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  let e : ℤ ≃ Fin q × ℤ :=
    { toFun := fun n ↦ (⟨(n % (q : ℤ)).toNat, by
        have hlt := Int.emod_lt_of_pos n (by omega : (0 : ℤ) < (q : ℤ))
        have hnn := Int.emod_nonneg n hq0
        omega⟩, n / (q : ℤ))
      invFun := fun ⟨r, k⟩ ↦ (q : ℤ) * k + (r.val : ℤ)
      left_inv := fun n ↦ by
        have hnn := Int.emod_nonneg n hq0
        simp only [Int.toNat_of_nonneg hnn]
        exact Int.mul_ediv_add_emod n (q : ℤ)
      right_inv := fun ⟨⟨r, hr⟩, k⟩ ↦ by
        have hdiv : ((q : ℤ) * k + (r : ℤ)) / (q : ℤ) = k := by
          rw [add_comm, Int.add_mul_ediv_left _ _ hq0,
            Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast hr), zero_add]
        have hmod : ((q : ℤ) * k + (r : ℤ)) % (q : ℤ) = (r : ℤ) := by
          rw [add_comm, Int.add_mul_emod_self_left,
            Int.emod_eq_of_lt (by omega) (by exact_mod_cast hr)]
        ext
        · simp [hmod]
        · exact hdiv }
  have hsplit : weightedTheta D Y ((ε : ℝ) * ((a : ℝ) / (q : ℝ) + β)) =
      ∑ r ∈ Finset.range q,
        Complex.exp (2 * Real.pi * Complex.I *
          ((ε * a * (D : ℤ) ^ 2 * (r : ℤ) ^ 2 : ℤ) : ℂ) / (q : ℂ)) *
        ∑' k : ℤ, Complex.exp (-(Real.pi : ℂ) * w * ((q : ℂ) * (k : ℂ) + (r : ℂ)) ^ 2) := by
    rw [weightedTheta_def, tsum_congr hterm_eq, ← e.symm.tsum_eq]
    have hprod_sum : Summable (fun p : Fin q × ℤ ↦
        Complex.exp (2 * Real.pi * Complex.I *
          ((ε * a * (D : ℤ) ^ 2 * (e.symm p) ^ 2 : ℤ) : ℂ) / (q : ℂ)) *
        Complex.exp (-(Real.pi : ℂ) * w * ((e.symm p : ℤ) : ℂ) ^ 2)) :=
      (e.symm.summable_iff).mpr hsum_all
    rw [hprod_sum.tsum_prod'
        (fun r ↦ hprod_sum.comp_injective fun _ _ h ↦ (Prod.mk.inj h).right),
      tsum_fintype, Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrq : r < q := Finset.mem_range.mp hr
    simp only [hrq, ↓reduceDIte, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hper : Complex.exp (2 * Real.pi * Complex.I *
          ((ε * a * (D : ℤ) ^ 2 * ((q : ℤ) * k + (r : ℤ)) ^ 2 : ℤ) : ℂ) / (q : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I *
          ((ε * a * (D : ℤ) ^ 2 * (r : ℤ) ^ 2 : ℤ) : ℂ) / (q : ℂ)) := by
      have hexp :
          2 * Real.pi * Complex.I *
              ((ε * a * (D : ℤ) ^ 2 * ((q : ℤ) * k + (r : ℤ)) ^ 2 : ℤ) : ℂ) / (q : ℂ) =
            2 * Real.pi * Complex.I *
              ((ε * a * (D : ℤ) ^ 2 * (r : ℤ) ^ 2 : ℤ) : ℂ) / (q : ℂ) +
            ((ε * a * (D : ℤ) ^ 2 * ((q : ℤ) * k ^ 2 + 2 * k * (r : ℤ)) : ℤ) : ℂ) *
              (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hqC0]
        ring
      rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simp only [e, Equiv.coe_fn_symm_mk]
    rw [hper]
    push_cast
    rfl
  rw [hsplit]
  have hpois : ∀ r ∈ Finset.range q,
      (∑' k : ℤ, Complex.exp (-(Real.pi : ℂ) * w * ((q : ℂ) * (k : ℂ) + (r : ℂ)) ^ 2)) =
        1 / ((q : ℂ) * (D : ℂ) * z ^ (1 / 2 : ℂ)) *
          ∑' h : ℤ, Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (r : ℂ) / (q : ℂ) -
            (Real.pi : ℂ) * (h : ℂ) ^ 2 / ((q : ℂ) ^ 2 * w)) := fun r _ ↦ by
    have hp := shiftedTheta_poisson hw_re hq (r : ℤ)
    rw [cpow_half_ofReal_sq_mul hD z] at hp
    simpa [Int.cast_natCast, mul_assoc] using hp
  have hsum_h : ∀ r : ℕ, Summable (fun h : ℤ ↦
      Complex.exp (2 * Real.pi * Complex.I *
        ((ε * a * (D : ℤ) ^ 2 * (r : ℤ) ^ 2 + h * (r : ℤ) : ℤ) : ℂ) / (q : ℂ)) *
      Complex.exp (-(Real.pi : ℂ) * (h : ℂ) ^ 2 / ((q : ℂ) ^ 2 * w))) := fun r ↦ by
    have hw_inv_re : 0 < (Real.pi / ((q : ℂ) ^ 2 * w)).re := by
      have hq2w_re : 0 < ((q : ℂ) ^ 2 * w).re := by
        have hc : (q : ℂ) ^ 2 = (((q : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
        rw [hc]
        simp only [Complex.re_ofReal_mul]
        have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
        positivity
      rw [div_eq_mul_inv, Complex.re_ofReal_mul, Complex.inv_re]
      have hne : ((q : ℂ) ^ 2 * w) ≠ 0 := by
        intro h0
        rw [h0, Complex.zero_re] at hq2w_re
        exact lt_irrefl 0 hq2w_re
      have hns : 0 < Complex.normSq ((q : ℂ) ^ 2 * w) := Complex.normSq_pos.mpr hne
      positivity
    refine Summable.of_norm_bounded (summable_exp_neg_mul_int_sq hw_inv_re) (fun h ↦ ?_)
    rw [norm_mul, Complex.norm_exp, Complex.norm_exp]
    have hre1 : (2 * Real.pi * Complex.I *
        ((ε * a * (D : ℤ) ^ 2 * (r : ℤ) ^ 2 + h * (r : ℤ) : ℤ) : ℂ) / (q : ℂ)).re = 0 := by
      have hreal : ((ε * a * (D : ℤ) ^ 2 * (r : ℤ) ^ 2 + h * (r : ℤ) : ℤ) : ℂ) / (q : ℂ) =
          ((((ε * a * (D : ℤ) ^ 2 * (r : ℤ) ^ 2 + h * (r : ℤ) : ℤ) : ℝ) /
            (q : ℝ) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [mul_div_assoc, hreal]
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
      ring
    have hre2 : (-(Real.pi : ℂ) * (h : ℂ) ^ 2 / ((q : ℂ) ^ 2 * w)).re =
        -((Real.pi : ℂ) / ((q : ℂ) ^ 2 * w)).re * (h : ℝ) ^ 2 := by
      have hc : (-(Real.pi : ℂ) * (h : ℂ) ^ 2 / ((q : ℂ) ^ 2 * w)) =
          -(((h : ℝ) ^ 2 : ℝ) : ℂ) * ((Real.pi : ℂ) / ((q : ℂ) ^ 2 * w)) := by
        push_cast; ring
      rw [hc, neg_mul, Complex.neg_re, Complex.re_ofReal_mul]
      ring
    rw [hre1, Real.exp_zero, one_mul, hre2]
  have hrewrite :
      (∑ r ∈ Finset.range q,
        Complex.exp (2 * Real.pi * Complex.I *
          ((ε * a * (D : ℤ) ^ 2 * (r : ℤ) ^ 2 : ℤ) : ℂ) / (q : ℂ)) *
        ∑' k : ℤ, Complex.exp (-(Real.pi : ℂ) * w * ((q : ℂ) * (k : ℂ) + (r : ℂ)) ^ 2)) =
      1 / ((q : ℂ) * (D : ℂ) * z ^ (1 / 2 : ℂ)) *
        ∑ r ∈ Finset.range q, ∑' h : ℤ,
          Complex.exp (2 * Real.pi * Complex.I *
            ((ε * a * (D : ℤ) ^ 2 * (r : ℤ) ^ 2 + h * (r : ℤ) : ℤ) : ℂ) / (q : ℂ)) *
          Complex.exp (-(Real.pi : ℂ) * (h : ℂ) ^ 2 / ((q : ℂ) ^ 2 * w)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [hpois r hr]
    rw [show Complex.exp (2 * Real.pi * Complex.I *
            ((ε * a * (D : ℤ) ^ 2 * (r : ℤ) ^ 2 : ℤ) : ℂ) / (q : ℂ)) *
          (1 / ((q : ℂ) * (D : ℂ) * z ^ (1 / 2 : ℂ)) *
            ∑' h : ℤ, Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (r : ℂ) / (q : ℂ) -
              (Real.pi : ℂ) * (h : ℂ) ^ 2 / ((q : ℂ) ^ 2 * w))) =
        1 / ((q : ℂ) * (D : ℂ) * z ^ (1 / 2 : ℂ)) *
          (Complex.exp (2 * Real.pi * Complex.I *
            ((ε * a * (D : ℤ) ^ 2 * (r : ℤ) ^ 2 : ℤ) : ℂ) / (q : ℂ)) *
          ∑' h : ℤ, Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (r : ℂ) / (q : ℂ) -
            (Real.pi : ℂ) * (h : ℂ) ^ 2 / ((q : ℂ) ^ 2 * w))) by ring]
    congr 1
    rw [← tsum_mul_left]
    refine tsum_congr fun h ↦ ?_
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hrewrite, ← Summable.tsum_finsetSum (fun r _ ↦ hsum_h r)]
  congr 1
  refine tsum_congr fun h ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [w, z, mul_assoc]

/-- The four square-root factors over `quatSignInt = (1, 1, -1, -1)` pair cleanly into the real
Lorentzian denominator `Y ^ (-4 : ℤ) + 4 * β ^ 2`, deduced from
`prod_cpow_half_balanced_eq_lorentzian`. -/
theorem prod_four_cpow_half_eq_lorentzian {Y : ℝ} (hY : 0 < Y) (β : ℝ) :
    (∏ j : Fin 4,
      ((((Y ^ (-2 : ℤ) : ℝ) : ℂ) -
        2 * Complex.I * (quatSignInt j : ℂ) * (β : ℂ)) ^ (1 / 2 : ℂ))) =
      (((Y ^ (-4 : ℤ) + 4 * β ^ 2 : ℝ) : ℂ)) := by
  have hcard1 : (Finset.univ.filter fun j : Fin 4 ↦ quatSignInt j = 1).card = 2 := by decide
  have hcardM1 : (Finset.univ.filter fun j : Fin 4 ↦ quatSignInt j = -1).card = 2 := by decide
  have hbal : (Finset.univ.filter fun j : Fin 4 ↦ quatSignInt j = 1).card =
      (Finset.univ.filter fun j : Fin 4 ↦ quatSignInt j = -1).card :=
    hcard1.trans hcardM1.symm
  have h := prod_cpow_half_balanced_eq_lorentzian quatSignInt_unit hbal hY β
  rw [hcard1] at h
  refine h.trans ?_
  congr 1
  exact Real.sq_sqrt (by positivity)

/-! ### 3. Truncated Lorentzian Fourier Integral Error Bound -/

/-- Truncated Lorentzian Fourier integral error bound: for `Y > 0`, `A > 0`, and `m : ℝ`,
`‖(∫ β in (-A)..A, exp (-2π i m β) / (Y ^ (-4) + 4 β²)) - (π / 2) Y² exp (-π |m| / Y²)‖ ≤
1 / (2 A)`. -/
theorem lorentzian_main_err_le {Y A : ℝ} (hY : 0 < Y) (hA : 0 < A) (m : ℝ) :
    ‖(∫ β in (-A)..A,
        Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (β : ℂ)) /
          (((Y ^ (-4 : ℤ) + 4 * β ^ 2 : ℝ) : ℂ))) -
      ((Real.pi / 2 * Y ^ 2 * Real.exp (-Real.pi * |m| / Y ^ 2) : ℝ) : ℂ)‖ ≤
      1 / (2 * A) := by
  let f : ℝ → ℂ := fun β ↦
    Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (β : ℂ)) /
      (((Y ^ (-4 : ℤ) + 4 * β ^ 2 : ℝ) : ℂ))
  have hf_norm : ∀ β : ℝ, ‖f β‖ = (Y ^ (-4 : ℤ) + 4 * β ^ 2)⁻¹ := fun β ↦ by
    simp only [f, norm_div, Complex.norm_exp, Complex.norm_real]
    have hre : (-2 * Real.pi * Complex.I * (m : ℂ) * (β : ℂ)).re = 0 := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre, Real.exp_zero, Real.norm_of_nonneg (by positivity), one_div]
  have hf_int : Integrable f volume := by
    refine (integrable_lorentzian_real hY).mono' ?_
      (Filter.Eventually.of_forall fun β ↦ (hf_norm β).le)
    refine (Continuous.div (by fun_prop) (by fun_prop) (fun β ↦ ?_)).aestronglyMeasurable
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  rw [← integral_lorentzian_cexp hY m]
  have hIoc : (∫ β in (-A)..A, f β) = ∫ β in Set.Ioc (-A) A, f β :=
    intervalIntegral.integral_of_le (by linarith)
  have hdiff : (∫ β in Set.Ioc (-A) A, f β) - (∫ β : ℝ, f β) =
      -(∫ β in (Set.Ioc (-A) A)ᶜ, f β) := by
    have hadd :
        (∫ β in Set.Ioc (-A) A, f β) + (∫ β in (Set.Ioc (-A) A)ᶜ, f β) = ∫ β : ℝ, f β :=
      integral_add_compl (s := Set.Ioc (-A) A) measurableSet_Ioc hf_int
    rw [← hadd]
    ring
  rw [hIoc, hdiff, norm_neg]
  have hcompl_eq : (Set.Ioc (-A) A)ᶜ = Set.Iic (-A) ∪ Set.Ioi A := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_Ioc, Set.mem_union, Set.mem_Iic, Set.mem_Ioi]
    constructor
    · intro hx
      by_cases h1 : x ≤ -A
      · exact Or.inl h1
      · exact Or.inr (lt_of_not_ge fun h2 ↦ hx ⟨lt_of_not_ge h1, h2⟩)
    · rintro (h | h) ⟨h1, h2⟩ <;> linarith
  have hdisj : Disjoint (Set.Iic (-A)) (Set.Ioi A) :=
    Set.disjoint_left.mpr fun x h1 h2 ↦ by linarith [Set.mem_Iic.mp h1, Set.mem_Ioi.mp h2]
  have hbound : ‖∫ β in (Set.Ioc (-A) A)ᶜ, f β‖ ≤
      ∫ β in (Set.Ioc (-A) A)ᶜ, (Y ^ (-4 : ℤ) + 4 * β ^ 2)⁻¹ := by
    calc ‖∫ β in (Set.Ioc (-A) A)ᶜ, f β‖
        ≤ ∫ β in (Set.Ioc (-A) A)ᶜ, ‖f β‖ := norm_integral_le_integral_norm _
      _ = ∫ β in (Set.Ioc (-A) A)ᶜ, (Y ^ (-4 : ℤ) + 4 * β ^ 2)⁻¹ :=
          setIntegral_congr_fun measurableSet_Ioc.compl (fun β _ ↦ hf_norm β)
  have hsplit : (∫ β in (Set.Ioc (-A) A)ᶜ, (Y ^ (-4 : ℤ) + 4 * β ^ 2)⁻¹) =
      (∫ β in Set.Iic (-A), (Y ^ (-4 : ℤ) + 4 * β ^ 2)⁻¹) +
        (∫ β in Set.Ioi A, (Y ^ (-4 : ℤ) + 4 * β ^ 2)⁻¹) := by
    rw [hcompl_eq, setIntegral_union hdisj measurableSet_Ioi
      (integrable_lorentzian_real hY).integrableOn
      (integrable_lorentzian_real hY).integrableOn]
  have hright : (∫ β in Set.Ioi A, (Y ^ (-4 : ℤ) + 4 * β ^ 2)⁻¹) ≤ 1 / (4 * A) := by
    have hcomp : IntegrableOn (fun β : ℝ ↦ (4 * β ^ 2)⁻¹) (Set.Ioi A) volume := by
      have h2 := integrableOn_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num) hA
      refine IntegrableOn.congr_fun (h2.const_mul (4 : ℝ)⁻¹)
        (fun β hβ ↦ ?_) measurableSet_Ioi
      have hβpos : 0 < β := lt_trans hA hβ
      rw [mul_inv, ← Real.rpow_natCast β 2, ← Real.rpow_neg hβpos.le]
      norm_num
    have hmono : (∫ β in Set.Ioi A, (Y ^ (-4 : ℤ) + 4 * β ^ 2)⁻¹) ≤
        ∫ β in Set.Ioi A, (4 * β ^ 2)⁻¹ := by
      refine setIntegral_mono_on (integrable_lorentzian_real hY).integrableOn hcomp
        measurableSet_Ioi (fun β hβ ↦ ?_)
      have hβpos : 0 < β := lt_trans hA hβ
      exact inv_anti₀ (by positivity)
        (by linarith [show (0 : ℝ) < Y ^ (-4 : ℤ) by positivity])
    have heval : (∫ β in Set.Ioi A, (4 * β ^ 2)⁻¹) = 1 / (4 * A) := by
      have h1 : (fun β : ℝ ↦ (4 * β ^ 2)⁻¹) = fun β : ℝ ↦ (4 : ℝ)⁻¹ * β ^ (-2 : ℝ) := by
        ext β
        by_cases h0 : β = 0
        · subst h0; simp [Real.zero_rpow (show (-2 : ℝ) ≠ 0 by norm_num)]
        · rw [mul_inv, show (β ^ 2)⁻¹ = β ^ (-2 : ℝ) by
            rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg,
              zpow_ofNat]]
      rw [h1, integral_const_mul, integral_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num) hA]
      rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
      ring
    exact hmono.trans heval.le
  have hleft : (∫ β in Set.Iic (-A), (Y ^ (-4 : ℤ) + 4 * β ^ 2)⁻¹) =
      ∫ β in Set.Ioi A, (Y ^ (-4 : ℤ) + 4 * β ^ 2)⁻¹ := by
    have hneg := integral_comp_neg_Ioi (f := fun β : ℝ ↦ (Y ^ (-4 : ℤ) + 4 * β ^ 2)⁻¹) A
    exact hneg.symm.trans (setIntegral_congr_fun measurableSet_Ioi fun β _ ↦ by ring_nf)
  have hsum : 1 / (4 * A) + 1 / (4 * A) = 1 / (2 * A) := by ring
  linarith [hbound, hsplit, hright, hleft, hsum]

/-! ### 4. Sanity Checks -/

example (β : ℝ) :
    (∏ j : Fin 4,
      ((((1 : ℝ) ^ (-2 : ℤ) : ℝ) : ℂ) -
        2 * Complex.I * (quatSignInt j : ℂ) * (β : ℂ)) ^ (1 / 2 : ℂ)) =
      (((1 ^ (-4 : ℤ) + 4 * β ^ 2 : ℝ) : ℂ)) :=
  prod_four_cpow_half_eq_lorentzian one_pos β

example :
    ‖(∫ β in (-1 : ℝ)..1,
        Complex.exp (-2 * Real.pi * Complex.I * (0 : ℂ) * (β : ℂ)) /
          ((((1 : ℝ) ^ (-4 : ℤ) + 4 * β ^ 2 : ℝ) : ℂ))) -
      ((Real.pi / 2 * (1 : ℝ) ^ 2 * Real.exp (-Real.pi * |(0 : ℝ)| / (1 : ℝ) ^ 2) : ℝ) : ℂ)‖ ≤
      1 / (2 * 1) :=
  lorentzian_main_err_le one_pos one_pos 0

end PaperLib.NumberTheory.Analytic.RomanoffSumset
