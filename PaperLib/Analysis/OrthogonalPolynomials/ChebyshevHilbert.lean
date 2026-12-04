module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev

import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevDeriv
import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevII
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Chebyshev Hilbert Transform, Weighted Derivatives, and First-Kind Orthogonality

This module extends Mathlib's `Polynomial.Chebyshev` with formal and real-analytic derivative
formulas for Chebyshev polynomials of the first and second kinds, the Cauchy principal value
Hilbert transform of semicircle-weighted Chebyshev polynomials of the second kind, and the
first-kind Chebyshev orthogonality relation on `[-1, 1]`.

## Main declarations

* Formal and real-analytic Chebyshev derivatives:
  `Polynomial.Chebyshev.derivative_T_succ`,
  `Polynomial.Chebyshev.one_sub_X_sq_sq_mul_iterate_derivative_three_T_succ`,
  `Polynomial.Chebyshev.iteratedDeriv_three_T_succ`.
* Derivatives of semicircle-weighted Chebyshev polynomials of the second kind:
  `Polynomial.Chebyshev.hasDerivAt_sqrt_one_sub_sq_mul_U`,
  `Polynomial.Chebyshev.deriv_sqrt_one_sub_sq_mul_U`,
  `Polynomial.Chebyshev.iteratedDeriv_three_sqrt_one_sub_sq_mul_U`.
* Cauchy principal value Hilbert transform on `(-1, 1)`:
  `Polynomial.Chebyshev.cauchyPV_sqrt_one_sub_sq_mul_U`.
* First-kind Chebyshev orthogonality on `[-1, 1]` and low-degree witnesses:
  `Polynomial.Chebyshev.integral_T_mul_T_div_sqrt_one_sub_sq`,
  `Polynomial.Chebyshev.chebyshev_hilbert_low_degree_witness`.
-/

@[expose] public section

open scoped Polynomial

namespace Polynomial.Chebyshev

open Polynomial

/-! ### Section 1: Formal and Real-Analytic Derivatives of `T_n` -/

section ChebyshevDerivatives

/-- First formal derivative of `T_{n + 1}` in terms of `U_n` over any commutative ring `R`:
`derivative (T R (n + 1)) = (n + 1 : R[X]) * U R n`. -/
theorem derivative_T_succ {R : Type*} [CommRing R] (n : ℤ) :
    derivative (T R (n + 1)) = (n + 1 : R[X]) * U R n := by
  rw [T_derivative_eq_U, add_sub_cancel_right, Int.cast_add, Int.cast_one]

/-- Denominator-free polynomial identity expressing `(1 - X ^ 2) ^ 2 * T_{k + 1}'''` in terms of
`U_k`, `T_{k + 2}`, and `U_{k + 2}` over any commutative ring `R`. -/
theorem one_sub_X_sq_sq_mul_iterate_derivative_three_T_succ
    {R : Type*} [CommRing R] (k : ℤ) :
    (1 - X ^ 2) ^ 2 * derivative^[3] (T R (k + 1)) =
      (k + 1 : R[X]) *
        (-(k + 2 : R[X]) * (k + 3 : R[X]) * (1 - X ^ 2) * U R k -
          3 * (k + 3 : R[X]) * T R (k + 2) + 3 * U R (k + 2)) := by
  have h1 := one_sub_X_sq_mul_iterate_derivative_T_eq_poly_in_T (R := R) (k + 1) 1
  have h2 := one_sub_X_sq_mul_derivative_derivative_T_eq_poly_in_T (R := R) (k + 1)
  have h3 := derivative_T_succ (R := R) k
  have hT2 : T R (k + 2) = X * T R (k + 1) - (1 - X ^ 2) * U R k := by
    have hb := one_sub_X_sq_mul_U_eq_pol_in_T R k
    linear_combination hb
  have hU1 : U R (k + 1) = X * U R k + T R (k + 1) := by
    have hc := T_eq_U_sub_X_mul_U R (k + 1)
    rw [add_sub_cancel_right] at hc
    linear_combination -hc
  have hU2 : U R (k + 2) = (2 * X ^ 2 - 1) * U R k + 2 * X * T R (k + 1) := by
    have hd := U_add_two R k
    linear_combination hd + 2 * X * hU1
  rw [Function.iterate_one] at h1
  push_cast at h1 h2
  linear_combination
    (1 - X ^ 2) * h1 + 3 * X * h2 +
      (3 * X ^ 2 - (1 - X ^ 2) * ((k + 1 : R[X]) ^ 2 - 1)) * h3 +
      3 * (k + 1 : R[X]) * (k + 3 : R[X]) * hT2 - 3 * (k + 1 : R[X]) * hU2

/-- Explicit formula for the third formal derivative of `T_{k + 1}` evaluated at any `t : ℝ`
with `1 - t ^ 2 ≠ 0`. -/
theorem iteratedDeriv_three_T_succ (k : ℕ) {t : ℝ} (ht : 1 - t ^ 2 ≠ 0) :
    (derivative^[3] (T ℝ ((k : ℤ) + 1))).eval t =
      -((k : ℝ) + 1) * (k + 2) * (k + 3) * (U ℝ k).eval t / (1 - t ^ 2) -
        3 * ((k : ℝ) + 1) * (k + 3) * (T ℝ (k + 2)).eval t / (1 - t ^ 2) ^ 2 +
        3 * ((k : ℝ) + 1) * (U ℝ (k + 2)).eval t / (1 - t ^ 2) ^ 2 := by
  have hpoly := congrArg (Polynomial.eval t)
    (one_sub_X_sq_sq_mul_iterate_derivative_three_T_succ (R := ℝ) (k : ℤ))
  simp only [eval_mul, eval_sub, eval_add, eval_pow, eval_one, eval_X, eval_neg, eval_ofNat,
    Int.cast_natCast, eval_natCast] at hpoly
  field_simp [ht]
  linear_combination hpoly

end ChebyshevDerivatives

/-! ### Section 2: Derivatives of Semicircle-Weighted `U_k` -/

section SemicircleWeightedDerivatives

private lemma hasDerivAt_sqrt_one_sub_sq {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2)) (-t / Real.sqrt (1 - t ^ 2)) t := by
  have hpos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hs_ne : Real.sqrt (1 - t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hinner : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * t) t := by
    have h := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)
    convert h using 1
    ring
  have hcomp : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2))
      (1 / (2 * Real.sqrt (1 - t ^ 2)) * (-2 * t)) t :=
    (Real.hasDerivAt_sqrt hpos.ne').comp t hinner
  convert hcomp using 1
  field_simp [hs_ne]

/-- Pointwise derivative of `x ↦ U_k(x) * √(1 - x ^ 2)` on `(-1, 1)`:
`(U_k(x) √(1 - x^2))' = -(k + 1) T_{k + 1}(x) / √(1 - x^2)`. -/
theorem hasDerivAt_sqrt_one_sub_sq_mul_U (k : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun x ↦ (U ℝ k).eval x * Real.sqrt (1 - x ^ 2))
      (-((k : ℝ) + 1) * (T ℝ (k + 1)).eval t / Real.sqrt (1 - t ^ 2)) t := by
  have hpos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hs_ne : Real.sqrt (1 - t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hs_sq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hpos.le
  have hprod := (Polynomial.hasDerivAt (U ℝ (k : ℤ)) t).mul (hasDerivAt_sqrt_one_sub_sq ht)
  have hrel := congrArg (Polynomial.eval t) (add_one_mul_T_eq_poly_in_U (R := ℝ) (k : ℤ))
  simp only [eval_mul, eval_add, eval_sub, eval_one, eval_pow, eval_X,
    Int.cast_natCast, eval_natCast] at hrel
  convert hprod using 1
  field_simp [hs_ne]
  rw [hs_sq]
  linear_combination -hrel

/-- Analytic first derivative of `x ↦ U_k(x) * √(1 - x ^ 2)` on `(-1, 1)`. -/
theorem deriv_sqrt_one_sub_sq_mul_U (k : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    deriv (fun x ↦ (U ℝ k).eval x * Real.sqrt (1 - x ^ 2)) t =
      -((k : ℝ) + 1) * (T ℝ (k + 1)).eval t / Real.sqrt (1 - t ^ 2) :=
  (hasDerivAt_sqrt_one_sub_sq_mul_U k ht).deriv

private lemma hasDerivAt_T_div_sqrt_one_sub_sq (k : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun x : ℝ ↦ (T ℝ ((k : ℤ) + 1)).eval x / Real.sqrt (1 - x ^ 2))
      (((1 - t ^ 2) * (T ℝ ((k : ℤ) + 1)).derivative.eval t +
          t * (T ℝ ((k : ℤ) + 1)).eval t) / Real.sqrt (1 - t ^ 2) ^ 3) t := by
  have hpos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hs_ne : Real.sqrt (1 - t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hs_sq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hpos.le
  have hquot := (Polynomial.hasDerivAt (T ℝ ((k : ℤ) + 1)) t).div
    (hasDerivAt_sqrt_one_sub_sq ht) hs_ne
  convert hquot using 1
  rw [show Real.sqrt (1 - t ^ 2) ^ 3 = Real.sqrt (1 - t ^ 2) ^ 2 * Real.sqrt (1 - t ^ 2) by ring]
  field_simp [hs_ne]
  rw [hs_sq]
  ring

private lemma hasDerivAt_second_stage_U (k : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt
      (fun x : ℝ ↦
        -((k : ℝ) + 1) *
          (((1 - x ^ 2) * (T ℝ ((k : ℤ) + 1)).derivative.eval x +
              x * (T ℝ ((k : ℤ) + 1)).eval x) / Real.sqrt (1 - x ^ 2) ^ 3))
      (((k : ℝ) + 1) *
        ((k : ℝ) * ((k : ℝ) + 2) * (1 - t ^ 2) * (T ℝ ((k : ℤ) + 1)).eval t -
          3 * t * (1 - t ^ 2) * (T ℝ ((k : ℤ) + 1)).derivative.eval t -
          3 * t ^ 2 * (T ℝ ((k : ℤ) + 1)).eval t) / Real.sqrt (1 - t ^ 2) ^ 5) t := by
  have hpos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hs_ne : Real.sqrt (1 - t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hs_sq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hpos.le
  let P : ℝ[X] := (1 - X ^ 2) * (T ℝ ((k : ℤ) + 1)).derivative + X * T ℝ ((k : ℤ) + 1)
  have hP_eval : ∀ x : ℝ, P.eval x =
      (1 - x ^ 2) * (T ℝ ((k : ℤ) + 1)).derivative.eval x + x * (T ℝ ((k : ℤ) + 1)).eval x := by
    intro x
    simp [P]
  have hP_deriv : P.derivative.eval t =
      -((k : ℝ) * ((k : ℝ) + 2)) * (T ℝ ((k : ℤ) + 1)).eval t := by
    have hode := congrArg (Polynomial.eval t)
      (one_sub_X_sq_mul_derivative_derivative_T_eq_poly_in_T (R := ℝ) ((k : ℤ) + 1))
    rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply] at hode
    simp only [eval_mul, eval_sub, eval_one, eval_pow, eval_X, eval_intCast] at hode
    push_cast at hode
    have hPd : P.derivative.eval t =
        (1 - t ^ 2) * (T ℝ ((k : ℤ) + 1)).derivative.derivative.eval t -
          t * (T ℝ ((k : ℤ) + 1)).derivative.eval t + (T ℝ ((k : ℤ) + 1)).eval t := by
      simp only [P, derivative_add, derivative_mul, derivative_sub, derivative_one,
        derivative_X_pow, derivative_X, eval_add, eval_sub, eval_mul, eval_zero, eval_one,
        eval_pow, eval_X, eval_C]
      ring
    linear_combination hPd + hode
  have hs3 : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2) ^ 3)
      (3 * Real.sqrt (1 - t ^ 2) ^ 2 * (-t / Real.sqrt (1 - t ^ 2))) t := by
    refine ((hasDerivAt_sqrt_one_sub_sq ht).pow 3).congr_deriv ?_
    simp
  have hs3_ne : Real.sqrt (1 - t ^ 2) ^ 3 ≠ 0 := pow_ne_zero 3 hs_ne
  have hquot := ((Polynomial.hasDerivAt P t).div hs3 hs3_ne).const_mul (-((k : ℝ) + 1))
  have hfun : (fun x : ℝ ↦
      -((k : ℝ) + 1) *
        (((1 - x ^ 2) * (T ℝ ((k : ℤ) + 1)).derivative.eval x +
            x * (T ℝ ((k : ℤ) + 1)).eval x) / Real.sqrt (1 - x ^ 2) ^ 3)) =
      fun x : ℝ ↦ -((k : ℝ) + 1) * (P.eval x / Real.sqrt (1 - x ^ 2) ^ 3) := by
    ext x
    rw [hP_eval]
  rw [hfun]
  refine hquot.congr_deriv ?_
  rw [hP_deriv, hP_eval,
    show (Real.sqrt (1 - t ^ 2) ^ 3) ^ 2 =
      Real.sqrt (1 - t ^ 2) ^ 5 * Real.sqrt (1 - t ^ 2) by ring,
    show Real.sqrt (1 - t ^ 2) ^ 5 =
      Real.sqrt (1 - t ^ 2) ^ 2 * Real.sqrt (1 - t ^ 2) ^ 2 * Real.sqrt (1 - t ^ 2) by ring]
  field_simp [hs_ne]
  rw [hs_sq]
  ring

/-- Analytic third derivative of `x ↦ U_k(x) * √(1 - x ^ 2)` on `(-1, 1)`. -/
theorem iteratedDeriv_three_sqrt_one_sub_sq_mul_U (k : ℕ) {t : ℝ}
    (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    iteratedDeriv 3 (fun x ↦ (U ℝ k).eval x * Real.sqrt (1 - x ^ 2)) t =
      ((k : ℝ) + 1) * (k + 2) * (k + 3) * (T ℝ (k + 1)).eval t /
          Real.sqrt (1 - t ^ 2) ^ 3 -
        3 * ((k : ℝ) + 1) * (k + 3) * (U ℝ (k + 1)).eval t /
          Real.sqrt (1 - t ^ 2) ^ 3 -
        3 * ((k : ℝ) + 1) * (T ℝ (k + 3)).eval t /
          Real.sqrt (1 - t ^ 2) ^ 5 := by
  have hpos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hs_ne : Real.sqrt (1 - t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hs_sq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hpos.le
  let g : ℝ → ℝ := fun x ↦ (U ℝ k).eval x * Real.sqrt (1 - x ^ 2)
  let g₁ : ℝ → ℝ := fun x ↦ -((k : ℝ) + 1) * (T ℝ ((k : ℤ) + 1)).eval x / Real.sqrt (1 - x ^ 2)
  let g₂ : ℝ → ℝ := fun x ↦
    -((k : ℝ) + 1) *
      (((1 - x ^ 2) * (T ℝ ((k : ℤ) + 1)).derivative.eval x +
          x * (T ℝ ((k : ℤ) + 1)).eval x) / Real.sqrt (1 - x ^ 2) ^ 3)
  have hnhds : Set.Ioo (-1 : ℝ) 1 ∈ nhds t := Ioo_mem_nhds ht.1 ht.2
  have heq1 : deriv g =ᶠ[nhds t] g₁ := by
    filter_upwards [hnhds] with x hx
    have h := deriv_sqrt_one_sub_sq_mul_U k hx
    have hk1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
    simpa [g, g₁, hk1] using h
  have heq2 : deriv g₁ =ᶠ[nhds t] g₂ := by
    filter_upwards [hnhds] with x hx
    have h := ((hasDerivAt_T_div_sqrt_one_sub_sq k hx).const_mul (-((k : ℝ) + 1))).deriv
    have hfun : (fun y : ℝ ↦ -((k : ℝ) + 1) * ((T ℝ ((k : ℤ) + 1)).eval y /
        Real.sqrt (1 - y ^ 2))) = g₁ := by
      ext y; simp [g₁]; ring
    rw [hfun] at h
    simpa [g₂] using h
  have hstep1 : iteratedDeriv 3 g t = iteratedDeriv 2 g₁ t := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, iteratedDeriv_succ']
    exact heq1.iteratedDeriv_eq 2
  have hstep2 : iteratedDeriv 2 g₁ t = deriv g₂ t := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ', iteratedDeriv_one]
    exact heq2.deriv_eq
  have hval : iteratedDeriv 3 g t =
      ((k : ℝ) + 1) *
        ((k : ℝ) * ((k : ℝ) + 2) * (1 - t ^ 2) * (T ℝ ((k : ℤ) + 1)).eval t -
          3 * t * (1 - t ^ 2) * (T ℝ ((k : ℤ) + 1)).derivative.eval t -
          3 * t ^ 2 * (T ℝ ((k : ℤ) + 1)).eval t) / Real.sqrt (1 - t ^ 2) ^ 5 := by
    rw [hstep1, hstep2]
    exact (hasDerivAt_second_stage_U k ht).deriv
  change iteratedDeriv 3 g t = _
  rw [hval]
  have hdT : (T ℝ ((k : ℤ) + 1)).derivative.eval t = ((k : ℝ) + 1) * (U ℝ k).eval t := by
    have h := congrArg (Polynomial.eval t) (derivative_T_succ (R := ℝ) (k : ℤ))
    simpa using h
  have hU1 : (U ℝ ((k : ℤ) + 1)).eval t =
      t * (U ℝ k).eval t + (T ℝ ((k : ℤ) + 1)).eval t := by
    have h := congrArg (Polynomial.eval t) (T_eq_U_sub_X_mul_U ℝ ((k : ℤ) + 1))
    simp only [eval_sub, eval_mul, eval_X, add_sub_cancel_right] at h
    linarith
  have hT2 : (T ℝ ((k : ℤ) + 2)).eval t =
      t * (T ℝ ((k : ℤ) + 1)).eval t - (1 - t ^ 2) * (U ℝ k).eval t := by
    have hb := congrArg (Polynomial.eval t) (one_sub_X_sq_mul_U_eq_pol_in_T ℝ (k : ℤ))
    simp only [eval_sub, eval_mul, eval_X, eval_one, eval_pow] at hb
    linarith
  have hT3 : (T ℝ ((k : ℤ) + 3)).eval t =
      (2 * t ^ 2 - 1) * (T ℝ ((k : ℤ) + 1)).eval t -
        2 * t * (1 - t ^ 2) * (U ℝ k).eval t := by
    have ha := congrArg (Polynomial.eval t) (T_add_two ℝ ((k : ℤ) + 1))
    have hk3 : (k : ℤ) + 1 + 2 = (k : ℤ) + 3 := by ring
    have hk2 : (k : ℤ) + 1 + 1 = (k : ℤ) + 2 := by ring
    simp only [eval_sub, eval_mul, eval_ofNat, eval_X, hk3, hk2] at ha
    rw [ha, hT2]
    ring
  rw [show Real.sqrt (1 - t ^ 2) ^ 5 =
      Real.sqrt (1 - t ^ 2) ^ 2 * Real.sqrt (1 - t ^ 2) ^ 3 by ring, hs_sq,
    hdT, hU1, hT3]
  have hs3_ne : Real.sqrt (1 - t ^ 2) ^ 3 ≠ 0 := pow_ne_zero 3 hs_ne
  rw [div_eq_iff (mul_ne_zero hpos.ne' hs3_ne)]
  field_simp [hs3_ne]
  ring

end SemicircleWeightedDerivatives

/-! ### Section 3: Cauchy Principal Value Hilbert Transform of `U_k(τ) √(1 - τ²)` -/

section CauchyPrincipalValue

private noncomputable def chebyshevHilbertTrigPoly (α : ℝ) : ℕ → ℝ → ℝ
  | 0, θ => -(Real.cos θ + Real.cos α)
  | 1, θ => -2 * Real.cos θ * (Real.cos θ + Real.cos α) + 2 * Real.sin α ^ 2
  | k + 2, θ =>
      2 * Real.cos α * chebyshevHilbertTrigPoly α (k + 1) θ -
        chebyshevHilbertTrigPoly α k θ +
        2 * Real.sin (((k + 2 : ℕ) : ℝ) * θ) * Real.sin θ

private lemma continuous_chebyshevHilbertTrigPoly (α : ℝ) (k : ℕ) :
    Continuous (chebyshevHilbertTrigPoly α k) := by
  induction k using Nat.twoStepInduction with
  | zero =>
    simp only [chebyshevHilbertTrigPoly]
    fun_prop
  | one =>
    simp only [chebyshevHilbertTrigPoly]
    fun_prop
  | more k ih1 ih2 =>
    simp only [chebyshevHilbertTrigPoly]
    fun_prop

private lemma chebyshevHilbertTrigPoly_mul_sub (α : ℝ) (k : ℕ) (θ : ℝ) :
    chebyshevHilbertTrigPoly α k θ * (Real.cos θ - Real.cos α) =
      Real.sin (((k + 1 : ℕ) : ℝ) * θ) * Real.sin θ -
        Real.sin (((k + 1 : ℕ) : ℝ) * α) * Real.sin α := by
  induction k using Nat.twoStepInduction with
  | zero =>
    simp only [chebyshevHilbertTrigPoly, zero_add, Nat.cast_one, one_mul]
    have h1 := Real.sin_sq_add_cos_sq θ
    have h2 := Real.sin_sq_add_cos_sq α
    nlinarith
  | one =>
    simp only [chebyshevHilbertTrigPoly, Nat.reduceAdd, Nat.cast_ofNat]
    have hsin2θ : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
    have hsin2α : Real.sin (2 * α) = 2 * Real.sin α * Real.cos α := Real.sin_two_mul α
    have h1 := Real.sin_sq_add_cos_sq θ
    have h2 := Real.sin_sq_add_cos_sq α
    rw [hsin2θ, hsin2α]
    linear_combination 2 * Real.cos θ * h2 - 2 * Real.cos θ * h1
  | more k ih1 ih2 =>
    simp only [chebyshevHilbertTrigPoly]
    have hsin_step : ∀ x : ℝ,
        Real.sin (((k + 2 + 1 : ℕ) : ℝ) * x) =
          2 * Real.cos x * Real.sin (((k + 1 + 1 : ℕ) : ℝ) * x) -
            Real.sin (((k + 1 : ℕ) : ℝ) * x) := by
      intro x
      have ha : ((k + 2 + 1 : ℕ) : ℝ) * x = ((k + 1 + 1 : ℕ) : ℝ) * x + x := by push_cast; ring
      have hb : ((k + 1 : ℕ) : ℝ) * x = ((k + 1 + 1 : ℕ) : ℝ) * x - x := by push_cast; ring
      rw [ha, hb, Real.sin_add, Real.sin_sub]
      ring
    rw [hsin_step θ, hsin_step α]
    linear_combination 2 * Real.cos α * ih2 - ih1

private lemma integral_sin_mul_sin_pi (m : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi,
      2 * Real.sin (((m + 2 : ℕ) : ℝ) * θ) * Real.sin θ = 0 := by
  have heq : ∀ θ : ℝ,
      2 * Real.sin (((m + 2 : ℕ) : ℝ) * θ) * Real.sin θ =
        Real.cos (((m + 1 : ℕ) : ℝ) * θ) - Real.cos (((m + 3 : ℕ) : ℝ) * θ) := by
    intro θ
    have ha : ((m + 3 : ℕ) : ℝ) * θ = ((m + 2 : ℕ) : ℝ) * θ + θ := by push_cast; ring
    have hb : ((m + 1 : ℕ) : ℝ) * θ = ((m + 2 : ℕ) : ℝ) * θ - θ := by push_cast; ring
    rw [ha, hb, Real.cos_add, Real.cos_sub]
    ring
  simp_rw [heq]
  have hcos_int : ∀ n : ℕ, 1 ≤ n →
      ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((n : ℝ) * θ) = 0 := by
    intro n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun x : ℝ ↦ Real.sin ((n : ℝ) * x) / (n : ℝ))
          (Real.cos ((n : ℝ) * θ)) θ := by
      intro θ _
      have h1 : HasDerivAt (fun x : ℝ ↦ (n : ℝ) * x) (n : ℝ) θ := by
        simpa using (hasDerivAt_id θ).const_mul (n : ℝ)
      have h2 := (((Real.hasDerivAt_sin ((n : ℝ) * θ)).comp θ h1).div_const (n : ℝ))
      refine h2.congr_deriv ?_
      field_simp [hn_ne]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun x : ℝ ↦ Real.cos ((n : ℝ) * x)).intervalIntegrable _ _)]
    simp [Real.sin_nat_mul_pi]
  rw [intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun θ : ℝ ↦
        Real.cos (((m + 1 : ℕ) : ℝ) * θ)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun θ : ℝ ↦
        Real.cos (((m + 3 : ℕ) : ℝ) * θ)).intervalIntegrable _ _),
    hcos_int (m + 1) (by omega), hcos_int (m + 3) (by omega), sub_zero]

private lemma integral_chebyshevHilbertTrigPoly (α : ℝ) (k : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi, chebyshevHilbertTrigPoly α k θ =
      -Real.pi * Real.cos (((k + 1 : ℕ) : ℝ) * α) := by
  induction k using Nat.twoStepInduction with
  | zero =>
    simp only [chebyshevHilbertTrigPoly]
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun x : ℝ ↦ -Real.sin x - x * Real.cos α)
          (-(Real.cos θ + Real.cos α)) θ := by
      intro θ _
      have h := (Real.hasDerivAt_sin θ).neg.sub ((hasDerivAt_id θ).mul_const (Real.cos α))
      exact h.congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun θ : ℝ ↦
        -(Real.cos θ + Real.cos α)).intervalIntegrable _ _)]
    simp
  | one =>
    simp only [chebyshevHilbertTrigPoly]
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt
          (fun x : ℝ ↦
            -Real.sin (2 * x) / 2 - 2 * Real.sin x * Real.cos α -
              x * (1 - 2 * Real.sin α ^ 2))
          (-2 * Real.cos θ * (Real.cos θ + Real.cos α) + 2 * Real.sin α ^ 2) θ := by
      intro θ _
      have h1 : HasDerivAt (fun x : ℝ ↦ (2 : ℝ) * x) 2 θ := by
        simpa using (hasDerivAt_id θ).const_mul (2 : ℝ)
      have h2 : HasDerivAt (fun x : ℝ ↦ -Real.sin (2 * x) / 2)
          (-(Real.cos (2 * θ) * 2 / 2)) θ :=
        (((Real.hasDerivAt_sin (2 * θ)).comp θ h1).div_const (2 : ℝ)).neg.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ neg_div _ _)
      have h3 := ((Real.hasDerivAt_sin θ).const_mul (2 : ℝ)).mul_const (Real.cos α)
      have h4 := (hasDerivAt_id θ).mul_const (1 - 2 * Real.sin α ^ 2)
      refine ((h2.sub h3).sub h4).congr_deriv ?_
      have hcos2 := Real.cos_two_mul θ
      have hsq := Real.sin_sq_add_cos_sq θ
      linarith
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun θ : ℝ ↦
        -2 * Real.cos θ * (Real.cos θ + Real.cos α) +
          2 * Real.sin α ^ 2).intervalIntegrable _ _)]
    simp only [mul_zero, Real.sin_zero, zero_div, neg_zero, sub_zero, zero_mul,
      Real.sin_two_mul, Real.sin_pi]
    have hcos2α := Real.cos_two_mul α
    have hsqα := Real.sin_sq_add_cos_sq α
    norm_num
    nlinarith
  | more k ih1 ih2 =>
    simp only [chebyshevHilbertTrigPoly]
    have hc1 : Continuous (fun θ : ℝ ↦ 2 * Real.cos α * chebyshevHilbertTrigPoly α (k + 1) θ) :=
      continuous_const.mul (continuous_chebyshevHilbertTrigPoly α (k + 1))
    have hc2 : Continuous (chebyshevHilbertTrigPoly α k) :=
      continuous_chebyshevHilbertTrigPoly α k
    have hc3 : Continuous (fun θ : ℝ ↦ 2 * Real.sin (((k + 2 : ℕ) : ℝ) * θ) * Real.sin θ) := by
      fun_prop
    have hadd := intervalIntegral.integral_add
      ((hc1.sub hc2).intervalIntegrable (μ := MeasureTheory.volume) 0 Real.pi)
      (hc3.intervalIntegrable (μ := MeasureTheory.volume) 0 Real.pi)
    have hsub_int := intervalIntegral.integral_sub
      (hc1.intervalIntegrable (μ := MeasureTheory.volume) 0 Real.pi)
      (hc2.intervalIntegrable (μ := MeasureTheory.volume) 0 Real.pi)
    simp only [Pi.sub_apply] at hadd
    rw [hadd, hsub_int, intervalIntegral.integral_const_mul, ih1, ih2,
      integral_sin_mul_sin_pi k, add_zero]
    have hcos_step : Real.cos (((k + 2 + 1 : ℕ) : ℝ) * α) =
        2 * Real.cos α * Real.cos (((k + 1 + 1 : ℕ) : ℝ) * α) -
          Real.cos (((k + 1 : ℕ) : ℝ) * α) := by
      have ha : ((k + 2 + 1 : ℕ) : ℝ) * α = ((k + 1 + 1 : ℕ) : ℝ) * α + α := by push_cast; ring
      have hb : ((k + 1 : ℕ) : ℝ) * α = ((k + 1 + 1 : ℕ) : ℝ) * α - α := by push_cast; ring
      rw [ha, hb, Real.cos_add, Real.cos_sub]
      ring
    rw [hcos_step]
    ring

private lemma hasDerivAt_log_sin_half_left {α θ : ℝ}
    (h1 : 0 < (θ + α) / 2) (h2 : (θ + α) / 2 < Real.pi)
    (h3 : 0 < (α - θ) / 2) (h4 : (α - θ) / 2 < Real.pi) :
    HasDerivAt
      (fun x : ℝ ↦ Real.log (Real.sin ((x + α) / 2)) - Real.log (Real.sin ((α - x) / 2)))
      (Real.sin α / (Real.cos θ - Real.cos α)) θ := by
  have hs1 : 0 < Real.sin ((θ + α) / 2) := Real.sin_pos_of_pos_of_lt_pi h1 h2
  have hs2 : 0 < Real.sin ((α - θ) / 2) := Real.sin_pos_of_pos_of_lt_pi h3 h4
  have ha : HasDerivAt (fun x : ℝ ↦ (x + α) / 2) (1 / 2) θ := by
    simpa using ((hasDerivAt_id θ).add_const α).div_const (2 : ℝ)
  have hb : HasDerivAt (fun x : ℝ ↦ (α - x) / 2) (-1 / 2) θ := by
    refine (((hasDerivAt_const θ α).sub (hasDerivAt_id θ)).div_const (2 : ℝ)).congr_deriv ?_
    ring
  have hd1 := ((Real.hasDerivAt_sin ((θ + α) / 2)).comp θ ha).log (by simpa using hs1.ne')
  have hd2 := ((Real.hasDerivAt_sin ((α - θ) / 2)).comp θ hb).log (by simpa using hs2.ne')
  have hden : 2 * Real.sin ((θ + α) / 2) * Real.sin ((α - θ) / 2) = Real.cos θ - Real.cos α := by
    have hc1 := Real.cos_sub ((θ + α) / 2) ((α - θ) / 2)
    have hc2 := Real.cos_add ((θ + α) / 2) ((α - θ) / 2)
    have ha1 : (θ + α) / 2 - (α - θ) / 2 = θ := by ring
    have ha2 : (θ + α) / 2 + (α - θ) / 2 = α := by ring
    rw [ha1] at hc1
    rw [ha2] at hc2
    linarith
  have hnum : Real.cos ((θ + α) / 2) * Real.sin ((α - θ) / 2) +
      Real.sin ((θ + α) / 2) * Real.cos ((α - θ) / 2) = Real.sin α := by
    have hs := Real.sin_add ((θ + α) / 2) ((α - θ) / 2)
    have ha1 : (θ + α) / 2 + (α - θ) / 2 = α := by ring
    rw [ha1] at hs
    linarith
  refine (hd1.sub hd2).congr_deriv ?_
  simp only [Function.comp_apply]
  conv_rhs => rw [← hden]
  field_simp [hs1.ne', hs2.ne']
  linear_combination hnum

private lemma hasDerivAt_log_sin_half_right {α θ : ℝ}
    (h1 : 0 < (θ + α) / 2) (h2 : (θ + α) / 2 < Real.pi)
    (h3 : 0 < (θ - α) / 2) (h4 : (θ - α) / 2 < Real.pi) :
    HasDerivAt
      (fun x : ℝ ↦ Real.log (Real.sin ((x + α) / 2)) - Real.log (Real.sin ((x - α) / 2)))
      (Real.sin α / (Real.cos θ - Real.cos α)) θ := by
  have hs1 : 0 < Real.sin ((θ + α) / 2) := Real.sin_pos_of_pos_of_lt_pi h1 h2
  have hs2 : 0 < Real.sin ((θ - α) / 2) := Real.sin_pos_of_pos_of_lt_pi h3 h4
  have ha : HasDerivAt (fun x : ℝ ↦ (x + α) / 2) (1 / 2) θ := by
    simpa using ((hasDerivAt_id θ).add_const α).div_const (2 : ℝ)
  have hb : HasDerivAt (fun x : ℝ ↦ (x - α) / 2) (1 / 2) θ := by
    simpa using ((hasDerivAt_id θ).sub_const α).div_const (2 : ℝ)
  have hd1 := ((Real.hasDerivAt_sin ((θ + α) / 2)).comp θ ha).log (by simpa using hs1.ne')
  have hd2 := ((Real.hasDerivAt_sin ((θ - α) / 2)).comp θ hb).log (by simpa using hs2.ne')
  have hden : 2 * Real.sin ((θ + α) / 2) * Real.sin ((θ - α) / 2) = Real.cos α - Real.cos θ := by
    have hc1 := Real.cos_sub ((θ + α) / 2) ((θ - α) / 2)
    have hc2 := Real.cos_add ((θ + α) / 2) ((θ - α) / 2)
    have ha1 : (θ + α) / 2 - (θ - α) / 2 = α := by ring
    have ha2 : (θ + α) / 2 + (θ - α) / 2 = θ := by ring
    rw [ha1] at hc1
    rw [ha2] at hc2
    linarith
  have hnum : Real.cos ((θ + α) / 2) * Real.sin ((θ - α) / 2) -
      Real.sin ((θ + α) / 2) * Real.cos ((θ - α) / 2) = -Real.sin α := by
    have hs := Real.sin_sub ((θ - α) / 2) ((θ + α) / 2)
    have ha1 : (θ - α) / 2 - (θ + α) / 2 = -α := by ring
    rw [ha1, Real.sin_neg] at hs
    linarith
  refine (hd1.sub hd2).congr_deriv ?_
  simp only [Function.comp_apply]
  have hden' : Real.cos θ - Real.cos α =
      -(2 * Real.sin ((θ + α) / 2) * Real.sin ((θ - α) / 2)) := by
    linarith
  conv_rhs => rw [hden']
  field_simp [hs1.ne', hs2.ne']
  linear_combination hnum

private lemma symmetric_sin_div_cos_sub_cos_eq {t δ : ℝ}
    (ht : t ∈ Set.Ioo (-1 : ℝ) 1) (hδ0 : 0 < δ) (hδ1 : δ < min (t + 1) (1 - t)) :
    let α := Real.arccos t
    let α₁ := Real.arccos (t + δ)
    let α₂ := Real.arccos (t - δ)
    (∫ θ in (0 : ℝ)..α₁, Real.sin α / (Real.cos θ - Real.cos α)) +
        (∫ θ in α₂..Real.pi, Real.sin α / (Real.cos θ - Real.cos α)) =
      2 * (Real.log (Real.sin ((α₁ + α) / 2)) - Real.log (Real.sin ((α₂ + α) / 2))) := by
  intro α α₁ α₂
  have hδ_lt1 : δ < t + 1 := lt_of_lt_of_le hδ1 (min_le_left _ _)
  have hδ_lt2 : δ < 1 - t := lt_of_lt_of_le hδ1 (min_le_right _ _)
  have hα_pos : 0 < α := Real.arccos_pos.mpr ht.2
  have hα_lt : α < Real.pi := Real.arccos_lt_pi.mpr ht.1
  have hα₁_pos : 0 < α₁ := Real.arccos_pos.mpr (by linarith)
  have hα₁_lt : α₁ < α := Real.arccos_lt_arccos (by linarith) (by linarith) (by linarith)
  have hα₂_gt : α < α₂ := Real.arccos_lt_arccos (by linarith) (by linarith) (by linarith)
  have hα₂_lt : α₂ < Real.pi := Real.arccos_lt_pi.mpr (by linarith)
  have hleft_int : ∫ θ in (0 : ℝ)..α₁, Real.sin α / (Real.cos θ - Real.cos α) =
      Real.log (Real.sin ((α₁ + α) / 2)) - Real.log (Real.sin ((α - α₁) / 2)) := by
    have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) α₁,
        HasDerivAt
          (fun x : ℝ ↦ Real.log (Real.sin ((x + α) / 2)) - Real.log (Real.sin ((α - x) / 2)))
          (Real.sin α / (Real.cos θ - Real.cos α)) θ := by
      intro θ hθ
      rw [Set.uIcc_of_le hα₁_pos.le] at hθ
      exact hasDerivAt_log_sin_half_left (by linarith [hθ.1]) (by linarith [hθ.2])
        (by linarith [hθ.2]) (by linarith [hθ.1])
    have hcont : ContinuousOn (fun θ : ℝ ↦ Real.sin α / (Real.cos θ - Real.cos α))
        (Set.uIcc (0 : ℝ) α₁) := by
      rw [Set.uIcc_of_le hα₁_pos.le]
      refine ContinuousOn.div continuousOn_const
        (Real.continuous_cos.sub continuous_const).continuousOn fun θ hθ ↦ ?_
      have hgt : Real.cos α < Real.cos θ :=
        Real.cos_lt_cos_of_nonneg_of_le_pi hθ.1 hα_lt.le (lt_of_le_of_lt hθ.2 hα₁_lt)
      linarith
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
    simp [sub_self]
  have hright_int : ∫ θ in α₂..Real.pi, Real.sin α / (Real.cos θ - Real.cos α) =
      -Real.log (Real.sin ((α₂ + α) / 2)) + Real.log (Real.sin ((α₂ - α) / 2)) := by
    have hd : ∀ θ ∈ Set.uIcc α₂ Real.pi,
        HasDerivAt
          (fun x : ℝ ↦ Real.log (Real.sin ((x + α) / 2)) - Real.log (Real.sin ((x - α) / 2)))
          (Real.sin α / (Real.cos θ - Real.cos α)) θ := by
      intro θ hθ
      rw [Set.uIcc_of_le hα₂_lt.le] at hθ
      exact hasDerivAt_log_sin_half_right (by linarith [hθ.1]) (by linarith [hθ.2])
        (by linarith [hθ.1]) (by linarith [hθ.2])
    have hcont : ContinuousOn (fun θ : ℝ ↦ Real.sin α / (Real.cos θ - Real.cos α))
        (Set.uIcc α₂ Real.pi) := by
      rw [Set.uIcc_of_le hα₂_lt.le]
      refine ContinuousOn.div continuousOn_const
        (Real.continuous_cos.sub continuous_const).continuousOn fun θ hθ ↦ ?_
      have hlt : Real.cos θ < Real.cos α :=
        Real.cos_lt_cos_of_nonneg_of_le_pi hα_pos.le hθ.2 (lt_of_lt_of_le hα₂_gt hθ.1)
      linarith
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
    have hpi_sym : Real.sin ((Real.pi + α) / 2) = Real.sin ((Real.pi - α) / 2) := by
      have ha : (Real.pi + α) / 2 = Real.pi - (Real.pi - α) / 2 := by ring
      rw [ha, Real.sin_pi_sub]
    rw [hpi_sym]
    ring
  have hcosα : Real.cos α = t := Real.cos_arccos ht.1.le ht.2.le
  have hcosα₁ : Real.cos α₁ = t + δ := Real.cos_arccos (by linarith) (by linarith)
  have hcosα₂ : Real.cos α₂ = t - δ := Real.cos_arccos (by linarith) (by linarith)
  have hprod1 : 2 * Real.sin ((α₁ + α) / 2) * Real.sin ((α - α₁) / 2) = δ := by
    have hc1 := Real.cos_sub ((α₁ + α) / 2) ((α - α₁) / 2)
    have hc2 := Real.cos_add ((α₁ + α) / 2) ((α - α₁) / 2)
    have ha1 : (α₁ + α) / 2 - (α - α₁) / 2 = α₁ := by ring
    have ha2 : (α₁ + α) / 2 + (α - α₁) / 2 = α := by ring
    rw [ha1, hcosα₁] at hc1
    rw [ha2, hcosα] at hc2
    linarith
  have hprod2 : 2 * Real.sin ((α₂ + α) / 2) * Real.sin ((α₂ - α) / 2) = δ := by
    have hc1 := Real.cos_sub ((α₂ + α) / 2) ((α₂ - α) / 2)
    have hc2 := Real.cos_add ((α₂ + α) / 2) ((α₂ - α) / 2)
    have ha1 : (α₂ + α) / 2 - (α₂ - α) / 2 = α := by ring
    have ha2 : (α₂ + α) / 2 + (α₂ - α) / 2 = α₂ := by ring
    rw [ha1, hcosα] at hc1
    rw [ha2, hcosα₂] at hc2
    linarith
  have hs1a : 0 < Real.sin ((α₁ + α) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs1b : 0 < Real.sin ((α - α₁) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs2a : 0 < Real.sin ((α₂ + α) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs2b : 0 < Real.sin ((α₂ - α) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hlog1 : Real.log δ =
      Real.log 2 + Real.log (Real.sin ((α₁ + α) / 2)) + Real.log (Real.sin ((α - α₁) / 2)) := by
    rw [← hprod1, Real.log_mul (mul_ne_zero two_ne_zero hs1a.ne') hs1b.ne',
      Real.log_mul two_ne_zero hs1a.ne']
  have hlog2 : Real.log δ =
      Real.log 2 + Real.log (Real.sin ((α₂ + α) / 2)) + Real.log (Real.sin ((α₂ - α) / 2)) := by
    rw [← hprod2, Real.log_mul (mul_ne_zero two_ne_zero hs2a.ne') hs2b.ne',
      Real.log_mul two_ne_zero hs2a.ne']
  rw [hleft_int, hright_int]
  linarith

private lemma cauchyPV_trig_formula (k : ℕ) {t δ : ℝ}
    (ht : t ∈ Set.Ioo (-1 : ℝ) 1) (hδ0 : 0 < δ) (hδ1 : δ < min (t + 1) (1 - t)) :
    let α := Real.arccos t
    let α₁ := Real.arccos (t + δ)
    let α₂ := Real.arccos (t - δ)
    (∫ τ in {τ ∈ Set.Ioo (-1 : ℝ) 1 | δ ≤ |τ - t|},
        ((U ℝ k).eval τ * Real.sqrt (1 - τ ^ 2)) / (τ - t)) =
      (∫ θ in (0 : ℝ)..α₁, chebyshevHilbertTrigPoly α k θ) +
        (∫ θ in α₂..Real.pi, chebyshevHilbertTrigPoly α k θ) +
        Real.sin (((k + 1 : ℕ) : ℝ) * α) *
          (2 * (Real.log (Real.sin ((α₁ + α) / 2)) - Real.log (Real.sin ((α₂ + α) / 2)))) := by
  intro α α₁ α₂
  have hδ_lt1 : δ < t + 1 := lt_of_lt_of_le hδ1 (min_le_left _ _)
  have hδ_lt2 : δ < 1 - t := lt_of_lt_of_le hδ1 (min_le_right _ _)
  have hα_pos : 0 < α := Real.arccos_pos.mpr ht.2
  have hα_lt : α < Real.pi := Real.arccos_lt_pi.mpr ht.1
  have hα₁_pos : 0 < α₁ := Real.arccos_pos.mpr (by linarith)
  have hα₁_lt : α₁ < α := Real.arccos_lt_arccos (by linarith) (by linarith) (by linarith)
  have hα₂_gt : α < α₂ := Real.arccos_lt_arccos (by linarith) (by linarith) (by linarith)
  have hα₂_lt : α₂ < Real.pi := Real.arccos_lt_pi.mpr (by linarith)
  have hcosα : Real.cos α = t := Real.cos_arccos ht.1.le ht.2.le
  let f : ℝ → ℝ := fun τ ↦ ((U ℝ k).eval τ * Real.sqrt (1 - τ ^ 2)) / (τ - t)
  have hae_set :
      ({τ ∈ Set.Ioo (-1 : ℝ) 1 | δ ≤ |τ - t|} : Set ℝ) =ᵐ[MeasureTheory.volume]
        Set.Ioc (-1 : ℝ) (t - δ) ∪ Set.Icc (t + δ) 1 := by
    rw [Filter.eventuallyEqSet_iff, MeasureTheory.ae_iff]
    refine MeasureTheory.measure_mono_null (fun τ hτ ↦ ?_) (MeasureTheory.measure_singleton (1 : ℝ))
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioc, Set.mem_Icc, Set.mem_Ioo,
      Set.mem_singleton_iff] at hτ ⊢
    by_cases h1 : τ = 1
    · exact h1
    · exfalso
      apply hτ
      constructor
      · rintro ⟨⟨hm1, hlt1⟩, habs⟩
        rcases le_or_gt τ t with hle | hgt
        · left
          rw [abs_of_nonpos (sub_nonpos.mpr hle)] at habs
          exact ⟨hm1, by linarith⟩
        · right
          rw [abs_of_pos (sub_pos.mpr hgt)] at habs
          exact ⟨by linarith, hlt1.le⟩
      · rintro (⟨hm1, hle⟩ | ⟨hge, hle1⟩)
        · refine ⟨⟨hm1, by linarith⟩, ?_⟩
          rw [abs_of_nonpos (by linarith)]
          linarith
        · refine ⟨⟨by linarith, lt_of_le_of_ne hle1 h1⟩, ?_⟩
          rw [abs_of_pos (by linarith)]
          linarith
  have hint_l : MeasureTheory.IntegrableOn f (Set.Ioc (-1 : ℝ) (t - δ)) := by
    have hcont : ContinuousOn f (Set.Icc (-1 : ℝ) (t - δ)) := by
      refine (((U ℝ (k : ℤ)).continuous.continuousOn.mul
        (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).continuousOn).div
        (continuous_id.sub continuous_const).continuousOn) fun τ hτ ↦ ?_
      have hle : τ ≤ t - δ := hτ.2
      simp only [Pi.sub_apply, id_eq] at *
      linarith
    exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hint_r : MeasureTheory.IntegrableOn f (Set.Icc (t + δ) 1) := by
    have hcont : ContinuousOn f (Set.Icc (t + δ) 1) := by
      refine (((U ℝ (k : ℤ)).continuous.continuousOn.mul
        (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).continuousOn).div
        (continuous_id.sub continuous_const).continuousOn) fun τ hτ ↦ ?_
      have hge : t + δ ≤ τ := hτ.1
      simp only [Pi.sub_apply, id_eq] at *
      linarith
    exact hcont.integrableOn_Icc
  have hdisj : Disjoint (Set.Ioc (-1 : ℝ) (t - δ)) (Set.Icc (t + δ) 1) := by
    rw [Set.disjoint_left]
    intro τ h1 h2
    linarith [h1.2, h2.1]
  have hsplit : ∫ τ in {τ ∈ Set.Ioo (-1 : ℝ) 1 | δ ≤ |τ - t|}, f τ =
      (∫ τ in (-1 : ℝ)..(t - δ), f τ) + (∫ τ in (t + δ)..1, f τ) := by
    rw [MeasureTheory.setIntegral_congr_set hae_set,
      MeasureTheory.setIntegral_union hdisj measurableSet_Icc hint_l hint_r,
      ← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc,
      intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_of_le (by linarith)]
  let g : ℝ → ℝ := fun τ ↦ ((U ℝ k).eval τ * (1 - τ ^ 2)) / (τ - t)
  have hf_eq_g : ∀ τ ∈ Set.Ioo (-1 : ℝ) 1, f τ = g τ * (Real.sqrt (1 - τ ^ 2))⁻¹ := by
    intro τ hτ
    have hpos : 0 < 1 - τ ^ 2 := by nlinarith [hτ.1, hτ.2]
    have hs_ne : Real.sqrt (1 - τ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hs_sq : Real.sqrt (1 - τ ^ 2) ^ 2 = 1 - τ ^ 2 := Real.sq_sqrt hpos.le
    simp only [f, g]
    field_simp [hs_ne]
    rw [hs_sq]
  have hg_cos : ∀ θ : ℝ, Real.cos θ ≠ Real.cos α →
      g (Real.cos θ) =
        chebyshevHilbertTrigPoly α k θ +
          Real.sin (((k + 1 : ℕ) : ℝ) * α) * (Real.sin α / (Real.cos θ - Real.cos α)) := by
    intro θ hne
    have hsub_ne : Real.cos θ - Real.cos α ≠ 0 := sub_ne_zero.mpr hne
    have hU := U_real_cos (θ := θ) (n := (k : ℤ))
    have h1 : 1 - Real.cos θ ^ 2 = Real.sin θ * Real.sin θ := by
      have := Real.sin_sq_add_cos_sq θ
      linarith
    have hk1 : ((k : ℤ) + 1 : ℝ) = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hk1] at hU
    simp only [g]
    rw [← hcosα, div_eq_iff hsub_ne, add_mul, mul_div_assoc', div_mul_cancel₀ _ hsub_ne,
      chebyshevHilbertTrigPoly_mul_sub]
    calc
      (U ℝ (k : ℤ)).eval (Real.cos θ) * (1 - Real.cos θ ^ 2)
        = ((U ℝ (k : ℤ)).eval (Real.cos θ) * Real.sin θ) * Real.sin θ := by rw [h1]; ring
      _ = Real.sin (((k + 1 : ℕ) : ℝ) * θ) * Real.sin θ := by rw [hU]
      _ = Real.sin (((k + 1 : ℕ) : ℝ) * θ) * Real.sin θ -
            Real.sin (((k + 1 : ℕ) : ℝ) * α) * Real.sin α +
            Real.sin (((k + 1 : ℕ) : ℝ) * α) * Real.sin α := by ring
  have hsub_right : ∫ τ in (t + δ)..1, f τ =
      ∫ θ in (0 : ℝ)..α₁,
        (chebyshevHilbertTrigPoly α k θ +
          Real.sin (((k + 1 : ℕ) : ℝ) * α) * (Real.sin α / (Real.cos θ - Real.cos α))) := by
    have hae : ∀ᵐ τ ∂MeasureTheory.volume, τ ∈ Set.uIoc (t + δ) 1 →
        f τ = g τ * (Real.sqrt (1 - τ ^ 2))⁻¹ := by
      rw [Set.uIoc_of_le (by linarith)]
      have hne1 : ∀ᵐ τ ∂MeasureTheory.volume, τ ≠ (1 : ℝ) :=
        MeasureTheory.ae_iff.mpr (by simp)
      filter_upwards [hne1] with τ hτ1 hτ
      exact hf_eq_g τ ⟨by linarith [hτ.1], lt_of_le_of_ne hτ.2 hτ1⟩
    rw [intervalIntegral.integral_congr_ae hae]
    have hcov : ∫ τ in (t + δ)..1, g τ * (Real.sqrt (1 - τ ^ 2))⁻¹ =
        ∫ θ in (0 : ℝ)..α₁, g (Real.cos θ) := by
      have h1 : (∫ τ in (t + δ)..1, g τ * (Real.sqrt (1 - τ ^ 2))⁻¹) =
          -(∫ τ in (t + δ)..1,
            ((fun θ : ℝ ↦ g (Real.cos θ)) ∘ Real.arccos) τ * -(1 / Real.sqrt (1 - τ ^ 2))) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
        rw [Set.uIcc_of_le (by linarith)] at hτ
        simp only [Function.comp_apply]
        rw [Real.cos_arccos (by linarith [ht.1, hδ0, hτ.1]) hτ.2]
        ring
      rw [h1, intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
        (f := Real.arccos) (f' := fun x : ℝ ↦ -(1 / Real.sqrt (1 - x ^ 2)))
        (g := fun θ : ℝ ↦ g (Real.cos θ)) Real.continuous_arccos.continuousOn]
      · rw [intervalIntegral.integral_symm, neg_neg, Real.arccos_one]
      · intro x hx
        rw [min_eq_left (by linarith), max_eq_right (by linarith)] at hx
        simpa [one_div] using Real.hasDerivAt_arccos (by linarith [ht.1, hδ0, hx.1]) hx.2.ne
      · intro x _
        simp [one_div]
    rw [hcov]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [Set.uIcc_of_le hα₁_pos.le] at hθ
    refine hg_cos θ fun hcos ↦ ?_
    have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi hθ.1 hα_lt.le (lt_of_le_of_lt hθ.2 hα₁_lt)
    linarith
  have hsub_left : ∫ τ in (-1 : ℝ)..(t - δ), f τ =
      ∫ θ in α₂..Real.pi,
        (chebyshevHilbertTrigPoly α k θ +
          Real.sin (((k + 1 : ℕ) : ℝ) * α) * (Real.sin α / (Real.cos θ - Real.cos α))) := by
    have hae : ∀ᵐ τ ∂MeasureTheory.volume, τ ∈ Set.uIoc (-1 : ℝ) (t - δ) →
        f τ = g τ * (Real.sqrt (1 - τ ^ 2))⁻¹ := by
      rw [Set.uIoc_of_le (by linarith)]
      filter_upwards with τ hτ
      exact hf_eq_g τ ⟨hτ.1, by linarith [hτ.2]⟩
    rw [intervalIntegral.integral_congr_ae hae]
    have hcov : ∫ τ in (-1 : ℝ)..(t - δ), g τ * (Real.sqrt (1 - τ ^ 2))⁻¹ =
        ∫ θ in α₂..Real.pi, g (Real.cos θ) := by
      have h1 : (∫ τ in (-1 : ℝ)..(t - δ), g τ * (Real.sqrt (1 - τ ^ 2))⁻¹) =
          -(∫ τ in (-1 : ℝ)..(t - δ),
            ((fun θ : ℝ ↦ g (Real.cos θ)) ∘ Real.arccos) τ * -(1 / Real.sqrt (1 - τ ^ 2))) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
        rw [Set.uIcc_of_le (by linarith)] at hτ
        simp only [Function.comp_apply]
        rw [Real.cos_arccos hτ.1 (by linarith [ht.2, hδ0, hτ.2])]
        ring
      rw [h1, intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
        (f := Real.arccos) (f' := fun x : ℝ ↦ -(1 / Real.sqrt (1 - x ^ 2)))
        (g := fun θ : ℝ ↦ g (Real.cos θ)) Real.continuous_arccos.continuousOn]
      · rw [intervalIntegral.integral_symm, neg_neg, Real.arccos_neg_one]
      · intro x hx
        rw [min_eq_left (by linarith), max_eq_right (by linarith)] at hx
        simpa [one_div] using Real.hasDerivAt_arccos hx.1.ne' (by linarith [ht.2, hδ0, hx.2])
      · intro x _
        simp [one_div]
    rw [hcov]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [Set.uIcc_of_le hα₂_lt.le] at hθ
    refine hg_cos θ fun hcos ↦ ?_
    have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi hα_pos.le hθ.2 (lt_of_lt_of_le hα₂_gt hθ.1)
    linarith
  have hint_sin_l : IntervalIntegrable (fun θ : ℝ ↦ Real.sin α / (Real.cos θ - Real.cos α))
      MeasureTheory.volume 0 α₁ := by
    refine (ContinuousOn.div continuousOn_const
      (Real.continuous_cos.sub continuous_const).continuousOn fun θ hθ ↦ ?_).intervalIntegrable
    rw [Set.uIcc_of_le hα₁_pos.le] at hθ
    have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi hθ.1 hα_lt.le (lt_of_le_of_lt hθ.2 hα₁_lt)
    simp only [Pi.sub_apply]
    linarith
  have hint_sin_r : IntervalIntegrable (fun θ : ℝ ↦ Real.sin α / (Real.cos θ - Real.cos α))
      MeasureTheory.volume α₂ Real.pi := by
    refine (ContinuousOn.div continuousOn_const
      (Real.continuous_cos.sub continuous_const).continuousOn fun θ hθ ↦ ?_).intervalIntegrable
    rw [Set.uIcc_of_le hα₂_lt.le] at hθ
    have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi hα_pos.le hθ.2 (lt_of_lt_of_le hα₂_gt hθ.1)
    simp only [Pi.sub_apply]
    linarith
  rw [hsplit, hsub_left, hsub_right,
    intervalIntegral.integral_add
      ((continuous_chebyshevHilbertTrigPoly α k).intervalIntegrable _ _)
      (hint_sin_l.const_mul _),
    intervalIntegral.integral_add
      ((continuous_chebyshevHilbertTrigPoly α k).intervalIntegrable _ _)
      (hint_sin_r.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hsym := symmetric_sin_div_cos_sub_cos_eq ht hδ0 hδ1
  dsimp only [α, α₁, α₂] at hsym ⊢
  linear_combination Real.sin (((k + 1 : ℕ) : ℝ) * α) * hsym

/-- Cauchy principal value Hilbert transform of the semicircle-weighted Chebyshev polynomial
`U_k(τ) √(1 - τ ^ 2)` on `(-1, 1)`:
`lim_{δ → 0⁺} π⁻¹ ∫_{|τ - t| ≥ δ} U_k(τ) √(1 - τ^2) / (τ - t) dτ = -T_{k + 1}(t)`. -/
theorem cauchyPV_sqrt_one_sub_sq_mul_U (k : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    Filter.Tendsto
      (fun δ : ℝ ↦
        (Real.pi)⁻¹ *
          ∫ τ in {τ ∈ Set.Ioo (-1 : ℝ) 1 | δ ≤ |τ - t|},
            ((U ℝ k).eval τ * Real.sqrt (1 - τ ^ 2)) / (τ - t))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (-(T ℝ (k + 1)).eval t)) := by
  let α : ℝ := Real.arccos t
  let α₁ : ℝ → ℝ := fun δ ↦ Real.arccos (t + δ)
  let α₂ : ℝ → ℝ := fun δ ↦ Real.arccos (t - δ)
  let P : ℝ → ℝ := chebyshevHilbertTrigPoly α k
  have hP_cont : Continuous P := continuous_chebyshevHilbertTrigPoly α k
  have hα₁_lim : Filter.Tendsto α₁ (nhdsWithin 0 (Set.Ioi 0)) (nhds α) := by
    have hc : Continuous α₁ := Real.continuous_arccos.comp (continuous_const.add continuous_id)
    have h0 : α₁ 0 = α := by simp [α₁, α]
    rw [← h0]
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hα₂_lim : Filter.Tendsto α₂ (nhdsWithin 0 (Set.Ioi 0)) (nhds α) := by
    have hc : Continuous α₂ := Real.continuous_arccos.comp (continuous_const.sub continuous_id)
    have h0 : α₂ 0 = α := by simp [α₂, α]
    rw [← h0]
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hleft_lim :
      Filter.Tendsto (fun δ : ℝ ↦ ∫ θ in (0 : ℝ)..α₁ δ, P θ)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ θ in (0 : ℝ)..α, P θ)) := by
    have hc : Continuous (fun u : ℝ ↦ ∫ θ in (0 : ℝ)..u, P θ) :=
      intervalIntegral.continuous_primitive (fun a b ↦ hP_cont.intervalIntegrable a b) 0
    exact hc.continuousAt.tendsto.comp hα₁_lim
  have hright_lim :
      Filter.Tendsto (fun δ : ℝ ↦ ∫ θ in α₂ δ..Real.pi, P θ)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ θ in α..Real.pi, P θ)) := by
    have hrew : (fun δ : ℝ ↦ ∫ θ in α₂ δ..Real.pi, P θ) =
        fun δ : ℝ ↦ -(∫ θ in Real.pi..α₂ δ, P θ) := by
      ext δ; exact intervalIntegral.integral_symm _ _
    have hc : Continuous (fun u : ℝ ↦ -(∫ θ in Real.pi..u, P θ)) :=
      (intervalIntegral.continuous_primitive
        (fun a b ↦ hP_cont.intervalIntegrable a b) Real.pi).neg
    rw [hrew, intervalIntegral.integral_symm Real.pi α]
    exact hc.continuousAt.tendsto.comp hα₂_lim
  have hα_pos : 0 < α := Real.arccos_pos.mpr ht.2
  have hα_lt : α < Real.pi := Real.arccos_lt_pi.mpr ht.1
  have hsin_α_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt
  have hlog_lim :
      Filter.Tendsto
        (fun δ : ℝ ↦
          Real.sin (((k + 1 : ℕ) : ℝ) * α) *
            (2 * (Real.log (Real.sin ((α₁ δ + α) / 2)) - Real.log (Real.sin ((α₂ δ + α) / 2)))))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h1 : Filter.Tendsto (fun δ : ℝ ↦ Real.log (Real.sin ((α₁ δ + α) / 2)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.log (Real.sin α))) := by
      have harg : Filter.Tendsto (fun δ : ℝ ↦ Real.sin ((α₁ δ + α) / 2))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.sin α)) := by
        have h := Real.continuous_sin.continuousAt.tendsto.comp
          ((hα₁_lim.add (tendsto_const_nhds (x := α))).div_const 2)
        rw [show (α + α) / 2 = α by ring] at h
        exact h
      exact (Real.continuousAt_log hsin_α_pos.ne').tendsto.comp harg
    have h2 : Filter.Tendsto (fun δ : ℝ ↦ Real.log (Real.sin ((α₂ δ + α) / 2)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.log (Real.sin α))) := by
      have harg : Filter.Tendsto (fun δ : ℝ ↦ Real.sin ((α₂ δ + α) / 2))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.sin α)) := by
        have h := Real.continuous_sin.continuousAt.tendsto.comp
          ((hα₂_lim.add (tendsto_const_nhds (x := α))).div_const 2)
        rw [show (α + α) / 2 = α by ring] at h
        exact h
      exact (Real.continuousAt_log hsin_α_pos.ne').tendsto.comp harg
    simpa using ((h1.sub h2).const_mul 2).const_mul (Real.sin (((k + 1 : ℕ) : ℝ) * α))
  have hsum_lim :
      Filter.Tendsto
        (fun δ : ℝ ↦
          (Real.pi)⁻¹ *
            ((∫ θ in (0 : ℝ)..α₁ δ, P θ) + (∫ θ in α₂ δ..Real.pi, P θ) +
              Real.sin (((k + 1 : ℕ) : ℝ) * α) *
                (2 * (Real.log (Real.sin ((α₁ δ + α) / 2)) -
                  Real.log (Real.sin ((α₂ δ + α) / 2))))))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds ((Real.pi)⁻¹ * (((∫ θ in (0 : ℝ)..α, P θ) + (∫ θ in α..Real.pi, P θ)) + 0))) :=
    ((hleft_lim.add hright_lim).add hlog_lim).const_mul (Real.pi)⁻¹
  have hev :
      (fun δ : ℝ ↦
        (Real.pi)⁻¹ *
          ((∫ θ in (0 : ℝ)..α₁ δ, P θ) + (∫ θ in α₂ δ..Real.pi, P θ) +
            Real.sin (((k + 1 : ℕ) : ℝ) * α) *
              (2 * (Real.log (Real.sin ((α₁ δ + α) / 2)) -
                Real.log (Real.sin ((α₂ δ + α) / 2)))))) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      (fun δ : ℝ ↦
        (Real.pi)⁻¹ *
          ∫ τ in {τ ∈ Set.Ioo (-1 : ℝ) 1 | δ ≤ |τ - t|},
            ((U ℝ k).eval τ * Real.sqrt (1 - τ ^ 2)) / (τ - t)) := by
    have hmin_pos : 0 < min (t + 1) (1 - t) := lt_min (by linarith [ht.1]) (by linarith [ht.2])
    have hmem : Set.Ioo (0 : ℝ) (min (t + 1) (1 - t)) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Ioo_mem_nhdsGT hmin_pos
    filter_upwards [hmem] with δ hδ
    rw [cauchyPV_trig_formula k ht hδ.1 hδ.2]
  have htarget :
      (Real.pi)⁻¹ * (((∫ θ in (0 : ℝ)..α, P θ) + (∫ θ in α..Real.pi, P θ)) + 0) =
        -(T ℝ (k + 1)).eval t := by
    rw [add_zero,
      intervalIntegral.integral_add_adjacent_intervals
        (hP_cont.intervalIntegrable 0 α) (hP_cont.intervalIntegrable α Real.pi),
      integral_chebyshevHilbertTrigPoly α k]
    have hTcos : (T ℝ ((k + 1 : ℕ) : ℤ)).eval t = Real.cos (((k + 1 : ℕ) : ℝ) * α) := by
      have h := T_real_cos (θ := α) (n := ((k + 1 : ℕ) : ℤ))
      rw [Real.cos_arccos ht.1.le ht.2.le] at h
      simpa using h
    have hk1 : (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by omega
    rw [hk1, hTcos]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi_ne]
  rw [← htarget]
  exact hsum_lim.congr' hev

end CauchyPrincipalValue

/-! ### Section 4: First-Kind Chebyshev Orthogonality on `[-1, 1]` and Low-Degree Witness -/

section FirstKindOrthogonality

/-- Orthogonality of Chebyshev polynomials of the first kind `T_j` and `T_k` with respect to the
weight `(1 - t ^ 2) ^ (-1 / 2)` on `[-1, 1]`:
`∫ t in -1..1, T_j(t) * T_k(t) / √(1 - t ^ 2)` equals `π` if `j = k = 0`, `π / 2` if `j = k ≠ 0`,
and `0` if `j ≠ k`. -/
theorem integral_T_mul_T_div_sqrt_one_sub_sq (j k : ℕ) :
    ∫ t in (-1 : ℝ)..1,
      (T ℝ j).eval t * (T ℝ k).eval t / Real.sqrt (1 - t ^ 2) =
        if j = k then (if j = 0 then Real.pi else Real.pi / 2) else 0 := by
  have heq : ∫ t in (-1 : ℝ)..1,
      (T ℝ j).eval t * (T ℝ k).eval t / Real.sqrt (1 - t ^ 2) =
        ∫ t, (T ℝ j).eval t * (T ℝ k).eval t ∂measureT := by
    rw [integral_measureT]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [div_eq_mul_inv, Real.sqrt_inv]
  rw [heq]
  split_ifs with hjk hj0
  · subst hjk hj0
    exact integral_eval_T_real_mul_self_measureT_zero
  · subst hjk
    exact integral_T_real_mul_self_measureT_of_ne_zero hj0
  · exact integral_eval_T_real_mul_eval_T_real_measureT_of_ne hjk

/-- Low-degree non-vacuity witness at `k = 0` and `t = 0`: verifies the explicit derivatives of
`T_1` and `U_0(x) √(1 - x ^ 2)`, the Cauchy principal value integral at `t = 0`, and the
first-kind orthogonality inner products for `j, k ∈ {0, 1}`. -/
theorem chebyshev_hilbert_low_degree_witness :
    derivative (T ℝ (0 + 1)) = 1 ∧
      deriv (fun x ↦ (U ℝ 0).eval x * Real.sqrt (1 - x ^ 2)) 0 = 0 ∧
      iteratedDeriv 3 (fun x ↦ (U ℝ 0).eval x * Real.sqrt (1 - x ^ 2)) 0 = 0 ∧
      (∫ t in (-1 : ℝ)..1, (T ℝ 0).eval t * (T ℝ 0).eval t / Real.sqrt (1 - t ^ 2)) =
        Real.pi ∧
      (∫ t in (-1 : ℝ)..1, (T ℝ 1).eval t * (T ℝ 1).eval t / Real.sqrt (1 - t ^ 2)) =
        Real.pi / 2 ∧
      (∫ t in (-1 : ℝ)..1, (T ℝ 0).eval t * (T ℝ 1).eval t / Real.sqrt (1 - t ^ 2)) = 0 := by
  have ht0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [derivative_T_succ]
    simp
  · have h := deriv_sqrt_one_sub_sq_mul_U 0 ht0
    have hz : ((0 : ℕ) : ℤ) = 0 := rfl
    rw [hz, show (0 : ℤ) + 1 = 1 by rfl, T_one, eval_X] at h
    simp
  · have h := iteratedDeriv_three_sqrt_one_sub_sq_mul_U 0 ht0
    have hz : ((0 : ℕ) : ℤ) = 0 := rfl
    rw [hz, show (0 : ℤ) + 1 = 1 by rfl, show (0 : ℤ) + 3 = 3 by rfl, T_one, U_one,
      eval_X] at h
    have hT3 : (T ℝ 3).eval 0 = 0 := by
      have ha := congrArg (Polynomial.eval (0 : ℝ)) (T_add_two ℝ 1)
      rw [show (1 : ℤ) + 2 = 3 by rfl, show (1 : ℤ) + 1 = 2 by rfl, T_two] at ha
      simpa using ha
    rw [hT3] at h
    simpa using h
  · simpa using integral_T_mul_T_div_sqrt_one_sub_sq 0 0
  · simpa using integral_T_mul_T_div_sqrt_one_sub_sq 1 1
  · simpa using integral_T_mul_T_div_sqrt_one_sub_sq 0 1

end FirstKindOrthogonality

end Polynomial.Chebyshev
