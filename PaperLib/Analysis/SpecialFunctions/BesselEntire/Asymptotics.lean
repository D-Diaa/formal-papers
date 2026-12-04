module

public import PaperLib.Analysis.SpecialFunctions.BesselEntire.Basic
public import PaperLib.Analysis.SpecialFunctions.HankelLargeArg

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Large-Argument Asymptotics, Zero Spacing, and Vertical Lower Bounds for `A_ν` and `B_ν`

Asymptotic, zero-spacing, and complex-plane lower-bound theory for `Real.besselJ`,
`PaperLib.Complex.besselA`, `PaperLib.Complex.besselB`, `PaperLib.Real.besselA`, and
`PaperLib.Real.besselB` across all real orders `ν > -1`:

1. **Extension of Hankel asymptotics to all `ν > -1` (and all `ν : ℝ`)**: algebraic coefficient
   recurrence for `Real.hankelCoeff`, complex-sum recurrence for `Real.hankelCosApprox`, and
   extension of `Real.exists_abs_besselJ_sub_hankelCosApprox_le` from `-1 / 2 < ν` to all
   `-1 < ν` and all `ν : ℝ`.
2. **Non-vanishing quadratic energy and derivative bounds at zeros**: two-sided bounds
   `c * x⁻¹ ≤ J_ν(x)^2 + J_{ν + 1}(x)^2 ≤ C * x⁻¹` on `[1, ∞)`, global two-sided comparability
   `A_ν(x)^2 + B_ν(x)^2 ≃_ν (1 + |x|)^{-2 ν - 1}` on `ℝ` (`≃_ν 1` on `|x| ≤ 1` and
   `≃_ν |x|^{-2 ν - 1}` on `|x| ≥ 1`), first-derivative bounds `|A_ν'(t)| ≃_ν |t|^{-ν - 1/2}`
   and `|B_ν'(u)| ≃_ν |u|^{-ν - 1/2}` at nonzero zeros, second-derivative upper bounds
   `O(|t|^{-ν - 3/2})` for all `ν > -1` and two-sided bounds for `ν ≠ -1 / 2` (with exact
   vanishing witnesses at `ν = -1 / 2`).
3. **Consecutive zero spacing and linear growth**: uniform positive lower and upper bounds
   `c ≤ j_{ν, k + 1} - j_{ν, k} ≤ C` (`k ≥ 1`) and two-sided linear growth
   `c * k ≤ j_{ν, k} ≤ C * k` for all `ν > -1`.
4. **Vertical and sectorial lower bounds from the Hadamard product**: `‖A_ν(x + i y)‖ ≥ 1` and
   `‖B_ν(x + i y)‖ ≥ ‖x + i y‖ / (2 (ν + 1))` in the hourglass `|x| ≤ |y|`, vertical
   monotonicity `‖A_ν(u + i y)‖ ≥ ‖A_ν(u)‖` and `‖B_ν(u + i y)‖ ≥ ‖B_ν(u)‖`, and the
   exponential growth factor `(19 / 16)^{card}` over zeros `η_k ≤ |u| / 4` when `|y| ≥ |u| / 2`.

## Main results

* `PaperLib.Real.exists_abs_besselJ_sub_hankelCosApprox_le_all`: unconditional Hankel asymptotic
  error bound for all `ν : ℝ` (including all `-1 < ν`).
* `PaperLib.Real.besselJ_sq_add_besselJ_succ_sq_bounds`,
  `PaperLib.Real.besselA_sq_add_besselB_sq_bounds`,
  `PaperLib.Real.besselA_sq_add_besselB_sq_bounds_of_abs_le_one`,
  `PaperLib.Real.besselA_sq_add_besselB_sq_bounds_of_one_le_abs`: quadratic energy bounds for
  `(J_ν, J_{ν+1})` and `(A_ν, B_ν)`.
* `PaperLib.Real.exists_abs_deriv_besselA_bounds_of_eq_zero`,
  `PaperLib.Real.deriv_deriv_besselA_of_eq_zero`,
  `PaperLib.Real.exists_abs_deriv_deriv_besselA_le_of_eq_zero`,
  `PaperLib.Real.exists_abs_deriv_deriv_besselA_bounds_of_eq_zero`,
  `PaperLib.Real.deriv_deriv_besselA_neg_one_half_eq_zero`,
  `PaperLib.Real.exists_abs_deriv_besselB_bounds_of_eq_zero`,
  `PaperLib.Real.deriv_deriv_besselB_of_eq_zero`,
  `PaperLib.Real.exists_abs_deriv_deriv_besselB_le_of_eq_zero`,
  `PaperLib.Real.exists_abs_deriv_deriv_besselB_bounds_of_eq_zero`,
  `PaperLib.Real.deriv_deriv_besselB_neg_one_half_eq_zero`: first- and second-derivative bounds
  at zeros and `ν = -1 / 2` vanishing witnesses.
* `PaperLib.Real.besselJOrderZero_succ_sub_bounds`, `PaperLib.Real.besselJOrderZero_linear_bounds`,
  `PaperLib.Real.finite_besselJOrderZero_succ_le`,
  `PaperLib.Real.exists_linear_le_natCard_besselJOrderZero_le`: consecutive zero spacing, linear
  growth, and zero counting for all `-1 < ν`.
* `PaperLib.Complex.one_le_norm_besselA_add_mul_I`,
  `PaperLib.Complex.norm_div_le_norm_besselB_add_mul_I`,
  `PaperLib.Complex.norm_besselA_le_norm_besselA_add_mul_I`,
  `PaperLib.Complex.norm_besselB_le_norm_besselB_add_mul_I`,
  `PaperLib.Complex.pow_mul_norm_besselA_le_norm_add_mul_I_of_finset`,
  `PaperLib.Complex.pow_natCard_mul_norm_besselA_le_norm_add_mul_I`,
  `PaperLib.Complex.pow_mul_norm_besselB_le_norm_add_mul_I_of_finset`,
  `PaperLib.Complex.pow_natCard_mul_norm_besselB_le_norm_add_mul_I`: Hadamard-product sectorial
  and vertical lower bounds.

## References

* W. Magnus, F. Oberhettinger, and R. P. Soni, *Formulas and Theorems for the Special Functions
  of Mathematical Physics*, Springer, 1966, DOI `10.1007/978-3-662-11761-3`.
* G. E. Andrews, R. Askey, and R. Roy, *Special Functions*, Cambridge University Press, 1999,
  DOI `10.1017/cbo9781107325937`.
* Á. Elbert, *Some recent results on the zeros of Bessel functions and orthogonal polynomials*,
  Journal of Computational and Applied Mathematics 133 (2001), 65–83,
  DOI `10.1016/s0377-0427(00)00635-x`.
* Á. Elbert and A. Laforgia, *On the Square of the Zeros of Bessel Functions*,
  SIAM Journal on Mathematical Analysis 15 (1984), 206–212, DOI `10.1137/0515017`.
* J. T. Lewis and M. E. Muldoon, *Monotonicity and Convexity Properties of Zeros of Bessel
  Functions*, SIAM Journal on Mathematical Analysis 8 (1977), 171–178, DOI `10.1137/0508012`.
-/

public section

noncomputable section

open Filter Set
open scoped Nat Topology Real

/-! ### 1. Extension of Hankel asymptotics to all `ν > -1` and all `ν : ℝ` -/

namespace PaperLib.Real

open _root_.Real

private lemma hankelCoeff_add_one_mul (ν : ℝ) (m : ℕ) :
    (ν - (m : ℝ) + 1 / 2) * hankelCoeff (ν + 1) m = (ν + (m : ℝ) + 1 / 2) * hankelCoeff ν m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [hankelCoeff_succ, hankelCoeff_succ]
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have h1 : (ν - ((m + 1 : ℕ) : ℝ) + 1 / 2) * (hankelCoeff (ν + 1) m *
        (4 * (ν + 1) ^ 2 - (2 * (m : ℝ) + 1) ^ 2) / (8 * ((m : ℝ) + 1))) =
        ((ν - (m : ℝ) - 1 / 2) * (ν + (m : ℝ) + 3 / 2) / (2 * ((m : ℝ) + 1))) *
          ((ν - (m : ℝ) + 1 / 2) * hankelCoeff (ν + 1) m) := by
      push_cast; field_simp [hm1]; ring
    rw [h1, ih]
    push_cast; field_simp [hm1]; ring

private lemma hankelCoeff_succ_eq_sub (ν : ℝ) (m : ℕ) :
    hankelCoeff ν (m + 1) =
      hankelCoeff (ν + 2) (m + 1) - 2 * (ν + 1) * hankelCoeff (ν + 1) m := by
  have h1 := hankelCoeff_add_one_mul (ν + 1) m
  have h0 := hankelCoeff_add_one_mul ν m
  rw [show ν + 1 + 1 = ν + 2 by ring] at h1
  rw [hankelCoeff_succ (ν + 2) m, hankelCoeff_succ ν m]
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hm_eq : (ν - (m : ℝ) + 3 / 2) * hankelCoeff (ν + 2) m =
      (ν + (m : ℝ) + 3 / 2) * hankelCoeff (ν + 1) m := by
    linear_combination h1
  have hA : hankelCoeff (ν + 2) m * (4 * (ν + 2) ^ 2 - (2 * (m : ℝ) + 1) ^ 2) /
      (8 * ((m : ℝ) + 1)) - 2 * (ν + 1) * hankelCoeff (ν + 1) m =
      (ν + (m : ℝ) + 5 / 2) / (2 * ((m : ℝ) + 1)) *
        ((ν - (m : ℝ) + 3 / 2) * hankelCoeff (ν + 2) m) -
        2 * (ν + 1) * hankelCoeff (ν + 1) m := by
    field_simp [hm1]; ring
  rw [hA, hm_eq]
  have hB : (ν + (m : ℝ) + 5 / 2) / (2 * ((m : ℝ) + 1)) *
      ((ν + (m : ℝ) + 3 / 2) * hankelCoeff (ν + 1) m) -
      2 * (ν + 1) * hankelCoeff (ν + 1) m =
      (ν - (m : ℝ) - 1 / 2) / (2 * ((m : ℝ) + 1)) *
        ((ν - (m : ℝ) + 1 / 2) * hankelCoeff (ν + 1) m) := by
    field_simp [hm1]; ring
  rw [hB, h0]
  field_simp [hm1]; ring

private def hankelComplexSum (ν : ℝ) (M : ℕ) (x : ℝ) : ℂ :=
  ∑ k ∈ Finset.range M, Complex.I ^ k * (hankelCoeff ν k : ℂ) * (x : ℂ) ^ (-(k : ℤ))

private lemma hankelComplexSum_two_mul (ν : ℝ) (N : ℕ) (x : ℝ) :
    hankelComplexSum ν (2 * N) x =
      (hankelEvenPoly ν N x : ℂ) + Complex.I * (hankelOddPoly ν N x : ℂ) := by
  induction N with
  | zero => simp [hankelComplexSum]
  | succ N ih =>
    rw [hankelComplexSum, show 2 * (N + 1) = (2 * N + 1) + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ← hankelComplexSum, ih, hankelEvenPoly_succ, hankelOddPoly_succ,
      show Complex.I ^ (2 * N) = (-1 : ℂ) ^ N by rw [pow_mul, Complex.I_sq],
      show Complex.I ^ (2 * N + 1) = Complex.I * (-1 : ℂ) ^ N by
        rw [pow_succ, pow_mul, Complex.I_sq, mul_comm],
      zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
    push_cast; ring

private lemma hankelCosApprox_eq_re (ν : ℝ) (N : ℕ) (x : ℝ) :
    hankelCosApprox ν N x = sqrt (2 / (π * x)) *
      (Complex.exp (Complex.I * (hankelPhase ν x : ℂ)) * hankelComplexSum ν (2 * N) x).re := by
  rw [hankelComplexSum_two_mul, hankelCosApprox_def,
    show Complex.I * (hankelPhase ν x : ℂ) = (hankelPhase ν x : ℂ) * Complex.I by ring,
    Complex.exp_mul_I]
  simp [Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re,
    Complex.sin_ofReal_im]

private lemma hankelComplexSum_recurrence (ν : ℝ) {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : x ≠ 0) :
    hankelComplexSum (ν + 2) (2 * N) x -
        2 * ((ν : ℂ) + 1) * Complex.I / (x : ℂ) * hankelComplexSum (ν + 1) (2 * N) x =
      hankelComplexSum ν (2 * N) x -
        2 * ((ν : ℂ) + 1) * Complex.I ^ (2 * N) *
          (hankelCoeff (ν + 1) (2 * N - 1) : ℂ) * (x : ℂ) ^ (-(2 * N : ℤ)) := by
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  set M : ℕ := 2 * N - 1
  have h2N : 2 * N = M + 1 := by omega
  rw [h2N]
  have hsplit_nu2 : hankelComplexSum (ν + 2) (M + 1) x =
      1 + ∑ k ∈ Finset.range M, Complex.I ^ (k + 1) *
        (hankelCoeff (ν + 2) (k + 1) : ℂ) * (x : ℂ) ^ (-((k + 1 : ℕ) : ℤ)) := by
    rw [hankelComplexSum, Finset.sum_range_succ']
    simp [add_comm]
  have hsplit_nu0 : hankelComplexSum ν (M + 1) x =
      1 + ∑ k ∈ Finset.range M, Complex.I ^ (k + 1) *
        (hankelCoeff ν (k + 1) : ℂ) * (x : ℂ) ^ (-((k + 1 : ℕ) : ℤ)) := by
    rw [hankelComplexSum, Finset.sum_range_succ']
    simp [add_comm]
  have hsplit_nu1 : 2 * ((ν : ℂ) + 1) * Complex.I / (x : ℂ) *
      hankelComplexSum (ν + 1) (M + 1) x =
      (∑ k ∈ Finset.range M, Complex.I ^ (k + 1) *
        (2 * ((ν : ℂ) + 1) * (hankelCoeff (ν + 1) k : ℂ)) *
        (x : ℂ) ^ (-((k + 1 : ℕ) : ℤ))) +
      2 * ((ν : ℂ) + 1) * Complex.I ^ (M + 1) *
        (hankelCoeff (ν + 1) M : ℂ) * (x : ℂ) ^ (-((M + 1 : ℕ) : ℤ)) := by
    rw [hankelComplexSum, Finset.sum_range_succ, mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_succ', show (-((k + 1 : ℕ) : ℤ)) = -(k : ℤ) + (-1 : ℤ) by omega,
        zpow_add₀ hxC, zpow_neg_one]
      ring
    · rw [pow_succ', show (-((M + 1 : ℕ) : ℤ)) = -(M : ℤ) + (-1 : ℤ) by omega,
        zpow_add₀ hxC, zpow_neg_one]
      ring
  rw [hsplit_nu2, hsplit_nu0, hsplit_nu1]
  have hsum_sub : (∑ k ∈ Finset.range M, Complex.I ^ (k + 1) *
      (hankelCoeff (ν + 2) (k + 1) : ℂ) * (x : ℂ) ^ (-((k + 1 : ℕ) : ℤ))) -
      (∑ k ∈ Finset.range M, Complex.I ^ (k + 1) *
        (2 * ((ν : ℂ) + 1) * (hankelCoeff (ν + 1) k : ℂ)) *
        (x : ℂ) ^ (-((k + 1 : ℕ) : ℤ))) =
      ∑ k ∈ Finset.range M, Complex.I ^ (k + 1) *
        (hankelCoeff ν (k + 1) : ℂ) * (x : ℂ) ^ (-((k + 1 : ℕ) : ℤ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcoeff : (hankelCoeff ν (k + 1) : ℂ) =
        (hankelCoeff (ν + 2) (k + 1) : ℂ) -
          2 * ((ν : ℂ) + 1) * (hankelCoeff (ν + 1) k : ℂ) := by
      exact_mod_cast hankelCoeff_succ_eq_sub ν k
    rw [hcoeff]; ring
  have hcast_M : (-(2 * (N : ℤ))) = -((M + 1 : ℕ) : ℤ) := by omega
  rw [hcast_M]
  linear_combination hsum_sub

private lemma exists_abs_hankelCosApprox_recurrence_le (ν : ℝ) (N : ℕ) :
    ∃ C ≥ 0, ∀ x : ℝ, 1 ≤ x →
      |2 * (ν + 1) / x * hankelCosApprox (ν + 1) N x -
          hankelCosApprox (ν + 2) N x - hankelCosApprox ν N x| ≤
        C * x ^ (-(2 * (N : ℝ) + 1 / 2)) := by
  cases N with
  | zero =>
    refine ⟨0, le_rfl, fun x _ ↦ ?_⟩
    simp [hankelCosApprox_def]
  | succ n =>
    set N : ℕ := n + 1
    set C : ℝ := sqrt (2 / π) * (2 * |ν + 1| * |hankelCoeff (ν + 1) (2 * N - 1)|)
    refine ⟨C, by positivity, fun x hx ↦ ?_⟩
    have hx0 : 0 < x := by linarith
    have hph1 : Complex.exp (Complex.I * (hankelPhase (ν + 1) x : ℂ)) =
        -Complex.I * Complex.exp (Complex.I * (hankelPhase ν x : ℂ)) := by
      rw [hankelPhase_def, hankelPhase_def,
        show (x - (ν + 1) * π / 2 - π / 4 : ℝ) = (x - ν * π / 2 - π / 4) - π / 2 by ring]
      push_cast
      rw [mul_sub, Complex.exp_sub,
        show Complex.I * ((π : ℂ) / 2) = ((π / 2 : ℂ) * Complex.I) by ring,
        Complex.exp_pi_div_two_mul_I, div_eq_mul_inv, Complex.inv_I]
      ring
    have hph2 : Complex.exp (Complex.I * (hankelPhase (ν + 2) x : ℂ)) =
        -Complex.exp (Complex.I * (hankelPhase ν x : ℂ)) := by
      rw [hankelPhase_def, hankelPhase_def,
        show (x - (ν + 2) * π / 2 - π / 4 : ℝ) = (x - ν * π / 2 - π / 4) - π by ring]
      push_cast
      rw [mul_sub, Complex.exp_sub, show Complex.I * (π : ℂ) = ((π : ℂ) * Complex.I) by ring,
        Complex.exp_pi_mul_I, div_eq_mul_inv, inv_neg, inv_one, mul_neg_one]
    rw [hankelCosApprox_eq_re (ν + 1) N x, hankelCosApprox_eq_re (ν + 2) N x,
      hankelCosApprox_eq_re ν N x, hph1, hph2]
    have hcomb : 2 * (ν + 1) / x * (sqrt (2 / (π * x)) *
          (-Complex.I * Complex.exp (Complex.I * (hankelPhase ν x : ℂ)) *
            hankelComplexSum (ν + 1) (2 * N) x).re) -
        sqrt (2 / (π * x)) *
          (-Complex.exp (Complex.I * (hankelPhase ν x : ℂ)) *
            hankelComplexSum (ν + 2) (2 * N) x).re -
        sqrt (2 / (π * x)) *
          (Complex.exp (Complex.I * (hankelPhase ν x : ℂ)) *
            hankelComplexSum ν (2 * N) x).re =
        sqrt (2 / (π * x)) *
          (Complex.exp (Complex.I * (hankelPhase ν x : ℂ)) *
            (hankelComplexSum (ν + 2) (2 * N) x -
              2 * ((ν : ℂ) + 1) * Complex.I / (x : ℂ) * hankelComplexSum (ν + 1) (2 * N) x -
              hankelComplexSum ν (2 * N) x)).re := by
      have hre_coef : ∀ w : ℂ, (2 * (ν + 1) / x) * w.re =
          (((2 * (ν + 1) / x : ℝ) : ℂ) * w).re := fun w ↦ (Complex.re_ofReal_mul _ _).symm
      rw [mul_left_comm (2 * (ν + 1) / x), hre_coef, ← mul_sub, ← mul_sub,
        ← Complex.sub_re, ← Complex.sub_re]
      congr 2
      push_cast
      ring
    rw [hcomb, hankelComplexSum_recurrence ν (Nat.succ_pos n) hx0.ne']
    have hre_le : |(Complex.exp (Complex.I * (hankelPhase ν x : ℂ)) *
        (hankelComplexSum ν (2 * N) x -
          2 * ((ν : ℂ) + 1) * Complex.I ^ (2 * N) *
            (hankelCoeff (ν + 1) (2 * N - 1) : ℂ) * (x : ℂ) ^ (-(2 * N : ℤ)) -
          hankelComplexSum ν (2 * N) x)).re| ≤
        (2 * |ν + 1| * |hankelCoeff (ν + 1) (2 * N - 1)|) * x ^ (-((2 * N : ℕ) : ℝ)) := by
      rw [sub_sub_cancel_left]
      calc |(Complex.exp (Complex.I * (hankelPhase ν x : ℂ)) * _).re|
          ≤ ‖Complex.exp (Complex.I * (hankelPhase ν x : ℂ)) * _‖ := Complex.abs_re_le_norm _
        _ = ‖-(2 * ((ν : ℂ) + 1) * Complex.I ^ (2 * N) *
              (hankelCoeff (ν + 1) (2 * N - 1) : ℂ) * (x : ℂ) ^ (-(2 * N : ℤ)))‖ := by
            rw [norm_mul, Complex.norm_exp,
              show (Complex.I * (hankelPhase ν x : ℂ)).re = 0 by simp, Real.exp_zero, one_mul]
        _ = 2 * |ν + 1| * |hankelCoeff (ν + 1) (2 * N - 1)| * x ^ (-((2 * N : ℕ) : ℝ)) := by
            rw [norm_neg, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, norm_pow,
              Complex.norm_I, one_pow, mul_one,
              show ((ν : ℂ) + 1) = ((ν + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
              Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, norm_zpow, Complex.norm_real,
              Real.norm_eq_abs, abs_of_pos hx0, ← Real.rpow_intCast x (-(2 * N : ℤ))]
            simp
    have hsqrt : sqrt (2 / (π * x)) = sqrt (2 / π) * x ^ (-(1 / 2 : ℝ)) := by
      rw [show 2 / (π * x) = (2 / π) * x⁻¹ by ring, sqrt_mul (by positivity), sqrt_inv,
        rpow_neg hx0.le, sqrt_eq_rpow x]
    rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]
    calc sqrt (2 / (π * x)) * |(Complex.exp (Complex.I * (hankelPhase ν x : ℂ)) * _).re|
        ≤ sqrt (2 / (π * x)) *
            ((2 * |ν + 1| * |hankelCoeff (ν + 1) (2 * N - 1)|) * x ^ (-((2 * N : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left hre_le (sqrt_nonneg _)
      _ = C * (x ^ (-(1 / 2 : ℝ)) * x ^ (-((2 * N : ℕ) : ℝ))) := by rw [hsqrt]; dsimp [C]; ring
      _ = C * x ^ (-(2 * (N : ℝ) + 1 / 2)) := by
          rw [← rpow_add hx0]; congr 2; push_cast; ring

private lemma exists_abs_besselJ_sub_hankelCosApprox_le_step {ν : ℝ} {N : ℕ}
    (h1 : ∃ C ≥ 0, ∀ x : ℝ, 1 ≤ x →
      |besselJ (ν + 1) x - hankelCosApprox (ν + 1) N x| ≤ C * x ^ (-(2 * (N : ℝ) + 1 / 2)))
    (h2 : ∃ C ≥ 0, ∀ x : ℝ, 1 ≤ x →
      |besselJ (ν + 2) x - hankelCosApprox (ν + 2) N x| ≤ C * x ^ (-(2 * (N : ℝ) + 1 / 2))) :
    ∃ C ≥ 0, ∀ x : ℝ, 1 ≤ x →
      |besselJ ν x - hankelCosApprox ν N x| ≤ C * x ^ (-(2 * (N : ℝ) + 1 / 2)) := by
  obtain ⟨C₁, hC₁, hbd₁⟩ := h1
  obtain ⟨C₂, hC₂, hbd₂⟩ := h2
  obtain ⟨C₃, hC₃, hbd₃⟩ := exists_abs_hankelCosApprox_recurrence_le ν N
  refine ⟨2 * |ν + 1| * C₁ + C₂ + C₃, by positivity, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hrec : besselJ ν x = 2 * (ν + 1) / x * besselJ (ν + 1) x - besselJ (ν + 2) x := by
    have h := two_mul_self_mul_besselJ (ν + 1) x
    rw [show ν + 1 - 1 = ν by ring, show ν + 1 + 1 = ν + 2 by ring] at h
    field_simp [hx0.ne'] at h ⊢
    linarith
  have hsplit : besselJ ν x - hankelCosApprox ν N x =
      2 * (ν + 1) / x * (besselJ (ν + 1) x - hankelCosApprox (ν + 1) N x) -
        (besselJ (ν + 2) x - hankelCosApprox (ν + 2) N x) +
        (2 * (ν + 1) / x * hankelCosApprox (ν + 1) N x -
          hankelCosApprox (ν + 2) N x - hankelCosApprox ν N x) := by
    rw [hrec]; ring
  have hinv_le : |2 * (ν + 1) / x| ≤ 2 * |ν + 1| := by
    rw [abs_div, abs_mul, abs_of_pos two_pos, abs_of_pos hx0]
    exact div_le_self (by positivity) hx
  calc |besselJ ν x - hankelCosApprox ν N x|
      ≤ |2 * (ν + 1) / x * (besselJ (ν + 1) x - hankelCosApprox (ν + 1) N x)| +
          |besselJ (ν + 2) x - hankelCosApprox (ν + 2) N x| +
          |2 * (ν + 1) / x * hankelCosApprox (ν + 1) N x -
            hankelCosApprox (ν + 2) N x - hankelCosApprox ν N x| := by
        rw [hsplit]
        exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ 2 * |ν + 1| * (C₁ * x ^ (-(2 * (N : ℝ) + 1 / 2))) +
          C₂ * x ^ (-(2 * (N : ℝ) + 1 / 2)) + C₃ * x ^ (-(2 * (N : ℝ) + 1 / 2)) := by
        rw [abs_mul]
        exact add_le_add
          (add_le_add (mul_le_mul hinv_le (hbd₁ x hx) (abs_nonneg _) (by positivity)) (hbd₂ x hx))
          (hbd₃ x hx)
    _ = (2 * |ν + 1| * C₁ + C₂ + C₃) * x ^ (-(2 * (N : ℝ) + 1 / 2)) := by ring

/-- **Unconditional large-argument Hankel asymptotic error bound** for `Real.besselJ ν x`:
for every `ν : ℝ` and `N : ℕ`, there exists `C ≥ 0` such that for all `x ≥ 1`,
`|besselJ ν x - hankelCosApprox ν N x| ≤ C * x^{-(2 N + 1 / 2)}`. -/
theorem exists_abs_besselJ_sub_hankelCosApprox_le_all (ν : ℝ) (N : ℕ) :
    ∃ C ≥ 0, ∀ x : ℝ, 1 ≤ x →
      |besselJ ν x - hankelCosApprox ν N x| ≤ C * x ^ (-(2 * (N : ℝ) + 1 / 2)) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, -1 / 2 < ν + (k : ℝ) :=
    let ⟨k, hk⟩ := exists_nat_gt (-1 / 2 - ν)
    ⟨k, by linarith⟩
  induction k generalizing ν with
  | zero =>
    simp only [Nat.cast_zero, add_zero] at hk
    exact exists_abs_besselJ_sub_hankelCosApprox_le hk N
  | succ k ih =>
    have h1 : ∃ C ≥ 0, ∀ x : ℝ, 1 ≤ x →
        |besselJ (ν + 1) x - hankelCosApprox (ν + 1) N x| ≤ C * x ^ (-(2 * (N : ℝ) + 1 / 2)) :=
      ih (ν + 1) (by push_cast at hk ⊢; linarith)
    have h2 : ∃ C ≥ 0, ∀ x : ℝ, 1 ≤ x →
        |besselJ (ν + 2) x - hankelCosApprox (ν + 2) N x| ≤ C * x ^ (-(2 * (N : ℝ) + 1 / 2)) :=
      ih (ν + 2) (by push_cast at hk ⊢; linarith)
    exact exists_abs_besselJ_sub_hankelCosApprox_le_step h1 h2

/-! ### 2. Quadratic energy bounds and derivative bounds at zeros -/

private lemma exists_abs_besselJ_sub_leading_cos_le (ν : ℝ) :
    ∃ C ≥ 0, ∀ x : ℝ, 1 ≤ x →
      |besselJ ν x - sqrt (2 / (π * x)) * cos (hankelPhase ν x)| ≤ C * x ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C, hC, hbd⟩ := exists_abs_besselJ_sub_hankelCosApprox_le_all ν 1
  refine ⟨C + sqrt (2 / π) * |hankelCoeff ν 1|, by positivity, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hcos1 : hankelCosApprox ν 1 x =
      sqrt (2 / (π * x)) * cos (hankelPhase ν x) -
        sqrt (2 / (π * x)) * sin (hankelPhase ν x) * (hankelCoeff ν 1 * x⁻¹) := by
    rw [hankelCosApprox_def, hankelEvenPoly_def, hankelOddPoly_def]
    simp [Finset.range_one]
    ring
  have htail : |sqrt (2 / (π * x)) * sin (hankelPhase ν x) * (hankelCoeff ν 1 * x⁻¹)| ≤
      sqrt (2 / π) * |hankelCoeff ν 1| * x ^ (-(3 / 2 : ℝ)) := by
    have hsqrt : sqrt (2 / (π * x)) = sqrt (2 / π) * x ^ (-(1 / 2 : ℝ)) := by
      rw [show 2 / (π * x) = (2 / π) * x⁻¹ by ring, sqrt_mul (by positivity), sqrt_inv,
        rpow_neg hx0.le, sqrt_eq_rpow x]
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sqrt_nonneg _), abs_of_pos (inv_pos.mpr hx0),
      hsqrt]
    calc sqrt (2 / π) * x ^ (-(1 / 2 : ℝ)) * |sin (hankelPhase ν x)| * (|hankelCoeff ν 1| * x⁻¹)
        ≤ sqrt (2 / π) * x ^ (-(1 / 2 : ℝ)) * 1 * (|hankelCoeff ν 1| * x⁻¹) := by
          gcongr; exact abs_sin_le_one _
      _ = sqrt (2 / π) * |hankelCoeff ν 1| * (x ^ (-(1 / 2 : ℝ)) * x ^ (-1 : ℝ)) := by
          rw [rpow_neg_one]; ring
      _ = sqrt (2 / π) * |hankelCoeff ν 1| * x ^ (-(3 / 2 : ℝ)) := by
          rw [← rpow_add hx0]; congr 2; norm_num
  have h1 := hbd x hx
  have h52_le : x ^ (-(2 * ((1 : ℕ) : ℝ) + 1 / 2)) ≤ x ^ (-(3 / 2 : ℝ)) :=
    rpow_le_rpow_of_exponent_le hx (by norm_num)
  calc |besselJ ν x - sqrt (2 / (π * x)) * cos (hankelPhase ν x)|
      = |(besselJ ν x - hankelCosApprox ν 1 x) +
          (hankelCosApprox ν 1 x - sqrt (2 / (π * x)) * cos (hankelPhase ν x))| := by
        congr 1; ring
    _ ≤ |besselJ ν x - hankelCosApprox ν 1 x| +
          |hankelCosApprox ν 1 x - sqrt (2 / (π * x)) * cos (hankelPhase ν x)| := abs_add_le _ _
    _ ≤ C * x ^ (-(2 * ((1 : ℕ) : ℝ) + 1 / 2)) +
          |-(sqrt (2 / (π * x)) * sin (hankelPhase ν x) * (hankelCoeff ν 1 * x⁻¹))| := by
        refine add_le_add h1 ?_
        rw [hcos1]; ring_nf; exact le_rfl
    _ ≤ C * x ^ (-(3 / 2 : ℝ)) + sqrt (2 / π) * |hankelCoeff ν 1| * x ^ (-(3 / 2 : ℝ)) := by
        rw [abs_neg]
        exact add_le_add (mul_le_mul_of_nonneg_left h52_le hC) htail
    _ = (C + sqrt (2 / π) * |hankelCoeff ν 1|) * x ^ (-(3 / 2 : ℝ)) := by ring

private lemma besselJ_sq_add_besselJ_succ_sq_pos {ν : ℝ} (hν : -1 < ν) {x : ℝ} (hx : 0 < x) :
    0 < besselJ ν x ^ 2 + besselJ (ν + 1) x ^ 2 := by
  by_contra! hle
  have h0 : besselJ ν x = 0 := by nlinarith [sq_nonneg (besselJ ν x), sq_nonneg (besselJ (ν + 1) x)]
  have h1 : besselJ (ν + 1) x = 0 := by
    nlinarith [sq_nonneg (besselJ ν x), sq_nonneg (besselJ (ν + 1) x)]
  have hd := deriv_besselJ ν hx
  rw [h0, h1, mul_zero, sub_zero] at hd
  exact deriv_besselJ_ne_zero_of_eq_zero hν hx h0 hd

/-- **Quadratic energy bounds** for `(J_ν, J_{ν + 1})`: for all `ν > -1`, there exist `0 < c, C`
such that `c * x⁻¹ ≤ J_ν(x)^2 + J_{ν + 1}(x)^2 ≤ C * x⁻¹` for all `x ≥ 1`. -/
theorem besselJ_sq_add_besselJ_succ_sq_bounds {ν : ℝ} (hν : -1 < ν) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      c * x⁻¹ ≤ besselJ ν x ^ 2 + besselJ (ν + 1) x ^ 2 ∧
        besselJ ν x ^ 2 + besselJ (ν + 1) x ^ 2 ≤ C * x⁻¹ := by
  obtain ⟨M₀, _, hbd_M₀⟩ := exists_abs_besselJ_sub_hankelCosApprox_le_all ν 0
  obtain ⟨M₁, _, hbd_M₁⟩ := exists_abs_besselJ_sub_hankelCosApprox_le_all (ν + 1) 0
  obtain ⟨E₀, _, hbd_E₀⟩ := exists_abs_besselJ_sub_leading_cos_le ν
  obtain ⟨E₁, _, hbd_E₁⟩ := exists_abs_besselJ_sub_leading_cos_le (ν + 1)
  have hsq_half : ∀ x : ℝ, 1 ≤ x → (x ^ (-(1 / 2 : ℝ))) ^ 2 = x⁻¹ := fun x hx ↦ by
    rw [← rpow_natCast (x ^ (-(1 / 2 : ℝ))) 2, ← rpow_mul (by linarith),
      show (-(1 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = -1 by norm_num, rpow_neg_one]
  have hup_all : ∀ x : ℝ, 1 ≤ x →
      besselJ ν x ^ 2 + besselJ (ν + 1) x ^ 2 ≤ (M₀ ^ 2 + M₁ ^ 2 + 1) * x⁻¹ := fun x hx ↦ by
    have h0 := hbd_M₀ x hx
    have h1 := hbd_M₁ x hx
    simp only [hankelCosApprox_def, hankelEvenPoly_zero, hankelOddPoly_zero, mul_zero, sub_zero,
      Nat.cast_zero, zero_add] at h0 h1
    have hs0 : besselJ ν x ^ 2 ≤ M₀ ^ 2 * x⁻¹ := by
      rw [← sq_abs (besselJ ν x), ← hsq_half x hx, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) h0 2
    have hs1 : besselJ (ν + 1) x ^ 2 ≤ M₁ ^ 2 * x⁻¹ := by
      rw [← sq_abs (besselJ (ν + 1) x), ← hsq_half x hx, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hx_inv_nn : 0 ≤ x⁻¹ := by positivity
    linarith
  set X₀ : ℝ := max 1 (sqrt (2 * π * (E₀ ^ 2 + E₁ ^ 2 + 1)))
  have hX₀_ge1 : 1 ≤ X₀ := le_max_left _ _
  have hlow_tail : ∀ x : ℝ, X₀ ≤ x →
      (1 / (2 * π)) * x⁻¹ ≤ besselJ ν x ^ 2 + besselJ (ν + 1) x ^ 2 := fun x hx ↦ by
    have hx1 : 1 ≤ x := hX₀_ge1.trans hx
    have hx0 : 0 < x := by linarith
    set ω := hankelPhase ν x
    have hph1 : hankelPhase (ν + 1) x = ω - π / 2 := by
      dsimp [ω]; rw [hankelPhase_def, hankelPhase_def]; ring
    have hcos_sq : (sqrt (2 / (π * x)) * cos ω) ^ 2 + (sqrt (2 / (π * x)) * sin ω) ^ 2 =
        2 / (π * x) := by
      rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one, sq_sqrt (by positivity)]
    have hsplit_sq : ∀ a b : ℝ, a ^ 2 / 2 - (b - a) ^ 2 ≤ b ^ 2 := fun a b ↦ by
      nlinarith [sq_nonneg (a - 2 * b)]
    have h0 := hbd_E₀ x hx1
    have h1 := hbd_E₁ x hx1
    rw [hph1, cos_sub_pi_div_two] at h1
    have he0 : (besselJ ν x - sqrt (2 / (π * x)) * cos ω) ^ 2 ≤ E₀ ^ 2 * x ^ (-3 : ℝ) := by
      have hp := pow_le_pow_left₀ (abs_nonneg _) h0 2
      rw [sq_abs, mul_pow, ← rpow_natCast (x ^ (-(3 / 2 : ℝ))) 2, ← rpow_mul hx0.le,
        show (-(3 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = -3 by norm_num] at hp
      exact hp
    have he1 : (besselJ (ν + 1) x - sqrt (2 / (π * x)) * sin ω) ^ 2 ≤ E₁ ^ 2 * x ^ (-3 : ℝ) := by
      have hp := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs, mul_pow, ← rpow_natCast (x ^ (-(3 / 2 : ℝ))) 2, ← rpow_mul hx0.le,
        show (-(3 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = -3 by norm_num] at hp
      exact hp
    have hcomb := add_le_add (hsplit_sq (sqrt (2 / (π * x)) * cos ω) (besselJ ν x))
      (hsplit_sq (sqrt (2 / (π * x)) * sin ω) (besselJ (ν + 1) x))
    have hmin_ge : 1 / (π * x) - (E₀ ^ 2 + E₁ ^ 2) * x ^ (-3 : ℝ) ≤
        besselJ ν x ^ 2 + besselJ (ν + 1) x ^ 2 := by
      have hsub : (sqrt (2 / (π * x)) * cos ω) ^ 2 / 2 + (sqrt (2 / (π * x)) * sin ω) ^ 2 / 2 =
          1 / (π * x) := by
        rw [← add_div, hcos_sq]; ring
      linarith
    have hx_sq : 2 * π * (E₀ ^ 2 + E₁ ^ 2 + 1) ≤ x ^ 2 := by
      have hle : sqrt (2 * π * (E₀ ^ 2 + E₁ ^ 2 + 1)) ≤ x := (le_max_right _ _).trans hx
      have hp := pow_le_pow_left₀ (sqrt_nonneg _) hle 2
      rwa [sq_sqrt (by positivity)] at hp
    have hx3 : x ^ (-3 : ℝ) = x⁻¹ * (x ^ 2)⁻¹ := by
      rw [show (-3 : ℝ) = -1 + (-2 : ℝ) by norm_num, rpow_add hx0, rpow_neg_one,
        show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, rpow_neg hx0.le, rpow_natCast]
    have hrem_le : (E₀ ^ 2 + E₁ ^ 2) * x ^ (-3 : ℝ) ≤ (1 / (2 * π)) * x⁻¹ := by
      rw [hx3]
      have h2pi : (E₀ ^ 2 + E₁ ^ 2) * (x ^ 2)⁻¹ ≤ 1 / (2 * π) := by
        rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [pi_pos]
      have hmul := mul_le_mul_of_nonneg_left h2pi (inv_nonneg.mpr hx0.le)
      linarith
    have hhalf : 1 / (π * x) - (1 / (2 * π)) * x⁻¹ = (1 / (2 * π)) * x⁻¹ := by ring
    linarith
  let g : ℝ → ℝ := fun x ↦ x * (besselJ ν x ^ 2 + besselJ (ν + 1) x ^ 2)
  have hg_cont : ContinuousOn g (Icc 1 X₀) :=
    continuousOn_id.mul
      (((contDiffOn_besselJ ν).continuousOn.mono
          fun _ (hx : _ ∈ Icc 1 X₀) ↦ zero_lt_one.trans_le hx.1).pow 2 |>.add
        (((contDiffOn_besselJ (ν + 1)).continuousOn.mono
          fun _ (hx : _ ∈ Icc 1 X₀) ↦ zero_lt_one.trans_le hx.1).pow 2))
  obtain ⟨xm, hxm_mem, hxm_min⟩ := isCompact_Icc.exists_isMinOn
    ⟨1, left_mem_Icc.mpr hX₀_ge1⟩ hg_cont
  have hxm_pos : 0 < g xm :=
    mul_pos (zero_lt_one.trans_le hxm_mem.1)
      (besselJ_sq_add_besselJ_succ_sq_pos hν (zero_lt_one.trans_le hxm_mem.1))
  refine ⟨min (g xm) (1 / (2 * π)), M₀ ^ 2 + M₁ ^ 2 + 1,
    lt_min hxm_pos (by positivity), by positivity, fun x hx ↦ ⟨?_, hup_all x hx⟩⟩
  have hx0 : 0 < x := by linarith
  by_cases hxX : x ≤ X₀
  · have hge : min (g xm) (1 / (2 * π)) ≤ g x := (min_le_left _ _).trans (hxm_min ⟨hx, hxX⟩)
    rw [← div_eq_mul_inv, div_le_iff₀ hx0, mul_comm _ x]
    exact hge
  · push Not at hxX
    have hge := hlow_tail x hxX.le
    have hmin : min (g xm) (1 / (2 * π)) ≤ 1 / (2 * π) := min_le_right _ _
    have hinv_nn : 0 ≤ x⁻¹ := by positivity
    exact (mul_le_mul_of_nonneg_right hmin hinv_nn).trans hge

/-- Two-sided quadratic bound for `(A_ν, B_ν)` on `|x| ≤ 1` (`≃_ν 1`). -/
theorem besselA_sq_add_besselB_sq_bounds_of_abs_le_one {ν : ℝ} (hν : -1 < ν) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : ℝ, |x| ≤ 1 →
      c ≤ besselA ν x ^ 2 + besselB ν x ^ 2 ∧ besselA ν x ^ 2 + besselB ν x ^ 2 ≤ C := by
  let S : ℝ → ℝ := fun x ↦ besselA ν x ^ 2 + besselB ν x ^ 2
  have hS_cont : Continuous S :=
    ((contDiff_besselA ν).continuous.pow 2).add ((contDiff_besselB ν).continuous.pow 2)
  have hS_even : ∀ x : ℝ, S (-x) = S x := fun x ↦ by
    dsimp [S]; rw [besselA_neg, besselB_neg, neg_sq]
  have hS_abs : ∀ x : ℝ, S x = S |x| := fun x ↦ by
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_neg hx, hS_even]
  have hS_pos : ∀ x : ℝ, 0 ≤ x → 0 < S x := fun x hx ↦ by
    rcases hx.eq_or_lt with rfl | hx_pos
    · simp [S, besselA_zero hν]
    · have hG : 0 < Gamma (ν + 1) := Gamma_pos_of_pos (by linarith)
      have : 0 < (x / 2) ^ (-ν) := rpow_pos_of_pos (half_pos hx_pos) _
      have hJ := besselJ_sq_add_besselJ_succ_sq_pos hν hx_pos
      have heq : S x = (Gamma (ν + 1) * (x / 2) ^ (-ν)) ^ 2 *
          (besselJ ν x ^ 2 + besselJ (ν + 1) x ^ 2) := by
        dsimp [S]
        rw [besselA_eq_mul_besselJ ν hx_pos, besselB_eq_mul_besselJ ν hx_pos]
        ring
      rw [heq]
      positivity
  obtain ⟨x₁, hx₁_mem, hx₁_min⟩ := isCompact_Icc.exists_isMinOn
    ⟨0, left_mem_Icc.mpr zero_le_one⟩ hS_cont.continuousOn
  obtain ⟨x₂, hx₂_mem, hx₂_max⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, left_mem_Icc.mpr zero_le_one⟩ hS_cont.continuousOn
  refine ⟨S x₁, S x₂, hS_pos x₁ hx₁_mem.1, hS_pos x₂ hx₂_mem.1, fun x hx ↦ ?_⟩
  change S x₁ ≤ S x ∧ S x ≤ S x₂
  rw [hS_abs x]
  exact ⟨hx₁_min ⟨abs_nonneg x, hx⟩, hx₂_max ⟨abs_nonneg x, hx⟩⟩

/-- Two-sided quadratic bound for `(A_ν, B_ν)` on `1 ≤ |x|` (`≃_ν |x|^{-2 ν - 1}`). -/
theorem besselA_sq_add_besselB_sq_bounds_of_one_le_abs {ν : ℝ} (hν : -1 < ν) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : ℝ, 1 ≤ |x| →
      c * |x| ^ (-2 * ν - 1) ≤ besselA ν x ^ 2 + besselB ν x ^ 2 ∧
        besselA ν x ^ 2 + besselB ν x ^ 2 ≤ C * |x| ^ (-2 * ν - 1) := by
  obtain ⟨c₀, C₀, hc₀, hC₀, hJ⟩ := besselJ_sq_add_besselJ_succ_sq_bounds hν
  have hG : 0 < Gamma (ν + 1) := Gamma_pos_of_pos (by linarith)
  set K : ℝ := Gamma (ν + 1) ^ 2 * (2 : ℝ) ^ (2 * ν)
  have hK : 0 < K := by positivity
  refine ⟨K * c₀, K * C₀, mul_pos hK hc₀, mul_pos hK hC₀, fun x hx ↦ ?_⟩
  have hr_pos : 0 < |x| := zero_lt_one.trans_le hx
  have hS_abs : besselA ν x ^ 2 + besselB ν x ^ 2 = besselA ν |x| ^ 2 + besselB ν |x| ^ 2 := by
    rcases le_or_gt 0 x with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, besselA_neg, besselB_neg, neg_sq]
  have hS_eq : besselA ν |x| ^ 2 + besselB ν |x| ^ 2 =
      K * |x| ^ (-2 * ν) * (besselJ ν |x| ^ 2 + besselJ (ν + 1) |x| ^ 2) := by
    rw [besselA_eq_mul_besselJ ν hr_pos, besselB_eq_mul_besselJ ν hr_pos]
    have hpow : ((|x| / 2) ^ (-ν)) ^ 2 = (2 : ℝ) ^ (2 * ν) * |x| ^ (-2 * ν) := by
      rw [div_rpow hr_pos.le zero_le_two, div_pow, ← rpow_natCast (|x| ^ (-ν)) 2,
        ← rpow_mul hr_pos.le, ← rpow_natCast ((2 : ℝ) ^ (-ν)) 2, ← rpow_mul zero_le_two,
        show -ν * ((2 : ℕ) : ℝ) = -(2 * ν) by ring, rpow_neg zero_le_two, div_inv_eq_mul,
        mul_comm, show -(2 * ν) = -2 * ν by ring]
    calc (Gamma (ν + 1) * (|x| / 2) ^ (-ν) * besselJ ν |x|) ^ 2 +
          (Gamma (ν + 1) * (|x| / 2) ^ (-ν) * besselJ (ν + 1) |x|) ^ 2
        = Gamma (ν + 1) ^ 2 * ((|x| / 2) ^ (-ν)) ^ 2 *
            (besselJ ν |x| ^ 2 + besselJ (ν + 1) |x| ^ 2) := by ring
      _ = K * |x| ^ (-2 * ν) * (besselJ ν |x| ^ 2 + besselJ (ν + 1) |x| ^ 2) := by
          rw [hpow]; dsimp [K]; ring
  have hpow_comb : |x| ^ (-2 * ν) * |x|⁻¹ = |x| ^ (-2 * ν - 1) := by
    rw [← rpow_neg_one |x|, ← rpow_add hr_pos]; rfl
  have hJ_x := hJ |x| hx
  have hcoef_nn : 0 ≤ K * |x| ^ (-2 * ν) := by positivity
  rw [hS_abs, hS_eq]
  constructor
  · calc K * c₀ * |x| ^ (-2 * ν - 1)
        = (K * |x| ^ (-2 * ν)) * (c₀ * |x|⁻¹) := by rw [← hpow_comb]; ring
      _ ≤ (K * |x| ^ (-2 * ν)) * (besselJ ν |x| ^ 2 + besselJ (ν + 1) |x| ^ 2) :=
          mul_le_mul_of_nonneg_left hJ_x.1 hcoef_nn
  · calc (K * |x| ^ (-2 * ν)) * (besselJ ν |x| ^ 2 + besselJ (ν + 1) |x| ^ 2)
        ≤ (K * |x| ^ (-2 * ν)) * (C₀ * |x|⁻¹) :=
          mul_le_mul_of_nonneg_left hJ_x.2 hcoef_nn
      _ = K * C₀ * |x| ^ (-2 * ν - 1) := by rw [← hpow_comb]; ring

private lemma rpow_one_add_abs_le_one (p x : ℝ) (hx : |x| ≤ 1) :
    min 1 ((2 : ℝ) ^ p) ≤ (1 + |x|) ^ p ∧ (1 + |x|) ^ p ≤ max 1 ((2 : ℝ) ^ p) := by
  have h1 : 1 ≤ 1 + |x| := le_add_of_nonneg_right (abs_nonneg x)
  have h2 : 1 + |x| ≤ 2 := by linarith
  rcases le_or_gt 0 p with hp | hp
  · exact ⟨(min_le_left _ _).trans (one_le_rpow h1 hp),
      (rpow_le_rpow (by linarith) h2 hp).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (rpow_le_rpow_of_nonpos (by linarith) h2 hp.le),
      (rpow_le_one_of_one_le_of_nonpos h1 hp.le).trans (le_max_left _ _)⟩

private lemma rpow_one_add_abs_ge_one (p x : ℝ) (hx : 1 ≤ |x|) :
    min 1 ((2 : ℝ) ^ p) * |x| ^ p ≤ (1 + |x|) ^ p ∧
      (1 + |x|) ^ p ≤ max 1 ((2 : ℝ) ^ p) * |x| ^ p := by
  have hpos : 0 < |x| := zero_lt_one.trans_le hx
  have h1 : 1 ≤ (1 + |x|) / |x| := (one_le_div hpos).mpr (by linarith)
  have h2 : (1 + |x|) / |x| ≤ 2 := (div_le_iff₀ hpos).mpr (by linarith)
  have hfac : (1 + |x|) ^ p = ((1 + |x|) / |x|) ^ p * |x| ^ p := by
    rw [div_rpow (by linarith) hpos.le, div_mul_cancel₀ _ (rpow_pos_of_pos hpos _).ne']
  have hxp : 0 ≤ |x| ^ p := rpow_nonneg hpos.le _
  rw [hfac]
  rcases le_or_gt 0 p with hp | hp
  · refine ⟨mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (one_le_rpow h1 hp)) hxp,
      mul_le_mul_of_nonneg_right ((rpow_le_rpow (by positivity) h2 hp).trans (le_max_right _ _))
        hxp⟩
  · refine ⟨mul_le_mul_of_nonneg_right
        ((min_le_right _ _).trans (rpow_le_rpow_of_nonpos (by positivity) h2 hp.le)) hxp,
      mul_le_mul_of_nonneg_right
        ((rpow_le_one_of_one_le_of_nonpos h1 hp.le).trans (le_max_left _ _)) hxp⟩

/-- **Global quadratic energy bounds** for `(A_ν, B_ν)` on `ℝ`: for all `ν > -1`,
`besselA ν x ^ 2 + besselB ν x ^ 2 ≃_ν (1 + |x|) ^ (-2 * ν - 1)` uniformly for all `x : ℝ`. -/
theorem besselA_sq_add_besselB_sq_bounds {ν : ℝ} (hν : -1 < ν) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : ℝ,
      c * (1 + |x|) ^ (-2 * ν - 1) ≤ besselA ν x ^ 2 + besselB ν x ^ 2 ∧
        besselA ν x ^ 2 + besselB ν x ^ 2 ≤ C * (1 + |x|) ^ (-2 * ν - 1) := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hbd₁⟩ := besselA_sq_add_besselB_sq_bounds_of_abs_le_one hν
  obtain ⟨c₂, C₂, hc₂, hC₂, hbd₂⟩ := besselA_sq_add_besselB_sq_bounds_of_one_le_abs hν
  set m := min (1 : ℝ) ((2 : ℝ) ^ (-2 * ν - 1))
  set M := max (1 : ℝ) ((2 : ℝ) ^ (-2 * ν - 1))
  have hm_pos : 0 < m := lt_min zero_lt_one (rpow_pos_of_pos two_pos _)
  have hM_pos : 0 < M := lt_max_of_lt_left zero_lt_one
  refine ⟨min (c₁ / M) (c₂ / M), max (C₁ / m) (C₂ / m),
    lt_min (div_pos hc₁ hM_pos) (div_pos hc₂ hM_pos),
    lt_max_of_lt_left (div_pos hC₁ hm_pos), fun x ↦ ?_⟩
  have hpow_nn : 0 ≤ (1 + |x|) ^ (-2 * ν - 1) := rpow_nonneg (by positivity) _
  rcases le_or_gt |x| 1 with hx | hx
  · have h1 := hbd₁ x hx
    have hr := rpow_one_add_abs_le_one (-2 * ν - 1) x hx
    constructor
    · calc min (c₁ / M) (c₂ / M) * (1 + |x|) ^ (-2 * ν - 1)
          ≤ (c₁ / M) * M := mul_le_mul (min_le_left _ _) hr.2 hpow_nn (div_nonneg hc₁.le hM_pos.le)
        _ = c₁ := div_mul_cancel₀ _ hM_pos.ne'
        _ ≤ besselA ν x ^ 2 + besselB ν x ^ 2 := h1.1
    · calc besselA ν x ^ 2 + besselB ν x ^ 2
          ≤ C₁ := h1.2
        _ = (C₁ / m) * m := (div_mul_cancel₀ _ hm_pos.ne').symm
        _ ≤ max (C₁ / m) (C₂ / m) * (1 + |x|) ^ (-2 * ν - 1) :=
            mul_le_mul (le_max_left _ _) hr.1 hm_pos.le (lt_max_of_lt_left (div_pos hC₁ hm_pos)).le
  · have hx1 : 1 ≤ |x| := hx.le
    have h2 := hbd₂ x hx1
    have hr := rpow_one_add_abs_ge_one (-2 * ν - 1) x hx1
    have hxp : 0 ≤ |x| ^ (-2 * ν - 1) := rpow_nonneg (abs_nonneg x) _
    constructor
    · calc min (c₁ / M) (c₂ / M) * (1 + |x|) ^ (-2 * ν - 1)
          ≤ (c₂ / M) * (M * |x| ^ (-2 * ν - 1)) :=
            mul_le_mul (min_le_right _ _) hr.2 hpow_nn (div_nonneg hc₂.le hM_pos.le)
        _ = c₂ * |x| ^ (-2 * ν - 1) := by field_simp [hM_pos.ne']
        _ ≤ besselA ν x ^ 2 + besselB ν x ^ 2 := h2.1
    · calc besselA ν x ^ 2 + besselB ν x ^ 2
          ≤ C₂ * |x| ^ (-2 * ν - 1) := h2.2
        _ = (C₂ / m) * (m * |x| ^ (-2 * ν - 1)) := by field_simp [hm_pos.ne']
        _ ≤ max (C₁ / m) (C₂ / m) * (1 + |x|) ^ (-2 * ν - 1) :=
            mul_le_mul (le_max_right _ _) hr.1 (mul_nonneg hm_pos.le hxp)
              (lt_max_of_lt_left (div_pos hC₁ hm_pos)).le

private lemma sq_bounds_to_abs_bounds {u r c C p : ℝ} (hc : 0 < c) (hC : 0 < C) (hr : 0 < r)
    (hlo : c * r ^ (2 * p) ≤ u ^ 2) (hhi : u ^ 2 ≤ C * r ^ (2 * p)) :
    sqrt c * r ^ p ≤ |u| ∧ |u| ≤ sqrt C * r ^ p := by
  have hsq : (r ^ p) ^ 2 = r ^ (2 * p) := by
    rw [← rpow_natCast (r ^ p) 2, ← rpow_mul hr.le, show p * ((2 : ℕ) : ℝ) = 2 * p by ring]
  have hrp : 0 ≤ r ^ p := rpow_nonneg hr.le _
  rw [← sq_abs u] at hlo hhi
  constructor
  · rw [← sqrt_sq (mul_nonneg (sqrt_nonneg c) hrp), ← sqrt_sq (abs_nonneg u)]
    refine sqrt_le_sqrt ?_
    rw [mul_pow, sq_sqrt hc.le, hsq]
    exact hlo
  · rw [← sqrt_sq (abs_nonneg u), ← sqrt_sq (mul_nonneg (sqrt_nonneg C) hrp)]
    refine sqrt_le_sqrt ?_
    rw [mul_pow, sq_sqrt hC.le, hsq]
    exact hhi

/-- First-derivative bounds at zeros of `PaperLib.Real.besselA ν`: for `-1 < ν`,
`|A_ν'(t)| ≃_ν |t| ^ (-ν - 1 / 2)` for every zero `t` of `A_ν`. -/
theorem exists_abs_deriv_besselA_bounds_of_eq_zero {ν : ℝ} (hν : -1 < ν) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℝ, besselA ν t = 0 →
      c * |t| ^ (-ν - 1 / 2) ≤ |deriv (besselA ν) t| ∧
        |deriv (besselA ν) t| ≤ C * |t| ^ (-ν - 1 / 2) := by
  obtain ⟨c₀, C₀, hc₀, hC₀, hS⟩ := besselA_sq_add_besselB_sq_bounds hν
  set j₁ : ℝ := besselJOrderZero ν 1
  have hj₁ : 0 < j₁ := besselJOrderZero_pos hν le_rfl
  set K₁ : ℝ := min 1 ((1 + j₁⁻¹) ^ (-2 * ν - 1))
  set K₂ : ℝ := max 1 ((1 + j₁⁻¹) ^ (-2 * ν - 1))
  have hK₁ : 0 < K₁ := lt_min zero_lt_one (rpow_pos_of_pos (by positivity) _)
  have hK₂ : 0 < K₂ := lt_max_of_lt_left zero_lt_one
  refine ⟨sqrt (c₀ * K₁), sqrt (C₀ * K₂), sqrt_pos.mpr (mul_pos hc₀ hK₁),
    sqrt_pos.mpr (mul_pos hC₀ hK₂), fun t ht ↦ ?_⟩
  obtain ⟨k, htk⟩ := (besselA_eq_zero_iff hν t).mp ht
  have ht_ge : j₁ ≤ |t| := by
    have hmono := (strictMono_besselJOrderZero hν).monotone (Nat.succ_pos k)
    rcases htk with rfl | rfl
    · rwa [abs_of_pos (besselJOrderZero_pos hν (Nat.succ_pos k))]
    · rwa [abs_neg, abs_of_pos (besselJOrderZero_pos hν (Nat.succ_pos k))]
  have ht_pos : 0 < |t| := hj₁.trans_le ht_ge
  have hratio_lo : 1 ≤ (1 + |t|) / |t| := (one_le_div ht_pos).mpr (by linarith)
  have hratio_hi : (1 + |t|) / |t| ≤ 1 + j₁⁻¹ := by
    rw [add_div, div_self ht_pos.ne', one_div]
    linarith [inv_anti₀ hj₁ ht_ge]
  have hpow_eq : (1 + |t|) ^ (-2 * ν - 1) =
      ((1 + |t|) / |t|) ^ (-2 * ν - 1) * |t| ^ (-2 * ν - 1) := by
    rw [div_rpow (by linarith) ht_pos.le, div_mul_cancel₀ _ (rpow_pos_of_pos ht_pos _).ne']
  have hratio_bounds : K₁ ≤ ((1 + |t|) / |t|) ^ (-2 * ν - 1) ∧
      ((1 + |t|) / |t|) ^ (-2 * ν - 1) ≤ K₂ := by
    rcases le_or_gt 0 (-2 * ν - 1) with hp | hp
    · exact ⟨(min_le_left _ _).trans (one_le_rpow hratio_lo hp),
        (rpow_le_rpow (by positivity) hratio_hi hp).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (rpow_le_rpow_of_nonpos (by positivity) hratio_hi hp.le),
        (rpow_le_one_of_one_le_of_nonpos hratio_lo hp.le).trans (le_max_left _ _)⟩
  have hderiv_sq : deriv (besselA ν) t ^ 2 = besselA ν t ^ 2 + besselB ν t ^ 2 := by
    rw [deriv_besselA, neg_sq, ht, zero_pow two_ne_zero, zero_add]
  have hS_t := hS t
  have ht2_nn : 0 ≤ |t| ^ (-2 * ν - 1) := rpow_nonneg ht_pos.le _
  have hlo : (c₀ * K₁) * |t| ^ (2 * (-ν - 1 / 2)) ≤ deriv (besselA ν) t ^ 2 := by
    rw [show 2 * (-ν - 1 / 2) = -2 * ν - 1 by ring, hderiv_sq]
    calc c₀ * K₁ * |t| ^ (-2 * ν - 1)
        = c₀ * (K₁ * |t| ^ (-2 * ν - 1)) := by ring
      _ ≤ c₀ * (1 + |t|) ^ (-2 * ν - 1) := by
          rw [hpow_eq]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hratio_bounds.1 ht2_nn) hc₀.le
      _ ≤ besselA ν t ^ 2 + besselB ν t ^ 2 := hS_t.1
  have hhi : deriv (besselA ν) t ^ 2 ≤ (C₀ * K₂) * |t| ^ (2 * (-ν - 1 / 2)) := by
    rw [show 2 * (-ν - 1 / 2) = -2 * ν - 1 by ring, hderiv_sq]
    calc besselA ν t ^ 2 + besselB ν t ^ 2
        ≤ C₀ * (1 + |t|) ^ (-2 * ν - 1) := hS_t.2
      _ = C₀ * (((1 + |t|) / |t|) ^ (-2 * ν - 1) * |t| ^ (-2 * ν - 1)) := by rw [hpow_eq]
      _ ≤ C₀ * (K₂ * |t| ^ (-2 * ν - 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hratio_bounds.2 ht2_nn) hC₀.le
      _ = C₀ * K₂ * |t| ^ (-2 * ν - 1) := by ring
  exact sq_bounds_to_abs_bounds (mul_pos hc₀ hK₁) (mul_pos hC₀ hK₂) ht_pos hlo hhi

/-- Second-derivative identity at any zero `t ≠ 0` of `PaperLib.Real.besselA ν`:
`A_ν''(t) = -((2 * ν + 1) / t) * A_ν'(t)`. -/
theorem deriv_deriv_besselA_of_eq_zero {ν t : ℝ} (ht : t ≠ 0) (hz : besselA ν t = 0) :
    deriv (deriv (besselA ν)) t = -((2 * ν + 1) / t) * deriv (besselA ν) t := by
  have hode := besselA_ode ν t
  rw [hz, mul_zero] at hode
  field_simp [ht]
  linear_combination hode

/-- Second-derivative upper bound at zeros of `PaperLib.Real.besselA ν` for all `-1 < ν`:
`|A_ν''(t)| ≤ C * |t| ^ (-ν - 3 / 2)` whenever `besselA ν t = 0`. -/
theorem exists_abs_deriv_deriv_besselA_le_of_eq_zero {ν : ℝ} (hν : -1 < ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, besselA ν t = 0 →
      |deriv (deriv (besselA ν)) t| ≤ C * |t| ^ (-ν - 3 / 2) := by
  obtain ⟨_, C₁, _, hC₁, hbd⟩ := exists_abs_deriv_besselA_bounds_of_eq_zero hν
  refine ⟨(|2 * ν + 1| + 1) * C₁, by positivity, fun t ht ↦ ?_⟩
  have ht0 : t ≠ 0 := by
    rintro rfl
    have h0 := besselA_zero hν
    linarith
  have h1 := (hbd t ht).2
  have hpow : |t|⁻¹ * |t| ^ (-ν - 1 / 2) = |t| ^ (-ν - 3 / 2) := by
    rw [← rpow_neg_one |t|, ← rpow_add (abs_pos.mpr ht0)]; congr 1; ring
  rw [deriv_deriv_besselA_of_eq_zero ht0 ht, abs_mul, abs_neg, abs_div, div_eq_mul_inv]
  calc |2 * ν + 1| * |t|⁻¹ * |deriv (besselA ν) t|
      ≤ |2 * ν + 1| * |t|⁻¹ * (C₁ * |t| ^ (-ν - 1 / 2)) := by gcongr
    _ = |2 * ν + 1| * C₁ * (|t|⁻¹ * |t| ^ (-ν - 1 / 2)) := by ring
    _ = |2 * ν + 1| * C₁ * |t| ^ (-ν - 3 / 2) := by rw [hpow]
    _ ≤ (|2 * ν + 1| + 1) * C₁ * |t| ^ (-ν - 3 / 2) := by
        have hnn : 0 ≤ C₁ * |t| ^ (-ν - 3 / 2) := mul_nonneg hC₁.le (rpow_nonneg (abs_nonneg t) _)
        linarith

/-- Two-sided second-derivative bounds at zeros of `PaperLib.Real.besselA ν` for `-1 < ν` with
`ν ≠ -1 / 2`: `|A_ν''(t)| ≃_ν |t| ^ (-ν - 3 / 2)` whenever `besselA ν t = 0`. -/
theorem exists_abs_deriv_deriv_besselA_bounds_of_eq_zero {ν : ℝ} (hν : -1 < ν)
    (hν_ne : ν ≠ -1 / 2) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℝ, besselA ν t = 0 →
      c * |t| ^ (-ν - 3 / 2) ≤ |deriv (deriv (besselA ν)) t| ∧
        |deriv (deriv (besselA ν)) t| ≤ C * |t| ^ (-ν - 3 / 2) := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hbd⟩ := exists_abs_deriv_besselA_bounds_of_eq_zero hν
  have h2ν_pos : 0 < |2 * ν + 1| := abs_pos.mpr (by intro h; apply hν_ne; linarith)
  refine ⟨|2 * ν + 1| * c₁, |2 * ν + 1| * C₁, mul_pos h2ν_pos hc₁, mul_pos h2ν_pos hC₁,
    fun t ht ↦ ?_⟩
  have ht0 : t ≠ 0 := by
    rintro rfl
    have h0 := besselA_zero hν
    linarith
  have h1 := hbd t ht
  have hpow : |t|⁻¹ * |t| ^ (-ν - 1 / 2) = |t| ^ (-ν - 3 / 2) := by
    rw [← rpow_neg_one |t|, ← rpow_add (abs_pos.mpr ht0)]; congr 1; ring
  rw [deriv_deriv_besselA_of_eq_zero ht0 ht, abs_mul, abs_neg, abs_div, div_eq_mul_inv]
  constructor
  · calc |2 * ν + 1| * c₁ * |t| ^ (-ν - 3 / 2)
        = |2 * ν + 1| * |t|⁻¹ * (c₁ * |t| ^ (-ν - 1 / 2)) := by rw [← hpow]; ring
      _ ≤ |2 * ν + 1| * |t|⁻¹ * |deriv (besselA ν) t| := by gcongr; exact h1.1
  · calc |2 * ν + 1| * |t|⁻¹ * |deriv (besselA ν) t|
        ≤ |2 * ν + 1| * |t|⁻¹ * (C₁ * |t| ^ (-ν - 1 / 2)) := by gcongr; exact h1.2
      _ = |2 * ν + 1| * C₁ * |t| ^ (-ν - 3 / 2) := by rw [← hpow]; ring

/-- Sharpness witness at `ν = -1 / 2`: `A_{-1/2}''(t) = 0` at every zero `t` of `A_{-1/2}`. -/
theorem deriv_deriv_besselA_neg_one_half_eq_zero {t : ℝ} (hz : besselA (-1 / 2) t = 0) :
    deriv (deriv (besselA (-1 / 2))) t = 0 := by
  have ht0 : t ≠ 0 := by
    rintro rfl
    have h0 := besselA_zero (ν := -1 / 2) (by norm_num)
    linarith
  rw [deriv_deriv_besselA_of_eq_zero ht0 hz]
  norm_num

/-- First-derivative bounds at nonzero zeros of `PaperLib.Real.besselB ν`: for `-1 < ν`,
`|B_ν'(u)| ≃_ν |u| ^ (-ν - 1 / 2)` for every zero `u ≠ 0` of `B_ν`. -/
theorem exists_abs_deriv_besselB_bounds_of_eq_zero {ν : ℝ} (hν : -1 < ν) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ u : ℝ, u ≠ 0 → besselB ν u = 0 →
      c * |u| ^ (-ν - 1 / 2) ≤ |deriv (besselB ν) u| ∧
        |deriv (besselB ν) u| ≤ C * |u| ^ (-ν - 1 / 2) := by
  obtain ⟨c₀, C₀, hc₀, hC₀, hS⟩ := besselA_sq_add_besselB_sq_bounds_of_one_le_abs hν
  refine ⟨sqrt c₀, sqrt C₀, sqrt_pos.mpr hc₀, sqrt_pos.mpr hC₀, fun u hu hbu ↦ ?_⟩
  obtain ⟨k, huk⟩ := ((besselB_eq_zero_iff hν u).mp hbu).resolve_left hu
  have hu_gt2 : 2 < |u| := by
    have h1 := two_mul_sqrt_lt_besselJOrderZero_one (by linarith : -1 < ν + 1)
    have h2 : 1 < √(ν + 1 + 1) := by
      calc (1 : ℝ) = √1 := sqrt_one.symm
        _ < √(ν + 1 + 1) := sqrt_lt_sqrt zero_le_one (by linarith)
    have hmono := (strictMono_besselJOrderZero (by linarith : -1 < ν + 1)).monotone
      (Nat.succ_pos k)
    have hu_eq : |u| = besselJOrderZero (ν + 1) (k + 1) := by
      rcases huk with rfl | rfl
      · exact abs_of_pos (besselJOrderZero_pos (by linarith) (Nat.succ_pos k))
      · rw [abs_neg]
        exact abs_of_pos (besselJOrderZero_pos (by linarith) (Nat.succ_pos k))
    linarith
  have hu1 : 1 ≤ |u| := by linarith
  have hu_pos : 0 < |u| := by linarith
  have hderiv_eq : deriv (besselB ν) u = besselA ν u := by
    have hm := mul_deriv_besselB ν u
    rw [hbu, mul_zero, sub_zero] at hm
    exact mul_left_cancel₀ hu hm
  have hderiv_sq : deriv (besselB ν) u ^ 2 = besselA ν u ^ 2 + besselB ν u ^ 2 := by
    rw [hderiv_eq, hbu, zero_pow two_ne_zero, add_zero]
  have hS_u := hS u hu1
  rw [← hderiv_sq, show -2 * ν - 1 = 2 * (-ν - 1 / 2) by ring] at hS_u
  exact sq_bounds_to_abs_bounds hc₀ hC₀ hu_pos hS_u.1 hS_u.2

/-- Second-derivative identity at any nonzero zero `u ≠ 0` of `PaperLib.Real.besselB ν`:
`B_ν''(u) = -((2 * ν + 1) / u) * B_ν'(u)`. -/
theorem deriv_deriv_besselB_of_eq_zero {ν u : ℝ} (hu : u ≠ 0) (hz : besselB ν u = 0) :
    deriv (deriv (besselB ν)) u = -((2 * ν + 1) / u) * deriv (besselB ν) u := by
  have hode := besselB_ode ν u
  rw [hz, mul_zero, add_zero] at hode
  have hmul : u ^ 2 * deriv (deriv (besselB ν)) u =
      u ^ 2 * (-((2 * ν + 1) / u) * deriv (besselB ν) u) := by
    calc u ^ 2 * deriv (deriv (besselB ν)) u
        = -((2 * ν + 1) * u * deriv (besselB ν) u) := by linear_combination hode
      _ = u ^ 2 * (-((2 * ν + 1) / u) * deriv (besselB ν) u) := by
          field_simp [hu]
  exact mul_left_cancel₀ (pow_ne_zero 2 hu) hmul

/-- Second-derivative upper bound at nonzero zeros of `PaperLib.Real.besselB ν` for all `-1 < ν`:
`|B_ν''(u)| ≤ C * |u| ^ (-ν - 3 / 2)` whenever `u ≠ 0` and `besselB ν u = 0`. -/
theorem exists_abs_deriv_deriv_besselB_le_of_eq_zero {ν : ℝ} (hν : -1 < ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, u ≠ 0 → besselB ν u = 0 →
      |deriv (deriv (besselB ν)) u| ≤ C * |u| ^ (-ν - 3 / 2) := by
  obtain ⟨_, C₁, _, hC₁, hbd⟩ := exists_abs_deriv_besselB_bounds_of_eq_zero hν
  refine ⟨(|2 * ν + 1| + 1) * C₁, by positivity, fun u hu hbu ↦ ?_⟩
  have h1 := (hbd u hu hbu).2
  have hpow : |u|⁻¹ * |u| ^ (-ν - 1 / 2) = |u| ^ (-ν - 3 / 2) := by
    rw [← rpow_neg_one |u|, ← rpow_add (abs_pos.mpr hu)]; congr 1; ring
  rw [deriv_deriv_besselB_of_eq_zero hu hbu, abs_mul, abs_neg, abs_div, div_eq_mul_inv]
  calc |2 * ν + 1| * |u|⁻¹ * |deriv (besselB ν) u|
      ≤ |2 * ν + 1| * |u|⁻¹ * (C₁ * |u| ^ (-ν - 1 / 2)) := by gcongr
    _ = |2 * ν + 1| * C₁ * |u| ^ (-ν - 3 / 2) := by rw [← hpow]; ring
    _ ≤ (|2 * ν + 1| + 1) * C₁ * |u| ^ (-ν - 3 / 2) := by
        have hnn : 0 ≤ C₁ * |u| ^ (-ν - 3 / 2) := mul_nonneg hC₁.le (rpow_nonneg (abs_nonneg u) _)
        linarith

/-- Two-sided second-derivative bounds at nonzero zeros of `PaperLib.Real.besselB ν` for `-1 < ν`
with `ν ≠ -1 / 2`: `|B_ν''(u)| ≃_ν |u| ^ (-ν - 3 / 2)` whenever `u ≠ 0` and `besselB ν u = 0`. -/
theorem exists_abs_deriv_deriv_besselB_bounds_of_eq_zero {ν : ℝ} (hν : -1 < ν)
    (hν_ne : ν ≠ -1 / 2) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ u : ℝ, u ≠ 0 → besselB ν u = 0 →
      c * |u| ^ (-ν - 3 / 2) ≤ |deriv (deriv (besselB ν)) u| ∧
        |deriv (deriv (besselB ν)) u| ≤ C * |u| ^ (-ν - 3 / 2) := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hbd⟩ := exists_abs_deriv_besselB_bounds_of_eq_zero hν
  have h2ν_pos : 0 < |2 * ν + 1| := abs_pos.mpr (by intro h; apply hν_ne; linarith)
  refine ⟨|2 * ν + 1| * c₁, |2 * ν + 1| * C₁, mul_pos h2ν_pos hc₁, mul_pos h2ν_pos hC₁,
    fun u hu hbu ↦ ?_⟩
  have h1 := hbd u hu hbu
  have hpow : |u|⁻¹ * |u| ^ (-ν - 1 / 2) = |u| ^ (-ν - 3 / 2) := by
    rw [← rpow_neg_one |u|, ← rpow_add (abs_pos.mpr hu)]; congr 1; ring
  rw [deriv_deriv_besselB_of_eq_zero hu hbu, abs_mul, abs_neg, abs_div, div_eq_mul_inv]
  constructor
  · calc |2 * ν + 1| * c₁ * |u| ^ (-ν - 3 / 2)
        = |2 * ν + 1| * |u|⁻¹ * (c₁ * |u| ^ (-ν - 1 / 2)) := by rw [← hpow]; ring
      _ ≤ |2 * ν + 1| * |u|⁻¹ * |deriv (besselB ν) u| := by gcongr; exact h1.1
  · calc |2 * ν + 1| * |u|⁻¹ * |deriv (besselB ν) u|
        ≤ |2 * ν + 1| * |u|⁻¹ * (C₁ * |u| ^ (-ν - 1 / 2)) := by gcongr; exact h1.2
      _ = |2 * ν + 1| * C₁ * |u| ^ (-ν - 3 / 2) := by rw [← hpow]; ring

/-- Sharpness witness at `ν = -1 / 2`: `B_{-1/2}''(u) = 0` at every zero `u` of `B_{-1/2}`. -/
theorem deriv_deriv_besselB_neg_one_half_eq_zero {u : ℝ} (hz : besselB (-1 / 2) u = 0) :
    deriv (deriv (besselB (-1 / 2))) u = 0 := by
  rcases eq_or_ne u 0 with rfl | hu
  · have hfun : besselB (-1 / 2) = sin := funext besselB_neg_one_half
    have hd1 : deriv (besselB (-1 / 2)) = cos := by
      ext y; rw [hfun, (hasDerivAt_sin y).deriv]
    rw [hd1, (hasDerivAt_cos 0).deriv, sin_zero, neg_zero]
  · rw [deriv_deriv_besselB_of_eq_zero hu hz]
    norm_num

/-! ### 3. Consecutive zero spacing and linear growth for all `ν > -1` -/

private lemma exists_abs_cos_hankelPhase_le_of_besselJ_zero (ν : ℝ) :
    ∃ K ≥ 0, ∀ r : ℝ, 1 ≤ r → besselJ ν r = 0 → |cos (hankelPhase ν r)| ≤ K * r⁻¹ := by
  obtain ⟨C, hC, hbd⟩ := exists_abs_besselJ_sub_leading_cos_le ν
  refine ⟨sqrt (π / 2) * C, by positivity, fun r hr hzr ↦ ?_⟩
  have hr0 : 0 < r := by linarith
  have h1 := hbd r hr
  rw [hzr, zero_sub, abs_neg, abs_mul, abs_of_nonneg (sqrt_nonneg _)] at h1
  have hsqrt_inv : (sqrt (2 / (π * r)))⁻¹ = sqrt (π / 2) * r ^ (1 / 2 : ℝ) := by
    rw [← sqrt_inv, inv_div, show (π * r) / 2 = (π / 2) * r by ring, sqrt_mul (by positivity),
      sqrt_eq_rpow r]
  have hpow : r ^ (1 / 2 : ℝ) * r ^ (-(3 / 2 : ℝ)) = r⁻¹ := by
    rw [← rpow_add hr0, show (1 / 2 : ℝ) + -(3 / 2 : ℝ) = -1 by norm_num, rpow_neg_one]
  calc |cos (hankelPhase ν r)|
      = (sqrt (2 / (π * r)))⁻¹ * (sqrt (2 / (π * r)) * |cos (hankelPhase ν r)|) := by
        rw [← mul_assoc, inv_mul_cancel₀ (sqrt_pos.mpr (by positivity)).ne', one_mul]
    _ ≤ (sqrt (2 / (π * r)))⁻¹ * (C * r ^ (-(3 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (sqrt_nonneg _))
    _ = sqrt (π / 2) * C * (r ^ (1 / 2 : ℝ) * r ^ (-(3 / 2 : ℝ))) := by rw [hsqrt_inv]; ring
    _ = sqrt (π / 2) * C * r⁻¹ := by rw [hpow]

/-- **Consecutive zero spacing** for `Real.besselJOrderZero`: for every `-1 < ν`, there exist
`0 < c ≤ C` such that `c ≤ j_{ν, k + 1} - j_{ν, k} ≤ C` for all `k ≥ 1`. -/
theorem besselJOrderZero_succ_sub_bounds {ν : ℝ} (hν : -1 < ν) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
      c ≤ besselJOrderZero ν (k + 1) - besselJOrderZero ν k ∧
        besselJOrderZero ν (k + 1) - besselJOrderZero ν k ≤ C := by
  set C : ℝ := |ν| * √2 + 1 + √2 * π
  have hC : 0 < C := by positivity
  have hup : ∀ k : ℕ, besselJOrderZero ν (k + 1) - besselJOrderZero ν k ≤ C := fun k ↦ by
    set a : ℝ := max (besselJOrderZero ν k) (|ν| * √2) + 1
    have ha : 0 < a := by
      linarith [le_max_right (besselJOrderZero ν k) (|ν| * √2),
        mul_nonneg (abs_nonneg ν) (sqrt_nonneg 2)]
    have hνa : |ν| * √2 ≤ a := by linarith [le_max_right (besselJOrderZero ν k) (|ν| * √2)]
    obtain ⟨r, hr, hzr⟩ := exists_besselJ_order_zero_mem_Icc ν ha hνa
    have hk_lt_r : besselJOrderZero ν k < r := by
      linarith [le_max_left (besselJOrderZero ν k) (|ν| * √2), hr.1]
    have hsucc_le : besselJOrderZero ν (k + 1) ≤ r := by
      rw [besselJOrderZero_succ]
      exact csInf_le ⟨besselJOrderZero ν k, fun _ hy ↦ hy.1.le⟩ ⟨hk_lt_r, hzr⟩
    have hk_nn : 0 ≤ besselJOrderZero ν k := besselJOrderZero_nonneg hν k
    have ha_sub : a - besselJOrderZero ν k ≤ |ν| * √2 + 1 := by
      dsimp [a]
      rcases le_total (besselJOrderZero ν k) (|ν| * √2) with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith [mul_nonneg (abs_nonneg ν) (sqrt_nonneg 2)]
    linarith [hr.2]
  obtain ⟨K₀, _, hcos_bd⟩ := exists_abs_cos_hankelPhase_le_of_besselJ_zero ν
  obtain ⟨K₁, hK₁, hsin_bd⟩ := exists_abs_cos_hankelPhase_le_of_besselJ_zero (ν + 1)
  set R₀ : ℝ := max 1 (2 * (K₀ + K₁) + 1)
  obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp (tendsto_besselJOrderZero_atTop hν)) R₀
  have hlow_tail : ∀ k : ℕ, max N 1 ≤ k →
      (1 / 2 : ℝ) ≤ besselJOrderZero ν (k + 1) - besselJOrderZero ν k := fun k hk ↦ by
    have hk1 : 1 ≤ k := (le_max_right N 1).trans hk
    set a := besselJOrderZero ν k
    set c := besselJOrderZero (ν + 1) k
    set b := besselJOrderZero ν (k + 1)
    have ha_ge : R₀ ≤ a := hN k ((le_max_left N 1).trans hk)
    have ha1 : 1 ≤ a := (le_max_left _ _).trans ha_ge
    have ha0 : 0 < a := by linarith
    have hint := besselJOrderZero_lt_add_one_lt_succ hν hk1
    have hc1 : 1 ≤ c := ha1.trans hint.1.le
    have hcos_a : |cos (hankelPhase ν a)| ≤ K₀ * a⁻¹ :=
      hcos_bd a ha1 (besselJ_besselJOrderZero hν hk1)
    have hsin_c : |sin (hankelPhase ν c)| ≤ K₁ * a⁻¹ := by
      have h1 := hsin_bd c hc1 (besselJ_besselJOrderZero (by linarith) hk1)
      have hph : hankelPhase (ν + 1) c = hankelPhase ν c - π / 2 := by
        rw [hankelPhase_def, hankelPhase_def]; ring
      rw [hph, cos_sub_pi_div_two] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (inv_anti₀ ha0 hint.1.le) hK₁)
    have hsum_ge : 1 ≤ |cos (hankelPhase ν a)| + |sin (hankelPhase ν a)| := by
      have hc2 : cos (hankelPhase ν a) ^ 2 ≤ |cos (hankelPhase ν a)| := by
        rw [← sq_abs, sq]
        exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)
      have hs2 : sin (hankelPhase ν a) ^ 2 ≤ |sin (hankelPhase ν a)| := by
        rw [← sq_abs, sq]
        exact mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)
      linarith [cos_sq_add_sin_sq (hankelPhase ν a)]
    have hsin_a : 1 - K₀ * a⁻¹ ≤ |sin (hankelPhase ν a)| := by linarith
    have hlip : |sin (hankelPhase ν c)| - |sin (hankelPhase ν a)| ≥ -(c - a) := by
      have hsub := abs_sub_abs_le_abs_sub (sin (hankelPhase ν a)) (sin (hankelPhase ν c))
      have hsin_lip := abs_sin_sub_sin_le (hankelPhase ν a) (hankelPhase ν c)
      have hph : |hankelPhase ν a - hankelPhase ν c| = c - a := by
        rw [hankelPhase_def, hankelPhase_def,
          show (a - ν * π / 2 - π / 4) - (c - ν * π / 2 - π / 4) = -(c - a) by ring,
          abs_neg, abs_of_pos (sub_pos.mpr hint.1)]
      linarith
    have hK_a : (K₀ + K₁) * a⁻¹ ≤ 1 / 2 := by
      have h2K : 2 * (K₀ + K₁) ≤ a := by linarith [le_max_right 1 (2 * (K₀ + K₁) + 1), ha_ge]
      rw [← div_eq_mul_inv, div_le_div_iff₀ ha0 zero_lt_two]
      linarith
    have hca : 1 / 2 ≤ c - a := by linarith [hsin_a, hlip, hK_a, hsin_c]
    linarith [hca, hint.2]
  by_cases hM : max N 1 ≤ 1
  · refine ⟨1 / 2, C, by norm_num, hC, fun k hk ↦ ⟨hlow_tail k (hM.trans hk), hup k⟩⟩
  · push Not at hM
    set s : Finset ℕ := Finset.Ico 1 (max N 1)
    have hs_ne : s.Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hM⟩⟩
    set m₀ : ℝ := s.inf' hs_ne fun k ↦ besselJOrderZero ν (k + 1) - besselJOrderZero ν k
    have hm₀ : 0 < m₀ := (Finset.lt_inf'_iff hs_ne).mpr fun k _ ↦
      sub_pos.mpr (strictMono_besselJOrderZero hν (Nat.lt_succ_self k))
    refine ⟨min (1 / 2) m₀, C, lt_min (by norm_num) hm₀, hC, fun k hk ↦ ⟨?_, hup k⟩⟩
    by_cases hkl : max N 1 ≤ k
    · exact (min_le_left _ _).trans (hlow_tail k hkl)
    · push Not at hkl
      exact (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_Ico.mpr ⟨hk, hkl⟩))

/-- **Two-sided linear growth** of positive Bessel zeros `j_{ν, k}` for all `-1 < ν`:
there exist `0 < c ≤ C` such that `c * k ≤ besselJOrderZero ν k ≤ C * k` for all `k : ℕ`. -/
theorem besselJOrderZero_linear_bounds {ν : ℝ} (hν : -1 < ν) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ k : ℕ,
      c * (k : ℝ) ≤ besselJOrderZero ν k ∧ besselJOrderZero ν k ≤ C * (k : ℝ) := by
  obtain ⟨c₀, C₀, hc₀, _, hgap⟩ := besselJOrderZero_succ_sub_bounds hν
  set j₁ : ℝ := besselJOrderZero ν 1
  have hj₁ : 0 < j₁ := besselJOrderZero_pos hν le_rfl
  refine ⟨min j₁ c₀, max j₁ C₀, lt_min hj₁ hc₀, lt_max_of_lt_left hj₁, fun k ↦ ?_⟩
  cases k with
  | zero => simp
  | succ m =>
    have hind : j₁ + (m : ℝ) * c₀ ≤ besselJOrderZero ν (m + 1) ∧
        besselJOrderZero ν (m + 1) ≤ j₁ + (m : ℝ) * C₀ := by
      induction m with
      | zero => simp [j₁]
      | succ m ih =>
        have hg := hgap (m + 1) (Nat.succ_pos m)
        push_cast
        constructor <;> linarith
    have hc1 : min j₁ c₀ ≤ j₁ := min_le_left _ _
    have hc2 : min j₁ c₀ ≤ c₀ := min_le_right _ _
    have hC1 : j₁ ≤ max j₁ C₀ := le_max_left _ _
    have hC2 : C₀ ≤ max j₁ C₀ := le_max_right _ _
    push_cast
    have hm : 0 ≤ (m : ℝ) := m.cast_nonneg
    constructor
    · nlinarith [hind.1, hm]
    · nlinarith [hind.2, hm]

/-- Finite-count lemma for Bessel zeros: `{k : ℕ | j_{ν, k + 1} ≤ R}` is finite for all
`-1 < ν` and `R : ℝ`. -/
theorem finite_besselJOrderZero_succ_le {ν : ℝ} (hν : -1 < ν) (R : ℝ) :
    {k : ℕ | besselJOrderZero ν (k + 1) ≤ R}.Finite := by
  obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp (tendsto_besselJOrderZero_atTop hν)) (R + 1)
  refine (Finset.range N).finite_toSet.subset fun k hk ↦ Finset.mem_coe.mpr ?_
  rw [Finset.mem_range]
  by_contra! hNk
  have h1 := hN (k + 1) (by omega)
  have h2 : besselJOrderZero ν (k + 1) ≤ R := hk
  linarith

/-- Linear count lower bound for Bessel zeros: for `-1 < ν`, there exists `c > 0` such that
`c * R ≤ Nat.card {k : ℕ | j_{ν, k + 1} ≤ R}` for all `R ≥ j_{ν, 1}`. -/
theorem exists_linear_le_natCard_besselJOrderZero_le {ν : ℝ} (hν : -1 < ν) :
    ∃ c : ℝ, 0 < c ∧ ∀ R : ℝ, besselJOrderZero ν 1 ≤ R →
      c * R ≤ (Nat.card {k : ℕ | besselJOrderZero ν (k + 1) ≤ R} : ℝ) := by
  obtain ⟨_, C, _, hC, hlin⟩ := besselJOrderZero_linear_bounds hν
  refine ⟨(2 * C)⁻¹, by positivity, fun R hR ↦ ?_⟩
  have hfin := finite_besselJOrderZero_succ_le hν R
  have hcard_pos : (1 : ℝ) ≤ (Nat.card {k : ℕ | besselJOrderZero ν (k + 1) ≤ R} : ℝ) := by
    have h0 : 0 ∈ {k : ℕ | besselJOrderZero ν (k + 1) ≤ R} := hR
    have hpos : 0 < Nat.card {k : ℕ | besselJOrderZero ν (k + 1) ≤ R} :=
      Nat.card_pos_iff.mpr ⟨⟨0, h0⟩, hfin.to_subtype⟩
    exact_mod_cast hpos
  by_cases hRC : R < 2 * C
  · have h1 : (2 * C)⁻¹ * R < 1 := by
      rw [inv_mul_eq_div, div_lt_one (by positivity)]; exact hRC
    exact h1.le.trans hcard_pos
  · push Not at hRC
    set m : ℕ := Nat.floor (R / C)
    have hsub : (Finset.range m : Set ℕ) ⊆ {k : ℕ | besselJOrderZero ν (k + 1) ≤ R} := by
      intro k hk
      rw [Finset.mem_coe, Finset.mem_range] at hk
      have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk
      have hm_le : (m : ℝ) ≤ R / C :=
        Nat.floor_le (div_nonneg (by linarith [besselJOrderZero_pos hν le_rfl]) hC.le)
      have hjk := (hlin (k + 1)).2
      calc besselJOrderZero ν (k + 1) ≤ C * ((k + 1 : ℕ) : ℝ) := hjk
        _ ≤ C * (m : ℝ) := mul_le_mul_of_nonneg_left hk1 hC.le
        _ ≤ C * (R / C) := mul_le_mul_of_nonneg_left hm_le hC.le
        _ = R := mul_div_cancel₀ R hC.ne'
    have hcard_ge : (m : ℝ) ≤ (Nat.card {k : ℕ | besselJOrderZero ν (k + 1) ≤ R} : ℝ) := by
      have := hfin.to_subtype
      have hle : Nat.card (Finset.range m) ≤
          Nat.card {k : ℕ | besselJOrderZero ν (k + 1) ≤ R} :=
        Nat.card_le_card_of_injective
          (fun k ↦ ⟨k.1, hsub (Finset.mem_coe.mpr k.2)⟩)
          (fun _ _ h ↦ Subtype.ext
            (congrArg (fun x : {k : ℕ | besselJOrderZero ν (k + 1) ≤ R} ↦ (x : ℕ)) h))
      rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_range] at hle
      exact_mod_cast hle
    have hm_gt : R / C - 1 < (m : ℝ) := Nat.sub_one_lt_floor (R / C)
    have hhalf : (2 * C)⁻¹ * R ≤ R / C - 1 := by
      rw [inv_mul_eq_div]
      have h1 : 1 ≤ R / (2 * C) := (one_le_div (by positivity)).mpr hRC
      have h2 : R / C - R / (2 * C) = R / (2 * C) := by field_simp [hC.ne']; ring
      linarith
    linarith

end PaperLib.Real

/-! ### 4. Vertical and sectorial lower bounds from the Hadamard product -/

namespace PaperLib.Complex

open _root_.Complex

private lemma norm_one_sub_sq_div_sq_ge_one {x y r : ℝ} (hxy : |x| ≤ |y|) :
    1 ≤ ‖1 - ((x : ℂ) + I * (y : ℂ)) ^ 2 / (r : ℂ) ^ 2‖ := by
  have hxy_sq : x ^ 2 ≤ y ^ 2 := sq_le_sq.mpr hxy
  have hsq : ((x : ℂ) + I * (y : ℂ)) ^ 2 =
      ((x ^ 2 - y ^ 2 : ℝ) : ℂ) + I * ((2 * x * y : ℝ) : ℂ) := by
    rw [add_sq, mul_pow, I_sq]; push_cast; ring
  have hre : (1 - ((x : ℂ) + I * (y : ℂ)) ^ 2 / (r : ℂ) ^ 2).re =
      1 + (y ^ 2 - x ^ 2) / r ^ 2 := by
    rw [hsq, sub_re, one_re, add_div, add_re,
      show ((x ^ 2 - y ^ 2 : ℝ) : ℂ) / (r : ℂ) ^ 2 =
        (((x ^ 2 - y ^ 2) / r ^ 2 : ℝ) : ℂ) by push_cast; ring, ofReal_re,
      show I * ((2 * x * y : ℝ) : ℂ) / (r : ℂ) ^ 2 =
        (((2 * x * y) / r ^ 2 : ℝ) : ℂ) * I by push_cast; ring, mul_I_re, ofReal_im,
      neg_zero, add_zero]
    ring
  have hge : 1 ≤ (1 - ((x : ℂ) + I * (y : ℂ)) ^ 2 / (r : ℂ) ^ 2).re := by
    rw [hre]
    exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hxy_sq) (sq_nonneg r))
  exact hge.trans (re_le_norm _)

private lemma normSq_one_sub_add_mul_I_sq {u y r : ℝ} (hr : 0 < r) :
    r ^ 4 * ‖1 - ((u : ℂ) + I * (y : ℂ)) ^ 2 / (r : ℂ) ^ 2‖ ^ 2 =
      (r ^ 2 - u ^ 2) ^ 2 + 2 * (r ^ 2 + u ^ 2) * y ^ 2 + y ^ 4 := by
  have hr4 : r ^ 4 ≠ 0 := pow_ne_zero 4 hr.ne'
  have hsq : ((u : ℂ) + I * (y : ℂ)) ^ 2 =
      ((u ^ 2 - y ^ 2 : ℝ) : ℂ) + I * ((2 * u * y : ℝ) : ℂ) := by
    rw [add_sq, mul_pow, I_sq]; push_cast; ring
  have heq : 1 - ((u : ℂ) + I * (y : ℂ)) ^ 2 / (r : ℂ) ^ 2 =
      (((r ^ 2 - u ^ 2 + y ^ 2) / r ^ 2 : ℝ) : ℂ) +
        (((-(2 * u * y)) / r ^ 2 : ℝ) : ℂ) * I := by
    rw [hsq]
    push_cast
    field_simp [hr.ne']
    ring
  rw [heq, Complex.sq_norm, Complex.normSq_add_mul_I]
  field_simp [hr.ne', hr4]
  ring

private lemma norm_one_sub_add_mul_I_sq_ge {u y r : ℝ} (hr : 0 < r) :
    ‖1 - (u : ℂ) ^ 2 / (r : ℂ) ^ 2‖ ≤ ‖1 - ((u : ℂ) + I * (y : ℂ)) ^ 2 / (r : ℂ) ^ 2‖ := by
  have hr4 : 0 < r ^ 4 := pow_pos hr 4
  have h0 := normSq_one_sub_add_mul_I_sq (u := u) (y := 0) hr
  simp only [ofReal_zero, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow] at h0
  have hy := normSq_one_sub_add_mul_I_sq (u := u) (y := y) hr
  have hsq : ‖1 - (u : ℂ) ^ 2 / (r : ℂ) ^ 2‖ ^ 2 ≤
      ‖1 - ((u : ℂ) + I * (y : ℂ)) ^ 2 / (r : ℂ) ^ 2‖ ^ 2 := by
    refine le_of_mul_le_mul_left ?_ hr4
    rw [h0, hy]
    nlinarith [sq_nonneg r, sq_nonneg u, sq_nonneg y, sq_nonneg (y ^ 2)]
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq

private lemma norm_one_sub_add_mul_I_sq_ge_nineteen_sixteenth {u y r : ℝ} (hr : 0 < r)
    (hr_le : r ≤ |u| / 4) (hy : |u| / 2 ≤ |y|) :
    (19 / 16 : ℝ) * ‖1 - (u : ℂ) ^ 2 / (r : ℂ) ^ 2‖ ≤
      ‖1 - ((u : ℂ) + I * (y : ℂ)) ^ 2 / (r : ℂ) ^ 2‖ := by
  have hr4 : 0 < r ^ 4 := pow_pos hr 4
  have h0 := normSq_one_sub_add_mul_I_sq (u := u) (y := 0) hr
  simp only [ofReal_zero, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow] at h0
  have hy_eq := normSq_one_sub_add_mul_I_sq (u := u) (y := y) hr
  have hru : 16 * r ^ 2 ≤ u ^ 2 := by
    have h1 := pow_le_pow_left₀ hr.le hr_le 2
    rw [div_pow, sq_abs] at h1
    linarith
  have hyu : u ^ 2 ≤ 4 * y ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ |u| / 2) hy 2
    rw [div_pow, sq_abs, sq_abs] at h1
    linarith
  have hdiff_sq : (r ^ 2 - u ^ 2) ^ 2 ≤ u ^ 4 := by
    have hr2_nn : 0 ≤ r ^ 2 := sq_nonneg r
    have hlt : r ^ 2 ≤ u ^ 2 := by linarith
    have hsub1 : -(u ^ 2) ≤ r ^ 2 - u ^ 2 := by linarith [hr2_nn]
    have hsub2 : r ^ 2 - u ^ 2 ≤ u ^ 2 := by linarith [hlt, hr2_nn]
    have h := sq_le_sq' hsub1 hsub2
    linarith [show (u ^ 2) ^ 2 = u ^ 4 by ring]
  have hy_lower : (9 / 16 : ℝ) * u ^ 4 ≤ 2 * (r ^ 2 + u ^ 2) * y ^ 2 + y ^ 4 := by
    have hy2 : u ^ 2 / 4 ≤ y ^ 2 := by linarith
    have h1 : (1 / 2 : ℝ) * u ^ 4 ≤ 2 * (r ^ 2 + u ^ 2) * y ^ 2 := by
      have hr2_nn : 0 ≤ r ^ 2 := sq_nonneg r
      have hmul : 2 * u ^ 2 * (u ^ 2 / 4) ≤ 2 * (r ^ 2 + u ^ 2) * y ^ 2 :=
        mul_le_mul (by linarith [hr2_nn]) hy2 (by positivity) (by positivity)
      linarith [show 2 * u ^ 2 * (u ^ 2 / 4) = (1 / 2 : ℝ) * u ^ 4 by ring]
    have h2 : (1 / 16 : ℝ) * u ^ 4 ≤ y ^ 4 := by
      have hp := pow_le_pow_left₀ (by positivity) hy2 2
      linarith [show (u ^ 2 / 4) ^ 2 = (1 / 16 : ℝ) * u ^ 4 by ring,
        show (y ^ 2) ^ 2 = y ^ 4 by ring]
    linarith
  have hsq : ((19 / 16 : ℝ) * ‖1 - (u : ℂ) ^ 2 / (r : ℂ) ^ 2‖) ^ 2 ≤
      ‖1 - ((u : ℂ) + I * (y : ℂ)) ^ 2 / (r : ℂ) ^ 2‖ ^ 2 := by
    refine le_of_mul_le_mul_left ?_ hr4
    rw [mul_pow, mul_left_comm, h0, hy_eq]
    calc (19 / 16 : ℝ) ^ 2 * (r ^ 2 - u ^ 2) ^ 2
        = (r ^ 2 - u ^ 2) ^ 2 + (105 / 256 : ℝ) * (r ^ 2 - u ^ 2) ^ 2 := by ring
      _ ≤ (r ^ 2 - u ^ 2) ^ 2 + (9 / 16 : ℝ) * u ^ 4 := by
          have hu4 : 0 ≤ u ^ 4 := by positivity
          linarith
      _ ≤ (r ^ 2 - u ^ 2) ^ 2 + (2 * (r ^ 2 + u ^ 2) * y ^ 2 + y ^ 4) := by linarith
      _ = (r ^ 2 - u ^ 2) ^ 2 + 2 * (r ^ 2 + u ^ 2) * y ^ 2 + y ^ 4 := by ring
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq

/-- Hourglass / diagonal sectorial lower bound for `PaperLib.Complex.besselA`: for `-1 < ν`,
`1 ≤ ‖A_ν(x + i y)‖` whenever `|x| ≤ |y|`. -/
theorem one_le_norm_besselA_add_mul_I {ν : ℝ} (hν : -1 < ν) {x y : ℝ} (hxy : |x| ≤ |y|) :
    1 ≤ ‖besselA (ν : ℂ) ((x : ℂ) + I * (y : ℂ))‖ := by
  have hm := (hasProd_besselA hν ((x : ℂ) + I * (y : ℂ))).norm
  refine ge_of_tendsto hm (Eventually.of_forall fun s ↦ ?_)
  dsimp only
  rw [norm_prod]
  calc (1 : ℝ) = ∏ _k ∈ s, (1 : ℝ) := by simp
    _ ≤ ∏ k ∈ s, ‖1 - ((x : ℂ) + I * (y : ℂ)) ^ 2 /
          ((Real.besselJOrderZero ν (k + 1) : ℂ) ^ 2)‖ :=
        Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun k _ ↦ by
          simpa [ofReal_pow] using norm_one_sub_sq_div_sq_ge_one hxy

/-- Hourglass / diagonal sectorial lower bound for `PaperLib.Complex.besselB`: for `-1 < ν`,
`‖x + i y‖ / (2 (ν + 1)) ≤ ‖B_ν(x + i y)‖` whenever `|x| ≤ |y|`. -/
theorem norm_div_le_norm_besselB_add_mul_I {ν : ℝ} (hν : -1 < ν) {x y : ℝ} (hxy : |x| ≤ |y|) :
    ‖(x : ℂ) + I * (y : ℂ)‖ / (2 * (ν + 1)) ≤ ‖besselB (ν : ℂ) ((x : ℂ) + I * (y : ℂ))‖ := by
  have hν1 : -1 < ν + 1 := by linarith
  have hpos : 0 < 2 * (ν + 1) := by linarith
  have hA := one_le_norm_besselA_add_mul_I hν1 hxy
  rw [show ((ν + 1 : ℝ) : ℂ) = (ν : ℂ) + 1 by push_cast; ring] at hA
  rw [besselB_eq_mul_besselA, norm_mul,
    show 2 * ((ν : ℂ) + 1) = ((2 * (ν + 1) : ℝ) : ℂ) by push_cast; ring, norm_div,
    Complex.norm_real, Real.norm_of_nonneg hpos.le]
  exact le_mul_of_one_le_right (by positivity) hA

/-- Vertical-line monotonicity for `PaperLib.Complex.besselA`: for `-1 < ν` and all `u, y : ℝ`,
`‖A_ν(u)‖ ≤ ‖A_ν(u + i y)‖`. -/
theorem norm_besselA_le_norm_besselA_add_mul_I {ν : ℝ} (hν : -1 < ν) (u y : ℝ) :
    ‖besselA (ν : ℂ) (u : ℂ)‖ ≤ ‖besselA (ν : ℂ) ((u : ℂ) + I * (y : ℂ))‖ := by
  have hmu := (hasProd_besselA hν (u : ℂ)).norm
  have hmz := (hasProd_besselA hν ((u : ℂ) + I * (y : ℂ))).norm
  refine le_of_tendsto_of_tendsto hmu hmz (Eventually.of_forall fun s ↦ ?_)
  dsimp only
  rw [norm_prod, norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ ?_
  simpa [ofReal_pow] using norm_one_sub_add_mul_I_sq_ge (u := u) (y := y)
    (Real.besselJOrderZero_pos hν (Nat.succ_pos k))

/-- Vertical-line monotonicity for `PaperLib.Complex.besselB`: for `-1 < ν` and all `u, y : ℝ`,
`‖B_ν(u)‖ ≤ ‖B_ν(u + i y)‖`. -/
theorem norm_besselB_le_norm_besselB_add_mul_I {ν : ℝ} (hν : -1 < ν) (u y : ℝ) :
    ‖besselB (ν : ℂ) (u : ℂ)‖ ≤ ‖besselB (ν : ℂ) ((u : ℂ) + I * (y : ℂ))‖ := by
  have hν1 : -1 < ν + 1 := by linarith
  have hpos : 0 < 2 * (ν + 1) := by linarith
  have hA := norm_besselA_le_norm_besselA_add_mul_I hν1 u y
  rw [show ((ν + 1 : ℝ) : ℂ) = (ν : ℂ) + 1 by push_cast; ring] at hA
  have hnorm_u : ‖u‖ ≤ ‖(u : ℂ) + I * (y : ℂ)‖ := by
    have hre : ((u : ℂ) + I * (y : ℂ)).re = u := by simp
    calc ‖u‖ = |u| := Real.norm_eq_abs u
      _ = |((u : ℂ) + I * (y : ℂ)).re| := by rw [hre]
      _ ≤ ‖(u : ℂ) + I * (y : ℂ)‖ := abs_re_le_norm _
  rw [besselB_eq_mul_besselA, besselB_eq_mul_besselA,
    show 2 * ((ν : ℂ) + 1) = ((2 * (ν + 1) : ℝ) : ℂ) by push_cast; ring]
  simp only [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le]
  exact mul_le_mul (div_le_div_of_nonneg_right hnorm_u hpos.le) hA (norm_nonneg _) (by positivity)

/-- Exponential vertical growth factor for `PaperLib.Complex.besselA` (finite-set form): for
`-1 < ν`, if `|u| / 2 ≤ |y|` and `S : Finset ℕ` consists of indices with
`j_{ν, k + 1} ≤ |u| / 4`, then `(19 / 16) ^ S.card * ‖A_ν(u)‖ ≤ ‖A_ν(u + i y)‖`. -/
theorem pow_mul_norm_besselA_le_norm_add_mul_I_of_finset {ν : ℝ} (hν : -1 < ν) {u y : ℝ}
    (hy : |u| / 2 ≤ |y|) (S : Finset ℕ)
    (hS : ∀ k ∈ S, Real.besselJOrderZero ν (k + 1) ≤ |u| / 4) :
    (19 / 16 : ℝ) ^ S.card * ‖besselA (ν : ℂ) (u : ℂ)‖ ≤
      ‖besselA (ν : ℂ) ((u : ℂ) + I * (y : ℂ))‖ := by
  have hmu := ((hasProd_besselA hν (u : ℂ)).norm).const_mul ((19 / 16 : ℝ) ^ S.card)
  have hmz := (hasProd_besselA hν ((u : ℂ) + I * (y : ℂ))).norm
  refine le_of_tendsto_of_tendsto hmu hmz ?_
  filter_upwards [eventually_ge_atTop S] with T hST
  classical
  rw [norm_prod, norm_prod, ← Finset.prod_sdiff hST, ← Finset.prod_sdiff hST, mul_left_comm]
  refine mul_le_mul (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ by
    simpa [ofReal_pow] using norm_one_sub_add_mul_I_sq_ge (u := u) (y := y)
      (Real.besselJOrderZero_pos hν (Nat.succ_pos k))) ?_ (by positivity) (by positivity)
  calc (19 / 16 : ℝ) ^ S.card *
        ∏ k ∈ S, ‖1 - (u : ℂ) ^ 2 / (Real.besselJOrderZero ν (k + 1) : ℂ) ^ 2‖
      = (∏ _k ∈ S, (19 / 16 : ℝ)) *
          ∏ k ∈ S, ‖1 - (u : ℂ) ^ 2 / (Real.besselJOrderZero ν (k + 1) : ℂ) ^ 2‖ := by
        rw [Finset.prod_const]
    _ = ∏ k ∈ S, ((19 / 16 : ℝ) *
          ‖1 - (u : ℂ) ^ 2 / (Real.besselJOrderZero ν (k + 1) : ℂ) ^ 2‖) :=
        Finset.prod_mul_distrib.symm
    _ ≤ ∏ k ∈ S, ‖1 - ((u : ℂ) + I * (y : ℂ)) ^ 2 /
          (Real.besselJOrderZero ν (k + 1) : ℂ) ^ 2‖ :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun k hk ↦ by
          simpa [ofReal_pow] using norm_one_sub_add_mul_I_sq_ge_nineteen_sixteenth
            (Real.besselJOrderZero_pos hν (Nat.succ_pos k)) (hS k hk) hy

/-- Exponential vertical growth factor for `PaperLib.Complex.besselA` (`Nat.card` form): for
`-1 < ν` and `|u| / 2 ≤ |y|`,
`(19 / 16) ^ Nat.card {k : ℕ | j_{ν, k + 1} ≤ |u| / 4} * ‖A_ν(u)‖ ≤ ‖A_ν(u + i y)‖`. -/
theorem pow_natCard_mul_norm_besselA_le_norm_add_mul_I {ν : ℝ} (hν : -1 < ν) {u y : ℝ}
    (hy : |u| / 2 ≤ |y|) :
    (19 / 16 : ℝ) ^ Nat.card {k : ℕ | Real.besselJOrderZero ν (k + 1) ≤ |u| / 4} *
        ‖besselA (ν : ℂ) (u : ℂ)‖ ≤
      ‖besselA (ν : ℂ) ((u : ℂ) + I * (y : ℂ))‖ := by
  have hfin := PaperLib.Real.finite_besselJOrderZero_succ_le hν (|u| / 4)
  let e : hfin.toFinset ≃ {k : ℕ | Real.besselJOrderZero ν (k + 1) ≤ |u| / 4} :=
    ⟨fun x ↦ ⟨x.1, hfin.mem_toFinset.mp x.2⟩,
     fun x ↦ ⟨x.1, hfin.mem_toFinset.mpr x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hcard : hfin.toFinset.card =
      Nat.card {k : ℕ | Real.besselJOrderZero ν (k + 1) ≤ |u| / 4} := by
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [← hcard]
  exact pow_mul_norm_besselA_le_norm_add_mul_I_of_finset hν hy hfin.toFinset
    fun k hk ↦ (hfin.mem_toFinset).mp hk

/-- Exponential vertical growth factor for `PaperLib.Complex.besselB` (finite-set form): for
`-1 < ν`, if `|u| / 2 ≤ |y|` and `S : Finset ℕ` consists of indices with
`j_{ν + 1, k + 1} ≤ |u| / 4`, then `(19 / 16) ^ S.card * ‖B_ν(u)‖ ≤ ‖B_ν(u + i y)‖`. -/
theorem pow_mul_norm_besselB_le_norm_add_mul_I_of_finset {ν : ℝ} (hν : -1 < ν) {u y : ℝ}
    (hy : |u| / 2 ≤ |y|) (S : Finset ℕ)
    (hS : ∀ k ∈ S, Real.besselJOrderZero (ν + 1) (k + 1) ≤ |u| / 4) :
    (19 / 16 : ℝ) ^ S.card * ‖besselB (ν : ℂ) (u : ℂ)‖ ≤
      ‖besselB (ν : ℂ) ((u : ℂ) + I * (y : ℂ))‖ := by
  have hν1 : -1 < ν + 1 := by linarith
  have hpos : 0 < 2 * (ν + 1) := by linarith
  have hA := pow_mul_norm_besselA_le_norm_add_mul_I_of_finset hν1 hy S hS
  rw [show ((ν + 1 : ℝ) : ℂ) = (ν : ℂ) + 1 by push_cast; ring] at hA
  have hnorm_u : ‖u‖ ≤ ‖(u : ℂ) + I * (y : ℂ)‖ := by
    have hre : ((u : ℂ) + I * (y : ℂ)).re = u := by simp
    calc ‖u‖ = |u| := Real.norm_eq_abs u
      _ = |((u : ℂ) + I * (y : ℂ)).re| := by rw [hre]
      _ ≤ ‖(u : ℂ) + I * (y : ℂ)‖ := abs_re_le_norm _
  rw [besselB_eq_mul_besselA, besselB_eq_mul_besselA,
    show 2 * ((ν : ℂ) + 1) = ((2 * (ν + 1) : ℝ) : ℂ) by push_cast; ring]
  simp only [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le]
  calc (19 / 16 : ℝ) ^ S.card * (‖u‖ / (2 * (ν + 1)) * ‖besselA ((ν : ℂ) + 1) (u : ℂ)‖)
      = ‖u‖ / (2 * (ν + 1)) *
          ((19 / 16 : ℝ) ^ S.card * ‖besselA ((ν : ℂ) + 1) (u : ℂ)‖) := by ring
    _ ≤ ‖(u : ℂ) + I * (y : ℂ)‖ / (2 * (ν + 1)) *
          ‖besselA ((ν : ℂ) + 1) ((u : ℂ) + I * (y : ℂ))‖ :=
        mul_le_mul (div_le_div_of_nonneg_right hnorm_u hpos.le) hA (by positivity) (by positivity)

/-- Exponential vertical growth factor for `PaperLib.Complex.besselB` (`Nat.card` form): for
`-1 < ν` and `|u| / 2 ≤ |y|`,
`(19 / 16) ^ Nat.card {k : ℕ | j_{ν + 1, k + 1} ≤ |u| / 4} * ‖B_ν(u)‖ ≤ ‖B_ν(u + i y)‖`. -/
theorem pow_natCard_mul_norm_besselB_le_norm_add_mul_I {ν : ℝ} (hν : -1 < ν) {u y : ℝ}
    (hy : |u| / 2 ≤ |y|) :
    (19 / 16 : ℝ) ^ Nat.card {k : ℕ | Real.besselJOrderZero (ν + 1) (k + 1) ≤ |u| / 4} *
        ‖besselB (ν : ℂ) (u : ℂ)‖ ≤
      ‖besselB (ν : ℂ) ((u : ℂ) + I * (y : ℂ))‖ := by
  have hfin := PaperLib.Real.finite_besselJOrderZero_succ_le (ν := ν + 1) (by linarith) (|u| / 4)
  let e : hfin.toFinset ≃ {k : ℕ | Real.besselJOrderZero (ν + 1) (k + 1) ≤ |u| / 4} :=
    ⟨fun x ↦ ⟨x.1, hfin.mem_toFinset.mp x.2⟩,
     fun x ↦ ⟨x.1, hfin.mem_toFinset.mpr x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hcard : hfin.toFinset.card =
      Nat.card {k : ℕ | Real.besselJOrderZero (ν + 1) (k + 1) ≤ |u| / 4} := by
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [← hcard]
  exact pow_mul_norm_besselB_le_norm_add_mul_I_of_finset hν hy hfin.toFinset
    fun k hk ↦ (hfin.mem_toFinset).mp hk

end PaperLib.Complex

end
