module

public import PaperLib.Analysis.OrthogonalPolynomials.Legendre
public import PaperLib.Analysis.OrthogonalPolynomials.TensorLegendre

import PaperLib.Analysis.OrthogonalPolynomials.LegendreTriple
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Fourier–Legendre Expansion of `|x|` on `[-1, 1]`

Defines the Fourier–Legendre expansion coefficients `Polynomial.legendreAbsEvenCoeff` and
`Polynomial.legendreAbsCoeff` of `x ↦ |x|` on `[-1, 1]`, evaluates the exact inner products
`∫ x in (-1 : ℝ)..1, |x| * aeval x (legendre n)` via parity, zero-point Bonnet recurrences, and
integration by parts, proves sharp `O(k^{-3/2})` coefficient decay and `O(K^{-1/2})` tail bounds
via Wallis' inequality, establishes uniform and pointwise convergence of the Legendre series to
`|x|` on `[-1, 1]`, and provides concrete coefficient benchmarks, tail bounds, and an off-interval
divergence witness at `x = 2`.

## Main declarations

* **Coefficients**: `Polynomial.legendreAbsEvenCoeff`, `Polynomial.legendreAbsEvenCoeff_def`,
  `Polynomial.legendreAbsEvenCoeff_zero`, `Polynomial.legendreAbsEvenCoeff_of_one_le`,
  `Polynomial.legendreAbsEvenCoeff_succ`, `Polynomial.legendreAbsEvenCoeff_one`,
  `Polynomial.legendreAbsEvenCoeff_two`, `Polynomial.legendreAbsCoeff`,
  `Polynomial.legendreAbsCoeff_def`, `Polynomial.legendreAbsCoeff_two_mul`,
  `Polynomial.legendreAbsCoeff_two_mul_add_one`, `Polynomial.legendreAbsCoeff_of_odd`,
  `Polynomial.legendreAbsCoeff_zero`, `Polynomial.legendreAbsCoeff_one`,
  `Polynomial.legendreAbsCoeff_two`, `Polynomial.legendreAbsCoeff_four`.
* **Exact Fourier–Legendre integrals**: `Polynomial.integral_abs_mul_aeval_legendre_odd`,
  `Polynomial.aeval_zero_legendre_two_mul_add_one`,
  `Polynomial.aeval_zero_legendre_two_mul_eq_doubleFactorial`,
  `Polynomial.aeval_zero_legendre_two_mul_eq_factorial`,
  `Polynomial.integral_zero_one_aeval_legendre_odd`,
  `Polynomial.integral_zero_one_mul_aeval_legendre_even`,
  `Polynomial.integral_abs_mul_aeval_legendre_two_mul`,
  `Polynomial.integral_abs_mul_aeval_legendre`.
* **Wallis decay and tail bounds**: `Polynomial.abs_legendreAbsEvenCoeff_eq`,
  `Polynomial.abs_legendreAbsEvenCoeff_one_le`, `Polynomial.abs_legendreAbsEvenCoeff_le`,
  `Polynomial.summable_abs_legendreAbsEvenCoeff`, `Polynomial.summable_legendreAbsEvenCoeff`,
  `Polynomial.tsum_abs_legendreAbsEvenCoeff_tail_le`.
* **Uniform and pointwise convergence on `[-1, 1]`**:
  `Polynomial.summable_legendreAbsEvenCoeff_mul_aeval`,
  `Polynomial.tendstoUniformlyOn_legendreAbsEvenCoeff`,
  `Polynomial.continuousOn_tsum_legendreAbsEvenCoeff`,
  `Polynomial.tsum_legendreAbsEvenCoeff_mul_aeval`,
  `Polynomial.hasSum_legendreAbsEvenCoeff_mul_aeval`,
  `Polynomial.tendstoUniformlyOn_legendreAbsEvenCoeff_abs`,
  `Polynomial.summable_legendreAbsCoeff_mul_aeval`,
  `Polynomial.hasSum_legendreAbsCoeff_mul_aeval`,
  `Polynomial.tsum_legendreAbsCoeff_mul_aeval`.
* **Witnesses and off-interval divergence**: `Polynomial.legendreAbsEvenCoeff_witness_values`,
  `Polynomial.tsum_abs_legendreAbsEvenCoeff_tail_six_lt_half`,
  `Polynomial.aeval_two_legendre_two`,
  `Polynomial.not_summable_legendreAbsEvenCoeff_mul_aeval_two`.

## Formalization notes

None.
-/

@[expose] public section

open PaperLib.Polynomial

open MeasureTheory Set
open scoped Nat Topology

namespace Polynomial

/-! ### 1. Even Legendre Expansion Coefficients of `|x|` -/

section Coefficients

/-- The `k`-th even-index Fourier–Legendre coefficient `c_{2k}` of `x ↦ |x|` on `[-1, 1]`:
`c_0 = 1 / 2` and `c_{2k} = (-1)^{k - 1} (4k + 1) (2k - 3)!! / (2k + 2)!!` for `k ≥ 1`. -/
noncomputable def legendreAbsEvenCoeff (k : ℕ) : ℝ :=
  if k = 0 then 1 / 2
  else (-1 : ℝ) ^ (k - 1) * (4 * (k : ℝ) + 1) *
    (((2 * k - 3).doubleFactorial : ℝ) / ((2 * k + 2).doubleFactorial : ℝ))

/-- Definitional formula for `Polynomial.legendreAbsEvenCoeff`. -/
theorem legendreAbsEvenCoeff_def (k : ℕ) :
    legendreAbsEvenCoeff k =
      if k = 0 then 1 / 2
      else (-1 : ℝ) ^ (k - 1) * (4 * (k : ℝ) + 1) *
        (((2 * k - 3).doubleFactorial : ℝ) / ((2 * k + 2).doubleFactorial : ℝ)) := rfl

/-- Degree-0 Fourier–Legendre coefficient of `|x|` on `[-1, 1]`: `c_0 = 1 / 2`. -/
@[simp, grind =]
theorem legendreAbsEvenCoeff_zero : legendreAbsEvenCoeff 0 = 1 / 2 := by
  simp [legendreAbsEvenCoeff_def]

/-- Formula for `legendreAbsEvenCoeff k` when `1 ≤ k`. -/
theorem legendreAbsEvenCoeff_of_one_le {k : ℕ} (hk : 1 ≤ k) :
    legendreAbsEvenCoeff k =
      (-1 : ℝ) ^ (k - 1) * (4 * (k : ℝ) + 1) *
        (((2 * k - 3).doubleFactorial : ℝ) / ((2 * k + 2).doubleFactorial : ℝ)) := by
  rw [legendreAbsEvenCoeff_def, ite_eq_right_iff]
  intro h0; omega

/-- Successor formula for `legendreAbsEvenCoeff (k + 1)` valid for all `k : ℕ`. -/
theorem legendreAbsEvenCoeff_succ (k : ℕ) :
    legendreAbsEvenCoeff (k + 1) =
      (-1 : ℝ) ^ k * (4 * (k : ℝ) + 5) *
        (((2 * k - 1).doubleFactorial : ℝ) / ((2 * k + 4).doubleFactorial : ℝ)) := by
  rw [legendreAbsEvenCoeff_of_one_le (by omega)]
  have h1 : 2 * (k + 1) - 3 = 2 * k - 1 := by omega
  have h2 : 2 * (k + 1) + 2 = 2 * k + 4 := by omega
  rw [Nat.add_sub_cancel, h1, h2, Nat.cast_add, Nat.cast_one]
  ring

/-- Degree-2 Fourier–Legendre coefficient of `|x|` on `[-1, 1]`: `c_2 = 5 / 8`. -/
@[simp, grind =]
theorem legendreAbsEvenCoeff_one : legendreAbsEvenCoeff 1 = 5 / 8 := by
  rw [legendreAbsEvenCoeff_succ 0]
  norm_num

/-- Degree-4 Fourier–Legendre coefficient of `|x|` on `[-1, 1]`: `c_4 = -3 / 16`. -/
@[simp, grind =]
theorem legendreAbsEvenCoeff_two : legendreAbsEvenCoeff 2 = -3 / 16 := by
  rw [legendreAbsEvenCoeff_succ 1]
  have h1 : (2 * 1 - 1).doubleFactorial = 1 := rfl
  have h2 : (2 * 1 + 4).doubleFactorial = 48 := rfl
  rw [h1, h2]
  norm_num

/-- Full-index Fourier–Legendre coefficient `c_n` of `x ↦ |x|` on `[-1, 1]`: equal to
`legendreAbsEvenCoeff (n / 2)` for even `n` and `0` for odd `n`. -/
noncomputable def legendreAbsCoeff (n : ℕ) : ℝ :=
  if Even n then legendreAbsEvenCoeff (n / 2) else 0

/-- Definitional formula for `Polynomial.legendreAbsCoeff`. -/
theorem legendreAbsCoeff_def (n : ℕ) :
    legendreAbsCoeff n = if Even n then legendreAbsEvenCoeff (n / 2) else 0 := rfl

/-- Even-index specialization of `legendreAbsCoeff`. -/
@[simp, grind =]
theorem legendreAbsCoeff_two_mul (k : ℕ) :
    legendreAbsCoeff (2 * k) = legendreAbsEvenCoeff k := by
  rw [legendreAbsCoeff_def, ite_eq_left_iff.mpr (fun h ↦ absurd (even_two_mul k) h),
    Nat.mul_div_cancel_left k two_pos]

/-- Odd-index specialization of `legendreAbsCoeff`. -/
@[simp, grind =]
theorem legendreAbsCoeff_two_mul_add_one (k : ℕ) :
    legendreAbsCoeff (2 * k + 1) = 0 := by
  rw [legendreAbsCoeff_def,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one k)))]

/-- Vanishing of `legendreAbsCoeff n` for any odd `n`. -/
theorem legendreAbsCoeff_of_odd {n : ℕ} (hn : Odd n) : legendreAbsCoeff n = 0 := by
  rcases hn with ⟨k, rfl⟩
  exact legendreAbsCoeff_two_mul_add_one k

/-- Degree-0 coefficient `legendreAbsCoeff 0 = 1 / 2`. -/
@[simp, grind =]
theorem legendreAbsCoeff_zero : legendreAbsCoeff 0 = 1 / 2 := by
  simpa using legendreAbsCoeff_two_mul 0

/-- Degree-1 coefficient `legendreAbsCoeff 1 = 0`. -/
@[simp, grind =]
theorem legendreAbsCoeff_one : legendreAbsCoeff 1 = 0 := by
  simpa using legendreAbsCoeff_two_mul_add_one 0

/-- Degree-2 coefficient `legendreAbsCoeff 2 = 5 / 8`. -/
@[simp, grind =]
theorem legendreAbsCoeff_two : legendreAbsCoeff 2 = 5 / 8 := by
  simpa using legendreAbsCoeff_two_mul 1

/-- Degree-4 coefficient `legendreAbsCoeff 4 = -3 / 16`. -/
@[simp, grind =]
theorem legendreAbsCoeff_four : legendreAbsCoeff 4 = -3 / 16 := by
  simpa using legendreAbsCoeff_two_mul 2

end Coefficients

/-! ### 2. Exact Fourier–Legendre Integrals of `|x|` on `[-1, 1]` -/

section FourierLegendreIntegrals

private lemma continuous_aeval_legendre (n : ℕ) :
    Continuous (fun x : ℝ ↦ aeval x (legendre n)) := by
  simp_rw [aeval_legendre_eq_eval_jacobiPoly]
  exact (jacobiPoly ℝ 0 0 n).continuous

private lemma hasDerivAt_aeval_polynomial (p : ℚ[X]) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ aeval t p) (aeval x (derivative p)) x := by
  have hfun : (fun t : ℝ ↦ aeval t p) = fun t : ℝ ↦ (p.map (algebraMap ℚ ℝ)).eval t := by
    ext t; rw [aeval_def, eval_map]
  have hder : aeval x (derivative p) = (p.map (algebraMap ℚ ℝ)).derivative.eval x := by
    rw [aeval_def, ← eval_map, derivative_map]
  rw [hfun, hder]
  exact (p.map (algebraMap ℚ ℝ)).hasDerivAt x

/-- Odd-degree Fourier–Legendre inner products of `|x|` on `[-1, 1]` vanish by parity. -/
theorem integral_abs_mul_aeval_legendre_odd (k : ℕ) :
    ∫ x in (-1 : ℝ)..1, |x| * aeval x (legendre (2 * k + 1)) = 0 := by
  let f : ℝ → ℝ := fun x ↦ |x| * aeval x (legendre (2 * k + 1))
  have hcomp := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1) f
  rw [neg_neg] at hcomp
  have hneg : (fun x : ℝ ↦ f (-x)) = fun x : ℝ ↦ -f x := by
    ext x
    dsimp only [f]
    rw [abs_neg, aeval_neg_legendre, Odd.neg_one_pow (odd_two_mul_add_one k), neg_one_mul,
      mul_neg]
  change ∫ x in (-1 : ℝ)..1, f x = 0
  rw [hneg, intervalIntegral.integral_neg] at hcomp
  linarith

/-- Odd-degree classical Legendre polynomials vanish at `0`. -/
theorem aeval_zero_legendre_two_mul_add_one (k : ℕ) :
    aeval (0 : ℝ) (legendre (2 * k + 1)) = 0 :=
  aeval_zero_legendre_of_odd (odd_two_mul_add_one k)

/-- Closed-form double-factorial evaluation of even-degree Legendre polynomials at `0`:
`P_{2k}(0) = (-1)^k (2k - 1)!! / (2k)!!`. -/
theorem aeval_zero_legendre_two_mul_eq_doubleFactorial (k : ℕ) :
    aeval (0 : ℝ) (legendre (2 * k)) =
      (-1 : ℝ) ^ k * ((2 * k - 1).doubleFactorial : ℝ) / ((2 * k).doubleFactorial : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hrec := aeval_legendre_add_two_div (2 * k) (0 : ℝ)
    rw [mul_zero, zero_mul, zero_sub] at hrec
    have hstep : aeval (0 : ℝ) (legendre (2 * (k + 1))) =
        -(((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) * aeval (0 : ℝ) (legendre (2 * k))) := by
      rw [show 2 * (k + 1) = 2 * k + 2 by ring]
      rw [hrec]
      push_cast
      ring
    rw [hstep, ih]
    have hodd : ((2 * (k + 1) - 1).doubleFactorial : ℝ) =
        (2 * (k : ℝ) + 1) * ((2 * k - 1).doubleFactorial : ℝ) := by
      rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, Nat.doubleFactorial_add_one (2 * k)]
      push_cast
      ring
    have heven : ((2 * (k + 1)).doubleFactorial : ℝ) =
        (2 * (k : ℝ) + 2) * ((2 * k).doubleFactorial : ℝ) := by
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, Nat.doubleFactorial_add_two (2 * k)]
      push_cast
      ring
    rw [hodd, heven, pow_succ]
    have hden1 : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
    have hden2 : ((2 * k).doubleFactorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos (2 * k)).ne'
    field_simp [hden1, hden2]

private lemma doubleFactorial_two_mul_sub_one_div (k : ℕ) :
    ((2 * k - 1).doubleFactorial : ℝ) / ((2 * k).doubleFactorial : ℝ) =
      ((2 * k)! : ℝ) / (2 ^ (2 * k) * (k ! : ℝ) ^ 2) := by
  cases k with
  | zero => simp
  | succ m =>
    have hfac : ((2 * (m + 1))! : ℝ) =
        ((2 * (m + 1)).doubleFactorial : ℝ) * ((2 * (m + 1) - 1).doubleFactorial : ℝ) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
        show (2 * m + 1) + 1 - 1 = 2 * m + 1 by omega,
        Nat.factorial_eq_mul_doubleFactorial (2 * m + 1)]
      push_cast
      rfl
    have heven : ((2 * (m + 1)).doubleFactorial : ℝ) = 2 ^ (m + 1) * ((m + 1)! : ℝ) := by
      exact_mod_cast Nat.doubleFactorial_two_mul (m + 1)
    have hne : ((2 * (m + 1)).doubleFactorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
    rw [hfac, heven]
    have hpow : (2 : ℝ) ^ (2 * (m + 1)) = (2 ^ (m + 1)) ^ 2 := by
      rw [← pow_mul, mul_comm 2 (m + 1)]
    rw [hpow]
    have h2 : (2 : ℝ) ^ (m + 1) ≠ 0 := by positivity
    have hmf : ((m + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
    field_simp [h2, hmf]

/-- Factorial evaluation of even-degree Legendre polynomials at `0`:
`P_{2k}(0) = (-1)^k (2k)! / (2^{2k} (k!)^2)`. -/
theorem aeval_zero_legendre_two_mul_eq_factorial (k : ℕ) :
    aeval (0 : ℝ) (legendre (2 * k)) =
      (-1 : ℝ) ^ k * ((2 * k)! : ℝ) / (2 ^ (2 * k) * (k ! : ℝ) ^ 2) := by
  rw [aeval_zero_legendre_two_mul_eq_doubleFactorial, mul_div_assoc,
    doubleFactorial_two_mul_sub_one_div, ← mul_div_assoc]

/-- Half-interval integral of odd-degree Legendre polynomials on `[0, 1]`:
`∫ x in 0..1, P_{2k+1}(x) dx = (-1)^k (2k - 1)!! / (2k + 2)!!`. -/
theorem integral_zero_one_aeval_legendre_odd (k : ℕ) :
    ∫ x in (0 : ℝ)..1, aeval x (legendre (2 * k + 1)) =
      (-1 : ℝ) ^ k * ((2 * k - 1).doubleFactorial : ℝ) / ((2 * k + 2).doubleFactorial : ℝ) := by
  let c : ℝ := 4 * (k : ℝ) + 3
  let F : ℝ → ℝ := fun x ↦ (aeval x (legendre (2 * k + 2)) - aeval x (legendre (2 * k))) / c
  have hc_pos : 0 < c := by positivity
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (aeval x (legendre (2 * k + 1))) x := by
    intro x _
    have hsub := ((hasDerivAt_aeval_polynomial (legendre (2 * k + 2)) x).sub
      (hasDerivAt_aeval_polynomial (legendre (2 * k)) x)).div_const c
    refine hsub.congr_deriv ?_
    have hpoly := congrArg (aeval x) (derivative_legendre_add_two_sub_derivative_legendre (2 * k))
    simp only [map_sub, map_mul, map_add, map_natCast, map_ofNat] at hpoly
    have hc_eq : (2 * ((2 * k : ℕ) : ℝ) + 3 : ℝ) = c := by dsimp only [c]; push_cast; ring
    rw [hpoly, hc_eq, mul_div_cancel_left₀ _ hc_pos.ne']
  have hint : IntervalIntegrable (fun x : ℝ ↦ aeval x (legendre (2 * k + 1))) volume 0 1 :=
    (continuous_aeval_legendre (2 * k + 1)).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hftc]
  have hF1 : F 1 = 0 := by simp [F]
  have hrec := aeval_legendre_add_two_div (2 * k) (0 : ℝ)
  rw [mul_zero, zero_mul, zero_sub] at hrec
  have hF0 : -F 0 = (1 / (2 * (k : ℝ) + 2)) * aeval (0 : ℝ) (legendre (2 * k)) := by
    dsimp only [F, c]
    rw [hrec]
    push_cast
    have h1 : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
    have h2 : (4 * (k : ℝ) + 3) ≠ 0 := by positivity
    field_simp [h1, h2]
    ring
  rw [hF1, zero_sub, hF0, aeval_zero_legendre_two_mul_eq_doubleFactorial]
  have heven : ((2 * k + 2).doubleFactorial : ℝ) =
      (2 * (k : ℝ) + 2) * ((2 * k).doubleFactorial : ℝ) := by
    rw [Nat.doubleFactorial_add_two (2 * k)]
    push_cast
    ring
  rw [heven]
  have h1 : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
  have h2 : ((2 * k).doubleFactorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos (2 * k)).ne'
  field_simp [h1, h2]

private lemma integral_zero_one_mul_aeval_legendre_even_succ (m : ℕ) :
    ∫ x in (0 : ℝ)..1, x * aeval x (legendre (2 * (m + 1))) =
      (1 / (4 * ((m + 1 : ℕ) : ℝ) + 1)) * legendreAbsEvenCoeff (m + 1) := by
  let c : ℝ := 4 * (m : ℝ) + 5
  let u : ℝ → ℝ := fun x ↦ x
  let u' : ℝ → ℝ := fun _ ↦ 1
  let v : ℝ → ℝ := fun x ↦
    (aeval x (legendre (2 * m + 3)) - aeval x (legendre (2 * m + 1))) / c
  let v' : ℝ → ℝ := fun x ↦ aeval x (legendre (2 * m + 2))
  have hc_pos : 0 < c := by positivity
  have hu : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt u (u' x) x := fun x _ ↦ hasDerivAt_id x
  have hv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt v (v' x) x := by
    intro x _
    have hsub := ((hasDerivAt_aeval_polynomial (legendre (2 * m + 3)) x).sub
      (hasDerivAt_aeval_polynomial (legendre (2 * m + 1)) x)).div_const c
    refine hsub.congr_deriv ?_
    have hpoly := congrArg (aeval x)
      (derivative_legendre_add_two_sub_derivative_legendre (2 * m + 1))
    simp only [map_sub, map_mul, map_add, map_natCast, map_ofNat] at hpoly
    have hc_eq : (2 * ((2 * m + 1 : ℕ) : ℝ) + 3 : ℝ) = c := by dsimp only [c]; push_cast; ring
    rw [show (2 * m + 1) + 2 = 2 * m + 3 by ring, show (2 * m + 1) + 1 = 2 * m + 2 by ring]
      at hpoly
    rw [hpoly, hc_eq, mul_div_cancel_left₀ _ hc_pos.ne']
  have hu' : IntervalIntegrable u' volume 0 1 := continuous_const.intervalIntegrable 0 1
  have hv' : IntervalIntegrable v' volume 0 1 :=
    (continuous_aeval_legendre (2 * m + 2)).intervalIntegrable 0 1
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  have hu1v1 : u 1 * v 1 = 0 := by simp [v]
  have hu0v0 : u 0 * v 0 = 0 := by simp [u]
  have hint_sub : ∫ x in (0 : ℝ)..1, u' x * v x =
      (1 / c) * ((∫ x in (0 : ℝ)..1, aeval x (legendre (2 * (m + 1) + 1))) -
        (∫ x in (0 : ℝ)..1, aeval x (legendre (2 * m + 1)))) := by
    have hfun : (fun x : ℝ ↦ u' x * v x) = fun x : ℝ ↦
        (1 / c) * (aeval x (legendre (2 * (m + 1) + 1)) - aeval x (legendre (2 * m + 1))) := by
      ext x
      dsimp only [u', v]
      rw [show 2 * (m + 1) + 1 = 2 * m + 3 by ring, one_mul, one_div_mul_eq_div]
    rw [hfun, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      ((continuous_aeval_legendre (2 * (m + 1) + 1)).intervalIntegrable 0 1)
      ((continuous_aeval_legendre (2 * m + 1)).intervalIntegrable 0 1)]
  rw [show 2 * (m + 1) = 2 * m + 2 by ring]
  change ∫ x in (0 : ℝ)..1, u x * v' x = _
  rw [hibp, hu1v1, hu0v0, sub_self, zero_sub, hint_sub,
    integral_zero_one_aeval_legendre_odd (m + 1), integral_zero_one_aeval_legendre_odd m]
  have hodd : ((2 * (m + 1) - 1).doubleFactorial : ℝ) =
      (2 * (m : ℝ) + 1) * ((2 * m - 1).doubleFactorial : ℝ) := by
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, Nat.doubleFactorial_add_one (2 * m)]
    push_cast
    ring
  have heven : ((2 * (m + 1) + 2).doubleFactorial : ℝ) =
      (2 * (m : ℝ) + 4) * ((2 * m + 2).doubleFactorial : ℝ) := by
    rw [show 2 * (m + 1) + 2 = (2 * m + 2) + 2 by ring,
      Nat.doubleFactorial_add_two (2 * m + 2)]
    push_cast
    ring
  rw [show 2 * (m + 1) + 2 = 2 * m + 4 by ring] at heven ⊢
  rw [legendreAbsEvenCoeff_succ m, hodd, heven, pow_succ]
  have hden1 : (2 * (m : ℝ) + 4) ≠ 0 := by positivity
  have hden2 : ((2 * m + 2).doubleFactorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos (2 * m + 2)).ne'
  have hc_eq : (4 * ((m + 1 : ℕ) : ℝ) + 1) = c := by dsimp only [c]; push_cast; ring
  rw [hc_eq]
  field_simp [hc_pos.ne', hden1, hden2]
  ring

/-- Half-interval first moment `∫ x in 0..1, x * P_{2k}(x) dx = c_{2k} / (4k + 1)` for all
`k : ℕ`. -/
theorem integral_zero_one_mul_aeval_legendre_even (k : ℕ) :
    ∫ x in (0 : ℝ)..1, x * aeval x (legendre (2 * k)) =
      (1 / (4 * (k : ℝ) + 1)) * legendreAbsEvenCoeff k := by
  cases k with
  | zero =>
    simp only [mul_zero, legendre_zero, map_one, mul_one, CharP.cast_eq_zero, zero_add, div_one,
      legendreAbsEvenCoeff_zero, one_mul]
    rw [integral_id]
    norm_num
  | succ m =>
    exact integral_zero_one_mul_aeval_legendre_even_succ m

/-- Even-degree Fourier–Legendre inner product of `|x|` on `[-1, 1]`:
`∫ x in -1..1, |x| * P_{2k}(x) dx = (2 / (4k + 1)) * legendreAbsEvenCoeff k`. -/
theorem integral_abs_mul_aeval_legendre_two_mul (k : ℕ) :
    ∫ x in (-1 : ℝ)..1, |x| * aeval x (legendre (2 * k)) =
      (2 / (4 * (k : ℝ) + 1)) * legendreAbsEvenCoeff k := by
  let f : ℝ → ℝ := fun x ↦ |x| * aeval x (legendre (2 * k))
  have hf_cont : Continuous f :=
    continuous_abs.mul (continuous_aeval_legendre (2 * k))
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hf_cont.intervalIntegrable (-1) 0 (μ := volume))
    (hf_cont.intervalIntegrable 0 1 (μ := volume))).symm
  have hneg : (fun x : ℝ ↦ f (-x)) = f := by
    ext x
    dsimp only [f]
    rw [abs_neg, aeval_neg_legendre, Even.neg_one_pow (even_two_mul k), one_mul]
  have hleft : ∫ x in (-1 : ℝ)..0, f x = ∫ x in (0 : ℝ)..1, f x := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 0) f
    rw [neg_zero, neg_neg, hneg] at hcomp
    exact hcomp
  have hright : ∫ x in (0 : ℝ)..1, f x =
      ∫ x in (0 : ℝ)..1, x * aeval x (legendre (2 * k)) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hx
    dsimp only [f]
    rw [abs_of_nonneg hx.1]
  change ∫ x in (-1 : ℝ)..1, f x = _
  rw [hsplit, hleft, hright, integral_zero_one_mul_aeval_legendre_even k]
  ring

/-- Full-index Fourier–Legendre inner product of `|x|` on `[-1, 1]` for all `n : ℕ`:
`∫ x in -1..1, |x| * P_n(x) dx = (2 / (2n + 1)) * legendreAbsCoeff n`. -/
theorem integral_abs_mul_aeval_legendre (n : ℕ) :
    ∫ x in (-1 : ℝ)..1, |x| * aeval x (legendre n) =
      (2 / (2 * (n : ℝ) + 1)) * legendreAbsCoeff n := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul, legendreAbsCoeff_two_mul, integral_abs_mul_aeval_legendre_two_mul k]
    push_cast
    ring
  · rw [legendreAbsCoeff_two_mul_add_one, mul_zero, integral_abs_mul_aeval_legendre_odd k]

end FourierLegendreIntegrals

/-! ### 3. Wallis Double-Factorial Inequality and Coefficient Decay -/

section DecayBounds

private lemma doubleFactorial_ratio_lt_inv_sqrt_pi_mul {k : ℕ} (hk : 1 ≤ k) :
    ((2 * k - 1).doubleFactorial : ℝ) / ((2 * k).doubleFactorial : ℝ) <
      1 / Real.sqrt (Real.pi * k) := by
  let r : ℝ := ((2 * k - 1).doubleFactorial : ℝ) / ((2 * k).doubleFactorial : ℝ)
  have hr_pos : 0 < r := by
    dsimp only [r]
    exact div_pos (Nat.cast_pos.mpr (Nat.doubleFactorial_pos _))
      (Nat.cast_pos.mpr (Nat.doubleFactorial_pos _))
  have hW_eq : (2 * (k : ℝ) + 1) * Real.Wallis.W k = 1 / r ^ 2 := by
    dsimp only [r]
    rw [doubleFactorial_two_mul_sub_one_div k, Real.Wallis.W_eq_factorial_ratio k]
    have h2k : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    have h2pow : (2 : ℝ) ^ (4 * k) = ((2 : ℝ) ^ (2 * k)) ^ 2 := by
      rw [← pow_mul, show 2 * k * 2 = 4 * k by ring]
    have hfac1 : ((2 * k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
    have hfac2 : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
    have h2ne : (2 : ℝ) ^ (2 * k) ≠ 0 := by positivity
    rw [h2pow]
    field_simp [h2k, hfac1, hfac2, h2ne]
  have hleW := Real.Wallis.le_W k
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2k1_pos : 0 < 2 * (k : ℝ) + 1 := by positivity
  have h2k2_pos : 0 < 2 * (k : ℝ) + 2 := by positivity
  have hpi_k_lt : Real.pi * (k : ℝ) < (2 * (k : ℝ) + 1) * Real.Wallis.W k := by
    have h1 : 2 * (k : ℝ) < (2 * (k : ℝ) + 1) ^ 2 / (2 * (k : ℝ) + 2) := by
      rw [lt_div_iff₀ h2k2_pos]
      nlinarith
    have h2 : Real.pi * (k : ℝ) <
        ((2 * (k : ℝ) + 1) ^ 2 / (2 * (k : ℝ) + 2)) * (Real.pi / 2) := by
      calc
        Real.pi * (k : ℝ) = (2 * (k : ℝ)) * (Real.pi / 2) := by ring
        _ < ((2 * (k : ℝ) + 1) ^ 2 / (2 * (k : ℝ) + 2)) * (Real.pi / 2) :=
          mul_lt_mul_of_pos_right h1 Real.pi_div_two_pos
    have h3 : ((2 * (k : ℝ) + 1) ^ 2 / (2 * (k : ℝ) + 2)) * (Real.pi / 2) ≤
        (2 * (k : ℝ) + 1) * Real.Wallis.W k := by
      calc
        ((2 * (k : ℝ) + 1) ^ 2 / (2 * (k : ℝ) + 2)) * (Real.pi / 2)
            = (2 * (k : ℝ) + 1) * (((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) * (Real.pi / 2)) := by
              ring
        _ ≤ (2 * (k : ℝ) + 1) * Real.Wallis.W k :=
          mul_le_mul_of_nonneg_left hleW h2k1_pos.le
    exact lt_of_lt_of_le h2 h3
  have hpik_pos : 0 < Real.pi * (k : ℝ) := mul_pos Real.pi_pos hk_pos
  have hr_sq_lt : r ^ 2 < 1 / (Real.pi * (k : ℝ)) := by
    have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr_pos
    rw [hW_eq, lt_div_iff₀ hr2_pos, mul_comm] at hpi_k_lt
    exact (lt_div_iff₀ hpik_pos).mpr hpi_k_lt
  calc
    r = Real.sqrt (r ^ 2) := (Real.sqrt_sq hr_pos.le).symm
    _ < Real.sqrt (1 / (Real.pi * (k : ℝ))) := Real.sqrt_lt_sqrt (sq_nonneg r) hr_sq_lt
    _ = 1 / Real.sqrt (Real.pi * (k : ℝ)) := by rw [one_div, Real.sqrt_inv, one_div]

/-- Exact modulus formula for `legendreAbsEvenCoeff k` when `1 ≤ k`:
`|c_{2k}| = ((4k + 1) / (4k^2 + 2k - 2)) * ((2k - 1)!! / (2k)!!)`. -/
theorem abs_legendreAbsEvenCoeff_eq {k : ℕ} (hk : 1 ≤ k) :
    |legendreAbsEvenCoeff k| =
      ((4 * (k : ℝ) + 1) / (4 * (k : ℝ) ^ 2 + 2 * (k : ℝ) - 2)) *
        (((2 * k - 1).doubleFactorial : ℝ) / ((2 * k).doubleFactorial : ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [legendreAbsEvenCoeff_succ m]
  have h4m5 : (0 : ℝ) < 4 * (m : ℝ) + 5 := by positivity
  have hnum_nn : (0 : ℝ) ≤ ((2 * m - 1).doubleFactorial : ℝ) := Nat.cast_nonneg _
  have hden_nn : (0 : ℝ) ≤ ((2 * m + 4).doubleFactorial : ℝ) := Nat.cast_nonneg _
  rw [abs_mul, abs_mul, abs_neg_one_pow, one_mul, abs_of_pos h4m5,
    abs_of_nonneg (div_nonneg hnum_nn hden_nn)]
  have hodd : ((2 * (m + 1) - 1).doubleFactorial : ℝ) =
      (2 * (m : ℝ) + 1) * ((2 * m - 1).doubleFactorial : ℝ) := by
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, Nat.doubleFactorial_add_one (2 * m)]
    push_cast
    ring
  have heven : ((2 * m + 4).doubleFactorial : ℝ) =
      (2 * (m : ℝ) + 4) * ((2 * (m + 1)).doubleFactorial : ℝ) := by
    rw [show 2 * m + 4 = 2 * (m + 1) + 2 by ring,
      Nat.doubleFactorial_add_two (2 * (m + 1))]
    push_cast
    ring
  rw [hodd, heven]
  have h1 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
  have h2 : (2 * (m : ℝ) + 4) ≠ 0 := by positivity
  have h3 : ((2 * (m + 1)).doubleFactorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
  have h4 : 4 * ((m + 1 : ℕ) : ℝ) ^ 2 + 2 * ((m + 1 : ℕ) : ℝ) - 2 =
      (2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 4) := by
    push_cast
    ring
  have h5 : 4 * ((m + 1 : ℕ) : ℝ) + 1 = 4 * (m : ℝ) + 5 := by
    push_cast
    ring
  rw [h4, h5]
  field_simp [h1, h2, h3]

/-- Upper bound for `k = 1`: `|legendreAbsEvenCoeff 1| ≤ 5 / (4 * √π)`. -/
theorem abs_legendreAbsEvenCoeff_one_le :
    |legendreAbsEvenCoeff 1| ≤ 5 / (4 * Real.sqrt Real.pi) := by
  rw [abs_legendreAbsEvenCoeff_eq (le_rfl : 1 ≤ 1)]
  have hratio := doubleFactorial_ratio_lt_inv_sqrt_pi_mul (le_rfl : 1 ≤ 1)
  have h1 : ((4 * ((1 : ℕ) : ℝ) + 1) / (4 * ((1 : ℕ) : ℝ) ^ 2 + 2 * ((1 : ℕ) : ℝ) - 2)) *
      (((2 * 1 - 1).doubleFactorial : ℝ) / ((2 * 1).doubleFactorial : ℝ)) =
      (5 / 4) * ((1 : ℝ) / 2) := by norm_num
  have h2 : (1 : ℝ) / 2 < 1 / Real.sqrt Real.pi := by simpa using hratio
  rw [h1, show 5 / (4 * Real.sqrt Real.pi) = (5 / 4) * (1 / Real.sqrt Real.pi) by ring]
  exact mul_le_mul_of_nonneg_left h2.le (by norm_num)

/-- Sharp `O(k^{-3/2})` decay bound for `2 ≤ k`:
`|legendreAbsEvenCoeff k| ≤ 1 / √(k^3 * π)`. -/
theorem abs_legendreAbsEvenCoeff_le {k : ℕ} (hk : 2 ≤ k) :
    |legendreAbsEvenCoeff k| ≤ 1 / Real.sqrt ((k : ℝ) ^ 3 * Real.pi) := by
  rw [abs_legendreAbsEvenCoeff_eq (by omega : 1 ≤ k)]
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hquad_pos : 0 < 4 * (k : ℝ) ^ 2 + 2 * (k : ℝ) - 2 := by nlinarith
  have hpoly_le : (4 * (k : ℝ) + 1) / (4 * (k : ℝ) ^ 2 + 2 * (k : ℝ) - 2) ≤ 1 / (k : ℝ) := by
    rw [div_le_div_iff₀ hquad_pos hk_pos]
    nlinarith
  have hratio_pos : 0 < ((2 * k - 1).doubleFactorial : ℝ) / ((2 * k).doubleFactorial : ℝ) :=
    div_pos (Nat.cast_pos.mpr (Nat.doubleFactorial_pos _))
      (Nat.cast_pos.mpr (Nat.doubleFactorial_pos _))
  have hratio_lt := doubleFactorial_ratio_lt_inv_sqrt_pi_mul (by omega : 1 ≤ k)
  have hprod : ((4 * (k : ℝ) + 1) / (4 * (k : ℝ) ^ 2 + 2 * (k : ℝ) - 2)) *
      (((2 * k - 1).doubleFactorial : ℝ) / ((2 * k).doubleFactorial : ℝ)) ≤
      (1 / (k : ℝ)) * (1 / Real.sqrt (Real.pi * (k : ℝ))) :=
    mul_le_mul hpoly_le hratio_lt.le hratio_pos.le (by positivity)
  have hsqrt_eq : (k : ℝ) * Real.sqrt (Real.pi * (k : ℝ)) =
      Real.sqrt ((k : ℝ) ^ 3 * Real.pi) := by
    conv_lhs => lhs; rw [← Real.sqrt_sq hk_pos.le]
    rw [← Real.sqrt_mul (sq_nonneg (k : ℝ))]
    congr 1
    ring
  rw [one_div_mul_one_div, hsqrt_eq] at hprod
  exact hprod

private lemma inv_mul_sqrt_le_two_mul_sub {k : ℕ} (hk : 2 ≤ k) :
    1 / ((k : ℝ) * Real.sqrt k) ≤ 2 * (1 / Real.sqrt (k - 1 : ℕ) - 1 / Real.sqrt k) := by
  let a : ℝ := Real.sqrt (k - 1 : ℕ)
  let b : ℝ := Real.sqrt (k : ℝ)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr hk1_pos
  have hb_pos : 0 < b := Real.sqrt_pos.mpr hk_pos
  have ha_sq : a ^ 2 = (k : ℝ) - 1 := by
    dsimp only [a]
    rw [Real.sq_sqrt hk1_pos.le, Nat.cast_sub (by omega), Nat.cast_one]
  have hb_sq : b ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
  have hab : a < b := by
    dsimp only [a, b]
    refine Real.sqrt_lt_sqrt hk1_pos.le ?_
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    linarith
  have hdiff : 2 * (1 / a - 1 / b) = 2 / (a * b * (a + b)) := by
    have hba_eq : b - a = 1 / (a + b) := by
      have hab_pos : 0 < a + b := by positivity
      rw [eq_div_iff hab_pos.ne']
      nlinarith [ha_sq, hb_sq]
    have hsub : 1 / a - 1 / b = (b - a) / (a * b) := by
      field_simp [ha_pos.ne', hb_pos.ne']
    rw [hsub, hba_eq]
    field_simp [ha_pos.ne', hb_pos.ne']
  have hden : a * b * (a + b) ≤ 2 * ((k : ℝ) * b) := by
    have h1 : a * b ≤ b * b := mul_le_mul_of_nonneg_right hab.le hb_pos.le
    have h2 : a + b ≤ 2 * b := by linarith
    have h3 : (a * b) * (a + b) ≤ (b * b) * (2 * b) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have h4 : (b * b) * (2 * b) = 2 * ((k : ℝ) * b) := by
      rw [← sq, hb_sq]
      ring
    exact h3.trans_eq h4
  have hab_sum_pos : 0 < a * b * (a + b) := by positivity
  have hkb_pos : 0 < 2 * ((k : ℝ) * b) := by positivity
  have hle : 2 / (2 * ((k : ℝ) * b)) ≤ 2 / (a * b * (a + b)) :=
    div_le_div_of_nonneg_left (by norm_num) hab_sum_pos hden
  have hleft : 1 / ((k : ℝ) * b) = 2 / (2 * ((k : ℝ) * b)) := by
    field_simp [hk_pos.ne', hb_pos.ne']
  change 1 / ((k : ℝ) * b) ≤ 2 * (1 / a - 1 / b)
  rw [hleft, hdiff]
  exact hle

private noncomputable def legendreAbsTailMajorant (m : ℕ) : ℝ :=
  2 / Real.sqrt (Real.pi * (m + 1 : ℕ))

private lemma legendreAbsTailMajorant_nonneg (m : ℕ) : 0 ≤ legendreAbsTailMajorant m := by
  dsimp only [legendreAbsTailMajorant]
  positivity

private lemma abs_legendreAbsEvenCoeff_add_two_le (m : ℕ) :
    |legendreAbsEvenCoeff (m + 2)| ≤
      legendreAbsTailMajorant m - legendreAbsTailMajorant (m + 1) := by
  have hle := abs_legendreAbsEvenCoeff_le (by omega : 2 ≤ m + 2)
  have htel := inv_mul_sqrt_le_two_mul_sub (by omega : 2 ≤ m + 2)
  rw [show m + 2 - 1 = m + 1 by omega] at htel
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hinv_pi_nn : 0 ≤ 1 / Real.sqrt Real.pi := by positivity
  have hsqrt_cube :
      1 / Real.sqrt (((m + 2 : ℕ) : ℝ) ^ 3 * Real.pi) =
        (1 / Real.sqrt Real.pi) * (1 / (((m + 2 : ℕ) : ℝ) * Real.sqrt (m + 2 : ℕ))) := by
    have hm2 : (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [one_div_mul_one_div, mul_comm (Real.sqrt Real.pi)]
    congr 1
    rw [show ((m + 2 : ℕ) : ℝ) ^ 3 * Real.pi =
        ((m + 2 : ℕ) : ℝ) ^ 2 * (((m + 2 : ℕ) : ℝ) * Real.pi) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hm2, Real.sqrt_mul hm2, mul_assoc]
  have hrhs :
      (1 / Real.sqrt Real.pi) *
          (2 * (1 / Real.sqrt (m + 1 : ℕ) - 1 / Real.sqrt (m + 2 : ℕ))) =
        legendreAbsTailMajorant m - legendreAbsTailMajorant (m + 1) := by
    dsimp only [legendreAbsTailMajorant]
    rw [Real.sqrt_mul Real.pi_pos.le, Real.sqrt_mul Real.pi_pos.le,
      show m + 1 + 1 = m + 2 by ring]
    ring
  calc
    |legendreAbsEvenCoeff (m + 2)|
        ≤ 1 / Real.sqrt (((m + 2 : ℕ) : ℝ) ^ 3 * Real.pi) := hle
    _ = (1 / Real.sqrt Real.pi) * (1 / (((m + 2 : ℕ) : ℝ) * Real.sqrt (m + 2 : ℕ))) :=
          hsqrt_cube
    _ ≤ (1 / Real.sqrt Real.pi) *
          (2 * (1 / Real.sqrt (m + 1 : ℕ) - 1 / Real.sqrt (m + 2 : ℕ))) :=
          mul_le_mul_of_nonneg_left htel hinv_pi_nn
    _ = legendreAbsTailMajorant m - legendreAbsTailMajorant (m + 1) := hrhs

/-- Absolute summability of the even Fourier–Legendre coefficients of `|x|`. -/
theorem summable_abs_legendreAbsEvenCoeff :
    Summable (fun k : ℕ ↦ |legendreAbsEvenCoeff k|) := by
  have hshift : Summable (fun m : ℕ ↦ |legendreAbsEvenCoeff (m + 2)|) := by
    refine summable_of_sum_range_le (c := legendreAbsTailMajorant 0)
      (fun m ↦ abs_nonneg _) (fun N ↦ ?_)
    calc
      ∑ m ∈ Finset.range N, |legendreAbsEvenCoeff (m + 2)|
          ≤ ∑ m ∈ Finset.range N,
              (legendreAbsTailMajorant m - legendreAbsTailMajorant (m + 1)) :=
            Finset.sum_le_sum fun m _ ↦ abs_legendreAbsEvenCoeff_add_two_le m
      _ = legendreAbsTailMajorant 0 - legendreAbsTailMajorant N :=
            Finset.sum_range_sub' legendreAbsTailMajorant N
      _ ≤ legendreAbsTailMajorant 0 :=
            sub_le_self _ (legendreAbsTailMajorant_nonneg N)
  exact (summable_nat_add_iff 2).mp hshift

/-- Summability of the even Fourier–Legendre coefficients of `|x|`. -/
theorem summable_legendreAbsEvenCoeff : Summable legendreAbsEvenCoeff :=
  Summable.of_abs summable_abs_legendreAbsEvenCoeff

/-- Exact `O(K^{-1/2})` tail bound on `∑' j, |c_{2(j + K + 1)}|` for `1 ≤ K`:
`∑' j, |legendreAbsEvenCoeff (j + K + 1)| ≤ 2 / √(π * K)`. -/
theorem tsum_abs_legendreAbsEvenCoeff_tail_le {K : ℕ} (hK : 1 ≤ K) :
    (∑' j : ℕ, |legendreAbsEvenCoeff (j + K + 1)|) ≤ 2 / Real.sqrt (Real.pi * K) := by
  obtain ⟨K₀, rfl⟩ := Nat.exists_eq_add_of_le' hK
  have hshift : Summable (fun j : ℕ ↦ |legendreAbsEvenCoeff (j + (K₀ + 1) + 1)|) := by
    have h := (summable_nat_add_iff (K₀ + 2)).mpr summable_abs_legendreAbsEvenCoeff
    refine h.congr fun j ↦ ?_
    rw [show j + (K₀ + 2) = j + (K₀ + 1) + 1 by omega]
  have hrange : ∀ N : ℕ,
      ∑ j ∈ Finset.range N, |legendreAbsEvenCoeff (j + (K₀ + 1) + 1)| ≤
        2 / Real.sqrt (Real.pi * ((K₀ + 1 : ℕ) : ℝ)) := by
    intro N
    calc
      ∑ j ∈ Finset.range N, |legendreAbsEvenCoeff (j + (K₀ + 1) + 1)|
          = ∑ j ∈ Finset.range N, |legendreAbsEvenCoeff ((j + K₀) + 2)| := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [show j + (K₀ + 1) + 1 = (j + K₀) + 2 by omega]
      _ ≤ ∑ j ∈ Finset.range N,
            (legendreAbsTailMajorant (j + K₀) - legendreAbsTailMajorant ((j + 1) + K₀)) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [show (j + 1) + K₀ = (j + K₀) + 1 by omega]
            exact abs_legendreAbsEvenCoeff_add_two_le (j + K₀)
      _ = legendreAbsTailMajorant K₀ - legendreAbsTailMajorant (N + K₀) := by
            simpa only [zero_add] using
              Finset.sum_range_sub' (fun j ↦ legendreAbsTailMajorant (j + K₀)) N
      _ ≤ legendreAbsTailMajorant K₀ :=
            sub_le_self _ (legendreAbsTailMajorant_nonneg (N + K₀))
      _ = 2 / Real.sqrt (Real.pi * ((K₀ + 1 : ℕ) : ℝ)) := rfl
  exact hshift.tsum_le_of_sum_range_le hrange

end DecayBounds

/-! ### 4. Uniform and Pointwise Legendre Series Convergence on `[-1, 1]` -/

section SeriesConvergence

/-- Pointwise summability of the Legendre series `∑' k, c_{2k} * P_{2k}(x)` for `x ∈ [-1, 1]`. -/
theorem summable_legendreAbsEvenCoeff_mul_aeval {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    Summable (fun k : ℕ ↦ legendreAbsEvenCoeff k * aeval x (legendre (2 * k))) := by
  refine Summable.of_norm_bounded summable_abs_legendreAbsEvenCoeff fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_aeval_legendre_le_one (2 * k) hx)

/-- Uniform convergence on `[-1, 1]` of the partial sums `∑ k ∈ range N, c_{2k} * P_{2k}(x)`
to the infinite series `∑' k, c_{2k} * P_{2k}(x)`. -/
theorem tendstoUniformlyOn_legendreAbsEvenCoeff :
    TendstoUniformlyOn
      (fun N : ℕ ↦ fun x : ℝ ↦
        ∑ k ∈ Finset.range N, legendreAbsEvenCoeff k * aeval x (legendre (2 * k)))
      (fun x : ℝ ↦ ∑' k : ℕ, legendreAbsEvenCoeff k * aeval x (legendre (2 * k)))
      Filter.atTop (Set.Icc (-1 : ℝ) 1) := by
  refine tendstoUniformlyOn_tsum_nat summable_abs_legendreAbsEvenCoeff fun k x hx ↦ ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_aeval_legendre_le_one (2 * k) hx)

/-- Continuity of the Legendre series sum `x ↦ ∑' k, c_{2k} * P_{2k}(x)` on `[-1, 1]`. -/
theorem continuousOn_tsum_legendreAbsEvenCoeff :
    ContinuousOn
      (fun x : ℝ ↦ ∑' k : ℕ, legendreAbsEvenCoeff k * aeval x (legendre (2 * k)))
      (Set.Icc (-1 : ℝ) 1) := by
  refine continuousOn_tsum
    (fun k ↦ (continuous_const.mul (continuous_aeval_legendre (2 * k))).continuousOn)
    summable_abs_legendreAbsEvenCoeff fun k x hx ↦ ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_aeval_legendre_le_one (2 * k) hx)

private lemma integral_tsum_legendreAbsEvenCoeff_mul (m : ℕ) :
    ∫ x in (-1 : ℝ)..1,
        (∑' k : ℕ, legendreAbsEvenCoeff k * aeval x (legendre (2 * k))) *
          aeval x (legendre m) =
      ∫ x in (-1 : ℝ)..1, |x| * aeval x (legendre m) := by
  let g : ℝ → ℝ := fun x ↦ ∑' k : ℕ, legendreAbsEvenCoeff k * aeval x (legendre (2 * k))
  let S : ℕ → ℝ → ℝ := fun N x ↦
    ∑ k ∈ Finset.range N, legendreAbsEvenCoeff k * aeval x (legendre (2 * k))
  have hg_int : IntervalIntegrable (fun x : ℝ ↦ g x * aeval x (legendre m)) volume (-1) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact (continuousOn_tsum_legendreAbsEvenCoeff.mul
      (continuous_aeval_legendre m).continuousOn).integrableOn_Icc
  have hS_tendsto : Filter.Tendsto
      (fun N : ℕ ↦ ∫ x in (-1 : ℝ)..1, S N x * aeval x (legendre m))
      Filter.atTop (𝓝 (∫ x in (-1 : ℝ)..1, g x * aeval x (legendre m))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have ht := Metric.tendstoUniformlyOn_iff.mp tendstoUniformlyOn_legendreAbsEvenCoeff (ε / 4)
      (by positivity)
    rw [Filter.eventually_atTop] at ht
    obtain ⟨N₀, hN₀⟩ := ht
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have hSN_int : IntervalIntegrable (fun x : ℝ ↦ S N x * aeval x (legendre m)) volume (-1) 1 :=
      ((continuous_finsetSum _ fun k _ ↦
        continuous_const.mul (continuous_aeval_legendre (2 * k))).mul
        (continuous_aeval_legendre m)).intervalIntegrable (-1) 1
    rw [Real.dist_eq, ← intervalIntegral.integral_sub hSN_int hg_int]
    have hsub_fun : (fun x : ℝ ↦ S N x * aeval x (legendre m) - g x * aeval x (legendre m)) =
        fun x : ℝ ↦ (S N x - g x) * aeval x (legendre m) := by
      ext x; ring
    rw [hsub_fun]
    have hnorm :
        ‖∫ x in (-1 : ℝ)..1, (S N x - g x) * aeval x (legendre m)‖ ≤
          (ε / 4) * |(1 : ℝ) - (-1 : ℝ)| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
      rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
      have hxIcc : x ∈ Set.Icc (-1 : ℝ) 1 := Set.Ioc_subset_Icc_self hx
      have hdist : |S N x - g x| < ε / 4 := by
        rw [← Real.dist_eq, dist_comm]
        exact hN₀ N hN x hxIcc
      rw [Real.norm_eq_abs, abs_mul]
      calc
        |S N x - g x| * |aeval x (legendre m)|
            ≤ (ε / 4) * 1 :=
              mul_le_mul hdist.le (abs_aeval_legendre_le_one m hxIcc) (abs_nonneg _) (by positivity)
        _ = ε / 4 := mul_one _
    rw [Real.norm_eq_abs] at hnorm
    have h2 : |(1 : ℝ) - (-1 : ℝ)| = 2 := by norm_num
    rw [h2] at hnorm
    linarith
  have hS_eval : ∀ N : ℕ,
      ∫ x in (-1 : ℝ)..1, S N x * aeval x (legendre m) =
        ∑ k ∈ Finset.range N, legendreAbsEvenCoeff k *
          (if 2 * k = m then 2 / (2 * (m : ℝ) + 1) else 0) := by
    intro N
    have hfun : (fun x : ℝ ↦ S N x * aeval x (legendre m)) =
        fun x : ℝ ↦ ∑ k ∈ Finset.range N,
          legendreAbsEvenCoeff k * (aeval x (legendre (2 * k)) * aeval x (legendre m)) := by
      ext x
      dsimp only [S]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hfun]
    rw [intervalIntegral.integral_finsetSum
      (f := fun k x ↦
        legendreAbsEvenCoeff k * (aeval x (legendre (2 * k)) * aeval x (legendre m)))
      fun k _ ↦ (((continuous_aeval_legendre (2 * k)).mul
        (continuous_aeval_legendre m)).const_mul _).intervalIntegrable (-1) 1]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, integral_aeval_legendre_mul (2 * k) m]
  have h_eq_lim : Filter.Tendsto
      (fun N : ℕ ↦ ∫ x in (-1 : ℝ)..1, S N x * aeval x (legendre m))
      Filter.atTop (𝓝 (∫ x in (-1 : ℝ)..1, |x| * aeval x (legendre m))) := by
    simp_rw [hS_eval]
    rcases Nat.even_or_odd m with ⟨j, hj⟩ | ⟨j, rfl⟩
    · have hm : m = 2 * j := by omega
      rw [hm, integral_abs_mul_aeval_legendre_two_mul j]
      have hev : ∀ᶠ N in Filter.atTop,
          (∑ k ∈ Finset.range N, legendreAbsEvenCoeff k *
            (if 2 * k = 2 * j then 2 / (2 * ((2 * j : ℕ) : ℝ) + 1) else 0)) =
            (2 / (4 * (j : ℝ) + 1)) * legendreAbsEvenCoeff j := by
        rw [Filter.eventually_atTop]
        refine ⟨j + 1, fun N hN ↦ ?_⟩
        rw [Finset.sum_eq_single j]
        · simp only [↓reduceIte]
          push_cast
          ring
        · intro k _ hkj
          have hne : 2 * k ≠ 2 * j := by omega
          simp [hne]
        · intro hjN
          exact absurd (Finset.mem_range.mpr (by omega)) hjN
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    · rw [integral_abs_mul_aeval_legendre_odd j]
      have hzero : ∀ N : ℕ,
          (∑ k ∈ Finset.range N, legendreAbsEvenCoeff k *
            (if 2 * k = 2 * j + 1 then 2 / (2 * ((2 * j + 1 : ℕ) : ℝ) + 1) else 0)) = 0 := by
        intro N
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hne : 2 * k ≠ 2 * j + 1 := by omega
        simp [hne]
      simp_rw [hzero]
      exact tendsto_const_nhds
  exact tendsto_nhds_unique hS_tendsto h_eq_lim

private lemma integral_diff_mul_poly_eq_zero :
    ∀ d : ℕ, ∀ p : ℝ[X], p.natDegree ≤ d →
      ∫ x in (-1 : ℝ)..1,
        (|x| - ∑' k : ℕ, legendreAbsEvenCoeff k * aeval x (legendre (2 * k))) * p.eval x = 0 := by
  let f : ℝ → ℝ := fun x ↦
    |x| - ∑' k : ℕ, legendreAbsEvenCoeff k * aeval x (legendre (2 * k))
  have hf_cont : ContinuousOn f (Set.Icc (-1 : ℝ) 1) :=
    continuous_abs.continuousOn.sub continuousOn_tsum_legendreAbsEvenCoeff
  have hf_int (q : ℝ[X]) :
      IntervalIntegrable (fun x : ℝ ↦ f x * q.eval x) volume (-1) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact (hf_cont.mul q.continuous.continuousOn).integrableOn_Icc
  have hf_leg_int (m : ℕ) :
      IntervalIntegrable (fun x : ℝ ↦ f x * aeval x (legendre m)) volume (-1) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact (hf_cont.mul (continuous_aeval_legendre m).continuousOn).integrableOn_Icc
  have hf_leg (m : ℕ) : ∫ x in (-1 : ℝ)..1, f x * aeval x (legendre m) = 0 := by
    have hsplit : (fun x : ℝ ↦ f x * aeval x (legendre m)) =
        fun x : ℝ ↦ |x| * aeval x (legendre m) -
          (∑' k : ℕ, legendreAbsEvenCoeff k * aeval x (legendre (2 * k))) *
            aeval x (legendre m) := by
      ext x; dsimp only [f]; ring
    have hi1 : IntervalIntegrable (fun x : ℝ ↦ |x| * aeval x (legendre m)) volume (-1) 1 :=
      (continuous_abs.mul (continuous_aeval_legendre m)).intervalIntegrable (-1) 1
    have hi2 : IntervalIntegrable (fun x : ℝ ↦
        (∑' k : ℕ, legendreAbsEvenCoeff k * aeval x (legendre (2 * k))) *
          aeval x (legendre m)) volume (-1) 1 := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact (continuousOn_tsum_legendreAbsEvenCoeff.mul
        (continuous_aeval_legendre m).continuousOn).integrableOn_Icc
    rw [hsplit, intervalIntegral.integral_sub hi1 hi2,
      integral_tsum_legendreAbsEvenCoeff_mul m, sub_self]
  intro d
  induction d with
  | zero =>
    intro p hp
    have hp_eq : p = C (p.coeff 0) := eq_C_of_natDegree_le_zero hp
    have hfun : (fun x : ℝ ↦ f x * p.eval x) =
        fun x : ℝ ↦ p.coeff 0 * (f x * aeval x (legendre 0)) := by
      ext x
      conv_lhs => rw [hp_eq]
      simp only [eval_C, legendre_zero, map_one, mul_one]
      ring
    rw [hfun, intervalIntegral.integral_const_mul, hf_leg 0, mul_zero]
  | succ d ih =>
    intro p hp
    rcases le_or_gt p.natDegree d with hle | hgt
    · exact ih p hle
    · have hn : p.natDegree = d + 1 := by omega
      let n := p.natDegree
      have hlc_pos : (0 : ℝ) < ((legendre n).leadingCoeff : ℝ) :=
        Rat.cast_pos.mpr (leadingCoeff_legendre_pos n)
      let c : ℝ := p.leadingCoeff / ((legendre n).leadingCoeff : ℝ)
      let q : ℝ[X] := p - C c * (legendre n).map (algebraMap ℚ ℝ)
      have hleg_deg : ((legendre n).map (algebraMap ℚ ℝ)).natDegree = n :=
        natDegree_map_legendre n
      have hq_le : q.natDegree ≤ n :=
        (natDegree_sub_le _ _).trans (max_le le_rfl ((natDegree_C_mul_le _ _).trans hleg_deg.le))
      have hq_coeff : q.coeff n = 0 := by
        dsimp only [q, c]
        have hlc_eq : (legendre n).coeff n = (legendre n).leadingCoeff := by
          rw [leadingCoeff, natDegree_legendre n]
        have hp_eq : p.coeff n = p.leadingCoeff := rfl
        rw [coeff_sub, coeff_C_mul, coeff_map, eq_ratCast, hlc_eq, hp_eq,
          div_mul_cancel₀ _ hlc_pos.ne', sub_self]
      have hq_deg : q.natDegree ≤ d := by
        by_cases hq0 : q = 0
        · simp [hq0]
        · have hne : q.natDegree ≠ n := fun heq ↦
            leadingCoeff_ne_zero.mpr hq0 (by rw [leadingCoeff, heq]; exact hq_coeff)
          omega
      have hp_split : (fun x : ℝ ↦ f x * p.eval x) =
          fun x : ℝ ↦ f x * q.eval x + c * (f x * aeval x (legendre n)) := by
        ext x
        dsimp only [q]
        rw [eval_sub, eval_mul, eval_C, eval_map, ← aeval_def]
        ring
      rw [hp_split, intervalIntegral.integral_add (hf_int q) ((hf_leg_int n).const_mul c),
        ih q hq_deg, zero_add, intervalIntegral.integral_const_mul, hf_leg n, mul_zero]

/-- Pointwise convergence of the even Legendre series to `|x|` for all `x ∈ [-1, 1]`. -/
theorem tsum_legendreAbsEvenCoeff_mul_aeval {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (∑' k : ℕ, legendreAbsEvenCoeff k * aeval x (legendre (2 * k))) = |x| := by
  let f : ℝ → ℝ := fun t ↦
    |t| - ∑' k : ℕ, legendreAbsEvenCoeff k * aeval t (legendre (2 * k))
  have hf_cont : ContinuousOn f (Set.Icc (-1 : ℝ) 1) :=
    continuous_abs.continuousOn.sub continuousOn_tsum_legendreAbsEvenCoeff
  have hf_sq_int : IntervalIntegrable (fun t : ℝ ↦ f t ^ 2) volume (-1) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact (hf_cont.pow 2).integrableOn_Icc
  obtain ⟨M, hM_pos, hM_bound⟩ :
      ∃ M : ℝ, 0 < M ∧ ∀ t ∈ Set.Icc (-1 : ℝ) 1, |f t| ≤ M := by
    obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont
    refine ⟨max M₀ 1, by positivity, fun t ht ↦ ?_⟩
    exact (Real.norm_eq_abs _ ▸ hM₀ t ht).trans (le_max_left _ _)
  have hint_sq_le_zero : ∫ t in (-1 : ℝ)..1, f t ^ 2 ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    let δ : ℝ := ε / (4 * M)
    have hδ_pos : 0 < δ := by positivity
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 f hf_cont δ hδ_pos
    have horth : ∫ t in (-1 : ℝ)..1, f t * p.eval t = 0 :=
      integral_diff_mul_poly_eq_zero p.natDegree p le_rfl
    have hf_mul_p_int : IntervalIntegrable (fun t : ℝ ↦ f t * p.eval t) volume (-1) 1 := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact (hf_cont.mul p.continuous.continuousOn).integrableOn_Icc
    have hf_diff_int :
        IntervalIntegrable (fun t : ℝ ↦ f t * (f t - p.eval t)) volume (-1) 1 := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact (hf_cont.mul (hf_cont.sub p.continuous.continuousOn)).integrableOn_Icc
    have hsub_eq : ∫ t in (-1 : ℝ)..1, f t ^ 2 =
        ∫ t in (-1 : ℝ)..1, f t * (f t - p.eval t) := by
      have hfun : (fun t : ℝ ↦ f t * (f t - p.eval t)) =
          fun t : ℝ ↦ f t ^ 2 - f t * p.eval t := by
        ext t; ring
      rw [hfun, intervalIntegral.integral_sub hf_sq_int hf_mul_p_int, horth, sub_zero]
    have hmono : ∫ t in (-1 : ℝ)..1, f t * (f t - p.eval t) ≤
        ∫ _ in (-1 : ℝ)..1, M * δ := by
      refine intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
        hf_diff_int intervalIntegrable_const fun t ht ↦ ?_
      have h1 : f t * (f t - p.eval t) ≤ |f t| * |p.eval t - f t| := by
        rw [abs_sub_comm (p.eval t) (f t), ← abs_mul]
        exact le_abs_self _
      have h2 : |f t| * |p.eval t - f t| ≤ M * δ :=
        mul_le_mul (hM_bound t ht) (hp t ht).le (abs_nonneg _) hM_pos.le
      exact h1.trans h2
    have hconst : ∫ _ in (-1 : ℝ)..1, M * δ = ε / 2 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      dsimp only [δ]
      field_simp [hM_pos.ne']
      ring
    linarith
  by_contra hne
  have hfx_ne : f x ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hint_pos : 0 < ∫ t in (-1 : ℝ)..1, f t ^ 2 :=
    intervalIntegral.integral_pos (by norm_num : (-1 : ℝ) < 1) (hf_cont.pow 2)
      (fun t _ ↦ sq_nonneg (f t)) ⟨x, hx, sq_pos_of_ne_zero hfx_ne⟩
  linarith

/-- `HasSum` form of the even Legendre series expansion of `|x|` on `[-1, 1]`. -/
theorem hasSum_legendreAbsEvenCoeff_mul_aeval {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun k : ℕ ↦ legendreAbsEvenCoeff k * aeval x (legendre (2 * k))) |x| := by
  rw [← tsum_legendreAbsEvenCoeff_mul_aeval hx]
  exact (summable_legendreAbsEvenCoeff_mul_aeval hx).hasSum

/-- Uniform convergence on `[-1, 1]` of the Legendre partial sums to `abs`. -/
theorem tendstoUniformlyOn_legendreAbsEvenCoeff_abs :
    TendstoUniformlyOn
      (fun N : ℕ ↦ fun x : ℝ ↦
        ∑ k ∈ Finset.range N, legendreAbsEvenCoeff k * aeval x (legendre (2 * k)))
      abs Filter.atTop (Set.Icc (-1 : ℝ) 1) :=
  tendstoUniformlyOn_legendreAbsEvenCoeff.congr_right
    fun _ hx ↦ tsum_legendreAbsEvenCoeff_mul_aeval hx

/-- Pointwise summability of the full-index Legendre series `∑' n, c_n * P_n(x)` on `[-1, 1]`. -/
theorem summable_legendreAbsCoeff_mul_aeval {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    Summable (fun n : ℕ ↦ legendreAbsCoeff n * aeval x (legendre n)) := by
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) :=
    fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left two_pos h
  rw [← hinj.summable_iff]
  · refine (summable_legendreAbsEvenCoeff_mul_aeval hx).congr fun k ↦ ?_
    simp [legendreAbsCoeff_two_mul]
  · intro n hn
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact absurd ⟨k, two_mul k⟩ hn
    · rw [legendreAbsCoeff_two_mul_add_one, zero_mul]

/-- `HasSum` form of the full-index Legendre series expansion of `|x|` on `[-1, 1]`. -/
theorem hasSum_legendreAbsCoeff_mul_aeval {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun n : ℕ ↦ legendreAbsCoeff n * aeval x (legendre n)) |x| := by
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) :=
    fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left two_pos h
  rw [← hinj.hasSum_iff]
  · refine (hasSum_legendreAbsEvenCoeff_mul_aeval hx).congr fun k ↦ ?_
    simp [legendreAbsCoeff_two_mul]
  · intro n hn
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact absurd ⟨k, two_mul k⟩ hn
    · rw [legendreAbsCoeff_two_mul_add_one, zero_mul]

/-- Pointwise `tsum` identity `∑' n, legendreAbsCoeff n * aeval x (legendre n) = |x|` for
`x ∈ [-1, 1]`. -/
theorem tsum_legendreAbsCoeff_mul_aeval {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (∑' n : ℕ, legendreAbsCoeff n * aeval x (legendre n)) = |x| :=
  (hasSum_legendreAbsCoeff_mul_aeval hx).tsum_eq

end SeriesConvergence

/-! ### 5. Concrete Benchmarks, Tail Bounds, and Off-Interval Divergence -/

section ConcreteWitnesses

/-- Concrete benchmark values for the first three nonzero Fourier–Legendre coefficients of `|x|`:
`c_0 = 1 / 2`, `c_2 = 5 / 8`, and `c_4 = -3 / 16`. -/
theorem legendreAbsEvenCoeff_witness_values :
    legendreAbsCoeff 0 = 1 / 2 ∧
      legendreAbsCoeff 2 = 5 / 8 ∧
      legendreAbsCoeff 4 = -3 / 16 := by
  simp

/-- Concrete truncation tail bound at `K = 6` (`j + 6 + 1 ≥ 7`):
`∑' j, |legendreAbsEvenCoeff (j + 6 + 1)| < 1 / 2`. -/
theorem tsum_abs_legendreAbsEvenCoeff_tail_six_lt_half :
    (∑' j : ℕ, |legendreAbsEvenCoeff (j + 6 + 1)|) < 1 / 2 := by
  have hle := tsum_abs_legendreAbsEvenCoeff_tail_le (by omega : 1 ≤ 6)
  have hpi : (16 : ℝ) < Real.pi * (6 : ℕ) := by
    have h3 := Real.pi_gt_d2
    norm_num
    linarith
  have hsqrt : (4 : ℝ) < Real.sqrt (Real.pi * (6 : ℕ)) := by
    have h4 : (4 : ℝ) = Real.sqrt 16 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]
    exact Real.sqrt_lt_sqrt (by norm_num) hpi
  have hdiv : 2 / Real.sqrt (Real.pi * (6 : ℕ)) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  exact lt_of_le_of_lt hle hdiv

/-- Off-interval evaluation witness at `x = 2`: `aeval 2 (legendre 2) = 11 / 2` (exceeding `1`).
-/
theorem aeval_two_legendre_two : aeval (2 : ℝ) (legendre 2) = 11 / 2 := by
  rw [legendre_two]
  simp only [map_sub, map_mul, map_pow, aeval_C, aeval_X, map_div₀, map_ofNat, map_one]
  norm_num

private lemma doubleFactorial_ratio_ge_inv_two_mul :
    ∀ k : ℕ, 1 ≤ k →
      1 / (2 * (k : ℝ)) ≤ ((2 * k - 1).doubleFactorial : ℝ) / ((2 * k).doubleFactorial : ℝ) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hodd : ((2 * (k + 1) - 1).doubleFactorial : ℝ) =
        (2 * (k : ℝ) + 1) * ((2 * k - 1).doubleFactorial : ℝ) := by
      rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, Nat.doubleFactorial_add_one (2 * k)]
      push_cast
      ring
    have heven : ((2 * (k + 1)).doubleFactorial : ℝ) =
        (2 * (k : ℝ) + 2) * ((2 * k).doubleFactorial : ℝ) := by
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, Nat.doubleFactorial_add_two (2 * k)]
      push_cast
      ring
    rw [hodd, heven]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hstep :
        1 / (2 * ((k + 1 : ℕ) : ℝ)) ≤
          ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) * (1 / (2 * (k : ℝ))) := by
      rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast
      nlinarith
    have hmul :
        ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) * (1 / (2 * (k : ℝ))) ≤
          ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) *
            (((2 * k - 1).doubleFactorial : ℝ) / ((2 * k).doubleFactorial : ℝ)) :=
      mul_le_mul_of_nonneg_left ih (by positivity)
    have hden : ((2 * k).doubleFactorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
    have h2k2 : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
    refine hstep.trans (hmul.trans_eq ?_)
    field_simp [h2k2, hden]

private lemma three_pow_le_aeval_two_legendre_succ :
    ∀ n : ℕ, 1 ≤ n →
      (3 : ℝ) ^ n ≤ aeval (2 : ℝ) (legendre (n + 1)) ∧
        3 * aeval (2 : ℝ) (legendre (n + 1)) ≤ aeval (2 : ℝ) (legendre (n + 2)) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    have h1 : aeval (2 : ℝ) (legendre 1) = 2 := by
      rw [legendre_one, aeval_X]
    have h2 : aeval (2 : ℝ) (legendre 2) = 11 / 2 := aeval_two_legendre_two
    have hrec1 := aeval_legendre_mul_add_two 1 (2 : ℝ)
    have h3 : aeval (2 : ℝ) (legendre 3) = 17 := by
      push_cast at hrec1
      rw [h1, h2] at hrec1
      linarith
    simp only [pow_one]
    rw [h2, h3]
    norm_num
  | succ n hn ih =>
    rcases ih with ⟨hpow, hstep⟩
    have hpos1 : 0 < aeval (2 : ℝ) (legendre (n + 1)) := lt_of_lt_of_le (by positivity) hpow
    have hpos2 : 0 < aeval (2 : ℝ) (legendre (n + 2)) := by linarith
    refine ⟨?_, ?_⟩
    · rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left hpow (by norm_num)).trans hstep
    · have hrec := aeval_legendre_mul_add_two (n + 1) (2 : ℝ)
      have hn3 : (0 : ℝ) < (n : ℝ) + 3 := by positivity
      have hmul :
          ((n : ℝ) + 3) * (3 * aeval (2 : ℝ) (legendre (n + 2))) ≤
            ((n : ℝ) + 3) * aeval (2 : ℝ) (legendre (n + 3)) := by
        have heq : ((n : ℝ) + 3) * aeval (2 : ℝ) (legendre (n + 3)) =
            (2 * (n : ℝ) + 5) * 2 * aeval (2 : ℝ) (legendre (n + 2)) -
              ((n : ℝ) + 2) * aeval (2 : ℝ) (legendre (n + 1)) := by
          push_cast at hrec ⊢
          linear_combination hrec
        rw [heq]
        have h1 : ((n : ℝ) + 2) * (3 * aeval (2 : ℝ) (legendre (n + 1))) ≤
            ((n : ℝ) + 2) * aeval (2 : ℝ) (legendre (n + 2)) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
        have h2 : (0 : ℝ) ≤ (n : ℝ) * aeval (2 : ℝ) (legendre (n + 2)) :=
          mul_nonneg (Nat.cast_nonneg n) hpos2.le
        linarith
      exact le_of_mul_le_mul_left hmul hn3

/-- Off-interval divergence witness: at `x = 2 ∉ [-1, 1]`, the Legendre series
`∑' k, legendreAbsEvenCoeff k * aeval 2 (legendre (2 * k))` diverges. -/
theorem not_summable_legendreAbsEvenCoeff_mul_aeval_two :
    ¬ Summable (fun k : ℕ ↦ legendreAbsEvenCoeff k * aeval (2 : ℝ) (legendre (2 * k))) := by
  intro hsum
  have htend := hsum.tendsto_atTop_zero
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨K, hK⟩ := htend 1 zero_lt_one
  let k : ℕ := max K 3
  have hkK : K ≤ k := le_max_left K 3
  have hk3 : 3 ≤ k := le_max_right K 3
  have hlt := hK k hkK
  rw [dist_zero_right, Real.norm_eq_abs, abs_mul] at hlt
  have hcoeff_ge :
      (4 * (k : ℝ) + 1) / (2 * (k : ℝ) * (2 * (k : ℝ) - 1) * (2 * (k : ℝ) + 2)) ≤
        |legendreAbsEvenCoeff k| := by
    rw [abs_legendreAbsEvenCoeff_eq (by omega : 1 ≤ k)]
    have hrat := doubleFactorial_ratio_ge_inv_two_mul k (by omega : 1 ≤ k)
    have h4k1 : 0 ≤ (4 * (k : ℝ) + 1) / (4 * (k : ℝ) ^ 2 + 2 * (k : ℝ) - 2) := by
      have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
      have hden : 0 < 4 * (k : ℝ) ^ 2 + 2 * (k : ℝ) - 2 := by nlinarith
      positivity
    have hmul := mul_le_mul_of_nonneg_left hrat h4k1
    refine le_trans ?_ hmul
    have hden_eq :
        (4 * (k : ℝ) ^ 2 + 2 * (k : ℝ) - 2) * (2 * (k : ℝ)) =
          2 * (k : ℝ) * (2 * (k : ℝ) - 1) * (2 * (k : ℝ) + 2) := by ring
    rw [div_mul_div_comm, mul_one, hden_eq]
  have hleg_ge : (3 : ℝ) ^ (2 * k - 1) ≤ |aeval (2 : ℝ) (legendre (2 * k))| := by
    have hpow := (three_pow_le_aeval_two_legendre_succ (2 * k - 1) (by omega)).1
    rw [show 2 * k - 1 + 1 = 2 * k by omega] at hpow
    exact hpow.trans (le_abs_self _)
  have hpow_ge :
      ∀ n : ℕ, 3 ≤ n →
        2 * (n : ℝ) * (2 * (n : ℝ) - 1) * (2 * (n : ℝ) + 2) ≤
          (4 * (n : ℝ) + 1) * (3 : ℝ) ^ (2 * n - 1) := by
    intro n hn3
    induction n, hn3 using Nat.le_induction with
    | base => norm_num
    | succ n hn3 ih =>
      have hn_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      have h3pow : (3 : ℝ) ^ (2 * (n + 1) - 1) = 9 * (3 : ℝ) ^ (2 * n - 1) := by
        rw [show 2 * (n + 1) - 1 = (2 * n - 1) + 2 by omega, pow_add]
        norm_num
        rw [mul_comm]
      have h4n : 4 * (n : ℝ) + 1 ≤ 4 * ((n + 1 : ℕ) : ℝ) + 1 := by
        push_cast; linarith
      have h9 :
          9 * (2 * (n : ℝ) * (2 * (n : ℝ) - 1) * (2 * (n : ℝ) + 2)) ≤
            (4 * ((n + 1 : ℕ) : ℝ) + 1) * (3 : ℝ) ^ (2 * (n + 1) - 1) := by
        rw [h3pow]
        calc
          9 * (2 * (n : ℝ) * (2 * (n : ℝ) - 1) * (2 * (n : ℝ) + 2))
              ≤ 9 * ((4 * (n : ℝ) + 1) * (3 : ℝ) ^ (2 * n - 1)) :=
                mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = (4 * (n : ℝ) + 1) * (9 * (3 : ℝ) ^ (2 * n - 1)) := by ring
          _ ≤ (4 * ((n + 1 : ℕ) : ℝ) + 1) * (9 * (3 : ℝ) ^ (2 * n - 1)) :=
                mul_le_mul_of_nonneg_right h4n (by positivity)
      have hpoly :
          2 * ((n + 1 : ℕ) : ℝ) * (2 * ((n + 1 : ℕ) : ℝ) - 1) *
              (2 * ((n + 1 : ℕ) : ℝ) + 2) ≤
            9 * (2 * (n : ℝ) * (2 * (n : ℝ) - 1) * (2 * (n : ℝ) + 2)) := by
        push_cast
        nlinarith [sq_nonneg (n : ℝ)]
      exact hpoly.trans h9
  have hden_pos : 0 < 2 * (k : ℝ) * (2 * (k : ℝ) - 1) * (2 * (k : ℝ) + 2) := by
    have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
    have h1 : 0 < 2 * (k : ℝ) - 1 := by linarith
    have h2 : 0 < 2 * (k : ℝ) + 2 := by linarith
    positivity
  have hge_one : 1 ≤ |legendreAbsEvenCoeff k| * |aeval (2 : ℝ) (legendre (2 * k))| := by
    have hmul1 :
        ((4 * (k : ℝ) + 1) / (2 * (k : ℝ) * (2 * (k : ℝ) - 1) * (2 * (k : ℝ) + 2))) *
            (3 : ℝ) ^ (2 * k - 1) ≤
          |legendreAbsEvenCoeff k| * |aeval (2 : ℝ) (legendre (2 * k))| :=
      mul_le_mul hcoeff_ge hleg_ge (by positivity) (abs_nonneg _)
    have hmul2 : 1 ≤
        ((4 * (k : ℝ) + 1) / (2 * (k : ℝ) * (2 * (k : ℝ) - 1) * (2 * (k : ℝ) + 2))) *
          (3 : ℝ) ^ (2 * k - 1) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos, one_mul]
      exact hpow_ge k hk3
    exact hmul2.trans hmul1
  linarith

end ConcreteWitnesses

end Polynomial
