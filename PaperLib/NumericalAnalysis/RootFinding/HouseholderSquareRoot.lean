module

public import PaperLib.Analysis.OrthogonalPolynomials.SignedChebyshev
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Higher-Order Householder Iteration for Square Roots and Signed Chebyshev Polynomials

Develops the arbitrary-order Householder rational iteration for `f(x) = x^2 - N`, its closed-form
expressions in terms of Chebyshev polynomials of all four kinds, and its algebraic equivalence with
parity-signed Chebyshev evaluation on generalized Pell solutions, all verified under standard Lean
axioms.

## Main declarations

* Derivative denominator and numerator polynomials:
  `NumericalAnalysis.householderDenPoly`, `NumericalAnalysis.householderNumPoly`,
  `NumericalAnalysis.householderDenPolyX`, `NumericalAnalysis.eval_householderDenPolyX`,
  `NumericalAnalysis.householderDenPolyX_deriv`, `NumericalAnalysis.x_mul_denPoly_sub_eq_numPoly`,
  `NumericalAnalysis.householderDenPoly_add_four`, `NumericalAnalysis.householderNumPoly_add_four`.
* Chebyshev closed forms:
  `NumericalAnalysis.householderDenPoly_two_mul`, `NumericalAnalysis.householderNumPoly_two_mul`,
  `NumericalAnalysis.householderNumPoly_two_mul_add_one`,
  `NumericalAnalysis.householderDenPoly_two_mul_add_one`.
* Higher-order Householder step and Pell–Chebyshev equivalence:
  `NumericalAnalysis.iteratedDeriv_inv_sub_sq`, `NumericalAnalysis.householderStep`,
  `NumericalAnalysis.householderStep_def`, `NumericalAnalysis.householderStep_eq_div`,
  `NumericalAnalysis.householderStep_eq_chebyshev_even`,
  `NumericalAnalysis.householderStep_eq_chebyshev_odd`,
  `NumericalAnalysis.householderStep_pell_eq_signedChebyshev`,
  `NumericalAnalysis.householderStep_one_eq_newton`,
  `NumericalAnalysis.householderStep_two_eq_halley`,
  `NumericalAnalysis.householderSquareRoot_witness`.
-/

public section

namespace NumericalAnalysis

open Polynomial Polynomial.Chebyshev Filter Topology Set

/-! ### 1. Derivative Denominator and Numerator Polynomials -/

section Polynomials

variable {R : Type*} [CommRing R]

/-- Denominator polynomial `P_d(x, N)` governing the `d`-th derivative of `(x^2 - N)⁻¹`. -/
def householderDenPoly (x N : R) : ℕ → R
  | 0 => 1
  | 1 => 2 * x
  | d + 2 => 2 * x * householderDenPoly x N (d + 1) - (x ^ 2 - N) * householderDenPoly x N d

@[simp] theorem householderDenPoly_zero (x N : R) : householderDenPoly x N 0 = 1 := by rfl

@[simp] theorem householderDenPoly_one (x N : R) : householderDenPoly x N 1 = 2 * x := by rfl

/-- Three-term recurrence for `householderDenPoly`. -/
theorem householderDenPoly_add_two (x N : R) (d : ℕ) :
    householderDenPoly x N (d + 2) =
      2 * x * householderDenPoly x N (d + 1) - (x ^ 2 - N) * householderDenPoly x N d := by rfl

@[simp] theorem householderDenPoly_two (x N : R) : householderDenPoly x N 2 = 3 * x ^ 2 + N := by
  rw [householderDenPoly_add_two, householderDenPoly_one, householderDenPoly_zero]; ring

/-- Numerator polynomial `Q_d(x, N)` of the order-`d` Householder step for `x^2 - N`. -/
def householderNumPoly (x N : R) : ℕ → R
  | 0 => x
  | 1 => x ^ 2 + N
  | d + 2 => 2 * x * householderNumPoly x N (d + 1) - (x ^ 2 - N) * householderNumPoly x N d

@[simp] theorem householderNumPoly_zero (x N : R) : householderNumPoly x N 0 = x := by rfl

@[simp] theorem householderNumPoly_one (x N : R) : householderNumPoly x N 1 = x ^ 2 + N := by rfl

/-- Three-term recurrence for `householderNumPoly`. -/
theorem householderNumPoly_add_two (x N : R) (d : ℕ) :
    householderNumPoly x N (d + 2) =
      2 * x * householderNumPoly x N (d + 1) - (x ^ 2 - N) * householderNumPoly x N d := by rfl

@[simp] theorem householderNumPoly_two (x N : R) :
    householderNumPoly x N 2 = x ^ 3 + 3 * N * x := by
  rw [householderNumPoly_add_two, householderNumPoly_one, householderNumPoly_zero]; ring

/-- Polynomial-ring version `P_d(X, N) ∈ R[X]` of the Householder denominator sequence. -/
noncomputable def householderDenPolyX (N : R) : ℕ → R[X]
  | 0 => 1
  | 1 => 2 * Polynomial.X
  | d + 2 =>
    2 * Polynomial.X * householderDenPolyX N (d + 1) -
      (Polynomial.X ^ 2 - Polynomial.C N) * householderDenPolyX N d

@[simp] theorem householderDenPolyX_zero (N : R) : householderDenPolyX N 0 = 1 := by rfl

@[simp] theorem householderDenPolyX_one (N : R) : householderDenPolyX N 1 = 2 * Polynomial.X := by
  rfl

/-- Three-term recurrence for `householderDenPolyX`. -/
theorem householderDenPolyX_add_two (N : R) (d : ℕ) :
    householderDenPolyX N (d + 2) =
      2 * Polynomial.X * householderDenPolyX N (d + 1) -
        (Polynomial.X ^ 2 - Polynomial.C N) * householderDenPolyX N d := by rfl

@[simp] theorem eval_householderDenPolyX (x N : R) (d : ℕ) :
    (householderDenPolyX N d).eval x = householderDenPoly x N d := by
  induction d using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more d ih0 ih1 =>
    simp only [householderDenPolyX_add_two, householderDenPoly_add_two, eval_sub, eval_mul,
      eval_pow, eval_ofNat, eval_X, eval_C, ih0, ih1]

/-- Polynomial derivative identity `P'_{d+1}(X, N) = (d + 2) P_d(X, N)`. -/
theorem householderDenPolyX_deriv (N : R) (d : ℕ) :
    Polynomial.derivative (householderDenPolyX N (d + 1)) =
      ((d + 2 : ℕ) : R[X]) * householderDenPolyX N d := by
  induction d using Nat.twoStepInduction with
  | zero => simp [derivative_mul]
  | one =>
    have h2 : householderDenPolyX N 2 = 3 * Polynomial.X ^ 2 + Polynomial.C N := by
      rw [householderDenPolyX_add_two, householderDenPolyX_one, householderDenPolyX_zero]; ring
    rw [show 1 + 1 = 2 by rfl, h2]
    simp only [derivative_add, derivative_mul, derivative_ofNat, zero_mul, zero_add,
      derivative_X_pow, Nat.cast_ofNat, map_ofNat, derivative_C, add_zero,
      householderDenPolyX_one]
    push_cast; ring
  | more d ih0 ih1 =>
    rw [show d + 2 + 1 = d + 3 by rfl, householderDenPolyX_add_two N (d + 1)]
    simp only [derivative_sub, derivative_mul, derivative_ofNat, zero_mul, zero_add, derivative_X,
      mul_one, derivative_X_pow, Nat.cast_ofNat, map_ofNat, derivative_C, sub_zero]
    rw [ih1, ih0, householderDenPolyX_add_two N d]
    push_cast; ring

/-- Algebraic bridge `x P_{d+1}(x, N) - (x^2 - N) P_d(x, N) = Q_{d+1}(x, N)`. -/
theorem x_mul_denPoly_sub_eq_numPoly (x N : R) (d : ℕ) :
    x * householderDenPoly x N (d + 1) - (x ^ 2 - N) * householderDenPoly x N d =
      householderNumPoly x N (d + 1) := by
  induction d using Nat.twoStepInduction with
  | zero => simp; ring
  | one => simp; ring
  | more d ih0 ih1 =>
    have hd1 : d + 1 + 1 = d + 2 := by ring
    rw [hd1] at ih1
    rw [show d + 2 + 1 = d + 3 by rfl, householderDenPoly_add_two x N (d + 1),
      householderNumPoly_add_two x N (d + 1), hd1]
    linear_combination
      2 * x * ih1 - (x ^ 2 - N) * ih0 - (x ^ 2 - N) * householderDenPoly_add_two x N d

private lemma rec_add_four (x N : R) (F : ℕ → R)
    (hF : ∀ n, F (n + 2) = 2 * x * F (n + 1) - (x ^ 2 - N) * F n) (d : ℕ) :
    F (d + 4) = 2 * (N + x ^ 2) * F (d + 2) - (N - x ^ 2) ^ 2 * F d := by
  linear_combination hF (d + 2) + 2 * x * hF (d + 1) + (x ^ 2 - N) * hF d

/-- Four-step recurrence for `householderDenPoly`. -/
theorem householderDenPoly_add_four (x N : R) (d : ℕ) :
    householderDenPoly x N (d + 4) =
      2 * (N + x ^ 2) * householderDenPoly x N (d + 2) -
        (N - x ^ 2) ^ 2 * householderDenPoly x N d :=
  rec_add_four x N (householderDenPoly x N) (householderDenPoly_add_two x N) d

/-- Four-step recurrence for `householderNumPoly`. -/
theorem householderNumPoly_add_four (x N : R) (d : ℕ) :
    householderNumPoly x N (d + 4) =
      2 * (N + x ^ 2) * householderNumPoly x N (d + 2) -
        (N - x ^ 2) ^ 2 * householderNumPoly x N d :=
  rec_add_four x N (householderNumPoly x N) (householderNumPoly_add_two x N) d

end Polynomials

/-! ### 2. Chebyshev Closed Forms for Householder Polynomials -/

section ChebyshevClosedForms

private lemma chebyshev_scale_rec {K : Type*} [Field K] {x N : K} (hNx : N - x ^ 2 ≠ 0)
    (F : ℕ → K) (C : ℕ → K[X]) (c : K)
    (hF : ∀ m, F (m + 2) = 2 * (N + x ^ 2) * F (m + 1) - (N - x ^ 2) ^ 2 * F m)
    (hC : ∀ m, C (m + 2) = 2 * Polynomial.X * C (m + 1) - C m)
    (h0 : F 0 = c * (C 0).eval ((N + x ^ 2) / (N - x ^ 2)))
    (h1 : F 1 = c * (N - x ^ 2) * (C 1).eval ((N + x ^ 2) / (N - x ^ 2))) (m : ℕ) :
    F m = c * (N - x ^ 2) ^ m * (C m).eval ((N + x ^ 2) / (N - x ^ 2)) := by
  induction m using Nat.twoStepInduction with
  | zero => simpa using h0
  | one => simpa using h1
  | more k ih0 ih1 =>
    rw [hF, ih1, ih0, hC]; simp only [eval_sub, eval_mul, eval_ofNat, eval_X]; field_simp; ring

/-- Even-index closed form `P_{2m}(x, N) = (N - x^2)^m V_m((N + x^2) / (N - x^2))`. -/
theorem householderDenPoly_two_mul {K : Type*} [Field K] {x N : K} (hNx : N - x ^ 2 ≠ 0) (m : ℕ) :
    householderDenPoly x N (2 * m) =
      (N - x ^ 2) ^ m * (V K m).eval ((N + x ^ 2) / (N - x ^ 2)) := by
  have h := chebyshev_scale_rec hNx (fun k ↦ householderDenPoly x N (2 * k)) (V K) 1
    (fun k ↦ by simpa only [mul_add] using householderDenPoly_add_four x N (2 * k))
    (V_add_two K) (by simp) (by simp [V_one]; field_simp; ring) m
  simpa only [one_mul] using h

/-- Even-index closed form `Q_{2m}(x, N) = x (N - x^2)^m W_m((N + x^2) / (N - x^2))`. -/
theorem householderNumPoly_two_mul {K : Type*} [Field K] {x N : K} (hNx : N - x ^ 2 ≠ 0) (m : ℕ) :
    householderNumPoly x N (2 * m) =
      x * (N - x ^ 2) ^ m * (W K m).eval ((N + x ^ 2) / (N - x ^ 2)) :=
  chebyshev_scale_rec hNx (fun k ↦ householderNumPoly x N (2 * k)) (W K) x
    (fun k ↦ by simpa only [mul_add] using householderNumPoly_add_four x N (2 * k))
    (W_add_two K) (by simp) (by simp [W_one]; field_simp; ring) m

/-- Odd-index closed form `Q_{2m+1}(x, N) = (N - x^2)^{m+1} T_{m+1}((N + x^2) / (N - x^2))`. -/
theorem householderNumPoly_two_mul_add_one {K : Type*} [Field K] {x N : K} (hNx : N - x ^ 2 ≠ 0)
    (m : ℕ) :
    householderNumPoly x N (2 * m + 1) =
      (N - x ^ 2) ^ (m + 1) * (T K (m + 1)).eval ((N + x ^ 2) / (N - x ^ 2)) := by
  have h := chebyshev_scale_rec hNx (fun k ↦ householderNumPoly x N (2 * k + 1))
    (fun k ↦ T K (k + 1)) (N - x ^ 2)
    (fun k ↦ by
      rw [show 2 * (k + 2) + 1 = (2 * k + 1) + 4 by ring,
        show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring]
      exact householderNumPoly_add_four x N (2 * k + 1))
    (fun k ↦ by have ht := T_add_two K (k + 1 : ℕ); push_cast at ht ⊢; exact ht)
    (by simp; field_simp; ring)
    (by
      rw [show 2 * 1 + 1 = 3 by rfl, householderNumPoly_add_two, householderNumPoly_two,
        householderNumPoly_one, show (↑(1 : ℕ) : ℤ) + 1 = 2 by rfl, T_two]
      simp only [eval_sub, eval_mul, eval_pow, eval_ofNat, eval_X, eval_one]; field_simp; ring) m
  rwa [show (N - x ^ 2) * (N - x ^ 2) ^ m = (N - x ^ 2) ^ (m + 1) by ring] at h

/-- Odd-index closed form `P_{2m+1}(x, N) = 2x (N - x^2)^m U_m((N + x^2) / (N - x^2))`. -/
theorem householderDenPoly_two_mul_add_one {K : Type*} [Field K] {x N : K} (hNx : N - x ^ 2 ≠ 0)
    (m : ℕ) :
    householderDenPoly x N (2 * m + 1) =
      2 * x * (N - x ^ 2) ^ m * (U K m).eval ((N + x ^ 2) / (N - x ^ 2)) :=
  chebyshev_scale_rec hNx (fun k ↦ householderDenPoly x N (2 * k + 1)) (fun k ↦ U K k) (2 * x)
    (fun k ↦ by
      rw [show 2 * (k + 2) + 1 = (2 * k + 1) + 4 by ring,
        show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring]
      exact householderDenPoly_add_four x N (2 * k + 1))
    (fun k ↦ by have hu := U_add_two K (k : ℤ); push_cast at hu ⊢; exact hu)
    (by simp)
    (by
      rw [show 2 * 1 + 1 = 3 by rfl, householderDenPoly_add_two, householderDenPoly_two,
        householderDenPoly_one]
      simp only [Nat.cast_one, U_one, eval_mul, eval_ofNat, eval_X]; field_simp; ring) m

end ChebyshevClosedForms

/-! ### 3. Iterated Derivatives and Higher-Order Householder Iteration -/

section HouseholderIteration

private lemma hasDerivAt_denPoly_div {K : Type*} [NontriviallyNormedField K] (N : K) (d : ℕ)
    {y : K} (hy : y ^ 2 - N ≠ 0) :
    HasDerivAt
      (fun z : K ↦ (-1 : K) ^ d * (d.factorial : K) * householderDenPoly z N d /
        (z ^ 2 - N) ^ (d + 1))
      ((-1 : K) ^ (d + 1) * ((d + 1).factorial : K) * householderDenPoly y N (d + 1) /
        (y ^ 2 - N) ^ (d + 2))
      y := by
  have hP := (householderDenPolyX N d).hasDerivAt y
  have hsub : HasDerivAt (fun z : K ↦ z ^ 2 - N) (2 * y) y := by
    simpa using (hasDerivAt_pow 2 y).sub_const N
  have hinv : HasDerivAt (fun z : K ↦ ((z ^ 2 - N) ^ (d + 1))⁻¹)
      (-(((d + 1 : ℕ) : K) * (y ^ 2 - N) ^ d * (2 * y)) / ((y ^ 2 - N) ^ (d + 1)) ^ 2) y :=
    (hsub.pow (d + 1)).inv (pow_ne_zero (d + 1) hy)
  refine (((hP.mul hinv).const_mul ((-1 : K) ^ d * (d.factorial : K))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z ↦ ?_)).congr_deriv ?_
  · simp only [Pi.mul_apply, eval_householderDenPolyX]; ring
  cases d with
  | zero =>
    simp only [householderDenPolyX_zero, derivative_one, eval_zero, zero_mul, eval_one,
      pow_one, pow_zero, mul_one, zero_add, Nat.factorial_zero, Nat.cast_one, one_mul,
      householderDenPoly_one]
    field_simp; ring
  | succ k =>
    have hev : (householderDenPolyX N (k + 1)).eval y = householderDenPoly y N (k + 1) :=
      eval_householderDenPolyX y N (k + 1)
    rw [hev, householderDenPolyX_deriv, eval_mul, eval_natCast, eval_householderDenPolyX]
    have hfac : ((k + 2).factorial : K) = ((k + 2 : ℕ) : K) * ((k + 1).factorial : K) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [householderDenPoly_add_two y N k, hfac]; push_cast; field_simp; ring

/-- Explicit `d`-th derivative of `(x^2 - N)⁻¹` on the nonvanishing locus `x^2 - N ≠ 0`. -/
theorem iteratedDeriv_inv_sub_sq {K : Type*} [NontriviallyNormedField K] {x N : K}
    (hx : x ^ 2 - N ≠ 0) (d : ℕ) :
    iteratedDeriv d (fun y : K ↦ (y ^ 2 - N)⁻¹) x =
      (-1 : K) ^ d * (d.factorial : K) * householderDenPoly x N d / (x ^ 2 - N) ^ (d + 1) := by
  let s : Set K := {y : K | y ^ 2 - N ≠ 0}
  have hs : IsOpen s := isOpen_ne.preimage ((continuous_id.pow 2).sub continuous_const)
  have hEq : s.EqOn (iteratedDeriv d (fun y : K ↦ (y ^ 2 - N)⁻¹))
      (fun z : K ↦ (-1 : K) ^ d * (d.factorial : K) * householderDenPoly z N d /
        (z ^ 2 - N) ^ (d + 1)) := by
    induction d with
    | zero => intro y _; simp
    | succ d ih =>
      intro y hy; rw [iteratedDeriv_succ,
        ih.deriv hs hy]; exact (hasDerivAt_denPoly_div N d hy).deriv
  exact hEq hx

/-- Order-`d` Householder iteration map for `f(x) = x^2 - N`. -/
noncomputable def householderStep {K : Type*} [NontriviallyNormedField K]
    (N : K) (d : ℕ) (x : K) : K :=
  x + (d : K) * iteratedDeriv (d - 1) (fun y : K ↦ (y ^ 2 - N)⁻¹) x /
    iteratedDeriv d (fun y : K ↦ (y ^ 2 - N)⁻¹) x

/-- Definitional unfolding of `householderStep`. -/
theorem householderStep_def {K : Type*} [NontriviallyNormedField K]
    (N : K) (d : ℕ) (x : K) :
    householderStep N d x =
      x + (d : K) * iteratedDeriv (d - 1) (fun y : K ↦ (y ^ 2 - N)⁻¹) x /
        iteratedDeriv d (fun y : K ↦ (y ^ 2 - N)⁻¹) x := by rfl

/-- Rational representation `householderStep N d x = Q_d(x, N) / P_d(x, N)`. -/
theorem householderStep_eq_div {K : Type*} [NontriviallyNormedField K] [CharZero K]
    {N x : K} {d : ℕ} (hd : 1 ≤ d) (hx : x ^ 2 - N ≠ 0)
    (hden : householderDenPoly x N d ≠ 0) :
    householderStep N d x = householderNumPoly x N d / householderDenPoly x N d := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [householderStep_def, Nat.add_sub_cancel, iteratedDeriv_inv_sub_sq hx m,
    iteratedDeriv_inv_sub_sq hx (m + 1), ← x_mul_denPoly_sub_eq_numPoly x N m]
  have hfac : ((m + 1).factorial : K) = ((m + 1 : ℕ) : K) * (m.factorial : K) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hm_fac : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hm1 : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hfac]; push_cast; field_simp; ring

/-- Dijoux's Chebyshev formula for even-order Householder steps (`d = 2m`). -/
theorem householderStep_eq_chebyshev_even {K : Type*} [NontriviallyNormedField K] [CharZero K]
    {N x : K} {m : ℕ} (hm : 1 ≤ m) (hNx : N - x ^ 2 ≠ 0)
    (hV : (V K m).eval ((N + x ^ 2) / (N - x ^ 2)) ≠ 0) :
    householderStep N (2 * m) x =
      x * (W K m).eval ((N + x ^ 2) / (N - x ^ 2)) /
        (V K m).eval ((N + x ^ 2) / (N - x ^ 2)) := by
  have hx_sq : x ^ 2 - N ≠ 0 := fun h ↦ hNx (by linear_combination -h)
  have hden : householderDenPoly x N (2 * m) ≠ 0 := by
    rw [householderDenPoly_two_mul hNx]; exact mul_ne_zero (pow_ne_zero m hNx) hV
  rw [householderStep_eq_div (by omega) hx_sq hden, householderNumPoly_two_mul hNx,
    householderDenPoly_two_mul hNx]
  field_simp

/-- Dijoux's Chebyshev formula for odd-order Householder steps (`d = 2m + 1`). -/
theorem householderStep_eq_chebyshev_odd {K : Type*} [NontriviallyNormedField K] [CharZero K]
    {N x : K} {m : ℕ} (hx : x ≠ 0) (hNx : N - x ^ 2 ≠ 0)
    (hU : (U K m).eval ((N + x ^ 2) / (N - x ^ 2)) ≠ 0) :
    householderStep N (2 * m + 1) x =
      x * (T K (m + 1)).eval ((N + x ^ 2) / (N - x ^ 2)) /
        (((N + x ^ 2) / (N - x ^ 2) - 1) * (U K m).eval ((N + x ^ 2) / (N - x ^ 2))) := by
  have hx_sq : x ^ 2 - N ≠ 0 := fun h ↦ hNx (by linear_combination -h)
  have hden : householderDenPoly x N (2 * m + 1) ≠ 0 := by
    rw [householderDenPoly_two_mul_add_one hNx]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hx) (pow_ne_zero m hNx)) hU
  rw [householderStep_eq_div (by omega) hx_sq hden, householderNumPoly_two_mul_add_one hNx,
    householderDenPoly_two_mul_add_one hNx]
  have hsub : (N + x ^ 2) / (N - x ^ 2) - 1 ≠ 0 := by
    rw [show (N + x ^ 2) / (N - x ^ 2) - 1 = 2 * x ^ 2 / (N - x ^ 2) by field_simp; ring]
    exact div_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hx)) hNx
  field_simp; ring

end HouseholderIteration

/-! ### 4. Pell–Chebyshev Equivalence and Low-Order Specializations -/

section PellEquivalence

private lemma signedU_odd_eval_zero {R : Type*} [CommRing R] (l m : ℕ) :
    (signedU R l (2 * m + 1)).eval 0 = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hrec := congr_arg (Polynomial.eval (0 : R)) (signedU_add_two R l (2 * m + 1))
    simp only [eval_sub, eval_mul, eval_ofNat, eval_X, eval_pow, eval_neg, eval_one] at hrec
    push_cast at hrec ⊢
    rw [show 2 * ((m : ℤ) + 1) + 1 = 2 * (m : ℤ) + 1 + 2 by ring, hrec, ih]; ring

private lemma pell_xi_even {K : Type*} [Field K] {p q N : K} {l : ℕ} (hq : q ≠ 0)
    (hpell : p ^ 2 - N * q ^ 2 = (-1 : K) ^ l) (hl : Even l) :
    (N + (p / q) ^ 2) / (N - (p / q) ^ 2) = (-T K 2).eval p := by
  have hp1 : p ^ 2 - N * q ^ 2 = 1 := by rwa [hl.neg_one_pow] at hpell
  have hNq : N * q ^ 2 = p ^ 2 - 1 := by linear_combination -hp1
  calc (N + (p / q) ^ 2) / (N - (p / q) ^ 2)
      = (N * q ^ 2 + p ^ 2) / (N * q ^ 2 - p ^ 2) := by field_simp
    _ = ((p ^ 2 - 1) + p ^ 2) / ((p ^ 2 - 1) - p ^ 2) := by rw [hNq]
    _ = -(2 * p ^ 2 - 1) := by ring
    _ = (-T K 2).eval p := by simp [T_two]

private lemma pell_xi_odd {K : Type*} [Field K] {p q N : K} {l : ℕ} (hq : q ≠ 0)
    (hpell : p ^ 2 - N * q ^ 2 = (-1 : K) ^ l) (hl : Odd l) :
    (N + (p / q) ^ 2) / (N - (p / q) ^ 2) = (signChangedT K 2).eval p := by
  have hp1 : p ^ 2 - N * q ^ 2 = -1 := by rwa [hl.neg_one_pow] at hpell
  have hNq : N * q ^ 2 = p ^ 2 + 1 := by linear_combination -hp1
  calc (N + (p / q) ^ 2) / (N - (p / q) ^ 2)
      = (N * q ^ 2 + p ^ 2) / (N * q ^ 2 - p ^ 2) := by field_simp
    _ = ((p ^ 2 + 1) + p ^ 2) / ((p ^ 2 + 1) - p ^ 2) := by rw [hNq]
    _ = 2 * p ^ 2 + 1 := by ring
    _ = (signChangedT K 2).eval p := by simp [signChangedT_two]

private lemma pell_even_eq {K : Type*} [NontriviallyNormedField K] [CharZero K]
    {p q N : K} {l m : ℕ} (hm : 1 ≤ m) (hq : q ≠ 0) (hNx : N - (p / q) ^ 2 ≠ 0)
    (hpell : p ^ 2 - N * q ^ 2 = (-1 : K) ^ l)
    (hU : (signedU K l ((2 * m : ℕ) : ℤ)).eval p ≠ 0) :
    householderStep N (2 * m) (p / q) =
      (signedT K l ((2 * m + 1 : ℕ) : ℤ)).eval p /
        (q * (signedU K l ((2 * m : ℕ) : ℤ)).eval p) := by
  rcases Nat.even_or_odd l with hl | hl
  · have hX := pell_xi_even hq hpell hl
    have hV_eq : (V K m).eval ((-T K 2).eval p) = (-1 : K) ^ m * (U K (2 * m)).eval p := by
      simpa [eval_comp] using congr_arg (Polynomial.eval p) (V_comp_neg_T_two K m)
    have hW_eq : p * (W K m).eval ((-T K 2).eval p) =
        (-1 : K) ^ m * (T K (2 * m + 1)).eval p := by
      simpa [eval_comp] using congr_arg (Polynomial.eval p) (X_mul_W_comp_neg_T_two K m)
    have hU' : (U K (2 * m)).eval p ≠ 0 := by rwa [signedU_of_even K hl (2 * m)] at hU
    have hV : (V K m).eval ((N + (p / q) ^ 2) / (N - (p / q) ^ 2)) ≠ 0 := by
      rw [hX, hV_eq]; exact mul_ne_zero (pow_ne_zero m (by norm_num)) hU'
    rw [householderStep_eq_chebyshev_even hm hNx hV, hX, hV_eq,
      signedT_of_even K hl (2 * m + 1), signedU_of_even K hl (2 * m)]
    have hpow : (-1 : K) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    calc (p / q) * (W K m).eval ((-T K 2).eval p) / ((-1 : K) ^ m * (U K (2 * m)).eval p)
        = (p * (W K m).eval ((-T K 2).eval p)) /
            (q * ((-1 : K) ^ m * (U K (2 * m)).eval p)) := by ring
      _ = (T K (2 * m + 1)).eval p / (q * (U K (2 * m)).eval p) := by rw [hW_eq]; field_simp
  · have hX := pell_xi_odd hq hpell hl
    have hV_eq : (V K m).eval ((signChangedT K 2).eval p) =
        (signChangedU K (2 * m)).eval p := by
      simpa [eval_comp] using congr_arg (Polynomial.eval p) (V_comp_signChangedT_two K m)
    have hW_eq : p * (W K m).eval ((signChangedT K 2).eval p) =
        (signChangedT K (2 * m + 1)).eval p := by
      simpa [eval_comp] using congr_arg (Polynomial.eval p) (X_mul_W_comp_signChangedT_two K m)
    have hU' : (signChangedU K (2 * m)).eval p ≠ 0 := by rwa [signedU_of_odd K hl (2 * m)] at hU
    have hV : (V K m).eval ((N + (p / q) ^ 2) / (N - (p / q) ^ 2)) ≠ 0 := by rwa [hX, hV_eq]
    rw [householderStep_eq_chebyshev_even hm hNx hV, hX, hV_eq,
      signedT_of_odd K hl (2 * m + 1), signedU_of_odd K hl (2 * m)]
    calc (p / q) * (W K m).eval ((signChangedT K 2).eval p) / (signChangedU K (2 * m)).eval p
        = (p * (W K m).eval ((signChangedT K 2).eval p)) /
            (q * (signChangedU K (2 * m)).eval p) := by ring
      _ = (signChangedT K (2 * m + 1)).eval p / (q * (signChangedU K (2 * m)).eval p) := by
          rw [hW_eq]

private lemma pell_odd_eq {K : Type*} [NontriviallyNormedField K] [CharZero K]
    {p q N : K} {l m : ℕ} (hq : q ≠ 0) (hNx : N - (p / q) ^ 2 ≠ 0)
    (hpell : p ^ 2 - N * q ^ 2 = (-1 : K) ^ l)
    (hU : (signedU K l ((2 * m + 1 : ℕ) : ℤ)).eval p ≠ 0) :
    householderStep N (2 * m + 1) (p / q) =
      (signedT K l ((2 * m + 2 : ℕ) : ℤ)).eval p /
        (q * (signedU K l ((2 * m + 1 : ℕ) : ℤ)).eval p) := by
  have hp : p ≠ 0 := by
    intro hp0; rw [hp0] at hU; push_cast at hU; exact hU (signedU_odd_eval_zero l m)
  have hx : p / q ≠ 0 := div_ne_zero hp hq
  rcases Nat.even_or_odd l with hl | hl
  · have hX := pell_xi_even hq hpell hl
    have hX1 : (N + (p / q) ^ 2) / (N - (p / q) ^ 2) - 1 = -(2 * p ^ 2) := by
      rw [hX]; simp only [eval_neg, T_two, eval_sub, eval_mul, eval_pow, eval_ofNat, eval_X,
        eval_one]; ring
    have hU_eq : 2 * p * (U K m).eval ((-T K 2).eval p) =
        (-1 : K) ^ m * (U K (2 * m + 1)).eval p := by
      simpa [eval_comp] using congr_arg (Polynomial.eval p) (two_mul_X_mul_U_comp_neg_T_two K m)
    have hT_eq : (T K (m + 1)).eval ((-T K 2).eval p) =
        (-1 : K) ^ (m + 1) * (T K (2 * m + 2)).eval p := by
      have ht := congr_arg (Polynomial.eval p) (T_comp_neg_T_two K (m + 1))
      rw [eval_comp] at ht; push_cast at ht ⊢
      rw [ht, show 2 * ((m : ℤ) + 1) = 2 * (m : ℤ) + 2 by ring]; simp
    have hU' : (U K (2 * m + 1)).eval p ≠ 0 := by rwa [signedU_of_even K hl (2 * m + 1)] at hU
    have hUm : (U K m).eval ((N + (p / q) ^ 2) / (N - (p / q) ^ 2)) ≠ 0 := by
      rw [hX]; intro h0; rw [h0, mul_zero] at hU_eq
      exact mul_ne_zero (pow_ne_zero m (by norm_num)) hU' hU_eq.symm
    rw [householderStep_eq_chebyshev_odd hx hNx hUm, hX1, hX, hT_eq,
      signedT_of_even K hl (2 * m + 2), signedU_of_even K hl (2 * m + 1)]
    have hpow : (-1 : K) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    calc (p / q) * ((-1 : K) ^ (m + 1) * (T K (2 * m + 2)).eval p) /
          (-(2 * p ^ 2) * (U K m).eval ((-T K 2).eval p))
        = ((-1 : K) ^ (m + 1) * (T K (2 * m + 2)).eval p) /
            -(q * (2 * p * (U K m).eval ((-T K 2).eval p))) := by field_simp
      _ = (T K (2 * m + 2)).eval p / (q * (U K (2 * m + 1)).eval p) := by
          rw [hU_eq, pow_succ]; field_simp
  · have hX := pell_xi_odd hq hpell hl
    have hX1 : (N + (p / q) ^ 2) / (N - (p / q) ^ 2) - 1 = 2 * p ^ 2 := by
      rw [hX]; simp only [signChangedT_two, eval_add, eval_mul, eval_pow, eval_ofNat, eval_X,
        eval_one, add_sub_cancel_right]
    have hU_eq : 2 * p * (U K m).eval ((signChangedT K 2).eval p) =
        (signChangedU K (2 * m + 1)).eval p := by
      simpa [eval_comp] using
        congr_arg (Polynomial.eval p) (two_mul_X_mul_U_comp_signChangedT_two K m)
    have hT_eq : (T K (m + 1)).eval ((signChangedT K 2).eval p) =
        (signChangedT K (2 * m + 2)).eval p := by
      have ht := congr_arg (Polynomial.eval p) (T_comp_signChangedT_two K (m + 1))
      rw [eval_comp] at ht
      rw [show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by push_cast; ring, ht,
        show 2 * (m + 1) = 2 * m + 2 by ring]
    have hU' : (signChangedU K (2 * m + 1)).eval p ≠ 0 := by
      rwa [signedU_of_odd K hl (2 * m + 1)] at hU
    have hUm : (U K m).eval ((N + (p / q) ^ 2) / (N - (p / q) ^ 2)) ≠ 0 := by
      rw [hX]; intro h0; rw [h0, mul_zero] at hU_eq; exact hU' hU_eq.symm
    rw [householderStep_eq_chebyshev_odd hx hNx hUm, hX1, hX, hT_eq,
      signedT_of_odd K hl (2 * m + 2), signedU_of_odd K hl (2 * m + 1)]
    calc (p / q) * (signChangedT K (2 * m + 2)).eval p /
          (2 * p ^ 2 * (U K m).eval ((signChangedT K 2).eval p))
        = (signChangedT K (2 * m + 2)).eval p /
            (q * (2 * p * (U K m).eval ((signChangedT K 2).eval p))) := by field_simp
      _ = (signChangedT K (2 * m + 2)).eval p / (q * (signChangedU K (2 * m + 1)).eval p) := by
          rw [hU_eq]

/-- Pell–Chebyshev equivalence: on any generalized Pell solution `p^2 - N q^2 = (-1)^l`,
the order-`d` Householder step at `p / q` equals `T_{d+1}^l(p) / (q U_d^l(p))`. -/
theorem householderStep_pell_eq_signedChebyshev {K : Type*} [NontriviallyNormedField K]
    [CharZero K] {p q N : K} {l d : ℕ} (hd : 1 ≤ d) (hq : q ≠ 0)
    (hpell : p ^ 2 - N * q ^ 2 = (-1 : K) ^ l) (hU : (signedU K l d).eval p ≠ 0) :
    householderStep N d (p / q) =
      (signedT K l (d + 1)).eval p / (q * (signedU K l d).eval p) := by
  have hNx : N - (p / q) ^ 2 ≠ 0 := by
    have hrew : N - (p / q) ^ 2 = -((-1 : K) ^ l) / q ^ 2 := by
      field_simp; linear_combination -hpell
    rw [hrew]
    exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero l (by norm_num))) (pow_ne_zero 2 hq)
  rcases Nat.even_or_odd d with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show m + m = 2 * m by ring] at hU ⊢
    rw [show (↑(2 * m) : ℤ) + 1 = ((2 * m + 1 : ℕ) : ℤ) by push_cast; ring]
    exact pell_even_eq (by omega) hq hNx hpell hU
  · rw [show (↑(2 * m + 1) : ℤ) + 1 = ((2 * m + 2 : ℕ) : ℤ) by push_cast; ring]
    exact pell_odd_eq hq hNx hpell hU

private lemma deriv_inv_sub_sq_self_eq_zero {K : Type*} [NontriviallyNormedField K]
    [CharZero K] {x : K} (hx : x ≠ 0) :
    deriv (fun y : K ↦ (y ^ 2 - x ^ 2)⁻¹) x = 0 := by
  by_cases hdiff : DifferentiableAt K (fun y : K ↦ (y ^ 2 - x ^ 2)⁻¹) x
  · exfalso
    have ht1 : Tendsto (fun y : K ↦ (y - x) * (y ^ 2 - x ^ 2)⁻¹) (𝓝[≠] x) (𝓝 0) := by
      have hsub : Tendsto (fun y : K ↦ y - x) (𝓝[≠] x) (𝓝 (x - x)) :=
        (continuousAt_id.sub continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
      have hinv : Tendsto (fun y : K ↦ (y ^ 2 - x ^ 2)⁻¹) (𝓝[≠] x) (𝓝 ((x ^ 2 - x ^ 2)⁻¹)) :=
        hdiff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa using hsub.mul hinv
    have h2x : (2 * x)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero two_ne_zero hx)
    have h2x_ne : x + x ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero hx
    have ht2 : Tendsto (fun y : K ↦ (y - x) * (y ^ 2 - x ^ 2)⁻¹) (𝓝[≠] x) (𝓝 (2 * x)⁻¹) := by
      have hadd : Tendsto (fun y : K ↦ (y + x)⁻¹) (𝓝[≠] x) (𝓝 (x + x)⁻¹) :=
        ((continuousAt_id.add continuousAt_const).inv₀ h2x_ne).mono_left nhdsWithin_le_nhds
      rw [← two_mul] at hadd
      refine hadd.congr' ?_
      have hev : ∀ᶠ y in 𝓝[≠] x, y + x ≠ 0 :=
        ((continuousAt_id.add continuousAt_const).eventually_ne h2x_ne).filter_mono
          nhdsWithin_le_nhds
      filter_upwards [hev, self_mem_nhdsWithin] with y hy_add hy_ne
      rw [show y ^ 2 - x ^ 2 = (y - x) * (y + x) by ring, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (sub_ne_zero.mpr hy_ne), one_mul]
    exact h2x (tendsto_nhds_unique ht2 ht1)
  · exact deriv_zero_of_not_differentiableAt hdiff

/-- Order-`1` Householder step reduces to Newton's square-root step `(x^2 + N) / (2x)`. -/
theorem householderStep_one_eq_newton {K : Type*} [NontriviallyNormedField K] [CharZero K]
    (N x : K) :
    householderStep N 1 x = (x ^ 2 + N) / (2 * x) := by
  by_cases hx_sq : x ^ 2 - N = 0
  · have hN : N = x ^ 2 := by linear_combination -hx_sq
    rw [householderStep_def, Nat.cast_one, Nat.sub_self, iteratedDeriv_zero, hx_sq, inv_zero,
      mul_zero, zero_div, add_zero, hN]
    by_cases hx : x = 0
    · simp [hx]
    · field_simp; ring
  · by_cases hx : x = 0
    · rw [householderStep_def]
      simp only [Nat.cast_one, Nat.sub_self, iteratedDeriv_zero, iteratedDeriv_one]
      have h1 : deriv (fun y : K ↦ (y ^ 2 - N)⁻¹) 0 = 0 := by
        simpa [hx] using iteratedDeriv_inv_sub_sq (x := (0 : K)) (by simpa [hx] using hx_sq) 1
      simp [hx, h1]
    · have hden : householderDenPoly x N 1 ≠ 0 := by
        rw [householderDenPoly_one]; exact mul_ne_zero two_ne_zero hx
      rw [householderStep_eq_div le_rfl hx_sq hden, householderNumPoly_one, householderDenPoly_one]

/-- Order-`2` Householder step reduces to Halley's square-root step `x(x^2 + 3N) / (3x^2 + N)`. -/
theorem householderStep_two_eq_halley {K : Type*} [NontriviallyNormedField K] [CharZero K]
    {N x : K} (hden : 3 * x ^ 2 + N ≠ 0) :
    householderStep N 2 x = x * (x ^ 2 + 3 * N) / (3 * x ^ 2 + N) := by
  by_cases hx_sq : x ^ 2 - N = 0
  · have hN : N = x ^ 2 := by linear_combination -hx_sq
    have hx : x ≠ 0 := by intro hx0; rw [hx0] at hN hden; rw [hN] at hden; norm_num at hden
    have hderiv : iteratedDeriv (2 - 1) (fun y : K ↦ (y ^ 2 - N)⁻¹) x = 0 := by
      rw [show 2 - 1 = 1 by rfl, iteratedDeriv_one, hN]
      exact deriv_inv_sub_sq_self_eq_zero hx
    rw [householderStep_def, hderiv]
    simp only [Nat.cast_ofNat, mul_zero, zero_div, add_zero, hN]
    field_simp; ring
  · have hden' : householderDenPoly x N 2 ≠ 0 := by rwa [householderDenPoly_two]
    rw [householderStep_eq_div (by omega) hx_sq hden', householderNumPoly_two,
      householderDenPoly_two]
    ring

private lemma signedT_step {l : ℕ} {x a b : ℝ} {k : ℕ}
    (ha : (signedT ℝ l ((k + 1 : ℕ) : ℤ)).eval x = a)
    (hb : (signedT ℝ l (k : ℤ)).eval x = b) :
    (signedT ℝ l ((k + 2 : ℕ) : ℤ)).eval x = 2 * x * a - (-1 : ℝ) ^ l * b := by
  have h := congr_arg (Polynomial.eval x) (signedT_add_two ℝ l k)
  push_cast at h ha hb ⊢; simpa [ha, hb] using h

private lemma signedU_step {l : ℕ} {x a b : ℝ} {k : ℕ}
    (ha : (signedU ℝ l ((k + 1 : ℕ) : ℤ)).eval x = a)
    (hb : (signedU ℝ l (k : ℤ)).eval x = b) :
    (signedU ℝ l ((k + 2 : ℕ) : ℤ)).eval x = 2 * x * a - (-1 : ℝ) ^ l * b := by
  have h := congr_arg (Polynomial.eval x) (signedU_add_two ℝ l k)
  push_cast at h ha hb ⊢; simpa [ha, hb] using h

private lemma real_pell_witness {N p num den : ℝ} {l d : ℕ} (hd : 1 ≤ d)
    (hpell : p ^ 2 - N * 1 ^ 2 = (-1 : ℝ) ^ l)
    (ht : (signedT ℝ l ((d + 1 : ℕ) : ℤ)).eval p = num)
    (hu : (signedU ℝ l (d : ℤ)).eval p = den) (hden : den ≠ 0) :
    householderStep N d p = num / den := by
  have h := householderStep_pell_eq_signedChebyshev (K := ℝ) (p := p) (q := 1) (N := N)
    (l := l) hd one_ne_zero hpell (by rwa [hu])
  rw [div_one, hu, show (d : ℤ) + 1 = ((d + 1 : ℕ) : ℤ) by push_cast; ring, ht, one_mul] at h
  exact h

/-- Concrete zero-axiom non-vacuity witness over `ℝ` verifying orders `d = 1, 2, 3, 4`
on generalized Pell solutions for `N = 2` (`l = 1`) and `N = 3` (`l = 2`). -/
theorem householderSquareRoot_witness :
    (householderStep (2 : ℝ) 1 1 = 3 / 2 ∧ householderStep (2 : ℝ) 2 1 = 7 / 5 ∧
      householderStep (2 : ℝ) 3 1 = 17 / 12 ∧ householderStep (2 : ℝ) 4 1 = 41 / 29) ∧
    (householderStep (3 : ℝ) 1 2 = 7 / 4 ∧ householderStep (3 : ℝ) 2 2 = 26 / 15 ∧
      householderStep (3 : ℝ) 3 2 = 97 / 56 ∧ householderStep (3 : ℝ) 4 2 = 362 / 209) := by
  have hp1 : (1 : ℝ) ^ 2 - 2 * 1 ^ 2 = (-1 : ℝ) ^ 1 := by norm_num
  have hp2 : (2 : ℝ) ^ 2 - 3 * 1 ^ 2 = (-1 : ℝ) ^ 2 := by norm_num
  have hu11 : (signedU ℝ 1 ((1 : ℕ) : ℤ)).eval 1 = 2 := by simp
  have hu12 : (signedU ℝ 1 ((2 : ℕ) : ℤ)).eval 1 = 5 := by simp; norm_num
  have hu13 : (signedU ℝ 1 ((3 : ℕ) : ℤ)).eval 1 = 12 := by rw [signedU_step hu12 hu11]; norm_num
  have hu14 : (signedU ℝ 1 ((4 : ℕ) : ℤ)).eval 1 = 29 := by rw [signedU_step hu13 hu12]; norm_num
  have ht11 : (signedT ℝ 1 ((1 : ℕ) : ℤ)).eval 1 = 1 := by simp
  have ht12 : (signedT ℝ 1 ((2 : ℕ) : ℤ)).eval 1 = 3 := by simp; norm_num
  have ht13 : (signedT ℝ 1 ((3 : ℕ) : ℤ)).eval 1 = 7 := by rw [signedT_step ht12 ht11]; norm_num
  have ht14 : (signedT ℝ 1 ((4 : ℕ) : ℤ)).eval 1 = 17 := by rw [signedT_step ht13 ht12]; norm_num
  have ht15 : (signedT ℝ 1 ((5 : ℕ) : ℤ)).eval 1 = 41 := by rw [signedT_step ht14 ht13]; norm_num
  have hu21 : (signedU ℝ 2 ((1 : ℕ) : ℤ)).eval 2 = 4 := by simp; norm_num
  have hu22 : (signedU ℝ 2 ((2 : ℕ) : ℤ)).eval 2 = 15 := by simp; norm_num
  have hu23 : (signedU ℝ 2 ((3 : ℕ) : ℤ)).eval 2 = 56 := by rw [signedU_step hu22 hu21]; norm_num
  have hu24 : (signedU ℝ 2 ((4 : ℕ) : ℤ)).eval 2 = 209 := by rw [signedU_step hu23 hu22]; norm_num
  have ht21 : (signedT ℝ 2 ((1 : ℕ) : ℤ)).eval 2 = 2 := by simp
  have ht22 : (signedT ℝ 2 ((2 : ℕ) : ℤ)).eval 2 = 7 := by simp; norm_num
  have ht23 : (signedT ℝ 2 ((3 : ℕ) : ℤ)).eval 2 = 26 := by rw [signedT_step ht22 ht21]; norm_num
  have ht24 : (signedT ℝ 2 ((4 : ℕ) : ℤ)).eval 2 = 97 := by rw [signedT_step ht23 ht22]; norm_num
  have ht25 : (signedT ℝ 2 ((5 : ℕ) : ℤ)).eval 2 = 362 := by rw [signedT_step ht24 ht23]; norm_num
  exact ⟨⟨real_pell_witness le_rfl hp1 ht12 hu11 (by norm_num),
      real_pell_witness (by omega) hp1 ht13 hu12 (by norm_num),
      real_pell_witness (by omega) hp1 ht14 hu13 (by norm_num),
      real_pell_witness (by omega) hp1 ht15 hu14 (by norm_num)⟩,
    ⟨real_pell_witness le_rfl hp2 ht22 hu21 (by norm_num),
      real_pell_witness (by omega) hp2 ht23 hu22 (by norm_num),
      real_pell_witness (by omega) hp2 ht24 hu23 (by norm_num),
      real_pell_witness (by omega) hp2 ht25 hu24 (by norm_num)⟩⟩

end PellEquivalence

end NumericalAnalysis
