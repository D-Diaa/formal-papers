module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Laguerre Polynomials

This module defines the classical Laguerre polynomials `PaperLib.Polynomial.laguerre n` for `n : ℕ`
over
`ℚ` by their explicit alternating binomial-factorial expansion
`Lₙ(X) = ∑ k ∈ Finset.range (n + 1), ((-1) ^ k * n.choose k / k !) * X ^ k`
and develops their coefficient, degree, derivative, three-term recurrence, ordinary differential
equation, polynomial Rodrigues, scalar-extension (`map (algebraMap ℚ R)`), and `aeval` APIs.

## Main declarations

* `PaperLib.Polynomial.laguerre`, `PaperLib.Polynomial.laguerre_def`: explicit definition of the
  `n`-th Laguerre
  polynomial in `ℚ[X]`.
* `PaperLib.Polynomial.coeff_laguerre`, `PaperLib.Polynomial.laguerre_zero`,
  `PaperLib.Polynomial.laguerre_one`,
  `PaperLib.Polynomial.laguerre_two`, `PaperLib.Polynomial.laguerre_three`,
  `PaperLib.Polynomial.laguerre_eval_zero`:
  closed-form coefficients, low-degree evaluations, and constant term `Lₙ(0) = 1`.
* `PaperLib.Polynomial.degree_laguerre`, `PaperLib.Polynomial.natDegree_laguerre`,
  `PaperLib.Polynomial.leadingCoeff_laguerre`: exact degree `n` and leading coefficient `(-1) ^ n /
  n !`.
* `PaperLib.Polynomial.derivative_laguerre_succ`,
  `PaperLib.Polynomial.derivative_laguerre_eq_neg_sum`,
  `PaperLib.Polynomial.X_mul_derivative_laguerre_succ`,
  `PaperLib.Polynomial.X_mul_derivative_laguerre_eq`:
  derivative lowering and differential-recurrence identities.
* `PaperLib.Polynomial.laguerre_mul_add_two`, `PaperLib.Polynomial.laguerre_add_two`,
  `PaperLib.Polynomial.laguerre_mul_succ_of_one_le`, `PaperLib.Polynomial.laguerre_succ_of_one_le`:
  three-term
  recurrence relations in cleared-denominator and rational-coefficient form.
* `PaperLib.Polynomial.laguerre_ode`: Laguerre's second-order differential equation
  `X * Lₙ'' + (1 - X) * Lₙ' + n * Lₙ = 0`.
* `PaperLib.Polynomial.factorial_mul_laguerre_eq_rodrigues`: expanded polynomial Rodrigues formula
  for
  `n ! * Lₙ`.
* `PaperLib.Polynomial.map_laguerre_add_two`, `PaperLib.Polynomial.map_laguerre_succ_of_one_le`,
  `PaperLib.Polynomial.aeval_laguerre_add_two`, `PaperLib.Polynomial.aeval_laguerre_succ_of_one_le`,
  `PaperLib.Polynomial.aeval_laguerre_ode`: generic `[CommRing R] [Algebra ℚ R]` scalar-extension
  and
  evaluation identities.
-/

public section

open scoped Nat

open Polynomial
namespace PaperLib.Polynomial

/-! ### Definition, coefficients, small cases, and degree -/

/-- The `n`-th classical Laguerre polynomial `Lₙ ∈ ℚ[X]`, given explicitly by
`∑ k ∈ Finset.range (n + 1), C ((-1 : ℚ) ^ k * (n.choose k : ℚ) / (k ! : ℚ)) * X ^ k`. -/
@[expose] noncomputable def laguerre (n : ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.range (n + 1), C ((-1 : ℚ) ^ k * (n.choose k : ℚ) / (k ! : ℚ)) * X ^ k

/-- Definitional expansion of `laguerre n` as a finite sum over `Finset.range (n + 1)`. -/
theorem laguerre_def (n : ℕ) :
    laguerre n =
      ∑ k ∈ Finset.range (n + 1), C ((-1 : ℚ) ^ k * (n.choose k : ℚ) / (k ! : ℚ)) * X ^ k :=
  rfl

/-- The `k`-th coefficient of `laguerre n` is `(-1) ^ k * n.choose k / k !`. -/
@[simp, grind =]
theorem coeff_laguerre (n k : ℕ) :
    (laguerre n).coeff k = (-1 : ℚ) ^ k * (n.choose k : ℚ) / (k ! : ℚ) := by
  rw [laguerre_def, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  simp +contextual [Nat.choose_eq_zero_of_lt]

/-- Coefficients of `laguerre n` above degree `n` vanish. -/
theorem coeff_laguerre_of_lt {n k : ℕ} (hnk : n < k) : (laguerre n).coeff k = 0 := by
  simp [Nat.choose_eq_zero_of_lt hnk]

/-- The `n`-th coefficient of `laguerre n` is `(-1) ^ n / n !`. -/
theorem coeff_laguerre_self (n : ℕ) : (laguerre n).coeff n = (-1 : ℚ) ^ n / (n ! : ℚ) := by
  simp

/-- The constant coefficient of `laguerre n` is `1`. -/
theorem coeff_laguerre_zero (n : ℕ) : (laguerre n).coeff 0 = 1 := by
  simp

/-- The degree-`0` Laguerre polynomial is `1`. -/
@[simp, grind =]
theorem laguerre_zero : laguerre 0 = 1 := by
  rw [laguerre_def]
  simp

/-- The degree-`1` Laguerre polynomial is `1 - X`. -/
@[simp, grind =]
theorem laguerre_one : laguerre 1 = 1 - X := by
  rw [laguerre_def, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num
  ring

/-- Explicit formula for `L₂(X) = 1 - 2 * X + (1 / 2) * X ^ 2`. -/
theorem laguerre_two : laguerre 2 = 1 - 2 * X + C (1 / 2 : ℚ) * X ^ 2 := by
  rw [laguerre_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.factorial_zero,
    Nat.factorial_one, Nat.factorial_two, pow_zero, pow_one, Nat.cast_one, Nat.cast_ofNat]
  norm_num
  simp only [← C_ofNat]
  ring

/-- Explicit formula for `L₃(X) = 1 - 3 * X + (3 / 2) * X ^ 2 - (1 / 6) * X ^ 3`. -/
theorem laguerre_three :
    laguerre 3 = 1 - 3 * X + C (3 / 2 : ℚ) * X ^ 2 - C (1 / 6 : ℚ) * X ^ 3 := by
  rw [laguerre_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  have h32 : Nat.choose 3 2 = 3 := by decide
  have h3f : (3 : ℕ)! = 6 := by decide
  simp only [Nat.choose_zero_right, Nat.choose_one_right, h32, Nat.choose_self, Nat.factorial_zero,
    Nat.factorial_one, Nat.factorial_two, h3f, pow_zero, pow_one, Nat.cast_one, Nat.cast_ofNat]
  norm_num
  simp only [← C_ofNat]
  ring

/-- Every Laguerre polynomial evaluates to `1` at `0`. -/
@[simp]
theorem laguerre_eval_zero (n : ℕ) : (laguerre n).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, coeff_laguerre_zero]

/-- The degree of `laguerre n` in `WithBot ℕ` is `n`. -/
@[simp]
theorem degree_laguerre (n : ℕ) : (laguerre n).degree = n := by
  refine le_antisymm ?_ (le_degree_of_ne_zero ?_)
  · rw [degree_le_iff_coeff_zero]
    intro k hk
    norm_cast at hk
    exact coeff_laguerre_of_lt hk
  · rw [coeff_laguerre_self]
    exact div_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))

/-- The natural degree of `laguerre n` is `n`. -/
@[simp]
theorem natDegree_laguerre (n : ℕ) : (laguerre n).natDegree = n :=
  natDegree_eq_of_degree_eq_some (degree_laguerre n)

/-- The leading coefficient of `laguerre n` is `(-1) ^ n / n !`. -/
theorem leadingCoeff_laguerre (n : ℕ) :
    (laguerre n).leadingCoeff = (-1 : ℚ) ^ n / (n ! : ℚ) := by
  rw [leadingCoeff, natDegree_laguerre, coeff_laguerre_self]

/-- No Laguerre polynomial is zero. -/
theorem laguerre_ne_zero (n : ℕ) : laguerre n ≠ 0 :=
  (laguerre n).degree_ne_bot.mp (by simp)

/-- Distinct indices yield distinct Laguerre polynomials. -/
theorem laguerre_injective : Function.Injective laguerre := fun m n h ↦ by
  simpa using congrArg natDegree h

/-! ### Derivative lowering identities -/

/-- Derivative lowering relation `Lₙ₊₁' = Lₙ' - Lₙ`. -/
theorem derivative_laguerre_succ (n : ℕ) :
    derivative (laguerre (n + 1)) = derivative (laguerre n) - laguerre n := by
  ext k
  simp only [coeff_derivative, coeff_sub, coeff_laguerre]
  rw [Nat.choose_succ_succ, Nat.factorial_succ, pow_succ']
  push_cast
  have hk : (k : ℚ) + 1 ≠ 0 := by positivity
  have hkf : (k ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp
  ring

/-- Closed-form derivative identity `Lₙ' = -∑ k ∈ Finset.range n, Lₖ`. -/
theorem derivative_laguerre_eq_neg_sum (n : ℕ) :
    derivative (laguerre n) = -∑ k ∈ Finset.range n, laguerre k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [derivative_laguerre_succ, ih, Finset.sum_range_succ]
    ring

/-- The derivative of `laguerre n` evaluates to `-n` at `0`. -/
theorem derivative_laguerre_eval_zero (n : ℕ) : (derivative (laguerre n)).eval 0 = -(n : ℚ) := by
  rw [derivative_laguerre_eq_neg_sum, eval_neg, eval_finsetSum]
  simp

/-- Weighted derivative identity `X * Lₙ₊₁' = (n + 1) * (Lₙ₊₁ - Lₙ)`. -/
theorem X_mul_derivative_laguerre_succ (n : ℕ) :
    X * derivative (laguerre (n + 1)) = C ((n : ℚ) + 1) * (laguerre (n + 1) - laguerre n) := by
  ext k
  cases k with
  | zero => simp
  | succ m =>
    simp only [coeff_X_mul, coeff_derivative, coeff_C_mul, coeff_sub, coeff_laguerre]
    have hm : (m : ℚ) + 1 ≠ 0 := by positivity
    have hmf : (m ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hch : ((n : ℚ) + 1) * (((n + 1).choose (m + 1) : ℚ) - (n.choose (m + 1) : ℚ)) =
        ((n + 1).choose (m + 1) : ℚ) * ((m : ℚ) + 1) := by
      have hpas : ((n + 1).choose (m + 1) : ℚ) = (n.choose m : ℚ) + (n.choose (m + 1) : ℚ) := by
        exact_mod_cast Nat.choose_succ_succ n m
      have hmul : ((n : ℚ) + 1) * (n.choose m : ℚ) =
          ((n + 1).choose (m + 1) : ℚ) * ((m : ℚ) + 1) := by
        exact_mod_cast Nat.add_one_mul_choose_eq n m
      calc
        ((n : ℚ) + 1) * (((n + 1).choose (m + 1) : ℚ) - (n.choose (m + 1) : ℚ)) =
            ((n : ℚ) + 1) * (n.choose m : ℚ) := by rw [hpas, add_sub_cancel_right]
        _ = ((n + 1).choose (m + 1) : ℚ) * ((m : ℚ) + 1) := hmul
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    exact hch.symm

/-- Weighted derivative identity `X * Lₙ' = n * (Lₙ - Lₙ₋₁)` valid for all `n : ℕ`. -/
theorem X_mul_derivative_laguerre_eq (n : ℕ) :
    X * derivative (laguerre n) = C (n : ℚ) * (laguerre n - laguerre (n - 1)) := by
  cases n with
  | zero => simp
  | succ m => simpa [Nat.cast_add, Nat.cast_one] using X_mul_derivative_laguerre_succ m

/-! ### Three-term recurrence -/

/-- Cleared-denominator three-term recurrence
`(n + 2) * Lₙ₊₂ = (2 * n + 3 - X) * Lₙ₊₁ - (n + 1) * Lₙ`. -/
theorem laguerre_mul_add_two (n : ℕ) :
    C ((n : ℚ) + 2) * laguerre (n + 2) =
      (C (2 * (n : ℚ) + 3) - X) * laguerre (n + 1) - C ((n : ℚ) + 1) * laguerre n := by
  have hd := congr(X * $(derivative_laguerre_succ (n + 1)))
  rw [mul_sub] at hd
  have h1 := X_mul_derivative_laguerre_succ (n + 1)
  have h0 := X_mul_derivative_laguerre_succ n
  simp only [Nat.cast_add, Nat.cast_one] at h1
  linear_combination (norm := (simp only [map_add, map_mul, map_ofNat, map_one]; ring_nf))
    hd - h1 + h0

/-- Three-term recurrence for Laguerre polynomials:
`Lₙ₊₂ = ((2 * n + 3) / (n + 2) - 1 / (n + 2) * X) * Lₙ₊₁ - ((n + 1) / (n + 2)) * Lₙ`. -/
theorem laguerre_add_two (n : ℕ) :
    laguerre (n + 2) =
      (C ((2 * (n : ℚ) + 3) / (n + 2)) - C (1 / ((n : ℚ) + 2)) * X) * laguerre (n + 1) -
        C (((n : ℚ) + 1) / (n + 2)) * laguerre n := by
  have hn2 : (n : ℚ) + 2 ≠ 0 := by positivity
  refine mul_left_cancel₀ (C_ne_zero.mpr hn2) ?_
  rw [laguerre_mul_add_two]
  simp only [mul_sub, ← mul_assoc, ← C_mul]
  rw [mul_div_cancel₀ _ hn2, mul_div_cancel₀ _ hn2, mul_div_cancel₀ _ hn2]
  simp only [map_one, one_mul]

/-- Cleared-denominator three-term recurrence `(n + 1) * Lₙ₊₁ = (2 * n + 1 - X) * Lₙ - n * Lₙ₋₁`
for `1 ≤ n`. -/
theorem laguerre_mul_succ_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    C ((n : ℚ) + 1) * laguerre (n + 1) =
      (C (2 * (n : ℚ) + 1) - X) * laguerre n - C (n : ℚ) * laguerre (n - 1) := by
  cases n with
  | zero => exact absurd hn (by decide)
  | succ m =>
    have h := laguerre_mul_add_two m
    simp only [Nat.add_succ_sub_one, add_zero, Nat.cast_add, Nat.cast_one] at h ⊢
    convert h using 3 <;> ring_nf

/-- Three-term recurrence for `Lₙ₊₁` in terms of `Lₙ` and `Lₙ₋₁` for `1 ≤ n`. -/
theorem laguerre_succ_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    laguerre (n + 1) =
      (C ((2 * (n : ℚ) + 1) / (n + 1)) - C (1 / ((n : ℚ) + 1)) * X) * laguerre n -
        C ((n : ℚ) / (n + 1)) * laguerre (n - 1) := by
  cases n with
  | zero => exact absurd hn (by decide)
  | succ m =>
    have h := laguerre_add_two m
    simp only [Nat.add_succ_sub_one, add_zero, Nat.cast_add, Nat.cast_one] at h ⊢
    convert h using 4 <;> ring_nf

/-! ### Laguerre differential equation and Rodrigues formula -/

/-- Laguerre's second-order differential equation `X * Lₙ'' + (1 - X) * Lₙ' + n * Lₙ = 0`. -/
theorem laguerre_ode (n : ℕ) :
    X * derivative^[2] (laguerre n) + (1 - X) * derivative (laguerre n) +
      C (n : ℚ) * laguerre n = 0 := by
  cases n with
  | zero => simp
  | succ m =>
    have hd := congr(derivative $(X_mul_derivative_laguerre_succ m))
    rw [Function.iterate_succ_apply', Function.iterate_one]
    simp only [derivative_mul, derivative_X, one_mul, derivative_C, zero_mul, zero_add,
      derivative_sub] at hd
    have h1 := derivative_laguerre_succ m
    have h2 := X_mul_derivative_laguerre_succ m
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_one] at hd h2 ⊢
    linear_combination hd + (C (m : ℚ) + 1) * h1 - h2

/-- Expanded polynomial Rodrigues formula:
`n ! * Lₙ = ∑ k ∈ Finset.range (n + 1), (-1) ^ (n - k) * n.choose k * derivative^[k] (X ^ n)`. -/
theorem factorial_mul_laguerre_eq_rodrigues (n : ℕ) :
    C (n ! : ℚ) * laguerre n =
      ∑ k ∈ Finset.range (n + 1),
        C ((-1 : ℚ) ^ (n - k) * (n.choose k : ℚ)) * derivative^[k] (X ^ n) := by
  rw [← Finset.sum_range_reflect
    (fun k ↦ C ((-1 : ℚ) ^ (n - k) * (n.choose k : ℚ)) * derivative^[k] (X ^ n)) (n + 1)]
  rw [laguerre_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub : n + 1 - 1 - j = n - j := by omega
  have hsub2 : n - (n - j) = j := Nat.sub_sub_self hjle
  rw [hsub, hsub2, iterate_derivative_X_pow_eq_C_mul, hsub2]
  rw [← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul]
  congr 2
  rw [Nat.choose_symm hjle]
  have hfac : ((j ! : ℚ) * (n.descFactorial (n - j) : ℚ)) = (n ! : ℚ) := by
    exact_mod_cast (by simpa [hsub2] using Nat.factorial_mul_descFactorial (Nat.sub_le n j))
  have hjf : (j ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  field_simp
  rw [← hfac]
  ring

/-- Polynomial Rodrigues formula for `Lₙ` obtained by dividing by `n !`. -/
theorem laguerre_eq_rodrigues (n : ℕ) :
    laguerre n =
      C (1 / (n ! : ℚ)) *
        ∑ k ∈ Finset.range (n + 1),
          C ((-1 : ℚ) ^ (n - k) * (n.choose k : ℚ)) * derivative^[k] (X ^ n) := by
  have hnf : (n ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [← factorial_mul_laguerre_eq_rodrigues, ← mul_assoc, ← C_mul, one_div_mul_cancel hnf,
    map_one, one_mul]

/-! ### Scalar extension (`map (algebraMap ℚ R)`) and `aeval` over `ℚ`-algebras -/

section Algebra

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The `k`-th coefficient of `(laguerre n).map (algebraMap ℚ R)` in `R`. -/
theorem coeff_map_laguerre (n k : ℕ) :
    ((laguerre n).map (algebraMap ℚ R)).coeff k =
      algebraMap ℚ R ((-1 : ℚ) ^ k * (n.choose k : ℚ) / (k ! : ℚ)) := by
  simp

/-- Scalar extension of `L₀` to `R[X]` is `1`. -/
theorem map_laguerre_zero : (laguerre 0).map (algebraMap ℚ R) = 1 := by
  simp

/-- Scalar extension of `L₁` to `R[X]` is `1 - X`. -/
theorem map_laguerre_one : (laguerre 1).map (algebraMap ℚ R) = 1 - X := by
  simp

/-- Scalar extension of `L₂` to `R[X]`. -/
theorem map_laguerre_two :
    (laguerre 2).map (algebraMap ℚ R) = 1 - 2 * X + C (algebraMap ℚ R (1 / 2)) * X ^ 2 := by
  simpa [map_ofNat] using congrArg (Polynomial.map (algebraMap ℚ R)) laguerre_two

/-- Scalar extension of `L₃` to `R[X]`. -/
theorem map_laguerre_three :
    (laguerre 3).map (algebraMap ℚ R) =
      1 - 3 * X + C (algebraMap ℚ R (3 / 2)) * X ^ 2 - C (algebraMap ℚ R (1 / 6)) * X ^ 3 := by
  simpa [map_ofNat] using congrArg (Polynomial.map (algebraMap ℚ R)) laguerre_three

/-- Evaluating `laguerre n` at `0 : R` via `aeval` yields `1`. -/
@[simp]
theorem aeval_zero_laguerre (n : ℕ) : aeval (0 : R) (laguerre n) = 1 := by
  rw [← coeff_zero_eq_aeval_zero', coeff_laguerre_zero, map_one]

/-- Evaluating `(laguerre n).map (algebraMap ℚ R)` at `0` gives `1`. -/
theorem map_laguerre_eval_zero (n : ℕ) :
    ((laguerre n).map (algebraMap ℚ R)).eval 0 = 1 := by
  simp

/-- Over any nontrivial `ℚ`-algebra `R`, `(laguerre n).map (algebraMap ℚ R)` has degree `n`. -/
theorem degree_map_laguerre [Nontrivial R] (n : ℕ) :
    ((laguerre n).map (algebraMap ℚ R)).degree = n := by
  rw [degree_map_eq_of_leadingCoeff_ne_zero _ ?_, degree_laguerre]
  rw [leadingCoeff_laguerre, (RingHom.injective (algebraMap ℚ R)).ne_iff' (map_zero _)]
  exact div_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))

/-- Over a nontrivial `ℚ`-algebra `R`, `(laguerre n).map (algebraMap ℚ R)` has `natDegree` `n`. -/
theorem natDegree_map_laguerre [Nontrivial R] (n : ℕ) :
    ((laguerre n).map (algebraMap ℚ R)).natDegree = n :=
  natDegree_eq_of_degree_eq_some (degree_map_laguerre n)

/-- Derivative lowering identity for `(laguerre n).map (algebraMap ℚ R)` in `R[X]`. -/
theorem derivative_map_laguerre_succ (n : ℕ) :
    derivative ((laguerre (n + 1)).map (algebraMap ℚ R)) =
      derivative ((laguerre n).map (algebraMap ℚ R)) - (laguerre n).map (algebraMap ℚ R) := by
  simpa using congrArg (Polynomial.map (algebraMap ℚ R)) (derivative_laguerre_succ n)

/-- Weighted derivative identity for `(laguerre (n + 1)).map (algebraMap ℚ R)` in `R[X]`. -/
theorem X_mul_derivative_map_laguerre_succ (n : ℕ) :
    X * derivative ((laguerre (n + 1)).map (algebraMap ℚ R)) =
      C ((n : R) + 1) *
        ((laguerre (n + 1)).map (algebraMap ℚ R) - (laguerre n).map (algebraMap ℚ R)) := by
  simpa using congrArg (Polynomial.map (algebraMap ℚ R)) (X_mul_derivative_laguerre_succ n)

/-- Weighted derivative identity for `(laguerre n).map (algebraMap ℚ R)` in `R[X]`. -/
theorem X_mul_derivative_map_laguerre_eq (n : ℕ) :
    X * derivative ((laguerre n).map (algebraMap ℚ R)) =
      C (n : R) *
        ((laguerre n).map (algebraMap ℚ R) - (laguerre (n - 1)).map (algebraMap ℚ R)) := by
  simpa using congrArg (Polynomial.map (algebraMap ℚ R)) (X_mul_derivative_laguerre_eq n)

/-- Cleared-denominator recurrence for `(laguerre n).map (algebraMap ℚ R)` in `R[X]`. -/
theorem map_laguerre_mul_add_two (n : ℕ) :
    C ((n : R) + 2) * (laguerre (n + 2)).map (algebraMap ℚ R) =
      (C (2 * (n : R) + 3) - X) * (laguerre (n + 1)).map (algebraMap ℚ R) -
        C ((n : R) + 1) * (laguerre n).map (algebraMap ℚ R) := by
  simpa [map_ofNat] using congrArg (Polynomial.map (algebraMap ℚ R)) (laguerre_mul_add_two n)

/-- Three-term recurrence for `(laguerre n).map (algebraMap ℚ R)` in `R[X]`. -/
theorem map_laguerre_add_two (n : ℕ) :
    (laguerre (n + 2)).map (algebraMap ℚ R) =
      (C (algebraMap ℚ R ((2 * (n : ℚ) + 3) / (n + 2))) -
          C (algebraMap ℚ R (1 / ((n : ℚ) + 2))) * X) * (laguerre (n + 1)).map (algebraMap ℚ R) -
        C (algebraMap ℚ R (((n : ℚ) + 1) / (n + 2))) * (laguerre n).map (algebraMap ℚ R) := by
  simpa using congrArg (Polynomial.map (algebraMap ℚ R)) (laguerre_add_two n)

/-- Cleared-denominator `1 ≤ n` recurrence for `(laguerre n).map (algebraMap ℚ R)` in `R[X]`. -/
theorem map_laguerre_mul_succ_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    C ((n : R) + 1) * (laguerre (n + 1)).map (algebraMap ℚ R) =
      (C (2 * (n : R) + 1) - X) * (laguerre n).map (algebraMap ℚ R) -
        C (n : R) * (laguerre (n - 1)).map (algebraMap ℚ R) := by
  simpa [map_ofNat] using
    congrArg (Polynomial.map (algebraMap ℚ R)) (laguerre_mul_succ_of_one_le hn)

/-- Three-term `1 ≤ n` recurrence for `(laguerre n).map (algebraMap ℚ R)` in `R[X]`. -/
theorem map_laguerre_succ_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    (laguerre (n + 1)).map (algebraMap ℚ R) =
      (C (algebraMap ℚ R ((2 * (n : ℚ) + 1) / (n + 1))) -
          C (algebraMap ℚ R (1 / ((n : ℚ) + 1))) * X) * (laguerre n).map (algebraMap ℚ R) -
        C (algebraMap ℚ R ((n : ℚ) / (n + 1))) * (laguerre (n - 1)).map (algebraMap ℚ R) := by
  simpa using congrArg (Polynomial.map (algebraMap ℚ R)) (laguerre_succ_of_one_le hn)

/-- Laguerre differential equation for `(laguerre n).map (algebraMap ℚ R)` in `R[X]`. -/
theorem map_laguerre_ode (n : ℕ) :
    X * derivative^[2] ((laguerre n).map (algebraMap ℚ R)) +
      (1 - X) * derivative ((laguerre n).map (algebraMap ℚ R)) +
      C (n : R) * (laguerre n).map (algebraMap ℚ R) = 0 := by
  simpa using congrArg (Polynomial.map (algebraMap ℚ R)) (laguerre_ode n)

/-- Evaluation of `laguerre 0` via `aeval` is `1`. -/
theorem aeval_laguerre_zero (x : R) : aeval x (laguerre 0) = 1 := by
  simp

/-- Evaluation of `laguerre 1` via `aeval` is `1 - x`. -/
theorem aeval_laguerre_one (x : R) : aeval x (laguerre 1) = 1 - x := by
  simp

/-- Evaluation of `laguerre 2` via `aeval`. -/
theorem aeval_laguerre_two (x : R) :
    aeval x (laguerre 2) = 1 - 2 * x + algebraMap ℚ R (1 / 2) * x ^ 2 := by
  simpa [map_ofNat] using congrArg (aeval x) laguerre_two

/-- Evaluation of `laguerre 3` via `aeval`. -/
theorem aeval_laguerre_three (x : R) :
    aeval x (laguerre 3) =
      1 - 3 * x + algebraMap ℚ R (3 / 2) * x ^ 2 - algebraMap ℚ R (1 / 6) * x ^ 3 := by
  simpa [map_ofNat] using congrArg (aeval x) laguerre_three

/-- Cleared-denominator `aeval` three-term recurrence for Laguerre polynomials. -/
theorem aeval_laguerre_mul_add_two (n : ℕ) (x : R) :
    ((n : R) + 2) * aeval x (laguerre (n + 2)) =
      (2 * (n : R) + 3 - x) * aeval x (laguerre (n + 1)) -
        ((n : R) + 1) * aeval x (laguerre n) := by
  simpa [map_ofNat] using congrArg (aeval x) (laguerre_mul_add_two n)

/-- Three-term `aeval` recurrence for Laguerre polynomials over a commutative `ℚ`-algebra `R`. -/
theorem aeval_laguerre_add_two (n : ℕ) (x : R) :
    aeval x (laguerre (n + 2)) =
      (algebraMap ℚ R ((2 * (n : ℚ) + 3) / (n + 2)) -
          algebraMap ℚ R (1 / ((n : ℚ) + 2)) * x) * aeval x (laguerre (n + 1)) -
        algebraMap ℚ R (((n : ℚ) + 1) / (n + 2)) * aeval x (laguerre n) := by
  simpa using congrArg (aeval x) (laguerre_add_two n)

/-- Cleared-denominator `1 ≤ n` `aeval` recurrence for Laguerre polynomials. -/
theorem aeval_laguerre_mul_succ_of_one_le {n : ℕ} (hn : 1 ≤ n) (x : R) :
    ((n : R) + 1) * aeval x (laguerre (n + 1)) =
      (2 * (n : R) + 1 - x) * aeval x (laguerre n) - (n : R) * aeval x (laguerre (n - 1)) := by
  simpa [map_ofNat] using congrArg (aeval x) (laguerre_mul_succ_of_one_le hn)

/-- Three-term `1 ≤ n` `aeval` recurrence for Laguerre polynomials over a `ℚ`-algebra `R`. -/
theorem aeval_laguerre_succ_of_one_le {n : ℕ} (hn : 1 ≤ n) (x : R) :
    aeval x (laguerre (n + 1)) =
      (algebraMap ℚ R ((2 * (n : ℚ) + 1) / (n + 1)) -
          algebraMap ℚ R (1 / ((n : ℚ) + 1)) * x) * aeval x (laguerre n) -
        algebraMap ℚ R ((n : ℚ) / (n + 1)) * aeval x (laguerre (n - 1)) := by
  simpa using congrArg (aeval x) (laguerre_succ_of_one_le hn)

/-- Evaluation of the Laguerre differential equation under `aeval x`. -/
theorem aeval_laguerre_ode (n : ℕ) (x : R) :
    x * aeval x (derivative^[2] (laguerre n)) + (1 - x) * aeval x (derivative (laguerre n)) +
      (n : R) * aeval x (laguerre n) = 0 := by
  simpa using congrArg (aeval x) (laguerre_ode n)

end Algebra

end PaperLib.Polynomial
