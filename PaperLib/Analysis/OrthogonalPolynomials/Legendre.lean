module

public import Mathlib.RingTheory.Polynomial.ShiftedLegendre

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import TauCeti.Algebra.Polynomial.Derivative

/-!
# Classical Legendre Polynomials

Defines the classical Legendre polynomials `PaperLib.Polynomial.legendre n ∈ ℚ[X]` for `n : ℕ` via
the
affine pullback $P_n(X) = \widetilde{P}_n\!\left(\frac{1 - X}{2}\right)$ of Mathlib's
`Polynomial.shiftedLegendre`, and develops their affine bridges, endpoint evaluations and parity,
Rodrigues' formula, Bonnet's three-term recurrence, the Legendre differential equation, degree and
leading coefficient formulas, and generic $\mathbb{Q}$-algebra `map`/`aeval` specializations.

## Main declarations

- Core & small degrees: `PaperLib.Polynomial.legendre`, `PaperLib.Polynomial.legendre_def`,
  `PaperLib.Polynomial.legendre_zero`, `PaperLib.Polynomial.legendre_one`,
  `PaperLib.Polynomial.legendre_two`,
  `PaperLib.Polynomial.legendre_three`, `PaperLib.Polynomial.shiftedLegendre_map_eq_legendre_comp`,
  `PaperLib.Polynomial.eval_legendre_eq_aeval_shiftedLegendre`,
  `PaperLib.Polynomial.aeval_legendre_eq_shiftedLegendre`,
  `PaperLib.Polynomial.aeval_shiftedLegendre_eq_legendre`.
- Endpoints & parity: `PaperLib.Polynomial.legendre_eval_one`,
  `PaperLib.Polynomial.legendre_eval_neg_one`,
  `PaperLib.Polynomial.legendre_comp_neg`, `PaperLib.Polynomial.legendre_eval_neg`,
  `PaperLib.Polynomial.aeval_neg_legendre`,
  `PaperLib.Polynomial.aeval_one_legendre`, `PaperLib.Polynomial.aeval_neg_one_legendre`,
  `PaperLib.Polynomial.aeval_zero_legendre_of_odd`, `PaperLib.Polynomial.legendre_eval_zero_of_odd`.
- Rodrigues, derivatives, recurrence, & ODE: `PaperLib.Polynomial.rodrigues_legendre`,
  `PaperLib.Polynomial.legendre_eq_rodrigues`,
  `PaperLib.Polynomial.sub_one_mul_derivative_legendre`,
  `PaperLib.Polynomial.derivative_legendre_succ`,
  `PaperLib.Polynomial.sub_one_mul_derivative_legendre_succ`,
  `PaperLib.Polynomial.legendre_mul_add_two`, `PaperLib.Polynomial.legendre_add_two`,
  `PaperLib.Polynomial.legendre_succ_of_one_le`, `PaperLib.Polynomial.legendre_ode`,
  `PaperLib.Polynomial.one_sub_X_sq_mul_iterate_derivative_legendre`,
  `PaperLib.Polynomial.derivative_legendre_add_two_sub_derivative_legendre`.
- Degree, leading coeff, & `ℚ`-algebra API: `PaperLib.Polynomial.degree_legendre`,
  `PaperLib.Polynomial.natDegree_legendre`, `PaperLib.Polynomial.legendre_ne_zero`,
  `PaperLib.Polynomial.leadingCoeff_legendre`, `PaperLib.Polynomial.leadingCoeff_legendre_pos`,
  `PaperLib.Polynomial.coeff_legendre_self`, `PaperLib.Polynomial.map_legendre_comp_neg`,
  `PaperLib.Polynomial.map_legendre_mul_add_two`, `PaperLib.Polynomial.map_legendre_add_two`,
  `PaperLib.Polynomial.map_legendre_succ_of_one_le`, `PaperLib.Polynomial.degree_map_legendre`,
  `PaperLib.Polynomial.natDegree_map_legendre`, `PaperLib.Polynomial.aeval_legendre_mul_add_two`,
  `PaperLib.Polynomial.aeval_legendre_add_two`, `PaperLib.Polynomial.aeval_legendre_succ_of_one_le`.
-/

public section

open Polynomial
namespace PaperLib.Polynomial

open scoped Nat

section LegendreDefs

/-- The `n`-th classical Legendre polynomial `Pₙ ∈ ℚ[X]`, defined as the affine pullback
`Pₙ(X) = P̃ₙ((1 - X) / 2)` of Mathlib's `Polynomial.shiftedLegendre n`. -/
@[expose] noncomputable def legendre (n : ℕ) : ℚ[X] :=
  ((shiftedLegendre n).map (Int.castRingHom ℚ)).comp (C (1 / 2 : ℚ) * (1 - X))

/-- Definitional equation for `PaperLib.Polynomial.legendre` in terms of
`Polynomial.shiftedLegendre`. -/
theorem legendre_def (n : ℕ) :
    legendre n = ((shiftedLegendre n).map (Int.castRingHom ℚ)).comp (C (1 / 2 : ℚ) * (1 - X)) :=
  rfl

private theorem half_mul_one_sub_X_eq :
    C (1 / 2 : ℚ) * (1 - X) = C (-1 / 2 : ℚ) * X + C (1 / 2 : ℚ) := by
  have h : C (-1 / 2 : ℚ) = -C (1 / 2 : ℚ) := by rw [← C_neg]; norm_num
  rw [h]; ring

private theorem half_mul_one_sub_X_comp_one_sub_two_mul_X :
    (C (1 / 2 : ℚ) * (1 - X)).comp (1 - 2 * X) = X := by
  simp only [mul_comp, C_comp, sub_comp, one_comp, X_comp, ← C_ofNat]
  rw [show C (1 / 2 : ℚ) * (1 - (1 - C 2 * X)) = (C (1 / 2 : ℚ) * C 2) * X by ring, ← C_mul]
  norm_num

/-- Reverse affine bridge recovering `shiftedLegendre n` over `ℚ` from `legendre n`. -/
theorem shiftedLegendre_map_eq_legendre_comp (n : ℕ) :
    (shiftedLegendre n).map (Int.castRingHom ℚ) = (legendre n).comp (1 - 2 * X) := by
  rw [legendre_def, comp_assoc, half_mul_one_sub_X_comp_one_sub_two_mul_X, comp_X]

/-- Evaluating `legendre n` at `t : ℚ` recovers `shiftedLegendre n` at `(1 - t) / 2`. -/
theorem eval_legendre_eq_aeval_shiftedLegendre (n : ℕ) (t : ℚ) :
    (legendre n).eval t = aeval ((1 - t) / 2) (shiftedLegendre n) := by
  rw [legendre_def, eval_comp, eval_mul, eval_C, eval_sub, eval_one, eval_X,
    ← algebraMap_int_eq, eval_map_algebraMap, show (1 / 2 : ℚ) * (1 - t) = (1 - t) / 2 by ring]

/-- Over any commutative `ℚ`-algebra `R`, `aeval x (legendre n)` equals
`aeval ((1 / 2 : ℚ) • (1 - x)) (shiftedLegendre n)`. -/
theorem aeval_legendre_eq_shiftedLegendre {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) (x : R) :
    aeval x (legendre n) = aeval ((1 / 2 : ℚ) • (1 - x)) (shiftedLegendre n) := by
  rw [legendre_def, aeval_comp, map_mul, aeval_C, map_sub, map_one, aeval_X,
    ← Algebra.smul_def, ← algebraMap_int_eq]
  exact (aeval_eq_aeval_map (T := ℚ) (Subsingleton.elim _ _) (shiftedLegendre n) _).symm

/-- Over any `ℚ`-algebra field `K`, `aeval x (legendre n)` equals
`aeval ((1 - x) / 2) (shiftedLegendre n)`. -/
theorem aeval_legendre_eq_shiftedLegendre_div {K : Type*} [Field K] [Algebra ℚ K]
    (n : ℕ) (x : K) :
    aeval x (legendre n) = aeval ((1 - x) / 2) (shiftedLegendre n) := by
  rw [aeval_legendre_eq_shiftedLegendre, Algebra.smul_def, map_div₀, map_one, map_ofNat, one_div,
    inv_mul_eq_div]

/-- Over any commutative `ℚ`-algebra `R`, `aeval x (shiftedLegendre n)` equals
`aeval (1 - 2 * x) (legendre n)`. -/
theorem aeval_shiftedLegendre_eq_legendre {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) (x : R) :
    aeval x (shiftedLegendre n) = aeval (1 - 2 * x) (legendre n) := by
  have h := congrArg (aeval x) (shiftedLegendre_map_eq_legendre_comp n)
  rw [aeval_eq_aeval_map (T := ℚ) (φ := Int.castRingHom ℚ) (Subsingleton.elim _ _)
    (shiftedLegendre n) x]
  rw [aeval_comp, map_sub, map_one, map_mul, map_ofNat, aeval_X] at h
  exact h

/-- Endpoint value of the classical Legendre polynomial at `1`: `Pₙ(1) = 1`. -/
@[simp]
theorem legendre_eval_one (n : ℕ) : (legendre n).eval 1 = 1 := by
  rw [eval_legendre_eq_aeval_shiftedLegendre, sub_self, zero_div,
    ← coeff_zero_eq_aeval_zero' (shiftedLegendre n), coeff_shiftedLegendre]
  simp

/-- Reflection parity of `legendre n` as a polynomial identity: `Pₙ(-X) = (-1)ⁿ Pₙ(X)`. -/
theorem legendre_comp_neg (n : ℕ) :
    (legendre n).comp (-X) = C ((-1 : ℚ) ^ n) * legendre n := by
  have hmap := congrArg (Polynomial.map (Int.castRingHom ℚ))
    (neg_one_pow_mul_shiftedLegendre_comp_one_sub_X_eq n)
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_one,
    Polynomial.map_comp, Polynomial.map_sub, map_X] at hmap
  have hcomp := congrArg (fun p : ℚ[X] ↦ p.comp (C (1 / 2 : ℚ) * (1 - X))) hmap
  have hsub : (1 - X : ℚ[X]).comp (C (1 / 2 : ℚ) * (1 - X)) = C (1 / 2 : ℚ) * (1 - -X) := by
    simp only [sub_comp, one_comp, X_comp]
    have hhalf : (2 : ℚ[X]) * C (1 / 2 : ℚ) = 1 := by rw [← C_ofNat, ← C_mul]; norm_num
    linear_combination -1 * hhalf
  have hneg : (C (1 / 2 : ℚ) * (1 - X)).comp (-X) = C (1 / 2 : ℚ) * (1 - -X) := by
    simp [mul_comp, sub_comp]
  simp only [mul_comp, pow_comp, neg_comp, one_comp] at hcomp
  rw [comp_assoc, hsub, ← hneg, ← comp_assoc, ← legendre_def] at hcomp
  have hmul := congrArg (C ((-1 : ℚ) ^ n) * ·) hcomp
  rw [show (-1 : ℚ[X]) ^ n = C ((-1 : ℚ) ^ n) by simp, ← mul_assoc, ← C_mul, ← mul_pow,
    show (-1 : ℚ) * (-1) = 1 by norm_num, one_pow, C_1, one_mul] at hmul
  exact hmul

/-- Endpoint value of the classical Legendre polynomial at `-1`: `Pₙ(-1) = (-1)ⁿ`. -/
@[simp]
theorem legendre_eval_neg_one (n : ℕ) : (legendre n).eval (-1) = (-1) ^ n := by
  simpa using congrArg (eval (1 : ℚ)) (legendre_comp_neg n)

/-- Parity of `legendre n` under evaluation in `ℚ`: `Pₙ(-t) = (-1)ⁿ Pₙ(t)`. -/
theorem legendre_eval_neg (n : ℕ) (t : ℚ) :
    (legendre n).eval (-t) = (-1) ^ n * (legendre n).eval t := by
  simpa [eval_comp] using congrArg (eval t) (legendre_comp_neg n)

/-- Parity under `aeval`: `aeval (-x) (legendre n) = (-1)ⁿ * aeval x (legendre n)`. -/
theorem aeval_neg_legendre {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (x : R) :
    aeval (-x) (legendre n) = (-1) ^ n * aeval x (legendre n) := by
  simpa [aeval_comp] using congrArg (aeval x) (legendre_comp_neg n)

/-- Endpoint value of `legendre n` under `aeval` at `1` in any commutative `ℚ`-algebra `R`. -/
@[simp]
theorem aeval_one_legendre {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) :
    aeval (1 : R) (legendre n) = 1 := by
  rw [← map_one (algebraMap ℚ R), aeval_algebraMap_apply_eq_algebraMap_eval, legendre_eval_one,
    map_one]

/-- Endpoint value of `legendre n` under `aeval` at `-1` in any commutative `ℚ`-algebra `R`. -/
@[simp]
theorem aeval_neg_one_legendre {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) :
    aeval (-1 : R) (legendre n) = (-1) ^ n := by
  simpa using aeval_neg_legendre n (1 : R)

/-- For odd `n`, `aeval 0 (legendre n) = 0` in any commutative `ℚ`-algebra `R`. -/
theorem aeval_zero_legendre_of_odd {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ} (hn : Odd n) :
    aeval (0 : R) (legendre n) = 0 := by
  have h := aeval_neg_legendre n (0 : R)
  rw [neg_zero, hn.neg_one_pow, neg_one_mul] at h
  have h2 : (2 : R) * aeval (0 : R) (legendre n) = 0 := by
    rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp h
  have hhalf : algebraMap ℚ R (1 / 2 : ℚ) * (2 : R) = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num
  rw [← one_mul (aeval (0 : R) (legendre n)), ← hhalf, mul_assoc, h2, mul_zero]

/-- For odd `n`, `(legendre n).eval 0 = 0`. -/
theorem legendre_eval_zero_of_odd {n : ℕ} (hn : Odd n) : (legendre n).eval 0 = 0 :=
  aeval_zero_legendre_of_odd (R := ℚ) hn

end LegendreDefs

section Rodrigues

/-- **Rodrigues' formula** for classical Legendre polynomials:
`2ⁿ n! Pₙ(X) = (d/dX)ⁿ ((X² - 1)ⁿ)`. -/
theorem rodrigues_legendre (n : ℕ) :
    C (2 ^ n * (n ! : ℚ)) * legendre n = derivative^[n] ((X ^ 2 - 1) ^ n) := by
  have hmap := congrArg (Polynomial.map (Int.castRingHom ℚ)) (factorial_mul_shiftedLegendre_eq n)
  simp only [Polynomial.map_mul, Polynomial.map_natCast] at hmap
  have hcomp := congrArg (fun p : ℚ[X] ↦ p.comp (C (1 / 2 : ℚ) * (1 - X))) hmap
  rw [mul_comp, natCast_comp, ← C_eq_natCast, ← legendre_def] at hcomp
  have hlin := (X ^ n * (1 - (X : ℚ[X])) ^ n).iterate_derivative_comp_C_mul_X_add_C
    (-1 / 2 : ℚ) (1 / 2 : ℚ) n
  rw [← half_mul_one_sub_X_eq] at hlin
  have hq : C (1 / 2 : ℚ) * (1 - X) * (1 - C (1 / 2 : ℚ) * (1 - X)) =
      C (-1 / 4 : ℚ) * (X ^ 2 - 1) := by
    have h12 : C (1 / 2 : ℚ) * C (1 / 2 : ℚ) = C (1 / 4 : ℚ) := by rw [← C_mul]; norm_num
    have h24 : C (1 / 2 : ℚ) = 2 * C (1 / 4 : ℚ) := by rw [← C_ofNat, ← C_mul]; norm_num
    have hm14 : C (-1 / 4 : ℚ) = -C (1 / 4 : ℚ) := by rw [← C_neg]; norm_num
    linear_combination -(1 - X) ^ 2 * h12 + (1 - X) * h24 - (X ^ 2 - 1) * hm14
  have hpoly :
      (X ^ n * (1 - (X : ℚ[X])) ^ n).comp (C (1 / 2 : ℚ) * (1 - X)) =
        C ((-1 / 4 : ℚ) ^ n) * (X ^ 2 - 1) ^ n := by
    rw [mul_comp, pow_comp, pow_comp, sub_comp, one_comp, X_comp,
      ← mul_pow, hq, mul_pow, ← C_pow]
  have hmap_der : (derivative^[n] (X ^ n * (1 - (X : ℤ[X])) ^ n)).map (Int.castRingHom ℚ) =
      derivative^[n] (X ^ n * (1 - (X : ℚ[X])) ^ n) := by
    rw [← iterate_derivative_map]; simp
  rw [hmap_der] at hcomp; rw [← hcomp, hpoly, iterate_derivative_C_mul] at hlin
  have hscale := congrArg (C ((-4 : ℚ) ^ n) * ·) hlin
  have hlhs : C ((-4 : ℚ) ^ n) * C ((-1 / 4 : ℚ) ^ n) = 1 := by
    rw [← C_mul, ← mul_pow]; norm_num
  have hrhs : C ((-4 : ℚ) ^ n) * C ((-1 / 2 : ℚ) ^ n) = C (2 ^ n : ℚ) := by
    rw [← C_mul, ← mul_pow]; norm_num
  have hfac : C (2 ^ n : ℚ) * C (n ! : ℚ) = C (2 ^ n * (n ! : ℚ)) := by rw [← C_mul]
  linear_combination -hscale + derivative^[n] ((X ^ 2 - 1) ^ n) * hlhs -
    (C (n ! : ℚ) * legendre n) * hrhs - legendre n * hfac

/-- Divided Rodrigues formula: `Pₙ(X) = (2ⁿ n!)⁻¹ (d/dX)ⁿ ((X² - 1)ⁿ)`. -/
theorem legendre_eq_rodrigues (n : ℕ) :
    legendre n = C ((2 ^ n * (n ! : ℚ))⁻¹) * derivative^[n] ((X ^ 2 - 1) ^ n) := by
  have hne : (2 ^ n * (n ! : ℚ)) ≠ 0 := by positivity
  rw [← rodrigues_legendre, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hne, C_1, one_mul]

/-- The degree-0 Legendre polynomial is `1`. -/
@[simp, grind =]
theorem legendre_zero : legendre 0 = 1 := by
  simpa using rodrigues_legendre 0

/-- The degree-1 Legendre polynomial is `X`. -/
@[simp, grind =]
theorem legendre_one : legendre 1 = X := by
  have h := rodrigues_legendre 1
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one, Function.iterate_one,
    derivative_sub, derivative_X_sq, derivative_one, sub_zero] at h
  simpa [← mul_assoc, ← C_mul] using congrArg (C (2⁻¹ : ℚ) * ·) h

end Rodrigues

section RecurrenceAndODE

private theorem iterate_derivative_derivative (m : ℕ) (p : ℚ[X]) :
    derivative^[m] (derivative p) = derivative^[m + 1] p := by
  rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']

private theorem iterate_derivative_X_mul (k : ℕ) (p : ℚ[X]) :
    derivative^[k] (X * p) = X * derivative^[k] p + C (k : ℚ) * derivative^[k - 1] p := by
  rw [mul_comm X p, iterate_derivative_mul_X, nsmul_eq_mul, ← C_eq_natCast]; ring

private theorem iterate_derivative_X_sq_sub_one_mul (k : ℕ) (p : ℚ[X]) :
    derivative^[k] ((X ^ 2 - 1) * p) =
      (X ^ 2 - 1) * derivative^[k] p + C (2 * (k : ℚ)) * X * derivative^[k - 1] p +
        C ((k : ℚ) * ((k : ℚ) - 1)) * derivative^[k - 2] p := by
  rcases k with _ | _ | k
  · simp
  · simp [C_ofNat]; ring
  · rw [sub_one_mul, mul_comm (X ^ 2) p, iterate_derivative_sub,
      p.iterate_derivative_mul_X_pow (k + 1 + 1) 2]
    have h2 : (k + 1 + 1).choose 2 * 2 = (k + 1 + 1) * (k + 1) := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (k + 1 + 1)]
      exact Nat.div_mul_cancel (Nat.two_dvd_mul_add_one _)
    have hmin : min 2 (k + 1 + 1) = 2 := by omega
    rw [hmin]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.choose_zero_right, Nat.descFactorial_zero, mul_one, Nat.sub_zero, pow_two,
      Nat.choose_one_right, Nat.descFactorial_succ, Nat.sub_self, pow_zero, Nat.add_sub_cancel,
      show k + 1 + 1 - 2 = k by rfl, nsmul_eq_mul, h2]
    simp only [map_mul, map_sub, map_natCast, map_ofNat, map_one]
    push_cast; ring

private theorem X_sq_sub_one_mul_derivative_X_sq_sub_one_pow (n : ℕ) :
    (X ^ 2 - 1) * derivative ((X ^ 2 - 1 : ℚ[X]) ^ n) =
      C (2 * (n : ℚ)) * (X * (X ^ 2 - 1) ^ n) := by
  rcases n with _ | n
  · simp
  · rw [derivative_pow_succ, derivative_sub, derivative_X_sq, derivative_one, sub_zero]
    simp only [map_mul, map_add, map_natCast, map_ofNat, map_one]
    push_cast; ring

private theorem X_sq_sub_one_mul_iterate_derivative_succ (n : ℕ) :
    (X ^ 2 - 1) * derivative^[n + 1] ((X ^ 2 - 1 : ℚ[X]) ^ n) =
      C ((n : ℚ) * ((n : ℚ) + 1)) * derivative^[n - 1] ((X ^ 2 - 1 : ℚ[X]) ^ n) := by
  rcases n with _ | _ | n
  · simp
  · simp [Function.iterate_succ_apply']; ring
  · have h := congrArg (derivative^[n + 2])
      (X_sq_sub_one_mul_derivative_X_sq_sub_one_pow (n + 2))
    rw [iterate_derivative_X_sq_sub_one_mul, iterate_derivative_C_mul, iterate_derivative_X_mul,
      show n + 2 - 1 = n + 1 by rfl, Nat.add_sub_cancel, iterate_derivative_derivative,
      iterate_derivative_derivative, iterate_derivative_derivative] at h
    rw [show n + 1 + 1 - 1 = n + 1 by rfl]
    simp only [map_mul, map_add, map_sub, map_natCast, map_ofNat, map_one] at h ⊢
    push_cast at h ⊢
    linear_combination h

private theorem iterate_derivative_succ_X_sq_sub_one_pow_succ (n : ℕ) :
    derivative^[n + 1] ((X ^ 2 - 1 : ℚ[X]) ^ (n + 1)) =
      2 * (X ^ 2 - 1) * derivative^[n + 1] ((X ^ 2 - 1 : ℚ[X]) ^ n) +
        C (2 * ((n : ℚ) + 1)) * X * derivative^[n] ((X ^ 2 - 1 : ℚ[X]) ^ n) := by
  rcases n with _ | n
  · simp [C_ofNat]; ring
  · have hstep := X_sq_sub_one_mul_iterate_derivative_succ (n + 1)
    rw [Nat.add_sub_cancel] at hstep
    rw [pow_succ', iterate_derivative_X_sq_sub_one_mul, Nat.add_sub_cancel,
      show n + 1 + 1 - 2 = n by rfl]
    simp only [map_mul, map_add, map_sub, map_natCast, map_ofNat, map_one] at hstep ⊢
    push_cast at hstep ⊢
    linear_combination -hstep

private theorem cancel_rodrigues_factor {n : ℕ} {p q : ℚ[X]}
    (h : C (2 ^ n * (n ! : ℚ)) * p = C (2 ^ n * (n ! : ℚ)) * q) : p = q := by
  have hne : (2 ^ n * (n ! : ℚ)) ≠ 0 := by positivity
  have hinv := congrArg (C ((2 ^ n * (n ! : ℚ))⁻¹) * ·) h
  rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hne, C_1, one_mul,
    ← mul_assoc, ← C_mul, inv_mul_cancel₀ hne, C_1, one_mul] at hinv
  exact hinv

private theorem rodrigues_legendre_mul_two_succ (n : ℕ) :
    derivative^[n + 1] ((X ^ 2 - 1 : ℚ[X]) ^ (n + 1)) =
      C (2 ^ n * (n ! : ℚ)) * (C (2 * ((n : ℚ) + 1)) * legendre (n + 1)) := by
  rw [← rodrigues_legendre (n + 1), ← mul_assoc, ← C_mul]
  congr 2; rw [pow_succ, Nat.factorial_succ]; push_cast; ring

private theorem iterate_derivative_succ_rodrigues (n : ℕ) :
    derivative^[n + 1] ((X ^ 2 - 1 : ℚ[X]) ^ n) =
      C (2 ^ n * (n ! : ℚ)) * derivative (legendre n) := by
  rw [Function.iterate_succ_apply', ← rodrigues_legendre n, derivative_C_mul]

/-- First-order derivative step: `(X² - 1) Pₙ'(X) = (n + 1) (Pₙ₊₁(X) - X Pₙ(X))`. -/
theorem sub_one_mul_derivative_legendre (n : ℕ) :
    (X ^ 2 - 1) * derivative (legendre n) =
      C ((n : ℚ) + 1) * (legendre (n + 1) - X * legendre n) := by
  have h := iterate_derivative_succ_X_sq_sub_one_pow_succ n
  rw [rodrigues_legendre_mul_two_succ, iterate_derivative_succ_rodrigues,
    ← rodrigues_legendre n] at h
  have hR : 2 * (X ^ 2 - 1) * (C (2 ^ n * (n ! : ℚ)) * derivative (legendre n)) +
      C (2 * ((n : ℚ) + 1)) * X * (C (2 ^ n * (n ! : ℚ)) * legendre n) =
    C (2 ^ n * (n ! : ℚ)) * (2 * (X ^ 2 - 1) * derivative (legendre n) +
      C (2 * ((n : ℚ) + 1)) * X * legendre n) := by ring
  have hlin := cancel_rodrigues_factor (h.trans hR)
  have h2 : (2 : ℚ[X]) * ((X ^ 2 - 1) * derivative (legendre n)) =
      (2 : ℚ[X]) * (C ((n : ℚ) + 1) * (legendre (n + 1) - X * legendre n)) := by
    simp only [map_mul, map_add, map_natCast, map_ofNat, map_one] at hlin ⊢
    linear_combination -hlin
  exact mul_left_cancel₀ (by norm_num) h2

/-- Derivative recurrence: `Pₙ₊₁'(X) = X Pₙ'(X) + (n + 1) Pₙ(X)`. -/
theorem derivative_legendre_succ (n : ℕ) :
    derivative (legendre (n + 1)) =
      X * derivative (legendre n) + C ((n : ℚ) + 1) * legendre n := by
  have hder : derivative ((X ^ 2 - 1 : ℚ[X]) ^ (n + 1)) =
      C (2 * ((n : ℚ) + 1)) * (X * (X ^ 2 - 1) ^ n) := by
    rw [derivative_pow_succ, derivative_sub, derivative_X_sq, derivative_one, sub_zero]
    simp only [map_mul, map_add, map_natCast, map_ofNat, map_one]; ring
  have hiter := congrArg (derivative^[n + 1]) hder
  rw [iterate_derivative_derivative, Function.iterate_succ_apply' derivative (n + 1),
    rodrigues_legendre_mul_two_succ, derivative_C_mul, derivative_C_mul,
    iterate_derivative_C_mul, iterate_derivative_X_mul, Nat.add_sub_cancel,
    iterate_derivative_succ_rodrigues, ← rodrigues_legendre n, Nat.cast_add, Nat.cast_one]
    at hiter
  have hR : C (2 * ((n : ℚ) + 1)) *
      (X * (C (2 ^ n * (n ! : ℚ)) * derivative (legendre n)) +
        C ((n : ℚ) + 1) * (C (2 ^ n * (n ! : ℚ)) * legendre n)) =
      C (2 ^ n * (n ! : ℚ)) * (C (2 * ((n : ℚ) + 1)) *
        (X * derivative (legendre n) + C ((n : ℚ) + 1) * legendre n)) := by ring
  exact mul_left_cancel₀ (C_ne_zero.mpr (by positivity))
    (cancel_rodrigues_factor (hiter.trans hR))

/-- Backward derivative relation for classical Legendre polynomials:
`(X² - 1) Pₙ₊₁'(X) = (n + 1) (X Pₙ₊₁(X) - Pₙ(X))`. -/
theorem sub_one_mul_derivative_legendre_succ (n : ℕ) :
    (X ^ 2 - 1) * derivative (legendre (n + 1)) =
      C ((n : ℚ) + 1) * (X * legendre (n + 1) - legendre n) := by
  rw [derivative_legendre_succ]
  linear_combination X * sub_one_mul_derivative_legendre n

/-- **Bonnet's three-term recurrence** (denominator-cleared form):
`(n + 2) Pₙ₊₂(X) = (2n + 3) X Pₙ₊₁(X) - (n + 1) Pₙ(X)`. -/
theorem legendre_mul_add_two (n : ℕ) :
    C ((n : ℚ) + 2) * legendre (n + 2) =
      C (2 * (n : ℚ) + 3) * X * legendre (n + 1) - C ((n : ℚ) + 1) * legendre n := by
  have h1 := sub_one_mul_derivative_legendre (n + 1)
  have h2 := sub_one_mul_derivative_legendre_succ n
  simp only [map_add, map_mul, map_natCast, map_ofNat, map_one] at h1 h2 ⊢
  push_cast at h1 h2 ⊢
  linear_combination -h1 + h2

/-- **Bonnet's three-term recurrence** (standard rational form):
`Pₙ₊₂(X) = ((2n + 3) / (n + 2)) X Pₙ₊₁(X) - ((n + 1) / (n + 2)) Pₙ(X)`. -/
theorem legendre_add_two (n : ℕ) :
    legendre (n + 2) =
      C ((2 * (n : ℚ) + 3) / (n + 2)) * X * legendre (n + 1) -
        C (((n : ℚ) + 1) / (n + 2)) * legendre n := by
  have hn2 : (n : ℚ) + 2 ≠ 0 := by positivity
  have h := congrArg (C (((n : ℚ) + 2)⁻¹) * ·) (legendre_mul_add_two n)
  rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hn2, C_1, one_mul, mul_sub,
    ← mul_assoc, ← mul_assoc, ← C_mul, inv_mul_eq_div,
    ← mul_assoc (C _), ← C_mul, inv_mul_eq_div] at h
  exact h

/-- Shifted Bonnet three-term recurrence for `1 ≤ n`:
`Pₙ₊₁(X) = ((2n + 1) / (n + 1)) X Pₙ(X) - (n / (n + 1)) Pₙ₋₁(X)`. -/
theorem legendre_succ_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    legendre (n + 1) =
      C ((2 * (n : ℚ) + 1) / (n + 1)) * X * legendre n -
        C ((n : ℚ) / (n + 1)) * legendre (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 : (2 * ((m + 1 : ℕ) : ℚ) + 1) / (((m + 1 : ℕ) : ℚ) + 1) =
      (2 * (m : ℚ) + 3) / ((m : ℚ) + 2) := by push_cast; ring
  have h2 : (((m + 1 : ℕ) : ℚ) / (((m + 1 : ℕ) : ℚ) + 1)) =
      ((m : ℚ) + 1) / ((m : ℚ) + 2) := by push_cast; ring
  simpa only [Nat.add_sub_cancel, Nat.add_assoc, h1, h2] using legendre_add_two m

/-- Closed form for the degree-2 Legendre polynomial: `P₂(X) = (3 / 2) X² - 1 / 2`. -/
theorem legendre_two : legendre 2 = C (3 / 2 : ℚ) * X ^ 2 - C (1 / 2 : ℚ) := by
  have h := legendre_add_two 0
  simp only [Nat.cast_zero, mul_zero, zero_add, legendre_one, legendre_zero, mul_one] at h
  rw [h]; ring

/-- Closed form for the degree-3 Legendre polynomial: `P₃(X) = (5 / 2) X³ - (3 / 2) X`. -/
theorem legendre_three : legendre 3 = C (5 / 2 : ℚ) * X ^ 3 - C (3 / 2 : ℚ) * X := by
  have h := legendre_add_two 1
  simp only [Nat.cast_one, legendre_one] at h
  rw [h, legendre_two]
  have h1 : C ((2 * (1 : ℚ) + 3) / (1 + 2)) * C (3 / 2 : ℚ) = C (5 / 2 : ℚ) := by
    rw [← C_mul]; norm_num
  have h2 : C ((2 * (1 : ℚ) + 3) / (1 + 2)) * C (1 / 2 : ℚ) +
      C (((1 : ℚ) + 1) / (1 + 2)) = C (3 / 2 : ℚ) := by rw [← C_mul, ← C_add]; norm_num
  linear_combination (X ^ 3) * h1 - X * h2

/-- **Legendre differential equation** in Sturm–Liouville self-adjoint form:
`((1 - X²) Pₙ'(X))' + n (n + 1) Pₙ(X) = 0`. -/
theorem legendre_ode (n : ℕ) :
    derivative ((1 - X ^ 2) * derivative (legendre n)) +
      C ((n : ℚ) * (n + 1)) * legendre n = 0 := by
  rcases n with _ | n
  · simp
  · have hX : X * derivative (legendre (n + 1)) - derivative (legendre n) =
        C ((n : ℚ) + 1) * legendre (n + 1) := by
      rw [derivative_legendre_succ]
      linear_combination sub_one_mul_derivative_legendre n
    have hsub : (1 - X ^ 2) * derivative (legendre (n + 1)) =
        C ((n : ℚ) + 1) * (legendre n - X * legendre (n + 1)) := by
      linear_combination -sub_one_mul_derivative_legendre_succ n
    rw [hsub, derivative_C_mul, derivative_sub, derivative_mul, derivative_X, one_mul]
    simp only [map_add, map_mul, map_natCast, map_one] at hX ⊢
    push_cast at hX ⊢
    linear_combination -((n : ℚ[X]) + 1) * hX

/-- Expanded second-order Legendre ODE:
`(1 - X²) Pₙ''(X) - 2 X Pₙ'(X) + n (n + 1) Pₙ(X) = 0`. -/
theorem one_sub_X_sq_mul_iterate_derivative_legendre (n : ℕ) :
    (1 - X ^ 2) * derivative^[2] (legendre n) - C (2 : ℚ) * X * derivative (legendre n) +
      C ((n : ℚ) * (n + 1)) * legendre n = 0 := by
  have h := legendre_ode n
  rw [derivative_mul, derivative_sub, derivative_one, derivative_X_sq, zero_sub, C_ofNat] at h
  rw [C_ofNat, Function.iterate_succ_apply', Function.iterate_one]
  linear_combination h

/-- Telescoping derivative identity `Pₙ₊₂'(X) - Pₙ'(X) = (2n + 3) Pₙ₊₁(X)`. -/
theorem derivative_legendre_add_two_sub_derivative_legendre (n : ℕ) :
    derivative (legendre (n + 2)) - derivative (legendre n) =
      C (2 * (n : ℚ) + 3) * legendre (n + 1) := by
  have h1 := sub_one_mul_derivative_legendre_succ (n + 1)
  have h2 := sub_one_mul_derivative_legendre n
  have hbonnet := legendre_mul_add_two n
  have hd : (X ^ 2 - 1 : ℚ[X]) * (derivative (legendre (n + 2)) - derivative (legendre n)) =
      (X ^ 2 - 1) * (C (2 * (n : ℚ) + 3) * legendre (n + 1)) := by
    simp only [map_add, map_mul, map_natCast, map_ofNat, map_one] at h1 h2 hbonnet ⊢
    push_cast at h1 h2 hbonnet ⊢
    linear_combination h1 - h2 + X * hbonnet
  have hne : (X ^ 2 - 1 : ℚ[X]) ≠ 0 := by
    intro h0; have hev := congrArg (eval (0 : ℚ)) h0; simp at hev
  exact mul_left_cancel₀ hne hd

end RecurrenceAndODE

section DegreeAndLeadingCoeff

/-- The degree of `legendre n` is `n`. -/
@[simp]
theorem degree_legendre (n : ℕ) : (legendre n).degree = n := by
  have hdeg : (C (1 / 2 : ℚ) * (1 - X)).degree = (1 : WithBot ℕ) := by
    rw [half_mul_one_sub_X_eq,
      degree_add_C (by rw [degree_C_mul_X (by norm_num)]; exact zero_lt_one),
      degree_C_mul_X (by norm_num)]
  have hpos : (0 : WithBot ℕ) < (C (1 / 2 : ℚ) * (1 - X)).degree := by
    rw [hdeg]; exact WithBot.coe_pos.mpr Nat.one_pos
  rw [legendre_def, degree_comp hpos, degree_map_eq_of_injective Int.cast_injective,
    degree_shiftedLegendre, hdeg, mul_one]

/-- The natural degree of `legendre n` is `n`. -/
@[simp]
theorem natDegree_legendre (n : ℕ) : (legendre n).natDegree = n :=
  natDegree_eq_of_degree_eq_some (degree_legendre n)

/-- Every classical Legendre polynomial `legendre n` is nonzero. -/
@[simp]
theorem legendre_ne_zero (n : ℕ) : legendre n ≠ 0 := by
  intro h0; have h1 := legendre_eval_one n; rw [h0, eval_zero] at h1; exact zero_ne_one h1

/-- The leading coefficient of `legendre n` is `(2 * n).choose n / 2 ^ n`. -/
theorem leadingCoeff_legendre (n : ℕ) :
    (legendre n).leadingCoeff = ((2 * n).choose n : ℚ) / 2 ^ n := by
  have hq_nat : (C (1 / 2 : ℚ) * (1 - X)).natDegree = 1 := by
    rw [half_mul_one_sub_X_eq, natDegree_add_C, natDegree_C_mul_X _ (by norm_num)]
  have hq_lc : (C (1 / 2 : ℚ) * (1 - X)).leadingCoeff = -1 / 2 := by
    rw [half_mul_one_sub_X_eq, leadingCoeff_add_of_degree_lt' (by
      rw [degree_C_mul_X (by norm_num), degree_C (by norm_num)]; exact zero_lt_one),
      leadingCoeff_C_mul_X]
  have hshift_lc :
      (shiftedLegendre n).leadingCoeff = (-1 : ℤ) ^ n * ((2 * n).choose n : ℤ) := by
    rw [leadingCoeff, natDegree_shiftedLegendre, coeff_shiftedLegendre, Nat.choose_self,
      Nat.cast_one, mul_one, two_mul]
  rw [legendre_def, leadingCoeff_comp (by rw [hq_nat]; exact one_ne_zero),
    leadingCoeff_map_of_injective Int.cast_injective,
    natDegree_map_eq_of_injective Int.cast_injective, natDegree_shiftedLegendre, hshift_lc, hq_lc]
  simp only [eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
  rw [mul_right_comm, ← mul_pow, show (-1 : ℚ) * (-1 / 2 : ℚ) = 1 / 2 by norm_num,
    one_div, inv_pow, div_eq_mul_inv, mul_comm]

/-- The leading coefficient of `legendre n` is strictly positive. -/
theorem leadingCoeff_legendre_pos (n : ℕ) : 0 < (legendre n).leadingCoeff := by
  rw [leadingCoeff_legendre]
  exact div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (by positivity)

/-- The `n`-th coefficient of `legendre n` equals `(2 * n).choose n / 2 ^ n`. -/
theorem coeff_legendre_self (n : ℕ) :
    (legendre n).coeff n = ((2 * n).choose n : ℚ) / 2 ^ n := by
  have h : (legendre n).coeff (legendre n).natDegree = (legendre n).leadingCoeff := coeff_natDegree
  rw [natDegree_legendre] at h
  exact h.trans (leadingCoeff_legendre n)

end DegreeAndLeadingCoeff

section AlgebraMapAndAeval

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Reflection parity of `legendre n` mapped into `R[X]`. -/
theorem map_legendre_comp_neg (n : ℕ) :
    ((legendre n).map (algebraMap ℚ R)).comp (-X) =
      C ((-1 : R) ^ n) * (legendre n).map (algebraMap ℚ R) := by
  simpa [Polynomial.map_comp, Polynomial.map_neg, map_X] using
    congrArg (Polynomial.map (algebraMap ℚ R)) (legendre_comp_neg n)

/-- Denominator-cleared Bonnet three-term recurrence for `legendre` mapped into `R[X]`. -/
theorem map_legendre_mul_add_two (n : ℕ) :
    C ((n : R) + 2) * (legendre (n + 2)).map (algebraMap ℚ R) =
      C (2 * (n : R) + 3) * X * (legendre (n + 1)).map (algebraMap ℚ R) -
        C ((n : R) + 1) * (legendre n).map (algebraMap ℚ R) := by
  simpa [map_ofNat] using congrArg (Polynomial.map (algebraMap ℚ R)) (legendre_mul_add_two n)

/-- Bonnet three-term recurrence for `legendre` mapped into `R[X]`. -/
theorem map_legendre_add_two (n : ℕ) :
    (legendre (n + 2)).map (algebraMap ℚ R) =
      C (algebraMap ℚ R ((2 * (n : ℚ) + 3) / (n + 2))) * X *
          (legendre (n + 1)).map (algebraMap ℚ R) -
        C (algebraMap ℚ R (((n : ℚ) + 1) / (n + 2))) * (legendre n).map (algebraMap ℚ R) := by
  simpa using congrArg (Polynomial.map (algebraMap ℚ R)) (legendre_add_two n)

/-- Shifted Bonnet three-term recurrence for `1 ≤ n` mapped into `R[X]`. -/
theorem map_legendre_succ_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    (legendre (n + 1)).map (algebraMap ℚ R) =
      C (algebraMap ℚ R ((2 * (n : ℚ) + 1) / (n + 1))) * X *
          (legendre n).map (algebraMap ℚ R) -
        C (algebraMap ℚ R ((n : ℚ) / (n + 1))) * (legendre (n - 1)).map (algebraMap ℚ R) := by
  simpa using congrArg (Polynomial.map (algebraMap ℚ R)) (legendre_succ_of_one_le hn)

/-- Degree of `legendre n` mapped into `R[X]` when `R` is nontrivial. -/
theorem degree_map_legendre [Nontrivial R] (n : ℕ) :
    ((legendre n).map (algebraMap ℚ R)).degree = n := by
  rw [degree_map_eq_of_injective (RingHom.injective (algebraMap ℚ R)), degree_legendre]

/-- Natural degree of `legendre n` mapped into `R[X]` when `R` is nontrivial. -/
theorem natDegree_map_legendre [Nontrivial R] (n : ℕ) :
    ((legendre n).map (algebraMap ℚ R)).natDegree = n := by
  rw [natDegree_map_eq_of_injective (RingHom.injective (algebraMap ℚ R)), natDegree_legendre]

/-- Denominator-cleared Bonnet three-term recurrence under `aeval` in `R`. -/
theorem aeval_legendre_mul_add_two (n : ℕ) (x : R) :
    ((n : R) + 2) * aeval x (legendre (n + 2)) =
      (2 * (n : R) + 3) * x * aeval x (legendre (n + 1)) -
        ((n : R) + 1) * aeval x (legendre n) := by
  simpa [map_ofNat] using congrArg (aeval x) (legendre_mul_add_two n)

/-- Bonnet three-term recurrence under `aeval` in `R`. -/
theorem aeval_legendre_add_two (n : ℕ) (x : R) :
    aeval x (legendre (n + 2)) =
      algebraMap ℚ R ((2 * (n : ℚ) + 3) / (n + 2)) * x * aeval x (legendre (n + 1)) -
        algebraMap ℚ R (((n : ℚ) + 1) / (n + 2)) * aeval x (legendre n) := by
  simpa using congrArg (aeval x) (legendre_add_two n)

/-- Shifted Bonnet three-term recurrence for `1 ≤ n` under `aeval` in `R`. -/
theorem aeval_legendre_succ_of_one_le {n : ℕ} (hn : 1 ≤ n) (x : R) :
    aeval x (legendre (n + 1)) =
      algebraMap ℚ R ((2 * (n : ℚ) + 1) / (n + 1)) * x * aeval x (legendre n) -
        algebraMap ℚ R ((n : ℚ) / (n + 1)) * aeval x (legendre (n - 1)) := by
  simpa using congrArg (aeval x) (legendre_succ_of_one_le hn)

section FieldAlgebra

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- Bonnet three-term recurrence under `aeval` in a `ℚ`-algebra field `K`. -/
theorem aeval_legendre_add_two_div (n : ℕ) (x : K) :
    aeval x (legendre (n + 2)) =
      ((2 * (n : K) + 3) / (n + 2)) * x * aeval x (legendre (n + 1)) -
        (((n : K) + 1) / (n + 2)) * aeval x (legendre n) := by
  simpa only [map_div₀, map_add, map_mul, map_natCast, map_ofNat, map_one] using
    aeval_legendre_add_two n x

/-- Shifted Bonnet three-term recurrence for `1 ≤ n` under `aeval` in a field `K`. -/
theorem aeval_legendre_succ_of_one_le_div {n : ℕ} (hn : 1 ≤ n) (x : K) :
    aeval x (legendre (n + 1)) =
      ((2 * (n : K) + 1) / (n + 1)) * x * aeval x (legendre n) -
        ((n : K) / (n + 1)) * aeval x (legendre (n - 1)) := by
  simpa only [map_div₀, map_add, map_mul, map_natCast, map_ofNat, map_one] using
    aeval_legendre_succ_of_one_le hn x

/-- Bonnet three-term recurrence for `legendre` mapped into `K[X]` over a field `K`. -/
theorem map_legendre_add_two_div (n : ℕ) :
    (legendre (n + 2)).map (algebraMap ℚ K) =
      C ((2 * (n : K) + 3) / (n + 2)) * X * (legendre (n + 1)).map (algebraMap ℚ K) -
        C (((n : K) + 1) / (n + 2)) * (legendre n).map (algebraMap ℚ K) := by
  simpa only [map_div₀, map_add, map_mul, map_natCast, map_ofNat, map_one] using
    map_legendre_add_two (R := K) n

end FieldAlgebra

end AlgebraMapAndAeval

end PaperLib.Polynomial
