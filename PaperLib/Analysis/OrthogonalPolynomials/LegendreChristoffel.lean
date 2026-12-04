module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.RingTheory.Polynomial.ShiftedLegendre
public import PaperLib.Analysis.Approximation.SamplingWidths

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Legendre Polynomials on $[-1, 1]$ and Exact Christoffel Function Identities

This module develops classical Legendre polynomials $P_n$ on $[-1, 1]$ from Mathlib's
`Polynomial.shiftedLegendre`, establishing Rodrigues' formula, Legendre's differential equation,
Bonnet's three-term recurrence, Szegő's uniform bound $|P_n(x)| \le 1$, $L_2([-1, 1])$
orthonormality of $L_k(x) = \sqrt{(2k+1)/2} \, P_k(x)$, and the exact Christoffel constant
$\Lambda_m^2 = m^2 / 2$ under standard Lean axioms.

## Main definitions

* `PaperLib.OrthogonalPolynomials.legendrePoly`: the degree-$n$ Legendre polynomial $P_n \in
  \mathbb{R}[X]$ normalized by $P_n(1) = 1$.
* `PaperLib.OrthogonalPolynomials.normalizedLegendre`: the $L_2([-1, 1])$-normalized Legendre
  system $L_k \colon [-1, 1] \to \mathbb{C}$, $L_k(x) = \sqrt{(2k+1)/2} \, P_k(x)$.

## Main results

* `PaperLib.OrthogonalPolynomials.rodrigues_legendrePoly`: Rodrigues' formula
  $2^n n! \, P_n = \frac{\mathrm{d}^n}{\mathrm{d}X^n} (X^2 - 1)^n$.
* `PaperLib.OrthogonalPolynomials.legendre_differential_eq`: Legendre's differential equation
  $((1 - X^2) P_n')' + n(n+1) P_n = 0$.
* `PaperLib.OrthogonalPolynomials.abs_eval_legendrePoly_le_one`: uniform bound $|P_n(x)| \le 1$
  for all $x \in [-1, 1]$.
* `PaperLib.OrthogonalPolynomials.integral_legendrePoly_mul_eq_zero` and
  `PaperLib.OrthogonalPolynomials.integral_legendrePoly_sq`: orthogonality and squared $L_2$ norm
  $\int_{-1}^1 P_n(x)^2 \, \mathrm{d}x = 2 / (2n + 1)$.
* `PaperLib.OrthogonalPolynomials.orthonormal_normalizedLegendre`: orthonormality of
  `normalizedLegendre` in $L_2([-1, 1])$.
* `PaperLib.OrthogonalPolynomials.eChristoffel_sq_normalizedLegendre`: exact Christoffel identity
  $\Lambda(\mathrm{span}\{L_0, \dots, L_{m-1}\})^2 = m^2 / 2$ on $[-1, 1]$.

## References

* G. Szegő, *Orthogonal Polynomials*, 4th ed., American Mathematical Society Colloquium
  Publications, Vol. 23, Providence, RI, 1975, ISBN 978-0-8218-1023-1.
* C. Bernardi and Y. Maday, *Polynomial interpolation results in Sobolev spaces*, J. Comput. Appl.
  Math. **43** (1992), 53–80, `doi:10.1016/0377-0427(92)90259-Z`.
-/

public section

noncomputable section

open Polynomial MeasureTheory Filter Set PaperLib.Approximation
open scoped ENNReal NNReal Topology ComplexConjugate InnerProductSpace

namespace PaperLib.OrthogonalPolynomials

/-! ### 1. Classical Legendre polynomials and Rodrigues' formula -/

/-- The classical degree-`n` Legendre polynomial $P_n \in \mathbb{R}[X]$ on $[-1, 1]$, defined from
`Polynomial.shiftedLegendre` via the affine map $x \mapsto (1 - x) / 2$. -/
@[expose]
def legendrePoly (n : ℕ) : ℝ[X] :=
  ((Polynomial.shiftedLegendre n).map (Int.castRingHom ℝ)).comp
    (C (1 / 2 : ℝ) * (1 - X))

/-- Evaluation at the right endpoint: $P_n(1) = 1$ for all $n \in \mathbb{N}$. -/
@[simp]
theorem legendrePoly_eval_one (n : ℕ) : (legendrePoly n).eval 1 = 1 := by
  simp only [legendrePoly, eval_comp, eval_mul, eval_C, eval_sub, eval_one, eval_X, sub_self,
    mul_zero]
  rw [← coeff_zero_eq_eval_zero, coeff_map, Polynomial.coeff_shiftedLegendre]
  simp

/-- Evaluation at the left endpoint: $P_n(-1) = (-1)^n$ for all $n \in \mathbb{N}$. -/
@[simp]
theorem legendrePoly_eval_neg_one (n : ℕ) : (legendrePoly n).eval (-1) = (-1 : ℝ) ^ n := by
  have harg : eval (-1 : ℝ) (C (1 / 2 : ℝ) * (1 - X)) = 1 := by simp; norm_num
  rw [legendrePoly, eval_comp, harg]
  have hsymm := Polynomial.shiftedLegendre_eval_symm n (0 : ℝ)
  have h0 : aeval (0 : ℝ) (Polynomial.shiftedLegendre n) = 1 := by
    rw [aeval_def, eval₂_eq_eval_map, ← coeff_zero_eq_eval_zero, coeff_map,
      Polynomial.coeff_shiftedLegendre]
    simp
  have h1 : aeval (1 : ℝ) (Polynomial.shiftedLegendre n) =
      eval (1 : ℝ) ((Polynomial.shiftedLegendre n).map (Int.castRingHom ℝ)) := by
    rw [aeval_def, eval₂_eq_eval_map]
    rfl
  rw [sub_zero, h0, h1] at hsymm
  have hmul := congrArg (fun z : ℝ ↦ (-1 : ℝ) ^ n * z) hsymm
  rw [mul_one, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul] at hmul
  exact hmul.symm

@[simp]
theorem legendrePoly_zero : legendrePoly 0 = 1 := by
  simp [legendrePoly, Polynomial.shiftedLegendre]

/-- The degree of `legendrePoly n` is `n`. -/
@[simp]
theorem natDegree_legendrePoly (n : ℕ) : (legendrePoly n).natDegree = n := by
  rw [legendrePoly]
  have hlin : C (1 / 2 : ℝ) * (1 - (X : ℝ[X])) = C (-1 / 2 : ℝ) * X + C (1 / 2 : ℝ) := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, map_neg]
    ring
  have hdeg_lin : (C (1 / 2 : ℝ) * (1 - (X : ℝ[X]))).natDegree = 1 := by
    rw [hlin]
    compute_degree!
  rw [natDegree_comp, hdeg_lin, mul_one]
  have hmap_deg : ((Polynomial.shiftedLegendre n).map (Int.castRingHom ℝ)).natDegree =
      (Polynomial.shiftedLegendre n).natDegree := by
    refine natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℝ)) _
  rw [hmap_deg, Polynomial.natDegree_shiftedLegendre]

@[simp]
theorem legendrePoly_one : legendrePoly 1 = X := by
  obtain ⟨a, b, hab⟩ := exists_eq_X_add_C_of_natDegree_le_one (natDegree_legendrePoly 1).le
  have h1 := legendrePoly_eval_one 1
  have hm1 := legendrePoly_eval_neg_one 1
  rw [hab] at h1 hm1
  simp only [eval_add, eval_mul, eval_C, eval_X, mul_one, mul_neg, pow_one] at h1 hm1
  have ha : a = 1 := by linarith
  have hb : b = 0 := by linarith
  rw [hab, ha, hb, map_one, one_mul, map_zero, add_zero]

private lemma iterate_derivative_comp_affine (k : ℕ) (P : ℝ[X]) (a b : ℝ) :
    derivative^[k] (P.comp (C a * X + C b)) =
      C (a ^ k) * (derivative^[k] P).comp (C a * X + C b) := by
  induction k generalizing P with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, derivative_C_mul, derivative_comp,
      show derivative (C a * X + C b) = C a by simp,
      Function.iterate_succ_apply', pow_succ, C_mul]
    ring

private lemma map_iterate_derivative_int (k : ℕ) (P : ℤ[X]) :
    (derivative^[k] P).map (Int.castRingHom ℝ) =
      derivative^[k] (P.map (Int.castRingHom ℝ)) := by
  induction k generalizing P with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, ← derivative_map, Function.iterate_succ_apply]

/-- **Rodrigues' formula** for `legendrePoly`:
`2^n * n! * P_n(X) = derivative^[n] ((X^2 - 1)^n)`. -/
theorem rodrigues_legendrePoly (n : ℕ) :
    C ((2 : ℝ) ^ n * (n.factorial : ℝ)) * legendrePoly n =
      derivative^[n] ((X ^ 2 - 1 : ℝ[X]) ^ n) := by
  have hrod_int := congrArg (Polynomial.map (Int.castRingHom ℝ))
    (Polynomial.factorial_mul_shiftedLegendre_eq n)
  rw [Polynomial.map_mul, Polynomial.map_natCast, map_iterate_derivative_int,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_pow,
    Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X] at hrod_int
  have haff : C (1 / 2 : ℝ) * (1 - (X : ℝ[X])) = C (-1 / 2 : ℝ) * X + C (1 / 2 : ℝ) := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, map_neg]
    ring
  have hcomp_poly : (((X : ℝ[X]) ^ n * (1 - X) ^ n)).comp (C (-1 / 2 : ℝ) * X + C (1 / 2 : ℝ)) =
      C ((-1 / 4 : ℝ) ^ n) * (X ^ 2 - 1) ^ n := by
    rw [mul_comp, pow_comp, pow_comp, X_comp, sub_comp, one_comp, X_comp, ← mul_pow]
    have hbase : (C (-1 / 2 : ℝ) * X + C (1 / 2 : ℝ)) *
        (1 - (C (-1 / 2 : ℝ) * X + C (1 / 2 : ℝ))) =
        C (-1 / 4 : ℝ) * (X ^ 2 - 1) := by
      have h1 : (1 : ℝ[X]) = C (1 / 2 : ℝ) + C (1 / 2 : ℝ) := by
        rw [← map_add]
        norm_num
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num,
        show (-1 / 4 : ℝ) = -((1 / 2 : ℝ) * (1 / 2 : ℝ)) by norm_num, map_neg, map_neg, map_mul]
      conv_lhs => rw [h1]
      ring
    rw [hbase, mul_pow, ← C_pow]
  have hit := iterate_derivative_comp_affine n ((X : ℝ[X]) ^ n * (1 - X) ^ n) (-1 / 2) (1 / 2)
  rw [hcomp_poly, iterate_derivative_C_mul, ← hrod_int, mul_comp, natCast_comp] at hit
  have hmul := congrArg (fun Q : ℝ[X] ↦ C ((-4 : ℝ) ^ n) * Q) hit
  rw [← mul_assoc, ← C_mul, ← mul_pow, show (-4 : ℝ) * (-1 / 4 : ℝ) = 1 by norm_num, one_pow,
    C_1, one_mul, ← mul_assoc, ← C_mul, ← mul_pow,
    show (-4 : ℝ) * (-1 / 2 : ℝ) = 2 by norm_num] at hmul
  rw [legendrePoly, haff]
  convert hmul.symm using 1
  rw [← mul_assoc]
  congr 1
  simp [C_mul]

/-! ### 2. Legendre's differential equation, Bonnet recurrence, and uniform bound -/

private lemma derivative_X_sq_sub_one : derivative (X ^ 2 - 1 : ℝ[X]) = C 2 * X := by
  rw [sq, derivative_sub, derivative_mul, derivative_X, derivative_one,
    show (2 : ℝ) = 1 + 1 by norm_num, map_add, map_one]
  ring

private lemma derivative_one_sub_X_sq : derivative (1 - X ^ 2 : ℝ[X]) = -(C 2 * X) := by
  have h : (1 - X ^ 2 : ℝ[X]) = -(X ^ 2 - 1) := by ring
  rw [h, derivative_neg, derivative_X_sq_sub_one]

private lemma iterate_derivative_X_mul (k : ℕ) (F : ℝ[X]) :
    derivative^[k + 1] (X * F) =
      X * derivative^[k + 1] F + C ((k + 1 : ℕ) : ℝ) * derivative^[k] F := by
  induction k generalizing F with
  | zero =>
    simp only [zero_add, Function.iterate_one, Function.iterate_zero, id_eq, Nat.cast_one, C_1,
      one_mul, derivative_mul, derivative_X, add_comm]
  | succ k ih =>
    have hstep : derivative^[k + 1 + 1] (X * F) = derivative (derivative^[k + 1] (X * F)) :=
      Function.iterate_succ_apply' derivative (k + 1) (X * F)
    rw [hstep, ih, derivative_add, derivative_mul, derivative_X, one_mul, derivative_C_mul]
    have h1 : derivative (derivative^[k + 1] F) = derivative^[k + 2] F :=
      (Function.iterate_succ_apply' derivative (k + 1) F).symm
    have h2 : derivative (derivative^[k] F) = derivative^[k + 1] F :=
      (Function.iterate_succ_apply' derivative k F).symm
    have hc : C ((k + 1 + 1 : ℕ) : ℝ) = C ((k + 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_one, map_add, map_one]
    rw [h1, h2, hc]
    ring

private lemma iterate_derivative_quad_mul (k : ℕ) (F : ℝ[X]) :
    derivative^[k + 2] ((X ^ 2 - 1) * F) =
      (X ^ 2 - 1) * derivative^[k + 2] F +
        C (2 * ((k + 2 : ℕ) : ℝ)) * X * derivative^[k + 1] F +
        C (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) * derivative^[k] F := by
  induction k generalizing F with
  | zero =>
    simp only [zero_add, Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    simp only [derivative_mul, derivative_X_sq_sub_one, derivative_add, derivative_C,
      zero_mul, zero_add, derivative_X, mul_one, Nat.cast_ofNat, Nat.cast_one]
    have hc4 : C (2 * (2 : ℝ)) = C 2 + C 2 := by rw [← C_add]; congr 1; ring
    rw [hc4]
    ring
  | succ k ih =>
    have hstep : derivative^[k + 1 + 2] ((X ^ 2 - 1) * F) =
        derivative (derivative^[k + 2] ((X ^ 2 - 1) * F)) :=
      Function.iterate_succ_apply' derivative (k + 2) ((X ^ 2 - 1) * F)
    rw [hstep, ih]
    simp only [derivative_add, derivative_mul, derivative_X_sq_sub_one, derivative_C,
      zero_mul, zero_add, derivative_X, mul_one]
    have h1 : derivative (derivative^[k + 2] F) = derivative^[k + 3] F :=
      (Function.iterate_succ_apply' derivative (k + 2) F).symm
    have h2 : derivative (derivative^[k + 1] F) = derivative^[k + 2] F :=
      (Function.iterate_succ_apply' derivative (k + 1) F).symm
    have h3 : derivative (derivative^[k] F) = derivative^[k + 1] F :=
      (Function.iterate_succ_apply' derivative k F).symm
    rw [h1, h2, h3]
    have hc1 : C (2 : ℝ) + C (2 * ((k + 2 : ℕ) : ℝ)) = C (2 * ((k + 1 + 2 : ℕ) : ℝ)) := by
      rw [← C_add]; congr 1; push_cast; ring
    have hc2 : C (2 * ((k + 2 : ℕ) : ℝ)) + C (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) =
        C (((k + 1 + 2 : ℕ) : ℝ) * ((k + 1 + 1 : ℕ) : ℝ)) := by
      rw [← C_add]; congr 1; push_cast; ring
    calc
      (C 2 * X * derivative^[k + 2] F + (X ^ 2 - 1) * derivative^[k + 3] F) +
          (C (2 * ((k + 2 : ℕ) : ℝ)) * derivative^[k + 1] F +
            C (2 * ((k + 2 : ℕ) : ℝ)) * X * derivative^[k + 2] F) +
          C (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) * derivative^[k + 1] F
          = (X ^ 2 - 1) * derivative^[k + 3] F +
              (C 2 + C (2 * ((k + 2 : ℕ) : ℝ))) * X * derivative^[k + 2] F +
              (C (2 * ((k + 2 : ℕ) : ℝ)) + C (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ))) *
                derivative^[k + 1] F := by ring
      _ = _ := by rw [hc1, hc2]

/-- **Legendre's differential equation**:
`((1 - X^2) * P_n')' + n * (n + 1) * P_n = 0` in `ℝ[X]`. -/
theorem legendre_differential_eq (n : ℕ) :
    derivative ((1 - X ^ 2) * derivative (legendrePoly n)) +
      C ((n : ℝ) * (n + 1)) * legendrePoly n = 0 := by
  rcases n with _ | m
  · simp
  set Q : ℝ[X] := (X ^ 2 - 1) ^ (m + 1)
  have hQ_ident : (X ^ 2 - 1) * derivative Q = C (2 * ((m + 1 : ℕ) : ℝ)) * (X * Q) := by
    simp only [Q, derivative_pow, derivative_X_sq_sub_one, Nat.add_sub_cancel]
    have hpow : (X ^ 2 - 1 : ℝ[X]) * (X ^ 2 - 1) ^ m = (X ^ 2 - 1) ^ (m + 1) := by ring
    rw [C_mul, C_eq_natCast]
    calc
      (X ^ 2 - 1) * (((m + 1 : ℕ) : ℝ[X]) * (X ^ 2 - 1) ^ m * (C 2 * X))
          = C 2 * ((m + 1 : ℕ) : ℝ[X]) * (X * ((X ^ 2 - 1) * (X ^ 2 - 1) ^ m)) := by ring
      _ = C 2 * ((m + 1 : ℕ) : ℝ[X]) * (X * (X ^ 2 - 1) ^ (m + 1)) := by rw [hpow]
  have hlhs := iterate_derivative_quad_mul m (derivative Q)
  have hrhs : derivative^[m + 2] (C (2 * ((m + 1 : ℕ) : ℝ)) * (X * Q)) =
      C (2 * ((m + 1 : ℕ) : ℝ)) *
        (X * derivative^[m + 2] Q + C ((m + 2 : ℕ) : ℝ) * derivative^[m + 1] Q) := by
    rw [iterate_derivative_C_mul, iterate_derivative_X_mul]
  rw [hQ_ident, hrhs] at hlhs
  have hstep1 : derivative^[m + 1] (derivative Q) = derivative^[m + 2] Q := rfl
  have hstep2 : derivative^[m + 2] (derivative Q) = derivative^[m + 3] Q := rfl
  have hstep0 : derivative^[m] (derivative Q) = derivative^[m + 1] Q := rfl
  rw [hstep0, hstep1, hstep2] at hlhs
  -- Rewrite in terms of `D := derivative^[m + 1] Q = C c * legendrePoly (m + 1)`
  set D := derivative^[m + 1] Q
  have hd1 : derivative^[m + 2] Q = derivative D :=
    Function.iterate_succ_apply' derivative (m + 1) Q
  have hd2 : derivative^[m + 3] Q = derivative (derivative D) := by
    rw [show m + 3 = (m + 2) + 1 by omega, Function.iterate_succ_apply', hd1]
  rw [hd1, hd2] at hlhs
  have hode_D : derivative ((1 - X ^ 2) * derivative D) +
      C (((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) + 1)) * D = 0 := by
    rw [derivative_mul, derivative_one_sub_X_sq]
    have hc_diff : C (2 * ((m + 2 : ℕ) : ℝ)) - C (2 * ((m + 1 : ℕ) : ℝ)) = C 2 := by
      rw [← C_sub]; congr 1; push_cast; ring
    have hc_prod : C (2 * ((m + 1 : ℕ) : ℝ)) * C ((m + 2 : ℕ) : ℝ) -
        C (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) =
        C (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1)) := by
      rw [← C_mul, ← C_sub]; congr 1; push_cast; ring
    rw [← hc_diff, ← hc_prod]
    linear_combination hlhs
  have hrod := rodrigues_legendrePoly (m + 1)
  set c : ℝ := (2 : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ)
  have hc_pos : 0 < c := by positivity
  have hD_eq : D = C c * legendrePoly (m + 1) := hrod.symm
  have hpull : (1 - X ^ 2) * derivative D =
      C c * ((1 - X ^ 2) * derivative (legendrePoly (m + 1))) := by
    rw [hD_eq, derivative_C_mul]
    ring
  have hpull2 : C (((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) + 1)) * D =
      C c * (C (((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) + 1)) * legendrePoly (m + 1)) := by
    rw [hD_eq]
    ring
  rw [hpull, derivative_C_mul, hpull2, ← mul_add] at hode_D
  have hinv := congrArg (fun R : ℝ[X] ↦ C c⁻¹ * R) hode_D
  simp only [mul_zero, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc_pos.ne', C_1, one_mul] at hinv
  exact hinv

/-- Differential recurrence `(n + 1) * (P_{n+1} - X * P_n) = (X^2 - 1) * P_n'`. -/
theorem succ_mul_legendrePoly_sub_X_mul (n : ℕ) :
    C ((n + 1 : ℕ) : ℝ) * (legendrePoly (n + 1) - X * legendrePoly n) =
      (X ^ 2 - 1) * derivative (legendrePoly n) := by
  rcases n with _ | m
  · simp
  set Q₁ : ℝ[X] := (X ^ 2 - 1) ^ (m + 1)
  set Q₂ : ℝ[X] := (X ^ 2 - 1) ^ (m + 2)
  have hQ₂_mul : Q₂ = (X ^ 2 - 1) * Q₁ := by simp [Q₁, Q₂, pow_succ, mul_comm]
  have hQ₂_deriv : derivative Q₂ = C (2 * ((m + 2 : ℕ) : ℝ)) * (X * Q₁) := by
    change derivative ((X ^ 2 - 1) ^ ((m + 1) + 1)) = _
    rw [derivative_pow, derivative_X_sq_sub_one, Nat.add_sub_cancel, C_mul, C_eq_natCast]
    change (((m + 2 : ℕ) : ℝ[X]) * Q₁ * (C 2 * X)) = C 2 * ((m + 2 : ℕ) : ℝ[X]) * (X * Q₁)
    ring
  have heq1 : derivative^[m + 2] Q₂ =
      C (2 * ((m + 2 : ℕ) : ℝ)) *
        (X * derivative^[m + 1] Q₁ + C ((m + 1 : ℕ) : ℝ) * derivative^[m] Q₁) := by
    rw [show m + 2 = (m + 1) + 1 by omega, Function.iterate_succ_apply, hQ₂_deriv,
      iterate_derivative_C_mul, iterate_derivative_X_mul]
  have heq2 : derivative^[m + 2] Q₂ =
      (X ^ 2 - 1) * derivative^[m + 2] Q₁ +
        C (2 * ((m + 2 : ℕ) : ℝ)) * X * derivative^[m + 1] Q₁ +
        C (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) * derivative^[m] Q₁ := by
    rw [hQ₂_mul, iterate_derivative_quad_mul]
  have hcomb : derivative^[m + 2] Q₂ -
      C (2 * ((m + 2 : ℕ) : ℝ)) * X * derivative^[m + 1] Q₁ =
      C 2 * ((X ^ 2 - 1) * derivative (derivative^[m + 1] Q₁)) := by
    rw [← Function.iterate_succ_apply' (f := derivative) (n := m + 1)]
    have hc_prod : C (2 * ((m + 2 : ℕ) : ℝ)) * C ((m + 1 : ℕ) : ℝ) =
        C 2 * C (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
      rw [← C_mul, ← C_mul]; congr 1; ring
    have h1 : C (2 * ((m + 2 : ℕ) : ℝ)) * C ((m + 1 : ℕ) : ℝ) * derivative^[m] Q₁ =
        derivative^[m + 2] Q₂ - C (2 * ((m + 2 : ℕ) : ℝ)) * X * derivative^[m + 1] Q₁ := by
      conv_rhs => rw [heq1]
      ring
    have h2 : C (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) * derivative^[m] Q₁ =
        derivative^[m + 2] Q₂ - C (2 * ((m + 2 : ℕ) : ℝ)) * X * derivative^[m + 1] Q₁ -
          (X ^ 2 - 1) * derivative^[m + 2] Q₁ := by
      conv_rhs => rw [heq2]
      ring
    rw [hc_prod, mul_assoc, h2] at h1
    have hC2 : C (2 : ℝ) = (1 : ℝ[X]) + 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, map_add, map_one]
    calc
      derivative^[m + 2] Q₂ - C (2 * ((m + 2 : ℕ) : ℝ)) * X * derivative^[m + 1] Q₁
          = C 2 * (derivative^[m + 2] Q₂ - C (2 * ((m + 2 : ℕ) : ℝ)) * X * derivative^[m + 1] Q₁ -
              (X ^ 2 - 1) * derivative^[m + 2] Q₁) + C 2 * ((X ^ 2 - 1) * derivative^[m + 2] Q₁) -
              (derivative^[m + 2] Q₂ - C (2 * ((m + 2 : ℕ) : ℝ)) * X * derivative^[m + 1] Q₁) := by
        rw [hC2]; ring
      _ = C 2 * ((X ^ 2 - 1) * derivative^[m + 2] Q₁) := by rw [h1]; ring
  set c₁ : ℝ := (2 : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ)
  have hc₁_pos : 0 < c₁ := by positivity
  have hrod₁ : derivative^[m + 1] Q₁ = C c₁ * legendrePoly (m + 1) :=
    (rodrigues_legendrePoly (m + 1)).symm
  have hrod₂ : derivative^[m + 2] Q₂ = C (2 * ((m + 2 : ℕ) : ℝ) * c₁) * legendrePoly (m + 2) := by
    rw [← rodrigues_legendrePoly (m + 2)]
    congr 1; congr 1
    dsimp only [c₁]
    have hfac : (m + 2).factorial = (m + 2) * (m + 1).factorial := Nat.factorial_succ (m + 1)
    have hpow : (2 : ℝ) ^ (m + 2) = 2 * (2 : ℝ) ^ (m + 1) := pow_succ' 2 (m + 1)
    rw [hfac, hpow]
    push_cast
    ring
  rw [hrod₁, hrod₂, derivative_C_mul] at hcomb
  have hfactor : C (2 * c₁) *
      (C ((m + 2 : ℕ) : ℝ) * (legendrePoly (m + 2) - X * legendrePoly (m + 1)) -
        (X ^ 2 - 1) * derivative (legendrePoly (m + 1))) = 0 := by
    have hsplit_c : C (2 * ((m + 2 : ℕ) : ℝ) * c₁) = C (2 * c₁) * C ((m + 2 : ℕ) : ℝ) := by
      rw [← C_mul]; congr 1; ring
    have hsplit_c2 : C (2 * ((m + 2 : ℕ) : ℝ)) = C 2 * C ((m + 2 : ℕ) : ℝ) := by
      rw [← C_mul]
    rw [hsplit_c, hsplit_c2] at hcomb
    have hsub := sub_eq_zero.mpr hcomb
    calc
      C (2 * c₁) * (C ((m + 2 : ℕ) : ℝ) * (legendrePoly (m + 2) - X * legendrePoly (m + 1)) -
          (X ^ 2 - 1) * derivative (legendrePoly (m + 1)))
          = C (2 * c₁) * C ((m + 2 : ℕ) : ℝ) * legendrePoly (m + 2) -
              C 2 * C ((m + 2 : ℕ) : ℝ) * X * (C c₁ * legendrePoly (m + 1)) -
              C 2 * ((X ^ 2 - 1) * (C c₁ * derivative (legendrePoly (m + 1)))) := by
        rw [show C (2 * c₁) = C 2 * C c₁ from map_mul C 2 c₁]; ring
      _ = 0 := hsub
  have hinv := congrArg (fun R : ℝ[X] ↦ C (2 * c₁)⁻¹ * R) hfactor
  simp only [mul_zero, ← mul_assoc, ← C_mul, inv_mul_cancel₀ (by positivity : 2 * c₁ ≠ 0), C_1,
    one_mul] at hinv
  exact sub_eq_zero.mp hinv

/-- **Bonnet's three-term recurrence** for Legendre polynomials:
`(n + 2) * P_{n+2} + (n + 1) * P_n = (2n + 3) * X * P_{n+1}`. -/
theorem bonnet_recurrence_legendrePoly (n : ℕ) :
    C ((n + 2 : ℕ) : ℝ) * legendrePoly (n + 2) +
      C ((n + 1 : ℕ) : ℝ) * legendrePoly n =
      C (2 * (n : ℝ) + 3) * X * legendrePoly (n + 1) := by
  -- Differentiate `(n+1)(P_{n+1} - X P_n) = (X^2 - 1) P_n'` using Legendre's ODE
  have hB_n := succ_mul_legendrePoly_sub_X_mul n
  have hB_succ := succ_mul_legendrePoly_sub_X_mul (n + 1)
  have hdB := congrArg derivative hB_n
  have hode := legendre_differential_eq n
  have hneg_ode : derivative ((X ^ 2 - 1) * derivative (legendrePoly n)) =
      C ((n : ℝ) * (n + 1)) * legendrePoly n := by
    have hneg : (X ^ 2 - 1 : ℝ[X]) * derivative (legendrePoly n) =
        -((1 - X ^ 2) * derivative (legendrePoly n)) := by ring
    rw [hneg, derivative_neg]
    linear_combination -hode
  rw [derivative_C_mul, derivative_sub, derivative_mul, derivative_X, one_mul, hneg_ode] at hdB
  have hc_pos : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hA : derivative (legendrePoly (n + 1)) - X * derivative (legendrePoly n) =
      C ((n + 1 : ℕ) : ℝ) * legendrePoly n := by
    have hmul := congrArg (fun R : ℝ[X] ↦ C ((n + 1 : ℕ) : ℝ)⁻¹ * R) hdB
    simp only [← mul_assoc, ← C_mul] at hmul
    rw [inv_mul_cancel₀ hc_pos, C_1, one_mul] at hmul
    have hc_simp : (((n + 1 : ℕ) : ℝ)⁻¹ * (n : ℝ) * ((n : ℝ) + 1)) = (n : ℝ) := by
      push_cast; field_simp
    rw [hc_simp] at hmul
    calc
      derivative (legendrePoly (n + 1)) - X * derivative (legendrePoly n)
          = (derivative (legendrePoly (n + 1)) -
              (legendrePoly n + X * derivative (legendrePoly n))) + legendrePoly n := by ring
      _ = C (n : ℝ) * legendrePoly n + legendrePoly n := by rw [hmul]
      _ = C ((n + 1 : ℕ) : ℝ) * legendrePoly n := by
        push_cast; rw [C_add, C_1]; ring
  -- Eliminate `P_n'` using `hB_n` and `hA` to get `(X^2 - 1) P_{n+1}' = (n+1)(X P_{n+1} - P_n)`
  have hC : X * derivative (legendrePoly (n + 1)) - derivative (legendrePoly n) =
      C ((n + 1 : ℕ) : ℝ) * legendrePoly (n + 1) := by
    calc
      X * derivative (legendrePoly (n + 1)) - derivative (legendrePoly n)
          = X * (derivative (legendrePoly (n + 1)) - X * derivative (legendrePoly n)) +
              (X ^ 2 - 1) * derivative (legendrePoly n) := by ring
      _ = X * (C ((n + 1 : ℕ) : ℝ) * legendrePoly n) +
            C ((n + 1 : ℕ) : ℝ) * (legendrePoly (n + 1) - X * legendrePoly n) := by
        rw [hA, ← hB_n]
      _ = C ((n + 1 : ℕ) : ℝ) * legendrePoly (n + 1) := by ring
  have hquad_succ : (X ^ 2 - 1) * derivative (legendrePoly (n + 1)) =
      C ((n + 1 : ℕ) : ℝ) * (X * legendrePoly (n + 1) - legendrePoly n) := by
    calc
      (X ^ 2 - 1) * derivative (legendrePoly (n + 1))
          = X * (X * derivative (legendrePoly (n + 1)) - derivative (legendrePoly n)) -
              (derivative (legendrePoly (n + 1)) - X * derivative (legendrePoly n)) := by ring
      _ = X * (C ((n + 1 : ℕ) : ℝ) * legendrePoly (n + 1)) -
            C ((n + 1 : ℕ) : ℝ) * legendrePoly n := by rw [hC, hA]
      _ = C ((n + 1 : ℕ) : ℝ) * (X * legendrePoly (n + 1) - legendrePoly n) := by ring
  rw [hquad_succ] at hB_succ
  have hc_2n3 : C ((n + 2 : ℕ) : ℝ) + C ((n + 1 : ℕ) : ℝ) = C (2 * (n : ℝ) + 3) := by
    rw [← C_add]; congr 1; push_cast; ring
  calc
    C ((n + 2 : ℕ) : ℝ) * legendrePoly (n + 2) + C ((n + 1 : ℕ) : ℝ) * legendrePoly n
        = C ((n + 2 : ℕ) : ℝ) * (legendrePoly (n + 2) - X * legendrePoly (n + 1)) +
            C ((n + 2 : ℕ) : ℝ) * X * legendrePoly (n + 1) +
            C ((n + 1 : ℕ) : ℝ) * legendrePoly n := by ring
    _ = C ((n + 1 : ℕ) : ℝ) * (X * legendrePoly (n + 1) - legendrePoly n) +
          C ((n + 2 : ℕ) : ℝ) * X * legendrePoly (n + 1) +
          C ((n + 1 : ℕ) : ℝ) * legendrePoly n := by rw [hB_succ]
    _ = (C ((n + 2 : ℕ) : ℝ) + C ((n + 1 : ℕ) : ℝ)) * X * legendrePoly (n + 1) := by ring
    _ = C (2 * (n : ℝ) + 3) * X * legendrePoly (n + 1) := by rw [hc_2n3]

/-- **Szegő's uniform bound**: for every $n \in \mathbb{N}$ and every $x \in [-1, 1]$,
`|(legendrePoly n).eval x| ≤ 1`. -/
theorem abs_eval_legendrePoly_le_one (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(legendrePoly n).eval x| ≤ 1 := by
  rcases n with _ | m
  · simp
  set k := m + 1
  set c : ℝ := ((k : ℝ) * (k + 1))⁻¹
  have hc_pos : 0 < c := by positivity
  let E : ℝ[X] := legendrePoly k ^ 2 + C c * (1 - X ^ 2) * derivative (legendrePoly k) ^ 2
  have hdE : derivative E = C (2 * c) * X * derivative (legendrePoly k) ^ 2 := by
    have hode := legendre_differential_eq k
    have hode_exp : (1 - X ^ 2) * derivative (derivative (legendrePoly k)) =
        C 2 * X * derivative (legendrePoly k) - C ((k : ℝ) * (k + 1)) * legendrePoly k := by
      rw [derivative_mul, derivative_one_sub_X_sq] at hode
      exact eq_of_sub_eq_zero (by linear_combination hode)
    have hd_sq : ∀ P : ℝ[X], derivative (P ^ 2) = C 2 * P * derivative P := fun P ↦ by
      rw [sq, derivative_mul, show (2 : ℝ) = 1 + 1 by norm_num, map_add, map_one]
      ring
    have hC2 : C (2 : ℝ) = (1 : ℝ[X]) + 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, map_add, map_one]
    dsimp only [E]
    rw [derivative_add, hd_sq (legendrePoly k), derivative_mul, derivative_mul,
      derivative_C, zero_mul, zero_add, derivative_one_sub_X_sq,
        hd_sq (derivative (legendrePoly k))]
    calc
      C 2 * legendrePoly k * derivative (legendrePoly k) +
          (C c * -(C 2 * X) * derivative (legendrePoly k) ^ 2 +
            C c * (1 - X ^ 2) *
              (C 2 * derivative (legendrePoly k) *
                derivative (derivative (legendrePoly k))))
          = C 2 * legendrePoly k * derivative (legendrePoly k) +
              (C c * -(C 2 * X) * derivative (legendrePoly k) ^ 2 +
                C c * ((1 - X ^ 2) * derivative (derivative (legendrePoly k))) *
                  (C 2 * derivative (legendrePoly k))) := by ring
      _ = C 2 * legendrePoly k * derivative (legendrePoly k) +
              (C c * -(C 2 * X) * derivative (legendrePoly k) ^ 2 +
                C c * (C 2 * X * derivative (legendrePoly k) -
                  C ((k : ℝ) * (k + 1)) * legendrePoly k) *
                  (C 2 * derivative (legendrePoly k))) := by rw [hode_exp]
      _ = (1 - C c * C ((k : ℝ) * (k + 1))) * C 2 * legendrePoly k *
            derivative (legendrePoly k) +
            C c * C 2 * X * derivative (legendrePoly k) ^ 2 := by
        rw [hC2]; ring
      _ = C (2 * c) * X * derivative (legendrePoly k) ^ 2 := by
        rw [← C_mul, inv_mul_cancel₀ (by positivity : (k : ℝ) * (k + 1) ≠ 0), C_1, sub_self,
          zero_mul, zero_mul, zero_mul, zero_add, ← C_mul, mul_comm c 2]
  have hE_one : E.eval 1 = 1 := by simp [E]
  have hE_neg_one : E.eval (-1) = 1 := by
    simp only [E, eval_add, eval_mul, eval_pow, eval_C, eval_sub, eval_one, eval_X,
      legendrePoly_eval_neg_one]
    have h1 : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm k 2, pow_mul]
      norm_num
    rw [h1]
    norm_num
  have hP_sq_le_E : (legendrePoly k).eval x ^ 2 ≤ E.eval x := by
    simp only [E, eval_add, eval_mul, eval_pow, eval_C, eval_sub, eval_one, eval_X]
    have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    nlinarith [sq_nonneg ((derivative (legendrePoly k)).eval x), mul_nonneg hc_pos.le h1x]
  have hE_le_one : E.eval x ≤ 1 := by
    rcases le_total 0 x with hx0 | hx0
    · -- On `[0, 1]`, `E` has non-negative derivative so `E(x) ≤ E(1) = 1`
      have hmono : MonotoneOn (fun t : ℝ ↦ E.eval t) (Set.Icc 0 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) E.continuous.continuousOn
          E.differentiable.differentiableOn fun t ht ↦ ?_
        rw [Polynomial.deriv, hdE]
        simp only [eval_mul, eval_C, eval_X, eval_pow]
        have ht0 : 0 ≤ t := (interior_subset ht).1
        positivity
      exact (hmono ⟨hx0, hx.2⟩ ⟨by norm_num, le_rfl⟩ hx.2).trans_eq hE_one
    · -- On `[-1, 0]`, `E` has non-positive derivative so `E(x) ≤ E(-1) = 1`
      have hanti : AntitoneOn (fun t : ℝ ↦ E.eval t) (Set.Icc (-1) 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc (-1) 0) E.continuous.continuousOn
          E.differentiable.differentiableOn fun t ht ↦ ?_
        rw [Polynomial.deriv, hdE]
        simp only [eval_mul, eval_C, eval_X, eval_pow]
        have ht0 : t ≤ 0 := (interior_subset ht).2
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) ht0) (sq_nonneg _)
      exact (hanti ⟨le_rfl, by norm_num⟩ ⟨hx.1, hx0⟩ hx.1).trans_eq hE_neg_one
  exact abs_le_one_iff_mul_self_le_one.mpr (by nlinarith)

/-! ### 3. Orthogonality, squared $L_2$ norm, and exact Christoffel constant -/

/-- Sturm–Liouville orthogonality of Legendre polynomials on `[-1, 1]`:
for `m ≠ n`, `∫ x in (-1)..1, P_m(x) * P_n(x) = 0`. -/
theorem integral_legendrePoly_mul_eq_zero {m n : ℕ} (hmn : m ≠ n) :
    ∫ x in (-1 : ℝ)..1, (legendrePoly m).eval x * (legendrePoly n).eval x = 0 := by
  let W : ℝ[X] := (1 - X ^ 2) *
    (derivative (legendrePoly m) * legendrePoly n -
      legendrePoly m * derivative (legendrePoly n))
  have hdW : derivative W =
      C ((n : ℝ) * (n + 1) - (m : ℝ) * (m + 1)) * (legendrePoly m * legendrePoly n) := by
    have hodem := eq_neg_of_add_eq_zero_left (legendre_differential_eq m)
    have hoden := eq_neg_of_add_eq_zero_left (legendre_differential_eq n)
    have h1 : derivative ((1 - X ^ 2) * (derivative (legendrePoly m) * legendrePoly n)) =
        derivative ((1 - X ^ 2) * derivative (legendrePoly m)) * legendrePoly n +
          (1 - X ^ 2) * derivative (legendrePoly m) * derivative (legendrePoly n) := by
      rw [← mul_assoc, derivative_mul]
    have h2 : derivative ((1 - X ^ 2) * (legendrePoly m * derivative (legendrePoly n))) =
        derivative ((1 - X ^ 2) * derivative (legendrePoly n)) * legendrePoly m +
          (1 - X ^ 2) * derivative (legendrePoly m) * derivative (legendrePoly n) := by
      rw [mul_comm (legendrePoly m), ← mul_assoc, derivative_mul]
      ring
    dsimp only [W]
    rw [mul_sub, derivative_sub, h1, h2, hodem, hoden, C_sub]
    ring
  have hftc : ∫ x in (-1 : ℝ)..1, (derivative W).eval x = W.eval 1 - W.eval (-1) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ W.hasDerivAt x) ((derivative W).continuous.intervalIntegrable _ _)
  have hW_end : W.eval 1 - W.eval (-1) = 0 := by simp [W]
  rw [hW_end, hdW] at hftc
  simp only [eval_mul, eval_C, intervalIntegral.integral_const_mul] at hftc
  have hne_eig : (n : ℝ) * (n + 1) - (m : ℝ) * (m + 1) ≠ 0 := by
    intro h0
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · have : (m : ℝ) + 1 ≤ n := by exact_mod_cast hlt
      nlinarith
    · have : (n : ℝ) + 1 ≤ m := by exact_mod_cast hgt
      nlinarith
  exact (mul_eq_zero.mp hftc).resolve_left hne_eig

private lemma integral_poly_mul_legendrePoly_eq_zero_of_lt {P : ℝ[X]} {n : ℕ}
    (hdeg : P.natDegree < n) :
    ∫ x in (-1 : ℝ)..1, P.eval x * (legendrePoly n).eval x = 0 := by
  -- Strong induction on `P.natDegree` subtracting leading multiple of `legendrePoly d`
  induction hn_d : P.natDegree using Nat.strong_induction_on generalizing P with
  | ind d ih =>
    by_cases hP0 : P = 0
    · subst hP0; simp
    have hd_lt : d < n := hn_d ▸ hdeg
    let lc_L := (legendrePoly d).leadingCoeff
    have hL_ne : legendrePoly d ≠ 0 := by
      intro h0
      have hd_zero : (legendrePoly d).natDegree = 0 := by simp [h0]
      rw [natDegree_legendrePoly] at hd_zero
      subst hd_zero
      exact absurd legendrePoly_zero (by rw [h0]; exact zero_ne_one)
    have hlc_ne : lc_L ≠ 0 := leadingCoeff_ne_zero.mpr hL_ne
    let c := P.leadingCoeff / lc_L
    let R : ℝ[X] := P - C c * legendrePoly d
    have hP_split : P = C c * legendrePoly d + R := by simp [R]
    have hint_d : ∫ x in (-1 : ℝ)..1,
        (C c * legendrePoly d).eval x * (legendrePoly n).eval x = 0 := by
      simp_rw [eval_mul, eval_C, mul_assoc]
      rw [intervalIntegral.integral_const_mul, integral_legendrePoly_mul_eq_zero hd_lt.ne, mul_zero]
    have hint_R : ∫ x in (-1 : ℝ)..1, R.eval x * (legendrePoly n).eval x = 0 := by
      by_cases hR0 : R = 0
      · simp [hR0]
      have hR_deg : R.natDegree < d := by
        have hcoeff0 : ∀ k : ℕ, d ≤ k → R.coeff k = 0 := by
          intro k hk
          rcases lt_or_eq_of_le hk with hk_gt | rfl
          · have h1 : P.coeff k = 0 := coeff_eq_zero_of_natDegree_lt (hn_d ▸ hk_gt)
            have h2 : (legendrePoly d).coeff k = 0 :=
              coeff_eq_zero_of_natDegree_lt ((natDegree_legendrePoly d).trans_lt hk_gt)
            simp [R, h1, h2]
          · simp only [R, coeff_sub, coeff_C_mul]
            have h1 : P.coeff P.natDegree = P.leadingCoeff := rfl
            have h2 : (legendrePoly d).coeff d = lc_L := by
              dsimp only [lc_L, leadingCoeff]
              rw [natDegree_legendrePoly]
            rw [← hn_d] at h2 ⊢
            rw [h1, h2]
            dsimp only [c]
            rw [div_mul_cancel₀ _ hlc_ne, sub_self]
        by_contra hge
        exact leadingCoeff_ne_zero.mpr hR0 (hcoeff0 R.natDegree (not_lt.mp hge))
      exact ih R.natDegree hR_deg (hR_deg.trans hd_lt) rfl
    rw [hP_split]
    simp_rw [eval_add, add_mul]
    rw [intervalIntegral.integral_add (μ := volume)
      (f := fun x ↦ (C c * legendrePoly d).eval x * (legendrePoly n).eval x)
      (g := fun x ↦ R.eval x * (legendrePoly n).eval x)
      (((C c * legendrePoly d).continuous.mul (legendrePoly n).continuous).intervalIntegrable _ _)
      ((R.continuous.mul (legendrePoly n).continuous).intervalIntegrable _ _)]
    rw [hint_d, hint_R, add_zero]

/-- Exact squared $L_2([-1, 1])$ norm of `legendrePoly n`:
`∫ x in (-1)..1, P_n(x)^2 = 2 / (2n + 1)`. -/
theorem integral_legendrePoly_sq (n : ℕ) :
    ∫ x in (-1 : ℝ)..1, (legendrePoly n).eval x ^ 2 = 2 / (2 * (n : ℝ) + 1) := by
  induction n with
  | zero =>
    simp
    norm_num
  | succ k ih =>
    rcases k with _ | m
    · simp only [zero_add, legendrePoly_one, eval_X, Nat.cast_one]
      have hderiv : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
          HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3) (x ^ 2) x := fun x _ ↦ by
        convert (hasDerivAt_pow 3 x).div_const 3 using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_pow 2).intervalIntegrable _ _)]
      norm_num
    have hbon1 := bonnet_recurrence_legendrePoly m
    have hbon2 := bonnet_recurrence_legendrePoly (m + 1)
    have hint1 : ((m + 2 : ℕ) : ℝ) *
        (∫ x in (-1 : ℝ)..1, (legendrePoly (m + 2)).eval x ^ 2) =
        (2 * (m : ℝ) + 3) *
          ∫ x in (-1 : ℝ)..1, x * (legendrePoly (m + 1)).eval x *
            (legendrePoly (m + 2)).eval x := by
      have hpt : ∀ x : ℝ,
          ((m + 2 : ℕ) : ℝ) * (legendrePoly (m + 2)).eval x ^ 2 +
            ((m + 1 : ℕ) : ℝ) * ((legendrePoly m).eval x * (legendrePoly (m + 2)).eval x) =
            (2 * (m : ℝ) + 3) * (x * (legendrePoly (m + 1)).eval x *
              (legendrePoly (m + 2)).eval x) := by
        intro x
        have hev := congrArg (eval x) hbon1
        simp only [eval_add, eval_mul, eval_C, eval_X] at hev
        linear_combination (legendrePoly (m + 2)).eval x * hev
      have h1 : ∫ x in (-1 : ℝ)..1,
          (((m + 2 : ℕ) : ℝ) * (legendrePoly (m + 2)).eval x ^ 2 +
            ((m + 1 : ℕ) : ℝ) * ((legendrePoly m).eval x * (legendrePoly (m + 2)).eval x)) =
          ∫ x in (-1 : ℝ)..1,
            (2 * (m : ℝ) + 3) * (x * (legendrePoly (m + 1)).eval x *
              (legendrePoly (m + 2)).eval x) := by
        congr 1; ext x; exact hpt x
      have hadd1 := intervalIntegral.integral_add (μ := volume) (a := (-1 : ℝ)) (b := 1)
        (f := fun x ↦ ((m + 2 : ℕ) : ℝ) * (legendrePoly (m + 2)).eval x ^ 2)
        (g := fun x ↦ ((m + 1 : ℕ) : ℝ) * ((legendrePoly m).eval x *
          (legendrePoly (m + 2)).eval x))
        ((Continuous.const_mul ((legendrePoly (m + 2)).continuous.pow 2) _).intervalIntegrable _ _)
        ((Continuous.const_mul
          ((legendrePoly m).continuous.mul (legendrePoly (m + 2)).continuous)
            _).intervalIntegrable _ _)
      rw [hadd1, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_legendrePoly_mul_eq_zero (by omega : m ≠ m + 2), mul_zero, add_zero,
        intervalIntegral.integral_const_mul] at h1
      exact h1
    have hint2 : ((m + 2 : ℕ) : ℝ) *
        (∫ x in (-1 : ℝ)..1, (legendrePoly (m + 1)).eval x ^ 2) =
        (2 * ((m + 1 : ℕ) : ℝ) + 3) *
          ∫ x in (-1 : ℝ)..1, x * (legendrePoly (m + 1)).eval x *
            (legendrePoly (m + 2)).eval x := by
      have hpt : ∀ x : ℝ,
          ((m + 3 : ℕ) : ℝ) * ((legendrePoly (m + 3)).eval x * (legendrePoly (m + 1)).eval x) +
            ((m + 2 : ℕ) : ℝ) * (legendrePoly (m + 1)).eval x ^ 2 =
            (2 * ((m + 1 : ℕ) : ℝ) + 3) * (x * (legendrePoly (m + 1)).eval x *
              (legendrePoly (m + 2)).eval x) := by
        intro x
        have hev := congrArg (eval x) hbon2
        simp only [eval_add, eval_mul, eval_C, eval_X] at hev
        have hidx3 : m + 1 + 2 = m + 3 := rfl
        have hidx2 : m + 1 + 1 = m + 2 := rfl
        rw [hidx3, hidx2] at hev
        linear_combination (legendrePoly (m + 1)).eval x * hev
      have h2 : ∫ x in (-1 : ℝ)..1,
          (((m + 3 : ℕ) : ℝ) * ((legendrePoly (m + 3)).eval x * (legendrePoly (m + 1)).eval x) +
            ((m + 2 : ℕ) : ℝ) * (legendrePoly (m + 1)).eval x ^ 2) =
          ∫ x in (-1 : ℝ)..1,
            (2 * ((m + 1 : ℕ) : ℝ) + 3) * (x * (legendrePoly (m + 1)).eval x *
              (legendrePoly (m + 2)).eval x) := by
        congr 1; ext x; exact hpt x
      have hadd2 := intervalIntegral.integral_add (μ := volume) (a := (-1 : ℝ)) (b := 1)
        (f := fun x ↦ ((m + 3 : ℕ) : ℝ) *
          ((legendrePoly (m + 3)).eval x * (legendrePoly (m + 1)).eval x))
        (g := fun x ↦ ((m + 2 : ℕ) : ℝ) * (legendrePoly (m + 1)).eval x ^ 2)
        ((Continuous.const_mul
          ((legendrePoly (m + 3)).continuous.mul (legendrePoly (m + 1)).continuous)
            _).intervalIntegrable _ _)
        ((Continuous.const_mul ((legendrePoly (m + 1)).continuous.pow 2) _).intervalIntegrable _ _)
      rw [hadd2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_legendrePoly_mul_eq_zero (by omega : m + 3 ≠ m + 1), mul_zero, zero_add,
        intervalIntegral.integral_const_mul] at h2
      exact h2
    rw [ih] at hint2
    have hm2_pos : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have h2m3_pos : (2 * (m : ℝ) + 3) ≠ 0 := by positivity
    have h2m5_pos : (2 * ((m + 1 : ℕ) : ℝ) + 3) ≠ 0 := by positivity
    have h2m3_eq : 2 * ((m + 1 : ℕ) : ℝ) + 1 = 2 * (m : ℝ) + 3 := by push_cast; ring
    have h2m5_eq : 2 * ((m + 1 + 1 : ℕ) : ℝ) + 1 = 2 * ((m + 1 : ℕ) : ℝ) + 3 := by push_cast; ring
    rw [h2m3_eq] at hint2
    rw [h2m5_eq]
    set I_cross := ∫ x in (-1 : ℝ)..1,
      x * (legendrePoly (m + 1)).eval x * (legendrePoly (m + 2)).eval x
    set I_target := ∫ x in (-1 : ℝ)..1, (legendrePoly (m + 2)).eval x ^ 2
    have hcross_val : I_cross =
        ((m + 2 : ℕ) : ℝ) * (2 / (2 * (m : ℝ) + 3)) / (2 * ((m + 1 : ℕ) : ℝ) + 3) :=
      eq_div_of_mul_eq h2m5_pos ((mul_comm _ _).trans hint2.symm)
    have htarget_val : I_target = (2 * (m : ℝ) + 3) * I_cross / ((m + 2 : ℕ) : ℝ) :=
      eq_div_of_mul_eq hm2_pos ((mul_comm _ _).trans hint1)
    rw [htarget_val, hcross_val]
    field_simp

/-- The $L_2([-1, 1])$-normalized complex-valued Legendre basis function
$L_k(x) = \sqrt{(2k + 1) / 2} \, P_k(x)$ on `Set.Icc (-1 : ℝ) 1`. -/
@[expose]
def normalizedLegendre (k : ℕ) (x : Set.Icc (-1 : ℝ) 1) : ℂ :=
  ((Real.sqrt ((2 * (k : ℝ) + 1) / 2) * (legendrePoly k).eval x.1 : ℝ) : ℂ)

/-- Pointwise bound `‖normalizedLegendre k x‖ ^ 2 ≤ (2k + 1) / 2` on `[-1, 1]`, with equality at
`x = 1`. -/
theorem norm_sq_normalizedLegendre_le (k : ℕ) (x : Set.Icc (-1 : ℝ) 1) :
    ‖normalizedLegendre k x‖ ^ 2 ≤ (2 * (k : ℝ) + 1) / 2 := by
  have hnn : 0 ≤ (2 * (k : ℝ) + 1) / 2 := by positivity
  rw [normalizedLegendre, Complex.norm_real, norm_mul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hnn,
    Real.norm_eq_abs, sq_abs]
  have habs := abs_eval_legendrePoly_le_one k x.2
  have hsq : (legendrePoly k).eval x.1 ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg ((legendrePoly k).eval x.1)]
  exact mul_le_of_le_one_right hnn hsq

/-- At the right endpoint `x = 1`, `‖normalizedLegendre k ⟨1, _⟩‖ ^ 2 = (2k + 1) / 2`. -/
@[simp]
theorem norm_sq_normalizedLegendre_one (k : ℕ) :
    ‖normalizedLegendre k ⟨1, by norm_num⟩‖ ^ 2 = (2 * (k : ℝ) + 1) / 2 := by
  have hnn : 0 ≤ (2 * (k : ℝ) + 1) / 2 := by positivity
  rw [normalizedLegendre, Complex.norm_real, legendrePoly_eval_one, mul_one,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hnn]

/-- Restricted Lebesgue measure `Measure.comap Subtype.val volume` on `Set.Icc (-1 : ℝ) 1`. -/
@[expose]
def legendreIntervalMeasure : Measure (Set.Icc (-1 : ℝ) 1) :=
  Measure.comap Subtype.val (volume : Measure ℝ)

/-- `legendreIntervalMeasure` has finite total mass `2` on `Set.Icc (-1 : ℝ) 1`. -/
instance isFiniteMeasure_legendreIntervalMeasure : IsFiniteMeasure legendreIntervalMeasure := by
  refine ⟨?_⟩
  rw [legendreIntervalMeasure, Measure.comap_apply _ Subtype.val_injective
    (fun s hs ↦ (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image' hs) _
    MeasurableSet.univ, Subtype.coe_image_univ]
  exact measure_Icc_lt_top

/-- Each `normalizedLegendre k` belongs to $L_2([-1, 1])$ with respect to
`legendreIntervalMeasure`. -/
theorem memLp_normalizedLegendre (k : ℕ) :
    MemLp (normalizedLegendre k) 2 legendreIntervalMeasure := by
  have hcont : Continuous (normalizedLegendre k) := by
    unfold normalizedLegendre
    fun_prop
  exact MemLp.of_bound hcont.aestronglyMeasurable (Real.sqrt ((2 * (k : ℝ) + 1) / 2))
    (Eventually.of_forall fun x ↦ by
      have hsq := norm_sq_normalizedLegendre_le k x
      exact Real.le_sqrt_of_sq_le hsq)

/-- Orthonormality of `(normalizedLegendre k)_{k ∈ ℕ}` in $L_2([-1, 1])$. -/
theorem orthonormal_normalizedLegendre :
    Orthonormal ℂ fun k : ℕ ↦ (memLp_normalizedLegendre k).toLp (normalizedLegendre k) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [L2.inner_def]
  let f_ij : Set.Icc (-1 : ℝ) 1 → ℝ := fun x ↦
    Real.sqrt ((2 * (i : ℝ) + 1) / 2) * Real.sqrt ((2 * (j : ℝ) + 1) / 2) *
      ((legendrePoly i).eval x.1 * (legendrePoly j).eval x.1)
  have hae : (fun x : Set.Icc (-1 : ℝ) 1 ↦
      ⟪(memLp_normalizedLegendre i).toLp (normalizedLegendre i) x,
        (memLp_normalizedLegendre j).toLp (normalizedLegendre j) x⟫_ℂ) =ᵐ[legendreIntervalMeasure]
      fun x : Set.Icc (-1 : ℝ) 1 ↦ (f_ij x : ℂ) := by
    filter_upwards [(memLp_normalizedLegendre i).coeFn_toLp,
      (memLp_normalizedLegendre j).coeFn_toLp] with x hxi hxj
    rw [hxi, hxj]
    have hreal : ∀ a b : ℝ, ⟪(a : ℂ), (b : ℂ)⟫_ℂ = ((a * b : ℝ) : ℂ) :=
      fun a b ↦ by simp [mul_comm]
    rw [normalizedLegendre, normalizedLegendre, hreal]
    dsimp only [f_ij]
    congr 1
    ring
  rw [integral_congr_ae hae, integral_complex_ofReal]
  dsimp only [f_ij]
  have hsub_int : ∫ x : Set.Icc (-1 : ℝ) 1,
      Real.sqrt ((2 * (i : ℝ) + 1) / 2) * Real.sqrt ((2 * (j : ℝ) + 1) / 2) *
        ((legendrePoly i).eval x.1 * (legendrePoly j).eval x.1) ∂legendreIntervalMeasure =
      Real.sqrt ((2 * (i : ℝ) + 1) / 2) * Real.sqrt ((2 * (j : ℝ) + 1) / 2) *
        ∫ t in (-1 : ℝ)..1, (legendrePoly i).eval t * (legendrePoly j).eval t := by
    rw [legendreIntervalMeasure,
      MeasureTheory.integral_subtype_comap measurableSet_Icc
        (fun t : ℝ ↦ Real.sqrt ((2 * (i : ℝ) + 1) / 2) * Real.sqrt ((2 * (j : ℝ) + 1) / 2) *
          ((legendrePoly i).eval t * (legendrePoly j).eval t)),
      integral_const_mul,
      MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  rw [hsub_int]
  by_cases hij : i = j
  · subst hij
    have hnn : 0 ≤ (2 * (i : ℝ) + 1) / 2 := by positivity
    simp only [↓reduceIte, ← sq (eval _ (legendrePoly i)), integral_legendrePoly_sq,
      ← Real.sqrt_mul hnn, ← sq, Real.sqrt_sq hnn]
    have hpos : (2 * (i : ℝ) + 1) ≠ 0 := by positivity
    have h1 : (2 * (i : ℝ) + 1) / 2 * (2 / (2 * (i : ℝ) + 1)) = 1 := by field_simp
    rw [h1, Complex.ofReal_one]
  · simp [hij, integral_legendrePoly_mul_eq_zero hij]

/-- Sum of squared norms at `x = 1`: $\sum_{k=0}^{m-1} (2k + 1) / 2 = m^2 / 2$. -/
theorem sum_legendre_weights (m : ℕ) :
    (∑ k : Fin m, (2 * (k.1 : ℝ) + 1) / 2) = (m : ℝ) ^ 2 / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

/-- **Exact Christoffel constant for Legendre polynomials on $[-1, 1]$**:
for every $m \in \mathbb{N}$,
`eChristoffel (span {L_0, …, L_{m-1}}) legendreIntervalMeasure ^ 2 = ENNReal.ofReal (m^2 / 2)`. -/
theorem eChristoffel_sq_normalizedLegendre (m : ℕ) :
    eChristoffel (Submodule.span ℂ (Set.range fun k : Fin m ↦ normalizedLegendre k.1))
      legendreIntervalMeasure ^ 2 =
      ENNReal.ofReal ((m : ℝ) ^ 2 / 2) := by
  have horth_m : Orthonormal ℂ fun k : Fin m ↦
      (memLp_normalizedLegendre k.1).toLp (normalizedLegendre k.1) :=
    orthonormal_normalizedLegendre.comp (fun k : Fin m ↦ k.1) (fun _ _ h ↦ Fin.ext h)
  rw [eChristoffel_sq_eq_eLpNorm_sum_norm_sq (fun k : Fin m ↦ memLp_normalizedLegendre k.1) horth_m]
  rcases eq_or_ne m 0 with rfl | hmnz
  · simp
  set g : Set.Icc (-1 : ℝ) 1 → ℝ := fun x ↦ ∑ k : Fin m, ‖normalizedLegendre k.1 x‖ ^ 2
  have hg_cont : Continuous g := by
    unfold g normalizedLegendre
    fun_prop
  apply le_antisymm
  · rw [eLpNorm_exponent_top hg_cont.aestronglyMeasurable, eLpNormEssSup]
    refine essSup_le_of_ae_le _ (Eventually.of_forall fun x ↦ ?_)
    have hx_le : g x ≤ (m : ℝ) ^ 2 / 2 := by
      calc
        g x ≤ ∑ k : Fin m, (2 * (k.1 : ℝ) + 1) / 2 :=
          Finset.sum_le_sum fun k _ ↦ norm_sq_normalizedLegendre_le k.1 x
        _ = (m : ℝ) ^ 2 / 2 := sum_legendre_weights m
    have hnn : 0 ≤ g x := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    change ‖g x‖ₑ ≤ ENNReal.ofReal ((m : ℝ) ^ 2 / 2)
    rw [← ofReal_norm (g x), Real.norm_of_nonneg hnn]
    exact ENNReal.ofReal_le_ofReal hx_le
  · rw [eLpNorm_exponent_top hg_cont.aestronglyMeasurable]
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    let x₁ : Set.Icc (-1 : ℝ) 1 := ⟨1, by norm_num⟩
    have hg1 : g x₁ = (m : ℝ) ^ 2 / 2 := by
      simp [g, x₁, norm_sq_normalizedLegendre_one, sum_legendre_weights]
    have hopen : IsOpen {x : Set.Icc (-1 : ℝ) 1 | (m : ℝ) ^ 2 / 2 - (ε : ℝ) < g x} :=
      isOpen_lt continuous_const hg_cont
    have hx₁_mem : x₁ ∈ {x : Set.Icc (-1 : ℝ) 1 | (m : ℝ) ^ 2 / 2 - (ε : ℝ) < g x} := by
      change (m : ℝ) ^ 2 / 2 - (ε : ℝ) < g x₁
      rw [hg1]
      have hε_pos : (0 : ℝ) < ε := by exact_mod_cast hε
      linarith
    rw [Metric.isOpen_iff] at hopen
    obtain ⟨δ, hδ_pos, hball⟩ := hopen x₁ hx₁_mem
    let r := min (δ / 2) 1
    have hr_pos : 0 < r := lt_min (by positivity) (by norm_num)
    have hr_le1 : r ≤ 1 := min_le_right _ _
    let U : Set (Set.Icc (-1 : ℝ) 1) := Subtype.val ⁻¹' Set.Ioo (1 - r) 1
    have hU_sub : U ⊆ Metric.ball x₁ δ := by
      intro x hx
      rw [Set.mem_preimage, Set.mem_Ioo] at hx
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      have hr_lt : r < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
      constructor <;> linarith
    have hU_meas_pos : 0 < legendreIntervalMeasure U := by
      have hsub_eq : Subtype.val '' U = Set.Ioo (1 - r) 1 := by
        ext t
        simp only [U, Set.mem_image, Set.mem_preimage, Set.mem_Ioo, Subtype.exists]
        constructor
        · rintro ⟨_, _, ht, rfl⟩; exact ht
        · intro ht
          exact ⟨t, ⟨by linarith [ht.1, hr_le1], ht.2.le⟩, ht, rfl⟩
      rw [legendreIntervalMeasure, Measure.comap_apply _ Subtype.val_injective
        (fun s hs ↦ (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image' hs)
        _ (measurableSet_Ioo.preimage measurable_subtype_coe), hsub_eq, Real.volume_Ioo]
      simp [hr_pos]
    have hle_ess : ENNReal.ofReal ((m : ℝ) ^ 2 / 2 - (ε : ℝ)) ≤
        eLpNormEssSup g legendreIntervalMeasure := by
      by_contra hlt
      push Not at hlt
      have hae := eNorm_ae_le_eLpNormEssSup g legendreIntervalMeasure
      have hU_null : legendreIntervalMeasure
          {x | eLpNormEssSup g legendreIntervalMeasure < ‖g x‖ₑ} = 0 := by
        rw [ae_iff] at hae
        convert hae using 2
        ext x; simp
      have hU_in : U ⊆ {x | eLpNormEssSup g legendreIntervalMeasure < ‖g x‖ₑ} := by
        intro x hx
        have hxg : (m : ℝ) ^ 2 / 2 - (ε : ℝ) < g x := hball (hU_sub hx)
        change eLpNormEssSup g legendreIntervalMeasure < ‖g x‖ₑ
        refine lt_of_lt_of_le hlt ?_
        have hnn : 0 ≤ g x := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        rw [← ofReal_norm (g x), Real.norm_of_nonneg hnn]
        exact ENNReal.ofReal_le_ofReal hxg.le
      exact hU_meas_pos.ne' (measure_mono_null hU_in hU_null)
    have hsub_add : ENNReal.ofReal ((m : ℝ) ^ 2 / 2) ≤
        ENNReal.ofReal ((m : ℝ) ^ 2 / 2 - (ε : ℝ)) + (ε : ℝ≥0∞) := by
      have h1 : (m : ℝ) ^ 2 / 2 = ((m : ℝ) ^ 2 / 2 - (ε : ℝ)) + (ε : ℝ) := by ring
      conv_lhs => rw [h1]
      refine ENNReal.ofReal_add_le.trans ?_
      simp
    exact hsub_add.trans (by gcongr)

end PaperLib.OrthogonalPolynomials
