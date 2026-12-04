module

public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
public import PaperLib.Analysis.OrthogonalPolynomials.FormalMoment
public import PaperLib.Analysis.OrthogonalPolynomials.Hermite
public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre
public import PaperLib.Analysis.OrthogonalPolynomials.Legendre
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality

/-!
# Hankel Determinantal Polynomials, Rodrigues Formulas, and Bochner Rigidity

Develops three classical pillars of univariate orthogonal polynomial theory on top of
`PaperLib.Analysis.OrthogonalPolynomials.FormalMoment` and the algebraic/analytic Jacobi,
Legendre, Laguerre, and Hermite libraries:

1. **Hankel determinantal orthogonal polynomials** (`Polynomial.hankelDetMatrix`,
   `Polynomial.hankelDetPoly`, `Polynomial.hankelMinorScalar`): for any linear moment functional
   `L : R[X] →ₗ[R] R` over a commutative ring `R`, the `(k + 1) × (k + 1)` Hankel-monomial
   determinant with top `k` rows `C (L (X ^ (i + j)))` and bottom row `X ^ j` expands along its
   bottom row with constant cofactor minors, has `natDegree ≤ k` and degree-`k` coefficient
   `(hankelMatrix L k).det`, and annihilates every lower monomial `X ^ l` (`l < k`) under `L` by row
   repetition.
2. **Analytic real-line `iteratedDeriv` Rodrigues formulas** for the four classical families:
   Legendre (`rodrigues_iteratedDeriv_legendre`, `rodrigues_iteratedDeriv_one_sub_sq_legendre`,
   `jacobiPoly_zero_zero_eq_map_legendre`, and `integral_legendre_mul_Icc`), Jacobi
   (`rodrigues_iteratedDeriv_jacobiPoly` on `(-1, 1)`), Laguerre (`rodrigues_iteratedDeriv_laguerre`
   and `integral_laguerre_mul_exp_neg_Ioi`), and physicists' Hermite
   (`rodrigues_iteratedDeriv_physicistsHermite` and `integral_physicistsHermite_mul_exp_neg_sq`).
3. **Bochner degree rigidity** (`natDegree_le_of_secondOrder_poly_eigenfamily`): any second-order
   polynomial differential operator `P * Y'' + Q * Y'` admitting degree-`1` and degree-`2`
   polynomial eigenfunctions over a characteristic-zero integral domain satisfies
   `Q.natDegree ≤ 1` and `P.natDegree ≤ 2`.

## Main declarations

* `Polynomial.hankelDetMatrix`, `Polynomial.hankelDetPoly`, `Polynomial.hankelMinorScalar`,
  `Polynomial.hankelDetPoly_zero`, `Polynomial.hankelDetPoly_one`,
  `Polynomial.hankelDetPoly_eq_sum`, `Polynomial.natDegree_hankelDetPoly_le`,
  `Polynomial.coeff_hankelDetPoly_self`, `Polynomial.natDegree_hankelDetPoly`,
  `Polynomial.leadingCoeff_hankelDetPoly`, `Polynomial.apply_X_pow_mul_hankelDetPoly_eq_zero`,
  `Polynomial.pairwise_apply_mul_hankelDetPoly_eq_zero`,
  `Polynomial.pairwise_polyInner_smul_hankelDetPoly_eq_zero`.
* `Polynomial.rodrigues_iteratedDeriv_legendre`,
  `Polynomial.rodrigues_iteratedDeriv_one_sub_sq_legendre`,
  `Polynomial.jacobiPoly_zero_zero_eq_map_legendre`, `Polynomial.integral_legendre_mul_Icc`,
  `Polynomial.rodrigues_iteratedDeriv_jacobiPoly`,
  `Polynomial.rodrigues_iteratedDeriv_laguerre`, `Polynomial.integral_laguerre_mul_exp_neg_Ioi`,
  `Polynomial.rodrigues_iteratedDeriv_physicistsHermite`,
  `Polynomial.integral_physicistsHermite_mul_exp_neg_sq`.
* `Polynomial.natDegree_le_of_secondOrder_poly_eigenfamily`.
-/

public section

open PaperLib.Polynomial

noncomputable section

open Finset MeasureTheory
open scoped Nat

namespace Polynomial

/-! ### 1. Hankel Determinantal Orthogonal Polynomials -/

section HankelDeterminant

variable {R : Type*} [CommRing R]

/-- The `(k + 1) × (k + 1)` matrix over `R[X]` whose first `k` rows store the scalar moments
`C (L (X ^ (i + j)))` (`0 ≤ i < k`, `0 ≤ j ≤ k`) and whose last row stores the monomials `X ^ j`
(`0 ≤ j ≤ k`). -/
def hankelDetMatrix (L : R[X] →ₗ[R] R) (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) R[X] :=
  Matrix.of fun i j : Fin (k + 1) ↦
    if i.val < k then C (L (X ^ (i.val + j.val))) else X ^ j.val

theorem hankelDetMatrix_def (L : R[X] →ₗ[R] R) (k : ℕ) :
    hankelDetMatrix L k =
      Matrix.of fun i j : Fin (k + 1) ↦
        if i.val < k then C (L (X ^ (i.val + j.val))) else X ^ j.val := by
  rfl

@[simp]
theorem hankelDetMatrix_apply (L : R[X] →ₗ[R] R) (k : ℕ) (i j : Fin (k + 1)) :
    hankelDetMatrix L k i j =
      if i.val < k then C (L (X ^ (i.val + j.val))) else X ^ j.val := by
  rfl

/-- The `k`-th unnormalized Hankel determinantal polynomial `det (hankelDetMatrix L k)`. -/
def hankelDetPoly (L : R[X] →ₗ[R] R) (k : ℕ) : R[X] :=
  (hankelDetMatrix L k).det

theorem hankelDetPoly_def (L : R[X] →ₗ[R] R) (k : ℕ) :
    hankelDetPoly L k = (hankelDetMatrix L k).det := by
  rfl

/-- Scalar `k × k` cofactor minor of `hankelDetMatrix L k` obtained by deleting row `k` and
column `j`. -/
def hankelMinorScalar (L : R[X] →ₗ[R] R) (k : ℕ) (j : Fin (k + 1)) :
    Matrix (Fin k) (Fin k) R :=
  Matrix.of fun r c : Fin k ↦ L (X ^ (r.val + (j.succAbove c).val))

theorem hankelMinorScalar_def (L : R[X] →ₗ[R] R) (k : ℕ) (j : Fin (k + 1)) :
    hankelMinorScalar L k j =
      Matrix.of fun r c : Fin k ↦ L (X ^ (r.val + (j.succAbove c).val)) := by
  rfl

@[simp]
theorem hankelMinorScalar_apply (L : R[X] →ₗ[R] R) (k : ℕ) (j : Fin (k + 1)) (r c : Fin k) :
    hankelMinorScalar L k j r c = L (X ^ (r.val + (j.succAbove c).val)) := by
  rfl

@[simp]
theorem hankelDetPoly_zero (L : R[X] →ₗ[R] R) :
    hankelDetPoly L 0 = 1 := by
  simp [hankelDetPoly_def]

theorem hankelDetPoly_one (L : R[X] →ₗ[R] R) :
    hankelDetPoly L 1 = C (L 1) * X - C (L X) := by
  rw [hankelDetPoly_def, Matrix.det_fin_two]
  simp [hankelDetMatrix_apply]

private lemma submatrix_hankelDetMatrix_last (L : R[X] →ₗ[R] R) (k : ℕ) (j : Fin (k + 1)) :
    (hankelDetMatrix L k).submatrix (Fin.last k).succAbove j.succAbove =
      C.mapMatrix (hankelMinorScalar L k j) := by
  ext r c
  simp [hankelDetMatrix_apply, hankelMinorScalar_apply, r.isLt]

/-- Laplace expansion of `hankelDetPoly L k` along the last row into monomials `X ^ j`. -/
theorem hankelDetPoly_eq_sum (L : R[X] →ₗ[R] R) (k : ℕ) :
    hankelDetPoly L k =
      ∑ j : Fin (k + 1),
        C ((-1 : R) ^ (k + j.val) * (hankelMinorScalar L k j).det) * X ^ j.val := by
  rw [hankelDetPoly_def, Matrix.det_succ_row (hankelDetMatrix L k) (Fin.last k)]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [submatrix_hankelDetMatrix_last, ← RingHom.map_det]
  simp only [hankelDetMatrix_apply, Fin.val_last, lt_self_iff_false, ↓reduceIte,
    map_mul, map_pow, map_neg, map_one]
  ring

/-- Every Hankel determinantal polynomial `hankelDetPoly L k` has `natDegree ≤ k`. -/
theorem natDegree_hankelDetPoly_le (L : R[X] →ₗ[R] R) (k : ℕ) :
    (hankelDetPoly L k).natDegree ≤ k := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun n hnk ↦ ?_
  rw [hankelDetPoly_eq_sum, ← lcoeff_apply (R := R), map_sum]
  refine sum_eq_zero fun j _ ↦ ?_
  have hne : n ≠ j.val := by omega
  simp only [lcoeff_apply, coeff_C_mul, coeff_X_pow, hne, ↓reduceIte, mul_zero]

/-- The `X ^ k`-coefficient of `hankelDetPoly L k` equals `(hankelMatrix L k).det`. -/
@[simp]
theorem coeff_hankelDetPoly_self (L : R[X] →ₗ[R] R) (k : ℕ) :
    (hankelDetPoly L k).coeff k = (hankelMatrix L k).det := by
  rw [hankelDetPoly_eq_sum, ← lcoeff_apply (R := R), map_sum]
  rw [sum_eq_single (Fin.last k)]
  · simp only [lcoeff_apply, coeff_C_mul, coeff_X_pow, Fin.val_last, ↓reduceIte, mul_one]
    have hpow : (-1 : R) ^ (k + k) = 1 := by
      rw [← two_mul, pow_mul, neg_one_sq, one_pow]
    have hmat : hankelMinorScalar L k (Fin.last k) = hankelMatrix L k := by
      ext r c
      simp [hankelMinorScalar_apply, Fin.succAbove_last, hankelMatrix_apply]
    rw [hpow, one_mul, hmat]
  · intro j _ hj
    have hne : k ≠ j.val := fun h ↦ hj (Fin.ext h.symm)
    simp only [lcoeff_apply, coeff_C_mul, coeff_X_pow, hne, ↓reduceIte, mul_zero]
  · intro h
    exact absurd (mem_univ _) h

/-- When `(hankelMatrix L k).det ≠ 0`, `hankelDetPoly L k` has exact degree `k`. -/
theorem natDegree_hankelDetPoly {L : R[X] →ₗ[R] R} {k : ℕ}
    (hdet : (hankelMatrix L k).det ≠ 0) :
    (hankelDetPoly L k).natDegree = k :=
  le_antisymm (natDegree_hankelDetPoly_le L k)
    (le_natDegree_of_ne_zero (by simpa using hdet))

/-- When `(hankelMatrix L k).det ≠ 0`, the leading coefficient of `hankelDetPoly L k` is
`(hankelMatrix L k).det`. -/
theorem leadingCoeff_hankelDetPoly {L : R[X] →ₗ[R] R} {k : ℕ}
    (hdet : (hankelMatrix L k).det ≠ 0) :
    (hankelDetPoly L k).leadingCoeff = (hankelMatrix L k).det := by
  rw [leadingCoeff, natDegree_hankelDetPoly hdet, coeff_hankelDetPoly_self]

/-- **Hankel monomial orthogonality**: for every `l < k`, `L (X ^ l * hankelDetPoly L k) = 0`. -/
theorem apply_X_pow_mul_hankelDetPoly_eq_zero (L : R[X] →ₗ[R] R) {l k : ℕ} (hlk : l < k) :
    L (X ^ l * hankelDetPoly L k) = 0 := by
  let M : Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
    Matrix.of fun i j : Fin (k + 1) ↦
      if i.val < k then L (X ^ (i.val + j.val)) else L (X ^ (l + j.val))
  have hrow_eq : M ⟨l, Nat.lt_succ_of_lt hlk⟩ = M (Fin.last k) := by
    ext j
    simp [M, hlk]
  have hrow_ne : (⟨l, Nat.lt_succ_of_lt hlk⟩ : Fin (k + 1)) ≠ Fin.last k := by
    intro h
    have := congrArg Fin.val h
    simp only [Fin.val_last] at this
    omega
  have hdet0 : M.det = 0 := Matrix.det_zero_of_row_eq hrow_ne hrow_eq
  have hexp : L (X ^ l * hankelDetPoly L k) = M.det := by
    rw [hankelDetPoly_eq_sum, mul_sum, map_sum, Matrix.det_succ_row M (Fin.last k)]
    refine sum_congr rfl fun j _ ↦ ?_
    have hsub : M.submatrix (Fin.last k).succAbove j.succAbove = hankelMinorScalar L k j := by
      ext r c
      simp [M, hankelMinorScalar_apply, r.isLt]
    have hmul : X ^ l * (C ((-1 : R) ^ (k + j.val) * (hankelMinorScalar L k j).det) * X ^ j.val) =
        ((-1 : R) ^ (k + j.val) * (hankelMinorScalar L k j).det) • X ^ (l + j.val) := by
      rw [Algebra.smul_def, algebraMap_eq, pow_add]
      ring
    rw [hmul, LinearMap.map_smul, smul_eq_mul, hsub]
    simp only [M, Matrix.of_apply, Fin.val_last, lt_self_iff_false, ↓reduceIte]
    ring
  exact hexp.trans hdet0

/-- **Pairwise orthogonality of Hankel determinantal polynomials**: for `i ≠ j` and arbitrary
scalars `c_i, c_j : R`, `L ((c_i • hankelDetPoly L i) * (c_j • hankelDetPoly L j)) = 0`. -/
theorem pairwise_apply_mul_hankelDetPoly_eq_zero (L : R[X] →ₗ[R] R) (c : ℕ → R) {i j : ℕ}
    (hij : i ≠ j) :
    L ((c i • hankelDetPoly L i) * (c j • hankelDetPoly L j)) = 0 := by
  refine pairwise_apply_mul_eq_zero_of_forall_lt_X_pow
    (P := fun n ↦ c n • hankelDetPoly L n)
    (fun n ↦ (natDegree_smul_le (c n) _).trans (natDegree_hankelDetPoly_le L n))
    (fun n m hmn ↦ ?_) hij
  have hsmul : X ^ m * (c n • hankelDetPoly L n) = c n • (X ^ m * hankelDetPoly L n) :=
    mul_smul_comm (c n) (X ^ m) (hankelDetPoly L n)
  rw [hsmul, LinearMap.map_smul, apply_X_pow_mul_hankelDetPoly_eq_zero L hmn, smul_zero]

private lemma integrable_eval_of_integrable_pow {μ : Measure ℝ}
    (hμ : ∀ m : ℕ, Integrable (fun x : ℝ ↦ x ^ m) μ) (Q : ℝ[X]) :
    Integrable (fun x : ℝ ↦ Q.eval x) μ := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    have hadd : (fun x : ℝ ↦ (p + q).eval x) =
        (fun x : ℝ ↦ p.eval x) + (fun x : ℝ ↦ q.eval x) := by
      ext x
      simp
    rw [hadd]
    exact hp.add hq
  | monomial n a =>
    have hpt : (fun x : ℝ ↦ (monomial n a).eval x) = fun x : ℝ ↦ a * x ^ n := by
      ext x
      simp [eval_monomial]
    rw [hpt]
    exact (hμ n).const_mul a

/-- Measure-theoretic Hankel orthogonality: for any Borel measure `μ` on `ℝ` with integrable
monomial moments `∀ m : ℕ, Integrable (fun x ↦ x ^ m) μ`, let `M_m = ∫ x, x ^ m ∂μ`. Then for any
scalars `c : ℕ → ℝ` and `i ≠ j`, the determinantal polynomials
`P_k = c_k • hankelDetPoly (momentFunctional M) k` are orthogonal in `L²(ℝ, μ)`. -/
theorem pairwise_polyInner_smul_hankelDetPoly_eq_zero {μ : Measure ℝ}
    (hμ : ∀ m : ℕ, Integrable (fun x : ℝ ↦ x ^ m) μ) (c : ℕ → ℝ) {i j : ℕ} (hij : i ≠ j) :
    let L := momentFunctional (fun m : ℕ ↦ ∫ x : ℝ, x ^ m ∂μ)
    ∫ x : ℝ, (c i • hankelDetPoly L i).eval x * (c j • hankelDetPoly L j).eval x ∂μ = 0 := by
  intro L
  have hint_eq : ∀ Q : ℝ[X], ∫ x : ℝ, Q.eval x ∂μ = L Q := by
    intro Q
    induction Q using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [eval_add]
      rw [integral_add (integrable_eval_of_integrable_pow hμ p)
        (integrable_eval_of_integrable_pow hμ q), hp, hq, map_add]
    | monomial n a =>
      have hpt : (fun x : ℝ ↦ (monomial n a).eval x) = fun x : ℝ ↦ a * x ^ n := by
        ext x
        simp [eval_monomial]
      rw [hpt, integral_const_mul, momentFunctional_monomial]
  have hmul_eval :
      (fun x : ℝ ↦ (c i • hankelDetPoly L i).eval x * (c j • hankelDetPoly L j).eval x) =
        fun x : ℝ ↦ ((c i • hankelDetPoly L i) * (c j • hankelDetPoly L j)).eval x := by
    ext x
    simp only [eval_mul]
  rw [hmul_eval, hint_eq]
  exact pairwise_apply_mul_hankelDetPoly_eq_zero L c hij

end HankelDeterminant

/-! ### 2. Analytic Real-Line `iteratedDeriv` Rodrigues Formulas -/

section ClassicalRodrigues

private lemma map_iterate_derivative_aux {A B : Type*} [CommSemiring A] [CommSemiring B]
    (f : A →+* B) :
    ∀ m : ℕ, ∀ P : A[X], (derivative^[m] P).map f = derivative^[m] (P.map f)
  | 0, _ => rfl
  | m + 1, P => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      ← map_iterate_derivative_aux f m P, Polynomial.derivative_map]

private lemma iteratedDeriv_eval_poly (P : ℝ[X]) :
    ∀ m : ℕ, iteratedDeriv m (fun t : ℝ ↦ P.eval t) =
      fun t : ℝ ↦ (derivative^[m] P).eval t
  | 0 => rfl
  | m + 1 => by
    rw [iteratedDeriv_succ, iteratedDeriv_eval_poly P m, Function.iterate_succ_apply']
    ext t
    exact (derivative^[m] P).deriv

/-- **Analytic Rodrigues formula for Legendre polynomials (`(t² - 1)^k` convention)**:
`((2 ^ k * k!)⁻¹) * d^k/dx^k ((x² - 1)^k) = P_k(x)`. -/
theorem rodrigues_iteratedDeriv_legendre (k : ℕ) (x : ℝ) :
    ((2 : ℝ) ^ k * (k ! : ℝ))⁻¹ * iteratedDeriv k (fun t : ℝ ↦ (t ^ 2 - 1) ^ k) x =
      aeval x (legendre k) := by
  have hpoly : (fun t : ℝ ↦ (t ^ 2 - 1) ^ k) =
      fun t : ℝ ↦ (((X : ℝ[X]) ^ 2 - 1) ^ k).eval t := by
    ext t
    simp
  rw [hpoly, congrFun (iteratedDeriv_eval_poly (((X : ℝ[X]) ^ 2 - 1) ^ k) k) x]
  rw [legendre_eq_rodrigues k, aeval_def, eval₂_eq_eval_map]
  simp only [Polynomial.map_mul, Polynomial.map_C, map_inv₀, map_iterate_derivative_aux,
    Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one, eval_mul,
    eval_C, eq_ratCast, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_natCast]

/-- **Analytic Rodrigues formula for `(1 - x²)^k` signed Legendre polynomials**:
`((2 ^ k * k!)⁻¹) * d^k/dx^k ((1 - x²)^k) = (-1)^k P_k(x)`. -/
theorem rodrigues_iteratedDeriv_one_sub_sq_legendre (k : ℕ) (x : ℝ) :
    ((2 : ℝ) ^ k * (k ! : ℝ))⁻¹ * iteratedDeriv k (fun t : ℝ ↦ (1 - t ^ 2) ^ k) x =
      (-1 : ℝ) ^ k * aeval x (legendre k) := by
  have hsign : (fun t : ℝ ↦ (1 - t ^ 2) ^ k) = fun t : ℝ ↦ (-1 : ℝ) ^ k * (t ^ 2 - 1) ^ k := by
    ext t
    rw [← mul_pow]
    congr 1
    ring
  rw [hsign, iteratedDeriv_const_mul_field, ← mul_assoc, mul_comm (((2 : ℝ) ^ k * (k ! : ℝ))⁻¹),
    mul_assoc, rodrigues_iteratedDeriv_legendre]

/-- At `α = β = 0`, `jacobiPoly ℝ 0 0 k` coincides with `(legendre k).map (algebraMap ℚ ℝ)`. -/
theorem jacobiPoly_zero_zero_eq_map_legendre (k : ℕ) :
    jacobiPoly ℝ 0 0 k = (legendre k).map (algebraMap ℚ ℝ) := by
  let P : ℝ[X] := (legendre k).map (algebraMap ℚ ℝ)
  have hreg : ∀ j < k, (j : ℝ) + k + 0 + 0 + 1 ≠ 0 := fun j _ ↦ by positivity
  have hdeg : P.natDegree ≤ k := (natDegree_map_legendre (R := ℝ) k).le
  have hode_q := one_sub_X_sq_mul_iterate_derivative_legendre k
  have hode :
      (1 - X ^ 2) * P.derivative.derivative +
        (C ((0 : ℝ) - 0) - C ((0 : ℝ) + 0 + 2) * X) * P.derivative +
        C ((k : ℝ) * ((k : ℝ) + 0 + 0 + 1)) * P = 0 := by
    have hm := congrArg (Polynomial.map (algebraMap ℚ ℝ)) hode_q
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_one,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_zero,
      Function.iterate_succ_apply', Function.iterate_zero_apply,
      ← Polynomial.derivative_map, eq_ratCast, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add,
      Rat.cast_natCast, Rat.cast_one] at hm
    have hcoeff1 : C ((0 : ℝ) - 0) - C ((0 : ℝ) + 0 + 2) * (X : ℝ[X]) = -C (2 : ℝ) * X := by
      norm_num
    have hcoeff2 : C ((k : ℝ) * ((k : ℝ) + 0 + 0 + 1)) = C ((k : ℝ) * ((k : ℝ) + 1)) := by
      norm_num
    rw [hcoeff1, hcoeff2]
    linear_combination hm
  have hc := eq_C_mul_jacobiPoly_of_ode (0 : ℝ) 0 k hreg hdeg hode
  set c : ℝ := P.coeff k / (jacobiPoly ℝ 0 0 k).coeff k
  have heval1 : P.eval 1 = c * (jacobiPoly ℝ 0 0 k).eval 1 := by
    simpa using congrArg (eval 1) hc
  have hP1 : P.eval 1 = 1 := by
    change ((legendre k).map (algebraMap ℚ ℝ)).eval 1 = 1
    rw [← eval₂_eq_eval_map, ← aeval_def]
    exact aeval_one_legendre (R := ℝ) k
  have hJ1 : (jacobiPoly ℝ 0 0 k).eval 1 = 1 := by
    rw [eval_one_jacobiPoly, zero_add]
    simpa using Ring.choose_natCast (R := ℝ) k k
  have hc1 : c = 1 := by
    rw [hP1, hJ1, mul_one] at heval1
    exact heval1.symm
  rw [hc1, C_1, one_mul] at hc
  exact hc.symm

/-- Exact `L²[-1, 1]` orthogonality and squared norm `2 / (2k + 1)` of Legendre polynomials. -/
theorem integral_legendre_mul_Icc (k l : ℕ) :
    (∫ x in (-1 : ℝ)..1, aeval x (legendre k) * aeval x (legendre l)) =
      if k = l then 2 / (2 * (k : ℝ) + 1) else 0 := by
  have heval : ∀ m (x : ℝ), aeval x (legendre m) = (jacobiPoly ℝ 0 0 m).eval x := fun m x ↦ by
    rw [jacobiPoly_zero_zero_eq_map_legendre, aeval_def, eval₂_eq_eval_map]
  simp_rw [heval]
  by_cases hkl : k = l
  · subst hkl
    simp only [↓reduceIte]
    have hrew : (∫ x in (-1 : ℝ)..1, (jacobiPoly ℝ 0 0 k).eval x * (jacobiPoly ℝ 0 0 k).eval x) =
        ∫ x in (-1 : ℝ)..1,
          (1 - x) ^ (0 : ℝ) * (1 + x) ^ (0 : ℝ) * ((jacobiPoly ℝ 0 0 k).eval x) ^ 2 := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp [sq]
    rw [hrew]
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [integral_jacobiPoly_zero_sq (by norm_num) (by norm_num)]
      simp [ProbabilityTheory.beta]
      norm_num
    · rw [integral_jacobiPoly_sq (by norm_num) (by norm_num) k (Or.inl hk0)]
      have hfnz : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      simp only [add_zero, zero_add, Real.rpow_one, Real.Gamma_nat_eq_factorial]
      field_simp [hfnz]
  · simp only [hkl, ↓reduceIte]
    have hrew : (∫ x in (-1 : ℝ)..1, (jacobiPoly ℝ 0 0 k).eval x * (jacobiPoly ℝ 0 0 l).eval x) =
        ∫ x in (-1 : ℝ)..1,
          (1 - x) ^ (0 : ℝ) * (1 + x) ^ (0 : ℝ) *
            (jacobiPoly ℝ 0 0 k).eval x * (jacobiPoly ℝ 0 0 l).eval x := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp
    rw [hrew]
    exact integral_jacobiPoly_mul_eq_zero (by norm_num) (by norm_num) hkl

private lemma iteratedDeriv_one_add_rpow (γ : ℝ) :
    ∀ (m : ℕ) {x : ℝ}, -1 < x →
      iteratedDeriv m (fun t : ℝ ↦ (1 + t) ^ γ) x =
        (m ! : ℝ) * Ring.choose γ m * (1 + x) ^ (γ - (m : ℝ))
  | 0, x, _ => by simp
  | m + 1, x, hx => by
    have hrec : ∀ᶠ y in nhds x,
        iteratedDeriv m (fun t : ℝ ↦ (1 + t) ^ γ) y =
          (m ! : ℝ) * Ring.choose γ m * (1 + y) ^ (γ - (m : ℝ)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
      exact iteratedDeriv_one_add_rpow γ m hy
    rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq hrec]
    have hpos : 0 < 1 + x := by linarith
    have hadd : HasDerivAt (fun y : ℝ ↦ 1 + y) (0 + 1) x :=
      (hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id' x)
    have hrpow : HasDerivAt (fun y : ℝ ↦ (1 + y) ^ (γ - (m : ℝ)))
        ((0 + 1) * (γ - (m : ℝ)) * (1 + x) ^ (γ - (m : ℝ) - 1)) x :=
      hadd.rpow_const (p := γ - (m : ℝ)) (Or.inl hpos.ne')
    have hd : HasDerivAt (fun y : ℝ ↦ (m ! : ℝ) * Ring.choose γ m * (1 + y) ^ (γ - (m : ℝ)))
        ((m ! : ℝ) * Ring.choose γ m *
          ((0 + 1) * (γ - (m : ℝ)) * (1 + x) ^ (γ - (m : ℝ) - 1))) x :=
      hrpow.const_mul ((m ! : ℝ) * Ring.choose γ m)
    rw [hd.deriv]
    have hch : ((m + 1 : ℕ) : ℝ) * Ring.choose γ (m + 1) =
        (γ - (m : ℝ)) * Ring.choose γ m := by
      have h := Ring.choose_smul_choose γ (Nat.le_succ m)
      simpa [nsmul_eq_mul, Nat.choose_succ_self_right, Ring.choose_one_right, mul_comm] using h
    have hexp : γ - (m : ℝ) - 1 = γ - ((m + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hexp, Nat.factorial_succ, Nat.cast_mul]
    linear_combination (m ! : ℝ) * (1 + x) ^ (γ - ((m + 1 : ℕ) : ℝ)) * hch.symm

private lemma iteratedDeriv_one_sub_rpow (γ : ℝ) :
    ∀ (m : ℕ) {x : ℝ}, x < 1 →
      iteratedDeriv m (fun t : ℝ ↦ (1 - t) ^ γ) x =
        (-1 : ℝ) ^ m * (m ! : ℝ) * Ring.choose γ m * (1 - x) ^ (γ - (m : ℝ))
  | 0, x, _ => by simp
  | m + 1, x, hx => by
    have hrec : ∀ᶠ y in nhds x,
        iteratedDeriv m (fun t : ℝ ↦ (1 - t) ^ γ) y =
          (-1 : ℝ) ^ m * (m ! : ℝ) * Ring.choose γ m * (1 - y) ^ (γ - (m : ℝ)) := by
      filter_upwards [isOpen_Iio.mem_nhds hx] with y hy
      exact iteratedDeriv_one_sub_rpow γ m hy
    rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq hrec]
    have hpos : 0 < 1 - x := by linarith
    have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (0 - 1) x :=
      (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)
    have hrpow : HasDerivAt (fun y : ℝ ↦ (1 - y) ^ (γ - (m : ℝ)))
        ((0 - 1) * (γ - (m : ℝ)) * (1 - x) ^ (γ - (m : ℝ) - 1)) x :=
      hsub.rpow_const (p := γ - (m : ℝ)) (Or.inl hpos.ne')
    have hd : HasDerivAt
        (fun y : ℝ ↦ (-1 : ℝ) ^ m * (m ! : ℝ) * Ring.choose γ m * (1 - y) ^ (γ - (m : ℝ)))
        ((-1 : ℝ) ^ m * (m ! : ℝ) * Ring.choose γ m *
          ((0 - 1) * (γ - (m : ℝ)) * (1 - x) ^ (γ - (m : ℝ) - 1))) x :=
      hrpow.const_mul ((-1 : ℝ) ^ m * (m ! : ℝ) * Ring.choose γ m)
    rw [hd.deriv]
    have hch : ((m + 1 : ℕ) : ℝ) * Ring.choose γ (m + 1) =
        (γ - (m : ℝ)) * Ring.choose γ m := by
      have h := Ring.choose_smul_choose γ (Nat.le_succ m)
      simpa [nsmul_eq_mul, Nat.choose_succ_self_right, Ring.choose_one_right, mul_comm] using h
    have hexp : γ - (m : ℝ) - 1 = γ - ((m + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hexp, pow_succ, Nat.factorial_succ, Nat.cast_mul]
    linear_combination (-1 : ℝ) ^ m * (-1 : ℝ) * (m ! : ℝ) *
      (1 - x) ^ (γ - ((m + 1 : ℕ) : ℝ)) * hch.symm

/-- **Analytic Rodrigues formula for Jacobi polynomials on `(-1, 1)`**:
`P_k^{(α, β)}(x) = ((-1)^k / (2^k k!)) (1 - x)^{-α} (1 + x)^{-β}
  d^k/dx^k [(1 - x)^α (1 + x)^β (1 - x²)^k]`. -/
theorem rodrigues_iteratedDeriv_jacobiPoly (α β : ℝ) (k : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    (-1 : ℝ) ^ k / ((2 : ℝ) ^ k * (k ! : ℝ)) * (1 - x) ^ (-α) * (1 + x) ^ (-β) *
        iteratedDeriv k (fun t : ℝ ↦ (1 - t) ^ α * (1 + t) ^ β * (1 - t ^ 2) ^ k) x =
      (jacobiPoly ℝ α β k).eval x := by
  have hx1 : -1 < x := hx.1
  have hx2 : x < 1 := hx.2
  have h1mx : 0 < 1 - x := by linarith
  have h1px : 0 < 1 + x := by linarith
  have heq : ∀ᶠ t in nhds x,
      (1 - t) ^ α * (1 + t) ^ β * (1 - t ^ 2) ^ k =
        (1 - t) ^ (α + (k : ℝ)) * (1 + t) ^ (β + (k : ℝ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    have ht1 : 0 < 1 - t := by linarith [ht.2]
    have ht2 : 0 < 1 + t := by linarith [ht.1]
    have hsq : (1 - t ^ 2) ^ k = (1 - t) ^ (k : ℝ) * (1 + t) ^ (k : ℝ) := by
      have hf : 1 - t ^ 2 = (1 - t) * (1 + t) := by ring
      rw [hf, mul_pow, Real.rpow_natCast, Real.rpow_natCast]
    rw [hsq, Real.rpow_add ht1, Real.rpow_add ht2]
    ring
  rw [Filter.EventuallyEq.iteratedDeriv_eq k heq]
  have hcd1 : ContDiffAt ℝ k (fun t : ℝ ↦ (1 - t) ^ (α + (k : ℝ))) x :=
    (contDiffAt_const.sub contDiffAt_id).rpow_const_of_ne h1mx.ne'
  have hcd2 : ContDiffAt ℝ k (fun t : ℝ ↦ (1 + t) ^ (β + (k : ℝ))) x :=
    (contDiffAt_const.add contDiffAt_id).rpow_const_of_ne h1px.ne'
  have hprod : (fun t : ℝ ↦ (1 - t) ^ (α + (k : ℝ)) * (1 + t) ^ (β + (k : ℝ))) =
      (fun t : ℝ ↦ (1 - t) ^ (α + (k : ℝ))) * (fun t : ℝ ↦ (1 + t) ^ (β + (k : ℝ))) := rfl
  rw [hprod, iteratedDeriv_mul (n := k) hcd1 hcd2]
  rw [jacobiPoly_def, ← coe_evalRingHom, map_sum]
  simp only [coe_evalRingHom]
  have hfnz : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [iteratedDeriv_one_sub_rpow (α + k) j hx2,
    iteratedDeriv_one_add_rpow (β + k) (k - j) hx1]
  have hchoose_fac : (k.choose j : ℝ) * (j ! : ℝ) * ((k - j)! : ℝ) = (k ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
  have hexp1 : (1 - x) ^ (-α) * (1 - x) ^ (α + (k : ℝ) - (j : ℝ)) = (1 - x) ^ (k - j) := by
    rw [← Real.rpow_add h1mx]
    have he : -α + (α + (k : ℝ) - (j : ℝ)) = ((k - j : ℕ) : ℝ) := by
      rw [Nat.cast_sub hjk]
      ring
    rw [he, Real.rpow_natCast]
  have hexp2 : (1 + x) ^ (-β) * (1 + x) ^ (β + (k : ℝ) - ((k - j : ℕ) : ℝ)) = (1 + x) ^ j := by
    rw [← Real.rpow_add h1px]
    have he : -β + (β + (k : ℝ) - ((k - j : ℕ) : ℝ)) = (j : ℝ) := by
      rw [Nat.cast_sub hjk]
      ring
    rw [he, Real.rpow_natCast]
  have hsign_pow : (-1 : ℝ) ^ k * (-1 : ℝ) ^ j * (1 - x) ^ (k - j) = (x - 1) ^ (k - j) := by
    have h1 : (1 - x) ^ (k - j) = (-1 : ℝ) ^ (k - j) * (x - 1) ^ (k - j) := by
      rw [← mul_pow]
      congr 1
      ring
    have h2 : (-1 : ℝ) ^ k * (-1 : ℝ) ^ j * (-1 : ℝ) ^ (k - j) = 1 := by
      rw [← pow_add, ← pow_add]
      have he : k + j + (k - j) = 2 * k := by omega
      rw [he, pow_mul, neg_one_sq, one_pow]
    calc (-1 : ℝ) ^ k * (-1 : ℝ) ^ j * (1 - x) ^ (k - j)
        = (-1 : ℝ) ^ k * (-1 : ℝ) ^ j * (-1 : ℝ) ^ (k - j) * (x - 1) ^ (k - j) := by
          rw [h1]; ring
      _ = (x - 1) ^ (k - j) := by rw [h2, one_mul]
  have h2split : ((2 : ℝ) ^ k)⁻¹ * ((x - 1) ^ (k - j) * (1 + x) ^ j) =
      (2⁻¹ * (x - 1)) ^ (k - j) * (2⁻¹ * (x + 1)) ^ j := by
    have hk_add : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - j) * (2 : ℝ) ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hjk]
    rw [hk_add, mul_inv, mul_pow, mul_pow, inv_pow, inv_pow]
    ring
  simp only [eval_mul, eval_pow, eval_C, eval_sub, eval_add, eval_X, eval_one]
  calc (-1 : ℝ) ^ k / ((2 : ℝ) ^ k * (k ! : ℝ)) * (1 - x) ^ (-α) * (1 + x) ^ (-β) *
        ((k.choose j : ℝ) * ((-1 : ℝ) ^ j * (j ! : ℝ) * Ring.choose (α + (k : ℝ)) j *
          (1 - x) ^ (α + (k : ℝ) - (j : ℝ))) *
          (((k - j)! : ℝ) * Ring.choose (β + (k : ℝ)) (k - j) *
            (1 + x) ^ (β + (k : ℝ) - ((k - j : ℕ) : ℝ))))
      = (((k.choose j : ℝ) * (j ! : ℝ) * ((k - j)! : ℝ)) / (k ! : ℝ)) *
          (Ring.choose (α + (k : ℝ)) j * Ring.choose (β + (k : ℝ)) (k - j)) *
          (((2 : ℝ) ^ k)⁻¹ *
            (((-1 : ℝ) ^ k * (-1 : ℝ) ^ j *
              ((1 - x) ^ (-α) * (1 - x) ^ (α + (k : ℝ) - (j : ℝ)))) *
              ((1 + x) ^ (-β) * (1 + x) ^ (β + (k : ℝ) - ((k - j : ℕ) : ℝ))))) := by ring
    _ = (Ring.choose (α + (k : ℝ)) j * Ring.choose (β + (k : ℝ)) (k - j)) *
          (2⁻¹ * (x - 1)) ^ (k - j) * (2⁻¹ * (x + 1)) ^ j := by
        rw [hchoose_fac, div_self hfnz, one_mul, hexp1, hexp2, hsign_pow, h2split]
        ring

private lemma iteratedDeriv_exp_neg_mul_poly (P : ℝ[X]) :
    ∀ m : ℕ, iteratedDeriv m (fun t : ℝ ↦ Real.exp (-t) * P.eval t) =
      fun t : ℝ ↦ Real.exp (-t) * (((fun Q : ℝ[X] ↦ derivative Q - Q)^[m] P).eval t)
  | 0 => rfl
  | m + 1 => by
    rw [iteratedDeriv_succ, iteratedDeriv_exp_neg_mul_poly P m, Function.iterate_succ_apply']
    ext t
    set Q : ℝ[X] := (fun R : ℝ[X] ↦ derivative R - R)^[m] P
    have hd1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
      (hasDerivAt_id' t).neg.exp
    have hd2 : HasDerivAt (fun s : ℝ ↦ Q.eval s) ((derivative Q).eval t) t :=
      Q.hasDerivAt t
    have hprod : HasDerivAt (fun s : ℝ ↦ Real.exp (-s) * Q.eval s)
        (Real.exp (-t) * (-1) * Q.eval t + Real.exp (-t) * (derivative Q).eval t) t :=
      hd1.mul hd2
    rw [hprod.deriv, eval_sub]
    ring

private lemma iterate_deriv_sub_id_eq_sum (P : ℝ[X]) :
    ∀ m : ℕ, (fun Q : ℝ[X] ↦ derivative Q - Q)^[m] P =
      ∑ j ∈ range (m + 1), C ((-1 : ℝ) ^ (m - j) * (m.choose j : ℝ)) * derivative^[j] P
  | 0 => by simp
  | m + 1 => by
    rw [Function.iterate_succ_apply', iterate_deriv_sub_id_eq_sum P m, map_sum]
    have hder :
        (∑ j ∈ range (m + 1),
            derivative (C ((-1 : ℝ) ^ (m - j) * (m.choose j : ℝ)) * derivative^[j] P)) =
          ∑ j ∈ range (m + 1),
            C ((-1 : ℝ) ^ (m - j) * (m.choose j : ℝ)) * derivative^[j + 1] P := by
      refine sum_congr rfl fun j _ ↦ ?_
      rw [derivative_C_mul, Function.iterate_succ_apply']
    rw [hder]
    have hshift :
        (∑ j ∈ range (m + 1),
            C ((-1 : ℝ) ^ (m - j) * (m.choose j : ℝ)) * derivative^[j + 1] P) =
          (∑ j ∈ range m,
              C ((-1 : ℝ) ^ (m - j) * (m.choose j : ℝ)) * derivative^[j + 1] P) +
            derivative^[m + 1] P := by
      rw [sum_range_succ]
      simp
    have hsplit_sub :
        (∑ j ∈ range (m + 1),
            C ((-1 : ℝ) ^ (m - j) * (m.choose j : ℝ)) * derivative^[j] P) =
          C ((-1 : ℝ) ^ m) * P +
            ∑ j ∈ range m,
              C ((-1 : ℝ) ^ (m - (j + 1)) * (m.choose (j + 1) : ℝ)) * derivative^[j + 1] P := by
      rw [sum_range_succ']
      simp [add_comm]
    rw [hshift, hsplit_sub]
    rw [sum_range_succ (n := m + 1), sum_range_succ' (n := m)]
    simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, C_1, one_mul,
      Nat.sub_zero, Nat.choose_zero_right, Function.iterate_zero_apply]
    have hmid :
        (∑ j ∈ range m,
            C ((-1 : ℝ) ^ (m - j) * (m.choose j : ℝ)) * derivative^[j + 1] P) -
          (∑ j ∈ range m,
            C ((-1 : ℝ) ^ (m - (j + 1)) * (m.choose (j + 1) : ℝ)) * derivative^[j + 1] P) =
          ∑ j ∈ range m,
            C ((-1 : ℝ) ^ (m + 1 - (j + 1)) * ((m + 1).choose (j + 1) : ℝ)) *
              derivative^[j + 1] P := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun j hj ↦ ?_
      have hjm : j + 1 ≤ m := mem_range.mp hj
      have hsub1 : m + 1 - (j + 1) = m - j := by omega
      have hpow1 : (-1 : ℝ) ^ (m - j) = -((-1 : ℝ) ^ (m - (j + 1))) := by
        have he : m - j = (m - (j + 1)) + 1 := by omega
        rw [he, pow_succ]
        ring
      rw [hsub1, Nat.choose_succ_succ, Nat.cast_add, ← sub_mul, ← map_sub]
      congr 2
      rw [hpow1]
      ring
    have h0 : C ((-1 : ℝ) ^ (m + 1)) * P = - (C ((-1 : ℝ) ^ m) * P) := by
      rw [pow_succ, mul_neg_one, map_neg, neg_mul]
    rw [h0]
    linear_combination hmid

/-- **Analytic Rodrigues formula for Laguerre polynomials**:
`L_k(x) = (e^x / k!) * d^k/dx^k (e^{-x} x^k)` for all `x : ℝ`. -/
theorem rodrigues_iteratedDeriv_laguerre (k : ℕ) (x : ℝ) :
    Real.exp x / (k ! : ℝ) * iteratedDeriv k (fun t : ℝ ↦ Real.exp (-t) * t ^ k) x =
      aeval x (laguerre k) := by
  have hpoly : (fun t : ℝ ↦ Real.exp (-t) * t ^ k) =
      fun t : ℝ ↦ Real.exp (-t) * ((X : ℝ[X]) ^ k).eval t := by
    ext t
    simp
  rw [hpoly, congrFun (iteratedDeriv_exp_neg_mul_poly (X ^ k) k) x,
    iterate_deriv_sub_id_eq_sum (X ^ k) k]
  set S : ℝ :=
    (∑ j ∈ range (k + 1),
      C ((-1 : ℝ) ^ (k - j) * (k.choose j : ℝ)) * derivative^[j] ((X : ℝ[X]) ^ k)).eval x
  have hexp : Real.exp x / (k ! : ℝ) * (Real.exp (-x) * S) = (1 / (k ! : ℝ)) * S := by
    have hmul : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc Real.exp x / (k ! : ℝ) * (Real.exp (-x) * S)
        = (Real.exp x * Real.exp (-x)) / (k ! : ℝ) * S := by ring
      _ = (1 / (k ! : ℝ)) * S := by rw [hmul]
  rw [hexp]
  rw [laguerre_eq_rodrigues k, aeval_def, eval₂_eq_eval_map]
  simp only [S, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sum, eval_mul, eval_C,
    map_iterate_derivative_aux, Polynomial.map_pow, Polynomial.map_X, eq_ratCast, Rat.cast_div,
    Rat.cast_one, Rat.cast_natCast, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg]

/-- Standard Laguerre `L²([0, ∞), e^{-x} dx)` orthonormality:
`∫ x in Ioi 0, L_k(x) L_l(x) e^{-x} dx = if k = l then 1 else 0`. -/
theorem integral_laguerre_mul_exp_neg_Ioi (k l : ℕ) :
    (∫ x in Set.Ioi (0 : ℝ), aeval x (laguerre k) * aeval x (laguerre l) * Real.exp (-x)) =
      if k = l then 1 else 0 := by
  have heq : ∀ m (x : ℝ), aeval x (laguerre m) = (genLaguerre ℝ 0 m).eval x := fun m x ↦ by
    rw [genLaguerre_zero_param, aeval_def, eval₂_eq_eval_map]
  simp_rw [heq]
  have hcongr :
      (∫ x in Set.Ioi (0 : ℝ),
        (genLaguerre ℝ 0 k).eval x * (genLaguerre ℝ 0 l).eval x * Real.exp (-x)) =
      ∫ x in Set.Ioi (0 : ℝ),
        (genLaguerre ℝ 0 k).eval x * (genLaguerre ℝ 0 l).eval x *
          (x ^ (0 : ℝ) * Real.exp (-x)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    simp
  rw [hcongr, integral_genLaguerre_mul (by norm_num : (-1 : ℝ) < 0) k l]
  by_cases hkl : k = l
  · subst hkl
    have hfnz : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    simp only [↓reduceIte, zero_add, Real.Gamma_nat_eq_factorial, div_self hfnz]
  · simp [hkl]

private lemma iteratedDeriv_exp_neg_sq :
    ∀ k : ℕ, iteratedDeriv k (fun t : ℝ ↦ Real.exp (-(t ^ 2))) =
      fun t : ℝ ↦ (-1 : ℝ) ^ k * Real.exp (-(t ^ 2)) * aeval t (physicistsHermite k)
  | 0 => by
    ext t
    simp
  | k + 1 => by
    rw [iteratedDeriv_succ, iteratedDeriv_exp_neg_sq k]
    ext t
    let P : ℝ[X] := (physicistsHermite k).map (Int.castRingHom ℝ)
    have haeval : ∀ s : ℝ, aeval s (physicistsHermite k) = P.eval s := fun s ↦ by
      simp [P, aeval_def, eval₂_eq_eval_map]
    simp_rw [haeval]
    have hd_sq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (((2 : ℕ) : ℝ) * t ^ (2 - 1)) t :=
      hasDerivAt_pow 2 t
    have hd_exp : HasDerivAt (fun s : ℝ ↦ Real.exp (-(s ^ 2)))
        (Real.exp (-(t ^ 2)) * -(((2 : ℕ) : ℝ) * t ^ (2 - 1))) t :=
      hd_sq.neg.exp
    have hd_prod : HasDerivAt (fun s : ℝ ↦ (-1 : ℝ) ^ k * (Real.exp (-(s ^ 2)) * P.eval s))
        ((-1 : ℝ) ^ k *
          (Real.exp (-(t ^ 2)) * -(((2 : ℕ) : ℝ) * t ^ (2 - 1)) * P.eval t +
            Real.exp (-(t ^ 2)) * (derivative P).eval t)) t :=
      (hd_exp.mul (P.hasDerivAt t)).const_mul ((-1 : ℝ) ^ k)
    have hfun : (fun s : ℝ ↦ (-1 : ℝ) ^ k * Real.exp (-(s ^ 2)) * P.eval s) =
        fun s : ℝ ↦ (-1 : ℝ) ^ k * (Real.exp (-(s ^ 2)) * P.eval s) := by
      ext s
      ring
    rw [hfun, hd_prod.deriv]
    have hsucc := congrArg (Polynomial.aeval t)
      (physicistsHermite_succ_eq_two_mul_X_sub_derivative k)
    have hsucc_eval : aeval t (physicistsHermite (k + 1)) =
        2 * t * P.eval t - (derivative P).eval t := by
      simp only [map_sub, map_mul, map_ofNat, aeval_X] at hsucc
      rw [hsucc, haeval t]
      congr 1
      rw [aeval_def, eval₂_eq_eval_map, algebraMap_int_eq, ← Polynomial.derivative_map]
    rw [hsucc_eval, pow_succ]
    norm_num
    ring

/-- **Analytic Rodrigues formula for physicists' Hermite polynomials**:
`H_k(x) = (-1)^k e^{x²} d^k/dx^k (e^{-x²})` for all `x : ℝ`. -/
theorem rodrigues_iteratedDeriv_physicistsHermite (k : ℕ) (x : ℝ) :
    (-1 : ℝ) ^ k * Real.exp (x ^ 2) * iteratedDeriv k (fun t : ℝ ↦ Real.exp (-(t ^ 2))) x =
      aeval x (physicistsHermite k) := by
  rw [congrFun (iteratedDeriv_exp_neg_sq k) x]
  have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hexp : Real.exp (x ^ 2) * Real.exp (-(x ^ 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc (-1 : ℝ) ^ k * Real.exp (x ^ 2) *
        ((-1 : ℝ) ^ k * Real.exp (-(x ^ 2)) * aeval x (physicistsHermite k))
      = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * (Real.exp (x ^ 2) * Real.exp (-(x ^ 2))) *
          aeval x (physicistsHermite k) := by ring
    _ = aeval x (physicistsHermite k) := by rw [hsign, hexp, one_mul, one_mul]

/-- Exact Gaussian `L²(ℝ, e^{-x²} dx)` orthogonality and squared norm of physicists' Hermite
polynomials: `∫ x : ℝ, H_k(x) H_l(x) e^{-x²} dx = if k = l then 2^k * k! * √π else 0`. -/
theorem integral_physicistsHermite_mul_exp_neg_sq (k l : ℕ) :
    (∫ x : ℝ, aeval x (physicistsHermite k) * aeval x (physicistsHermite l) *
        Real.exp (-(x ^ 2))) =
      if k = l then (2 : ℝ) ^ k * (k ! : ℝ) * Real.sqrt Real.pi else 0 := by
  have hrel : ∀ m (x : ℝ),
      aeval x (physicistsHermite m) = (Real.sqrt 2) ^ m * aeval (Real.sqrt 2 * x) (hermite m) :=
    aeval_physicistsHermite_eq_hermite_real
  simp_rw [hrel]
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hsub := MeasureTheory.Measure.integral_comp_mul_left
    (fun u : ℝ ↦ aeval u (hermite k) * aeval u (hermite l) * Real.exp (-(u ^ 2 / 2)))
    (Real.sqrt 2)
  simp only [abs_inv, abs_of_pos hs2, smul_eq_mul] at hsub
  have hrew :
      (∫ x : ℝ,
        (Real.sqrt 2) ^ k * aeval (Real.sqrt 2 * x) (hermite k) *
          ((Real.sqrt 2) ^ l * aeval (Real.sqrt 2 * x) (hermite l)) * Real.exp (-(x ^ 2))) =
      ((Real.sqrt 2) ^ k * (Real.sqrt 2) ^ l) *
        ∫ x : ℝ,
          aeval (Real.sqrt 2 * x) (hermite k) * aeval (Real.sqrt 2 * x) (hermite l) *
            Real.exp (-((Real.sqrt 2 * x) ^ 2 / 2)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hsq : (Real.sqrt 2 * x) ^ 2 / 2 = x ^ 2 := by
      rw [mul_pow, Real.sq_sqrt two_pos.le]
      ring
    rw [hsq]
    ring
  rw [hrew, hsub, TauCeti.integral_hermite_mul_hermite_mul_gaussian]
  by_cases hkl : k = l
  · subst hkl
    simp only [↓reduceIte]
    have hpow2 : (Real.sqrt 2) ^ k * (Real.sqrt 2) ^ k = (2 : ℝ) ^ k := by
      rw [← mul_pow, Real.mul_self_sqrt two_pos.le]
    have hsqrt_pi : (Real.sqrt 2)⁻¹ * Real.sqrt (2 * Real.pi) = Real.sqrt Real.pi := by
      rw [Real.sqrt_mul two_pos.le, ← mul_assoc, inv_mul_cancel₀ hs2.ne', one_mul]
    calc ((Real.sqrt 2) ^ k * (Real.sqrt 2) ^ k) *
          ((Real.sqrt 2)⁻¹ * ((k ! : ℝ) * Real.sqrt (2 * Real.pi)))
        = (2 : ℝ) ^ k * (k ! : ℝ) * ((Real.sqrt 2)⁻¹ * Real.sqrt (2 * Real.pi)) := by
          rw [hpow2]; ring
      _ = (2 : ℝ) ^ k * (k ! : ℝ) * Real.sqrt Real.pi := by rw [hsqrt_pi]
  · simp [hkl]

end ClassicalRodrigues

/-! ### 3. Bochner Degree Rigidity for Second-Order Polynomial Eigenfamilies -/

section BochnerDegreeRigidity

/-- **Bochner degree rigidity**: if a second-order differential operator `P * Y'' + Q * Y'` with
polynomial coefficients `P, Q : K[X]` over a characteristic-zero integral domain `K` admits a
degree-`1` polynomial eigenfunction `Y₁` and a degree-`2` polynomial eigenfunction `Y₂`, then
`Q.natDegree ≤ 1` and `P.natDegree ≤ 2`. -/
theorem natDegree_le_of_secondOrder_poly_eigenfamily {K : Type*} [CommRing K] [IsDomain K]
    [CharZero K] {P Q Y₁ Y₂ : K[X]} {lam₁ lam₂ : K}
    (hdeg₁ : Y₁.natDegree = 1) (hdeg₂ : Y₂.natDegree = 2)
    (heig₁ : P * derivative (derivative Y₁) + Q * derivative Y₁ = C lam₁ * Y₁)
    (heig₂ : P * derivative (derivative Y₂) + Q * derivative Y₂ = C lam₂ * Y₂) :
    Q.natDegree ≤ 1 ∧ P.natDegree ≤ 2 := by
  have hY₁_eq : Y₁ = C (Y₁.coeff 1) * X + C (Y₁.coeff 0) := by
    ext n
    rcases n with _ | _ | n
    · simp
    · simp
    · have hgt : Y₁.natDegree < n + 2 := by omega
      simp [coeff_eq_zero_of_natDegree_lt hgt]
  have hc₁ : Y₁.coeff 1 ≠ 0 := by
    rw [← hdeg₁]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (n := 0) (by omega))
  have hd₁ : derivative Y₁ = C (Y₁.coeff 1) := by
    rw [hY₁_eq]
    simp
  have hdd₁ : derivative (derivative Y₁) = 0 := by
    rw [hd₁, derivative_C]
  rw [hdd₁, mul_zero, zero_add, hd₁] at heig₁
  have hQdeg : Q.natDegree ≤ 1 := by
    have hQC : (Q * C (Y₁.coeff 1)).natDegree ≤ 1 := by
      rw [heig₁]
      exact (natDegree_C_mul_le lam₁ Y₁).trans hdeg₁.le
    rwa [mul_comm, natDegree_C_mul hc₁] at hQC
  have hY₂_eq : Y₂ = C (Y₂.coeff 2) * X ^ 2 + C (Y₂.coeff 1) * X + C (Y₂.coeff 0) := by
    ext n
    rcases n with _ | _ | _ | n
    · simp
    · simp
    · simp
    · have hgt : Y₂.natDegree < n + 3 := by omega
      simp [coeff_eq_zero_of_natDegree_lt hgt]
  have hc₂ : Y₂.coeff 2 ≠ 0 := by
    rw [← hdeg₂]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (n := 0) (by omega))
  have h2c₂ : (2 : K) * Y₂.coeff 2 ≠ 0 := mul_ne_zero two_ne_zero hc₂
  have hd₂ : derivative Y₂ = C ((2 : K) * Y₂.coeff 2) * X + C (Y₂.coeff 1) := by
    conv_lhs => rw [hY₂_eq, sq]
    rw [two_mul, C.map_add]
    simp only [derivative_add, derivative_mul, derivative_C, derivative_X, zero_mul, zero_add,
      mul_one, add_zero]
    ring
  have hdd₂ : derivative (derivative Y₂) = C ((2 : K) * Y₂.coeff 2) := by
    rw [hd₂]
    simp
  have hP_eq : P * C ((2 : K) * Y₂.coeff 2) = C lam₂ * Y₂ - Q * derivative Y₂ :=
    eq_sub_of_add_eq (hdd₂ ▸ heig₂)
  have hPdeg : P.natDegree ≤ 2 := by
    have hPC : (P * C ((2 : K) * Y₂.coeff 2)).natDegree ≤ 2 := by
      rw [hP_eq]
      refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact (natDegree_C_mul_le lam₂ Y₂).trans hdeg₂.le
      · refine natDegree_mul_le.trans ?_
        have hd₂_le : (derivative Y₂).natDegree ≤ 1 := by
          exact (natDegree_derivative_le Y₂).trans (by omega)
        omega
    rwa [mul_comm, natDegree_C_mul h2c₂] at hPC
  exact ⟨hQdeg, hPdeg⟩

end BochnerDegreeRigidity

end Polynomial
