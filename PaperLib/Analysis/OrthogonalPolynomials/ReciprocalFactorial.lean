module

public import PaperLib.Analysis.OrthogonalPolynomials.FormalMoment
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Factorial.SuperFactorial

import PaperLib.LinearAlgebra.Determinant.Condensation
import Mathlib.Algebra.Group.ForwardDiff

/-!
# Shifted Reciprocal-Factorial Moment Functionals and Exponential-Step Orthogonal Polynomials

This module develops the algebraic theory of shifted reciprocal-factorial moment functionals
`L_m(X^k) = 1 / (m + k)!`, their Hankel determinants `det H_n(m)`, and their associated monic
orthogonal polynomials `Q_n^{(m)}(X)` over fields, together with the `m = 1` specialization
`L(X^k) = 1 / (k + 1)!` governing exponential Padé / Runge–Kutta tall-tree order conditions
(`G(z) = (e^z - 1) / z`).

## Main declarations

* `PaperLib.superfactorial Nat`, `PaperLib.Nat.superfactorial_eq_prod_Ico`,
  `PaperLib.Nat.superfactorial_eq_superFactorial`,
  `PaperLib.Polynomial.hankelSign`, `PaperLib.Polynomial.hankelSign_eq_ite_mod_four`: shifted
  superfactorial
  `c(n) = ∏_{i=0}^{n-1} i! = ∏_{i=1}^{n-1} i!` and modulo-`4` Hankel sign.
* `PaperLib.Polynomial.recipFactorialFunctional`,
  `PaperLib.Polynomial.det_hankelMatrix_recipFactorialFunctional_rec`,
  `PaperLib.Polynomial.det_hankelMatrix_recipFactorialFunctional`,
  `PaperLib.Polynomial.isQuasiDefinite_recipFactorialFunctional`: shifted reciprocal-factorial
  moment
  functional, Desnanot–Jacobi recursion, superfactorial Hankel determinant, and quasi-definiteness.
* `PaperLib.Polynomial.recipFactorialPoly`, `PaperLib.Polynomial.monic_recipFactorialPoly`,
  `PaperLib.Polynomial.natDegree_recipFactorialPoly`,
  `PaperLib.Polynomial.coeff_recipFactorialPoly_pred`,
  `PaperLib.Polynomial.recipFactorialFunctional_X_pow_mul_recipFactorialPoly_eq_zero`,
  `PaperLib.Polynomial.isOrthogonalFamily_recipFactorialPoly`,
  `PaperLib.Polynomial.recipFactorialFunctional_recipFactorialPoly_sq`,
  `PaperLib.Polynomial.recipFactorialPoly_succ_eq`: closed-form monic orthogonal polynomials
  `Q_n^{(m)}(X)`,
  subleading coefficient, orthogonality, squared norms, and three-term recurrence.
* `PaperLib.Polynomial.rkMomentFunctional`, `PaperLib.Polynomial.rkOrthogonalPoly`,
  `PaperLib.Polynomial.det_hankelMatrix_rkMomentFunctional`,
  `PaperLib.Polynomial.rkOrthogonalPoly_succ_eq`,
  `PaperLib.Polynomial.rkMomentFunctional_rkOrthogonalPoly_mul`,
  `PaperLib.Polynomial.eval_rkOrthogonalPoly_two_pos`,
  `PaperLib.Polynomial.existsUnique_monic_eq_rkOrthogonalPoly_add_sum`: `m = 1` exponential-step
  moment
  functional and orthogonal basis `Q_n(X)`, unconditional Hankel determinant, two-term
  `X`-recurrence, indefinite real witness, and unique monic basis expansion.
-/

public section

noncomputable section

open scoped Nat Matrix

/-! ### 1. Shifted Superfactorial and Modulo-4 Hankel Sign -/

namespace PaperLib.Nat

/-- The shifted superfactorial `c(n) = ∏ i ∈ Finset.range n, i ! = 0! · 1! ⋯ (n - 1)!`, matching
the `1`-indexed product `∏_{i=1}^{n-1} i!` for all `n : ℕ` (`c(0) = c(1) = 1`). -/
@[expose] def superfactorial (n : ℕ) : ℕ := ∏ i ∈ Finset.range n, i !

/-- Definitional expansion of `PaperLib.superfactorial Nat`. -/
theorem superfactorial_def (n : ℕ) : superfactorial n = ∏ i ∈ Finset.range n, i ! := rfl

/-- Base value `PaperLib.superfactorial Nat 0 = 1`. -/
@[simp, grind =] theorem superfactorial_zero : superfactorial 0 = 1 := rfl

/-- Step recurrence `PaperLib.superfactorial Nat (n + 1) = PaperLib.superfactorial Nat n * n!`. -/
@[simp, grind =] theorem superfactorial_succ (n : ℕ) :
    superfactorial (n + 1) = superfactorial n * n ! := Finset.prod_range_succ _ n

@[simp] theorem superfactorial_one : superfactorial 1 = 1 := rfl

@[simp] theorem superfactorial_two : superfactorial 2 = 1 := rfl

/-- `PaperLib.superfactorial Nat n` is strictly positive for every `n : ℕ`. -/
theorem superfactorial_pos (n : ℕ) : 0 < superfactorial n :=
  Finset.prod_pos fun i _ ↦ Nat.factorial_pos i

/-- `PaperLib.superfactorial Nat n` is nonzero for every `n : ℕ`. -/
theorem superfactorial_ne_zero (n : ℕ) : superfactorial n ≠ 0 := (superfactorial_pos n).ne'

/-- The `0`-indexed product `∏_{i=0}^{n-1} i!` agrees with the `1`-indexed product
`∏_{i=1}^{n-1} i!` for every `n : ℕ` because `0! = 1` and `Finset.Ico 1 0 = ∅`. -/
theorem superfactorial_eq_prod_Ico (n : ℕ) : superfactorial n = ∏ i ∈ Finset.Ico 1 n, i ! := by
  induction n with
  | zero => simp
  | succ m ih =>
    rcases m with _ | k
    · simp
    · rw [superfactorial_succ, ih, ← Finset.prod_Ico_succ_top (by omega : 1 ≤ k + 1)]

/-- Bridge to Mathlib's `Nat.superFactorial`: `superfactorial n = (n - 1).superFactorial`, valid
unconditionally for all `n : ℕ` (including `n = 0` where `0 - 1 = 0`). -/
theorem superfactorial_eq_superFactorial (n : ℕ) : superfactorial n = (n - 1).superFactorial := by
  rcases n with _ | m
  · rfl
  · rw [Nat.add_sub_cancel, ← Nat.prod_range_succ_factorial, superfactorial_def]

/-- Shifted bridge `superfactorial (n + 1) = n.superFactorial`. -/
theorem superfactorial_succ_eq_superFactorial (n : ℕ) : superfactorial (n + 1) = n.superFactorial :=
  by rw [superfactorial_eq_superFactorial, Nat.add_sub_cancel]

end PaperLib.Nat

open Polynomial PaperLib.Nat
namespace PaperLib.Polynomial

/-- The modulo-`4` Hankel determinant sign `σ(n) = (-1) ^ (n * (n - 1) / 2) ∈ ℤ`, taking values
`1, 1, -1, -1` according to `n mod 4 ∈ {0, 1}` vs. `{2, 3}`. -/
@[expose] def hankelSign (n : ℕ) : ℤ := (-1 : ℤ) ^ (n * (n - 1) / 2)

/-- Definitional expansion of `PaperLib.Polynomial.hankelSign`. -/
theorem hankelSign_def (n : ℕ) : hankelSign n = (-1 : ℤ) ^ (n * (n - 1) / 2) := rfl

@[simp, grind =] theorem hankelSign_zero : hankelSign 0 = 1 := rfl

@[simp, grind =] theorem hankelSign_one : hankelSign 1 = 1 := rfl

@[simp, grind =] theorem hankelSign_two : hankelSign 2 = -1 := rfl

@[simp, grind =] theorem hankelSign_three : hankelSign 3 = -1 := rfl

/-- Step identity `σ(n + 1) = (-1)^n * σ(n)` from `(n + 1) n / 2 = n + n (n - 1) / 2`. -/
theorem hankelSign_succ (n : ℕ) : hankelSign (n + 1) = (-1 : ℤ) ^ n * hankelSign n := by
  have htri : (n + 1) * n / 2 = n + n * (n - 1) / 2 := by
    apply Nat.mul_right_cancel (by decide : 0 < 2)
    have hd1 := Nat.div_mul_cancel (Nat.even_mul_pred_self (n + 1)).two_dvd
    have hd2 := Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd
    rw [Nat.add_sub_cancel] at hd1
    rcases n with _ | m
    · simp
    · rw [Nat.add_sub_cancel] at hd2 ⊢; linear_combination hd1 - hd2
  rw [hankelSign_def, hankelSign_def, Nat.add_sub_cancel, htri, pow_add]

/-- Advancing `n` by `2` negates `hankelSign`: `hankelSign (n + 2) = -hankelSign n`. -/
@[simp] theorem hankelSign_add_two (n : ℕ) : hankelSign (n + 2) = -hankelSign n := by
  rw [hankelSign_succ (n + 1), hankelSign_succ n, ← mul_assoc, ← pow_add,
    show n + 1 + n = 2 * n + 1 by omega, pow_succ, pow_mul, neg_one_sq, one_pow]; ring

/-- `hankelSign` is periodic of period `4`. -/
theorem hankelSign_add_four (n : ℕ) : hankelSign (n + 4) = hankelSign n := by
  rw [show n + 4 = (n + 2) + 2 by omega, hankelSign_add_two, hankelSign_add_two, neg_neg]

/-- Modulo-`4` characterization of `hankelSign`: `hankelSign n = 1` when `n % 4 ∈ {0, 1}` and
`-1` when `n % 4 ∈ {2, 3}`. -/
theorem hankelSign_eq_ite_mod_four (n : ℕ) :
    hankelSign n = if n % 4 = 0 ∨ n % 4 = 1 then 1 else -1 := by
  have hmod : hankelSign n = hankelSign (n % 4) := by
    conv_lhs => rw [← Nat.div_add_mod n 4]
    generalize n / 4 = q; induction q with
    | zero => simp
    | succ q ih =>
      rw [show 4 * (q + 1) + n % 4 = (4 * q + n % 4) + 4 by omega, hankelSign_add_four, ih]
  rw [hmod]
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h | h | h | h <;> simp [h]

/-- `hankelSign n` is never zero. -/
theorem hankelSign_ne_zero (n : ℕ) : hankelSign n ≠ 0 := by
  rw [hankelSign_eq_ite_mod_four]; split_ifs <;> decide

/-- `(hankelSign n)^2 = 1` for every `n : ℕ`. -/
@[simp] theorem hankelSign_sq (n : ℕ) : hankelSign n ^ 2 = 1 := by
  rw [hankelSign_def, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow]

/-- Multiplicative self-inverse identity `hankelSign n * hankelSign n = 1`. -/
theorem hankelSign_mul_self (n : ℕ) : hankelSign n * hankelSign n = 1 := by
  rw [← sq, hankelSign_sq]

/-- Opposite-sign identity `hankelSign (n + 2) * hankelSign n = -1` used in the Desnanot–Jacobi
inductive step. -/
theorem hankelSign_add_two_mul (n : ℕ) : hankelSign (n + 2) * hankelSign n = -1 := by
  rw [hankelSign_add_two, neg_mul, hankelSign_mul_self]

/-! ### 2. Shifted Reciprocal-Factorial Moment Functional and Hankel Determinants -/

section FieldBasic

variable (K : Type*) [Field K]

/-- The shifted reciprocal-factorial moment functional `L_m : K[X] →ₗ[K] K` sending `X^k` to
`1 / (m + k)!` for `m, k : ℕ`. -/
@[expose] def recipFactorialFunctional (m : ℕ) : K[X] →ₗ[K] K :=
  momentFunctional fun k ↦ (((m + k)! : K))⁻¹

/-- Definitional expansion of `recipFactorialFunctional`. -/
theorem recipFactorialFunctional_def (m : ℕ) :
    recipFactorialFunctional K m = momentFunctional fun k ↦ (((m + k)! : K))⁻¹ := rfl

/-- Evaluation of `recipFactorialFunctional K m` on monomials `X^k`. -/
@[simp, grind =] theorem recipFactorialFunctional_X_pow (m k : ℕ) :
    recipFactorialFunctional K m (X ^ k) = (((m + k)! : K))⁻¹ := momentFunctional_X_pow _ k

@[simp, grind =] theorem recipFactorialFunctional_one (m : ℕ) :
    recipFactorialFunctional K m 1 = ((m ! : K))⁻¹ := by
  rw [recipFactorialFunctional_def, momentFunctional_one, add_zero]

@[simp, grind =] theorem recipFactorialFunctional_C (m : ℕ) (c : K) :
    recipFactorialFunctional K m (C c) = c * ((m ! : K))⁻¹ := by
  rw [recipFactorialFunctional_def, momentFunctional_C, add_zero]

@[simp, grind =] theorem recipFactorialFunctional_X (m : ℕ) :
    recipFactorialFunctional K m X = (((m + 1)! : K))⁻¹ := by
  rw [recipFactorialFunctional_def, momentFunctional_X]

@[simp, grind =] theorem recipFactorialFunctional_monomial (m k : ℕ) (c : K) :
    recipFactorialFunctional K m (monomial k c) = c * (((m + k)! : K))⁻¹ :=
  momentFunctional_monomial _ k c

/-- Entry `(i, j)` of the `n × n` Hankel moment matrix `H_n(m)` is `((m + i + j)!)⁻¹`. -/
@[grind =] theorem hankelMatrix_recipFactorialFunctional_apply (m n : ℕ) (i j : Fin n) :
    hankelMatrix (recipFactorialFunctional K m) n i j =
      (((m + ((i : ℕ) + (j : ℕ)))! : K))⁻¹ := by
  rw [hankelMatrix_apply, recipFactorialFunctional_X_pow]

/-- For `n = 0`, `det H_0(m) = 1`. -/
theorem det_hankelMatrix_recipFactorialFunctional_zero (m : ℕ) :
    (hankelMatrix (recipFactorialFunctional K m) 0).det = 1 := Matrix.det_isEmpty

/-- For `n = 1`, `det H_1(m) = (m!)⁻¹`. -/
theorem det_hankelMatrix_recipFactorialFunctional_one (m : ℕ) :
    (hankelMatrix (recipFactorialFunctional K m) 1).det = ((m ! : K))⁻¹ := by
  rw [Matrix.det_unique]; simp

/-- **Desnanot–Jacobi Hankel Determinant Recursion**: setting `M_n(m) = det H_n(m)`, for all
`n, m : ℕ`, `M_{n+2}(m) * M_n(m + 2) = M_{n+1}(m + 2) * M_{n+1}(m) - M_{n+1}(m + 1)^2`. -/
theorem det_hankelMatrix_recipFactorialFunctional_rec (n m : ℕ) :
    (hankelMatrix (recipFactorialFunctional K m) (n + 2)).det *
      (hankelMatrix (recipFactorialFunctional K (m + 2)) n).det =
    (hankelMatrix (recipFactorialFunctional K (m + 2)) (n + 1)).det *
      (hankelMatrix (recipFactorialFunctional K m) (n + 1)).det -
    (hankelMatrix (recipFactorialFunctional K (m + 1)) (n + 1)).det ^ 2 := by
  let A := hankelMatrix (recipFactorialFunctional K m) (n + 2)
  have hdj := Matrix.det_interiorCore_mul_det A
  have hcore : Matrix.interiorCore A = hankelMatrix (recipFactorialFunctional K (m + 2)) n := by
    ext i j; simp only [A, Matrix.interiorCore_apply, hankelMatrix_recipFactorialFunctional_apply,
      Fin.val_succ, Fin.val_castSucc]; congr 3; omega
  have hll : A.submatrix (Fin.last (n + 1)).succAbove (Fin.last (n + 1)).succAbove =
      hankelMatrix (recipFactorialFunctional K m) (n + 1) := by
    ext i j; simp [A, Fin.succAbove_last]
  have h00 : A.submatrix (0 : Fin (n + 2)).succAbove (0 : Fin (n + 2)).succAbove =
      hankelMatrix (recipFactorialFunctional K (m + 2)) (n + 1) := by
    ext i j; simp only [A, Matrix.submatrix_apply, Fin.zero_succAbove,
      hankelMatrix_recipFactorialFunctional_apply, Fin.val_succ]; congr 3; omega
  have hl0 : A.submatrix (Fin.last (n + 1)).succAbove (0 : Fin (n + 2)).succAbove =
      hankelMatrix (recipFactorialFunctional K (m + 1)) (n + 1) := by
    ext i j; simp only [A, Matrix.submatrix_apply, Fin.succAbove_last, Fin.zero_succAbove,
      hankelMatrix_recipFactorialFunctional_apply, Fin.val_castSucc, Fin.val_succ]; congr 3; omega
  have h0l : A.submatrix (0 : Fin (n + 2)).succAbove (Fin.last (n + 1)).succAbove =
      hankelMatrix (recipFactorialFunctional K (m + 1)) (n + 1) := by
    ext i j; simp only [A, Matrix.submatrix_apply, Fin.zero_succAbove, Fin.succAbove_last,
      hankelMatrix_recipFactorialFunctional_apply, Fin.val_succ, Fin.val_castSucc]; congr 3; omega
  rw [hcore, hll, h00, hl0, h0l] at hdj; linear_combination hdj

/-- The `n`-th monic orthogonal polynomial `Q_n^{(m)}(X) ∈ K[X]` attached to
`recipFactorialFunctional K m`: `Q_0^{(m)} = 1`, and for `n ≥ 1`,
`Q_n^{(m)}(X) = ∑_{k=0}^n (-1)^{n-k} C(n, k) ((m + n + k - 1)! / (m + 2n - 1)!) X^k`. -/
@[expose] def recipFactorialPoly (m : ℕ) : ℕ → K[X]
  | 0 => 1
  | n + 1 => ∑ k ∈ Finset.range (n + 2),
      C ((-1 : K) ^ (n + 1 - k) * ((n + 1).choose k : K) *
        (((m + n + k)! : K) / ((m + 2 * n + 1)! : K))) * X ^ k

/-- Definitional expansion of `recipFactorialPoly`. -/
theorem recipFactorialPoly_def (m n : ℕ) :
    recipFactorialPoly K m n = match n with
      | 0 => 1
      | d + 1 => ∑ k ∈ Finset.range (d + 2),
          C ((-1 : K) ^ (d + 1 - k) * ((d + 1).choose k : K) *
            (((m + d + k)! : K) / ((m + 2 * d + 1)! : K))) * X ^ k :=
  match n with | 0 => rfl | _ + 1 => rfl

/-- Zeroth shifted reciprocal-factorial polynomial: `Q_0^{(m)}(X) = 1`. -/
@[simp, grind =] theorem recipFactorialPoly_zero (m : ℕ) : recipFactorialPoly K m 0 = 1 := rfl

/-- Closed-form sum representation of `recipFactorialPoly K m n` for `1 ≤ n`. -/
theorem recipFactorialPoly_eq_sum (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    recipFactorialPoly K m n = ∑ k ∈ Finset.range (n + 1),
      C ((-1 : K) ^ (n - k) * (n.choose k : K) *
        (((m + n + k - 1)! : K) / ((m + 2 * n - 1)! : K))) * X ^ k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn; rw [add_comm 1 d, recipFactorialPoly_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show m + (d + 1) + k - 1 = m + d + k by omega,
    show m + 2 * (d + 1) - 1 = m + 2 * d + 1 by omega]

/-- Explicit coefficient formula for `recipFactorialPoly K m n` when `1 ≤ n`. -/
theorem coeff_recipFactorialPoly (m : ℕ) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (recipFactorialPoly K m n).coeff k = if k ≤ n then
      (-1 : K) ^ (n - k) * (n.choose k : K) * (((m + n + k - 1)! : K) / ((m + 2 * n - 1)! : K))
    else 0 := by
  rw [recipFactorialPoly_eq_sum K m hn, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_range, Nat.lt_succ_iff]

/-- Diagonal recurrence coefficient `γ_n(m) = λ_{n+1}(m) - λ_n(m)` of `Q_n^{(m)}`, where
`λ_n(m) = [X^{n-1}] Q_n^{(m)}`. -/
@[expose] def recipFactorialGamma (m n : ℕ) : K :=
  (recipFactorialPoly K m (n + 1)).coeff n - (recipFactorialPoly K m n).coeff (n - 1)

/-- Definitional expansion of `recipFactorialGamma`. -/
theorem recipFactorialGamma_def (m n : ℕ) :
    recipFactorialGamma K m n =
      (recipFactorialPoly K m (n + 1)).coeff n - (recipFactorialPoly K m n).coeff (n - 1) := rfl

/-- Off-diagonal recurrence coefficient `β_n(m) = -(M_{n-1}(m) / M_n(m)) * (M_{n+1}(m) / M_n(m))`
of `Q_n^{(m)}`, where `M_k(m) = det H_k(m)`. -/
@[expose] def recipFactorialBeta (m n : ℕ) : K :=
  -((hankelMatrix (recipFactorialFunctional K m) (n - 1)).det /
      (hankelMatrix (recipFactorialFunctional K m) n).det) *
    ((hankelMatrix (recipFactorialFunctional K m) (n + 1)).det /
      (hankelMatrix (recipFactorialFunctional K m) n).det)

/-- Definitional expansion of `recipFactorialBeta`. -/
theorem recipFactorialBeta_def (m n : ℕ) :
    recipFactorialBeta K m n =
      -((hankelMatrix (recipFactorialFunctional K m) (n - 1)).det /
          (hankelMatrix (recipFactorialFunctional K m) n).det) *
        ((hankelMatrix (recipFactorialFunctional K m) (n + 1)).det /
          (hankelMatrix (recipFactorialFunctional K m) n).det) := rfl

/-- The exponential-step / Runge–Kutta tall-tree moment functional `L : K[X] →ₗ[K] K` sending
`X^n ↦ 1 / (n + 1)!`, i.e., `recipFactorialFunctional K 1`. -/
@[expose] def rkMomentFunctional : K[X] →ₗ[K] K := recipFactorialFunctional K 1

/-- Definitional expansion of `rkMomentFunctional`. -/
theorem rkMomentFunctional_def : rkMomentFunctional K = recipFactorialFunctional K 1 := rfl

@[simp, grind =] theorem rkMomentFunctional_X_pow (n : ℕ) :
    rkMomentFunctional K (X ^ n) = (((n + 1)! : K))⁻¹ := by
  rw [rkMomentFunctional_def, recipFactorialFunctional_X_pow, add_comm 1 n]

@[simp, grind =] theorem rkMomentFunctional_one : rkMomentFunctional K 1 = 1 := by
  rw [rkMomentFunctional_def, recipFactorialFunctional_one]; simp

@[simp, grind =] theorem rkMomentFunctional_C (c : K) : rkMomentFunctional K (C c) = c := by
  rw [rkMomentFunctional_def, recipFactorialFunctional_C]; simp

/-- The `n`-th monic orthogonal polynomial `Q_n(X) = Q_n^{(1)}(X)` for `rkMomentFunctional K`. -/
@[expose] def rkOrthogonalPoly (n : ℕ) : K[X] := recipFactorialPoly K 1 n

/-- Definitional expansion of `rkOrthogonalPoly`. -/
theorem rkOrthogonalPoly_def (n : ℕ) : rkOrthogonalPoly K n = recipFactorialPoly K 1 n := rfl

/-- Zeroth exponential-step orthogonal polynomial: `Q_0(X) = 1`. -/
@[simp, grind =] theorem rkOrthogonalPoly_zero : rkOrthogonalPoly K 0 = 1 := rfl

/-- Zeroth squared norm `ζ_0 = L(Q_0^2) = 1`. -/
theorem rkMomentFunctional_rkOrthogonalPoly_zero_sq :
    rkMomentFunctional K (rkOrthogonalPoly K 0 ^ 2) = 1 := by simp

private theorem degree_sub_lt_of_coeff_eq {P Q : K[X]} {m : ℕ}
    (hPd : P.natDegree ≤ m) (hQd : Q.natDegree ≤ m) (hc : P.coeff m = Q.coeff m) :
    (P - Q).degree < (m : WithBot ℕ) := by
  by_cases h0 : P - Q = 0
  · simp [h0]
  · rw [degree_eq_natDegree h0, Nat.cast_lt]
    refine lt_of_le_of_ne ((natDegree_sub_le _ _).trans (max_le hPd hQd))
      fun heq ↦ (leadingCoeff_ne_zero.mpr h0) (by rw [leadingCoeff, heq, coeff_sub, hc, sub_self])

private theorem degree_sub_lt_of_monic_natDegree_eq {P Q : K[X]} {m : ℕ}
    (hPm : P.Monic) (hPd : P.natDegree = m) (hQm : Q.Monic) (hQd : Q.natDegree = m) :
    (P - Q).degree < (m : WithBot ℕ) :=
  degree_sub_lt_of_coeff_eq K hPd.le hQd.le (by
    have h1 : P.coeff m = 1 := by rw [← hPd, coeff_natDegree, hPm]
    have h2 : Q.coeff m = 1 := by rw [← hQd, coeff_natDegree, hQm]
    rw [h1, h2])

private theorem cast_factorial_succ (n : ℕ) : ((n + 1)! : K) = ((n + 1 : ℕ) : K) * (n ! : K) := by
  rw [Nat.factorial_succ, Nat.cast_mul]

private theorem cast_superfactorial_succ (n : ℕ) :
    (superfactorial (n + 1) : K) = (superfactorial n : K) * (n ! : K) := by
  rw [PaperLib.Nat.superfactorial_succ, Nat.cast_mul]

private theorem cast_superfactorial_add_two (n : ℕ) :
    (superfactorial (n + 2) : K) = (superfactorial n : K) * (n ! : K) * ((n + 1)! : K) := by
  rw [show n + 2 = (n + 1) + 1 by omega, PaperLib.Nat.superfactorial_succ,
    PaperLib.Nat.superfactorial_succ]
  push_cast; ring

private theorem eq_zero_of_degree_lt_of_forall_mul_eq_zero {L : K[X] →ₗ[K] K} {P : ℕ → K[X]}
    (hfam : IsOrthogonalFamily L P) (hmonic : ∀ k, (P k).Monic) {n : ℕ} {R : K[X]}
    (hdeg : R.degree < (n : WithBot ℕ)) (horth : ∀ j < n, L (R * P j) = 0) : R = 0 := by
  by_contra hR_ne; let k := R.natDegree
  have hk_lt : k < n := by rwa [degree_eq_natDegree hR_ne, Nat.cast_lt] at hdeg
  have hck : (P k).coeff k = 1 := by
    have hm := hmonic k; rwa [Monic, leadingCoeff, hfam.natDegree_eq k] at hm
  have hrem_deg : (R - C R.leadingCoeff * P k).degree < (k : WithBot ℕ) :=
    degree_sub_lt_of_coeff_eq K le_rfl ((natDegree_C_mul_le _ _).trans (hfam.natDegree_eq k).le)
      (by rw [coeff_C_mul, hck, mul_one, leadingCoeff])
  have hzero := horth k hk_lt
  rw [show R * P k = C R.leadingCoeff * P k ^ 2 + P k * (R - C R.leadingCoeff * P k) by ring,
    map_add, ← smul_eq_C_mul, map_smul, smul_eq_mul,
    hfam.apply_mul_eq_zero_of_degree_lt hrem_deg, add_zero] at hzero
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr hR_ne) (hfam.apply_sq_ne_zero k) hzero

end FieldBasic

section RecipFactorialDet
variable (K : Type*) [Field K] [CharZero K]
private theorem cast_factorial_ne_zero (n : ℕ) : (n ! : K) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)

private theorem cast_superfactorial_ne_zero (n : ℕ) : (superfactorial n : K) ≠ 0 :=
  Nat.cast_ne_zero.mpr (PaperLib.Nat.superfactorial_ne_zero n)

/-- For `n = 2`, `det H_2(m) = -((m + 1)! * (m + 2)!)⁻¹`. -/
theorem det_hankelMatrix_recipFactorialFunctional_two (m : ℕ) :
    (hankelMatrix (recipFactorialFunctional K m) 2).det =
      -((((m + 1)! : K) * ((m + 2)! : K)))⁻¹ := by
  rw [Matrix.det_fin_two]
  simp only [hankelMatrix_recipFactorialFunctional_apply, Fin.val_zero, Fin.val_one, add_zero]
  have hm0 := cast_factorial_ne_zero K m
  have hm1 := cast_factorial_ne_zero K (m + 1)
  have hm2 := cast_factorial_ne_zero K (m + 2)
  field_simp [hm0, hm1, hm2]; rw [cast_factorial_succ K (m + 1), cast_factorial_succ K m]
  push_cast; ring

/-- **Closed-Form Superfactorial Hankel Determinant Formula**: for every `m : ℕ` and every `n ≥ 1`,
`det H_n(m) = σ(n) * c(n) * c(m + n - 1) / c(m + 2n - 1)`, where `c(k) = superfactorial k` and
`σ(n) = hankelSign n`. -/
theorem det_hankelMatrix_recipFactorialFunctional (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (hankelMatrix (recipFactorialFunctional K m) n).det =
      (hankelSign n : K) * ((superfactorial n : K) * (superfactorial (m + n - 1) : K)) /
        (superfactorial (m + 2 * n - 1) : K) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn; rw [add_comm 1 d]; clear hn
  induction d using Nat.twoStepInduction generalizing m with
  | zero =>
    change (hankelMatrix (recipFactorialFunctional K m) 1).det = _
    rw [det_hankelMatrix_recipFactorialFunctional_one, hankelSign_one, Int.cast_one,
      PaperLib.Nat.superfactorial_one, Nat.cast_one, one_mul, one_mul, Nat.add_sub_cancel,
      show m + 2 * 1 - 1 = m + 1 by omega, cast_superfactorial_succ K m]
    have hsf := cast_superfactorial_ne_zero K m; have hfac := cast_factorial_ne_zero K m
    field_simp [hsf, hfac]
  | one =>
    change (hankelMatrix (recipFactorialFunctional K m) 2).det = _
    rw [det_hankelMatrix_recipFactorialFunctional_two, hankelSign_two, Int.cast_neg, Int.cast_one,
      PaperLib.Nat.superfactorial_two, Nat.cast_one, one_mul, show m + 2 - 1 = m + 1 by omega,
      show m + 2 * 2 - 1 = (m + 1) + 2 by omega, cast_superfactorial_add_two K (m + 1)]
    have hsf := cast_superfactorial_ne_zero K (m + 1)
    have hf1 := cast_factorial_ne_zero K (m + 1); have hf2 := cast_factorial_ne_zero K (m + 1 + 1)
    field_simp [hsf, hf1, hf2]
  | more k ih0 ih1 =>
    have hrec := det_hankelMatrix_recipFactorialFunctional_rec K (k + 1) m
    rw [show k + 1 + 2 = k + 3 by omega, show k + 1 + 1 = k + 2 by omega] at hrec
    have hM0 := ih0 (m + 2)
    have hM1a := ih1 (m + 2); have hM1b := ih1 m; have hM1c := ih1 (m + 1)
    rw [show k + 1 + 1 = k + 2 by omega] at hM1a hM1b hM1c
    have hM0_ne : (hankelMatrix (recipFactorialFunctional K (m + 2)) (k + 1)).det ≠ 0 := by
      rw [hM0]
      exact div_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr (hankelSign_ne_zero _))
        (mul_ne_zero (cast_superfactorial_ne_zero K _) (cast_superfactorial_ne_zero K _)))
        (cast_superfactorial_ne_zero K _)
    apply mul_right_cancel₀ hM0_ne
    rw [show k + 1 + 1 + 1 = k + 3 by omega, hrec, hM0, hM1a, hM1b, hM1c]
    have hs1 : (hankelSign (k + 3) : K) * (hankelSign (k + 1) : K) = -1 := by
      exact_mod_cast hankelSign_add_two_mul (k + 1)
    have hs2 : (hankelSign (k + 2) : K) ^ 2 = 1 := by exact_mod_cast hankelSign_sq (k + 2)
    set A : ℕ := m + k + 1; set B : ℕ := m + 2 * k + 3
    rw [show m + (k + 3) - 1 = A + 1 by omega, show m + 2 + (k + 1) - 1 = A + 1 by omega,
      show m + 2 + (k + 2) - 1 = A + 2 by omega, show m + (k + 2) - 1 = A by omega,
      show m + 1 + (k + 2) - 1 = A + 1 by omega, show m + 2 * (k + 3) - 1 = B + 2 by omega,
      show m + 2 + 2 * (k + 1) - 1 = B by omega, show m + 2 + 2 * (k + 2) - 1 = B + 2 by omega,
      show m + 2 * (k + 2) - 1 = B by omega, show m + 1 + 2 * (k + 2) - 1 = B + 1 by omega,
      show k + 3 = (k + 1) + 2 by omega, cast_superfactorial_add_two K (k + 1),
      show k + 2 = (k + 1) + 1 by rfl, cast_superfactorial_succ K (k + 1),
      cast_superfactorial_succ K A, cast_superfactorial_add_two K A,
      cast_superfactorial_succ K B, cast_superfactorial_add_two K B,
      cast_factorial_succ K (k + 1), cast_factorial_succ K A, cast_factorial_succ K B]
    have hdB0 := cast_superfactorial_ne_zero K B; have hfB0 := cast_factorial_ne_zero K B
    have hB1_ne : ((B + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hdB0, hfB0, hB1_ne]
    have hlin : ((k + 1 + 1 : ℕ) : K) = ((B + 1 : ℕ) : K) - ((A + 1 : ℕ) : K) := by
      dsimp [A, B]; push_cast; ring
    rw [hlin, hs2]
    linear_combination
      -((superfactorial (k + 1) : K) ^ 2 * ((k + 1)! : K) ^ 2 * (superfactorial A : K) ^ 2 *
        (A ! : K) ^ 2 * (((B + 1 : ℕ) : K) - ((A + 1 : ℕ) : K))) * hs1

/-- Every leading principal Hankel determinant `det H_n(m)` is nonzero (including `n = 0`). -/
theorem det_hankelMatrix_recipFactorialFunctional_ne_zero (m n : ℕ) :
    (hankelMatrix (recipFactorialFunctional K m) n).det ≠ 0 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rw [det_hankelMatrix_recipFactorialFunctional K m (Nat.one_le_iff_ne_zero.mpr hn0)]
    exact div_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr (hankelSign_ne_zero n))
      (mul_ne_zero (cast_superfactorial_ne_zero K n) (cast_superfactorial_ne_zero K _)))
      (cast_superfactorial_ne_zero K _)

/-- **Quasi-Definiteness of Shifted Reciprocal-Factorial Functionals**: for every shift `m : ℕ`
(including `m = 0` and `m = 1`), `recipFactorialFunctional K m` is quasi-definite. -/
theorem isQuasiDefinite_recipFactorialFunctional (m : ℕ) :
    IsQuasiDefinite (recipFactorialFunctional K m) :=
  det_hankelMatrix_recipFactorialFunctional_ne_zero K m

end RecipFactorialDet

/-! ### 3. Explicit Shifted Reciprocal-Factorial Orthogonal Polynomials `Q_n^{(m)}(X)` -/

section RecipFactorialPoly

variable (K : Type*) [Field K] [CharZero K]

/-- First shifted reciprocal-factorial polynomial: `Q_1^{(m)}(X) = X - C (1 / (m + 1))`. -/
theorem recipFactorialPoly_one (m : ℕ) :
    recipFactorialPoly K m 1 = X - C (1 / ((m + 1 : ℕ) : K)) := by
  rw [recipFactorialPoly_eq_sum K m le_rfl, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, pow_one, Nat.choose_zero_right, Nat.cast_one, mul_one, add_zero,
    show m + 1 - 1 = m by omega, show m + 2 * 1 - 1 = m + 1 by omega, pow_zero, Nat.sub_self,
    Nat.choose_self]
  have hm0 := cast_factorial_ne_zero K m
  have hm1 : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [div_self (cast_factorial_ne_zero K (m + 1)),
    show (m ! : K) / ((m + 1)! : K) = 1 / ((m + 1 : ℕ) : K) by
      rw [cast_factorial_succ K m]; field_simp [hm0, hm1]]
  simp only [one_mul, map_one, neg_one_mul, map_neg]; ring

private theorem coeff_recipFactorialPoly_self (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (recipFactorialPoly K m n).coeff n = 1 := by
  rw [coeff_recipFactorialPoly K m hn n, ite_eq_left_iff.mpr (by omega), Nat.sub_self, pow_zero,
    Nat.choose_self, Nat.cast_one, one_mul, one_mul, show m + n + n - 1 = m + 2 * n - 1 by omega,
    div_self (cast_factorial_ne_zero K _)]

/-- Every `recipFactorialPoly K m n` has `natDegree = n`. -/
@[simp, grind =] theorem natDegree_recipFactorialPoly (m n : ℕ) :
    (recipFactorialPoly K m n).natDegree = n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_)
      (le_natDegree_of_ne_zero (by rw [coeff_recipFactorialPoly_self K m hn]; exact one_ne_zero))
    rw [coeff_recipFactorialPoly K m hn k, ite_eq_right_iff.mpr (by omega)]

/-- Every `recipFactorialPoly K m n` is monic. -/
theorem monic_recipFactorialPoly (m n : ℕ) : (recipFactorialPoly K m n).Monic := by
  rw [Monic, leadingCoeff, natDegree_recipFactorialPoly]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · exact coeff_recipFactorialPoly_self K m (Nat.one_le_iff_ne_zero.mpr hn0)

/-- Every `recipFactorialPoly K m n` is nonzero. -/
theorem recipFactorialPoly_ne_zero (m n : ℕ) : recipFactorialPoly K m n ≠ 0 :=
  (monic_recipFactorialPoly K m n).ne_zero

/-- Subleading coefficient formula: for `1 ≤ n`, the coefficient of `X^(n - 1)` in `Q_n^{(m)}` is
`-n / (m + 2n - 1)`. -/
theorem coeff_recipFactorialPoly_pred (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (recipFactorialPoly K m n).coeff (n - 1) = -(n : K) / ((m + 2 * n - 1 : ℕ) : K) := by
  have hch : n.choose (n - 1) = n := by
    rw [← Nat.choose_symm (by omega : n - 1 ≤ n), show n - (n - 1) = 1 by omega,
      Nat.choose_one_right]
  rw [coeff_recipFactorialPoly K m hn (n - 1), ite_eq_left_iff.mpr (by omega),
    show n - (n - 1) = 1 by omega, pow_one, hch, show m + n + (n - 1) - 1 = m + 2 * n - 2 by omega,
    show m + 2 * n - 1 = (m + 2 * n - 2) + 1 by omega, cast_factorial_succ K (m + 2 * n - 2)]
  have hfac := cast_factorial_ne_zero K (m + 2 * n - 2)
  have hden_ne : ((m + 2 * n - 2 + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hfac, hden_ne]

/-- **Monomial Orthogonality**: `L_m(X^j Q_n^{(m)}(X)) = 0` whenever `j < n`, proved directly by
recognizing the sum as the `n`-th forward difference of the degree-`(n - 1 - j)` falling-factorial
polynomial `k ↦ ∏_{i=0}^{n - 2 - j} (m + j + 1 + k + i)`. -/
theorem recipFactorialFunctional_X_pow_mul_recipFactorialPoly_eq_zero (m : ℕ) {j n : ℕ}
    (hjn : j < n) :
    recipFactorialFunctional K m (X ^ j * recipFactorialPoly K m n) = 0 := by
  rw [recipFactorialPoly_eq_sum K m (by omega : 1 ≤ n), Finset.mul_sum, map_sum]
  set d : ℕ := n - 1 - j
  let P : K[X] := ∏ i ∈ Finset.range d, (X + C ((m + j + 1 + i : ℕ) : K))
  have hdegP : P.natDegree = d := by
    dsimp [P]; rw [natDegree_prod _ _ fun i _ ↦ (monic_X_add_C _).ne_zero]
    rw [Finset.sum_congr rfl (fun i _ ↦ natDegree_X_add_C ((m + j + 1 + i : ℕ) : K)),
      Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  have hevalP : ∀ k : ℕ, P.eval (k : K) * ((m + j + k)! : K) = ((m + n + k - 1)! : K) := by
    intro k; rw [show m + n + k - 1 = (m + j + k) + d by omega]; dsimp [P]; rw [eval_prod]
    clear hdegP; induction d with
    | zero => simp
    | succ r ih =>
      rw [Finset.prod_range_succ, mul_right_comm, ih, ← add_assoc (m + j + k) r 1,
        Nat.factorial_succ]; simp only [eval_add, eval_X, eval_C]; push_cast; ring
  have hterm : ∀ k ∈ Finset.range (n + 1),
      recipFactorialFunctional K m (X ^ j * (C ((-1 : K) ^ (n - k) * (n.choose k : K) *
        (((m + n + k - 1)! : K) / ((m + 2 * n - 1)! : K))) * X ^ k)) =
      (((m + 2 * n - 1)! : K))⁻¹ *
        ((((-1 : ℤ) ^ (n - k) * (n.choose k : ℤ) : ℤ) : K) * P.eval (k : K)) := fun k _ ↦ by
    rw [show X ^ j * (C ((-1 : K) ^ (n - k) * (n.choose k : K) *
        (((m + n + k - 1)! : K) / ((m + 2 * n - 1)! : K))) * X ^ k) =
        ((-1 : K) ^ (n - k) * (n.choose k : K) *
          (((m + n + k - 1)! : K) / ((m + 2 * n - 1)! : K))) • X ^ (j + k) by
      rw [smul_eq_C_mul, pow_add]; ring,
      map_smul, recipFactorialFunctional_X_pow, smul_eq_mul,
      show m + (j + k) = m + j + k by omega, ← hevalP k]
    have hfk := cast_factorial_ne_zero K (m + j + k); push_cast; field_simp [hfk]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hfwd := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt
    (P := P) (n := n) (by omega)) (0 : K)
  rw [Pi.zero_apply, fwdDiff_iter_eq_sum_shift] at hfwd
  have hsum_eq : (∑ k ∈ Finset.range (n + 1),
      (((-1 : ℤ) ^ (n - k) * (n.choose k : ℤ) : ℤ) : K) * P.eval (k : K)) =
      ∑ k ∈ Finset.range (n + 1),
        ((-1 : ℤ) ^ (n - k) * (n.choose k : ℤ)) • P.eval ((0 : K) + k • (1 : K)) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [zsmul_eq_mul, zero_add, nsmul_one]
  rw [hsum_eq, hfwd, mul_zero]

/-- Lower-degree orthogonality: `L_m(Q_n^{(m)} * q) = 0` whenever `q.degree < n`. -/
theorem recipFactorialFunctional_recipFactorialPoly_mul_eq_zero_of_degree_lt (m n : ℕ)
    {q : K[X]} (hq : q.degree < n) :
    recipFactorialFunctional K m (recipFactorialPoly K m n * q) = 0 :=
  apply_mul_eq_zero_of_forall_lt_X_pow
    (fun _ hj ↦ recipFactorialFunctional_X_pow_mul_recipFactorialPoly_eq_zero K m hj) hq

/-- Pairwise orthogonality `L_m(Q_i^{(m)} Q_j^{(m)}) = 0` for `i ≠ j`. -/
theorem recipFactorialFunctional_recipFactorialPoly_mul_eq_zero (m : ℕ) {i j : ℕ} (hij : i ≠ j) :
    recipFactorialFunctional K m (recipFactorialPoly K m i * recipFactorialPoly K m j) = 0 :=
  pairwise_apply_mul_eq_zero_of_forall_lt_X_pow (fun k ↦ (natDegree_recipFactorialPoly K m k).le)
    (fun _ _ hj ↦ recipFactorialFunctional_X_pow_mul_recipFactorialPoly_eq_zero K m hj) hij

/-- Orthogonal prefix property of `(recipFactorialPoly K m)` of every length `n`. -/
theorem isOrthogonalPrefix_recipFactorialPoly (m n : ℕ) :
    IsOrthogonalPrefix (recipFactorialFunctional K m) (recipFactorialPoly K m) n :=
  ⟨fun i _ ↦ ⟨natDegree_recipFactorialPoly K m i, recipFactorialPoly_ne_zero K m i⟩,
    fun _ _ _ _ hij ↦ recipFactorialFunctional_recipFactorialPoly_mul_eq_zero K m hij⟩

/-- **Squared-Norm Hankel Determinant Ratio**: for every `m, n : ℕ`,
`L_m((Q_n^{(m)})^2) = det H_{n+1}(m) / det H_n(m)`. -/
theorem recipFactorialFunctional_recipFactorialPoly_sq (m n : ℕ) :
    recipFactorialFunctional K m (recipFactorialPoly K m n ^ 2) =
      (hankelMatrix (recipFactorialFunctional K m) (n + 1)).det /
        (hankelMatrix (recipFactorialFunctional K m) n).det := by
  have hprod_n := prod_leadingCoeff_sq_mul_det_hankelMatrix
    (isOrthogonalPrefix_recipFactorialPoly K m n)
  have hprod_succ := prod_leadingCoeff_sq_mul_det_hankelMatrix
    (isOrthogonalPrefix_recipFactorialPoly K m (n + 1))
  have hlc : ∀ k : ℕ, ∏ i : Fin k, (recipFactorialPoly K m i).leadingCoeff = 1 :=
    fun k ↦ Finset.prod_eq_one fun i _ ↦ monic_recipFactorialPoly K m i
  rw [hlc n, one_pow, one_mul] at hprod_n
  rw [hlc (n + 1), one_pow, one_mul, Fin.prod_univ_castSucc] at hprod_succ
  simp only [Fin.val_castSucc, Fin.val_last, ← hprod_n] at hprod_succ
  exact eq_div_of_mul_eq (det_hankelMatrix_recipFactorialFunctional_ne_zero K m n)
    (by linear_combination -hprod_succ)

/-- **Orthogonal Polynomial Family Theorem**: `(recipFactorialPoly K m n)_{n ≥ 0}` is a formal
orthogonal polynomial family for `recipFactorialFunctional K m` for every `m : ℕ`. -/
theorem isOrthogonalFamily_recipFactorialPoly (m : ℕ) :
    IsOrthogonalFamily (recipFactorialFunctional K m) (recipFactorialPoly K m) :=
  ⟨fun i ↦ ⟨natDegree_recipFactorialPoly K m i, recipFactorialPoly_ne_zero K m i⟩,
    fun _ _ hij ↦ recipFactorialFunctional_recipFactorialPoly_mul_eq_zero K m hij, fun i ↦ by
      rw [recipFactorialFunctional_recipFactorialPoly_sq]
      exact div_ne_zero (det_hankelMatrix_recipFactorialFunctional_ne_zero K m (i + 1))
        (det_hankelMatrix_recipFactorialFunctional_ne_zero K m i)⟩

/-- Explicit rational formula for `γ_n(m)` when `1 ≤ n`:
`γ_n(m) = -(n + 1) / (m + 2n + 1) - (-n / (m + 2n - 1))`. -/
theorem recipFactorialGamma_eq (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    recipFactorialGamma K m n = -((n + 1 : ℕ) : K) / ((m + 2 * n + 1 : ℕ) : K) -
      (-(n : K) / ((m + 2 * n - 1 : ℕ) : K)) := by
  rw [recipFactorialGamma_def]
  have h1 := coeff_recipFactorialPoly_pred K m (by omega : 1 ≤ n + 1)
  rw [Nat.add_sub_cancel, show m + 2 * (n + 1) - 1 = m + 2 * n + 1 by omega] at h1
  rw [h1, coeff_recipFactorialPoly_pred K m hn]

/-- At `m = 1`, `γ_n(1) = 0` for all `1 ≤ n` because `λ_n(1) = -1/2` is independent of `n`. -/
@[simp] theorem recipFactorialGamma_one {n : ℕ} (hn : 1 ≤ n) : recipFactorialGamma K 1 n = 0 := by
  rw [recipFactorialGamma_eq K 1 hn, show ((1 + 2 * n + 1 : ℕ) : K) = 2 * ((n : K) + 1) by
      push_cast; ring,
    show ((1 + 2 * n - 1 : ℕ) : K) = 2 * (n : K) by
      rw [show 1 + 2 * n - 1 = 2 * n by omega]; push_cast; ring]
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : K) + 1 ≠ 0 := by exact_mod_cast (by omega : n + 1 ≠ 0)
  have h2 : (2 : K) ≠ 0 := two_ne_zero; push_cast; field_simp [hn0, hn1, h2]; ring

/-- Boundary value `β_1(0) = 1 / 2` (for stiffly accurate `m = 0` orthogonal polynomials where
`M_0(0) = 1`, `M_1(0) = 1`, `M_2(0) = -1/2`). -/
@[simp] theorem recipFactorialBeta_zero_one : recipFactorialBeta K 0 1 = 1 / 2 := by
  rw [recipFactorialBeta_def, Nat.sub_self, det_hankelMatrix_recipFactorialFunctional_zero,
    det_hankelMatrix_recipFactorialFunctional_one, det_hankelMatrix_recipFactorialFunctional_two]
  norm_num [Nat.factorial]

/-- Closed-form rational formula for `β_n(m)` whenever `1 ≤ n` and `2 ≤ m + n`:
`β_n(m) = n * (m + n - 1) / ((m + 2n) * (m + 2n - 1)^2 * (m + 2n - 2))`. -/
theorem recipFactorialBeta_eq (m : ℕ) {n : ℕ} (hn : 1 ≤ n) (hmn : 2 ≤ m + n) :
    recipFactorialBeta K m n = ((n : K) * ((m + n - 1 : ℕ) : K)) /
      (((m + 2 * n : ℕ) : K) * ((m + 2 * n - 1 : ℕ) : K) ^ 2 * ((m + 2 * n - 2 : ℕ) : K)) := by
  rw [recipFactorialBeta_def]; rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [Nat.sub_self, det_hankelMatrix_recipFactorialFunctional_zero,
      det_hankelMatrix_recipFactorialFunctional_one, det_hankelMatrix_recipFactorialFunctional_two]
    simp only [Nat.cast_one, one_mul, Nat.add_sub_cancel, show m + 2 * 1 = m + 2 by omega,
      show m + 2 * 1 - 1 = m + 1 by omega, show m + 2 * 1 - 2 = m by omega]
    have hfm1 := cast_factorial_ne_zero K (m - 1)
    have hm_ne : ((m - 1 + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm1_ne : ((m - 1 + 1 + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm2_ne : ((m - 1 + 2 + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [cast_factorial_succ K (m + 1), cast_factorial_succ K m,
      show m = (m - 1) + 1 by omega, cast_factorial_succ K (m - 1)]
    field_simp [hfm1, hm_ne, hm1_ne, hm2_ne]
  · rw [det_hankelMatrix_recipFactorialFunctional K m (by omega : 1 ≤ n - 1),
      det_hankelMatrix_recipFactorialFunctional K m hn,
      det_hankelMatrix_recipFactorialFunctional K m (by omega : 1 ≤ n + 1)]
    have hsign : (hankelSign (n + 1) : K) * (hankelSign (n - 1) : K) = -1 := by
      have h := hankelSign_add_two_mul (n - 1)
      rw [show n - 1 + 2 = n + 1 by omega] at h; exact_mod_cast h
    have hsign_sq : (hankelSign n : K) ^ 2 = 1 := by exact_mod_cast hankelSign_sq n
    set a : ℕ := n - 1; set b : ℕ := m + n - 2; set c : ℕ := m + 2 * n - 3
    rw [show m + (n - 1) - 1 = b by omega, show m + n - 1 = b + 1 by omega,
      show m + (n + 1) - 1 = b + 2 by omega, show m + 2 * (n - 1) - 1 = c by omega,
      show m + 2 * n - 1 = c + 2 by omega, show m + 2 * (n + 1) - 1 = c + 4 by omega,
      show m + 2 * n - 2 = c + 1 by omega, show m + 2 * n = c + 3 by omega,
      show (superfactorial n : K) = (superfactorial a : K) * (a ! : K) by
        rw [show n = a + 1 by omega, cast_superfactorial_succ K a],
      show (superfactorial (n + 1) : K) = (superfactorial a : K) * (a ! : K) * ((a + 1)! : K) by
        rw [show n + 1 = a + 2 by omega, cast_superfactorial_add_two K a],
      cast_superfactorial_succ K b, cast_superfactorial_add_two K b,
      show (superfactorial (c + 4) : K) =
          (superfactorial (c + 2) : K) * ((c + 2)! : K) * ((c + 3)! : K) by
        rw [show c + 4 = (c + 2) + 2 by omega, cast_superfactorial_add_two K (c + 2),
          show c + 2 + 1 = c + 3 by omega],
      cast_superfactorial_add_two K c,
      show ((a + 1)! : K) = (n : K) * (a ! : K) by
        rw [show n = a + 1 by omega, cast_factorial_succ K a],
      cast_factorial_succ K b, cast_factorial_succ K (c + 2), cast_factorial_succ K (c + 1),
      cast_factorial_succ K c, show ((c + 2 : ℕ) : K) = ((c + 1 + 1 : ℕ) : K) by rfl,
      show ((c + 3 : ℕ) : K) = ((c + 2 + 1 : ℕ) : K) by rfl]
    have hsfa := cast_superfactorial_ne_zero K a; have hsfb := cast_superfactorial_ne_zero K b
    have hsfc := cast_superfactorial_ne_zero K c; have hfa := cast_factorial_ne_zero K a
    have hfb := cast_factorial_ne_zero K b; have hfc := cast_factorial_ne_zero K c
    have hsn_ne : (hankelSign n : K) ≠ 0 := Int.cast_ne_zero.mpr (hankelSign_ne_zero n)
    have hd_1 : ((c + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd_2 : ((c + 1 + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd_3 : ((c + 2 + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hsfa, hsfb, hsfc, hfa, hfb, hfc, hsn_ne, hd_1, hd_2, hd_3]
    rw [hsign_sq]; linear_combination -(n : K) * hsign

/-- At `m = 1`, `β_n(1) = 1 / (4 (4n^2 - 1))` for all `1 ≤ n`. -/
@[simp] theorem recipFactorialBeta_one {n : ℕ} (hn : 1 ≤ n) :
    recipFactorialBeta K 1 n = 1 / (4 * (4 * (n : K) ^ 2 - 1)) := by
  rw [recipFactorialBeta_eq K 1 hn (by omega)]
  have h4 : ((1 + 2 * n - 2 : ℕ) : K) = 2 * (n : K) - 1 := by
    have hcast : ((1 + 2 * n - 2 : ℕ) : K) + 1 = 2 * (n : K) := by
      exact_mod_cast (by omega : 1 + 2 * n - 2 + 1 = 2 * n)
    linear_combination hcast
  rw [Nat.add_sub_cancel_left, show ((1 + 2 * n : ℕ) : K) = 2 * (n : K) + 1 by push_cast; ring,
    show ((1 + 2 * n - 1 : ℕ) : K) = 2 * (n : K) by rw [Nat.add_sub_cancel_left]; push_cast; rfl,
    h4, show 4 * (n : K) ^ 2 - 1 = (2 * (n : K) + 1) * (2 * (n : K) - 1) by ring]
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2_ne : (2 : K) ≠ 0 := two_ne_zero
  have hp_ne : 2 * (n : K) + 1 ≠ 0 := by exact_mod_cast (by omega : 2 * n + 1 ≠ 0)
  have hm_ne : 2 * (n : K) - 1 ≠ 0 := by rw [← h4]; exact Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn0, h2_ne, hp_ne, hm_ne]; ring

/-- **Three-Term Orthogonal Polynomial Recurrence**: for every `m : ℕ` and `1 ≤ n`,
`Q_{n+1}^{(m)}(X) = (X + γ_n(m)) Q_n^{(m)}(X) + β_n(m) Q_{n-1}^{(m)}(X)`. -/
theorem recipFactorialPoly_succ_eq (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    recipFactorialPoly K m (n + 1) =
      (X + C (recipFactorialGamma K m n)) * recipFactorialPoly K m n +
        C (recipFactorialBeta K m n) * recipFactorialPoly K m (n - 1) := by
  let Rpoly : K[X] := recipFactorialPoly K m (n + 1) -
    ((X + C (recipFactorialGamma K m n)) * recipFactorialPoly K m n +
      C (recipFactorialBeta K m n) * recipFactorialPoly K m (n - 1))
  suffices hR0 : Rpoly = 0 by linear_combination hR0
  have hQ_rhs_deg : ((X + C (recipFactorialGamma K m n)) * recipFactorialPoly K m n +
      C (recipFactorialBeta K m n) * recipFactorialPoly K m (n - 1)).natDegree ≤ n + 1 :=
    (natDegree_add_le _ _).trans <| max_le
      (by rw [(monic_X_add_C _).natDegree_mul (monic_recipFactorialPoly K m n), natDegree_X_add_C,
        natDegree_recipFactorialPoly, add_comm])
      ((natDegree_C_mul_le _ _).trans ((natDegree_recipFactorialPoly K m (n - 1)).le.trans
        (by omega)))
  have hcoeff_top : Rpoly.coeff (n + 1) = 0 := by
    have hm1 := monic_recipFactorialPoly K m (n + 1)
    rw [Monic, leadingCoeff, natDegree_recipFactorialPoly] at hm1
    have hm2 := (monic_X_add_C (recipFactorialGamma K m n)).mul (monic_recipFactorialPoly K m n)
    rw [Monic, leadingCoeff, (monic_X_add_C _).natDegree_mul (monic_recipFactorialPoly K m n),
      natDegree_X_add_C, natDegree_recipFactorialPoly, add_comm 1 n] at hm2
    have hc3 : (C (recipFactorialBeta K m n) * recipFactorialPoly K m (n - 1)).coeff (n + 1) = 0 :=
      coeff_eq_zero_of_natDegree_lt
        ((natDegree_C_mul_le _ _).trans_lt (by rw [natDegree_recipFactorialPoly]; omega))
    dsimp [Rpoly]; rw [hm1, hm2, hc3, add_zero, sub_self]
  have hcoeff_sub : Rpoly.coeff n = 0 := by
    dsimp [Rpoly]; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn; rw [add_comm 1 d]
    have hm1 := monic_recipFactorialPoly K m (d + 1)
    rw [Monic, leadingCoeff, natDegree_recipFactorialPoly] at hm1
    have hc3 : (C (recipFactorialBeta K m (d + 1)) * recipFactorialPoly K m d).coeff (d + 1) = 0 :=
      coeff_eq_zero_of_natDegree_lt
        ((natDegree_C_mul_le _ _).trans_lt (by rw [natDegree_recipFactorialPoly]; omega))
    rw [Nat.add_sub_cancel, add_mul, coeff_add, mul_comm X, coeff_mul_X,
      coeff_C_mul, hm1, mul_one, hc3, add_zero, recipFactorialGamma_def, Nat.add_sub_cancel]; ring
  have hdeg_lt_n : Rpoly.degree < (n : WithBot ℕ) := by
    have hdeg_le : Rpoly.natDegree ≤ n + 1 := (natDegree_sub_le _ _).trans
      (max_le (natDegree_recipFactorialPoly K m (n + 1)).le hQ_rhs_deg)
    by_cases hR : Rpoly = 0
    · simp [hR]
    · rw [degree_eq_natDegree hR, Nat.cast_lt]; by_contra hge; push Not at hge
      rcases (by omega : Rpoly.natDegree = n ∨ Rpoly.natDegree = n + 1) with hd | hd
      · exact (leadingCoeff_ne_zero.mpr hR) (by rw [leadingCoeff, hd, hcoeff_sub])
      · exact (leadingCoeff_ne_zero.mpr hR) (by rw [leadingCoeff, hd, hcoeff_top])
  have hfam := isOrthogonalFamily_recipFactorialPoly K m
  refine eq_zero_of_degree_lt_of_forall_mul_eq_zero K hfam (monic_recipFactorialPoly K m) hdeg_lt_n
    fun j hj ↦ ?_
  dsimp [Rpoly]
  rw [sub_mul, add_mul, map_sub, map_add, hfam.apply_mul_eq_zero (by omega : n + 1 ≠ j)]
  rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hj) with hj_lt | rfl
  · have h1 : recipFactorialFunctional K m ((X + C (recipFactorialGamma K m n)) *
        recipFactorialPoly K m n * recipFactorialPoly K m j) = 0 := by
      rw [show (X + C (recipFactorialGamma K m n)) * recipFactorialPoly K m n *
          recipFactorialPoly K m j = recipFactorialPoly K m n *
            ((X + C (recipFactorialGamma K m n)) * recipFactorialPoly K m j) by ring]
      refine hfam.apply_mul_eq_zero_of_degree_lt ((degree_mul_le _ _).trans_lt ?_)
      rw [hfam.degree_eq j, degree_X_add_C]; exact_mod_cast (by omega : 1 + j < n)
    rw [h1, mul_assoc, ← smul_eq_C_mul, map_smul, hfam.apply_mul_eq_zero (by omega : n - 1 ≠ j),
      smul_zero, add_zero, sub_zero]
  · have hdiff_deg : (X * recipFactorialPoly K m (n - 1) -
        recipFactorialPoly K m n).degree < (n : WithBot ℕ) :=
      degree_sub_lt_of_monic_natDegree_eq K (monic_X.mul (monic_recipFactorialPoly K m (n - 1)))
        (by rw [monic_X.natDegree_mul (monic_recipFactorialPoly K m (n - 1)), natDegree_X,
          natDegree_recipFactorialPoly]; omega)
        (monic_recipFactorialPoly K m n) (natDegree_recipFactorialPoly K m n)
    have hX_eval : recipFactorialFunctional K m
        (X * recipFactorialPoly K m n * recipFactorialPoly K m (n - 1)) =
        recipFactorialFunctional K m (recipFactorialPoly K m n ^ 2) := by
      rw [show X * recipFactorialPoly K m n * recipFactorialPoly K m (n - 1) =
          recipFactorialPoly K m n * (recipFactorialPoly K m n +
            (X * recipFactorialPoly K m (n - 1) - recipFactorialPoly K m n)) by ring,
        mul_add, map_add, hfam.apply_mul_eq_zero_of_degree_lt hdiff_deg, add_zero, sq]
    rw [add_mul, add_mul, map_add, mul_assoc (C (recipFactorialGamma K m n)), ← smul_eq_C_mul,
      map_smul, hfam.apply_mul_eq_zero (by omega : n ≠ n - 1), smul_zero, add_zero, hX_eval,
      mul_assoc, ← smul_eq_C_mul, map_smul, smul_eq_mul, ← sq,
      recipFactorialFunctional_recipFactorialPoly_sq,
      recipFactorialFunctional_recipFactorialPoly_sq,
      show n - 1 + 1 = n by omega, recipFactorialBeta_def]
    have hd_n := det_hankelMatrix_recipFactorialFunctional_ne_zero K m n
    have hd_pred := det_hankelMatrix_recipFactorialFunctional_ne_zero K m (n - 1)
    field_simp [hd_n, hd_pred]; ring

end RecipFactorialPoly

/-! ### 4. Exponential-Step (`m = 1`) Specialization `rkMomentFunctional` and `rkOrthogonalPoly` -/

section RKSpecialization

variable (K : Type*) [Field K] [CharZero K]

/-- Unconditional superfactorial Hankel determinant formula for `rkMomentFunctional K` (`m = 1`),
valid for **all** `n : ℕ` (including `n = 0`):
`det H_n(1) = hankelSign n * (superfactorial n)^2 / superfactorial (2 * n)`. -/
theorem det_hankelMatrix_rkMomentFunctional (n : ℕ) :
    (hankelMatrix (rkMomentFunctional K) n).det =
      (hankelSign n : K) * ((superfactorial n : K) ^ 2) / (superfactorial (2 * n) : K) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [rkMomentFunctional_def]
  · rw [rkMomentFunctional_def,
      det_hankelMatrix_recipFactorialFunctional K 1 (Nat.one_le_iff_ne_zero.mpr hn0),
      Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, sq]

/-- `rkMomentFunctional K` is quasi-definite. -/
theorem isQuasiDefinite_rkMomentFunctional : IsQuasiDefinite (rkMomentFunctional K) :=
  isQuasiDefinite_recipFactorialFunctional K 1

@[simp, grind =] theorem natDegree_rkOrthogonalPoly (n : ℕ) :
    (rkOrthogonalPoly K n).natDegree = n := natDegree_recipFactorialPoly K 1 n

/-- Every `rkOrthogonalPoly K n` is monic. -/
theorem monic_rkOrthogonalPoly (n : ℕ) : (rkOrthogonalPoly K n).Monic :=
  monic_recipFactorialPoly K 1 n

/-- Every `rkOrthogonalPoly K n` is nonzero. -/
theorem rkOrthogonalPoly_ne_zero (n : ℕ) : rkOrthogonalPoly K n ≠ 0 :=
  recipFactorialPoly_ne_zero K 1 n

/-- `(rkOrthogonalPoly K n)_{n ≥ 0}` is a formal orthogonal polynomial family for
`rkMomentFunctional K`. -/
theorem isOrthogonalFamily_rkOrthogonalPoly :
    IsOrthogonalFamily (rkMomentFunctional K) (rkOrthogonalPoly K) :=
  isOrthogonalFamily_recipFactorialPoly K 1

/-- First exponential-step orthogonal polynomial: `Q_1(X) = X - 1/2`. -/
theorem rkOrthogonalPoly_one : rkOrthogonalPoly K 1 = X - C (1 / 2) := by
  simpa [rkOrthogonalPoly_def] using recipFactorialPoly_one K 1

/-- **Two-Term `X`-Recurrence**: for every `1 ≤ n`,
`Q_{n+1}(X) = X Q_n(X) + (1 / (4 (4n^2 - 1))) Q_{n-1}(X)`. -/
theorem rkOrthogonalPoly_succ_eq {n : ℕ} (hn : 1 ≤ n) :
    rkOrthogonalPoly K (n + 1) =
      X * rkOrthogonalPoly K n + C (1 / (4 * (4 * (n : K) ^ 2 - 1))) * rkOrthogonalPoly K (n - 1) :=
  by
  rw [rkOrthogonalPoly_def, rkOrthogonalPoly_def, rkOrthogonalPoly_def,
    recipFactorialPoly_succ_eq K 1 hn, recipFactorialGamma_one K hn, C_0, add_zero,
    recipFactorialBeta_one K hn]

/-- Second exponential-step orthogonal polynomial: `Q_2(X) = X^2 - (1/2) X + 1/12`. -/
theorem rkOrthogonalPoly_two : rkOrthogonalPoly K 2 = X ^ 2 - C (1 / 2) * X + C (1 / 12) := by
  rw [show (2 : ℕ) = 1 + 1 by rfl, rkOrthogonalPoly_succ_eq K le_rfl, Nat.sub_self,
    rkOrthogonalPoly_one, rkOrthogonalPoly_zero]
  norm_num [mul_sub, ← C_mul, ← C_add, ← C_sub]; ring

/-- Third exponential-step orthogonal polynomial:
`Q_3(X) = X^3 - (1/2) X^2 + (1/10) X - 1/120`. -/
theorem rkOrthogonalPoly_three :
    rkOrthogonalPoly K 3 = X ^ 3 - C (1 / 2) * X ^ 2 + C (1 / 10) * X - C (1 / 120) := by
  rw [show (3 : ℕ) = 2 + 1 by rfl, rkOrthogonalPoly_succ_eq K (by decide : 1 ≤ 2),
    show 2 - 1 = 1 by rfl, rkOrthogonalPoly_two, rkOrthogonalPoly_one,
    show (1 / (4 * (4 * ((2 : ℕ) : K) ^ 2 - 1)) : K) = 1 / 60 by norm_num]
  calc
    X * (X ^ 2 - C (1 / 2 : K) * X + C (1 / 12)) + C (1 / 60) * (X - C (1 / 2))
      = X ^ 3 - C (1 / 2 : K) * X ^ 2 + (C (1 / 12) + C (1 / 60)) * X -
          C (1 / 60) * C (1 / 2) := by ring
    _ = X ^ 3 - C (1 / 2 : K) * X ^ 2 + C (1 / 10) * X - C (1 / 120) := by
      rw [← C_add, show (1 / 12 : K) + 1 / 60 = 1 / 10 by norm_num,
        ← C_mul, show (1 / 60 : K) * (1 / 2) = 1 / 120 by norm_num]

/-- **Kronecker-Delta Orthogonality and Squared-Norm Identity**:
`L(Q_i Q_j) = if i = j then det H_{i+1}(1) / det H_i(1) else 0` for all `i, j : ℕ`. -/
theorem rkMomentFunctional_rkOrthogonalPoly_mul (i j : ℕ) :
    rkMomentFunctional K (rkOrthogonalPoly K i * rkOrthogonalPoly K j) =
      if i = j then (hankelMatrix (rkMomentFunctional K) (i + 1)).det /
        (hankelMatrix (rkMomentFunctional K) i).det else 0 := by
  split_ifs with hij
  · subst hij
    rw [← sq, rkMomentFunctional_def, rkOrthogonalPoly_def,
      recipFactorialFunctional_recipFactorialPoly_sq]
  · exact (isOrthogonalFamily_rkOrthogonalPoly K).apply_mul_eq_zero hij

/-- First squared norm `ζ_1 = L(Q_1^2) = -1 / 12`. -/
theorem rkMomentFunctional_rkOrthogonalPoly_one_sq :
    rkMomentFunctional K (rkOrthogonalPoly K 1 ^ 2) = -(1 / 12 : K) := by
  rw [sq, rkMomentFunctional_rkOrthogonalPoly_mul, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    rkMomentFunctional_def, det_hankelMatrix_recipFactorialFunctional_two,
    det_hankelMatrix_recipFactorialFunctional_one]; norm_num [Nat.factorial]

/-- For every `j : ℕ`, `L(Q_j) = if j = 0 then 1 else 0`. -/
theorem rkMomentFunctional_rkOrthogonalPoly (j : ℕ) :
    rkMomentFunctional K (rkOrthogonalPoly K j) = if j = 0 then 1 else 0 := by
  have h := rkMomentFunctional_rkOrthogonalPoly_mul K j 0
  rw [rkOrthogonalPoly_zero, mul_one] at h; rw [h]
  split_ifs with hj
  · subst hj; rw [rkMomentFunctional_def, det_hankelMatrix_recipFactorialFunctional_one,
      det_hankelMatrix_recipFactorialFunctional_zero]; simp
  · rfl

/-- **Unique Monic Basis Expansion**: every monic polynomial `Q : K[X]` of `natDegree = d` has a
unique expansion `Q = Q_d + ∑ j : Fin d, C (α j) * Q_j`. -/
theorem existsUnique_monic_eq_rkOrthogonalPoly_add_sum {d : ℕ} {Q : K[X]} (hQ_monic : Q.Monic)
    (hQ_deg : Q.natDegree = d) :
    ∃! α : Fin d → K, Q = rkOrthogonalPoly K d + ∑ j : Fin d, C (α j) * rkOrthogonalPoly K j := by
  have hfam := isOrthogonalFamily_rkOrthogonalPoly K
  let α : Fin d → K := fun j ↦
    (rkMomentFunctional K (Q * rkOrthogonalPoly K j)) /
      (rkMomentFunctional K (rkOrthogonalPoly K j ^ 2))
  have hsum_eval : ∀ (β : Fin d → K) (i : Fin d),
      rkMomentFunctional K ((∑ j : Fin d, C (β j) * rkOrthogonalPoly K j) * rkOrthogonalPoly K i) =
        β i * rkMomentFunctional K (rkOrthogonalPoly K i ^ 2) := fun β i ↦ by
    rw [Finset.sum_mul, map_sum, Finset.sum_eq_single i
      (fun j _ hji ↦ by
        rw [mul_assoc, ← smul_eq_C_mul, map_smul,
          hfam.apply_mul_eq_zero (Fin.val_ne_of_ne hji), smul_zero])
      (fun hi ↦ absurd (Finset.mem_univ i) hi),
      mul_assoc, ← smul_eq_C_mul, map_smul, smul_eq_mul, ← sq]
  have hQeq : Q = rkOrthogonalPoly K d + ∑ j : Fin d, C (α j) * rkOrthogonalPoly K j := by
    let R := (Q - rkOrthogonalPoly K d) - ∑ j : Fin d, C (α j) * rkOrthogonalPoly K j
    suffices hR0 : R = 0 by linear_combination hR0
    have hsum_deg : (∑ j : Fin d, C (α j) * rkOrthogonalPoly K j).degree < (d : WithBot ℕ) :=
      (degree_sum_le _ _).trans_lt <| (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr fun j _ ↦
        (degree_mul_le _ _).trans_lt <| (add_le_add_left degree_C_le _).trans_lt
          (by rw [zero_add, hfam.degree_eq j]; exact Nat.cast_lt.mpr j.isLt)
    have hR_deg : R.degree < (d : WithBot ℕ) := (degree_sub_le _ _).trans_lt <| max_lt
      (degree_sub_lt_of_monic_natDegree_eq K hQ_monic hQ_deg
        (monic_rkOrthogonalPoly K d) (natDegree_rkOrthogonalPoly K d)) hsum_deg
    refine eq_zero_of_degree_lt_of_forall_mul_eq_zero K hfam (monic_rkOrthogonalPoly K) hR_deg
      fun i hi ↦ ?_
    let i' : Fin d := ⟨i, hi⟩
    change rkMomentFunctional K (R * rkOrthogonalPoly K i') = 0; dsimp [R]
    rw [sub_mul, sub_mul, map_sub, map_sub, hfam.apply_mul_eq_zero (by omega : d ≠ (i' : ℕ)),
      sub_zero, hsum_eval α i', div_mul_cancel₀ _ (hfam.apply_sq_ne_zero i'), sub_self]
  refine ⟨α, hQeq, ?_⟩
  intro α' hα'; ext i
  have happ := congrArg (fun p ↦ rkMomentFunctional K (p * rkOrthogonalPoly K i)) hα'
  rw [add_mul, map_add, hfam.apply_mul_eq_zero (by omega : d ≠ (i : ℕ)), zero_add,
    hsum_eval α' i] at happ
  exact (eq_div_iff (hfam.apply_sq_ne_zero i)).mpr happ.symm

end RKSpecialization

section OrderedIndefiniteWitnesses

/-- Indefiniteness witness over any strict ordered characteristic-zero field (such as `ℚ` or `ℝ`):
although `rkMomentFunctional K` is quasi-definite with `L(Q_0^2) = 1 > 0`, its first squared norm
is strictly negative (`L(Q_1^2) = -1/12 < 0`), so `L` cannot be represented by a positive
measure. -/
theorem rkMomentFunctional_rkOrthogonalPoly_one_sq_lt_zero (K : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] :
    rkMomentFunctional K (rkOrthogonalPoly K 1 ^ 2) < 0 := by
  rw [rkMomentFunctional_rkOrthogonalPoly_one_sq]; norm_num

/-- Non-real-root witness over `ℝ`: `Q_2(x) = (x - 1/4)^2 + 1/48 > 0` for every `x : ℝ`, so `Q_2`
has no real roots despite being a formal orthogonal polynomial of a quasi-definite moment
functional. -/
theorem eval_rkOrthogonalPoly_two_pos (x : ℝ) :
    0 < (rkOrthogonalPoly ℝ 2).eval x := by
  rw [rkOrthogonalPoly_two]
  simp only [eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_C]
  have hsq : 0 ≤ (x - 1 / 4) ^ 2 := sq_nonneg (x - 1 / 4)
  linarith

end OrderedIndefiniteWitnesses

end PaperLib.Polynomial

end
