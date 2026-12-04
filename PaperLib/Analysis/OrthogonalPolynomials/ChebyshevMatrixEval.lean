module

public import PaperLib.Analysis.OrthogonalPolynomials.SignedChebyshev
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Matrix Evaluation and Halve-and-Square Recurrence for Signed Chebyshev Polynomials

Develops the `2 × 2` companion-matrix formulation and constructive halve-and-square evaluation
for the parity-signed Chebyshev polynomials `T_n^l` and `U_n^l` over an arbitrary commutative
ring `R`:

1. **Companion and step matrices**: `signedChebyshevVecMat` (`\Xi_n^l`) and
   `signedChebyshevStepMat` (`M_l`), together with entry formulas and initial values at `n = 0, 1`.
2. **Matrix power, determinant, and trace identities**: `\Xi_{n+1}^l = M_l \Xi_n^l`,
   `\Xi_n^l = M_l^n \Xi_0^l`, `\det(M_l) = (-1)^l`, `\det(M_l^m) = (-1)^{m l}`, and
   `\mathrm{Tr}(M_l^m) = 2 T_m^l(x)`.
3. **Halve-and-square identities and constructive evaluator**: `halve_and_square_even`
   (`\Xi_{2m}^l = 2 T_m^l(x) \Xi_m^l - (-1)^{m l} \Xi_0^l`), `halve_and_square_odd`
   (`\Xi_{2m+1}^l = 2 T_m^l(x) \Xi_{m+1}^l - (-1)^{m l} \Xi_1^l`), and the constructive
   `O(\log n)` recursive evaluator `signedChebyshevPairFast` with `signedChebyshevPairFast_eq`.

## Main declarations

* `Polynomial.Chebyshev.signedChebyshevVecMat`, `Polynomial.Chebyshev.signedChebyshevVecMat_def`
* `Polynomial.Chebyshev.signedChebyshevStepMat`, `Polynomial.Chebyshev.signedChebyshevStepMat_def`
* `Polynomial.Chebyshev.signedChebyshevVecMat_succ`,
  `Polynomial.Chebyshev.signedChebyshevVecMat_eq_pow_mul`
* `Polynomial.Chebyshev.det_signedChebyshevStepMat`,
  `Polynomial.Chebyshev.det_signedChebyshevStepMat_pow`,
  `Polynomial.Chebyshev.trace_signedChebyshevStepMat_pow`
* `Polynomial.Chebyshev.halve_and_square_even`, `Polynomial.Chebyshev.halve_and_square_odd`
* `Polynomial.Chebyshev.signedChebyshevPairFast`, `Polynomial.Chebyshev.signedChebyshevPairFast_eq`,
  `Polynomial.Chebyshev.signedChebyshevPairFast_witness`
-/

public section

namespace Polynomial.Chebyshev

open Matrix Polynomial

section MatrixEvaluation

variable (R : Type*) [CommRing R]

/-- Companion matrix
`\Xi_n^l(x) = \begin{pmatrix} T_{n+1}^l(x) & U_{n+1}^l(x) \\ T_n^l(x) & U_n^l(x) \end{pmatrix}`
of the parity-signed Chebyshev polynomials of the first and second kinds. -/
@[expose] noncomputable def signedChebyshevVecMat (l : ℕ) (x : R) (n : ℕ) :
    Matrix (Fin 2) (Fin 2) R :=
  !![(signedT R l (n + 1)).eval x, (signedU R l (n + 1)).eval x;
     (signedT R l n).eval x, (signedU R l n).eval x]

/-- Definitional unfolding of `signedChebyshevVecMat`. -/
theorem signedChebyshevVecMat_def (l : ℕ) (x : R) (n : ℕ) :
    signedChebyshevVecMat R l x n =
      !![(signedT R l (n + 1)).eval x, (signedU R l (n + 1)).eval x;
         (signedT R l n).eval x, (signedU R l n).eval x] := rfl

/-- Step matrix `M_l(x) = \begin{pmatrix} 2x & -(-1)^l \\ 1 & 0 \end{pmatrix}` advancing
`\Xi_n^l(x)` to `\Xi_{n+1}^l(x)`. -/
@[expose] def signedChebyshevStepMat (l : ℕ) (x : R) : Matrix (Fin 2) (Fin 2) R :=
  !![2 * x, -((-1 : R) ^ l); 1, 0]

/-- Definitional unfolding of `signedChebyshevStepMat`. -/
theorem signedChebyshevStepMat_def (l : ℕ) (x : R) :
    signedChebyshevStepMat R l x = !![2 * x, -((-1 : R) ^ l); 1, 0] := rfl

@[simp] theorem signedChebyshevVecMat_zero_zero (l : ℕ) (x : R) (n : ℕ) :
    signedChebyshevVecMat R l x n 0 0 = (signedT R l (n + 1)).eval x := rfl

@[simp] theorem signedChebyshevVecMat_zero_one (l : ℕ) (x : R) (n : ℕ) :
    signedChebyshevVecMat R l x n 0 1 = (signedU R l (n + 1)).eval x := rfl

@[simp] theorem signedChebyshevVecMat_one_zero (l : ℕ) (x : R) (n : ℕ) :
    signedChebyshevVecMat R l x n 1 0 = (signedT R l n).eval x := rfl

@[simp] theorem signedChebyshevVecMat_one_one (l : ℕ) (x : R) (n : ℕ) :
    signedChebyshevVecMat R l x n 1 1 = (signedU R l n).eval x := rfl

/-- Initial value `\Xi_0^l(x) = \begin{pmatrix} x & 2x \\ 1 & 1 \end{pmatrix}`. -/
theorem signedChebyshevVecMat_zero (l : ℕ) (x : R) :
    signedChebyshevVecMat R l x 0 = !![x, 2 * x; 1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Value `\Xi_1^l(x)` at index `n = 1`. -/
theorem signedChebyshevVecMat_one (l : ℕ) (x : R) :
    signedChebyshevVecMat R l x 1 =
      !![2 * x ^ 2 - (-1 : R) ^ l, 4 * x ^ 2 - (-1 : R) ^ l; x, 2 * x] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [signedT_two, signedU_two]

/-- One-step matrix recurrence `\Xi_{n+1}^l(x) = M_l(x) \Xi_n^l(x)`. -/
theorem signedChebyshevVecMat_succ (l : ℕ) (x : R) (n : ℕ) :
    signedChebyshevVecMat R l x (n + 1) =
      signedChebyshevStepMat R l x * signedChebyshevVecMat R l x n := by
  have hT := congr_arg (Polynomial.eval x) (signedT_add_two R l n)
  have hU := congr_arg (Polynomial.eval x) (signedU_add_two R l n)
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg,
    Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_X] at hT hU
  have hc2 : (n : ℤ) + 1 + 1 = (n : ℤ) + 2 := by ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [signedChebyshevVecMat, signedChebyshevStepMat, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.cons_val_one, Fin.zero_eta, Fin.isValue, Fin.mk_one,
      Nat.cast_add, Nat.cast_one]
  · rw [hc2, hT]; ring
  · rw [hc2, hU]; ring
  · ring
  · ring

/-- Binary powering formula `\Xi_n^l(x) = M_l(x)^n \Xi_0^l(x)`. -/
theorem signedChebyshevVecMat_eq_pow_mul (l : ℕ) (x : R) (n : ℕ) :
    signedChebyshevVecMat R l x n =
      (signedChebyshevStepMat R l x) ^ n * signedChebyshevVecMat R l x 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [signedChebyshevVecMat_succ, ih, pow_succ', Matrix.mul_assoc]

@[simp] theorem det_signedChebyshevStepMat (l : ℕ) (x : R) :
    (signedChebyshevStepMat R l x).det = (-1 : R) ^ l := by
  simp [signedChebyshevStepMat, Matrix.det_fin_two]

/-- Determinant of `M_l(x)^m`: `\det(M_l(x)^m) = (-1)^{m l}`. -/
theorem det_signedChebyshevStepMat_pow (l : ℕ) (x : R) (m : ℕ) :
    ((signedChebyshevStepMat R l x) ^ m).det = (-1 : R) ^ (m * l) := by
  rw [Matrix.det_pow, det_signedChebyshevStepMat, ← pow_mul, mul_comm]

/-- Trace of `M_l(x)^m`: `\mathrm{Tr}(M_l(x)^m) = 2 T_m^l(x)`. -/
theorem trace_signedChebyshevStepMat_pow (l : ℕ) (x : R) (m : ℕ) :
    ((signedChebyshevStepMat R l x) ^ m).trace = 2 * (signedT R l m).eval x := by
  induction m using Nat.twoStepInduction with
  | zero =>
    simp [Matrix.trace]
  | one =>
    simp [signedChebyshevStepMat, Matrix.trace, Fin.sum_univ_two, signedT_one]
  | more m ih1 ih2 =>
    have hch := matrix_fin_two_cayley_hamilton (signedChebyshevStepMat R l x)
    have htr : (signedChebyshevStepMat R l x).trace = 2 * x := by
      simp [signedChebyshevStepMat, Matrix.trace, Fin.sum_univ_two]
    rw [htr, det_signedChebyshevStepMat] at hch
    have hpow : (signedChebyshevStepMat R l x) ^ (m + 2) =
        (signedChebyshevStepMat R l x) ^ m * (signedChebyshevStepMat R l x) ^ 2 := by
      rw [← pow_add]
    have hsq : (signedChebyshevStepMat R l x) ^ 2 =
        (2 * x) • signedChebyshevStepMat R l x -
          (-1 : R) ^ l • (1 : Matrix (Fin 2) (Fin 2) R) :=
      eq_of_sub_eq_zero (by rw [← hch]; abel)
    rw [hpow, hsq, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
      ← pow_succ, ih1, ih2]
    have hT := congr_arg (Polynomial.eval x) (signedT_add_two R l m)
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg,
      Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_X] at hT
    have hc : (m : ℤ) + 2 = ((m + 2 : ℕ) : ℤ) := by push_cast; ring
    have hc1 : (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hc, hc1] at hT
    rw [hT]
    ring

/-- Halve-and-square formula for even index `n = 2m`:
`\Xi_{2m}^l(x) = 2 T_m^l(x) \Xi_m^l(x) - (-1)^{m l} \Xi_0^l(x)`. -/
theorem halve_and_square_even (l : ℕ) (x : R) (m : ℕ) :
    signedChebyshevVecMat R l x (2 * m) =
      (2 * (signedT R l m).eval x) • signedChebyshevVecMat R l x m -
        (-1 : R) ^ (m * l) • signedChebyshevVecMat R l x 0 := by
  have hch := matrix_fin_two_cayley_hamilton ((signedChebyshevStepMat R l x) ^ m)
  rw [trace_signedChebyshevStepMat_pow, det_signedChebyshevStepMat_pow] at hch
  have hsq : (signedChebyshevStepMat R l x) ^ (2 * m) =
      ((signedChebyshevStepMat R l x) ^ m) ^ 2 := by
    rw [mul_comm, pow_mul]
  rw [signedChebyshevVecMat_eq_pow_mul R l x (2 * m),
    signedChebyshevVecMat_eq_pow_mul R l x m, hsq]
  have hch' : ((signedChebyshevStepMat R l x) ^ m) ^ 2 =
      (2 * (signedT R l m).eval x) • (signedChebyshevStepMat R l x) ^ m -
        (-1 : R) ^ (m * l) • (1 : Matrix (Fin 2) (Fin 2) R) :=
    eq_of_sub_eq_zero (by rw [← hch]; abel)
  rw [hch', Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]

/-- Halve-and-square formula for odd index `n = 2m + 1`:
`\Xi_{2m+1}^l(x) = 2 T_m^l(x) \Xi_{m+1}^l(x) - (-1)^{m l} \Xi_1^l(x)`. -/
theorem halve_and_square_odd (l : ℕ) (x : R) (m : ℕ) :
    signedChebyshevVecMat R l x (2 * m + 1) =
      (2 * (signedT R l m).eval x) • signedChebyshevVecMat R l x (m + 1) -
        (-1 : R) ^ (m * l) • signedChebyshevVecMat R l x 1 := by
  rw [signedChebyshevVecMat_succ, signedChebyshevVecMat_succ, signedChebyshevVecMat_succ,
    halve_and_square_even, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul]

/-- Constructive recursive halve-and-square evaluation of the signed Chebyshev companion matrix
`\Xi_n^l(x)` over an arbitrary commutative ring `R`, using `O(\log n)` ring operations. -/
@[expose] def signedChebyshevPairFast (l : ℕ) (x : R) : ℕ → Matrix (Fin 2) (Fin 2) R
  | 0 => !![x, 2 * x; 1, 1]
  | 1 => !![2 * x ^ 2 - (-1 : R) ^ l, 4 * x ^ 2 - (-1 : R) ^ l; x, 2 * x]
  | n + 2 =>
    let k := n + 2
    let m := k / 2
    let xm := signedChebyshevPairFast l x m
    if k % 2 = 0 then
      (2 * xm 1 0) • xm - (-1 : R) ^ (m * l) • signedChebyshevPairFast l x 0
    else
      let xm1 := signedChebyshevPairFast l x (m + 1)
      (2 * xm 1 0) • xm1 - (-1 : R) ^ (m * l) • signedChebyshevPairFast l x 1
termination_by n => n
decreasing_by all_goals omega

/-- Correctness of the constructive halve-and-square evaluator:
`signedChebyshevPairFast R l x n = \Xi_n^l(x)` for every `n : ℕ`. -/
theorem signedChebyshevPairFast_eq (l : ℕ) (x : R) (n : ℕ) :
    signedChebyshevPairFast R l x n = signedChebyshevVecMat R l x n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      simp only [signedChebyshevPairFast, signedChebyshevVecMat_zero]
    | 1 =>
      simp only [signedChebyshevPairFast, signedChebyshevVecMat_one]
    | k + 2 =>
      have hm_lt : (k + 2) / 2 < k + 2 := Nat.div_lt_self (by omega) (by decide)
      have ihm := ih ((k + 2) / 2) hm_lt
      conv_lhs => rw [signedChebyshevPairFast]
      dsimp only
      split_ifs with heven
      · have ih0 := ih 0 (by omega)
        have hk_eq : k + 2 = 2 * ((k + 2) / 2) := by omega
        rw [ih0, ihm, signedChebyshevVecMat_one_zero]
        conv_rhs => rw [hk_eq]
        exact (halve_and_square_even R l x ((k + 2) / 2)).symm
      · have hm1_lt : (k + 2) / 2 + 1 < k + 2 := by omega
        have ihm1 := ih ((k + 2) / 2 + 1) hm1_lt
        have ih1 := ih 1 (by omega)
        have hk_eq : k + 2 = 2 * ((k + 2) / 2) + 1 := by omega
        rw [ih1, ihm1, ihm, signedChebyshevVecMat_one_zero]
        conv_rhs => rw [hk_eq]
        exact (halve_and_square_odd R l x ((k + 2) / 2)).symm

/-- Concrete evaluation witness over `ℤ` verifying `signedChebyshevPairFast` at `l = 1`,
`x = 3`, and `n = 4`. -/
theorem signedChebyshevPairFast_witness :
    signedChebyshevPairFast ℤ 1 3 4 = !![4443, 8658; 721, 1405] := by
  rw [signedChebyshevPairFast_eq]
  have h1 : signedChebyshevVecMat ℤ 1 (3 : ℤ) 1 = !![19, 37; 3, 6] := by
    rw [signedChebyshevVecMat_one]; norm_num
  have h2 := halve_and_square_even ℤ 1 (3 : ℤ) 1
  rw [show 2 * 1 = 2 from rfl, signedChebyshevVecMat_zero, h1, Nat.cast_one, signedT_one] at h2
  have h2' : signedChebyshevVecMat ℤ 1 (3 : ℤ) 2 = !![117, 228; 19, 37] := by
    rw [h2]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have h4 := halve_and_square_even ℤ 1 (3 : ℤ) 2
  rw [show 2 * 2 = 4 from rfl, signedChebyshevVecMat_zero, h2', Nat.cast_ofNat,
    signedT_two] at h4
  rw [h4]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

end MatrixEvaluation

end Polynomial.Chebyshev
