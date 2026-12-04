module

public import PaperLib.Analysis.OrthogonalPolynomials.WFunction
public import PaperLib.NumericalAnalysis.LinearAlgebra.SemiseparableExt

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Ultraspherical W-Functions and Semiseparable Differentiation Matrices

Develops the Gegenbauer differential-shift and two-step derivative telescoping identities, the
positive generator sequences `Polynomial.ultrasphericalWFactorA` and
`Polynomial.ultrasphericalWFactorB`, and the exact parity-alternating rank-`2` off-diagonal
semiseparable structure of ultraspherical W-function differentiation matrices on `[-1, 1]` and
`[0, 1]` under standard Lean axioms.

1. **Generator sequences, Gamma identities, and multiplicative recurrences**:
   - `Polynomial.ultrasphericalWFactorA` and `Polynomial.ultrasphericalWFactorB` with strict
     positivity for `0 < α`, initial values (`ultrasphericalWFactorA_zero`,
     `ultrasphericalWFactorB_zero`, and `ultrasphericalWFactorB_zero_eq_gamma_add_two` for
     `-1 / 2 < α`), one-step multiplicative recurrences, and factorial closed forms whenever
     `2 * α` is a natural number (including `α = 2`).
2. **Gegenbauer differential-shift and two-step derivative telescoping**:
   - `Polynomial.X_mul_derivative_gegenbauerPoly_sub_derivative` and
     `Polynomial.derivative_gegenbauerPoly_add_two_sub` over any characteristic-zero field `K`.
3. **Exact differentiation inner products and sharp rank-`2` semiseparability**:
   - Exact parity-alternating closed forms `Polynomial.integral_deriv_jacobiWFunction_self_mul` on
     `[-1, 1]` and `Polynomial.integral_deriv_shiftedJacobiWFunction_self_mul` on `[0, 1]` for all
     `0 < α`.
   - Matrix identifications with `Matrix.paritySkewSemiseparable` (and its scalar multiple by `2`),
     skew-symmetry `Dᵀ = -D`, off-diagonal semiseparable rank `2`, and failure of rank `1` for
     `4 ≤ N`.

## Main declarations

* `Polynomial.ultrasphericalWFactorA`, `Polynomial.ultrasphericalWFactorA_def`,
  `Polynomial.ultrasphericalWFactorA_apply`, `Polynomial.ultrasphericalWFactorA_pos`,
  `Polynomial.ultrasphericalWFactorA_zero`, `Polynomial.ultrasphericalWFactorA_succ`,
  `Polynomial.ultrasphericalWFactorA_eq_factorial`, `Polynomial.ultrasphericalWFactorA_two`.
* `Polynomial.ultrasphericalWFactorB`, `Polynomial.ultrasphericalWFactorB_def`,
  `Polynomial.ultrasphericalWFactorB_apply`, `Polynomial.ultrasphericalWFactorB_pos`,
  `Polynomial.ultrasphericalWFactorB_zero`,
  `Polynomial.ultrasphericalWFactorB_zero_eq_gamma_add_two`,
  `Polynomial.ultrasphericalWFactorB_succ`, `Polynomial.ultrasphericalWFactorB_eq_factorial`,
  `Polynomial.ultrasphericalWFactorB_two`.
* `Polynomial.X_mul_derivative_gegenbauerPoly_sub_derivative`,
  `Polynomial.derivative_gegenbauerPoly_add_two_sub`.
* `Polynomial.integral_deriv_jacobiWFunction_self_mul`,
  `Polynomial.integral_deriv_shiftedJacobiWFunction_self_mul`,
  `Polynomial.derivMatrix_jacobiWFunction_self_eq`,
  `Polynomial.derivMatrix_shiftedJacobiWFunction_self_eq`,
  `Polynomial.transpose_derivMatrix_jacobiWFunction_self`,
  `Polynomial.transpose_derivMatrix_shiftedJacobiWFunction_self`,
  `Polynomial.isOffDiagSemiseparable_two_derivMatrix_jacobiWFunction`,
  `Polynomial.not_isOffDiagSemiseparable_one_derivMatrix_jacobiWFunction`,
  `Polynomial.isOffDiagSemiseparable_two_derivMatrix_shiftedJacobiWFunction`,
  `Polynomial.not_isOffDiagSemiseparable_one_derivMatrix_shiftedJacobiWFunction`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Matrix

namespace Polynomial

/-! ### 1. Semiseparable generator sequences for ultraspherical W-functions -/

section UltrasphericalGenerators

/-- Left semiseparable generator sequence
`a_m(α) = √(m! * (2m + 2α + 1) / (2 * Γ(m + 1 + 2α)))` for ultraspherical W-function
differentiation matrices. -/
def ultrasphericalWFactorA (α : ℝ) (m : ℕ) : ℝ :=
  Real.sqrt ((m.factorial : ℝ) * (2 * (m : ℝ) + 2 * α + 1) /
    (2 * Real.Gamma ((m : ℝ) + 1 + 2 * α)))

/-- Unapplied definitional expansion of `Polynomial.ultrasphericalWFactorA`. -/
theorem ultrasphericalWFactorA_def (α : ℝ) :
    ultrasphericalWFactorA α = fun m : ℕ ↦
      Real.sqrt ((m.factorial : ℝ) * (2 * (m : ℝ) + 2 * α + 1) /
        (2 * Real.Gamma ((m : ℝ) + 1 + 2 * α))) := by
  rfl

/-- Pointwise evaluation of `Polynomial.ultrasphericalWFactorA`. -/
theorem ultrasphericalWFactorA_apply (α : ℝ) (m : ℕ) :
    ultrasphericalWFactorA α m =
      Real.sqrt ((m.factorial : ℝ) * (2 * (m : ℝ) + 2 * α + 1) /
        (2 * Real.Gamma ((m : ℝ) + 1 + 2 * α))) := by
  rfl

/-- Strict positivity of `ultrasphericalWFactorA α m` for `0 < α`. -/
theorem ultrasphericalWFactorA_pos {α : ℝ} (hα : 0 < α) (m : ℕ) :
    0 < ultrasphericalWFactorA α m := by
  rw [ultrasphericalWFactorA_apply]
  exact Real.sqrt_pos.mpr (div_pos (mul_pos (Nat.cast_pos.mpr m.factorial_pos) (by positivity))
    (mul_pos two_pos (Real.Gamma_pos_of_pos (by positivity))))

/-- Initial value `ultrasphericalWFactorA α 0`. -/
theorem ultrasphericalWFactorA_zero (α : ℝ) :
    ultrasphericalWFactorA α 0 = Real.sqrt ((2 * α + 1) / (2 * Real.Gamma (1 + 2 * α))) := by
  simp [ultrasphericalWFactorA_apply]

/-- Multiplicative one-step recurrence for `ultrasphericalWFactorA α (m + 1)` (`0 < α`). -/
theorem ultrasphericalWFactorA_succ {α : ℝ} (hα : 0 < α) (m : ℕ) :
    ultrasphericalWFactorA α (m + 1) =
      ultrasphericalWFactorA α m *
        Real.sqrt ((((m + 1 : ℕ) : ℝ) * (2 * ((m + 1 : ℕ) : ℝ) + 2 * α + 1)) /
          ((((m + 1 : ℕ) : ℝ) + 2 * α) * (2 * ((m + 1 : ℕ) : ℝ) + 2 * α - 1))) := by
  rw [ultrasphericalWFactorA_apply, ultrasphericalWFactorA_apply]
  have hgpos : 0 < Real.Gamma ((m : ℝ) + 1 + 2 * α) := Real.Gamma_pos_of_pos (by positivity)
  rw [← Real.sqrt_mul (by positivity)]
  congr 1
  have hgam : Real.Gamma (((m + 1 : ℕ) : ℝ) + 1 + 2 * α) =
      ((m : ℝ) + 1 + 2 * α) * Real.Gamma ((m : ℝ) + 1 + 2 * α) := by
    rw [show ((m + 1 : ℕ) : ℝ) + 1 + 2 * α = ((m : ℝ) + 1 + 2 * α) + 1 by push_cast; ring,
      Real.Gamma_add_one (by positivity)]
  rw [hgam, Nat.factorial_succ, Nat.cast_mul,
    show 2 * ((m + 1 : ℕ) : ℝ) + 2 * α - 1 = 2 * (m : ℝ) + 2 * α + 1 by push_cast; ring,
    show ((m + 1 : ℕ) : ℝ) + 2 * α = (m : ℝ) + 1 + 2 * α by push_cast; ring]
  field_simp [hgpos.ne', (show (0 : ℝ) < (m : ℝ) + 1 + 2 * α by positivity).ne',
    (show (0 : ℝ) < 2 * (m : ℝ) + 2 * α + 1 by positivity).ne']

/-- Closed factorial form of `ultrasphericalWFactorA α m` whenever `2 * α = k` for `k : ℕ`. -/
theorem ultrasphericalWFactorA_eq_factorial {α : ℝ} {k : ℕ} (hα : 2 * α = (k : ℝ)) (m : ℕ) :
    ultrasphericalWFactorA α m =
      Real.sqrt ((m.factorial : ℝ) * (2 * (m : ℝ) + (k : ℝ) + 1) /
        (2 * ((m + k).factorial : ℝ))) := by
  rw [ultrasphericalWFactorA_apply, hα,
    show (m : ℝ) + 1 + (k : ℝ) = ((m + k : ℕ) : ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial (m + k)]

/-- Closed factorial form of `ultrasphericalWFactorA 2 m` at `α = 2`. -/
theorem ultrasphericalWFactorA_two (m : ℕ) :
    ultrasphericalWFactorA 2 m =
      Real.sqrt ((m.factorial : ℝ) * (2 * (m : ℝ) + 5) / (2 * ((m + 4).factorial : ℝ))) := by
  rw [ultrasphericalWFactorA_eq_factorial (k := 4) (by norm_num) m]
  congr 1; push_cast; ring

/-- Right semiseparable generator sequence
`b_n(α) = √((2n + 1 + 2α) * Γ(n + 1 + 2α) / (2 * n!))` for ultraspherical W-function
differentiation matrices. -/
def ultrasphericalWFactorB (α : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt ((2 * (n : ℝ) + 1 + 2 * α) * Real.Gamma ((n : ℝ) + 1 + 2 * α) /
    (2 * (n.factorial : ℝ)))

/-- Unapplied definitional expansion of `Polynomial.ultrasphericalWFactorB`. -/
theorem ultrasphericalWFactorB_def (α : ℝ) :
    ultrasphericalWFactorB α = fun n : ℕ ↦
      Real.sqrt ((2 * (n : ℝ) + 1 + 2 * α) * Real.Gamma ((n : ℝ) + 1 + 2 * α) /
        (2 * (n.factorial : ℝ))) := by
  rfl

/-- Pointwise evaluation of `Polynomial.ultrasphericalWFactorB`. -/
theorem ultrasphericalWFactorB_apply (α : ℝ) (n : ℕ) :
    ultrasphericalWFactorB α n =
      Real.sqrt ((2 * (n : ℝ) + 1 + 2 * α) * Real.Gamma ((n : ℝ) + 1 + 2 * α) /
        (2 * (n.factorial : ℝ))) := by
  rfl

/-- Strict positivity of `ultrasphericalWFactorB α n` for `0 < α`. -/
theorem ultrasphericalWFactorB_pos {α : ℝ} (hα : 0 < α) (n : ℕ) :
    0 < ultrasphericalWFactorB α n := by
  rw [ultrasphericalWFactorB_apply]
  exact Real.sqrt_pos.mpr
    (div_pos (mul_pos (by positivity) (Real.Gamma_pos_of_pos (by positivity)))
      (mul_pos two_pos (Nat.cast_pos.mpr n.factorial_pos)))

/-- Initial value `ultrasphericalWFactorB α 0`. -/
theorem ultrasphericalWFactorB_zero (α : ℝ) :
    ultrasphericalWFactorB α 0 = Real.sqrt ((1 + 2 * α) * Real.Gamma (1 + 2 * α) / 2) := by
  simp [ultrasphericalWFactorB_apply]

/-- Simplified Gamma initial value `ultrasphericalWFactorB α 0 = √(Γ(2α + 2) / 2)` for
`-1 / 2 < α`. -/
theorem ultrasphericalWFactorB_zero_eq_gamma_add_two {α : ℝ} (hα : -1 / 2 < α) :
    ultrasphericalWFactorB α 0 = Real.sqrt (Real.Gamma (2 * α + 2) / 2) := by
  rw [ultrasphericalWFactorB_zero, show 2 * α + 2 = (1 + 2 * α) + 1 by ring,
    Real.Gamma_add_one (by linarith)]

/-- Multiplicative one-step recurrence for `ultrasphericalWFactorB α (m + 1)` (`0 < α`). -/
theorem ultrasphericalWFactorB_succ {α : ℝ} (hα : 0 < α) (m : ℕ) :
    ultrasphericalWFactorB α (m + 1) =
      ultrasphericalWFactorB α m *
        Real.sqrt (((2 * ((m + 1 : ℕ) : ℝ) + 1 + 2 * α) * (((m + 1 : ℕ) : ℝ) + 2 * α)) /
          (((m + 1 : ℕ) : ℝ) * (2 * ((m + 1 : ℕ) : ℝ) + 2 * α - 1))) := by
  rw [ultrasphericalWFactorB_apply, ultrasphericalWFactorB_apply]
  have _hgpos : 0 < Real.Gamma ((m : ℝ) + 1 + 2 * α) := Real.Gamma_pos_of_pos (by positivity)
  rw [← Real.sqrt_mul (by positivity)]
  congr 1
  have hgam : Real.Gamma (((m + 1 : ℕ) : ℝ) + 1 + 2 * α) =
      ((m : ℝ) + 1 + 2 * α) * Real.Gamma ((m : ℝ) + 1 + 2 * α) := by
    rw [show ((m + 1 : ℕ) : ℝ) + 1 + 2 * α = ((m : ℝ) + 1 + 2 * α) + 1 by push_cast; ring,
      Real.Gamma_add_one (by positivity)]
  rw [hgam, Nat.factorial_succ, Nat.cast_mul,
    show 2 * ((m + 1 : ℕ) : ℝ) + 2 * α - 1 = 2 * (m : ℝ) + 1 + 2 * α by push_cast; ring,
    show ((m + 1 : ℕ) : ℝ) + 2 * α = (m : ℝ) + 1 + 2 * α by push_cast; ring]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m),
    (show (0 : ℝ) < ((m + 1 : ℕ) : ℝ) by positivity).ne',
    (show (0 : ℝ) < 2 * (m : ℝ) + 1 + 2 * α by positivity).ne']

/-- Closed factorial form of `ultrasphericalWFactorB α n` whenever `2 * α = k` for `k : ℕ`. -/
theorem ultrasphericalWFactorB_eq_factorial {α : ℝ} {k : ℕ} (hα : 2 * α = (k : ℝ)) (n : ℕ) :
    ultrasphericalWFactorB α n =
      Real.sqrt ((2 * (n : ℝ) + 1 + (k : ℝ)) * ((n + k).factorial : ℝ) /
        (2 * (n.factorial : ℝ))) := by
  rw [ultrasphericalWFactorB_apply, hα,
    show (n : ℝ) + 1 + (k : ℝ) = ((n + k : ℕ) : ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial (n + k)]

/-- Closed factorial form of `ultrasphericalWFactorB 2 n` at `α = 2`. -/
theorem ultrasphericalWFactorB_two (n : ℕ) :
    ultrasphericalWFactorB 2 n =
      Real.sqrt ((2 * (n : ℝ) + 5) * ((n + 4).factorial : ℝ) / (2 * (n.factorial : ℝ))) := by
  rw [ultrasphericalWFactorB_eq_factorial (k := 4) (by norm_num) n]
  congr 1; push_cast; ring

end UltrasphericalGenerators

/-! ### 2. Gegenbauer derivative telescoping and ultraspherical W-function differentiation -/

section UltrasphericalDifferentiation

private lemma eq_zero_of_derivative_eq_zero_and_eval_one {K : Type*} [Field K] [CharZero K]
    {P : K[X]} (hd : P.derivative = 0) (h1 : P.eval 1 = 0) : P = 0 := by
  rw [eq_C_of_natDegree_eq_zero (derivative_eq_zero.mp hd)] at h1 ⊢
  simpa using h1

/-- Differential-shift relation for Gegenbauer polynomials over any characteristic-zero field:
`X * (C_{n + 1}^λ)' - (C_n^λ)' = (n + 1) C_{n + 1}^λ`. -/
theorem X_mul_derivative_gegenbauerPoly_sub_derivative {K : Type*} [Field K] [CharZero K]
    (lam : K) (n : ℕ) :
    X * (gegenbauerPoly K lam (n + 1)).derivative - (gegenbauerPoly K lam n).derivative =
      C ((n : K) + 1) * gegenbauerPoly K lam (n + 1) := by
  induction n generalizing lam with
  | zero =>
    rw [gegenbauerPoly_zero, gegenbauerPoly_one]; simp [derivative_mul]; ring
  | succ n ih =>
    rw [← sub_eq_zero]
    refine eq_zero_of_derivative_eq_zero_and_eval_one ?_ ?_
    · simp only [derivative_sub, derivative_mul, derivative_X, one_mul, derivative_C, zero_mul,
        zero_add]
      have hd2 := derivative_gegenbauerPoly lam (n + 1)
      have hd1 := derivative_gegenbauerPoly lam n
      have hdd2 : (gegenbauerPoly K lam (n + 2)).derivative.derivative =
          C (2 * lam) * (gegenbauerPoly K (lam + 1) (n + 1)).derivative := by
        rw [hd2, derivative_C_mul]
      have hdd1 : (gegenbauerPoly K lam (n + 1)).derivative.derivative =
          C (2 * lam) * (gegenbauerPoly K (lam + 1) n).derivative := by
        rw [hd1, derivative_C_mul]
      rw [hdd2, hdd1, hd2]; push_cast
      have hfactor :
          C (2 * lam) * gegenbauerPoly K (lam + 1) (n + 1) +
              X * (C (2 * lam) * (gegenbauerPoly K (lam + 1) (n + 1)).derivative) -
            C (2 * lam) * (gegenbauerPoly K (lam + 1) n).derivative -
            C ((n : K) + 1 + 1) * (C (2 * lam) * gegenbauerPoly K (lam + 1) (n + 1)) =
          C (2 * lam) *
            (X * (gegenbauerPoly K (lam + 1) (n + 1)).derivative -
              (gegenbauerPoly K (lam + 1) n).derivative -
              C ((n : K) + 1) * gegenbauerPoly K (lam + 1) (n + 1)) := by
        simp only [map_add, map_one]; ring
      rw [hfactor, sub_eq_zero.mpr (ih (lam + 1)), mul_zero]
    · rw [eval_sub, eval_sub, eval_mul, eval_X, one_mul, eval_mul, eval_C,
        derivative_gegenbauerPoly lam (n + 1), derivative_gegenbauerPoly lam n,
        eval_mul, eval_C, eval_mul, eval_C,
        eval_one_gegenbauerPoly, eval_one_gegenbauerPoly, eval_one_gegenbauerPoly]
      let a : K := (n : K) + 2 * lam + 1
      rw [show ((n + 1 : ℕ) : K) + 2 * (lam + 1) - 1 = a + 1 by simp only [a]; push_cast; ring,
        show (n : K) + 2 * (lam + 1) - 1 = a by simp only [a]; ring,
        show ((n + 2 : ℕ) : K) + 2 * lam - 1 = a by simp only [a]; push_cast; ring,
        Ring.choose_succ_succ a n]
      have habs := Ring.choose_smul_choose a (Nat.le_succ (n + 1))
      rw [Nat.choose_succ_self_right, show n + 1 + 1 - (n + 1) = 1 by omega,
        Ring.choose_one_right, ← Nat.cast_smul_eq_nsmul K, smul_eq_mul] at habs
      have habs' : (((n + 1 : ℕ) : K) + 1) * Ring.choose a (n + 2) =
          Ring.choose a (n + 1) * (a - ((n + 1 : ℕ) : K)) := by
        simpa [Nat.cast_add, Nat.cast_one] using habs
      rw [habs']; simp only [a]; push_cast; ring

/-- **Gegenbauer two-step derivative telescoping identity**:
`(C_{n + 2}^λ)' - (C_n^λ)' = 2 (n + 1 + λ) C_{n + 1}^λ` over any characteristic-zero field. -/
theorem derivative_gegenbauerPoly_add_two_sub {K : Type*} [Field K] [CharZero K]
    (lam : K) (n : ℕ) :
    (gegenbauerPoly K lam (n + 2)).derivative - (gegenbauerPoly K lam n).derivative =
      C (2 * ((n : K) + 1 + lam)) * gegenbauerPoly K lam (n + 1) := by
  have hrec := congr_arg Polynomial.derivative (gegenbauerPoly_recurrence (K := K) lam n)
  rw [smul_eq_C_mul, derivative_C_mul] at hrec
  simp only [derivative_sub, derivative_mul, derivative_C, zero_mul, zero_add,
    derivative_X, mul_one] at hrec
  have hX : X * (gegenbauerPoly K lam (n + 1)).derivative =
      (gegenbauerPoly K lam n).derivative + C ((n : K) + 1) * gegenbauerPoly K lam (n + 1) :=
    sub_eq_iff_eq_add'.mp (X_mul_derivative_gegenbauerPoly_sub_derivative lam n)
  have halg : C ((n : K) + 2) *
      ((gegenbauerPoly K lam (n + 2)).derivative - (gegenbauerPoly K lam n).derivative) =
      C ((n : K) + 2) * (C (2 * ((n : K) + 1 + lam)) * gegenbauerPoly K lam (n + 1)) := by
    rw [mul_sub, hrec, mul_assoc (C (2 * ((n : K) + 1 + lam))) X, hX]
    simp only [map_add, map_mul, map_ofNat, map_one, map_natCast]
    ring
  exact mul_left_cancel₀ (C_ne_zero.mpr (by exact_mod_cast (by omega : n + 2 ≠ 0))) halg

private lemma integral_gegenbauer_deriv_mul {lam : ℝ} (hlam : 0 < lam) {m n : ℕ} (hnm : n ≤ m) :
    (∫ x in (-1 : ℝ)..1,
      (1 - x ^ 2) ^ (lam - 1 / 2) * (gegenbauerPoly ℝ lam m).derivative.eval x *
        (gegenbauerPoly ℝ lam n).eval x) =
      if n + 1 ≤ m ∧ Odd (m + n) then 2 * ((n : ℝ) + lam) * gegenbauerNormSq lam n else 0 := by
  have hzero_lt : ∀ k : ℕ, k ≤ n →
      (∫ x in (-1 : ℝ)..1,
        (1 - x ^ 2) ^ (lam - 1 / 2) * (gegenbauerPoly ℝ lam k).derivative.eval x *
          (gegenbauerPoly ℝ lam n).eval x) = 0 := by
    intro k hk
    by_cases hd0 : (gegenbauerPoly ℝ lam k).derivative = 0
    · simp [hd0]
    · have hdeg : (gegenbauerPoly ℝ lam k).derivative.degree < (n : WithBot ℕ) := by
        have h1 := natDegree_derivative_lt (p := gegenbauerPoly ℝ lam k)
          (fun h0 ↦ hd0 (by simp [h0]))
        rw [natDegree_gegenbauerPoly hlam k] at h1
        rw [degree_eq_natDegree hd0]; exact_mod_cast lt_of_lt_of_le h1 hk
      rw [gegenbauerPoly_eq_C_mul_jacobiPoly hlam n]
      have hcongr : (∫ x in (-1 : ℝ)..1,
          (1 - x ^ 2) ^ (lam - 1 / 2) * (gegenbauerPoly ℝ lam k).derivative.eval x *
            (C (Ring.choose ((n : ℝ) + 2 * lam - 1) n /
              Ring.choose ((n : ℝ) + lam - 1 / 2) n) *
              jacobiPoly ℝ (lam - 1 / 2) (lam - 1 / 2) n).eval x) =
          (Ring.choose ((n : ℝ) + 2 * lam - 1) n / Ring.choose ((n : ℝ) + lam - 1 / 2) n) *
            ∫ x in (-1 : ℝ)..1,
              (1 - x) ^ (lam - 1 / 2) * (1 + x) ^ (lam - 1 / 2) *
                (gegenbauerPoly ℝ lam k).derivative.eval x *
                (jacobiPoly ℝ (lam - 1 / 2) (lam - 1 / 2) n).eval x := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
        rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring,
          Real.mul_rpow (sub_nonneg.mpr hx.2) (by linarith [hx.1]), eval_mul, eval_C]
        ring
      rw [hcongr,
        integral_jacobiWeight_mul_poly_eq_zero (by linarith) (by linarith) n hdeg, mul_zero]
  have hstep : ∀ k : ℕ,
      (∫ x in (-1 : ℝ)..1,
        (1 - x ^ 2) ^ (lam - 1 / 2) * (gegenbauerPoly ℝ lam (k + 2)).derivative.eval x *
          (gegenbauerPoly ℝ lam n).eval x) =
      (∫ x in (-1 : ℝ)..1,
        (1 - x ^ 2) ^ (lam - 1 / 2) * (gegenbauerPoly ℝ lam k).derivative.eval x *
          (gegenbauerPoly ℝ lam n).eval x) +
      2 * ((k : ℝ) + 1 + lam) *
        ∫ x in (-1 : ℝ)..1,
          (1 - x ^ 2) ^ (lam - 1 / 2) * (gegenbauerPoly ℝ lam (k + 1)).eval x *
            (gegenbauerPoly ℝ lam n).eval x := by
    intro k
    have htel := sub_eq_iff_eq_add'.mp (derivative_gegenbauerPoly_add_two_sub (K := ℝ) lam k)
    have hint_poly : ∀ P : ℝ[X], IntervalIntegrable
        (fun x ↦ (1 - x ^ 2) ^ (lam - 1 / 2) * P.eval x * (gegenbauerPoly ℝ lam n).eval x)
        volume (-1) 1 := by
      intro P
      have hj := intervalIntegrable_jacobiWeight_mul (α := lam - 1 / 2) (β := lam - 1 / 2)
        (by linarith) (by linarith)
        (f := fun x ↦ P.eval x * (gegenbauerPoly ℝ lam n).eval x) (by fun_prop)
      refine hj.congr fun x hx ↦ ?_
      rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
      rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring,
        Real.mul_rpow (sub_nonneg.mpr hx.2) (by linarith [hx.1])]; ring
    have hcongr : (∫ x in (-1 : ℝ)..1,
        (1 - x ^ 2) ^ (lam - 1 / 2) * (gegenbauerPoly ℝ lam (k + 2)).derivative.eval x *
          (gegenbauerPoly ℝ lam n).eval x) =
        ∫ x in (-1 : ℝ)..1,
          ((1 - x ^ 2) ^ (lam - 1 / 2) * (gegenbauerPoly ℝ lam k).derivative.eval x *
              (gegenbauerPoly ℝ lam n).eval x +
            2 * ((k : ℝ) + 1 + lam) *
              ((1 - x ^ 2) ^ (lam - 1 / 2) * (gegenbauerPoly ℝ lam (k + 1)).eval x *
                (gegenbauerPoly ℝ lam n).eval x)) := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [htel, eval_add, eval_mul, eval_C]; ring
    rw [hcongr, intervalIntegral.integral_add (hint_poly _) ((hint_poly _).const_mul _),
      intervalIntegral.integral_const_mul]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  clear hnm
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    rcases d with _ | _ | d'
    · simp only [add_zero, show ¬ (n + 1 ≤ n) by omega, false_and, ↓reduceIte]
      exact hzero_lt n le_rfl
    · have hodd : Odd (n + 1 + n) := ⟨n, by omega⟩
      simp only [le_rfl, hodd, and_self, ↓reduceIte]
      rcases n with _ | r
      · simp only [zero_add, Nat.cast_zero]
        rw [gegenbauerPoly_one, show (C (2 * lam) * (X : ℝ[X])).derivative = C (2 * lam) by
          simp [derivative_mul], gegenbauerNormSq_def, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        rw [gegenbauerPoly_zero, eval_one, eval_C]; ring
      · rw [show r + 1 + 1 = r + 2 from rfl, hstep r, hzero_lt r (Nat.le_succ r), zero_add,
          gegenbauerNormSq_def]
        push_cast
        congr 1
        exact intervalIntegral.integral_congr fun x _ ↦ by ring
    · rw [show n + (d' + 2) = (n + d') + 2 by omega, hstep (n + d'),
        integral_gegenbauerPoly_mul_eq_zero hlam (by omega : n + d' + 1 ≠ n),
        mul_zero, add_zero, ih d' (by omega)]
      have hpar : Odd ((n + d' + 2) + n) ↔ Odd (n + d' + n) :=
        ⟨fun ⟨k, hk⟩ ↦ ⟨k - 1, by omega⟩, fun ⟨k, hk⟩ ↦ ⟨k + 1, by omega⟩⟩
      by_cases hd0 : d' = 0
      · subst hd0
        have he1 : ¬ Odd (n + 0 + 2 + n) := Nat.not_odd_iff_even.mpr ⟨n + 1, by omega⟩
        have he2 : ¬ Odd (n + 0 + n) := Nat.not_odd_iff_even.mpr ⟨n, by omega⟩
        simp only [he1, he2, and_false, ↓reduceIte]
      · simp only [show n + 1 ≤ n + d' + 2 by omega, show n + 1 ≤ n + d' by omega, true_and, hpar]

private lemma ae_uIoc_neg_one_one_mem_Ioo :
    ∀ᵐ x ∂(volume.restrict (uIoc (-1 : ℝ) 1)), x ∈ Ioo (-1 : ℝ) 1 := by
  rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1), ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact ae_restrict_mem measurableSet_Ioo

private lemma rpow_half_mul_self_of_nonneg {t : ℝ} (ht : 0 ≤ t) (γ : ℝ) :
    t ^ (γ / 2) * t ^ (γ / 2) = t ^ γ := by
  rcases ht.eq_or_lt with rfl | hpos
  · by_cases hγ : γ = 0
    · simp [hγ]
    · rw [Real.zero_rpow (div_ne_zero hγ two_ne_zero), Real.zero_rpow hγ, mul_zero]
  · rw [← Real.rpow_add hpos, add_halves]

private lemma integral_deriv_jacobiWFunction_self_lower {α : ℝ} (hα : 0 < α) {m n : ℕ}
    (hnm : n < m) :
    (∫ x in (-1 : ℝ)..1, deriv (jacobiWFunction α α m) x * jacobiWFunction α α n x) =
      if Odd (m + n) then ultrasphericalWFactorA α m * ultrasphericalWFactorB α n else 0 := by
  let pm : ℝ[X] := orthonormalJacobiPoly α α m
  let pn : ℝ[X] := orthonormalJacobiPoly α α n
  have hskew : (∫ x in (-1 : ℝ)..1, deriv (jacobiWFunction α α m) x * jacobiWFunction α α n x) +
      (∫ x in (-1 : ℝ)..1, deriv (jacobiWFunction α α n) x * jacobiWFunction α α m x) = 0 := by
    rw [integral_deriv_jacobiWFunction_add hα.le hα.le m n,
      jacobiWFunction_one_of_pos hα m, jacobiWFunction_neg_one_of_pos hα m]
    ring
  have h2D : 2 * (∫ x in (-1 : ℝ)..1, deriv (jacobiWFunction α α m) x * jacobiWFunction α α n x) =
      ∫ x in (-1 : ℝ)..1,
        (deriv (jacobiWFunction α α m) x * jacobiWFunction α α n x -
          deriv (jacobiWFunction α α n) x * jacobiWFunction α α m x) := by
    rw [intervalIntegral.integral_sub
      (intervalIntegrable_deriv_jacobiWFunction_mul hα.le hα.le m n)
      (intervalIntegrable_deriv_jacobiWFunction_mul hα.le hα.le n m)]; linarith
  have hae_diff : ∀ᵐ x ∂(volume.restrict (uIoc (-1 : ℝ) 1)),
      deriv (jacobiWFunction α α m) x * jacobiWFunction α α n x -
        deriv (jacobiWFunction α α n) x * jacobiWFunction α α m x =
        (1 - x ^ 2) ^ α * (pm.derivative.eval x * pn.eval x -
          pn.derivative.eval x * pm.eval x) := by
    filter_upwards [ae_uIoc_neg_one_one_mem_Ioo] with x hx
    have h1 : 0 < 1 - x := sub_pos.mpr hx.2
    have h2 : 0 < 1 + x := by linarith [hx.1]
    rw [(hasDerivAt_jacobiWFunction_Ioo α α m hx).deriv,
      (hasDerivAt_jacobiWFunction_Ioo α α n hx).deriv,
      jacobiWFunction_apply, jacobiWFunction_apply,
      show 1 - x ^ 2 = (1 - x) * (1 + x) by ring, Real.mul_rpow h1.le h2.le,
      ← rpow_half_mul_self_of_nonneg h1.le α, ← rpow_half_mul_self_of_nonneg h2.le α]
    dsimp only [pm, pn]; ring
  let lam : ℝ := α + 1 / 2
  have hlam : 0 < lam := by positivity
  have hlam_sub : lam - 1 / 2 = α := by simp [lam]
  have hp_eq : ∀ k : ℕ, orthonormalJacobiPoly α α k = orthonormalGegenbauerPoly lam k := fun k ↦ by
    rw [← hlam_sub, orthonormalGegenbauerPoly_eq_orthonormalJacobiPoly hlam k]
  have hint_wpoly : ∀ P Q : ℝ[X], IntervalIntegrable
      (fun x ↦ (1 - x ^ 2) ^ α * (P.eval x * Q.eval x)) volume (-1) 1 := by
    intro P Q
    have hj := intervalIntegrable_jacobiWeight_mul (α := α) (β := α)
      (by linarith) (by linarith) (f := fun x ↦ P.eval x * Q.eval x) (by fun_prop)
    refine hj.congr fun x hx ↦ ?_
    rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
    rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring,
      Real.mul_rpow (sub_nonneg.mpr hx.2) (by linarith [hx.1])]
  have hvanish : (∫ x in (-1 : ℝ)..1,
      (1 - x ^ 2) ^ α * (pn.derivative.eval x * pm.eval x)) = 0 := by
    by_cases hd0 : pn.derivative = 0
    · simp [hd0]
    · have hdeg : pn.derivative.degree < (m : WithBot ℕ) := by
        have h1 := natDegree_derivative_lt (p := pn) (fun h0 ↦ hd0 (by simp [h0]))
        rw [natDegree_orthonormalJacobiPoly (by linarith) (by linarith) n] at h1
        rw [degree_eq_natDegree hd0]; exact_mod_cast lt_trans h1 hnm
      have hcongr : (∫ x in (-1 : ℝ)..1,
          (1 - x ^ 2) ^ α * (pn.derivative.eval x * pm.eval x)) =
          (Real.sqrt (jacobiNormSq α α m))⁻¹ *
            ∫ x in (-1 : ℝ)..1,
              (1 - x) ^ α * (1 + x) ^ α * pn.derivative.eval x *
                (jacobiPoly ℝ α α m).eval x := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
        simp only [pm]
        rw [orthonormalJacobiPoly_def, eval_mul, eval_C,
          show 1 - x ^ 2 = (1 - x) * (1 + x) by ring,
          Real.mul_rpow (sub_nonneg.mpr hx.2) (by linarith [hx.1])]; ring
      rw [hcongr, integral_jacobiWeight_mul_poly_eq_zero (by linarith) (by linarith) m hdeg,
        mul_zero]
  have hmain_int : (∫ x in (-1 : ℝ)..1,
      (1 - x ^ 2) ^ α * (pm.derivative.eval x * pn.eval x)) =
      (Real.sqrt (gegenbauerNormSq lam m))⁻¹ * (Real.sqrt (gegenbauerNormSq lam n))⁻¹ *
        ∫ x in (-1 : ℝ)..1,
          (1 - x ^ 2) ^ (lam - 1 / 2) * (gegenbauerPoly ℝ lam m).derivative.eval x *
            (gegenbauerPoly ℝ lam n).eval x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [pm, pn, hp_eq, orthonormalGegenbauerPoly_def, derivative_C_mul,
      eval_mul, eval_C, hlam_sub]; ring
  rw [intervalIntegral.integral_congr_ae_restrict hae_diff] at h2D
  have hsub_split : (∫ x in (-1 : ℝ)..1,
      (1 - x ^ 2) ^ α * (pm.derivative.eval x * pn.eval x -
        pn.derivative.eval x * pm.eval x)) =
      (∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ α * (pm.derivative.eval x * pn.eval x)) -
      (∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ α * (pn.derivative.eval x * pm.eval x)) := by
    rw [← intervalIntegral.integral_sub (hint_wpoly pm.derivative pn)
      (hint_wpoly pn.derivative pm)]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  rw [hsub_split, hvanish, sub_zero, hmain_int,
    integral_gegenbauer_deriv_mul hlam hnm.le] at h2D
  simp only [show n + 1 ≤ m from hnm, true_and] at h2D
  by_cases hodd : Odd (m + n)
  · simp only [hodd, ↓reduceIte] at h2D ⊢
    have hm_pos : 0 < Real.sqrt (gegenbauerNormSq lam m) :=
      Real.sqrt_pos.mpr (gegenbauerNormSq_pos hlam m)
    have hn_pos : 0 < Real.sqrt (gegenbauerNormSq lam n) :=
      Real.sqrt_pos.mpr (gegenbauerNormSq_pos hlam n)
    have hD_eq : (∫ x in (-1 : ℝ)..1,
        deriv (jacobiWFunction α α m) x * jacobiWFunction α α n x) =
        ((n : ℝ) + lam) * Real.sqrt (gegenbauerNormSq lam n) /
          Real.sqrt (gegenbauerNormSq lam m) := by
      have half : (∫ x in (-1 : ℝ)..1,
          deriv (jacobiWFunction α α m) x * jacobiWFunction α α n x) =
          (1 / 2 : ℝ) * ((Real.sqrt (gegenbauerNormSq lam m))⁻¹ *
            (Real.sqrt (gegenbauerNormSq lam n))⁻¹ *
            (2 * ((n : ℝ) + lam) * gegenbauerNormSq lam n)) := by linarith
      rw [half]
      field_simp [hm_pos.ne', hn_pos.ne']
      rw [Real.sq_sqrt (gegenbauerNormSq_pos hlam n).le]
    rw [hD_eq]
    have hpos_lhs : 0 < ((n : ℝ) + lam) * Real.sqrt (gegenbauerNormSq lam n) /
        Real.sqrt (gegenbauerNormSq lam m) :=
      div_pos (mul_pos (by positivity) hn_pos) hm_pos
    have hpos_rhs : 0 < ultrasphericalWFactorA α m * ultrasphericalWFactorB α n :=
      mul_pos (ultrasphericalWFactorA_pos hα m) (ultrasphericalWFactorB_pos hα n)
    rw [← Real.sqrt_sq hpos_lhs.le, ← Real.sqrt_sq hpos_rhs.le]
    congr 1
    have hgm_pos : 0 < Real.Gamma ((m : ℝ) + 1 + 2 * α) := Real.Gamma_pos_of_pos (by positivity)
    have hgn_pos : 0 < Real.Gamma ((n : ℝ) + 1 + 2 * α) := Real.Gamma_pos_of_pos (by positivity)
    have hsqA : (ultrasphericalWFactorA α m) ^ 2 =
        (m.factorial : ℝ) * (2 * (m : ℝ) + 2 * α + 1) /
          (2 * Real.Gamma ((m : ℝ) + 1 + 2 * α)) := by
      rw [ultrasphericalWFactorA_apply, Real.sq_sqrt (by positivity)]
    have hsqB : (ultrasphericalWFactorB α n) ^ 2 =
        (2 * (n : ℝ) + 1 + 2 * α) * Real.Gamma ((n : ℝ) + 1 + 2 * α) /
          (2 * (n.factorial : ℝ)) := by
      rw [ultrasphericalWFactorB_apply, Real.sq_sqrt (by positivity)]
    rw [div_pow, mul_pow, mul_pow, hsqA, hsqB,
      Real.sq_sqrt (gegenbauerNormSq_pos hlam n).le,
      Real.sq_sqrt (gegenbauerNormSq_pos hlam m).le,
      gegenbauerNormSq_eq hlam n, gegenbauerNormSq_eq hlam m,
      show (m : ℝ) + 2 * lam = (m : ℝ) + 1 + 2 * α by simp only [lam]; ring,
      show (n : ℝ) + 2 * lam = (n : ℝ) + 1 + 2 * α by simp only [lam]; ring]
    field_simp [Real.pi_ne_zero, (Real.rpow_pos_of_pos two_pos (1 - 2 * lam)).ne',
      pow_ne_zero 2 (Real.Gamma_pos_of_pos hlam).ne', hgm_pos.ne', hgn_pos.ne',
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n),
      (show (0 : ℝ) < (m : ℝ) + lam by positivity).ne',
      (show (0 : ℝ) < (n : ℝ) + lam by positivity).ne']
    simp only [lam]; ring
  · simp only [hodd, ↓reduceIte, mul_zero] at h2D ⊢
    linarith

/-- **Exact ultraspherical W-function differentiation entries on `[-1, 1]`**: for all `0 < α` and
`m, n : ℕ`, `∫_{-1}^1 (ψ_m^{(α, α)})' ψ_n^{(α, α)}` equals `a_m(α) b_n(α)` for odd `m + n` with
`n < m`, `-a_n(α) b_m(α)` for odd `m + n` with `m < n`, and `0` otherwise. -/
theorem integral_deriv_jacobiWFunction_self_mul {α : ℝ} (hα : 0 < α) (m n : ℕ) :
    (∫ x in (-1 : ℝ)..1, deriv (jacobiWFunction α α m) x * jacobiWFunction α α n x) =
      if n + 1 ≤ m ∧ Odd (m + n) then ultrasphericalWFactorA α m * ultrasphericalWFactorB α n
      else if m + 1 ≤ n ∧ Odd (m + n) then
        -(ultrasphericalWFactorA α n * ultrasphericalWFactorB α m)
      else 0 := by
  rcases lt_trichotomy n m with hnm | rfl | hmn
  · rw [integral_deriv_jacobiWFunction_self_lower hα hnm]
    by_cases hodd : Odd (m + n)
    · simp [show n + 1 ≤ m from hnm, hodd]
    · simp [hodd]
  · have hskew : (∫ x in (-1 : ℝ)..1,
        deriv (jacobiWFunction α α n) x * jacobiWFunction α α n x) +
        (∫ x in (-1 : ℝ)..1, deriv (jacobiWFunction α α n) x * jacobiWFunction α α n x) = 0 := by
      rw [integral_deriv_jacobiWFunction_add hα.le hα.le n n,
        jacobiWFunction_one_of_pos hα n, jacobiWFunction_neg_one_of_pos hα n]
      ring
    simp only [show ¬ (n + 1 ≤ n) by omega, false_and, ↓reduceIte]
    linarith
  · have hskew : (∫ x in (-1 : ℝ)..1,
        deriv (jacobiWFunction α α n) x * jacobiWFunction α α m x) +
        (∫ x in (-1 : ℝ)..1, deriv (jacobiWFunction α α m) x * jacobiWFunction α α n x) = 0 := by
      rw [integral_deriv_jacobiWFunction_add hα.le hα.le n m,
        jacobiWFunction_one_of_pos hα n, jacobiWFunction_neg_one_of_pos hα n]
      ring
    have hlow := integral_deriv_jacobiWFunction_self_lower hα hmn
    rw [add_comm n m] at hlow
    simp only [show ¬ (n + 1 ≤ m) by omega, show m + 1 ≤ n from hmn, false_and, true_and,
      ↓reduceIte]
    by_cases hodd : Odd (m + n) <;> simp only [hodd, ↓reduceIte] at hlow ⊢ <;> linarith

/-- **Exact shifted ultraspherical W-function differentiation entries on `[0, 1]`**: for all
`0 < α` and `m, n : ℕ`, `∫_0^1 (W_m^{(α, α)})' W_n^{(α, α)}` is twice the corresponding `[-1, 1]`
entry. -/
theorem integral_deriv_shiftedJacobiWFunction_self_mul {α : ℝ} (hα : 0 < α) (m n : ℕ) :
    (∫ r in (0 : ℝ)..1, deriv (shiftedJacobiWFunction α α m) r *
        shiftedJacobiWFunction α α n r) =
      if n + 1 ≤ m ∧ Odd (m + n) then
        2 * (ultrasphericalWFactorA α m * ultrasphericalWFactorB α n)
      else if m + 1 ≤ n ∧ Odd (m + n) then
        -(2 * (ultrasphericalWFactorA α n * ultrasphericalWFactorB α m))
      else 0 := by
  rw [integral_deriv_shiftedJacobiWFunction_mul, integral_deriv_jacobiWFunction_self_mul hα]
  split_ifs <;> ring

/-- Identification of the `N × N` differentiation matrix of `jacobiWFunction α α` on `[-1, 1]`
with `Matrix.paritySkewSemiseparable (ultrasphericalWFactorA α) (ultrasphericalWFactorB α) N` for
`0 < α`. -/
theorem derivMatrix_jacobiWFunction_self_eq {α : ℝ} (hα : 0 < α) (N : ℕ) :
    (Matrix.of fun m n : Fin N ↦
        ∫ x in (-1 : ℝ)..1, deriv (jacobiWFunction α α m) x * jacobiWFunction α α n x) =
      Matrix.paritySkewSemiseparable (ultrasphericalWFactorA α) (ultrasphericalWFactorB α) N := by
  ext m n
  rw [Matrix.of_apply, integral_deriv_jacobiWFunction_self_mul hα m.1 n.1,
    Matrix.paritySkewSemiseparable_apply]
  by_cases hodd : Odd (m.1 + n.1)
  · rcases lt_trichotomy n.1 m.1 with hnm | _heq | hmn
    · simp [hodd, hnm, show n.1 + 1 ≤ m.1 from hnm]
    · exact absurd hodd (Nat.not_odd_iff_even.mpr ⟨m.1, by omega⟩)
    · simp [hodd, not_lt_of_gt hmn, show ¬ n.1 + 1 ≤ m.1 by omega, show m.1 + 1 ≤ n.1 from hmn]
  · simp [hodd]

/-- Identification of the `N × N` differentiation matrix of `shiftedJacobiWFunction α α` on
`[0, 1]` with `(2 : ℝ) • Matrix.paritySkewSemiseparable (ultrasphericalWFactorA α)
(ultrasphericalWFactorB α) N` for `0 < α`. -/
theorem derivMatrix_shiftedJacobiWFunction_self_eq {α : ℝ} (hα : 0 < α) (N : ℕ) :
    (Matrix.of fun m n : Fin N ↦
        ∫ r in (0 : ℝ)..1, deriv (shiftedJacobiWFunction α α m) r *
          shiftedJacobiWFunction α α n r) =
      (2 : ℝ) •
        Matrix.paritySkewSemiseparable (ultrasphericalWFactorA α) (ultrasphericalWFactorB α) N := by
  ext m n
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    integral_deriv_shiftedJacobiWFunction_mul]
  have h := congr_fun (congr_fun (derivMatrix_jacobiWFunction_self_eq hα N) m) n
  simpa only [Matrix.of_apply] using congr_arg (2 * ·) h

/-- Skew-symmetry `Dᵀ = -D` of the ultraspherical W-function differentiation matrix on `[-1, 1]`
for `0 < α`. -/
theorem transpose_derivMatrix_jacobiWFunction_self {α : ℝ} (hα : 0 < α) (N : ℕ) :
    (Matrix.of fun m n : Fin N ↦
        ∫ x in (-1 : ℝ)..1, deriv (jacobiWFunction α α m) x * jacobiWFunction α α n x)ᵀ =
      -(Matrix.of fun m n : Fin N ↦
          ∫ x in (-1 : ℝ)..1, deriv (jacobiWFunction α α m) x * jacobiWFunction α α n x) := by
  rw [derivMatrix_jacobiWFunction_self_eq hα N, Matrix.transpose_paritySkewSemiseparable]

/-- Skew-symmetry `Dᵀ = -D` of the shifted ultraspherical W-function differentiation matrix on
`[0, 1]` for `0 < α`. -/
theorem transpose_derivMatrix_shiftedJacobiWFunction_self {α : ℝ} (hα : 0 < α) (N : ℕ) :
    (Matrix.of fun m n : Fin N ↦
        ∫ r in (0 : ℝ)..1, deriv (shiftedJacobiWFunction α α m) r *
          shiftedJacobiWFunction α α n r)ᵀ =
      -(Matrix.of fun m n : Fin N ↦
          ∫ r in (0 : ℝ)..1, deriv (shiftedJacobiWFunction α α m) r *
            shiftedJacobiWFunction α α n r) := by
  rw [derivMatrix_shiftedJacobiWFunction_self_eq hα N, Matrix.transpose_smul,
    Matrix.transpose_paritySkewSemiseparable, smul_neg]

/-- Two-sided rank-`2` off-diagonal semiseparability of the ultraspherical W-function
differentiation matrix on `[-1, 1]` for `0 < α`. -/
theorem isOffDiagSemiseparable_two_derivMatrix_jacobiWFunction {α : ℝ} (hα : 0 < α) (N : ℕ) :
    Matrix.IsOffDiagSemiseparable 2
      (Matrix.of fun m n : Fin N ↦
        ∫ x in (-1 : ℝ)..1, deriv (jacobiWFunction α α m) x * jacobiWFunction α α n x) := by
  rw [derivMatrix_jacobiWFunction_self_eq hα N]
  exact Matrix.isOffDiagSemiseparable_two_paritySkewSemiseparable _ _ N

/-- Sharpness of off-diagonal rank `2` on `[-1, 1]`: for `0 < α` and `4 ≤ N`, the ultraspherical
W-function differentiation matrix is not off-diagonal semiseparable of rank `1`. -/
theorem not_isOffDiagSemiseparable_one_derivMatrix_jacobiWFunction {α : ℝ} (hα : 0 < α)
    {N : ℕ} (hN : 4 ≤ N) :
    ¬ Matrix.IsOffDiagSemiseparable 1
      (Matrix.of fun m n : Fin N ↦
        ∫ x in (-1 : ℝ)..1, deriv (jacobiWFunction α α m) x * jacobiWFunction α α n x) := by
  rw [derivMatrix_jacobiWFunction_self_eq hα N]
  exact Matrix.not_isOffDiagSemiseparable_one_paritySkewSemiseparable hN
    (ultrasphericalWFactorA_pos hα 2).ne' (ultrasphericalWFactorA_pos hα 3).ne'
    (ultrasphericalWFactorB_pos hα 0).ne' (ultrasphericalWFactorB_pos hα 1).ne'

/-- Two-sided rank-`2` off-diagonal semiseparability of the shifted ultraspherical W-function
differentiation matrix on `[0, 1]` for `0 < α`. -/
theorem isOffDiagSemiseparable_two_derivMatrix_shiftedJacobiWFunction {α : ℝ} (hα : 0 < α)
    (N : ℕ) :
    Matrix.IsOffDiagSemiseparable 2
      (Matrix.of fun m n : Fin N ↦
        ∫ r in (0 : ℝ)..1, deriv (shiftedJacobiWFunction α α m) r *
          shiftedJacobiWFunction α α n r) := by
  rw [derivMatrix_shiftedJacobiWFunction_self_eq hα N]
  exact (Matrix.isOffDiagSemiseparable_two_paritySkewSemiseparable _ _ N).smul (2 : ℝ)

/-- Sharpness of off-diagonal rank `2` on `[0, 1]`: for `0 < α` and `4 ≤ N`, the shifted
ultraspherical W-function differentiation matrix is not off-diagonal semiseparable of rank `1`. -/
theorem not_isOffDiagSemiseparable_one_derivMatrix_shiftedJacobiWFunction {α : ℝ} (hα : 0 < α)
    {N : ℕ} (hN : 4 ≤ N) :
    ¬ Matrix.IsOffDiagSemiseparable 1
      (Matrix.of fun m n : Fin N ↦
        ∫ r in (0 : ℝ)..1, deriv (shiftedJacobiWFunction α α m) r *
          shiftedJacobiWFunction α α n r) := by
  rw [derivMatrix_shiftedJacobiWFunction_self_eq hα N]
  intro h1
  have hhalf := h1.smul (2 : ℝ)⁻¹
  rw [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul] at hhalf
  exact Matrix.not_isOffDiagSemiseparable_one_paritySkewSemiseparable hN
    (ultrasphericalWFactorA_pos hα 2).ne' (ultrasphericalWFactorA_pos hα 3).ne'
    (ultrasphericalWFactorB_pos hα 0).ne' (ultrasphericalWFactorB_pos hα 1).ne' hhalf

end UltrasphericalDifferentiation

end Polynomial
