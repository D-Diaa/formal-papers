module

public import PaperLib.NumberTheory.DiophantineApproximation.CatalanConstant.Basic

import PaperLib.Analysis.SpecialFunctions.CentralBinom
import Mathlib.LinearAlgebra.Lagrange
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Rivoal–Zudilin–Nesterenko Linear Forms for Catalan's Constant

This module constructs the Rivoal–Zudilin double integrals $J_n$ and the explicit rational linear
forms $J_n = u_n G - v_n$ in $1$ and Catalan's constant
$G = \mathrm{PaperLib.DirichletBeta.catalanConstant}$,
together with Nesterenko's terminating ${}_3F_2$-hypergeometric formula for the coefficients $u_n$:

1. **Rivoal–Zudilin integrals**:
   `PaperLib.Real.rivoalZudilinIntegral n` integrating $\psi(x, y)^n / (\sqrt{x(1 - y)}(1 - xy))$
   over `[0, 1]²`, integrability on `[0, 1]²`, strict positivity, `J_0 = 8 * G`, and the explicit
   `rpow` representation.
2. **Nesterenko coefficients and hypergeometric identity**:
   `PaperLib.Rat.nesterenkoCoeff` ($u_n$), `PaperLib.Rat.catalanHypergeomTerm` ($a_{n,j}$ via
   `ascPochhammer`), `PaperLib.Rat.catalanHypergeom` ($F_n = \sum_{j=0}^n a_{n,j}$), Gamma-ratio
   representation for $j \le n$, positivity, and
   $u_n = 8 (-1)^n 4^{-2n} \binom{2n}{n}^2 F_n$ (hence $u_n \ne 0$ and $(-1)^n u_n > 0$).
3. **Lagrange partial fractions and recursive rational sequences**:
   `PaperLib.Rat.nesterenkoLagrange` ($c_{n,\ell}$), `PaperLib.Rat.nesterenkoG` ($g_{n,\ell}$),
   `PaperLib.Rat.nesterenkoR` ($r_{n,\ell}$), and `PaperLib.Rat.nesterenkoConstTerm`
   ($v_n = \sum_{\ell=0}^n c_{n,\ell} r_{n,\ell}$), closed form for $g_{n,\ell}$ and
   $\sum_{\ell=0}^n c_{n,\ell} g_{n,\ell} = u_n$.
4. **Main linear-form identity**:
   `PaperLib.Real.rivoalZudilinIntegral_eq_linearForm`: for every $n \in \mathbb{N}$,
   `PaperLib.Real.rivoalZudilinIntegral n` equals
   `(PaperLib.Rat.nesterenkoCoeff n : ℝ) * PaperLib.DirichletBeta.catalanConstant -`
   `(PaperLib.Rat.nesterenkoConstTerm n : ℝ)`.

## Main declarations

* `PaperLib.Real.rivoalZudilinIntegral`, `PaperLib.Real.rivoalZudilinIntegral_def`,
  `PaperLib.Real.integrableOn_rivoalZudilinIntegrand`, `PaperLib.Real.rivoalZudilinIntegral_zero`,
  `PaperLib.Real.rivoalZudilinIntegral_pos`, `PaperLib.Real.rivoalZudilinIntegral_eq_rpow`,
  `PaperLib.Real.rivoalZudilinIntegral_eq_linearForm`
* `PaperLib.Rat.nesterenkoCoeff`, `PaperLib.Rat.nesterenkoCoeff_def`,
  `PaperLib.Rat.nesterenkoCoeff_zero`, `PaperLib.Rat.nesterenkoCoeff_eq_catalanHypergeom`,
  `PaperLib.Rat.nesterenkoCoeff_ne_zero`, `PaperLib.Rat.neg_one_pow_mul_nesterenkoCoeff_pos`
* `PaperLib.Rat.catalanHypergeomTerm`, `PaperLib.Rat.catalanHypergeomTerm_def`,
  `PaperLib.Rat.catalanHypergeomTerm_zero`, `PaperLib.Rat.catalanHypergeomTerm_eq_zero_of_lt`,
  `PaperLib.Rat.catalanHypergeomTerm_pos`, `PaperLib.Rat.catalanHypergeomTerm_eq_gamma`,
  `PaperLib.Rat.catalanHypergeom`, `PaperLib.Rat.catalanHypergeom_def`,
  `PaperLib.Rat.catalanHypergeom_zero`, `PaperLib.Rat.catalanHypergeom_pos`
* `PaperLib.Rat.nesterenkoLagrange`, `PaperLib.Rat.nesterenkoLagrange_def`,
  `PaperLib.Rat.nesterenkoLagrange_zero_zero`, `PaperLib.Rat.nesterenkoLagrange_eq_zero_of_lt`
* `PaperLib.Rat.nesterenkoG`, `PaperLib.Rat.nesterenkoG_zero_zero`,
  `PaperLib.Rat.nesterenkoG_zero_succ`, `PaperLib.Rat.nesterenkoG_succ_zero`,
  `PaperLib.Rat.nesterenkoG_succ_succ`, `PaperLib.Rat.nesterenkoG_eq_zero_of_lt`,
  `PaperLib.Rat.nesterenkoG_eq`, `PaperLib.Rat.sum_nesterenkoLagrange_mul_nesterenkoG`
* `PaperLib.Rat.nesterenkoR`, `PaperLib.Rat.nesterenkoR_zero_zero`,
  `PaperLib.Rat.nesterenkoR_zero_one`, `PaperLib.Rat.nesterenkoR_zero_add_two`,
  `PaperLib.Rat.nesterenkoR_succ_zero`, `PaperLib.Rat.nesterenkoR_succ_succ`
* `PaperLib.Rat.nesterenkoConstTerm`, `PaperLib.Rat.nesterenkoConstTerm_def`,
  `PaperLib.Rat.nesterenkoConstTerm_zero`

## References

* T. Rivoal and W. Zudilin, *Diophantine properties of numbers related to Catalan's constant*,
  Math. Ann. 326 (2003), 705–721, `doi:10.1007/s00208-003-0420-2`.
* Yu. V. Nesterenko, *On Catalan's constant*, Proc. Steklov Inst. Math. 292 (2016), 153–170,
  `doi:10.1134/s0081543816010107`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Nat Topology

namespace PaperLib

namespace Rat

section Helpers

private lemma factorial_two_mul_succ_rat (k : ℕ) :
    ((2 * (k + 1))! : ℚ) = (2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 1) * ((2 * k)! : ℚ) := by
  rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
  push_cast; ring

private lemma factorial_succ_rat (k : ℕ) : ((k + 1)! : ℚ) = ((k : ℚ) + 1) * (k ! : ℚ) := by
  rw [Nat.factorial_succ]; push_cast; ring

private lemma choose_rat_eq_factorial {n k : ℕ} (hkn : k ≤ n) :
    (n.choose k : ℚ) = (n ! : ℚ) / (k ! * (n - k)! : ℚ) := by
  have h := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_mul_factorial_mul_factorial hkn)
  push_cast at h
  rw [eq_div_iff (by positivity : (k ! * (n - k)! : ℚ) ≠ 0), ← h]; ring

private lemma ascPochhammer_ratCast (j : ℕ) (x : ℚ) :
    (((ascPochhammer ℚ j).eval x : ℚ) : ℝ) = (ascPochhammer ℝ j).eval (x : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih => simp [ascPochhammer_succ_eval, ih]

end Helpers

section NesterenkoHypergeom

/-- Nesterenko's rational coefficient $u_n$ in the linear form $J_n = u_n G - v_n$. -/
def nesterenkoCoeff (n : ℕ) : ℚ :=
  8 * (-1 : ℚ) ^ n * ((4 : ℚ) ^ (2 * n))⁻¹ *
    ∑ j ∈ Finset.range (n + 1),
      (4 : ℚ) ^ j * (n.choose j : ℚ) *
        (((2 * n + 2 * j)! * j ! : ℚ) / (((n + j)! * (2 * j)! * n ! : ℚ))) *
        (((2 * n)! * j ! : ℚ) / ((n ! * (2 * j)! * (n - j)! : ℚ)))

/-- Definitional unfolding of `PaperLib.Rat.nesterenkoCoeff`. -/
theorem nesterenkoCoeff_def (n : ℕ) :
    nesterenkoCoeff n =
      8 * (-1 : ℚ) ^ n * ((4 : ℚ) ^ (2 * n))⁻¹ *
        ∑ j ∈ Finset.range (n + 1),
          (4 : ℚ) ^ j * (n.choose j : ℚ) *
            (((2 * n + 2 * j)! * j ! : ℚ) / (((n + j)! * (2 * j)! * n ! : ℚ))) *
            (((2 * n)! * j ! : ℚ) / ((n ! * (2 * j)! * (n - j)! : ℚ))) := by
  rfl

/-- Initial value `PaperLib.Rat.nesterenkoCoeff 0 = 8`. -/
@[simp, grind =]
theorem nesterenkoCoeff_zero : nesterenkoCoeff 0 = 8 := by
  simp [nesterenkoCoeff_def]

/-- The $j$-th hypergeometric term
$a_{n,j} = (-n)_j^2 (n + 1/2)_j / ((1/2)_j^2 j!)$ for Nesterenko's ${}_3F_2$ series. -/
noncomputable def catalanHypergeomTerm (n j : ℕ) : ℚ :=
  (ascPochhammer ℚ j).eval (-(n : ℚ)) ^ 2 *
    (ascPochhammer ℚ j).eval ((n : ℚ) + 1 / 2) /
    ((ascPochhammer ℚ j).eval (1 / 2 : ℚ) ^ 2 * (j ! : ℚ))

/-- Definitional unfolding of `PaperLib.Rat.catalanHypergeomTerm`. -/
theorem catalanHypergeomTerm_def (n j : ℕ) :
    catalanHypergeomTerm n j =
      (ascPochhammer ℚ j).eval (-(n : ℚ)) ^ 2 *
        (ascPochhammer ℚ j).eval ((n : ℚ) + 1 / 2) /
        ((ascPochhammer ℚ j).eval (1 / 2 : ℚ) ^ 2 * (j ! : ℚ)) := by
  rfl

/-- Constant term `PaperLib.Rat.catalanHypergeomTerm n 0 = 1`. -/
@[simp, grind =]
theorem catalanHypergeomTerm_zero (n : ℕ) : catalanHypergeomTerm n 0 = 1 := by
  simp [catalanHypergeomTerm_def]

/-- Vanishing of `PaperLib.Rat.catalanHypergeomTerm n j` beyond the termination index `n < j`. -/
theorem catalanHypergeomTerm_eq_zero_of_lt {n j : ℕ} (hnj : n < j) :
    catalanHypergeomTerm n j = 0 := by
  rw [catalanHypergeomTerm_def, ascPochhammer_eval_neg_natCast_of_lt hnj]
  simp

private lemma ascPochhammer_neg_natCast_eq {n j : ℕ} (hjn : j ≤ n) :
    (ascPochhammer ℚ j).eval (-(n : ℚ)) =
      (-1 : ℚ) ^ j * ((n ! : ℚ) / ((n - j)! : ℚ)) := by
  induction j with
  | zero => simp [div_self (by positivity : (n ! : ℚ) ≠ 0)]
  | succ j ih =>
    have hjn' : j ≤ n := Nat.le_of_succ_le hjn
    rw [ascPochhammer_succ_eval, ih hjn', pow_succ]
    have hfac : ((n - j)! : ℚ) = ((n : ℚ) - j) * ((n - (j + 1))! : ℚ) := by
      rw [show n - j = (n - (j + 1)) + 1 by omega, factorial_succ_rat, Nat.cast_sub hjn]
      push_cast; ring
    have hnj1 : (n : ℚ) - (j : ℚ) ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast (by omega : n ≠ j))
    rw [hfac]
    field_simp [hnj1]
    ring

private lemma ascPochhammer_nat_add_half_eq (n j : ℕ) :
    (ascPochhammer ℚ j).eval ((n : ℚ) + 1 / 2) =
      ((2 * n + 2 * j)! * n ! : ℚ) / ((4 : ℚ) ^ j * ((2 * n)! * (n + j)! : ℚ)) := by
  induction j with
  | zero =>
    simp only [ascPochhammer_zero, Polynomial.eval_one, mul_zero, add_zero, pow_zero, one_mul]
    rw [div_self (by positivity)]
  | succ j ih =>
    rw [ascPochhammer_succ_eval, ih, pow_succ,
      show 2 * n + 2 * (j + 1) = 2 * (n + j + 1) by omega,
      show 2 * n + 2 * j = 2 * (n + j) by omega, factorial_two_mul_succ_rat,
      ← add_assoc n j 1, factorial_succ_rat (n + j)]
    push_cast
    field_simp [show (n : ℚ) + j + 1 ≠ 0 by positivity]
    ring

/-- Strict positivity of `PaperLib.Rat.catalanHypergeomTerm n j` for `j ≤ n`. -/
theorem catalanHypergeomTerm_pos {n j : ℕ} (hjn : j ≤ n) :
    0 < catalanHypergeomTerm n j := by
  rw [catalanHypergeomTerm_def, ascPochhammer_neg_natCast_eq hjn]
  have h2 : 0 < (ascPochhammer ℚ j).eval ((n : ℚ) + 1 / 2) :=
    ascPochhammer_pos j _ (by positivity)
  have h3 : 0 < (ascPochhammer ℚ j).eval (1 / 2 : ℚ) :=
    ascPochhammer_pos j _ (by norm_num)
  have hneg : ((-1 : ℚ) ^ j * ((n ! : ℚ) / ((n - j)! : ℚ))) ^ 2 =
      ((n ! : ℚ) / ((n - j)! : ℚ)) ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm j 2, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [hneg]
  positivity

/-- Real Gamma-function representation of `PaperLib.Rat.catalanHypergeomTerm n j` for `j ≤ n`. -/
theorem catalanHypergeomTerm_eq_gamma {n j : ℕ} (hjn : j ≤ n) :
    (catalanHypergeomTerm n j : ℝ) =
      Real.Gamma (n + 1) ^ 2 * Real.Gamma (n + j + 1 / 2) * Real.Gamma (1 / 2) ^ 2 /
        (Real.Gamma ((n : ℝ) - j + 1) ^ 2 * Real.Gamma (n + 1 / 2) *
          Real.Gamma (j + 1 / 2) ^ 2 * Real.Gamma (j + 1)) := by
  rw [catalanHypergeomTerm_def]
  push_cast
  simp_rw [ascPochhammer_ratCast]
  push_cast
  have hneg : (ascPochhammer ℝ j).eval (-(n : ℝ)) ^ 2 =
      (Real.Gamma (n + 1) / Real.Gamma ((n : ℝ) - j + 1)) ^ 2 := by
    have hq := congrArg (Rat.cast : ℚ → ℝ) (ascPochhammer_neg_natCast_eq hjn)
    rw [ascPochhammer_ratCast] at hq
    push_cast at hq
    have hgnj : Real.Gamma ((n : ℝ) - j + 1) = ((n - j)! : ℝ) := by
      rw [show (n : ℝ) - j + 1 = ((n - j : ℕ) : ℝ) + 1 by rw [Nat.cast_sub hjn]]
      exact Real.Gamma_nat_eq_factorial (n - j)
    rw [hq, Real.Gamma_nat_eq_factorial n, hgnj, mul_pow, ← pow_mul, mul_comm j 2, pow_mul,
      neg_one_sq, one_pow, one_mul]
  have hnh : (ascPochhammer ℝ j).eval ((n : ℝ) + 1 / 2) =
      Real.Gamma (n + j + 1 / 2) / Real.Gamma (n + 1 / 2) := by
    rw [← Real.Gamma_add_nat_div_Gamma_eq ((n : ℝ) + 1 / 2)
        (fun k h ↦ by linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) n]),
      show (n : ℝ) + 1 / 2 + j = n + j + 1 / 2 by ring]
  have hh : (ascPochhammer ℝ j).eval (1 / 2 : ℝ) =
      Real.Gamma (j + 1 / 2) / Real.Gamma (1 / 2) := by
    rw [← Real.Gamma_add_nat_div_Gamma_eq (1 / 2 : ℝ)
        (fun k h ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]),
      show (1 / 2 : ℝ) + j = j + 1 / 2 by ring]
  rw [hneg, hnh, hh, (Real.Gamma_nat_eq_factorial j).symm]
  have h1 : Real.Gamma ((n : ℝ) - j + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by have : (j : ℝ) ≤ n := Nat.cast_le.mpr hjn; linarith)).ne'
  have h2 : Real.Gamma ((n : ℝ) + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have h3 : Real.Gamma ((j : ℝ) + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have h4 : Real.Gamma (1 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have h5 : Real.Gamma ((j : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp [h1, h2, h3, h4, h5]

/-- Nesterenko's terminating hypergeometric sum
$F_n = \sum_{j=0}^n \frac{(-n)_j^2 (n + 1/2)_j}{(1/2)_j^2 j!}$. -/
noncomputable def catalanHypergeom (n : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (n + 1), catalanHypergeomTerm n j

/-- Definitional unfolding of `PaperLib.Rat.catalanHypergeom`. -/
theorem catalanHypergeom_def (n : ℕ) :
    catalanHypergeom n = ∑ j ∈ Finset.range (n + 1), catalanHypergeomTerm n j := by
  rfl

/-- Initial value `PaperLib.Rat.catalanHypergeom 0 = 1`. -/
@[simp, grind =]
theorem catalanHypergeom_zero : catalanHypergeom 0 = 1 := by
  simp [catalanHypergeom_def]

/-- Strict positivity `0 < PaperLib.Rat.catalanHypergeom n`. -/
theorem catalanHypergeom_pos (n : ℕ) : 0 < catalanHypergeom n := by
  rw [catalanHypergeom_def]
  exact Finset.sum_pos
    (fun j hj ↦ catalanHypergeomTerm_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩

/-- Nesterenko's hypergeometric formula
$u_n = 8 (-1)^n 4^{-2n} \binom{2n}{n}^2 F_n$. -/
theorem nesterenkoCoeff_eq_catalanHypergeom (n : ℕ) :
    nesterenkoCoeff n =
      8 * (-1 : ℚ) ^ n * ((4 : ℚ) ^ (2 * n))⁻¹ * ((2 * n).choose n : ℚ) ^ 2 *
        catalanHypergeom n := by
  rw [nesterenkoCoeff_def, catalanHypergeom_def, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hhalf := ascPochhammer_nat_add_half_eq 0 j
  simp only [Nat.cast_zero, zero_add, Nat.mul_zero, Nat.factorial_zero, Nat.cast_one, mul_one,
    one_mul] at hhalf
  rw [catalanHypergeomTerm_def, ascPochhammer_neg_natCast_eq hjn, ascPochhammer_nat_add_half_eq n j,
    hhalf, choose_rat_eq_factorial hjn, choose_rat_eq_factorial (by omega : n ≤ 2 * n),
    show 2 * n - n = n by omega]
  have hneg : ((-1 : ℚ) ^ j * ((n ! : ℚ) / ((n - j)! : ℚ))) ^ 2 =
      ((n ! : ℚ) / ((n - j)! : ℚ)) ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm j 2, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [hneg]
  field_simp

/-- Nonvanishing of Nesterenko's coefficient `PaperLib.Rat.nesterenkoCoeff n ≠ 0`. -/
theorem nesterenkoCoeff_ne_zero (n : ℕ) : nesterenkoCoeff n ≠ 0 := by
  rw [nesterenkoCoeff_eq_catalanHypergeom]
  have hpos_ch : 0 < ((2 * n).choose n : ℚ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hpos_F : 0 < catalanHypergeom n := catalanHypergeom_pos n
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero n
    (by norm_num))) (by positivity)) (pow_ne_zero 2 hpos_ch.ne')) hpos_F.ne'

/-- Exact sign positivity `0 < (-1) ^ n * PaperLib.Rat.nesterenkoCoeff n`. -/
theorem neg_one_pow_mul_nesterenkoCoeff_pos (n : ℕ) :
    0 < (-1 : ℚ) ^ n * nesterenkoCoeff n := by
  rw [nesterenkoCoeff_eq_catalanHypergeom]
  have h1 : (-1 : ℚ) ^ n * (-1 : ℚ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have heq : (-1 : ℚ) ^ n *
      (8 * (-1 : ℚ) ^ n * ((4 : ℚ) ^ (2 * n))⁻¹ * ((2 * n).choose n : ℚ) ^ 2 *
        catalanHypergeom n) =
      8 * ((4 : ℚ) ^ (2 * n))⁻¹ * ((2 * n).choose n : ℚ) ^ 2 * catalanHypergeom n := by
    linear_combination
      (8 * ((4 : ℚ) ^ (2 * n))⁻¹ * ((2 * n).choose n : ℚ) ^ 2 * catalanHypergeom n) * h1
  rw [heq]
  have hpos_ch : 0 < ((2 * n).choose n : ℚ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hpos_F : 0 < catalanHypergeom n := catalanHypergeom_pos n
  positivity

end NesterenkoHypergeom

section LagrangeAndRecurrences

/-- Lagrange partial-fraction coefficient
$c_{n,\ell} = (-1)^{n+\ell} \binom{n}{\ell} 4^{-n}
\frac{(2n + 2\ell)! \, \ell!}{(n + \ell)! (2\ell)! \, n!}$. -/
def nesterenkoLagrange (n l : ℕ) : ℚ :=
  (-1 : ℚ) ^ (n + l) * (n.choose l : ℚ) * ((4 : ℚ) ^ n)⁻¹ *
    (((2 * n + 2 * l)! * l ! : ℚ) / (((n + l)! * (2 * l)! * n ! : ℚ)))

/-- Definitional unfolding of `PaperLib.Rat.nesterenkoLagrange`. -/
theorem nesterenkoLagrange_def (n l : ℕ) :
    nesterenkoLagrange n l =
      (-1 : ℚ) ^ (n + l) * (n.choose l : ℚ) * ((4 : ℚ) ^ n)⁻¹ *
        (((2 * n + 2 * l)! * l ! : ℚ) / (((n + l)! * (2 * l)! * n ! : ℚ))) := by
  rfl

/-- Initial value `PaperLib.Rat.nesterenkoLagrange 0 0 = 1`. -/
@[simp, grind =]
theorem nesterenkoLagrange_zero_zero : nesterenkoLagrange 0 0 = 1 := by
  simp [nesterenkoLagrange_def]

/-- Vanishing of `PaperLib.Rat.nesterenkoLagrange n l` when `n < l`. -/
theorem nesterenkoLagrange_eq_zero_of_lt {n l : ℕ} (hnl : n < l) :
    nesterenkoLagrange n l = 0 := by
  simp [nesterenkoLagrange_def, Nat.choose_eq_zero_of_lt hnl]

/-- Recursive rational sequence $g_{n,\ell}$ giving the $G$-coefficient in
$I_{n,\ell} = g_{n,\ell} G - r_{n,\ell}$. -/
def nesterenkoG : ℕ → ℕ → ℚ
  | 0, 0 => 8
  | 0, _ + 1 => 0
  | n + 1, 0 => (2 * (n : ℚ) + 1) / (2 * (n : ℚ) + 2) * nesterenkoG n 0
  | n + 1, l + 1 => nesterenkoG n (l + 1) - nesterenkoG n l

/-- Base value `PaperLib.Rat.nesterenkoG 0 0 = 8`. -/
@[simp, grind =]
theorem nesterenkoG_zero_zero : nesterenkoG 0 0 = 8 := by rfl

/-- Boundary vanishing `PaperLib.Rat.nesterenkoG 0 (l + 1) = 0`. -/
@[simp, grind =]
theorem nesterenkoG_zero_succ (l : ℕ) : nesterenkoG 0 (l + 1) = 0 := by rfl

/-- Left-column recurrence `PaperLib.Rat.nesterenkoG (n + 1) 0`. -/
@[simp, grind =]
theorem nesterenkoG_succ_zero (n : ℕ) :
    nesterenkoG (n + 1) 0 = (2 * (n : ℚ) + 1) / (2 * (n : ℚ) + 2) * nesterenkoG n 0 := by rfl

/-- Difference recurrence `PaperLib.Rat.nesterenkoG (n + 1) (l + 1)`. -/
@[simp, grind =]
theorem nesterenkoG_succ_succ (n l : ℕ) :
    nesterenkoG (n + 1) (l + 1) = nesterenkoG n (l + 1) - nesterenkoG n l := by rfl

/-- Vanishing of `PaperLib.Rat.nesterenkoG n l` for `n < l`. -/
theorem nesterenkoG_eq_zero_of_lt : ∀ {n l : ℕ}, n < l → nesterenkoG n l = 0
  | 0, 0, h => by omega
  | 0, l + 1, _ => nesterenkoG_zero_succ l
  | _ + 1, 0, h => by omega
  | n + 1, l + 1, h => by
    rw [nesterenkoG_succ_succ, nesterenkoG_eq_zero_of_lt (by omega),
      nesterenkoG_eq_zero_of_lt (by omega), sub_zero]

/-- Closed-form formula for `PaperLib.Rat.nesterenkoG n l` when `l ≤ n`:
$g_{n,\ell} = (-1)^\ell 8 \cdot 4^{-(n - \ell)} \frac{(2n)! \, \ell!}{n! (2\ell)! (n - \ell)!}$. -/
theorem nesterenkoG_eq {n l : ℕ} (hln : l ≤ n) :
    nesterenkoG n l =
      (-1 : ℚ) ^ l * 8 * ((4 : ℚ) ^ (n - l))⁻¹ *
        (((2 * n)! * l ! : ℚ) / ((n ! * (2 * l)! * (n - l)! : ℚ))) := by
  induction n generalizing l with
  | zero =>
    obtain rfl : l = 0 := by omega
    simp
  | succ n ih =>
    cases l with
    | zero =>
      rw [nesterenkoG_succ_zero, ih (Nat.zero_le n)]
      simp only [pow_zero, one_mul, Nat.sub_zero, Nat.factorial_zero, Nat.cast_one, mul_one]
      rw [factorial_two_mul_succ_rat, factorial_succ_rat, pow_succ]
      field_simp; ring
    | succ l =>
      have hln' : l ≤ n := Nat.succ_le_succ_iff.mp hln
      rcases eq_or_lt_of_le hln' with rfl | hlt
      · rw [nesterenkoG_succ_succ, nesterenkoG_eq_zero_of_lt (Nat.lt_succ_self l),
          ih le_rfl, zero_sub]
        simp only [Nat.sub_self, pow_zero, inv_one, mul_one, Nat.factorial_zero, Nat.cast_one,
          pow_succ]
        field_simp
      · have hnlf : ((n - l)! : ℚ) = (((n - (l + 1) : ℕ) : ℚ) + 1) * ((n - (l + 1))! : ℚ) := by
          rw [show n - l = (n - (l + 1)) + 1 by omega, factorial_succ_rat]
        have hpow : (4 : ℚ) ^ (n - l) = 4 * (4 : ℚ) ^ (n - (l + 1)) := by
          rw [show n - l = (n - (l + 1)) + 1 by omega, pow_succ']
        rw [nesterenkoG_succ_succ, ih (hlt : l + 1 ≤ n), ih hln', Nat.add_sub_add_right,
          factorial_two_mul_succ_rat n, factorial_two_mul_succ_rat l, factorial_succ_rat n,
          factorial_succ_rat l, hnlf, hpow, pow_succ]
        have hsub : ((n - (l + 1) : ℕ) : ℚ) = (n : ℚ) - (l : ℚ) - 1 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        field_simp
        rw [hsub]
        ring

/-- Identity $\sum_{\ell=0}^n c_{n,\ell} g_{n,\ell} = u_n$. -/
theorem sum_nesterenkoLagrange_mul_nesterenkoG (n : ℕ) :
    ∑ l ∈ Finset.range (n + 1), nesterenkoLagrange n l * nesterenkoG n l = nesterenkoCoeff n := by
  rw [nesterenkoCoeff_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  rw [nesterenkoLagrange_def, nesterenkoG_eq hln]
  have hpow4 : ((4 : ℚ) ^ (2 * n))⁻¹ * (4 : ℚ) ^ l =
      ((4 : ℚ) ^ n)⁻¹ * ((4 : ℚ) ^ (n - l))⁻¹ := by
    rw [show 2 * n = n + (l + (n - l)) by omega, pow_add, pow_add]
    field_simp
  have hsign : (-1 : ℚ) ^ (n + l) * (-1 : ℚ) ^ l = (-1 : ℚ) ^ n := by
    rw [pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
  calc (-1 : ℚ) ^ (n + l) * (n.choose l : ℚ) * ((4 : ℚ) ^ n)⁻¹ *
        (((2 * n + 2 * l)! * l ! : ℚ) / ((n + l)! * (2 * l)! * n ! : ℚ)) *
        ((-1 : ℚ) ^ l * 8 * ((4 : ℚ) ^ (n - l))⁻¹ *
          (((2 * n)! * l ! : ℚ) / (n ! * (2 * l)! * (n - l)! : ℚ)))
      = 8 * ((-1 : ℚ) ^ (n + l) * (-1 : ℚ) ^ l) * (((4 : ℚ) ^ n)⁻¹ * ((4 : ℚ) ^ (n - l))⁻¹) *
          (n.choose l : ℚ) *
          (((2 * n + 2 * l)! * l ! : ℚ) / ((n + l)! * (2 * l)! * n ! : ℚ)) *
          (((2 * n)! * l ! : ℚ) / (n ! * (2 * l)! * (n - l)! : ℚ)) := by ring
    _ = _ := by rw [hsign, ← hpow4]; ring

/-- Recursive rational sequence $r_{n,\ell}$ giving the constant term in
$I_{n,\ell} = g_{n,\ell} G - r_{n,\ell}$. -/
def nesterenkoR : ℕ → ℕ → ℚ
  | 0, 0 => 0
  | 0, 1 => -4
  | 0, l + 2 =>
    (2 * (l : ℚ) + 2) / (2 * (l : ℚ) + 3) * nesterenkoR 0 (l + 1) -
      4 / ((2 * (l : ℚ) + 3) ^ 2)
  | n + 1, 0 =>
    (2 * (n : ℚ) + 1) / (2 * (n : ℚ) + 2) * nesterenkoR n 0 +
      4 / ((2 * (n : ℚ) + 2) * (2 * (n : ℚ) + 1))
  | n + 1, l + 1 =>
    nesterenkoR n (l + 1) - nesterenkoR n l -
      4 / ((2 * (n : ℚ) + 1) * (2 * (l : ℚ) + 1))

/-- Base value `PaperLib.Rat.nesterenkoR 0 0 = 0`. -/
@[simp, grind =]
theorem nesterenkoR_zero_zero : nesterenkoR 0 0 = 0 := by simp [nesterenkoR]

/-- Initial step `PaperLib.Rat.nesterenkoR 0 1 = -4`. -/
@[simp, grind =]
theorem nesterenkoR_zero_one : nesterenkoR 0 1 = -4 := by simp [nesterenkoR]

/-- Row-zero recurrence `PaperLib.Rat.nesterenkoR 0 (l + 2)`. -/
@[simp, grind =]
theorem nesterenkoR_zero_add_two (l : ℕ) :
    nesterenkoR 0 (l + 2) =
      (2 * (l : ℚ) + 2) / (2 * (l : ℚ) + 3) * nesterenkoR 0 (l + 1) -
        4 / ((2 * (l : ℚ) + 3) ^ 2) := by
  simp [nesterenkoR]

/-- Column-zero recurrence `PaperLib.Rat.nesterenkoR (n + 1) 0`. -/
@[simp, grind =]
theorem nesterenkoR_succ_zero (n : ℕ) :
    nesterenkoR (n + 1) 0 =
      (2 * (n : ℚ) + 1) / (2 * (n : ℚ) + 2) * nesterenkoR n 0 +
        4 / ((2 * (n : ℚ) + 2) * (2 * (n : ℚ) + 1)) := by
  simp [nesterenkoR]

/-- Two-dimensional difference recurrence `PaperLib.Rat.nesterenkoR (n + 1) (l + 1)`. -/
@[simp, grind =]
theorem nesterenkoR_succ_succ (n l : ℕ) :
    nesterenkoR (n + 1) (l + 1) =
      nesterenkoR n (l + 1) - nesterenkoR n l -
        4 / ((2 * (n : ℚ) + 1) * (2 * (l : ℚ) + 1)) := by
  simp [nesterenkoR]

/-- Rational constant term $v_n = \sum_{\ell=0}^n c_{n,\ell} r_{n,\ell}$ in the linear form
$J_n = u_n G - v_n$. -/
def nesterenkoConstTerm (n : ℕ) : ℚ :=
  ∑ l ∈ Finset.range (n + 1), nesterenkoLagrange n l * nesterenkoR n l

/-- Definitional unfolding of `PaperLib.Rat.nesterenkoConstTerm`. -/
theorem nesterenkoConstTerm_def (n : ℕ) :
    nesterenkoConstTerm n =
      ∑ l ∈ Finset.range (n + 1), nesterenkoLagrange n l * nesterenkoR n l := by
  rfl

/-- Initial value `PaperLib.Rat.nesterenkoConstTerm 0 = 0`. -/
@[simp, grind =]
theorem nesterenkoConstTerm_zero : nesterenkoConstTerm 0 = 0 := by
  simp [nesterenkoConstTerm_def]

end LagrangeAndRecurrences

end Rat

namespace Real

section IntegralDef

private lemma ae_eq_Ioo_prod_Icc :
    (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 : Set (ℝ × ℝ)) =ᵐ[volume]
      Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
  rw [ae_eq_set]
  refine ⟨?_, ?_⟩
  · rw [Set.sdiff_eq_empty.mpr (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)]
    exact measure_empty
  · have hsub : (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) \
        (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) ⊆
        ({0, 1} ×ˢ Set.Icc (0 : ℝ) 1) ∪ (Set.Icc (0 : ℝ) 1 ×ˢ {0, 1}) := by
      rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, hnot⟩
      by_cases hx01 : x ∈ ({0, 1} : Set ℝ)
      · exact Or.inl ⟨hx01, hy⟩
      · refine Or.inr ⟨hx, ?_⟩
        by_contra hy01
        exact hnot ⟨⟨lt_of_le_of_ne hx.1 (fun h ↦ hx01 (Or.inl h.symm)),
          lt_of_le_of_ne hx.2 (fun h ↦ hx01 (Or.inr h))⟩,
          ⟨lt_of_le_of_ne hy.1 (fun h ↦ hy01 (Or.inl h.symm)),
          lt_of_le_of_ne hy.2 (fun h ↦ hy01 (Or.inr h))⟩⟩
    have h01 : volume ({0, 1} : Set ℝ) = 0 := (Set.toFinite ({0, 1} : Set ℝ)).measure_zero volume
    refine measure_mono_null hsub ?_
    rw [measure_union_null_iff, Measure.volume_eq_prod ℝ ℝ]
    simp [Measure.prod_prod, h01]

private lemma rivoalZudilinIntegrand_eqOn_rpow (n : ℕ) :
    Set.EqOn
      (fun p : ℝ × ℝ ↦ rivoalZudilinKernel p.1 p.2 ^ n *
        (Real.sqrt (p.1 * (1 - p.2)) * (1 - p.1 * p.2))⁻¹)
      (fun p : ℝ × ℝ ↦ p.1 ^ ((n : ℝ) - 1 / 2) * p.2 ^ n * (1 - p.1) ^ n *
        (1 - p.2) ^ ((n : ℝ) - 1 / 2) / (1 - p.1 * p.2) ^ (n + 1))
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := by
  intro p hp
  have hx0 : 0 < p.1 := hp.1.1
  have h1y : 0 < 1 - p.2 := sub_pos.mpr hp.2.2
  dsimp only
  rw [rivoalZudilinKernel_def, div_pow, mul_pow, mul_pow, mul_pow,
    Real.sqrt_mul hx0.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    Real.rpow_sub hx0, Real.rpow_sub h1y, Real.rpow_natCast, Real.rpow_natCast]
  have h1 : (p.1 ^ (1 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
  have h2 : ((1 - p.2) ^ (1 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos h1y _).ne'
  have h3 : (1 - p.1 * p.2) ≠ 0 := by nlinarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
  rw [pow_succ]
  field_simp [h1, h2, h3]

/-- The $n$-th Rivoal–Zudilin integral
$J_n = \int_{[0, 1]^2} \psi(x, y)^n \bigl(\sqrt{x(1 - y)}(1 - xy)\bigr)^{-1} \, dx \, dy$. -/
noncomputable def rivoalZudilinIntegral (n : ℕ) : ℝ :=
  ∫ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
    rivoalZudilinKernel p.1 p.2 ^ n *
      (Real.sqrt (p.1 * (1 - p.2)) * (1 - p.1 * p.2))⁻¹

/-- Definitional unfolding of `PaperLib.Real.rivoalZudilinIntegral`. -/
theorem rivoalZudilinIntegral_def (n : ℕ) :
    rivoalZudilinIntegral n =
      ∫ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
        rivoalZudilinKernel p.1 p.2 ^ n *
          (Real.sqrt (p.1 * (1 - p.2)) * (1 - p.1 * p.2))⁻¹ := by
  rfl

/-- Integrability of the $n$-th Rivoal–Zudilin integrand on `[0, 1] × [0, 1]`. -/
theorem integrableOn_rivoalZudilinIntegrand (n : ℕ) :
    MeasureTheory.IntegrableOn
      (fun p : ℝ × ℝ ↦
        rivoalZudilinKernel p.1 p.2 ^ n *
          (Real.sqrt (p.1 * (1 - p.2)) * (1 - p.1 * p.2))⁻¹)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ rivoalZudilinKernel p.1 p.2 ^ n)
      (volume.restrict (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) :=
    (continuousOn_rivoalZudilinKernel.pow n).aestronglyMeasurable
      (measurableSet_Icc.prod measurableSet_Icc)
  refine integrableOn_double_catalan_kernel.bdd_mul (c := (1 / 4 : ℝ) ^ n) hmeas ?_
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
  have hnn : 0 ≤ rivoalZudilinKernel p.1 p.2 := rivoalZudilinKernel_nonneg hp.1 hp.2
  rw [Real.norm_of_nonneg (pow_nonneg hnn n)]
  exact pow_le_pow_left₀ hnn (rivoalZudilinKernel_le_one_fourth hp.1 hp.2) n

/-- Base identity
`PaperLib.Real.rivoalZudilinIntegral 0 = 8 * PaperLib.DirichletBeta.catalanConstant`. -/
@[simp, grind =]
theorem rivoalZudilinIntegral_zero :
    rivoalZudilinIntegral 0 = 8 * PaperLib.DirichletBeta.catalanConstant := by
  rw [rivoalZudilinIntegral_def]
  simp only [pow_zero, one_mul]
  exact DirichletBeta.integral_double_catalan_kernel_eq_eight_mul_catalanConstant

/-- Strict positivity `0 < PaperLib.Real.rivoalZudilinIntegral n` for every `n : ℕ`. -/
theorem rivoalZudilinIntegral_pos (n : ℕ) : 0 < rivoalZudilinIntegral n := by
  rw [rivoalZudilinIntegral_def]
  have hS : MeasurableSet (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    measurableSet_Icc.prod measurableSet_Icc
  have h_nn : 0 ≤ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)]
      (fun p : ℝ × ℝ ↦ rivoalZudilinKernel p.1 p.2 ^ n *
        (Real.sqrt (p.1 * (1 - p.2)) * (1 - p.1 * p.2))⁻¹) := by
    filter_upwards [ae_restrict_mem hS] with p hp
    exact mul_nonneg (pow_nonneg (rivoalZudilinKernel_nonneg hp.1 hp.2) n)
      (inv_nonneg.mpr (mul_nonneg (Real.sqrt_nonneg _)
        (sub_nonneg.mpr (by nlinarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]))))
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae h_nn
    (integrableOn_rivoalZudilinIntegrand n)]
  have hsub : Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 ⊆
      Function.support (fun p : ℝ × ℝ ↦ rivoalZudilinKernel p.1 p.2 ^ n *
        (Real.sqrt (p.1 * (1 - p.2)) * (1 - p.1 * p.2))⁻¹) ∩
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
    intro p hp
    refine ⟨?_, Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hp⟩
    have h1xy : 0 < 1 - p.1 * p.2 := by nlinarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
    have hpsi : 0 < rivoalZudilinKernel p.1 p.2 := by
      rw [rivoalZudilinKernel_def]
      exact div_pos (mul_pos (mul_pos (mul_pos hp.1.1 hp.2.1) (sub_pos.mpr hp.1.2))
        (sub_pos.mpr hp.2.2)) h1xy
    have hker : 0 < (Real.sqrt (p.1 * (1 - p.2)) * (1 - p.1 * p.2))⁻¹ :=
      inv_pos.mpr (mul_pos (Real.sqrt_pos.mpr (mul_pos hp.1.1 (sub_pos.mpr hp.2.2))) h1xy)
    exact (mul_pos (pow_pos hpsi n) hker).ne'
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one,
    one_mul]
  exact zero_lt_one

/-- Explicit real-power form of `PaperLib.Real.rivoalZudilinIntegral n` on `[0, 1] × [0, 1]`. -/
theorem rivoalZudilinIntegral_eq_rpow (n : ℕ) :
    rivoalZudilinIntegral n =
      ∫ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
        p.1 ^ ((n : ℝ) - 1 / 2) * p.2 ^ n * (1 - p.1) ^ n *
          (1 - p.2) ^ ((n : ℝ) - 1 / 2) / (1 - p.1 * p.2) ^ (n + 1) := by
  rw [rivoalZudilinIntegral_def, ← setIntegral_congr_set ae_eq_Ioo_prod_Icc]
  symm
  rw [← setIntegral_congr_set ae_eq_Ioo_prod_Icc]
  symm
  exact setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
    (rivoalZudilinIntegrand_eqOn_rpow n)

end IntegralDef

section SeriesAndPartialFraction

private lemma prod_range_add_one_mul_factorial (n k : ℕ) :
    ((k + n).choose n : ℝ) * (n ! : ℝ) = ∏ i ∈ Finset.range n, ((k : ℝ) + (i : ℝ) + 1) := by
  have hfac : ∀ m : ℕ, ((k + m)! : ℝ) = (k ! : ℝ) * ∏ i ∈ Finset.range m, ((k : ℝ) + i + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, ← add_assoc, Nat.factorial_succ, Nat.cast_mul, ih]
      push_cast; ring
  have h := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ k + n)
  rw [Nat.add_sub_cancel] at h
  have h' : ((k + n).choose n : ℝ) * (n ! : ℝ) * (k ! : ℝ) = ((k + n)! : ℝ) := by exact_mod_cast h
  rw [hfac n] at h'
  exact mul_right_cancel₀ (by positivity : (k ! : ℝ) ≠ 0) (by linear_combination h')

private lemma beta_nat_add_one_right {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ProbabilityTheory.beta a ((n : ℝ) + 1) =
      (n ! : ℝ) / ∏ l ∈ Finset.range (n + 1), (a + l) := by
  induction n with
  | zero => simp [ProbabilityTheory.beta_one_right ha]
  | succ n ih =>
    rw [Finset.prod_range_succ, ProbabilityTheory.beta_comm a ((n + 1 : ℕ) + 1 : ℝ)]
    have hstep := ProbabilityTheory.beta_add_one_left (a := (n : ℝ) + 1) (b := a)
      (by positivity) (by positivity)
    push_cast
    rw [hstep, ProbabilityTheory.beta_comm ((n : ℝ) + 1) a, ih, Nat.factorial_succ]
    push_cast
    have h1 : (∏ l ∈ Finset.range (n + 1), (a + (l : ℝ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun l _ ↦ by positivity
    field_simp [h1, show a + ((n : ℝ) + 1) ≠ 0 by positivity]
    ring

private lemma beta_nat_add_half_eq_factorial (k : ℕ) :
    ProbabilityTheory.beta ((k : ℝ) + 1) (1 / 2) =
      2 * (4 : ℝ) ^ k * (k ! : ℝ) ^ 2 / ((2 * k + 1)! : ℝ) := by
  rw [ProbabilityTheory.beta, Real.Gamma_nat_eq_factorial k, Real.Gamma_one_half_eq,
    show ((k : ℝ) + 1) + 1 / 2 = ((k + 1 : ℕ) : ℝ) + 1 / 2 by push_cast; ring,
    Real.Gamma_nat_add_half_eq_factorial (k + 1)]
  have hfac : ((2 * (k + 1))! : ℝ) = (2 * (k : ℝ) + 2) * ((2 * k + 1)! : ℝ) := by
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ]; push_cast; ring
  have hkf : ((k + 1)! : ℝ) = ((k : ℝ) + 1) * (k ! : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [hfac, hkf, pow_succ]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hpi]
  ring

private lemma beta_nat_add_half_eq_centralBinomHalf (k : ℕ) :
    ProbabilityTheory.beta ((k : ℝ) + 1) (1 / 2) =
      2 / ((2 * (k : ℝ) + 1) * Real.centralBinomHalf k) := by
  rw [beta_nat_add_half_eq_factorial, Real.centralBinomHalf_def, Nat.centralBinom_eq_two_mul_choose]
  have h := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ 2 * k)
  rw [show 2 * k - k = k by omega] at h
  have hch : (((2 * k).choose k : ℝ) * (k ! : ℝ) * (k ! : ℝ)) = ((2 * k)! : ℝ) := by
    exact_mod_cast h
  have hfac : ((2 * k + 1)! : ℝ) = (2 * (k : ℝ) + 1) * ((2 * k)! : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [hfac, ← hch]
  have h2 : (((2 * k).choose k : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  field_simp [h2]

private lemma setLIntegral_Ioo_beta (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (a - 1) * (1 - t) ^ (b - 1)) =
      ENNReal.ofReal (ProbabilityTheory.beta a b) := by
  have hint := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha hb
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩)
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (b - 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    TauCeti.integral_rpow_mul_one_sub_rpow ha hb]

private noncomputable def rivoalZudilinSeriesTerm (n k : ℕ) : ℝ :=
  (∏ i ∈ Finset.range n, ((k : ℝ) + i + 1)) /
    (∏ l ∈ Finset.range (n + 1), ((k : ℝ) + n + l + 1 / 2)) *
    ProbabilityTheory.beta ((k : ℝ) + n + 1) ((n : ℝ) + 1 / 2)

private lemma rivoalZudilinIntegral_eq_tsum_seriesTerm (n : ℕ) :
    rivoalZudilinIntegral n = ∑' k : ℕ, rivoalZudilinSeriesTerm n k := by
  let f : ℝ × ℝ → ℝ := fun p ↦
    p.1 ^ ((n : ℝ) - 1 / 2) * p.2 ^ n * (1 - p.1) ^ n *
      (1 - p.2) ^ ((n : ℝ) - 1 / 2) / (1 - p.1 * p.2) ^ (n + 1)
  have hf_int : IntegrableOn f (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) :=
    ((integrableOn_rivoalZudilinIntegrand n).congr_set_ae ae_eq_Ioo_prod_Icc).congr_fun
      (rivoalZudilinIntegrand_eqOn_rpow n) (measurableSet_Ioo.prod measurableSet_Ioo)
  have hf_nn : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)] f := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
    have h1x : 0 ≤ 1 - p.1 := sub_nonneg.mpr hp.1.2.le
    have h1y : 0 ≤ 1 - p.2 := sub_nonneg.mpr hp.2.2.le
    have h1xy : 0 ≤ 1 - p.1 * p.2 := sub_nonneg.mpr (by nlinarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2])
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (Real.rpow_nonneg hp.1.1.le _) (pow_nonneg hp.2.1.le n)) (pow_nonneg h1x n))
      (Real.rpow_nonneg h1y _)) (pow_nonneg h1xy (n + 1))
  have hl_eq : ENNReal.ofReal (rivoalZudilinIntegral n) =
      ∫⁻ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (f p) := by
    rw [rivoalZudilinIntegral_eq_rpow, ← setIntegral_congr_set ae_eq_Ioo_prod_Icc]
    exact ofReal_integral_eq_lintegral_ofReal hf_int hf_nn
  let term : ℕ → ℝ × ℝ → ℝ≥0∞ := fun k p ↦
    ENNReal.ofReal ((k + n).choose n : ℝ) *
      ENNReal.ofReal (p.1 ^ (((k : ℝ) + n + 1 / 2) - 1) * (1 - p.1) ^ (((n : ℝ) + 1) - 1)) *
      ENNReal.ofReal (p.2 ^ (((k : ℝ) + n + 1) - 1) * (1 - p.2) ^ (((n : ℝ) + 1 / 2) - 1))
  have hpoint : ∀ p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (f p) = ∑' k : ℕ, term k p := fun p hp ↦ by
    have hxy : ‖p.1 * p.2‖ < 1 := by
      rw [Real.norm_of_nonneg (mul_nonneg hp.1.1.le hp.2.1.le)]
      nlinarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
    have hpref : f p =
        (p.1 ^ ((n : ℝ) - 1 / 2) * p.2 ^ n * (1 - p.1) ^ n * (1 - p.2) ^ ((n : ℝ) - 1 / 2)) *
          (1 / (1 - p.1 * p.2) ^ (n + 1)) := by dsimp [f]; ring
    have hsum_r := (hasSum_choose_mul_geometric_of_norm_lt_one n hxy).mul_left
      (p.1 ^ ((n : ℝ) - 1 / 2) * p.2 ^ n * (1 - p.1) ^ n * (1 - p.2) ^ ((n : ℝ) - 1 / 2))
    rw [← hpref] at hsum_r
    have h1x : 0 ≤ 1 - p.1 := sub_nonneg.mpr hp.1.2.le
    have h1y : 0 ≤ 1 - p.2 := sub_nonneg.mpr hp.2.2.le
    have hterm_nn : ∀ k : ℕ, 0 ≤
        (p.1 ^ ((n : ℝ) - 1 / 2) * p.2 ^ n * (1 - p.1) ^ n * (1 - p.2) ^ ((n : ℝ) - 1 / 2)) *
          (((k + n).choose n : ℝ) * (p.1 * p.2) ^ k) := fun k ↦
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hp.1.1.le _)
        (pow_nonneg hp.2.1.le n)) (pow_nonneg h1x n)) (Real.rpow_nonneg h1y _))
        (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (mul_nonneg hp.1.1.le hp.2.1.le) k))
    rw [← hsum_r.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hterm_nn hsum_r.summable]
    refine tsum_congr fun k ↦ ?_
    have hax : 0 ≤ p.1 ^ (((k : ℝ) + n + 1 / 2) - 1) * (1 - p.1) ^ (((n : ℝ) + 1) - 1) :=
      mul_nonneg (Real.rpow_nonneg hp.1.1.le _) (Real.rpow_nonneg h1x _)
    dsimp [term]
    rw [← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) hax)]
    congr 1
    rw [mul_pow, ← Real.rpow_natCast p.1 k,
      show (((k : ℝ) + n + 1 / 2) - 1) = ((n : ℝ) - 1 / 2) + k by ring,
      Real.rpow_add hp.1.1, show ((n : ℝ) + 1) - 1 = (n : ℝ) by ring,
      Real.rpow_natCast (1 - p.1) n,
      show ((k : ℝ) + n + 1) - 1 = ((n + k : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast p.2 (n + k), pow_add, show ((n : ℝ) + 1 / 2) - 1 = (n : ℝ) - 1 / 2 by ring]
    ring
  have htsum_l : ENNReal.ofReal (rivoalZudilinIntegral n) =
      ∑' k : ℕ, ENNReal.ofReal (rivoalZudilinSeriesTerm n k) := by
    rw [hl_eq, setLIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) hpoint,
      Measure.volume_eq_prod ℝ ℝ,
      lintegral_tsum fun k ↦ (by fun_prop : Measurable (term k)).aemeasurable]
    refine tsum_congr fun k ↦ ?_
    rw [setLIntegral_prod _ (by fun_prop : Measurable (term k)).aemeasurable]
    have hsplit : ∀ x : ℝ, (∫⁻ y in Set.Ioo (0 : ℝ) 1, term k (x, y)) =
        ENNReal.ofReal ((k + n).choose n : ℝ) *
          ENNReal.ofReal (x ^ (((k : ℝ) + n + 1 / 2) - 1) * (1 - x) ^ (((n : ℝ) + 1) - 1)) *
          ∫⁻ y in Set.Ioo (0 : ℝ) 1,
            ENNReal.ofReal (y ^ (((k : ℝ) + n + 1) - 1) * (1 - y) ^ (((n : ℝ) + 1 / 2) - 1)) := by
      intro x
      dsimp [term]
      have hmy : Measurable fun y : ℝ ↦
          ENNReal.ofReal (y ^ (((k : ℝ) + n + 1) - 1) * (1 - y) ^ (((n : ℝ) + 1 / 2) - 1)) := by
        fun_prop
      exact lintegral_const_mul _ hmy
    simp_rw [hsplit]
    have hm1 : Measurable fun x : ℝ ↦
        ENNReal.ofReal ((k + n).choose n : ℝ) *
          ENNReal.ofReal (x ^ (((k : ℝ) + n + 1 / 2) - 1) * (1 - x) ^ (((n : ℝ) + 1) - 1)) := by
      fun_prop
    have hm2 : Measurable fun x : ℝ ↦
        ENNReal.ofReal (x ^ (((k : ℝ) + n + 1 / 2) - 1) * (1 - x) ^ (((n : ℝ) + 1) - 1)) := by
      fun_prop
    rw [lintegral_mul_const _ hm1, lintegral_const_mul _ hm2,
      setLIntegral_Ioo_beta ((k : ℝ) + n + 1 / 2) ((n : ℝ) + 1) (by positivity) (by positivity),
      setLIntegral_Ioo_beta ((k : ℝ) + n + 1) ((n : ℝ) + 1 / 2) (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _)
        (ProbabilityTheory.beta_pos (by positivity) (by positivity)).le)]
    congr 1
    have hden : ∏ l ∈ Finset.range (n + 1), ((k : ℝ) + n + 1 / 2 + l) =
        ∏ l ∈ Finset.range (n + 1), ((k : ℝ) + n + l + 1 / 2) :=
      Finset.prod_congr rfl fun l _ ↦ by ring
    rw [beta_nat_add_one_right (by positivity) n, rivoalZudilinSeriesTerm, hden,
      mul_div_assoc', prod_range_add_one_mul_factorial]
  have ha_nn : ∀ k : ℕ, 0 ≤ rivoalZudilinSeriesTerm n k := fun k ↦
    mul_nonneg (div_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity)
      (Finset.prod_nonneg fun _ _ ↦ by positivity))
      (ProbabilityTheory.beta_pos (by positivity) (by positivity)).le
  let b : ℕ → ℝ≥0 := fun k ↦ ⟨rivoalZudilinSeriesTerm n k, ha_nn k⟩
  have hb_ne_top : (∑' k : ℕ, (b k : ℝ≥0∞)) ≠ ⊤ := by
    have hb_eq : (fun k : ℕ ↦ (b k : ℝ≥0∞)) =
        fun k : ℕ ↦ ENNReal.ofReal (rivoalZudilinSeriesTerm n k) :=
      funext fun k ↦ (ENNReal.ofReal_eq_coe_nnreal (ha_nn k)).symm
    rw [hb_eq, ← htsum_l]
    exact ENNReal.ofReal_ne_top
  have ha_sum : Summable (rivoalZudilinSeriesTerm n) :=
    NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hb_ne_top)
  have h_ofReal : ENNReal.ofReal (∑' k : ℕ, rivoalZudilinSeriesTerm n k) =
      ENNReal.ofReal (rivoalZudilinIntegral n) := by
    rw [ENNReal.ofReal_tsum_of_nonneg ha_nn ha_sum, ← htsum_l]
  exact ((ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg ha_nn)
    (rivoalZudilinIntegral_pos n).le).mp h_ofReal).symm

private lemma prod_range_sub_nat_eq_factorial (l : ℕ) :
    ∏ j ∈ Finset.range l, ((j : ℚ) - l) = (-1 : ℚ) ^ l * (l ! : ℚ) := by
  rw [← Finset.prod_range_reflect (fun j ↦ ((j : ℚ) - l)) l]
  have hcongr : ∀ j ∈ Finset.range l, (((l - 1 - j : ℕ) : ℚ) - l) = -((j : ℚ) + 1) := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  rw [Finset.prod_congr rfl hcongr, Finset.prod_neg, Finset.card_range]
  congr 1
  clear hcongr
  induction l with
  | zero => simp
  | succ l ih => rw [Finset.prod_range_succ, Nat.factorial_succ, ih]; push_cast; ring

private lemma nodalWeight_range_eq (n l : ℕ) (hln : l ≤ n) :
    Lagrange.nodalWeight (Finset.range (n + 1)) (fun j : ℕ ↦ -((n : ℚ) + j + 1 / 2)) l =
      (-1 : ℚ) ^ l / ((l ! * (n - l)! : ℕ) : ℚ) := by
  let v : ℕ → ℚ := fun j ↦ -((n : ℚ) + j + 1 / 2)
  change ∏ j ∈ (Finset.range (n + 1)).erase l, (v l - v j)⁻¹ = _
  have herase : (Finset.range (n + 1)).erase l = Finset.range l ∪ Finset.Ico (l + 1) (n + 1) := by
    ext j; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range l) (Finset.Ico (l + 1) (n + 1)) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega
  have hv_diff : ∀ j : ℕ, (v l - v j)⁻¹ = ((j : ℚ) - l)⁻¹ := fun j ↦ by
    dsimp [v]; congr 1; ring
  simp_rw [hv_diff]
  rw [Finset.prod_inv_distrib, herase, Finset.prod_union hdisj, prod_range_sub_nat_eq_factorial]
  have hright : ∏ j ∈ Finset.Ico (l + 1) (n + 1), ((j : ℚ) - l) = ((n - l)! : ℚ) := by
    rw [Finset.prod_Ico_eq_prod_range, show n + 1 - (l + 1) = n - l by omega]
    have hcongr : ∀ m ∈ Finset.range (n - l), (((l + 1 + m : ℕ) : ℚ) - l) = (m : ℚ) + 1 :=
      fun m _ ↦ by push_cast; ring
    rw [Finset.prod_congr rfl hcongr]
    clear hcongr
    induction (n - l) with
    | zero => simp
    | succ d ih => rw [Finset.prod_range_succ, Nat.factorial_succ, ih]; push_cast; ring
  rw [hright]
  push_cast
  have hpow : (-1 : ℚ) ^ l ≠ 0 := pow_ne_zero l (by norm_num)
  field_simp [hpow]
  rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]

private lemma prod_range_eval_eq_ascPochhammer (n : ℕ) (a : ℚ) :
    ∏ m ∈ Finset.range n, (a + m) = (ascPochhammer ℚ n).eval a := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.prod_range_succ, ascPochhammer_succ_eval, ih]

private lemma partialFraction_nesterenkoLagrange (n : ℕ) (t : ℚ)
    (ht : ∀ l ∈ Finset.range (n + 1), t + (n : ℚ) + l + 1 / 2 ≠ 0) :
    (∏ i ∈ Finset.range n, (t + (i : ℚ) + 1)) /
        (∏ l ∈ Finset.range (n + 1), (t + (n : ℚ) + l + 1 / 2)) =
      ∑ l ∈ Finset.range (n + 1),
        Rat.nesterenkoLagrange n l / (t + (n : ℚ) + l + 1 / 2) := by
  let s : Finset ℕ := Finset.range (n + 1)
  let v : ℕ → ℚ := fun l ↦ -((n : ℚ) + l + 1 / 2)
  let P : Polynomial ℚ := ∏ i ∈ Finset.range n, (Polynomial.X + Polynomial.C ((i : ℚ) + 1))
  have hvs : Set.InjOn v s := fun l₁ _ l₂ _ h ↦ by
    dsimp [v] at h
    exact_mod_cast (by linarith : (l₁ : ℚ) = l₂)
  have hP_monic : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_add_C _
  have hP_deg : P.degree < s.card := by
    rw [Polynomial.degree_eq_natDegree hP_monic.ne_zero,
      Polynomial.natDegree_prod_of_monic (h := fun i _ ↦ Polynomial.monic_X_add_C _)]
    simp only [Polynomial.natDegree_X_add_C, Finset.sum_const, Finset.card_range, smul_eq_mul,
      mul_one, s]
    exact_mod_cast Nat.lt_succ_self n
  have heval := congrArg (Polynomial.eval t) (Lagrange.eq_interpolate hvs hP_deg)
  rw [Lagrange.eval_interpolate_not_at_node _
    (fun l hl h ↦ ht l hl (by dsimp [v] at h; linarith))] at heval
  have hPeval : P.eval t = ∏ i ∈ Finset.range n, (t + (i : ℚ) + 1) := by
    dsimp [P]; simp [Polynomial.eval_prod, add_assoc]
  have hnodal : (Lagrange.nodal s v).eval t =
      ∏ l ∈ Finset.range (n + 1), (t + (n : ℚ) + l + 1 / 2) := by
    rw [Lagrange.eval_nodal]; exact Finset.prod_congr rfl fun l _ ↦ by dsimp [v]; ring
  have hnodal_ne : (Lagrange.nodal s v).eval t ≠ 0 := by
    rw [hnodal]; exact Finset.prod_ne_zero_iff.mpr fun l hl ↦ ht l hl
  rw [hPeval, hnodal] at heval
  rw [div_eq_iff (hnodal ▸ hnodal_ne), heval, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hterm_eq : Lagrange.nodalWeight s v l * P.eval (v l) = Rat.nesterenkoLagrange n l := by
    rw [nodalWeight_range_eq n l hln]
    have hPvl : P.eval (v l) =
        (-1 : ℚ) ^ n * ((4 : ℚ) ^ n)⁻¹ * (((2 * n + 2 * l)! * l ! : ℚ) /
          (((n + l)! * (2 * l)! : ℚ))) := by
      dsimp [P, v]
      simp only [Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      rw [← Finset.prod_range_reflect (fun i ↦ -((n : ℚ) + l + 1 / 2) + (i + 1)) n]
      have hcongr : ∀ m ∈ Finset.range n,
          -((n : ℚ) + l + 1 / 2) + (((n - 1 - m : ℕ) : ℚ) + 1) = -((l : ℚ) + 1 / 2 + m) := by
        intro m hm
        have hm' := Finset.mem_range.mp hm
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      rw [Finset.prod_congr rfl hcongr, Finset.prod_neg, Finset.card_range,
        prod_range_eval_eq_ascPochhammer, Rat.ascPochhammer_nat_add_half_eq l n,
        show 2 * l + 2 * n = 2 * n + 2 * l by omega, show l + n = n + l by omega]
      ring
    rw [hPvl, Rat.nesterenkoLagrange_def, Rat.choose_rat_eq_factorial hln, pow_add]
    push_cast
    field_simp
  rw [← hterm_eq, show t - v l = t + (n : ℚ) + l + 1 / 2 by dsimp [v]; ring, div_eq_mul_inv]
  ring

private noncomputable def rivoalZudilinTermSum (n l : ℕ) : ℝ :=
  ∑' k : ℕ, ((k : ℝ) + l + 1 / 2)⁻¹ * ProbabilityTheory.beta ((k : ℝ) + 1) ((n : ℝ) + 1 / 2)

private lemma rivoalZudilinTermSum_zero_zero :
    rivoalZudilinTermSum 0 0 = 8 * PaperLib.DirichletBeta.catalanConstant := by
  rw [rivoalZudilinTermSum, ← DirichletBeta.series_rivoalZudilin_zero_eq_eight_mul_catalanConstant]
  refine tsum_congr fun k ↦ ?_
  rw [Nat.cast_zero, add_zero, zero_add, beta_nat_add_half_eq_factorial]
  field_simp; ring

private lemma summable_rivoalZudilinTermSum_zero_zero :
    Summable (fun k : ℕ ↦
      ((k : ℝ) + (0 : ℕ) + 1 / 2)⁻¹ * ProbabilityTheory.beta ((k : ℝ) + 1) ((0 : ℕ) + 1 / 2)) := by
  by_contra hns
  have hz : rivoalZudilinTermSum 0 0 = 0 := tsum_eq_zero_of_not_summable hns
  rw [rivoalZudilinTermSum_zero_zero] at hz
  linarith [PaperLib.DirichletBeta.catalanConstant_pos]

private lemma beta_nat_add_half_le_beta_half (k n : ℕ) :
    ProbabilityTheory.beta ((k : ℝ) + 1) ((n : ℝ) + 1 / 2) ≤
      ProbabilityTheory.beta ((k : ℝ) + 1) (1 / 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine le_trans ?_ ih
    rw [Nat.cast_succ, ProbabilityTheory.beta_comm ((k : ℝ) + 1) ((n : ℝ) + 1 + 1 / 2),
      ProbabilityTheory.beta_comm ((k : ℝ) + 1) ((n : ℝ) + 1 / 2),
      show (n : ℝ) + 1 + 1 / 2 = ((n : ℝ) + 1 / 2) + 1 by ring,
      ProbabilityTheory.beta_add_one_left (by positivity) (by positivity)]
    have hle : ((n : ℝ) + 1 / 2) / ((n : ℝ) + 1 / 2 + ((k : ℝ) + 1)) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
    exact mul_le_of_le_one_left
      (ProbabilityTheory.beta_pos (by positivity) (by positivity)).le hle

private lemma summable_rivoalZudilinTermSum (n l : ℕ) :
    Summable (fun k : ℕ ↦
      ((k : ℝ) + l + 1 / 2)⁻¹ * ProbabilityTheory.beta ((k : ℝ) + 1) ((n : ℝ) + 1 / 2)) := by
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (by positivity)
    (ProbabilityTheory.beta_pos (by positivity) (by positivity)).le) (fun k ↦ ?_)
    summable_rivoalZudilinTermSum_zero_zero
  refine mul_le_mul ?_
    (by simpa only [Nat.cast_zero, zero_add] using beta_nat_add_half_le_beta_half k n)
    (ProbabilityTheory.beta_pos (by positivity) (by positivity)).le (by positivity)
  exact inv_anti₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) l])

private lemma rivoalZudilinIntegral_eq_sum_termSum (n : ℕ) :
    rivoalZudilinIntegral n =
      ∑ l ∈ Finset.range (n + 1), (Rat.nesterenkoLagrange n l : ℝ) * rivoalZudilinTermSum n l := by
  let term : ℕ → ℕ → ℝ := fun l m ↦
    (Rat.nesterenkoLagrange n l : ℝ) *
      (((m : ℝ) + l + 1 / 2)⁻¹ * ProbabilityTheory.beta ((m : ℝ) + 1) ((n : ℝ) + 1 / 2))
  let F : ℕ → ℝ := fun m ↦ ∑ l ∈ Finset.range (n + 1), term l m
  have hsum_l : ∀ l : ℕ, Summable (term l) := fun l ↦ (summable_rivoalZudilinTermSum n l).mul_left _
  have hsum_F : Summable F := summable_sum fun l _ ↦ hsum_l l
  have hF_lt : ∀ m < n, F m = 0 := fun m hm ↦ by
    have hpf := congrArg (Rat.cast : ℚ → ℝ) (partialFraction_nesterenkoLagrange n ((m : ℚ) - n)
      fun l _ ↦ by rw [sub_add_cancel]; positivity)
    have hprod_zero : ∏ i ∈ Finset.range n, (((m : ℚ) - n) + (i : ℚ) + 1) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : n - 1 - m < n)) (by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring)
    rw [hprod_zero, zero_div] at hpf
    push_cast at hpf
    have heq : F m = (∑ l ∈ Finset.range (n + 1), (Rat.nesterenkoLagrange n l : ℝ) /
          ((m : ℝ) - n + n + l + 1 / 2)) *
          ProbabilityTheory.beta ((m : ℝ) + 1) ((n : ℝ) + 1 / 2) := by
      dsimp [F, term]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [show (m : ℝ) - n + n + l + 1 / 2 = (m : ℝ) + l + 1 / 2 by ring, div_eq_mul_inv]; ring
    rw [heq, ← hpf, zero_mul]
  have hF_shift : ∀ k : ℕ, F (k + n) = rivoalZudilinSeriesTerm n k := fun k ↦ by
    have hpf := congrArg (Rat.cast : ℚ → ℝ)
      (partialFraction_nesterenkoLagrange n (k : ℚ) fun l _ ↦ by positivity)
    push_cast at hpf
    have heq : F (k + n) = (∑ l ∈ Finset.range (n + 1), (Rat.nesterenkoLagrange n l : ℝ) /
          ((k : ℝ) + n + l + 1 / 2)) *
          ProbabilityTheory.beta ((k : ℝ) + n + 1) ((n : ℝ) + 1 / 2) := by
      dsimp [F, term]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      push_cast; rw [div_eq_mul_inv]; ring
    rw [heq, ← hpf, rivoalZudilinSeriesTerm]
  have htsum_split : ∑' m : ℕ, F m = (∑ m ∈ Finset.range n, F m) + ∑' k : ℕ, F (k + n) :=
    (Summable.sum_add_tsum_nat_add n hsum_F).symm
  have hsum_range_zero : ∑ m ∈ Finset.range n, F m = 0 :=
    Finset.sum_eq_zero fun m hm ↦ hF_lt m (Finset.mem_range.mp hm)
  rw [rivoalZudilinIntegral_eq_tsum_seriesTerm]
  simp_rw [← hF_shift]
  rw [← zero_add (∑' k : ℕ, F (k + n)), ← hsum_range_zero, ← htsum_split,
    show ∑' m : ℕ, F m = ∑ l ∈ Finset.range (n + 1), ∑' m : ℕ, term l m from
      Summable.tsum_finsetSum fun l _ ↦ hsum_l l]
  exact Finset.sum_congr rfl fun l _ ↦ tsum_mul_left

private lemma inv_centralBinomHalf_le_two_mul_sqrt {K : ℕ} (hK : 1 ≤ K) :
    (Real.centralBinomHalf K)⁻¹ ≤ 2 * Real.sqrt K := by
  rw [inv_le_iff_one_le_mul₀' (Real.centralBinomHalf_pos K),
    ← div_le_iff₀ (by positivity : 0 < 2 * Real.sqrt K)]
  exact Real.inv_two_mul_sqrt_le_centralBinomHalf hK

private lemma tendsto_const_div_sqrt (c : ℝ) :
    Tendsto (fun K : ℕ ↦ c / Real.sqrt K) atTop (𝓝 0) := by
  have h := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
    tendsto_natCast_atTop_atTop)).const_mul c
  rw [mul_zero] at h
  exact h.congr fun K ↦ by simp only [Function.comp_def, div_eq_mul_inv]

private lemma tendsto_inv_centralBinomHalf_div_linear (l : ℕ) :
    Tendsto (fun K : ℕ ↦ 4 * (Real.centralBinomHalf K)⁻¹ / (2 * (K : ℝ) + 2 * l + 1))
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_const_div_sqrt 4)
    (Eventually.of_forall fun K ↦ div_nonneg
      (mul_nonneg (by norm_num) (inv_nonneg.mpr (Real.centralBinomHalf_pos K).le))
        (by positivity)) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with K hK
  have hK0 : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hsK : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK0
  calc 4 * (Real.centralBinomHalf K)⁻¹ / (2 * (K : ℝ) + 2 * l + 1)
      ≤ 8 * Real.sqrt K / (2 * (K : ℝ)) :=
        div_le_div₀ (by positivity) (by linarith [inv_centralBinomHalf_le_two_mul_sqrt hK])
          (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) l])
    _ = 4 / Real.sqrt K := by
        field_simp [hsK.ne']; rw [Real.sq_sqrt hK0.le]; ring

private lemma rivoalZudilinTermSum_zero_succ (l : ℕ) :
    (2 * (l : ℝ) + 1) * rivoalZudilinTermSum 0 (l + 1) -
      (2 * (l : ℝ)) * rivoalZudilinTermSum 0 l = 4 / (2 * (l : ℝ) + 1) := by
  let a : ℕ → ℝ := fun k ↦
    ((k : ℝ) + (l + 1 : ℕ) + 1 / 2)⁻¹ * ProbabilityTheory.beta ((k : ℝ) + 1) ((0 : ℕ) + 1 / 2)
  let b : ℕ → ℝ := fun k ↦
    ((k : ℝ) + l + 1 / 2)⁻¹ * ProbabilityTheory.beta ((k : ℝ) + 1) ((0 : ℕ) + 1 / 2)
  have h_diff_sum : HasSum (fun k : ℕ ↦ (2 * (l : ℝ) + 1) * a k - (2 * (l : ℝ)) * b k)
      ((2 * (l : ℝ) + 1) * rivoalZudilinTermSum 0 (l + 1) -
        (2 * (l : ℝ)) * rivoalZudilinTermSum 0 l) :=
    ((summable_rivoalZudilinTermSum 0 (l + 1)).hasSum.mul_left (2 * (l : ℝ) + 1)).sub
      ((summable_rivoalZudilinTermSum 0 l).hasSum.mul_left (2 * (l : ℝ)))
  have hteles : ∀ k : ℕ, (2 * (l : ℝ) + 1) * a k - (2 * (l : ℝ)) * b k =
      4 * (Real.centralBinomHalf k)⁻¹ / (2 * (k : ℝ) + 2 * l + 1) -
        4 * (Real.centralBinomHalf (k + 1))⁻¹ / (2 * ((k + 1 : ℕ) : ℝ) + 2 * l + 1) := fun k ↦ by
    dsimp [a, b]
    rw [Nat.cast_zero, zero_add, beta_nat_add_half_eq_centralBinomHalf]
    have hinv : (Real.centralBinomHalf (k + 1))⁻¹ =
        (2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 1) * (Real.centralBinomHalf k)⁻¹ := by
      rw [Real.centralBinomHalf_succ, mul_inv, inv_div]; ring
    have hc0 : Real.centralBinomHalf k ≠ 0 := (Real.centralBinomHalf_pos k).ne'
    rw [hinv]
    push_cast
    field_simp [hc0]
    ring
  have hpart : ∀ K : ℕ,
      ∑ k ∈ Finset.range K, ((2 * (l : ℝ) + 1) * a k - (2 * (l : ℝ)) * b k) =
        4 / (2 * (l : ℝ) + 1) - 4 * (Real.centralBinomHalf K)⁻¹ / (2 * (K : ℝ) + 2 * l + 1) :=
    fun K ↦ by
      simp_rw [hteles]
      rw [Finset.sum_range_sub' (fun k ↦ 4 * (Real.centralBinomHalf k)⁻¹ / (2 * (k : ℝ) + 2 * l +
        1)) K]
      simp [Real.centralBinomHalf_zero]
  have htend_rhs : Tendsto (fun K : ℕ ↦
      4 / (2 * (l : ℝ) + 1) - 4 * (Real.centralBinomHalf K)⁻¹ / (2 * (K : ℝ) + 2 * l + 1))
      atTop (𝓝 (4 / (2 * (l : ℝ) + 1))) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_inv_centralBinomHalf_div_linear l)
  have htend_lhs := h_diff_sum.tendsto_sum_nat
  simp_rw [hpart] at htend_lhs
  exact tendsto_nhds_unique htend_lhs htend_rhs

private lemma tendsto_beta_add_half_atTop (n : ℕ) :
    Tendsto (fun K : ℕ ↦ ProbabilityTheory.beta ((K : ℝ) + 1) ((n : ℝ) + 1 / 2))
      atTop (𝓝 0) := by
  have hlim0 : Tendsto (fun K : ℕ ↦ 2 * (2 * Real.sqrt K) / (2 * (K : ℝ) + 1)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_const_div_sqrt 2)
      (Eventually.of_forall fun K ↦ by positivity) ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with K hK
    have hK0 : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    have hsK : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK0
    calc 2 * (2 * Real.sqrt K) / (2 * (K : ℝ) + 1)
        ≤ 4 * Real.sqrt K / (2 * (K : ℝ)) :=
          div_le_div₀ (by positivity) (by linarith) (by positivity) (by linarith)
      _ = 2 / Real.sqrt K := by
          field_simp [hsK.ne']; rw [Real.sq_sqrt hK0.le]; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim0
    (Eventually.of_forall fun K ↦
      (ProbabilityTheory.beta_pos (by positivity) (by positivity)).le) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with K hK
  refine (beta_nat_add_half_le_beta_half K n).trans ?_
  rw [beta_nat_add_half_eq_centralBinomHalf, div_eq_mul_inv, mul_inv]
  calc 2 * ((2 * (K : ℝ) + 1)⁻¹ * (Real.centralBinomHalf K)⁻¹)
      = 2 * (Real.centralBinomHalf K)⁻¹ / (2 * (K : ℝ) + 1) := by ring
    _ ≤ 2 * (2 * Real.sqrt K) / (2 * (K : ℝ) + 1) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (inv_centralBinomHalf_le_two_mul_sqrt hK) zero_le_two)
          (by positivity)

private lemma beta_add_half_sub_add_three_halves (k n : ℕ) :
    ProbabilityTheory.beta ((k : ℝ) + 1) ((n : ℝ) + 1 / 2) -
        ProbabilityTheory.beta ((k : ℝ) + 2) ((n : ℝ) + 1 / 2) =
      ProbabilityTheory.beta ((k : ℝ) + 1) ((n : ℝ) + 3 / 2) := by
  have h1 := ProbabilityTheory.beta_add_one_left (a := (k : ℝ) + 1) (b := (n : ℝ) + 1 / 2)
    (by positivity) (by positivity)
  have h2 := ProbabilityTheory.beta_add_one_left (a := (n : ℝ) + 1 / 2) (b := (k : ℝ) + 1)
    (by positivity) (by positivity)
  rw [show ((k : ℝ) + 1) + 1 = (k : ℝ) + 2 by ring] at h1
  rw [ProbabilityTheory.beta_comm ((n : ℝ) + 1 / 2 + 1) ((k : ℝ) + 1),
    ProbabilityTheory.beta_comm ((n : ℝ) + 1 / 2) ((k : ℝ) + 1),
    show (n : ℝ) + 1 / 2 + 1 = (n : ℝ) + 3 / 2 by ring] at h2
  rw [h1, h2]
  field_simp; ring

private lemma tsum_beta_add_three_halves (n : ℕ) :
    (∑' k : ℕ, ProbabilityTheory.beta ((k : ℝ) + 1) ((n : ℝ) + 3 / 2)) =
      2 / (2 * (n : ℝ) + 1) := by
  have hpart : ∀ K : ℕ,
      ∑ k ∈ Finset.range K, ProbabilityTheory.beta ((k : ℝ) + 1) ((n : ℝ) + 3 / 2) =
        2 / (2 * (n : ℝ) + 1) - ProbabilityTheory.beta ((K : ℝ) + 1) ((n : ℝ) + 1 / 2) :=
    fun K ↦ by
      have hcongr : ∀ k ∈ Finset.range K,
          ProbabilityTheory.beta ((k : ℝ) + 1) ((n : ℝ) + 3 / 2) =
            ProbabilityTheory.beta ((k : ℝ) + 1) ((n : ℝ) + 1 / 2) -
              ProbabilityTheory.beta (((k + 1 : ℕ) : ℝ) + 1) ((n : ℝ) + 1 / 2) := fun k _ ↦ by
        push_cast; rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]
        exact (beta_add_half_sub_add_three_halves k n).symm
      rw [Finset.sum_congr rfl hcongr,
        Finset.sum_range_sub' (fun k ↦ ProbabilityTheory.beta ((k : ℝ) + 1) ((n : ℝ) + 1 / 2)) K,
        Nat.cast_zero, zero_add, ProbabilityTheory.beta_one_left (by positivity)]
      congr 1; field_simp
  have htend : Tendsto (fun K : ℕ ↦
      ∑ k ∈ Finset.range K, ProbabilityTheory.beta ((k : ℝ) + 1) ((n : ℝ) + 3 / 2))
      atTop (𝓝 (2 / (2 * (n : ℝ) + 1))) := by
    simp_rw [hpart]
    simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_beta_add_half_atTop n)
  exact ((hasSum_iff_tendsto_nat_of_nonneg (fun k ↦
    (ProbabilityTheory.beta_pos (by positivity) (by positivity)).le) _).mpr htend).tsum_eq

private lemma rivoalZudilinTermSum_succ_zero (n : ℕ) :
    rivoalZudilinTermSum (n + 1) 0 =
      (2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2) * rivoalZudilinTermSum n 0 -
        4 / ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1)) := by
  have hstep : ∀ k : ℕ,
      (2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2) *
          (((k : ℝ) + (0 : ℕ) + 1 / 2)⁻¹ *
            ProbabilityTheory.beta ((k : ℝ) + 1) ((n : ℝ) + 1 / 2)) -
        (((k : ℝ) + (0 : ℕ) + 1 / 2)⁻¹ *
          ProbabilityTheory.beta ((k : ℝ) + 1) (((n + 1 : ℕ) : ℝ) + 1 / 2)) =
        (1 / ((n : ℝ) + 1)) * ProbabilityTheory.beta ((k : ℝ) + 1) ((n : ℝ) + 3 / 2) :=
    fun k ↦ by
      have hrel := ProbabilityTheory.beta_add_one_left (a := (n : ℝ) + 1 / 2) (b := (k : ℝ) + 1)
        (by positivity) (by positivity)
      rw [ProbabilityTheory.beta_comm ((n : ℝ) + 1 / 2 + 1) ((k : ℝ) + 1),
        ProbabilityTheory.beta_comm ((n : ℝ) + 1 / 2) ((k : ℝ) + 1),
        show (n : ℝ) + 1 / 2 + 1 = (n : ℝ) + 3 / 2 by ring] at hrel
      push_cast; rw [show (n : ℝ) + 1 + 1 / 2 = (n : ℝ) + 3 / 2 by ring, hrel]
      field_simp; ring
  have hsum_lhs : (2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2) * rivoalZudilinTermSum n 0 -
      rivoalZudilinTermSum (n + 1) 0 =
      ∑' k : ℕ, (1 / ((n : ℝ) + 1)) * ProbabilityTheory.beta ((k : ℝ) + 1) ((n : ℝ) + 3 / 2) := by
    rw [rivoalZudilinTermSum, rivoalZudilinTermSum, ← tsum_mul_left,
      ← ((summable_rivoalZudilinTermSum n 0).mul_left _).tsum_sub
        (summable_rivoalZudilinTermSum (n + 1) 0)]
    exact tsum_congr hstep
  rw [tsum_mul_left, tsum_beta_add_three_halves] at hsum_lhs
  have heq : (1 / ((n : ℝ) + 1)) * (2 / (2 * (n : ℝ) + 1)) =
      4 / ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1)) := by field_simp; ring
  rw [heq] at hsum_lhs
  linarith

private lemma rivoalZudilinTermSum_succ_succ (n l : ℕ) :
    rivoalZudilinTermSum (n + 1) (l + 1) =
      rivoalZudilinTermSum n (l + 1) - rivoalZudilinTermSum n l +
        4 / ((2 * (n : ℝ) + 1) * (2 * (l : ℝ) + 1)) := by
  have hshift : rivoalZudilinTermSum n l =
      4 / ((2 * (n : ℝ) + 1) * (2 * (l : ℝ) + 1)) +
        ∑' k : ℕ, ((k : ℝ) + (l + 1 : ℕ) + 1 / 2)⁻¹ *
          ProbabilityTheory.beta ((k : ℝ) + 2) ((n : ℝ) + 1 / 2) := by
    rw [rivoalZudilinTermSum, (summable_rivoalZudilinTermSum n l).tsum_eq_zero_add]
    congr 1
    · rw [Nat.cast_zero, zero_add, zero_add, ProbabilityTheory.beta_one_left (by positivity)]
      field_simp; ring
    · refine tsum_congr fun k ↦ ?_
      push_cast
      rw [show (k : ℝ) + 1 + l + 1 / 2 = (k : ℝ) + (l + 1) + 1 / 2 by ring,
        show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]
  have h_sum2 : Summable (fun k : ℕ ↦ ((k : ℝ) + (l + 1 : ℕ) + 1 / 2)⁻¹ *
      ProbabilityTheory.beta ((k : ℝ) + 2) ((n : ℝ) + 1 / 2)) :=
    ((summable_nat_add_iff 1).mpr (summable_rivoalZudilinTermSum n l)).congr fun k ↦ by
      push_cast
      rw [show (k : ℝ) + 1 + l + 1 / 2 = (k : ℝ) + (l + 1) + 1 / 2 by ring,
        show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]
  have hsub : rivoalZudilinTermSum n (l + 1) -
      ∑' k : ℕ, ((k : ℝ) + (l + 1 : ℕ) + 1 / 2)⁻¹ *
        ProbabilityTheory.beta ((k : ℝ) + 2) ((n : ℝ) + 1 / 2) =
      rivoalZudilinTermSum (n + 1) (l + 1) := by
    rw [rivoalZudilinTermSum, ← (summable_rivoalZudilinTermSum n (l + 1)).tsum_sub h_sum2,
      rivoalZudilinTermSum]
    refine tsum_congr fun k ↦ ?_
    rw [← mul_sub, beta_add_half_sub_add_three_halves]
    push_cast; rw [show (n : ℝ) + 1 + 1 / 2 = (n : ℝ) + 3 / 2 by ring]
  linarith

private lemma rivoalZudilinTermSum_eq (n l : ℕ) :
    rivoalZudilinTermSum n l =
      (Rat.nesterenkoG n l : ℝ) * PaperLib.DirichletBeta.catalanConstant -
        (Rat.nesterenkoR n l : ℝ) := by
  induction n generalizing l with
  | zero =>
    induction l using Nat.strong_induction_on with
    | ind l ih =>
      rcases l with _ | _ | l
      · simp [rivoalZudilinTermSum_zero_zero]
      · have h01 := rivoalZudilinTermSum_zero_succ 0
        norm_num at h01
        rw [h01]
        simp
      · have h0l := rivoalZudilinTermSum_zero_succ (l + 1)
        rw [ih (l + 1) (by omega)] at h0l
        have hden : 2 * ((l + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
        have heq : rivoalZudilinTermSum 0 (l + 2) =
            (2 * ((l + 1 : ℕ) : ℝ)) / (2 * ((l + 1 : ℕ) : ℝ) + 1) *
              ((Rat.nesterenkoG 0 (l + 1) : ℝ) * PaperLib.DirichletBeta.catalanConstant -
                (Rat.nesterenkoR 0 (l + 1) : ℝ)) +
              4 / (2 * ((l + 1 : ℕ) : ℝ) + 1) ^ 2 := by
          rw [show l + 2 = l + 1 + 1 by rfl]
          field_simp [hden] at h0l ⊢
          linarith
        rw [heq, Rat.nesterenkoG_zero_succ, Rat.nesterenkoG_zero_succ, Rat.nesterenkoR_zero_add_two]
        push_cast; ring
  | succ n ih =>
    cases l with
    | zero =>
      rw [rivoalZudilinTermSum_succ_zero, ih 0, Rat.nesterenkoG_succ_zero,
        Rat.nesterenkoR_succ_zero]
      push_cast; ring
    | succ l =>
      rw [rivoalZudilinTermSum_succ_succ, ih (l + 1), ih l,
        Rat.nesterenkoG_succ_succ, Rat.nesterenkoR_succ_succ]
      push_cast; ring

/-- **Main linear-form identity**: for every $n \in \mathbb{N}$,
`PaperLib.Real.rivoalZudilinIntegral n` equals
`(PaperLib.Rat.nesterenkoCoeff n : ℝ) * PaperLib.DirichletBeta.catalanConstant -`
`(PaperLib.Rat.nesterenkoConstTerm n : ℝ)`. -/
theorem rivoalZudilinIntegral_eq_linearForm (n : ℕ) :
    rivoalZudilinIntegral n =
      (Rat.nesterenkoCoeff n : ℝ) * PaperLib.DirichletBeta.catalanConstant -
        (Rat.nesterenkoConstTerm n : ℝ) := by
  rw [rivoalZudilinIntegral_eq_sum_termSum]
  simp_rw [rivoalZudilinTermSum_eq, mul_sub, Finset.sum_sub_distrib]
  have h1 : ∑ l ∈ Finset.range (n + 1),
      (Rat.nesterenkoLagrange n l : ℝ) *
        ((Rat.nesterenkoG n l : ℝ) * PaperLib.DirichletBeta.catalanConstant) =
      (Rat.nesterenkoCoeff n : ℝ) * PaperLib.DirichletBeta.catalanConstant := by
    rw [← Rat.sum_nesterenkoLagrange_mul_nesterenkoG n]
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have h2 : ∑ l ∈ Finset.range (n + 1),
      (Rat.nesterenkoLagrange n l : ℝ) * (Rat.nesterenkoR n l : ℝ) =
      (Rat.nesterenkoConstTerm n : ℝ) := by
    rw [Rat.nesterenkoConstTerm_def]
    push_cast
    rfl
  rw [h1, h2]

end SeriesAndPartialFraction

end Real

end PaperLib
