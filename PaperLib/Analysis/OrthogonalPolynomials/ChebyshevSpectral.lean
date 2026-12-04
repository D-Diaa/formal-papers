/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OrthogonalPolynomials.DiscreteOrthogonality
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.Polynomial.Chebyshev

import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Chebyshev Spectral Differentiation Matrices and Nodal Trigonometric Expansions

Spectral differentiation matrices for Chebyshev polynomials of the first kind `T_k`, trigonometric
Chebyshev expansions of Lagrange fundamental polynomials at Chebyshev--Gauss nodes, and matrix
multiplication formulas for iterated analytic derivatives up to the boundary endpoints `±1`.
All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Polynomial.Chebyshev.chebyshevDiffCoeff`: entry `(k, m)` of the real Chebyshev spectral
  differentiation matrix.
* `PaperLib.Polynomial.Chebyshev.chebyshevBasisDiffMatrix`: the `L × L` Chebyshev spectral
  differentiation matrix `D_L` expressing `T_k'` in the Chebyshev basis `T_0, ..., T_{L - 1}`.
* `PaperLib.Polynomial.Chebyshev.chebyshevLagrangePoly`: trigonometric Chebyshev expansion of the
  `k`-th Lagrange fundamental polynomial at the `L` Chebyshev--Gauss nodes.
* `PaperLib.Polynomial.Chebyshev.chebyshevLagrangeEvalMatrix`: nodal Chebyshev evaluation-weight
  matrix `E_L`.

## Main results

* `PaperLib.Polynomial.Chebyshev.U_nat_eq_sum_T`: expansion of `U_n` in terms of `T_0, ..., T_n`.
* `PaperLib.Polynomial.Chebyshev.derivative_T_eq_sum_chebyshevBasisDiffMatrix`,
  `PaperLib.Polynomial.Chebyshev.iterate_derivative_T_eq_sum_chebyshevBasisDiffMatrix_pow`,
  `PaperLib.Polynomial.Chebyshev.iteratedDeriv_eval_T_eq_sum_chebyshevBasisDiffMatrix_pow`:
  first, iterated formal, and pointwise analytic derivative formulas via powers of `D_L`.
* `PaperLib.Polynomial.Chebyshev.sum_eval_T_mul_chebyshevTZero`: discrete orthogonality and exact
  squared-norm pairing at Chebyshev--Gauss nodes.
* `PaperLib.Polynomial.Chebyshev.lagrangeBasis_chebyshevTZero_eq`: identification of the
  Chebyshev--Gauss Lagrange basis polynomial with `chebyshevLagrangePoly L k`.
* `PaperLib.Polynomial.Chebyshev.iteratedDeriv_lagrangeBasis_chebyshevTZero_eq`: matrix
  multiplication formula for the `n`-th analytic derivative of the `k`-th Chebyshev--Gauss Lagrange
  basis polynomial via `E_L * D_L ^ n`.

## References

* L. N. Trefethen, *Spectral Methods in MATLAB*, SIAM, 2000, doi:10.1137/1.9780898719598.
* B. Fornberg, *A Practical Guide to Pseudospectral Methods*, Cambridge University Press, 1996,
  doi:10.1017/cbo9780511626357.
* W. S. Don and A. Solomonoff, *Accuracy and Speed in Computing the Chebyshev Collocation
  Derivative*, SIAM J. Sci. Comput. **16** (1995), doi:10.1137/0916073.
* A. Bayliss, A. G. Class, and B. J. Matkowsky, *Roundoff Error in Computing Derivatives Using
  the Chebyshev Differentiation Matrix*, J. Comput. Phys. **116** (1995),
  doi:10.1006/jcph.1995.1036.

## Tags

Chebyshev polynomials, spectral differentiation matrix, Chebyshev--Gauss quadrature, Lagrange basis
-/

public section

noncomputable section

open scoped Polynomial
open Polynomial.Chebyshev

namespace PaperLib.Polynomial.Chebyshev

/-! ### Section 1: Chebyshev Spectral Differentiation Matrix -/

section SpectralDiffMatrix

/-- Entry `(k, m)` of the real Chebyshev spectral differentiation matrix: equals `2 * k` when
`0 < m < k` and `k - m` is odd, `k` when `m = 0 < k` and `k` is odd, and `0` otherwise. -/
@[expose]
def chebyshevDiffCoeff (k m : ℕ) : ℝ :=
  if m < k ∧ Odd (k - m) then (2 * (k : ℝ)) / (if m = 0 then 2 else 1) else 0

/-- Definitional unfolding of `PaperLib.Polynomial.Chebyshev.chebyshevDiffCoeff`. -/
theorem chebyshevDiffCoeff_def (k m : ℕ) :
    chebyshevDiffCoeff k m =
      if m < k ∧ Odd (k - m) then (2 * (k : ℝ)) / (if m = 0 then 2 else 1) else 0 :=
  rfl

/-- `chebyshevDiffCoeff k m` vanishes whenever `k ≤ m`. -/
theorem chebyshevDiffCoeff_eq_zero_of_le {k m : ℕ} (hkm : k ≤ m) :
    chebyshevDiffCoeff k m = 0 := by
  simp [chebyshevDiffCoeff_def, show ¬ (m < k) by omega]

/-- The `L × L` real Chebyshev spectral differentiation matrix `D_L` whose `k`-th row expresses
`T_k'` in the Chebyshev basis `T_0, ..., T_{L - 1}`. -/
@[expose]
def chebyshevBasisDiffMatrix (L : ℕ) : Matrix (Fin L) (Fin L) ℝ :=
  Matrix.of fun (k m : Fin L) ↦ chebyshevDiffCoeff k m

/-- Definitional unfolding of `PaperLib.Polynomial.Chebyshev.chebyshevBasisDiffMatrix`. -/
theorem chebyshevBasisDiffMatrix_def (L : ℕ) :
    chebyshevBasisDiffMatrix L = Matrix.of fun (k m : Fin L) ↦ chebyshevDiffCoeff k m :=
  rfl

/-- Pointwise entry formula for `PaperLib.Polynomial.Chebyshev.chebyshevBasisDiffMatrix`. -/
@[simp, grind =]
theorem chebyshevBasisDiffMatrix_apply (L : ℕ) (k m : Fin L) :
    chebyshevBasisDiffMatrix L k m = chebyshevDiffCoeff k m :=
  rfl

/-- The Chebyshev spectral differentiation matrix vanishes on and above the diagonal (`k ≤ m`). -/
theorem chebyshevBasisDiffMatrix_eq_zero_of_le {L : ℕ} {k m : Fin L} (hkm : k ≤ m) :
    chebyshevBasisDiffMatrix L k m = 0 :=
  chebyshevDiffCoeff_eq_zero_of_le hkm

/-- Expansion of the `n`-th Chebyshev polynomial of the second kind `U ℝ n` in terms of `T ℝ j`
(`0 ≤ j ≤ n`): `U_n = ∑_{j=0}^n c_{n, j} T_j` with `c_{n, j} = 2 / (1 + δ_{j, 0})` when
`n - j` is even and `0` otherwise. -/
theorem U_nat_eq_sum_T (n : ℕ) :
    U ℝ n = ∑ j ∈ Finset.range (n + 1),
      (if Even (n - j) then (2 : ℝ) / (if j = 0 then 2 else 1) else 0) • T ℝ j := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp
  | one =>
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [two_mul, Polynomial.smul_eq_C_mul, Polynomial.C_ofNat]
  | more n ih0 _ =>
    have hrec : U ℝ (n + 2 : ℕ) = 2 * T ℝ (n + 2 : ℕ) + U ℝ n := by
      have h := U_eq_two_mul_T_add_U ℝ (n : ℤ)
      norm_cast at h ⊢
    rw [hrec, Finset.sum_range_succ, Finset.sum_range_succ]
    have htop : (if Even (n + 2 - (n + 2)) then (2 : ℝ) / (if n + 2 = 0 then 2 else 1) else 0) •
        T ℝ (n + 2 : ℕ) = 2 * T ℝ (n + 2 : ℕ) := by
      simp [Polynomial.smul_eq_C_mul, Polynomial.C_ofNat]
    have hmid : (if Even (n + 2 - (n + 1)) then (2 : ℝ) / (if n + 1 = 0 then 2 else 1) else 0) •
        T ℝ (n + 1 : ℕ) = 0 := by
      simp
    have hlow : ∑ j ∈ Finset.range (n + 1),
        (if Even (n + 2 - j) then (2 : ℝ) / (if j = 0 then 2 else 1) else 0) • T ℝ j =
        U ℝ n := by
      rw [ih0]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hev : Even (n + 2 - j) ↔ Even (n - j) := by
        rw [show n + 2 - j = (n - j) + 2 by omega]
        simp [Nat.even_add]
      simp only [hev]
    rw [htop, hmid, hlow, add_zero, add_comm]

/-- First-derivative expansion of `T ℝ k` (`k < L`) in terms of the `k`-th row of
`chebyshevBasisDiffMatrix L`:
`(T ℝ k).derivative = ∑ m : Fin L, chebyshevBasisDiffMatrix L ⟨k, hk⟩ m • T ℝ m`. -/
theorem derivative_T_eq_sum_chebyshevBasisDiffMatrix {L k : ℕ} (hk : k < L) :
    (T ℝ k).derivative =
      ∑ m : Fin L, chebyshevBasisDiffMatrix L ⟨k, hk⟩ m • T ℝ (m : ℕ) := by
  cases k with
  | zero =>
    simp [chebyshevDiffCoeff_def]
  | succ k' =>
    have hderiv : (T ℝ (k' + 1 : ℕ)).derivative = ((k' + 1 : ℕ) : ℝ) • U ℝ k' := by
      have h := T_derivative_eq_U (R := ℝ) ((k' : ℤ) + 1)
      rw [add_sub_cancel_right] at h
      simpa [Polynomial.smul_eq_C_mul] using h
    rw [hderiv, U_nat_eq_sum_T k', Finset.smul_sum]
    have hterm : ∀ j ∈ Finset.range (k' + 1),
        ((k' + 1 : ℕ) : ℝ) •
          ((if Even (k' - j) then (2 : ℝ) / (if j = 0 then 2 else 1) else 0) • T ℝ j) =
        chebyshevDiffCoeff (k' + 1) j • T ℝ j := fun j hj ↦ by
      have hjlt : j < k' + 1 := Finset.mem_range.mp hj
      by_cases hev : Even (k' - j)
      · have hodd : Odd (k' + 1 - j) := by
          rw [show k' + 1 - j = (k' - j) + 1 by omega]
          exact hev.add_one
        have hcond : j < k' + 1 ∧ Odd (k' + 1 - j) := ⟨hjlt, hodd⟩
        rw [smul_smul, chebyshevDiffCoeff_def]
        simp only [ite_eq_left hev, ite_eq_left hcond]
        congr 1
        ring
      · have hnot : ¬ Odd (k' + 1 - j) := by
          rw [show k' + 1 - j = (k' - j) + 1 by omega]
          exact fun h ↦ hev (Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp h))
        rw [smul_smul, chebyshevDiffCoeff_def, ite_eq_right hev,
          ite_eq_right fun h ↦ hnot h.2, mul_zero]
    rw [Finset.sum_congr rfl hterm]
    have hsub : ∑ j ∈ Finset.range (k' + 1), chebyshevDiffCoeff (k' + 1) j • T ℝ j =
        ∑ j ∈ Finset.range L, chebyshevDiffCoeff (k' + 1) j • T ℝ j := by
      refine Finset.sum_subset (Finset.range_mono hk.le) fun j _ hjnot ↦ ?_
      have hjge : k' + 1 ≤ j := Nat.not_lt.mp (fun h ↦ hjnot (Finset.mem_range.mpr h))
      rw [chebyshevDiffCoeff_eq_zero_of_le hjge, zero_smul]
    rw [hsub, ← Fin.sum_univ_eq_sum_range]
    rfl

/-- Iterated formal derivative of `T ℝ k` (`k < L`) of order `n : ℕ` via the `n`-th matrix power
`(chebyshevBasisDiffMatrix L ^ n)`. -/
theorem iterate_derivative_T_eq_sum_chebyshevBasisDiffMatrix_pow {L k : ℕ} (hk : k < L) (n : ℕ) :
    Nat.iterate Polynomial.derivative n (T ℝ k) =
      ∑ m : Fin L, (chebyshevBasisDiffMatrix L ^ n) ⟨k, hk⟩ m • T ℝ (m : ℕ) := by
  induction n with
  | zero =>
    rw [Function.iterate_zero_apply, pow_zero]
    trans ∑ m : Fin L, (if (⟨k, hk⟩ : Fin L) = m then (1 : ℝ) else 0) • T ℝ (m : ℕ)
    · rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin L)]
      · simp
      · intro m _ hm
        rw [ite_eq_right hm.symm, zero_smul]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Matrix.one_apply]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Polynomial.derivative_sum]
    have hstep : ∀ j : Fin L,
        Polynomial.derivative ((chebyshevBasisDiffMatrix L ^ n) ⟨k, hk⟩ j • T ℝ (j : ℕ)) =
          ∑ m : Fin L,
            ((chebyshevBasisDiffMatrix L ^ n) ⟨k, hk⟩ j * chebyshevBasisDiffMatrix L j m) •
              T ℝ (m : ℕ) := fun j ↦ by
      rw [Polynomial.derivative_smul, derivative_T_eq_sum_chebyshevBasisDiffMatrix j.isLt,
        Finset.smul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ smul_smul _ _ _
    rw [Finset.sum_congr rfl fun j _ ↦ hstep j, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_smul, pow_succ, Matrix.mul_apply]

/-- Pointwise `n`-th analytic derivative of `t ↦ (T ℝ k).eval t` (`k < L`) at any `x : ℝ` via
the `n`-th power of `chebyshevBasisDiffMatrix L`. -/
theorem iteratedDeriv_eval_T_eq_sum_chebyshevBasisDiffMatrix_pow {L k : ℕ} (hk : k < L)
    (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun t : ℝ ↦ (T ℝ k).eval t) x =
      ∑ m : Fin L, (chebyshevBasisDiffMatrix L ^ n) ⟨k, hk⟩ m * (T ℝ (m : ℕ)).eval x := by
  rw [Polynomial.iteratedDeriv_eval, iterate_derivative_T_eq_sum_chebyshevBasisDiffMatrix_pow hk n,
    Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Polynomial.eval_smul, smul_eq_mul]

end SpectralDiffMatrix

/-! ### Section 2: Chebyshev--Gauss Lagrange Basis Expansions & Matrix Differentiation -/

section ChebyshevGaussLagrange

/-- Trigonometric Chebyshev expansion of the `k`-th Lagrange fundamental polynomial at the `L`
Chebyshev--Gauss nodes `Polynomial.chebyshevTZero L`:
`C (1 / L) * T_0 + ∑ m ∈ Finset.Ico 1 L, C ((2 / L) * T_m(x_k)) * T_m`. -/
@[expose]
def chebyshevLagrangePoly (L : ℕ) (k : Fin L) : ℝ[X] :=
  Polynomial.C (1 / (L : ℝ)) * T ℝ 0 +
    ∑ m ∈ Finset.Ico 1 L,
      Polynomial.C ((2 / (L : ℝ)) * (T ℝ m).eval (Polynomial.chebyshevTZero L k)) * T ℝ m

/-- Definitional unfolding of `PaperLib.Polynomial.Chebyshev.chebyshevLagrangePoly`. -/
theorem chebyshevLagrangePoly_def (L : ℕ) (k : Fin L) :
    chebyshevLagrangePoly L k =
      Polynomial.C (1 / (L : ℝ)) * T ℝ 0 +
        ∑ m ∈ Finset.Ico 1 L,
          Polynomial.C ((2 / (L : ℝ)) * (T ℝ m).eval (Polynomial.chebyshevTZero L k)) *
            T ℝ m :=
  rfl

/-- Discrete orthogonality and exact squared-norm pairing of Chebyshev polynomials `T_m` and `T_n`
(`m, n : Fin L`) at the `L` Chebyshev--Gauss nodes `Polynomial.chebyshevTZero L`. -/
theorem sum_eval_T_mul_chebyshevTZero {L : ℕ} [NeZero L] (m n : Fin L) :
    ∑ j : Fin L,
      (T ℝ (m : ℕ)).eval (Polynomial.chebyshevTZero L j) *
        (T ℝ (n : ℕ)).eval (Polynomial.chebyshevTZero L j) =
      if m = n then (if (m : ℕ) = 0 then (L : ℝ) else (L : ℝ) / 2) else 0 := by
  by_cases hmn : m = n
  · subst hmn
    rw [ite_eq_left rfl]
    by_cases hm0 : (m : ℕ) = 0
    · rw [ite_eq_left hm0, hm0]
      simp
    · rw [ite_eq_right hm0]
      let f : ℝ[X] := T ℝ (m : ℕ) * T ℝ (m : ℕ)
      have hfdeg : f.degree < 2 * L := by
        dsimp only [f]
        rw [Polynomial.degree_mul, degree_T, Int.natAbs_natCast]
        have hlt : (m : ℕ) + (m : ℕ) < 2 * L := by have := m.isLt; omega
        exact_mod_cast hlt
      have hquad := Polynomial.chebyshevT_sumZeroes_eq (NeZero.ne L) hfdeg
      rw [← integral_eq_sumZeroes (NeZero.ne L) hfdeg] at hquad
      have hint : ∫ x, f.eval x ∂measureT = Real.pi / 2 := by
        simp only [f, Polynomial.eval_mul]
        exact integral_T_real_mul_self_measureT_of_ne_zero hm0
      rw [hint] at hquad
      have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
      have hsum : ∑ j : Fin L, f.eval (Polynomial.chebyshevTZero L j) = (L : ℝ) / 2 := by
        have hmul := congrArg ((L : ℝ) / Real.pi * ·) hquad
        field_simp [Real.pi_ne_zero, hL] at hmul
        linarith
      simpa [f, Polynomial.eval_mul] using hsum
  · rw [ite_eq_right hmn]
    exact Polynomial.sum_chebyshevT_discrete_orthogonality m.isLt n.isLt (Fin.val_ne_of_ne hmn)

/-- Nodal Chebyshev evaluation-weight matrix `E_L` whose `(k, m)` entry is
`(if m = 0 then 1 / L else 2 / L) * T_m(chebyshevTZero L k)`. -/
@[expose]
def chebyshevLagrangeEvalMatrix (L : ℕ) : Matrix (Fin L) (Fin L) ℝ :=
  Matrix.of fun (k m : Fin L) ↦
    (if (m : ℕ) = 0 then 1 / (L : ℝ) else 2 / (L : ℝ)) *
      (T ℝ (m : ℕ)).eval (Polynomial.chebyshevTZero L k)

/-- Definitional unfolding of `PaperLib.Polynomial.Chebyshev.chebyshevLagrangeEvalMatrix`. -/
theorem chebyshevLagrangeEvalMatrix_def (L : ℕ) :
    chebyshevLagrangeEvalMatrix L = Matrix.of fun (k m : Fin L) ↦
      (if (m : ℕ) = 0 then 1 / (L : ℝ) else 2 / (L : ℝ)) *
        (T ℝ (m : ℕ)).eval (Polynomial.chebyshevTZero L k) :=
  rfl

/-- Pointwise entry formula for `PaperLib.Polynomial.Chebyshev.chebyshevLagrangeEvalMatrix`. -/
@[simp, grind =]
theorem chebyshevLagrangeEvalMatrix_apply (L : ℕ) (k m : Fin L) :
    chebyshevLagrangeEvalMatrix L k m =
      (if (m : ℕ) = 0 then 1 / (L : ℝ) else 2 / (L : ℝ)) *
        (T ℝ (m : ℕ)).eval (Polynomial.chebyshevTZero L k) :=
  rfl

private lemma chebyshevLagrangePoly_eq_sum_fin {L : ℕ} [NeZero L] (k : Fin L) :
    chebyshevLagrangePoly L k =
      ∑ m : Fin L, Polynomial.C (chebyshevLagrangeEvalMatrix L k m) * T ℝ (m : ℕ) := by
  have hrhs : ∑ m : Fin L, Polynomial.C (chebyshevLagrangeEvalMatrix L k m) * T ℝ (m : ℕ) =
      ∑ m ∈ Finset.range L,
        Polynomial.C ((if m = 0 then 1 / (L : ℝ) else 2 / (L : ℝ)) *
          (T ℝ m).eval (Polynomial.chebyshevTZero L k)) * T ℝ m := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp [chebyshevLagrangeEvalMatrix_apply]
  rw [hrhs, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (NeZero.pos L),
    chebyshevLagrangePoly_def]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm0 : m ≠ 0 := by have := (Finset.mem_Ico.mp hm).1; omega
    simp [hm0]

private lemma degree_chebyshevLagrangePoly_lt {L : ℕ} [NeZero L] (k : Fin L) :
    (chebyshevLagrangePoly L k).degree < L := by
  rw [chebyshevLagrangePoly_eq_sum_fin]
  refine (Polynomial.degree_sum_le _ _).trans_lt
    ((Finset.sup_lt_iff (WithBot.bot_lt_coe L)).mpr fun m _ ↦ ?_)
  refine (Polynomial.degree_mul_le _ _).trans_lt ?_
  rw [degree_T, Int.natAbs_natCast]
  refine (add_le_add Polynomial.degree_C_le le_rfl).trans_lt ?_
  rw [zero_add]
  exact WithBot.coe_lt_coe.mpr m.isLt

private lemma eval_chebyshevLagrangePoly_chebyshevTZero {L : ℕ} [NeZero L] (j k : Fin L) :
    (chebyshevLagrangePoly L k).eval (Polynomial.chebyshevTZero L j) = if j = k then 1 else 0 := by
  let M : Matrix (Fin L) (Fin L) ℝ :=
    Matrix.of fun (r c : Fin L) ↦ (T ℝ (c : ℕ)).eval (Polynomial.chebyshevTZero L r)
  let N : Matrix (Fin L) (Fin L) ℝ := (chebyshevLagrangeEvalMatrix L).transpose
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hNM : N * M = 1 := by
    ext m n
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hmul : ∑ r : Fin L, N m r * M r n =
        (if (m : ℕ) = 0 then 1 / (L : ℝ) else 2 / (L : ℝ)) *
          ∑ r : Fin L,
            (T ℝ (m : ℕ)).eval (Polynomial.chebyshevTZero L r) *
              (T ℝ (n : ℕ)).eval (Polynomial.chebyshevTZero L r) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [N, M, Matrix.transpose_apply, Matrix.of_apply,
        chebyshevLagrangeEvalMatrix_apply]
      ring
    rw [hmul, sum_eval_T_mul_chebyshevTZero m n]
    by_cases hmn : m = n
    · subst hmn
      rw [ite_eq_left rfl, ite_eq_left rfl]
      by_cases hm0 : (m : ℕ) = 0
      · rw [ite_eq_left hm0, ite_eq_left hm0]
        field_simp [hL]
      · rw [ite_eq_right hm0, ite_eq_right hm0]
        field_simp [hL]
    · rw [ite_eq_right hmn, ite_eq_right hmn, mul_zero]
  have hMN : M * N = 1 := _root_.mul_eq_one_comm.mp hNM
  have hjk := congrArg (fun A : Matrix (Fin L) (Fin L) ℝ ↦ A j k) hMN
  rw [Matrix.mul_apply, Matrix.one_apply] at hjk
  rw [chebyshevLagrangePoly_eq_sum_fin, Polynomial.eval_finsetSum, ← hjk]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [M, N, Matrix.transpose_apply, Matrix.of_apply, Polynomial.eval_mul,
    Polynomial.eval_C]
  ring

/-- Exact equality between the `k`-th Lagrange basis polynomial at the Chebyshev--Gauss nodes
`Polynomial.chebyshevTZero L` and its trigonometric Chebyshev expansion
`chebyshevLagrangePoly L k`. -/
theorem lagrangeBasis_chebyshevTZero_eq {L : ℕ} [NeZero L] (k : Fin L) :
    Lagrange.basis Finset.univ (Polynomial.chebyshevTZero L) k =
      chebyshevLagrangePoly L k := by
  have hinj : Set.InjOn (Polynomial.chebyshevTZero L) (Finset.univ : Finset (Fin L)) :=
    (Polynomial.strictAnti_chebyshevTZero L).injective.injOn
  have hdeg1 : (Lagrange.basis Finset.univ (Polynomial.chebyshevTZero L) k).degree <
      (Finset.univ : Finset (Fin L)).card := by
    rw [Lagrange.degree_basis hinj (Finset.mem_univ k), Finset.card_fin]
    exact_mod_cast Nat.sub_lt (NeZero.pos L) one_pos
  have hdeg2 : (chebyshevLagrangePoly L k).degree <
      (Finset.univ : Finset (Fin L)).card := by
    rw [Finset.card_fin]
    exact degree_chebyshevLagrangePoly_lt k
  refine Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ hinj hdeg1 hdeg2 fun j _ ↦ ?_
  rw [eval_chebyshevLagrangePoly_chebyshevTZero j k]
  by_cases hjk : j = k
  · subst hjk
    rw [ite_eq_left rfl, Lagrange.eval_basis_self hinj (Finset.mem_univ j)]
  · rw [ite_eq_right hjk, Lagrange.eval_basis_of_ne (Ne.symm hjk) (Finset.mem_univ j)]

/-- Matrix multiplication formula for the `n`-th analytic derivative of the `k`-th Chebyshev--Gauss
Lagrange basis polynomial at any real point `x : ℝ`:
`iteratedDeriv n (fun t ↦ (Lagrange.basis Finset.univ (Polynomial.chebyshevTZero L) k).eval t) x`
`= ∑ m : Fin L, (chebyshevLagrangeEvalMatrix L * chebyshevBasisDiffMatrix L ^ n) k m * T_m(x)`. -/
theorem iteratedDeriv_lagrangeBasis_chebyshevTZero_eq {L : ℕ} [NeZero L]
    (k : Fin L) (n : ℕ) (x : ℝ) :
    iteratedDeriv n
        (fun t : ℝ ↦ (Lagrange.basis Finset.univ (Polynomial.chebyshevTZero L) k).eval t) x =
      ∑ m : Fin L,
        (chebyshevLagrangeEvalMatrix L * chebyshevBasisDiffMatrix L ^ n) k m *
          (T ℝ (m : ℕ)).eval x := by
  have hpoly : Lagrange.basis Finset.univ (Polynomial.chebyshevTZero L) k =
      ∑ j : Fin L, Polynomial.C (chebyshevLagrangeEvalMatrix L k j) * T ℝ (j : ℕ) :=
    (lagrangeBasis_chebyshevTZero_eq k).trans (chebyshevLagrangePoly_eq_sum_fin k)
  rw [Polynomial.iteratedDeriv_eval, hpoly, Polynomial.iterate_derivative_sum,
    Polynomial.eval_finsetSum]
  have hterm : ∀ j : Fin L,
      (Nat.iterate Polynomial.derivative n
        (Polynomial.C (chebyshevLagrangeEvalMatrix L k j) * T ℝ (j : ℕ))).eval x =
      ∑ m : Fin L,
        (chebyshevLagrangeEvalMatrix L k j * (chebyshevBasisDiffMatrix L ^ n) j m) *
          (T ℝ (m : ℕ)).eval x := fun j ↦ by
    rw [Polynomial.iterate_derivative_C_mul,
      iterate_derivative_T_eq_sum_chebyshevBasisDiffMatrix_pow j.isLt n, Finset.mul_sum,
      Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Polynomial.smul_eq_C_mul, ← mul_assoc, ← Polynomial.C_mul, Polynomial.eval_mul,
      Polynomial.eval_C]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Finset.sum_mul, Matrix.mul_apply]

end ChebyshevGaussLagrange

/-! ### Section 3: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete `L = 3` witness computing `chebyshevBasisDiffMatrix 3`, its square
`(chebyshevBasisDiffMatrix 3) ^ 2`, and nilpotency `(chebyshevBasisDiffMatrix 3) ^ 3 = 0`. -/
private theorem chebyshevBasisDiffMatrix_three_witness :
    chebyshevBasisDiffMatrix 3 = Matrix.of ![![0, 0, 0], ![1, 0, 0], ![0, 4, 0]] ∧
      (chebyshevBasisDiffMatrix 3) ^ 2 = Matrix.of ![![0, 0, 0], ![0, 0, 0], ![4, 0, 0]] ∧
      (chebyshevBasisDiffMatrix 3) ^ 3 = 0 := by
  have hD : chebyshevBasisDiffMatrix 3 = Matrix.of ![![0, 0, 0], ![1, 0, 0], ![0, 4, 0]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [chebyshevDiffCoeff_def]
    norm_num
  have hD2 : (chebyshevBasisDiffMatrix 3) ^ 2 =
    Matrix.of ![![0, 0, 0], ![0, 0, 0], ![4, 0, 0]] := by
    rw [sq, hD]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  have hD3 : (chebyshevBasisDiffMatrix 3) ^ 3 = 0 := by
    rw [pow_succ, hD2, hD]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  exact ⟨hD, hD2, hD3⟩

private lemma chebyshevTZero_three_vals :
    Polynomial.chebyshevTZero 3 0 = Real.sqrt 3 / 2 ∧
      Polynomial.chebyshevTZero 3 1 = 0 ∧
      Polynomial.chebyshevTZero 3 2 = -(Real.sqrt 3 / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Polynomial.chebyshevTZero_def]
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, CharP.cast_eq_zero, mul_zero, zero_add,
      Nat.cast_ofNat]
    rw [show (1 : ℝ) / (2 * 3) * Real.pi = Real.pi / 6 by ring, Real.cos_pi_div_six]
  · rw [Polynomial.chebyshevTZero_def]
    simp only [Fin.coe_ofNat_eq_mod, Nat.one_mod, Nat.cast_one, Nat.cast_ofNat]
    rw [show (2 * 1 + 1 : ℝ) / (2 * 3) * Real.pi = Real.pi / 2 by ring, Real.cos_pi_div_two]
  · rw [Polynomial.chebyshevTZero_def]
    simp only [Fin.coe_ofNat_eq_mod, Nat.mod_succ, Nat.cast_ofNat]
    rw [show (2 * 2 + 1 : ℝ) / (2 * 3) * Real.pi = Real.pi - Real.pi / 6 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_six]

/-- Concrete `L = 3` endpoint witness verifying `iteratedDeriv 1` and `iteratedDeriv 2` of
`Lagrange.basis Finset.univ (Polynomial.chebyshevTZero 3) k` (`k = 0, 1, 2`) at the right
endpoint `x = 1` (where the Chebyshev weight denominator `1 - x ^ 2` vanishes). -/
private theorem chebyshevLagrange_three_endpoint_witness :
    (1 - (1 : ℝ) ^ 2 = 0) ∧
      iteratedDeriv 1
        (fun t : ℝ ↦ (Lagrange.basis Finset.univ (Polynomial.chebyshevTZero 3) 0).eval t) 1 =
        (4 + Real.sqrt 3) / 3 ∧
      iteratedDeriv 2
        (fun t : ℝ ↦ (Lagrange.basis Finset.univ (Polynomial.chebyshevTZero 3) 0).eval t) 1 =
        4 / 3 ∧
      iteratedDeriv 1
        (fun t : ℝ ↦ (Lagrange.basis Finset.univ (Polynomial.chebyshevTZero 3) 1).eval t) 1 =
        -8 / 3 ∧
      iteratedDeriv 2
        (fun t : ℝ ↦ (Lagrange.basis Finset.univ (Polynomial.chebyshevTZero 3) 1).eval t) 1 =
        -8 / 3 ∧
      iteratedDeriv 1
        (fun t : ℝ ↦ (Lagrange.basis Finset.univ (Polynomial.chebyshevTZero 3) 2).eval t) 1 =
        (4 - Real.sqrt 3) / 3 ∧
      iteratedDeriv 2
        (fun t : ℝ ↦ (Lagrange.basis Finset.univ (Polynomial.chebyshevTZero 3) 2).eval t) 1 =
        4 / 3 := by
  obtain ⟨hD, hD2, -⟩ := chebyshevBasisDiffMatrix_three_witness
  obtain ⟨hx0, hx1, hx2⟩ := chebyshevTZero_three_vals
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hE : chebyshevLagrangeEvalMatrix 3 =
      Matrix.of ![![1 / 3, Real.sqrt 3 / 3, 1 / 3],
                  ![1 / 3, 0, -2 / 3],
                  ![1 / 3, -(Real.sqrt 3 / 3), 1 / 3]] := by
    have hsq3div : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
      rw [div_pow, hsq3]
      norm_num
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [chebyshevLagrangeEvalMatrix_apply, T_two, hx0, hx1, hx2, hsq3div] <;>
      norm_num
  have h10 : iteratedDeriv 1
      (fun t : ℝ ↦ (Lagrange.basis Finset.univ (Polynomial.chebyshevTZero 3) 0).eval t) 1 =
      (4 + Real.sqrt 3) / 3 := by
    rw [iteratedDeriv_lagrangeBasis_chebyshevTZero_eq, pow_one, hE, hD, Fin.sum_univ_three]
    simp [Matrix.mul_apply, Fin.sum_univ_three]
    ring
  have h20 : iteratedDeriv 2
      (fun t : ℝ ↦ (Lagrange.basis Finset.univ (Polynomial.chebyshevTZero 3) 0).eval t) 1 =
      4 / 3 := by
    rw [iteratedDeriv_lagrangeBasis_chebyshevTZero_eq, hE, hD2, Fin.sum_univ_three]
    simp [Matrix.mul_apply, Fin.sum_univ_three]
    norm_num
  have h11 : iteratedDeriv 1
      (fun t : ℝ ↦ (Lagrange.basis Finset.univ (Polynomial.chebyshevTZero 3) 1).eval t) 1 =
      -8 / 3 := by
    rw [iteratedDeriv_lagrangeBasis_chebyshevTZero_eq, pow_one, hE, hD, Fin.sum_univ_three]
    simp [Matrix.mul_apply, Fin.sum_univ_three]
    ring
  have h21 : iteratedDeriv 2
      (fun t : ℝ ↦ (Lagrange.basis Finset.univ (Polynomial.chebyshevTZero 3) 1).eval t) 1 =
      -8 / 3 := by
    rw [iteratedDeriv_lagrangeBasis_chebyshevTZero_eq, hE, hD2, Fin.sum_univ_three]
    simp [Matrix.mul_apply, Fin.sum_univ_three]
    ring
  have h12 : iteratedDeriv 1
      (fun t : ℝ ↦ (Lagrange.basis Finset.univ (Polynomial.chebyshevTZero 3) 2).eval t) 1 =
      (4 - Real.sqrt 3) / 3 := by
    rw [iteratedDeriv_lagrangeBasis_chebyshevTZero_eq, pow_one, hE, hD, Fin.sum_univ_three]
    simp [Matrix.mul_apply, Fin.sum_univ_three]
    ring
  have h22 : iteratedDeriv 2
      (fun t : ℝ ↦ (Lagrange.basis Finset.univ (Polynomial.chebyshevTZero 3) 2).eval t) 1 =
      4 / 3 := by
    rw [iteratedDeriv_lagrangeBasis_chebyshevTZero_eq, hE, hD2, Fin.sum_univ_three]
    simp [Matrix.mul_apply, Fin.sum_univ_three]
    norm_num
  exact ⟨by norm_num, h10, h20, h11, h21, h12, h22⟩

/-- Boundary witness at `L = 1`: `chebyshevBasisDiffMatrix 1 = 0`,
`chebyshevLagrangeEvalMatrix 1 = 1`, `chebyshevLagrangePoly 1 0 = 1`,
`Lagrange.basis Finset.univ (Polynomial.chebyshevTZero 1) 0 = 1`, and all positive-order
derivatives of the 1-node Lagrange basis polynomial vanish identically. -/
private theorem chebyshevSpectral_one_witness (n : ℕ) (x : ℝ) :
    chebyshevBasisDiffMatrix 1 = 0 ∧
      chebyshevLagrangeEvalMatrix 1 = 1 ∧
      chebyshevLagrangePoly 1 0 = 1 ∧
      Lagrange.basis Finset.univ (Polynomial.chebyshevTZero 1) 0 = 1 ∧
      iteratedDeriv n
        (fun t : ℝ ↦ (Lagrange.basis Finset.univ (Polynomial.chebyshevTZero 1) 0).eval t) x =
        if n = 0 then 1 else 0 := by
  have hD : chebyshevBasisDiffMatrix 1 = 0 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [chebyshevDiffCoeff_def]
  have hE : chebyshevLagrangeEvalMatrix 1 = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp
  have hP : chebyshevLagrangePoly 1 0 = 1 := by
    simp [chebyshevLagrangePoly_def]
  have hL : Lagrange.basis Finset.univ (Polynomial.chebyshevTZero 1) 0 = 1 :=
    (lagrangeBasis_chebyshevTZero_eq 0).trans hP
  have hderiv : iteratedDeriv n
      (fun t : ℝ ↦ (Lagrange.basis Finset.univ (Polynomial.chebyshevTZero 1) 0).eval t) x =
      if n = 0 then 1 else 0 := by
    rw [iteratedDeriv_lagrangeBasis_chebyshevTZero_eq]
    cases n with
    | zero =>
      simp [hE]
    | succ m =>
      simp [hD]
  exact ⟨hD, hE, hP, hL, hderiv⟩

/-- Sharpness witness for strict triangularity and degree truncation: `chebyshevBasisDiffMatrix 2`
has vanishing upper entry `(0, 1)` and nonzero lower entry `(1, 0)`, while
`(T ℝ 2).derivative = 4 * X` has degree `1 < 2` whereas `(T ℝ 3).derivative = 12 * X ^ 2 - 3` has
degree `2` and therefore cannot lie in the `L = 2` span `Polynomial.degreeLE ℝ 1`. -/
private theorem chebyshevBasisDiffMatrix_sharpness_witness :
    chebyshevBasisDiffMatrix 2 0 1 = 0 ∧
      chebyshevBasisDiffMatrix 2 1 0 = 1 ∧
      (T ℝ 2).derivative ∉ Polynomial.degreeLE ℝ 0 ∧
      (T ℝ 3).derivative ∉ Polynomial.degreeLE ℝ 1 := by
  have h01 : chebyshevBasisDiffMatrix 2 0 1 = 0 :=
    chebyshevBasisDiffMatrix_eq_zero_of_le (by decide : (0 : Fin 2) ≤ 1)
  have h10 : chebyshevBasisDiffMatrix 2 1 0 = 1 := by
    simp [chebyshevDiffCoeff_def]
  have hdeg2 : (T ℝ 2).derivative ∉ Polynomial.degreeLE ℝ 0 := by
    rw [Polynomial.mem_degreeLE, not_le, show (T ℝ 2).derivative = 4 * Polynomial.X by
      rw [T_two]; simp; ring]
    have h4X : (4 * Polynomial.X : ℝ[X]).degree = 1 := by
      rw [← Polynomial.C_ofNat, Polynomial.degree_C_mul_X (by norm_num)]
    rw [h4X]
    exact WithBot.coe_lt_coe.mpr Nat.one_pos
  have hdeg3 : (T ℝ 3).derivative ∉ Polynomial.degreeLE ℝ 1 := by
    have hT3 : T ℝ 3 = 4 * Polynomial.X ^ 3 - 3 * Polynomial.X := by
      have h := T_add_two ℝ 1
      rw [show (1 : ℤ) + 2 = 3 by rfl, show (1 : ℤ) + 1 = 2 by rfl, T_two, T_one] at h
      rw [h]
      ring
    have hd3 : (T ℝ 3).derivative = 12 * Polynomial.X ^ 2 - 3 := by
      rw [hT3]
      simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_ofNat,
        zero_mul, Polynomial.derivative_X_pow_succ, Nat.cast_ofNat, map_add, map_one, zero_add,
        Polynomial.derivative_X, mul_one]
      rw [Polynomial.C_ofNat]
      ring
    rw [Polynomial.mem_degreeLE, not_le, hd3]
    have hdeg : (12 * Polynomial.X ^ 2 - 3 : ℝ[X]).degree = 2 := by
      compute_degree!
    rw [hdeg]
    exact WithBot.coe_lt_coe.mpr (by decide)
  exact ⟨h01, h10, hdeg2, hdeg3⟩

end Witnesses

end PaperLib.Polynomial.Chebyshev
