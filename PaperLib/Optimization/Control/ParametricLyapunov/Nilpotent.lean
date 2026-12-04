/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Control.ParametricLyapunov.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Optimization.Control.Controllability.Gramian
import Mathlib.Algebra.Order.Chebyshev

/-!
# Nilpotent Parametric Lyapunov Equations and Fixed-Interval Scaling Bounds

This module specializes the parametric Lyapunov equation (PLE)
$$A^\top P + P A - P (B B^\top) P = -\gamma P$$
over `ℝ` to controllable pairs `(A, B)` with nilpotent drift `A` (`Spec_ℂ(A) = {0}`):

1. **Structural Loewner inequalities & two-sided derivative bounds**: positivity for `γ > 0`,
   simplification `pleTraceShift A γ = card ι * γ`, trace identities for `P(γ)` and `P'(γ)`,
   quadratic Loewner bounds `P(γ) B Bᵀ P(γ) ≤ n γ P(γ)`, `Aᵀ P(γ) A ≤ 3 n^2 γ^2 P(γ)`, and
   `P'(γ) B Bᵀ P'(γ) ≤ n P'(γ)`, and two-sided derivative bounds
   `(n γ)⁻¹ P(γ) ≤ P'(γ) ≤ (δ_c / (n γ)) P(γ)` with `1 ≤ δ_c`.
2. **Matrix exponential truncation & exponential-weight Hankel positivity**: exact finite
   polynomial truncation of `exp ((-s) • A)` when `A ^ α = 0`, factorial evaluation and positive
   definiteness of the exponential-moment Hankel matrix `PaperLib.Matrix.expMomentHankel`.
3. **Fixed-interval two-sided scaling bounds & zero-drift specialization**: change-of-variables
   Gramian bounds on `(0, γ₀]` inverted via `Matrix.PosDef.inv_le_inv` to yield
   `μ₁ γ ^ (2 α(A) - 1) • 1 ≤ P(γ) ≤ μ₂ γ • 1`, together with the exact closed form
   `P(γ) = γ • (B * Bᵀ)⁻¹` and `γ₀`-independent lower bound when `A = 0`.
4. **Concrete `Fin 2` witnesses**: the double-integrator nilpotent system (`α(A) = 2`, `δ = 3`)
   with explicit constants `μ₁ = 1 / 3` and `μ₂ = 3` on `(0, 1]`, and the zero-drift system
   `A = 0`, `B = diag(1, 2)` (`α(A) = 1`, `μ₁ = 1 / 4` for all `γ > 0`).

## Main definitions

- `PaperLib.Matrix.expMomentHankel`: the `r × r` symmetric exponential-weight Hankel matrix with
  entries `(expMomentHankel r)_{i, j} = ∫ u in Set.Ioi 0, Real.exp (-u) * u ^ (i + j) = (i + j)!`.

## Main results

- `PaperLib.Matrix.pleTraceShift_eq_card_mul_of_nilpotent`,
  `PaperLib.Matrix.pleShiftedGramian_posDef_of_nilpotent`,
  `PaperLib.Matrix.pleSol_posDef_of_nilpotent`,
  `PaperLib.Matrix.trace_transpose_mul_pleSol_mul_nilpotent`,
  `PaperLib.Matrix.trace_transpose_mul_deriv_pleSol_mul_nilpotent`,
  `PaperLib.Matrix.pleSol_mul_bbt_mul_pleSol_le`,
  `PaperLib.Matrix.transpose_mul_pleSol_mul_le`,
  `PaperLib.Matrix.deriv_pleSol_mul_bbt_mul_deriv_pleSol_le`,
  `PaperLib.Matrix.pleSol_div_card_mul_le_deriv_pleSol`,
  `PaperLib.Matrix.one_le_pleDeltaC_of_nilpotent`,
  `PaperLib.Matrix.deriv_pleSol_le_deltaC_div`.
- `PaperLib.Matrix.exp_neg_smul_eq_sum_of_pow_eq_zero`,
  `PaperLib.Matrix.expMomentHankel_def`, `PaperLib.Matrix.expMomentHankel_apply`,
  `PaperLib.Matrix.expMomentHankel_eq_factorial`,
  `PaperLib.Matrix.posDef_expMomentHankel`.
- `PaperLib.Matrix.exists_pleShiftedGramian_le_on_Ioc`,
  `PaperLib.Matrix.exists_le_pleShiftedGramian_on_Ioc`,
  `PaperLib.Matrix.exists_loewner_bounds_pleSol_on_Ioc`,
  `PaperLib.Matrix.pleSol_zero_drift_eq`,
  `PaperLib.Matrix.exists_loewner_lower_pleSol_of_zero_drift`.

## References

- Nicholas J. Higham, *Functions of Matrices: Theory and Computation*, SIAM, 2008,
  doi:10.1137/1.9780898717778.
- Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in
  Mathematics, American Mathematical Society, 2012, doi:10.1090/gsm/140.
- Roger A. Horn and Charles R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press,
  2012, doi:10.1017/cbo9781139020411.
- Peter Benner, Jing-Rebecca Li, and Thilo Penzl, *Numerical solution of large-scale Lyapunov
  equations, Riccati equations, and linear-quadratic optimal control problems*, Numerical Linear
  Algebra with Applications 15 (2008), no. 9, 755--777, doi:10.1002/nla.622.
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial Set
open scoped Matrix MatrixOrder
open _root_.Matrix

namespace PaperLib.Matrix

/-! ### 1. Structural Loewner Inequalities and Two-Sided Derivative Bounds -/

section TraceShiftNilpotent

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- When all complex characteristic roots of `A` vanish,
`pleTraceShift A γ = (Fintype.card ι : ℝ) * γ`. -/
theorem pleTraceShift_eq_card_mul_of_nilpotent {A : Matrix ι ι ℝ}
    (hnil : ∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 → z = 0) (γ : ℝ) :
    pleTraceShift A γ = (Fintype.card ι : ℝ) * γ := by
  rw [pleTraceShift_def, trace_eq_zero_of_forall_aeval_eq_zero hnil, mul_zero, zero_add]

end TraceShiftNilpotent

section StructuralBounds

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Nonempty ι]
  {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}

private lemma minRealPart_lt_of_nilpotent {A : Matrix ι ι ℝ}
    (hnil : ∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 → z = 0) {γ : ℝ} (hγ : 0 < γ) :
    -2 * minRealPartEigenvalue A < γ := by
  rw [minRealPartEigenvalue_eq_zero_of_forall_aeval_eq_zero hnil, mul_zero]; exact hγ

/-- For controllable `(A, B)` with nilpotent drift `A` and `0 < γ`, `pleShiftedGramian A B γ` is
positive definite. -/
theorem pleShiftedGramian_posDef_of_nilpotent (hctrl : A.IsControllable B)
    (hnil : ∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 → z = 0) {γ : ℝ} (hγ : 0 < γ) :
    (pleShiftedGramian A B γ).PosDef :=
  posDef_pleShiftedGramian hctrl (minRealPart_lt_of_nilpotent hnil hγ)

/-- For controllable `(A, B)` with nilpotent drift `A` and `0 < γ`, `pleSol A B γ` is positive
definite. -/
theorem pleSol_posDef_of_nilpotent (hctrl : A.IsControllable B)
    (hnil : ∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 → z = 0) {γ : ℝ} (hγ : 0 < γ) :
    (pleSol A B γ).PosDef :=
  posDef_pleSol hctrl (minRealPart_lt_of_nilpotent hnil hγ)

/-- First nilpotent PLE trace identity:
`(Bᵀ * pleSol A B γ * B).trace = (Fintype.card ι : ℝ) * γ`. -/
theorem trace_transpose_mul_pleSol_mul_nilpotent (hctrl : A.IsControllable B)
    (hnil : ∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 → z = 0) {γ : ℝ} (hγ : 0 < γ) :
    (Bᵀ * pleSol A B γ * B).trace = (Fintype.card ι : ℝ) * γ := by
  rw [trace_transpose_mul_pleSol_mul hctrl (minRealPart_lt_of_nilpotent hnil hγ),
    pleTraceShift_eq_card_mul_of_nilpotent hnil]

/-- Nilpotent derivative trace identity:
`(Bᵀ * deriv (pleSol A B) γ * B).trace = (Fintype.card ι : ℝ)`. -/
theorem trace_transpose_mul_deriv_pleSol_mul_nilpotent (hctrl : A.IsControllable B)
    (hnil : ∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 → z = 0) {γ : ℝ} (hγ : 0 < γ) :
    (Bᵀ * deriv (pleSol A B) γ * B).trace = (Fintype.card ι : ℝ) :=
  trace_transpose_mul_deriv_pleSol_mul hctrl (minRealPart_lt_of_nilpotent hnil hγ)

omit [DecidableEq ι] [Fintype κ] [Nonempty ι] in
private lemma posSemidef_mul_posSemidef_mul_le {P Q : Matrix ι ι ℝ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) : P * Q * P ≤ (Q * P).trace • P := by
  classical
  let Ph : Matrix ι ι ℝ := posSemidefRpow (1 / 2 : ℝ) P
  have hPh_symm : Ph.IsSymm := isSymm_posSemidefRpow (1 / 2 : ℝ) P
  have hPh_sq : Ph * Ph = P := by
    dsimp only [Ph]
    rw [posSemidefRpow_mul_posSemidefRpow hP, add_halves, posSemidefRpow_one hP.isHermitian]
  have hcongr := loewner_congr_isSymm
    (PosSemidef.le_trace_smul_one_of_real (PosSemidef.congr_isSymm hQ hPh_symm)) hPh_symm
  have htr : (Ph * Q * Ph).trace = (Q * P).trace := by
    rw [_root_.Matrix.trace_mul_cycle, hPh_sq, _root_.Matrix.trace_mul_comm]
  have hL : Ph * (Ph * Q * Ph) * Ph = P * Q * P := by
    calc Ph * (Ph * Q * Ph) * Ph = (Ph * Ph) * Q * (Ph * Ph) := by
          simp only [_root_.Matrix.mul_assoc]
      _ = P * Q * P := by rw [hPh_sq]
  have hR : Ph * ((Ph * Q * Ph).trace • (1 : Matrix ι ι ℝ)) * Ph = (Q * P).trace • P := by
    rw [htr, _root_.Matrix.mul_smul, _root_.Matrix.mul_one, _root_.Matrix.smul_mul, hPh_sq]
  rwa [hL, hR] at hcongr

/-- Quadratic input Loewner bound for nilpotent PLEs:
`pleSol A B γ * (B * Bᵀ) * pleSol A B γ ≤ ((Fintype.card ι : ℝ) * γ) • pleSol A B γ`. -/
theorem pleSol_mul_bbt_mul_pleSol_le (hctrl : A.IsControllable B)
    (hnil : ∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 → z = 0) {γ : ℝ} (hγ : 0 < γ) :
    pleSol A B γ * (B * Bᵀ) * pleSol A B γ ≤ ((Fintype.card ι : ℝ) * γ) • pleSol A B γ := by
  have hQ : (B * Bᵀ).PosSemidef := by
    simpa only [_root_.Matrix.conjTranspose_eq_transpose_of_trivial] using
      _root_.Matrix.posSemidef_self_mul_conjTranspose B
  have htr : (B * Bᵀ * pleSol A B γ).trace = (Fintype.card ι : ℝ) * γ := by
    rw [_root_.Matrix.trace_mul_comm (B * Bᵀ), ← _root_.Matrix.mul_assoc,
      _root_.Matrix.trace_mul_comm _ Bᵀ, ← _root_.Matrix.mul_assoc,
      trace_transpose_mul_pleSol_mul_nilpotent hctrl hnil hγ]
  simpa only [htr] using
    posSemidef_mul_posSemidef_mul_le (pleSol_posDef_of_nilpotent hctrl hnil hγ).posSemidef hQ

/-- Quadratic drift Loewner bound for nilpotent PLEs:
`Aᵀ * pleSol A B γ * A ≤ (3 * (Fintype.card ι : ℝ) ^ 2 * γ ^ 2) • pleSol A B γ`. -/
theorem transpose_mul_pleSol_mul_le (hctrl : A.IsControllable B)
    (hnil : ∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 → z = 0) {γ : ℝ} (hγ : 0 < γ) :
    Aᵀ * pleSol A B γ * A ≤ (3 * (Fintype.card ι : ℝ) ^ 2 * γ ^ 2) • pleSol A B γ := by
  have hγ' := minRealPart_lt_of_nilpotent hnil hγ
  have hP := posDef_pleSol hctrl hγ'
  let Ph : Matrix ι ι ℝ := posSemidefRpow (1 / 2 : ℝ) (pleSol A B γ)
  let Pnh : Matrix ι ι ℝ := posSemidefRpow (-1 / 2 : ℝ) (pleSol A B γ)
  have hPh_symm : Ph.IsSymm := isSymm_posSemidefRpow (1 / 2 : ℝ) (pleSol A B γ)
  have hPnh_symm : Pnh.IsSymm := isSymm_posSemidefRpow (-1 / 2 : ℝ) (pleSol A B γ)
  have hPh_sq : Ph * Ph = pleSol A B γ := by
    dsimp only [Ph]
    rw [posSemidefRpow_mul_posSemidefRpow hP.posSemidef, add_halves,
      posSemidefRpow_one hP.isHermitian]
  have hPnh_sq : Pnh * Pnh = pleShiftedGramian A B γ := by
    dsimp only [Pnh]
    rw [posSemidefRpow_mul_posSemidefRpow hP.posSemidef,
      show (-1 / 2 : ℝ) + -1 / 2 = -1 by norm_num, posSemidefRpow_eq_rpow_of_posDef hP,
      ← CFC.inverse_eq_rpow_neg_one hP.isStrictlyPositive,
      ← _root_.Matrix.nonsing_inv_eq_ringInverse, pleSol_def]
    exact _root_.Matrix.nonsing_inv_nonsing_inv _
      ((_root_.Matrix.isUnit_iff_isUnit_det _).mp (posDef_pleShiftedGramian hctrl hγ').isUnit)
  have hPh_nh : Ph * Pnh = 1 := by
    dsimp only [Ph, Pnh]
    rw [posSemidefRpow_mul_posSemidefRpow hP.posSemidef,
      show (1 / 2 : ℝ) + -1 / 2 = 0 by norm_num, posSemidefRpow_zero_of_posDef hP]
  have hPnh_h : Pnh * Ph = 1 := by
    dsimp only [Ph, Pnh]
    rw [posSemidefRpow_mul_posSemidefRpow hP.posSemidef,
      show (-1 / 2 : ℝ) + 1 / 2 = 0 by norm_num, posSemidefRpow_zero_of_posDef hP]
  let A₁ : Matrix ι ι ℝ := Ph * A * Pnh
  have hA₁_psd : (A₁ᵀ * A₁).PosSemidef := by
    simpa only [_root_.Matrix.conjTranspose_eq_transpose_of_trivial] using
      _root_.Matrix.posSemidef_conjTranspose_mul_self A₁
  have hA₁_tr_eq : (A₁ᵀ * A₁).trace =
      (pleSol A B γ * A * pleShiftedGramian A B γ * Aᵀ).trace := by
    calc (A₁ᵀ * A₁).trace = ((Ph * A * Pnh) * (Pnh * Aᵀ * Ph)).trace := by
          rw [_root_.Matrix.trace_mul_comm]
          simp only [A₁, _root_.Matrix.transpose_mul, hPh_symm.eq, hPnh_symm.eq,
            _root_.Matrix.mul_assoc]
      _ = (Ph * (A * (Pnh * Pnh) * Aᵀ) * Ph).trace := by simp only [_root_.Matrix.mul_assoc]
      _ = (pleSol A B γ * A * pleShiftedGramian A B γ * Aᵀ).trace := by
          rw [hPnh_sq, _root_.Matrix.trace_mul_comm _ Ph, ← _root_.Matrix.mul_assoc, hPh_sq]
          simp only [_root_.Matrix.mul_assoc]
  have hsim := trace_pleSol_mul_pleShiftedGramian hctrl hγ'
  rw [trace_eq_zero_of_forall_aeval_eq_zero hnil, trace_sq_eq_zero_of_forall_aeval_eq_zero hnil,
    pleTraceShift_eq_card_mul_of_nilpotent hnil] at hsim
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have htr_le : (A₁ᵀ * A₁).trace ≤ 3 * (Fintype.card ι : ℝ) ^ 2 * γ ^ 2 := by
    rw [hA₁_tr_eq]
    have hratio : ((Fintype.card ι : ℝ) - 1) / (2 * (Fintype.card ι : ℝ)) ≤ 3 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have hcoeff := mul_le_mul_of_nonneg_right hratio (sq_nonneg ((Fintype.card ι : ℝ) * γ))
    linarith [hsim, show 3 * ((Fintype.card ι : ℝ) * γ) ^ 2 =
      3 * (Fintype.card ι : ℝ) ^ 2 * γ ^ 2 by ring]
  have hmid : A₁ᵀ * A₁ ≤ (3 * (Fintype.card ι : ℝ) ^ 2 * γ ^ 2) • (1 : Matrix ι ι ℝ) :=
    (PosSemidef.le_trace_smul_one_of_real hA₁_psd).trans
      (_root_.Matrix.le_iff.mpr (by
        rw [← sub_smul]; exact PosSemidef.one.smul (sub_nonneg.mpr htr_le)))
  have hcongr := loewner_congr_isSymm hmid hPh_symm
  have hL : Ph * (A₁ᵀ * A₁) * Ph = Aᵀ * pleSol A B γ * A := by
    have hA₁T : A₁ᵀ = Pnh * Aᵀ * Ph := by
      simp only [A₁, _root_.Matrix.transpose_mul, hPh_symm.eq, hPnh_symm.eq,
        _root_.Matrix.mul_assoc]
    rw [hA₁T]
    calc Ph * (Pnh * Aᵀ * Ph * (Ph * A * Pnh)) * Ph
        = (Ph * Pnh) * Aᵀ * (Ph * Ph) * A * (Pnh * Ph) := by simp only [_root_.Matrix.mul_assoc]
      _ = Aᵀ * pleSol A B γ * A := by
          rw [hPh_nh, hPnh_h, hPh_sq, _root_.Matrix.one_mul, _root_.Matrix.mul_one]
  have hR : Ph * ((3 * (Fintype.card ι : ℝ) ^ 2 * γ ^ 2) • (1 : Matrix ι ι ℝ)) * Ph =
      (3 * (Fintype.card ι : ℝ) ^ 2 * γ ^ 2) • pleSol A B γ := by
    rw [_root_.Matrix.mul_smul, _root_.Matrix.mul_one, _root_.Matrix.smul_mul, hPh_sq]
  rwa [hL, hR] at hcongr

/-- Quadratic input Loewner bound for the PLE derivative:
`deriv (pleSol A B) γ * (B * Bᵀ) * deriv (pleSol A B) γ ≤`
`(Fintype.card ι : ℝ) • deriv (pleSol A B) γ`. -/
theorem deriv_pleSol_mul_bbt_mul_deriv_pleSol_le (hctrl : A.IsControllable B)
    (hnil : ∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 → z = 0) {γ : ℝ} (hγ : 0 < γ) :
    deriv (pleSol A B) γ * (B * Bᵀ) * deriv (pleSol A B) γ ≤
      (Fintype.card ι : ℝ) • deriv (pleSol A B) γ := by
  have hP' := (posDef_deriv_pleSol hctrl (minRealPart_lt_of_nilpotent hnil hγ)).posSemidef
  have hQ : (B * Bᵀ).PosSemidef := by
    simpa only [_root_.Matrix.conjTranspose_eq_transpose_of_trivial] using
      _root_.Matrix.posSemidef_self_mul_conjTranspose B
  have htr : (B * Bᵀ * deriv (pleSol A B) γ).trace = (Fintype.card ι : ℝ) := by
    rw [_root_.Matrix.trace_mul_comm (B * Bᵀ), ← _root_.Matrix.mul_assoc,
      _root_.Matrix.trace_mul_comm _ Bᵀ, ← _root_.Matrix.mul_assoc,
      trace_transpose_mul_deriv_pleSol_mul_nilpotent hctrl hnil hγ]
  simpa only [htr] using posSemidef_mul_posSemidef_mul_le hP' hQ

/-- Nilpotent derivative Loewner lower bound:
`(1 / ((Fintype.card ι : ℝ) * γ)) • pleSol A B γ ≤ deriv (pleSol A B) γ`. -/
theorem pleSol_div_card_mul_le_deriv_pleSol (hctrl : A.IsControllable B)
    (hnil : ∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 → z = 0) {γ : ℝ} (hγ : 0 < γ) :
    (1 / ((Fintype.card ι : ℝ) * γ)) • pleSol A B γ ≤ deriv (pleSol A B) γ := by
  simpa only [pleTraceShift_eq_card_mul_of_nilpotent hnil] using
    pleSol_div_traceShift_le_deriv hctrl (minRealPart_lt_of_nilpotent hnil hγ)

/-- Under controllability and nilpotent drift `A`, `1 ≤ pleDeltaC A B`. -/
theorem one_le_pleDeltaC_of_nilpotent (hctrl : A.IsControllable B)
    (hnil : ∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 → z = 0) :
    1 ≤ pleDeltaC A B :=
  one_le_pleDeltaC ⟨0, by simpa using hnil⟩ hctrl

/-- Nilpotent derivative Loewner upper bound:
`deriv (pleSol A B) γ ≤ (pleDeltaC A B / ((Fintype.card ι : ℝ) * γ)) • pleSol A B γ`. -/
theorem deriv_pleSol_le_deltaC_div (hctrl : A.IsControllable B)
    (hnil : ∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 → z = 0) {γ : ℝ} (hγ : 0 < γ) :
    deriv (pleSol A B) γ ≤ (pleDeltaC A B / ((Fintype.card ι : ℝ) * γ)) • pleSol A B γ := by
  simpa only [pleTraceShift_eq_card_mul_of_nilpotent hnil] using
    deriv_pleSol_le_of_forall_aeval_eq ⟨0, by simpa using hnil⟩ hctrl
      (minRealPart_lt_of_nilpotent hnil hγ)

end StructuralBounds

/-! ### 2. Matrix Exponential Truncation and Exponential-Weight Hankel Positivity -/

section ExponentialTruncation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If `A ^ α = 0`, then `NormedSpace.exp ((-s) • A)` truncates exactly to the finite polynomial
`∑ k ∈ Finset.range α, ((-s) ^ k / (k.factorial : ℝ)) • A ^ k`. -/
theorem exp_neg_smul_eq_sum_of_pow_eq_zero {A : Matrix ι ι ℝ} {α : ℕ}
    (hA : A ^ α = 0) (s : ℝ) :
    NormedSpace.exp ((-s) • A) =
      ∑ k ∈ Finset.range α, ((-s) ^ k / (k.factorial : ℝ)) • A ^ k := by
  rw [NormedSpace.exp_eq_tsum_rat]; dsimp only
  have hterm : ∀ k : ℕ, ((k.factorial : ℚ)⁻¹) • ((-s) • A) ^ k =
      ((-s) ^ k / (k.factorial : ℝ)) • A ^ k := fun k ↦ by
    rw [smul_pow]; ext i j; simp [Rat.smul_def]; ring
  simp_rw [hterm]
  refine tsum_eq_sum fun k hk ↦ ?_
  have hle : α ≤ k := by simpa [Finset.mem_range] using hk
  have hpow : A ^ k = 0 := by rw [← Nat.add_sub_of_le hle, pow_add, hA, _root_.Matrix.zero_mul]
  rw [hpow, smul_zero]

private lemma exp_smul_one_eq (c : ℝ) :
    NormedSpace.exp (c • (1 : Matrix ι ι ℝ)) = Real.exp c • (1 : Matrix ι ι ℝ) := by
  rw [_root_.Matrix.smul_one_eq_diagonal, _root_.Matrix.exp_diagonal]
  ext i j; by_cases hij : i = j <;> simp [hij, Pi.coe_exp, Real.exp_eq_exp_ℝ]

end ExponentialTruncation

section HankelMatrix

private lemma integral_exp_neg_mul_pow_eq_factorial (m : ℕ) :
    ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * u ^ m = (m.factorial : ℝ) := by
  have hg := Real.Gamma_eq_integral (s := (m : ℝ) + 1) (by positivity)
  rw [Real.Gamma_nat_eq_factorial] at hg; rw [hg]
  exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
    rw [add_sub_cancel_right, Real.rpow_natCast]

/-- The `r × r` symmetric exponential-weight Hankel matrix with entries
`(expMomentHankel r)_{i, j} = ∫ u in Set.Ioi 0, Real.exp (-u) * u ^ (i + j) = (i + j)!`. -/
def expMomentHankel (r : ℕ) : Matrix (Fin r) (Fin r) ℝ :=
  _root_.Matrix.of fun i j ↦ ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * u ^ ((i : ℕ) + (j : ℕ))

/-- Definitional expansion of `PaperLib.Matrix.expMomentHankel`. -/
theorem expMomentHankel_def (r : ℕ) :
    expMomentHankel r =
      _root_.Matrix.of fun i j : Fin r ↦
        ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * u ^ ((i : ℕ) + (j : ℕ)) := by rfl

/-- Entrywise evaluation of `PaperLib.Matrix.expMomentHankel`. -/
@[simp, grind =]
theorem expMomentHankel_apply (r : ℕ) (i j : Fin r) :
    expMomentHankel r i j =
      ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * u ^ ((i : ℕ) + (j : ℕ)) := by rfl

/-- Factorial evaluation `(expMomentHankel r i j) = (((i : ℕ) + (j : ℕ)).factorial : ℝ)`. -/
theorem expMomentHankel_eq_factorial (r : ℕ) (i j : Fin r) :
    expMomentHankel r i j = (((i : ℕ) + (j : ℕ)).factorial : ℝ) := by
  rw [expMomentHankel_apply]
  exact integral_exp_neg_mul_pow_eq_factorial ((i : ℕ) + (j : ℕ))

private lemma exp_neg_poly_sq_expand (k : ℕ) (a : Fin k → ℝ) (u : ℝ) :
    Real.exp (-u) * (∑ j : Fin k, a j * u ^ (j : ℕ)) ^ 2 =
      ∑ i : Fin k, ∑ j : Fin k, (a i * a j) * (Real.exp (-u) * u ^ ((i : ℕ) + (j : ℕ))) := by
  rw [sq, Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pow_add]; ring

private lemma integrableOn_exp_neg_poly_sq (k : ℕ) (a : Fin k → ℝ) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * (∑ j : Fin k, a j * u ^ (j : ℕ)) ^ 2)
      (Set.Ioi 0) := by
  rw [show (fun u : ℝ ↦ Real.exp (-u) * (∑ j : Fin k, a j * u ^ (j : ℕ)) ^ 2) =
      fun u ↦ ∑ i : Fin k, ∑ j : Fin k,
        (a i * a j) * (Real.exp (-u) * u ^ ((i : ℕ) + (j : ℕ)))
      from funext (exp_neg_poly_sq_expand k a)]
  exact integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
    (PaperLib.Real.integrableOn_exp_neg_mul_pow ((i : ℕ) + (j : ℕ))).const_mul (a i * a j)

/-- For every `r : ℕ`, the exponential-weight Hankel matrix `expMomentHankel r` is positive
definite. -/
theorem posDef_expMomentHankel (r : ℕ) : (expMomentHankel r).PosDef := by
  have hsymm : (expMomentHankel r).IsHermitian := by
    rw [isHermitian_iff_isSymm]; ext i j; simp [expMomentHankel_apply, add_comm]
  refine posDef_iff_dotProduct_mulVec.mpr ⟨hsymm, fun x hx ↦ ?_⟩
  obtain ⟨c, hc_pos, hc_le⟩ := PaperLib.Real.exists_pos_mul_sum_sq_le_integral_exp_neg_poly_sq r
  have hquad : x ⬝ᵥ (expMomentHankel r *ᵥ x) =
      ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * (∑ j : Fin r, x j * u ^ (j : ℕ)) ^ 2 := by
    rw [show (fun u : ℝ ↦ Real.exp (-u) * (∑ j : Fin r, x j * u ^ (j : ℕ)) ^ 2) =
        fun u ↦ ∑ i : Fin r, ∑ j : Fin r,
          (x i * x j) * (Real.exp (-u) * u ^ ((i : ℕ) + (j : ℕ)))
        from funext (exp_neg_poly_sq_expand r x),
      integral_finsetSum (Finset.univ : Finset (Fin r)) fun i _ ↦
        integrable_finsetSum (Finset.univ : Finset (Fin r)) fun j _ ↦
          (PaperLib.Real.integrableOn_exp_neg_mul_pow ((i : ℕ) + (j : ℕ))).const_mul (x i * x j)]
    simp only [dotProduct, _root_.Matrix.mulVec, expMomentHankel_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, integral_finsetSum (Finset.univ : Finset (Fin r)) fun j _ ↦
      (PaperLib.Real.integrableOn_exp_neg_mul_pow ((i : ℕ) + (j : ℕ))).const_mul (x i * x j)]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul]; ring
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hx
  have hsum_pos : 0 < ∑ j : Fin r, (x j) ^ 2 :=
    Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero hj₀⟩
  rw [star_trivial, hquad]
  exact (mul_pos hc_pos hsum_pos).trans_le (hc_le x)

end HankelMatrix

/-! ### 3. Fixed-Interval Two-Sided Scaling Bounds and Zero-Drift Formula -/

section FixedIntervalScaling

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Nonempty ι]
  {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}

omit [Fintype κ] [Nonempty ι] in
private lemma inv_smul_one_eq {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix ι ι ℝ))⁻¹ = c⁻¹ • (1 : Matrix ι ι ℝ) :=
  _root_.Matrix.inv_eq_right_inv <| by
    rw [_root_.Matrix.smul_mul, _root_.Matrix.mul_smul, _root_.Matrix.one_mul, smul_smul,
      mul_inv_cancel₀ hc, one_smul]

private lemma gamma_mul_dotProduct_pleShiftedGramian_eq
    (hnil : ∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 → z = 0)
    {γ : ℝ} (hγ : 0 < γ) (v : ι → ℝ) :
    γ * (v ⬝ᵥ (pleShiftedGramian A B γ *ᵥ v)) =
      ∑ j : κ, ∫ u in Set.Ioi (0 : ℝ),
        Real.exp (-u) * (∑ k : Fin (maxJordanOrderAtMinRealPart A),
          (((-1 : ℝ) ^ (k : ℕ) / (((k : ℕ).factorial : ℝ) * γ ^ (k : ℕ))) *
            (Bᵀ *ᵥ ((Aᵀ ^ (k : ℕ)) *ᵥ v)) j) * u ^ (k : ℕ)) ^ 2 := by
  let α : ℕ := maxJordanOrderAtMinRealPart A
  let a : κ → Fin α → ℝ := fun j k ↦
    ((-1 : ℝ) ^ (k : ℕ) / (((k : ℕ).factorial : ℝ) * γ ^ (k : ℕ))) *
      (Bᵀ *ᵥ ((Aᵀ ^ (k : ℕ)) *ᵥ v)) j
  have hpowAT : Aᵀ ^ α = 0 := by
    rw [← _root_.Matrix.transpose_pow, pow_maxJordanOrderAtMinRealPart_eq_zero hnil,
      _root_.Matrix.transpose_zero]
  have hF : (-(A + (γ / 2) • (1 : Matrix ι ι ℝ))).IsHurwitzStable :=
    (isHurwitzStable_neg_add_smul_iff A γ).mpr (minRealPart_lt_of_nilpotent hnil hγ)
  have hquad := hF.dotProduct_infiniteControllabilityGramian_mulVec B v
  rw [← pleShiftedGramian_def, integral_Ici_eq_integral_Ioi] at hquad
  have hexp_split : ∀ s : ℝ,
      NormedSpace.exp (s • (-(A + (γ / 2) • (1 : Matrix ι ι ℝ)))ᵀ) =
        Real.exp (-(γ / 2) * s) • NormedSpace.exp ((-s) • Aᵀ) := fun s ↦ by
    have hsmul : s • (-(A + (γ / 2) • (1 : Matrix ι ι ℝ)))ᵀ =
        (-s) • Aᵀ + (-(γ / 2) * s) • (1 : Matrix ι ι ℝ) := by
      ext i j; by_cases hij : i = j <;> simp [hij]; ring
    rw [hsmul, _root_.Matrix.exp_add_of_commute _ _
      (((Commute.one_right Aᵀ).smul_left (-s)).smul_right (-(γ / 2) * s)),
      exp_smul_one_eq, _root_.Matrix.mul_smul, _root_.Matrix.mul_one]
  have hint_eq : ∀ s : ℝ,
      (Bᵀ *ᵥ (NormedSpace.exp (s • (-(A + (γ / 2) • (1 : Matrix ι ι ℝ)))ᵀ) *ᵥ v)) ⬝ᵥ
          (Bᵀ *ᵥ (NormedSpace.exp (s • (-(A + (γ / 2) • (1 : Matrix ι ι ℝ)))ᵀ) *ᵥ v)) =
        Real.exp (-(γ * s)) * ∑ j : κ, (∑ k : Fin α, a j k * (γ * s) ^ (k : ℕ)) ^ 2 := fun s ↦ by
    rw [hexp_split s, _root_.Matrix.smul_mulVec, _root_.Matrix.mulVec_smul, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Real.exp_add,
      show -(γ / 2) * s + -(γ / 2) * s = -(γ * s) by ring]
    congr 1
    rw [exp_neg_smul_eq_sum_of_pow_eq_zero hpowAT s, _root_.Matrix.sum_mulVec,
      _root_.Matrix.mulVec_sum]
    simp only [dotProduct, _root_.Matrix.smul_mulVec, _root_.Matrix.mulVec_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Finset.sum_range, sq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsum_j : ∑ k : Fin α, ((-s) ^ (k : ℕ) / ((k : ℕ).factorial : ℝ)) *
          (Bᵀ *ᵥ ((Aᵀ ^ (k : ℕ)) *ᵥ v)) j = ∑ k : Fin α, a j k * (γ * s) ^ (k : ℕ) :=
      Finset.sum_congr rfl fun k _ ↦ by
        dsimp only [a]; have hγpow : γ ^ (k : ℕ) ≠ 0 := pow_ne_zero _ hγ.ne'
        rw [mul_pow, show (-s) ^ (k : ℕ) = (-1 : ℝ) ^ (k : ℕ) * s ^ (k : ℕ) by
          rw [← mul_pow]; simp]
        field_simp [hγpow]
    rw [hsum_j]
  have hg := MeasureTheory.integral_comp_mul_left_Ioi'
    (fun u : ℝ ↦ Real.exp (-u) * ∑ j : κ, (∑ k : Fin α, a j k * u ^ (k : ℕ)) ^ 2) 0 hγ
  rw [mul_zero] at hg
  calc γ * (v ⬝ᵥ (pleShiftedGramian A B γ *ᵥ v))
      = γ • ∫ s in Set.Ioi (0 : ℝ),
          Real.exp (-(γ * s)) * ∑ j : κ, (∑ k : Fin α, a j k * (γ * s) ^ (k : ℕ)) ^ 2 := by
        rw [smul_eq_mul, hquad]; congr 1
        exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ hint_eq s
    _ = ∫ u in Set.Ioi (0 : ℝ),
          ∑ j : κ, Real.exp (-u) * (∑ k : Fin α, a j k * u ^ (k : ℕ)) ^ 2 :=
        hg.trans (setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ Finset.mul_sum _ _ _)
    _ = ∑ j : κ, ∫ u in Set.Ioi (0 : ℝ),
          Real.exp (-u) * (∑ k : Fin α, a j k * u ^ (k : ℕ)) ^ 2 :=
        integral_finsetSum (Finset.univ : Finset κ) fun j _ ↦ integrableOn_exp_neg_poly_sq α (a j)

omit [Nonempty ι] in
private lemma sum_coeff_sq_eq (v : ι → ℝ) {α : ℕ} {γ : ℝ} (k : Fin α) :
    ∑ j : κ, ((((-1 : ℝ) ^ (k : ℕ) / (((k : ℕ).factorial : ℝ) * γ ^ (k : ℕ))) *
        (Bᵀ *ᵥ ((Aᵀ ^ (k : ℕ)) *ᵥ v)) j)) ^ 2 =
      (1 / (((k : ℕ).factorial : ℝ) ^ 2 * γ ^ (2 * (k : ℕ)))) *
        ∑ j : κ, ((Bᵀ *ᵥ ((Aᵀ ^ (k : ℕ)) *ᵥ v)) j) ^ 2 := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_pow, div_pow, mul_pow, ← pow_mul (-1 : ℝ), mul_comm (k : ℕ) 2,
    pow_mul (-1 : ℝ), neg_one_sq, one_pow, ← pow_mul, mul_comm (k : ℕ) 2]

private lemma controllabilityGramian_maxJordanOrder_posDef (hctrl : A.IsControllable B)
    (hnil : ∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 → z = 0) :
    (controllabilityGramian A B (maxJordanOrderAtMinRealPart A)).PosDef := by
  let α : ℕ := maxJordanOrderAtMinRealPart A
  have hpow : A ^ α = 0 := pow_maxJordanOrderAtMinRealPart_eq_zero hnil
  have heq : controllabilityGramian A B α = controllabilityGramian A B (Fintype.card ι) := by
    rw [controllabilityGramian_def, controllabilityGramian_def]
    refine Finset.sum_subset (Finset.range_mono (maxJordanOrderAtMinRealPart_le_card A))
      fun k _ hkn ↦ ?_
    have hk_le : α ≤ k := by simpa [Finset.mem_range] using hkn
    have hAk : A ^ k = 0 := by rw [← Nat.add_sub_of_le hk_le, pow_add, hpow, _root_.Matrix.zero_mul]
    simp [hAk]
  rw [heq]; exact isControllable_iff_posDef_controllabilityGramian_card.mp hctrl

/-- **Fixed-interval Loewner upper bound on `pleShiftedGramian A B γ`**: for any `γ₀ > 0`, there
exists `M₁ > 0` such that `pleShiftedGramian A B γ ≤ (M₁ / γ ^ (2 * α(A) - 1)) • 1` for all
`γ ∈ Set.Ioc 0 γ₀`. -/
theorem exists_pleShiftedGramian_le_on_Ioc (hctrl : A.IsControllable B)
    (hnil : ∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 → z = 0) :
    ∀ γ₀ > 0, ∃ M₁ > 0, ∀ γ ∈ Set.Ioc (0 : ℝ) γ₀,
      pleShiftedGramian A B γ ≤
        (M₁ / γ ^ (2 * maxJordanOrderAtMinRealPart A - 1)) • (1 : Matrix ι ι ℝ) := by
  intro γ₀ hγ₀
  let α : ℕ := maxJordanOrderAtMinRealPart A
  have hα_pos : 0 < α := one_le_maxJordanOrderAtMinRealPart A
  let M₁ : ℝ := (α : ℝ) * ∑ k : Fin α,
    (γ₀ ^ (2 * (α - 1) - 2 * (k : ℕ)) / (((k : ℕ).factorial : ℝ) ^ 2)) *
      ((A ^ (k : ℕ) * B) * (A ^ (k : ℕ) * B)ᵀ).trace * (((2 * (k : ℕ)).factorial : ℝ))
  have hB_tr_pos : 0 < (B * Bᵀ).trace := by
    have hB_ne : B ≠ 0 := IsControllable.ne_zero_of_nonempty hctrl
    obtain ⟨i₀, j₀, hij₀⟩ : ∃ i₀ : ι, ∃ j₀ : κ, B i₀ j₀ ≠ 0 := by
      by_contra h; push Not at h; exact hB_ne (ext fun i j ↦ h i j)
    rw [show (B * Bᵀ).trace = ∑ i : ι, ∑ j : κ, (B i j) ^ 2 by
      simp only [_root_.Matrix.trace, _root_.Matrix.diag, _root_.Matrix.mul_apply,
        _root_.Matrix.transpose_apply, sq]]
    exact Finset.sum_pos' (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      ⟨i₀, Finset.mem_univ i₀, Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
        ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero hij₀⟩⟩
  have hM₁_pos : 0 < M₁ := by
    refine mul_pos (Nat.cast_pos.mpr hα_pos)
      (Finset.sum_pos' (fun k _ ↦ ?_) ⟨⟨0, hα_pos⟩, Finset.mem_univ _, ?_⟩)
    · have hpsd : ((A ^ (k : ℕ) * B) * (A ^ (k : ℕ) * B)ᵀ).PosSemidef := by
        simpa only [_root_.Matrix.conjTranspose_eq_transpose_of_trivial] using
          _root_.Matrix.posSemidef_self_mul_conjTranspose (A ^ (k : ℕ) * B)
      have htr_nn := hpsd.trace_nonneg; positivity
    · simp only [pow_zero, _root_.Matrix.one_mul, Nat.factorial_zero, Nat.cast_one,
        one_pow, div_one, mul_one, mul_zero, tsub_zero]
      exact mul_pos (pow_pos hγ₀ _) hB_tr_pos
  refine ⟨M₁, hM₁_pos, fun γ hγ ↦ ?_⟩
  have hγ_pos : 0 < γ := hγ.1; have hγ_le : γ ≤ γ₀ := hγ.2
  rw [_root_.Matrix.le_iff, _root_.Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_iff_isSymm.mpr
      ((isSymm_one.smul _).sub (isSymm_pleShiftedGramian A B γ)), fun v ↦ ?_⟩
  rw [star_trivial, _root_.Matrix.sub_mulVec, dotProduct_sub, _root_.Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul, _root_.Matrix.one_mulVec, sub_nonneg]
  let a : κ → Fin α → ℝ := fun j k ↦
    ((-1 : ℝ) ^ (k : ℕ) / (((k : ℕ).factorial : ℝ) * γ ^ (k : ℕ))) *
      (Bᵀ *ᵥ ((Aᵀ ^ (k : ℕ)) *ᵥ v)) j
  have hquad : γ * (v ⬝ᵥ (pleShiftedGramian A B γ *ᵥ v)) =
      ∑ j : κ, ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * (∑ k : Fin α, a j k * u ^ (k : ℕ)) ^ 2 :=
    gamma_mul_dotProduct_pleShiftedGramian_eq hnil hγ_pos v
  have hsum_j_int : ∀ j : κ,
      ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * (∑ k : Fin α, a j k * u ^ (k : ℕ)) ^ 2 ≤
        (α : ℝ) * ∑ k : Fin α, (a j k) ^ 2 * (((2 * (k : ℕ)).factorial : ℝ)) := fun j ↦ by
    have hcs : ∀ u : ℝ,
        Real.exp (-u) * (∑ k : Fin α, a j k * u ^ (k : ℕ)) ^ 2 ≤
          (α : ℝ) * ∑ k : Fin α, (a j k) ^ 2 * (Real.exp (-u) * u ^ (2 * (k : ℕ))) := fun u ↦ by
      have hsq := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin α)))
        (f := fun k ↦ a j k * u ^ (k : ℕ))
      rw [Finset.card_fin] at hsq
      refine (mul_le_mul_of_nonneg_left hsq (Real.exp_pos (-u)).le).trans_eq ?_
      rw [← mul_assoc, mul_comm (Real.exp (-u)), mul_assoc, Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_pow, ← pow_mul, mul_comm (k : ℕ) 2]; ring
    have hint_rhs : IntegrableOn
        (fun u : ℝ ↦ (α : ℝ) * ∑ k : Fin α, (a j k) ^ 2 * (Real.exp (-u) * u ^ (2 * (k : ℕ))))
        (Set.Ioi 0) :=
      (integrable_finsetSum (Finset.univ : Finset (Fin α)) fun k _ ↦
        (PaperLib.Real.integrableOn_exp_neg_mul_pow (2 * (k : ℕ))).const_mul
          ((a j k) ^ 2)).const_mul _
    refine (setIntegral_mono_on (integrableOn_exp_neg_poly_sq α (a j)) hint_rhs
      measurableSet_Ioi fun u _ ↦ hcs u).trans_eq ?_
    rw [integral_const_mul,
      integral_finsetSum (Finset.univ : Finset (Fin α)) fun k _ ↦
        (PaperLib.Real.integrableOn_exp_neg_mul_pow (2 * (k : ℕ))).const_mul ((a j k) ^ 2)]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by
      rw [integral_const_mul, integral_exp_neg_mul_pow_eq_factorial]
  have hsum_all : γ * (v ⬝ᵥ (pleShiftedGramian A B γ *ᵥ v)) ≤
      (α : ℝ) * ∑ k : Fin α, (∑ j : κ, (a j k) ^ 2) * (((2 * (k : ℕ)).factorial : ℝ)) := by
    rw [hquad]
    refine (Finset.sum_le_sum fun j _ ↦ hsum_j_int j).trans_eq ?_
    rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul _ _ _).symm
  have hterm_k : ∀ k : Fin α,
      (∑ j : κ, (a j k) ^ 2) * (((2 * (k : ℕ)).factorial : ℝ)) ≤
        ((γ₀ ^ (2 * (α - 1) - 2 * (k : ℕ)) / (((k : ℕ).factorial : ℝ) ^ 2)) *
          ((A ^ (k : ℕ) * B) * (A ^ (k : ℕ) * B)ᵀ).trace *
          (((2 * (k : ℕ)).factorial : ℝ)) / γ ^ (2 * (α - 1))) * (v ⬝ᵥ v) := fun k ↦ by
    let Qk : Matrix ι ι ℝ := (A ^ (k : ℕ) * B) * (A ^ (k : ℕ) * B)ᵀ
    have hQk_psd : Qk.PosSemidef := by
      simpa only [Qk, _root_.Matrix.conjTranspose_eq_transpose_of_trivial] using
        _root_.Matrix.posSemidef_self_mul_conjTranspose (A ^ (k : ℕ) * B)
    have hQk_tr_nn : 0 ≤ Qk.trace := hQk_psd.trace_nonneg
    have hv_dot_nn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
    have hdot_le : ∑ j : κ, ((Bᵀ *ᵥ ((Aᵀ ^ (k : ℕ)) *ᵥ v)) j) ^ 2 ≤ Qk.trace * (v ⬝ᵥ v) := by
      have hvec : ∑ j : κ, ((Bᵀ *ᵥ ((Aᵀ ^ (k : ℕ)) *ᵥ v)) j) ^ 2 = v ⬝ᵥ (Qk *ᵥ v) := by
        have hQk_eq : Qk = (Bᵀ * Aᵀ ^ (k : ℕ))ᵀ * (Bᵀ * Aᵀ ^ (k : ℕ)) := by
          simp only [Qk, _root_.Matrix.transpose_mul, _root_.Matrix.transpose_pow,
            _root_.Matrix.transpose_transpose]
        symm
        rw [hQk_eq, ← _root_.Matrix.mulVec_mulVec, _root_.Matrix.dotProduct_mulVec,
          _root_.Matrix.vecMul_transpose, ← _root_.Matrix.mulVec_mulVec]
        simp [dotProduct, sq]
      rw [hvec]
      simpa only [star_trivial, _root_.Matrix.sub_mulVec, dotProduct_sub, _root_.Matrix.smul_mulVec,
        dotProduct_smul, smul_eq_mul, _root_.Matrix.one_mulVec, sub_nonneg] using
        (_root_.Matrix.le_iff.mp
          (PosSemidef.le_trace_smul_one_of_real hQk_psd)).dotProduct_mulVec_nonneg v
    have hk_le : 2 * (k : ℕ) ≤ 2 * (α - 1) := by have := k.isLt; omega
    have hpow_le :
        (γ ^ (2 * (k : ℕ)))⁻¹ ≤ γ₀ ^ (2 * (α - 1) - 2 * (k : ℕ)) / γ ^ (2 * (α - 1)) := by
      have hsub : γ ^ (2 * (α - 1)) = γ ^ (2 * (k : ℕ)) * γ ^ (2 * (α - 1) - 2 * (k : ℕ)) := by
        rw [← pow_add, Nat.add_sub_of_le hk_le]
      have hpos1 : (0 : ℝ) < γ ^ (2 * (k : ℕ)) := pow_pos hγ_pos _
      have hpos2 : (0 : ℝ) < γ ^ (2 * (α - 1) - 2 * (k : ℕ)) := pow_pos hγ_pos _
      rw [hsub, inv_le_iff_one_le_mul₀ hpos1]
      calc (1 : ℝ) = γ ^ (2 * (α - 1) - 2 * (k : ℕ)) / γ ^ (2 * (α - 1) - 2 * (k : ℕ)) :=
            (div_self hpos2.ne').symm
        _ ≤ γ₀ ^ (2 * (α - 1) - 2 * (k : ℕ)) / γ ^ (2 * (α - 1) - 2 * (k : ℕ)) :=
            div_le_div_of_nonneg_right (pow_le_pow_left₀ hγ_pos.le hγ_le _) hpos2.le
        _ = γ₀ ^ (2 * (α - 1) - 2 * (k : ℕ)) /
              (γ ^ (2 * (k : ℕ)) * γ ^ (2 * (α - 1) - 2 * (k : ℕ))) * γ ^ (2 * (k : ℕ)) := by
            field_simp [hpos1.ne', hpos2.ne']
    rw [show ∑ j : κ, (a j k) ^ 2 = _ from sum_coeff_sq_eq (A := A) (B := B) v k]
    calc (1 / (((k : ℕ).factorial : ℝ) ^ 2 * γ ^ (2 * (k : ℕ)))) *
          (∑ j : κ, ((Bᵀ *ᵥ ((Aᵀ ^ (k : ℕ)) *ᵥ v)) j) ^ 2) * (((2 * (k : ℕ)).factorial : ℝ))
        ≤ (1 / (((k : ℕ).factorial : ℝ) ^ 2 * γ ^ (2 * (k : ℕ)))) *
            (Qk.trace * (v ⬝ᵥ v)) * (((2 * (k : ℕ)).factorial : ℝ)) := by gcongr
      _ = ((γ ^ (2 * (k : ℕ)))⁻¹ / (((k : ℕ).factorial : ℝ) ^ 2)) *
            Qk.trace * (((2 * (k : ℕ)).factorial : ℝ)) * (v ⬝ᵥ v) := by ring
      _ ≤ ((γ₀ ^ (2 * (α - 1) - 2 * (k : ℕ)) / γ ^ (2 * (α - 1))) /
            (((k : ℕ).factorial : ℝ) ^ 2)) * Qk.trace * (((2 * (k : ℕ)).factorial : ℝ)) *
            (v ⬝ᵥ v) := by gcongr
      _ = ((γ₀ ^ (2 * (α - 1) - 2 * (k : ℕ)) / (((k : ℕ).factorial : ℝ) ^ 2)) *
            Qk.trace * (((2 * (k : ℕ)).factorial : ℝ)) / γ ^ (2 * (α - 1))) * (v ⬝ᵥ v) := by ring
  have hγ_final : γ * (v ⬝ᵥ (pleShiftedGramian A B γ *ᵥ v)) ≤
      (M₁ / γ ^ (2 * (α - 1))) * (v ⬝ᵥ v) :=
    hsum_all.trans <|
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hterm_k k)
        (Nat.cast_nonneg α)).trans_eq (by simp only [M₁, ← Finset.sum_mul, ← Finset.sum_div]; ring)
  have hexp_eq : 2 * α - 1 = 2 * (α - 1) + 1 := by omega
  have h_res : v ⬝ᵥ (pleShiftedGramian A B γ *ᵥ v) ≤
      (M₁ / γ ^ (2 * α - 1)) * (v ⬝ᵥ v) := by
    calc v ⬝ᵥ (pleShiftedGramian A B γ *ᵥ v)
        = γ⁻¹ * (γ * (v ⬝ᵥ (pleShiftedGramian A B γ *ᵥ v))) := by field_simp [hγ_pos.ne']
      _ ≤ γ⁻¹ * ((M₁ / γ ^ (2 * (α - 1))) * (v ⬝ᵥ v)) :=
          mul_le_mul_of_nonneg_left hγ_final (inv_nonneg.mpr hγ_pos.le)
      _ = (M₁ / γ ^ (2 * α - 1)) * (v ⬝ᵥ v) := by rw [hexp_eq, pow_succ']; field_simp [hγ_pos.ne']
  exact h_res

/-- **Fixed-interval Loewner lower bound on `pleShiftedGramian A B γ`**: for any `γ₀ > 0`, there
exists `c₂ > 0` such that `(c₂ / γ) • 1 ≤ pleShiftedGramian A B γ` for all `γ ∈ Set.Ioc 0 γ₀`. -/
theorem exists_le_pleShiftedGramian_on_Ioc (hctrl : A.IsControllable B)
    (hnil : ∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 → z = 0) :
    ∀ γ₀ > 0, ∃ c₂ > 0, ∀ γ ∈ Set.Ioc (0 : ℝ) γ₀,
      (c₂ / γ) • (1 : Matrix ι ι ℝ) ≤ pleShiftedGramian A B γ := by
  intro γ₀ hγ₀
  let α : ℕ := maxJordanOrderAtMinRealPart A
  have hα_pos : 0 < α := one_le_maxJordanOrderAtMinRealPart A
  obtain ⟨c_hankel, hc_hankel, hc_le⟩ :=
    PaperLib.Real.exists_pos_mul_sum_sq_le_integral_exp_neg_poly_sq α
  have hG_pd : (controllabilityGramian A B α).PosDef :=
    controllabilityGramian_maxJordanOrder_posDef hctrl hnil
  have hne : (Finset.univ : Finset (Fin α)).Nonempty := ⟨⟨0, hα_pos⟩, Finset.mem_univ _⟩
  let w_min : ℝ := (Finset.univ : Finset (Fin α)).inf' hne
    (fun k ↦ 1 / (((k : ℕ).factorial : ℝ) ^ 2 * γ₀ ^ (2 * (k : ℕ))))
  have hw_pos : 0 < w_min := (Finset.lt_inf'_iff _).mpr fun k _ ↦ by positivity
  let c₂ : ℝ := c_hankel * w_min * hG_pd.isHermitian.minEigenvalue
  refine ⟨c₂, mul_pos (mul_pos hc_hankel hw_pos) hG_pd.minEigenvalue_pos, fun γ hγ ↦ ?_⟩
  have hγ_pos : 0 < γ := hγ.1; have hγ_le : γ ≤ γ₀ := hγ.2
  rw [_root_.Matrix.le_iff, _root_.Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_iff_isSymm.mpr
      ((isSymm_pleShiftedGramian A B γ).sub (isSymm_one.smul _)), fun v ↦ ?_⟩
  rw [star_trivial, _root_.Matrix.sub_mulVec, dotProduct_sub, _root_.Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul, _root_.Matrix.one_mulVec, sub_nonneg]
  let a : κ → Fin α → ℝ := fun j k ↦
    ((-1 : ℝ) ^ (k : ℕ) / (((k : ℕ).factorial : ℝ) * γ ^ (k : ℕ))) *
      (Bᵀ *ᵥ ((Aᵀ ^ (k : ℕ)) *ᵥ v)) j
  have hquad : γ * (v ⬝ᵥ (pleShiftedGramian A B γ *ᵥ v)) =
      ∑ j : κ, ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * (∑ k : Fin α, a j k * u ^ (k : ℕ)) ^ 2 :=
    gamma_mul_dotProduct_pleShiftedGramian_eq hnil hγ_pos v
  have hsum1 : c_hankel * ∑ k : Fin α,
      (1 / (((k : ℕ).factorial : ℝ) ^ 2 * γ ^ (2 * (k : ℕ)))) *
        ∑ j : κ, ((Bᵀ *ᵥ ((Aᵀ ^ (k : ℕ)) *ᵥ v)) j) ^ 2 ≤
      γ * (v ⬝ᵥ (pleShiftedGramian A B γ *ᵥ v)) := by
    rw [hquad]
    calc c_hankel * ∑ k : Fin α,
            (1 / (((k : ℕ).factorial : ℝ) ^ 2 * γ ^ (2 * (k : ℕ)))) *
              ∑ j : κ, ((Bᵀ *ᵥ ((Aᵀ ^ (k : ℕ)) *ᵥ v)) j) ^ 2
        = ∑ j : κ, c_hankel * ∑ k : Fin α, (a j k) ^ 2 := by
          rw [← Finset.mul_sum]; congr 1
          simp_rw [← sum_coeff_sq_eq (A := A) (B := B) v]; exact Finset.sum_comm
      _ ≤ ∑ j : κ, ∫ u in Set.Ioi (0 : ℝ),
            Real.exp (-u) * (∑ k : Fin α, a j k * u ^ (k : ℕ)) ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ hc_le (a j)
  have hw_le : ∀ k : Fin α,
      w_min ≤ 1 / (((k : ℕ).factorial : ℝ) ^ 2 * γ ^ (2 * (k : ℕ))) := fun k ↦
    (Finset.inf'_le (fun m : Fin α ↦ 1 / (((m : ℕ).factorial : ℝ) ^ 2 * γ₀ ^ (2 * (m : ℕ))))
      (Finset.mem_univ k)).trans <| one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hγ_pos.le hγ_le _) (sq_nonneg _))
  have hdot_G : ∑ k : Fin α, ∑ j : κ, ((Bᵀ *ᵥ ((Aᵀ ^ (k : ℕ)) *ᵥ v)) j) ^ 2 =
      v ⬝ᵥ (controllabilityGramian A B α *ᵥ v) := by
    rw [dotProduct_controllabilityGramian_mulVec, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [dotProduct, sq]
  have hlow_sum : c_hankel * w_min * (v ⬝ᵥ (controllabilityGramian A B α *ᵥ v)) ≤
      γ * (v ⬝ᵥ (pleShiftedGramian A B γ *ᵥ v)) := by
    calc c_hankel * w_min * (v ⬝ᵥ (controllabilityGramian A B α *ᵥ v))
        = c_hankel * ∑ k : Fin α, w_min * ∑ j : κ, ((Bᵀ *ᵥ ((Aᵀ ^ (k : ℕ)) *ᵥ v)) j) ^ 2 := by
          rw [← hdot_G, ← Finset.mul_sum]; ring
      _ ≤ c_hankel * ∑ k : Fin α,
            (1 / (((k : ℕ).factorial : ℝ) ^ 2 * γ ^ (2 * (k : ℕ)))) *
              ∑ j : κ, ((Bᵀ *ᵥ ((Aᵀ ^ (k : ℕ)) *ᵥ v)) j) ^ 2 := by
          gcongr with k; exact hw_le k
      _ ≤ γ * (v ⬝ᵥ (pleShiftedGramian A B γ *ᵥ v)) := hsum1
  have hG_bound : c₂ * (v ⬝ᵥ v) ≤ γ * (v ⬝ᵥ (pleShiftedGramian A B γ *ᵥ v)) :=
    (show c₂ * (v ⬝ᵥ v) = (c_hankel * w_min) * (hG_pd.isHermitian.minEigenvalue * (v ⬝ᵥ v)) by
      dsimp only [c₂]; ring).trans_le <|
      ((mul_le_mul_of_nonneg_left (hG_pd.isHermitian.minEigenvalue_mul_dotProduct_le v)
        (mul_nonneg hc_hankel.le hw_pos.le)).trans_eq (by ring)).trans hlow_sum
  have h_res : (c₂ / γ) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (pleShiftedGramian A B γ *ᵥ v) := by
    calc (c₂ / γ) * (v ⬝ᵥ v) = γ⁻¹ * (c₂ * (v ⬝ᵥ v)) := by ring
      _ ≤ γ⁻¹ * (γ * (v ⬝ᵥ (pleShiftedGramian A B γ *ᵥ v))) :=
          mul_le_mul_of_nonneg_left hG_bound (inv_nonneg.mpr hγ_pos.le)
      _ = v ⬝ᵥ (pleShiftedGramian A B γ *ᵥ v) := by field_simp [hγ_pos.ne']
  exact h_res

/-- **Fixed-interval two-sided scaling bounds for nilpotent PLEs**: for any fixed `γ₀ > 0`, there
exist `μ₁, μ₂ > 0` such that
`(μ₁ * γ ^ (2 * maxJordanOrderAtMinRealPart A - 1)) • 1 ≤ pleSol A B γ ≤ (μ₂ * γ) • 1`
for all `γ ∈ Set.Ioc 0 γ₀`. -/
theorem exists_loewner_bounds_pleSol_on_Ioc (hctrl : A.IsControllable B)
    (hnil : ∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 → z = 0) :
    ∀ γ₀ > 0, ∃ μ₁ > 0, ∃ μ₂ > 0, ∀ γ ∈ Set.Ioc (0 : ℝ) γ₀,
      (μ₁ * γ ^ (2 * maxJordanOrderAtMinRealPart A - 1)) • (1 : Matrix ι ι ℝ) ≤ pleSol A B γ ∧
        pleSol A B γ ≤ (μ₂ * γ) • (1 : Matrix ι ι ℝ) := by
  intro γ₀ hγ₀
  obtain ⟨M₁, hM₁, hW_up⟩ := exists_pleShiftedGramian_le_on_Ioc hctrl hnil γ₀ hγ₀
  obtain ⟨c₂, hc₂, hW_lo⟩ := exists_le_pleShiftedGramian_on_Ioc hctrl hnil γ₀ hγ₀
  refine ⟨M₁⁻¹, inv_pos.mpr hM₁, c₂⁻¹, inv_pos.mpr hc₂, fun γ hγ ↦ ?_⟩
  have hγ_pos : 0 < γ := hγ.1
  have hW_pd := pleShiftedGramian_posDef_of_nilpotent hctrl hnil hγ_pos
  have hlo : (M₁⁻¹ * γ ^ (2 * maxJordanOrderAtMinRealPart A - 1)) • (1 : Matrix ι ι ℝ) ≤
      pleSol A B γ := by
    have hanti := hW_pd.inv_le_inv (hW_up γ hγ)
    have hcoeff : M₁ / γ ^ (2 * maxJordanOrderAtMinRealPart A - 1) ≠ 0 := by positivity
    rw [inv_smul_one_eq hcoeff, ← pleSol_def] at hanti
    rwa [inv_div, div_eq_mul_inv, mul_comm _ M₁⁻¹] at hanti
  have hup : pleSol A B γ ≤ (c₂⁻¹ * γ) • (1 : Matrix ι ι ℝ) := by
    have hanti := (_root_.Matrix.PosDef.one.smul (div_pos hc₂ hγ_pos)).inv_le_inv (hW_lo γ hγ)
    rw [inv_smul_one_eq (div_pos hc₂ hγ_pos).ne', ← pleSol_def] at hanti
    rwa [inv_div, div_eq_mul_inv, mul_comm _ c₂⁻¹] at hanti
  exact ⟨hlo, hup⟩

private lemma bbt_posDef_of_zero_drift (hctrl : A.IsControllable B) (hA : A = 0) :
    (B * Bᵀ).PosDef := by
  have hBBt_eq : controllabilityGramian A B (Fintype.card ι) = B * Bᵀ := by
    rw [controllabilityGramian_def]
    have hsub : Finset.range (Fintype.card ι) = insert 0
        ((Finset.range (Fintype.card ι)).erase 0) :=
      (Finset.insert_erase (Finset.mem_range.mpr Fintype.card_pos)).symm
    rw [hsub, Finset.sum_insert (Finset.notMem_erase 0 _), pow_zero, _root_.Matrix.one_mul]
    have hzero : ∑ k ∈ (Finset.range (Fintype.card ι)).erase 0, (A ^ k * B) * (A ^ k * B)ᵀ = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [hA, zero_pow (Finset.mem_erase.mp hk).1, _root_.Matrix.zero_mul,
          _root_.Matrix.transpose_zero, _root_.Matrix.mul_zero]
    rw [hzero, add_zero]
  exact hBBt_eq ▸ isControllable_iff_posDef_controllabilityGramian_card.mp hctrl

/-- **Exact closed form for zero-drift PLEs (`α(A) = 1`)**: if `(A, B)` is controllable and `A = 0`,
then `pleSol A B γ = γ • (B * Bᵀ)⁻¹` for every `γ > 0`. -/
theorem pleSol_zero_drift_eq (hctrl : A.IsControllable B) (hA : A = 0) {γ : ℝ} (hγ : 0 < γ) :
    pleSol A B γ = γ • (B * Bᵀ)⁻¹ := by
  have hBBt_pd := bbt_posDef_of_zero_drift hctrl hA
  have hBBt_det : IsUnit (B * Bᵀ).det := (_root_.Matrix.isUnit_iff_isUnit_det _).mp hBBt_pd.isUnit
  refine pleSol_eq_of_posDef hctrl (hBBt_pd.inv.smul hγ) ?_
  rw [hA, _root_.Matrix.transpose_zero, _root_.Matrix.zero_mul, _root_.Matrix.mul_zero, add_zero,
    zero_sub, _root_.Matrix.smul_mul, _root_.Matrix.mul_smul, _root_.Matrix.smul_mul,
    _root_.Matrix.nonsing_inv_mul _ hBBt_det, _root_.Matrix.one_mul, smul_smul]

/-- **`γ₀`-independent Loewner lower bound for zero-drift PLEs (`A = 0`)**: there exists
`μ₁ > 0` (independent of `γ₀`) such that `(μ₁ * γ) • 1 ≤ pleSol A B γ` for all `γ > 0`. -/
theorem exists_loewner_lower_pleSol_of_zero_drift (hctrl : A.IsControllable B) (hA : A = 0) :
    ∃ μ₁ > 0, ∀ γ > 0, (μ₁ * γ) • (1 : Matrix ι ι ℝ) ≤ pleSol A B γ := by
  have hBBt_pd := bbt_posDef_of_zero_drift hctrl hA
  have htr_pos : 0 < (B * Bᵀ).trace := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    let e₀ : ι → ℝ := Pi.single i₀ (1 : ℝ)
    have he₀ : e₀ ≠ 0 := fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [e₀] using congrFun h i₀)
    have hpos := hBBt_pd.dotProduct_mulVec_pos he₀
    have hnn :=
      (_root_.Matrix.le_iff.mp
        (PosSemidef.le_trace_smul_one_of_real hBBt_pd.posSemidef)).dotProduct_mulVec_nonneg e₀
    simp only [star_trivial, _root_.Matrix.sub_mulVec, dotProduct_sub, _root_.Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul, _root_.Matrix.one_mulVec, sub_nonneg,
      show e₀ ⬝ᵥ e₀ = (1 : ℝ) by simp [e₀]] at hnn
    rw [star_trivial] at hpos; linarith
  refine ⟨(B * Bᵀ).trace⁻¹, inv_pos.mpr htr_pos, fun γ hγ ↦ ?_⟩
  have hanti := hBBt_pd.inv_le_inv (PosSemidef.le_trace_smul_one_of_real hBBt_pd.posSemidef)
  rw [inv_smul_one_eq htr_pos.ne'] at hanti
  rw [pleSol_zero_drift_eq hctrl hA hγ, _root_.Matrix.le_iff] at *
  simpa only [smul_sub, smul_smul, mul_comm γ _] using (_root_.Matrix.le_iff.mp hanti).smul hγ.le

end FixedIntervalScaling

/-! ### 4. Concrete `Fin 2` Witnesses -/

section Witnesses

private lemma doubleIntegrator_controllable_nilpotent :
    (_root_.Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then (1 : ℝ) else 0).IsControllable
      (_root_.Matrix.of fun i (_ : Fin 1) ↦ if i = 1 then (1 : ℝ) else 0) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := _root_.Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let B : Matrix (Fin 2) (Fin 1) ℝ := _root_.Matrix.of fun i _ ↦ if i = 1 then 1 else 0
  rw [isControllable_iff_posDef_controllabilityGramian_card, Fintype.card_fin]
  have hgram : controllabilityGramian A B 2 = 1 := by
    rw [controllabilityGramian_succ, controllabilityGramian_succ, controllabilityGramian_zero,
      zero_add]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, _root_.Matrix.mul_apply]
  rw [hgram]; exact PosDef.one

private lemma doubleIntegrator_aeval_zero :
    ∀ z : ℂ, Polynomial.aeval z
      (_root_.Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then (1 : ℝ) else 0).charpoly = 0 →
      z = 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := _root_.Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  have hA2 : A ^ 2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, sq, _root_.Matrix.mul_apply]
  intro z hz
  rw [← Polynomial.eval_map_algebraMap, ← _root_.Matrix.charpoly_map, _root_.Matrix.eval_charpoly,
    ← _root_.Matrix.exists_mulVec_eq_zero_iff] at hz
  obtain ⟨v, hv, hmv⟩ := hz
  have hAv : (A.map (algebraMap ℝ ℂ)) *ᵥ v = z • v := by
    ext i; have hi := congrFun hmv i
    simp only [_root_.Matrix.sub_mulVec, _root_.Matrix.scalar_apply, _root_.Matrix.mulVec_diagonal,
      Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at hi
    simpa using hi.symm
  have hA2C : (A.map (algebraMap ℝ ℂ)) ^ 2 = 0 :=
    (map_pow (algebraMap ℝ ℂ).mapMatrix _ _).symm.trans (by simp [RingHom.mapMatrix_apply, hA2])
  have hzv : (z ^ 2) • v = 0 := by
    rw [sq, ← smul_smul, ← hAv, ← _root_.Matrix.mulVec_smul, ← hAv, _root_.Matrix.mulVec_mulVec,
      ← sq, hA2C, _root_.Matrix.zero_mulVec]
  exact eq_zero_of_pow_eq_zero ((smul_eq_zero.mp hzv).resolve_right hv)

/-- **Concrete `Fin 2` nilpotent double-integrator witness**: for `A = [[0, 1], [0, 0]]` and
`B = [[0], [1]]`, `maxJordanOrderAtMinRealPart A = 2` (`δ = 3`), for all `γ > 0` the unique PLE
solution is `pleSol A B γ = [[γ ^ 3, γ ^ 2], [γ ^ 2, 2 * γ]]` satisfying all structural bounds
(`1 ≤ pleDeltaC A B`), and on `Set.Ioc 0 1` it satisfies the explicit two-sided scaling bounds
with `μ₁ = 1 / 3` and `μ₂ = 3`. -/
private theorem ple_fin_two_nilpotent_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := _root_.Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
    let B : Matrix (Fin 2) (Fin 1) ℝ := _root_.Matrix.of fun i _ ↦ if i = 1 then 1 else 0
    let P : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun γ ↦
      _root_.Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then γ ^ 3 else if i = 1 ∧ j = 1 then 2 * γ else γ ^ 2
    Nontrivial (Matrix (Fin 2) (Fin 2) ℝ) ∧ A.IsControllable B ∧
      (∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 → z = 0) ∧
      maxJordanOrderAtMinRealPart A = 2 ∧ 1 ≤ pleDeltaC A B ∧
      (∀ {γ : ℝ}, 0 < γ →
        (pleSol A B γ).PosDef ∧ pleSol A B γ = P γ ∧
        (Bᵀ * pleSol A B γ * B).trace = (Fintype.card (Fin 2) : ℝ) * γ ∧
        pleSol A B γ * (B * Bᵀ) * pleSol A B γ ≤ ((Fintype.card (Fin 2) : ℝ) * γ) • pleSol A B γ ∧
        Aᵀ * pleSol A B γ * A ≤ (3 * (Fintype.card (Fin 2) : ℝ) ^ 2 * γ ^ 2) • pleSol A B γ ∧
        deriv (pleSol A B) γ * (B * Bᵀ) * deriv (pleSol A B) γ ≤
          (Fintype.card (Fin 2) : ℝ) • deriv (pleSol A B) γ ∧
        (1 / ((Fintype.card (Fin 2) : ℝ) * γ)) • pleSol A B γ ≤ deriv (pleSol A B) γ ∧
        deriv (pleSol A B) γ ≤ (pleDeltaC A B / ((Fintype.card (Fin 2) : ℝ) * γ)) • pleSol A B γ) ∧
      (∀ γ ∈ Set.Ioc (0 : ℝ) 1,
        ((1 / 3 : ℝ) * γ ^ (2 * maxJordanOrderAtMinRealPart A - 1)) •
            (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ pleSol A B γ ∧
          pleSol A B γ ≤ ((3 : ℝ) * γ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  intro A B P
  have hnt : Nontrivial (Matrix (Fin 2) (Fin 2) ℝ) :=
    ⟨⟨0, 1, fun h ↦ zero_ne_one (α := ℝ) (by simpa using congr_fun₂ h (0 : Fin 2) (0 : Fin 2))⟩⟩
  have hctrl := doubleIntegrator_controllable_nilpotent
  have hnil := doubleIntegrator_aeval_zero
  have hord : maxJordanOrderAtMinRealPart A = 2 := by
    have h1 := one_le_maxJordanOrderAtMinRealPart A
    have h2 : maxJordanOrderAtMinRealPart A ≤ 2 := by
      simpa using maxJordanOrderAtMinRealPart_le_card A
    have hpow := pow_maxJordanOrderAtMinRealPart_eq_zero hnil
    have hne1 : maxJordanOrderAtMinRealPart A ≠ 1 := fun heq ↦ by
      rw [heq, pow_one] at hpow
      exact one_ne_zero (α := ℝ) (by simpa [A] using congr_fun₂ hpow (0 : Fin 2) (1 : Fin 2))
    omega
  have hsol : ∀ {γ : ℝ}, 0 < γ → pleSol A B γ = P γ := fun {γ} hγ ↦ by
    have hP00 : P γ 0 0 = γ ^ 3 := rfl; have hP01 : P γ 0 1 = γ ^ 2 := rfl
    have hP10 : P γ 1 0 = γ ^ 2 := rfl; have hP11 : P γ 1 1 = 2 * γ := rfl
    have hPsymm : (P γ).IsHermitian := by
      rw [isHermitian_iff_isSymm]; ext i j; fin_cases i <;> fin_cases j <;> simp [P]
    have hPpd : (P γ).PosDef := by
      rw [hPsymm.posDef_fin_two_iff_trace_pos_and_det_pos]
      refine ⟨by simp only [P, _root_.Matrix.trace, _root_.Matrix.diag, Fin.sum_univ_two,
                   _root_.Matrix.of_apply]
                 positivity, ?_⟩
      rw [_root_.Matrix.det_fin_two, hP00, hP01, hP10, hP11,
        show γ ^ 3 * (2 * γ) - γ ^ 2 * γ ^ 2 = γ ^ 4 by ring]
      positivity
    refine pleSol_eq_of_posDef hctrl hPpd ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, B, P, _root_.Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  refine ⟨hnt, hctrl, hnil, hord, one_le_pleDeltaC_of_nilpotent hctrl hnil,
    fun {γ} hγ ↦ ⟨pleSol_posDef_of_nilpotent hctrl hnil hγ, hsol hγ,
      trace_transpose_mul_pleSol_mul_nilpotent hctrl hnil hγ,
      pleSol_mul_bbt_mul_pleSol_le hctrl hnil hγ,
      transpose_mul_pleSol_mul_le hctrl hnil hγ,
      deriv_pleSol_mul_bbt_mul_deriv_pleSol_le hctrl hnil hγ,
      pleSol_div_card_mul_le_deriv_pleSol hctrl hnil hγ,
      deriv_pleSol_le_deltaC_div hctrl hnil hγ⟩, fun γ hγ ↦ ?_⟩
  have hγ_pos : 0 < γ := hγ.1; have hγ_le : γ ≤ 1 := hγ.2
  rw [hsol hγ_pos, hord]
  have hP00 : P γ 0 0 = γ ^ 3 := rfl; have hP01 : P γ 0 1 = γ ^ 2 := rfl
  have hP10 : P γ 1 0 = γ ^ 2 := rfl; have hP11 : P γ 1 1 = 2 * γ := rfl
  have hquad_P : ∀ v : Fin 2 → ℝ,
      v ⬝ᵥ (P γ *ᵥ v) = γ ^ 3 * (v 0) ^ 2 + 2 * γ ^ 2 * v 0 * v 1 + 2 * γ * (v 1) ^ 2 :=
    fun v ↦ by
      simp only [dotProduct, _root_.Matrix.mulVec, Fin.sum_univ_two, hP00, hP01, hP10, hP11]; ring
  refine ⟨?_, ?_⟩ <;> rw [_root_.Matrix.le_iff, _root_.Matrix.posSemidef_iff_dotProduct_mulVec]
  · refine ⟨isHermitian_iff_isSymm.mpr (by ext i j; fin_cases i <;> fin_cases j <;> simp [P]),
      fun v ↦ ?_⟩
    rw [star_trivial, _root_.Matrix.sub_mulVec, dotProduct_sub, _root_.Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul, _root_.Matrix.one_mulVec, sub_nonneg, hquad_P v,
      show v ⬝ᵥ v = (v 0) ^ 2 + (v 1) ^ 2 by simp [dotProduct, Fin.sum_univ_two, sq],
      show (2 * 2 - 1 : ℕ) = 3 by norm_num]
    have h1 : 0 ≤ (1 / 6 : ℝ) * γ * (2 * γ * v 0 + 3 * v 1) ^ 2 := by positivity
    have h2 : 0 ≤ (1 / 6 : ℝ) * γ * (3 - 2 * γ ^ 2) * (v 1) ^ 2 :=
      mul_nonneg (mul_nonneg (by positivity) (by nlinarith [sq_nonneg γ])) (sq_nonneg _)
    linarith
  · refine ⟨isHermitian_iff_isSymm.mpr (by ext i j; fin_cases i <;> fin_cases j <;> simp [P]),
      fun v ↦ ?_⟩
    rw [star_trivial, _root_.Matrix.sub_mulVec, dotProduct_sub, _root_.Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul, _root_.Matrix.one_mulVec, sub_nonneg, hquad_P v,
      show v ⬝ᵥ v = (v 0) ^ 2 + (v 1) ^ 2 by simp [dotProduct, Fin.sum_univ_two, sq]]
    have h1 : 0 ≤ γ * (γ * v 0 - v 1) ^ 2 := by positivity
    have h2 : 0 ≤ γ * (3 - 2 * γ ^ 2) * (v 0) ^ 2 :=
      mul_nonneg (mul_nonneg hγ_pos.le (by nlinarith [sq_nonneg γ])) (sq_nonneg _)
    linarith

/-- **Concrete `Fin 2` zero-drift witness**: for `A = 0` and `B = diag(1, 2)`,
`maxJordanOrderAtMinRealPart A = 1`, `pleSol A B γ = γ • (B * Bᵀ)⁻¹` for all `γ > 0`, and
`((1 / 4 : ℝ) * γ) • 1 ≤ pleSol A B γ ≤ γ • 1` holds uniformly for all `γ > 0` (independent of
any upper bound `γ₀`). -/
private theorem ple_fin_two_zero_drift_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 0
    let B : Matrix (Fin 2) (Fin 2) ℝ :=
      _root_.Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then 2 else 0
    A.IsControllable B ∧ maxJordanOrderAtMinRealPart A = 1 ∧
      (∀ {γ : ℝ}, 0 < γ → pleSol A B γ = γ • (B * Bᵀ)⁻¹) ∧
      (∀ {γ : ℝ}, 0 < γ →
        ((1 / 4 : ℝ) * γ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ pleSol A B γ ∧
          pleSol A B γ ≤ γ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  intro A B
  have hBBt : B * Bᵀ = _root_.Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then 4 else 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, _root_.Matrix.mul_apply]; norm_num
  have hBBt_inv : (B * Bᵀ)⁻¹ =
      _root_.Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then (1 : ℝ) else if i = 1 ∧ j = 1 then (1 / 4 : ℝ) else 0 := by
    refine _root_.Matrix.inv_eq_right_inv ?_
    rw [hBBt]; ext i j; fin_cases i <;> fin_cases j <;> simp [_root_.Matrix.mul_apply]
  have hctrl : A.IsControllable B := by
    rw [isControllable_iff_posDef_controllabilityGramian_card, Fintype.card_fin]
    have hgram : controllabilityGramian A B 2 = B * Bᵀ := by
      rw [controllabilityGramian_succ, controllabilityGramian_succ, controllabilityGramian_zero,
        zero_add, pow_zero, _root_.Matrix.one_mul, pow_one]
      simp [A]
    rw [hgram, hBBt]
    have hsymm : (_root_.Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then (1 : ℝ) else if i = 1 ∧ j = 1 then 4 else 0).IsHermitian := by
      rw [isHermitian_iff_isSymm]; ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hsymm.posDef_fin_two_iff_trace_pos_and_det_pos]
    exact ⟨by simp [_root_.Matrix.trace]; norm_num, by rw [_root_.Matrix.det_fin_two]; norm_num⟩
  refine ⟨hctrl, maxJordanOrderAtMinRealPart_zero,
    fun {γ} hγ ↦ pleSol_zero_drift_eq hctrl rfl hγ, fun {γ} hγ ↦ ?_⟩
  rw [pleSol_zero_drift_eq hctrl rfl hγ, hBBt_inv]
  refine ⟨?_, ?_⟩ <;> rw [_root_.Matrix.le_iff, _root_.Matrix.posSemidef_iff_dotProduct_mulVec]
  · refine ⟨isHermitian_iff_isSymm.mpr (by ext i j; fin_cases i <;> fin_cases j <;> simp),
      fun v ↦ ?_⟩
    simp only [star_trivial, dotProduct, _root_.Matrix.mulVec, Fin.sum_univ_two]
    norm_num; nlinarith [sq_nonneg (v 0), hγ.le]
  · refine ⟨isHermitian_iff_isSymm.mpr (by ext i j; fin_cases i <;> fin_cases j <;> simp),
      fun v ↦ ?_⟩
    simp only [star_trivial, dotProduct, _root_.Matrix.mulVec, Fin.sum_univ_two]
    norm_num; nlinarith [sq_nonneg (v 1), hγ.le]

end Witnesses

end PaperLib.Matrix
