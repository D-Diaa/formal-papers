/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.SymmetricFactorization.JordanFactors
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Normed.Algebra.NilpotentExponential

/-!
# Real Jordan Blocks, Exponentials, and Anisotropic Dilations

This module develops closed-form entrywise matrix exponentials for the upstream nilpotent shift
block `TauCeti.superdiagonalShift` and the purely imaginary specialization `a = 0` of
`PaperLib.Matrix.realComplexJordanBlock`, establishes anisotropic block dilations and their
conjugation identities, and constructs block-diagonal purely imaginary real Jordan matrices.

## Main declarations

* `Matrix.realComplexJordanBlock_apply_block`: quotient/remainder block-coordinate entry formula
  for `PaperLib.Matrix.realComplexJordanBlock`.
* `Matrix.exp_neg_smul_superdiagonalShift_apply`: explicit entry formula for
  `NormedSpace.exp ((-s) • TauCeti.superdiagonalShift n)`.
* `Matrix.exp_neg_smul_realComplexJordanBlock_zero_apply`: explicit entry formula for
  `NormedSpace.exp ((-s) • PaperLib.Matrix.realComplexJordanBlock m 0 b)`.
* `Matrix.nilpotentDilation`, `Matrix.complexDilation`: anisotropic block dilations and their
  conjugation identities for `NormedSpace.exp (-(σ * r^2) • ·)`.
* `Matrix.realImaginaryJordanMatrix`: block-diagonal real Jordan matrix with nilpotent blocks
  `TauCeti.superdiagonalShift (n k)` and imaginary conjugate-pair blocks
  `PaperLib.Matrix.realComplexJordanBlock (m ℓ) 0 (b ℓ)`.

## Source correspondence

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  Section 3.4.
-/

public section

open scoped Matrix

namespace Matrix

open PaperLib.Matrix (realComplexJordanBlock realComplexJordanBlock_apply)
open scoped Norms.Operator

section JordanBlocks

/-- Block-coordinate characterization of `Matrix.realComplexJordanBlock m a b` in terms of
`2 × 2` block index `· / 2` and parity `· % 2`. -/
theorem realComplexJordanBlock_apply_block (m : ℕ) {R : Type*} [Zero R] [One R] [Neg R]
    (a b : R) (i j : Fin (2 * m)) :
    realComplexJordanBlock m a b i j =
      if i.1 / 2 = j.1 / 2 then
        if i.1 % 2 = j.1 % 2 then a else if i.1 % 2 = 0 then -b else b
      else if i.1 / 2 + 1 = j.1 / 2 ∧ i.1 % 2 = j.1 % 2 then 1 else 0 := by
  rw [realComplexJordanBlock_apply]
  have hi : (i : ℕ) = 2 * ((i : ℕ) / 2) + (i : ℕ) % 2 := (Nat.div_add_mod i.1 2).symm
  have hj : (j : ℕ) = 2 * ((j : ℕ) / 2) + (j : ℕ) % 2 := (Nat.div_add_mod j.1 2).symm
  by_cases hij : i = j
  · subst hij; simp
  · have hval : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hij
    simp only [hij, ↓reduceIte]
    split_ifs <;> first | rfl | (exfalso; omega)

/-- Explicit entrywise formula for `NormedSpace.exp ((-s) • TauCeti.superdiagonalShift n)`:
entry `(i, j)` equals `(-s) ^ (j - i) / (j - i)!` when `i ≤ j` and `0` otherwise. -/
theorem exp_neg_smul_superdiagonalShift_apply (n : ℕ) (s : ℝ) (i j : Fin n) :
    NormedSpace.exp ((-s) • (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) ℝ)) i j =
      if i.1 ≤ j.1 then (-s) ^ (j.1 - i.1) / ((j.1 - i.1).factorial : ℝ) else 0 := by
  have hnil : IsNilpotent ((-s) • (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) ℝ)) :=
    (PaperLib.Matrix.isNilpotent_superdiagonalShift n).smul (-s)
  have hpow : ((-s) • (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) ℝ)) ^ n = 0 := by
    rw [smul_pow, PaperLib.Matrix.superdiagonalShift_pow_self_eq_zero, smul_zero]
  rw [hnil.normedSpace_exp_eq_exp, IsNilpotent.exp_eq_sum hpow, Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_pow, PaperLib.Matrix.superdiagonalShift_pow_apply,
    Rat.smul_def,
    smul_eq_mul, Rat.cast_inv, Rat.cast_natCast]
  by_cases hij : i.1 ≤ j.1
  · rw [ite_eq_left_iff.mpr fun hne ↦ False.elim (hne hij), Finset.sum_eq_single (j.1 - i.1)]
    · rw [ite_eq_left_iff.mpr (by omega)]; ring
    · intro k _ hk; rw [ite_eq_right_iff.mpr (by omega)]; ring
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
  · rw [ite_eq_right_iff.mpr fun hle ↦ False.elim (hij hle)]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [ite_eq_right_iff.mpr (by omega)]; ring

private def rotTwo (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else if i.1 = 0 then -θ else θ

@[simp]
private lemma rotTwo_apply (θ : ℝ) (i j : Fin 2) :
    rotTwo θ i j = if i = j then 0 else if i.1 = 0 then -θ else θ := rfl

private def complexToMatTwo : ℂ →+* Matrix (Fin 2) (Fin 2) ℝ where
  toFun z := z.re • (1 : Matrix (Fin 2) (Fin 2) ℝ) + z.im • rotTwo 1
  map_one' := by simp
  map_mul' z w := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.smul_apply]
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two] <;> ring
  map_zero' := by simp
  map_add' z w := by simp only [Complex.add_re, Complex.add_im, add_smul]; abel

private lemma exp_rotTwo_apply (θ : ℝ) (i j : Fin 2) :
    NormedSpace.exp (rotTwo θ) i j =
      if i = j then Real.cos θ else if i.1 = 0 then -Real.sin θ else Real.sin θ := by
  have harg : complexToMatTwo ((θ : ℂ) * Complex.I) = rotTwo θ := by
    refine Matrix.ext fun a b ↦ ?_; fin_cases a <;> fin_cases b <;> simp [complexToMatTwo]
  have hmap : complexToMatTwo (NormedSpace.exp ((θ : ℂ) * Complex.I)) =
      NormedSpace.exp (complexToMatTwo ((θ : ℂ) * Complex.I)) :=
    NormedSpace.map_exp complexToMatTwo ((Complex.continuous_re.smul continuous_const).add
      (Complex.continuous_im.smul continuous_const)) _
  rw [harg, ← Complex.exp_eq_exp_ℂ, Complex.exp_ofReal_mul_I] at hmap
  have heval : complexToMatTwo ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) =
      Real.cos θ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.sin θ • rotTwo 1 := by
    refine Matrix.ext fun a b ↦ ?_; fin_cases a <;> fin_cases b <;>
      simp [complexToMatTwo, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  rw [← hmap, heval, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply]
  fin_cases i <;> fin_cases j <;> simp

private def blockRotMat (m : ℕ) (b : ℝ) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
  Matrix.of fun i j ↦ if i.1 / 2 = j.1 / 2 then
    if i.1 % 2 = j.1 % 2 then 0 else if i.1 % 2 = 0 then -b else b else 0

@[simp]
private lemma blockRotMat_apply (m : ℕ) (b : ℝ) (i j : Fin (2 * m)) :
    blockRotMat m b i j = if i.1 / 2 = j.1 / 2 then
      if i.1 % 2 = j.1 % 2 then 0 else if i.1 % 2 = 0 then -b else b else 0 := rfl

private def blockShiftMat (m : ℕ) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
  Matrix.of fun i j ↦ if i.1 / 2 + 1 = j.1 / 2 ∧ i.1 % 2 = j.1 % 2 then 1 else 0

@[simp]
private lemma blockShiftMat_apply (m : ℕ) (i j : Fin (2 * m)) :
    blockShiftMat m i j = if i.1 / 2 + 1 = j.1 / 2 ∧ i.1 % 2 = j.1 % 2 then 1 else 0 := rfl

private lemma realComplexJordanBlock_zero_eq_add (m : ℕ) (b : ℝ) :
    realComplexJordanBlock m 0 b = blockRotMat m b + blockShiftMat m := by
  refine Matrix.ext fun i j ↦ ?_; rw [Matrix.add_apply]
  simp only [realComplexJordanBlock_apply_block, blockRotMat_apply, blockShiftMat_apply]
  split_ifs <;> simp_all

private lemma commute_blockRotMat_blockShiftMat (m : ℕ) (b : ℝ) :
    Commute (blockRotMat m b) (blockShiftMat m) := by
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.mul_apply, Matrix.mul_apply]; simp only [blockRotMat_apply, blockShiftMat_apply]
  by_cases h : ¬ (i.1 % 2 = j.1 % 2) ∧ i.1 / 2 + 1 = j.1 / 2
  · obtain ⟨hpar, hblk⟩ := h
    let x₁ : Fin (2 * m) := ⟨2 * (i.1 / 2) + (j.1 % 2), by omega⟩
    let x₂ : Fin (2 * m) := ⟨2 * (j.1 / 2) + (i.1 % 2), by omega⟩
    rw [Finset.sum_eq_single x₁, Finset.sum_eq_single x₂]
    · simp [x₁, x₂, show x₁.1 / 2 = i.1 / 2 by dsimp [x₁]; omega,
        show x₁.1 % 2 = j.1 % 2 by dsimp [x₁]; omega,
        show x₂.1 / 2 = j.1 / 2 by dsimp [x₂]; omega,
        show x₂.1 % 2 = i.1 % 2 by dsimp [x₂]; omega, hblk, hpar]
    · intro x _ hx; simp [show ¬ (i.1 / 2 + 1 = x.1 / 2 ∧ i.1 % 2 = x.1 % 2) from
        fun ⟨hd, hm⟩ ↦ hx (Fin.ext (by dsimp [x₂]; omega))]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · intro x _ hx; simp [show ¬ (x.1 / 2 + 1 = j.1 / 2 ∧ x.1 % 2 = j.1 % 2) from
        fun ⟨hd, hm⟩ ↦ hx (Fin.ext (by dsimp [x₁]; omega))]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · rw [Finset.sum_eq_zero (fun x _ ↦ by split_ifs <;> simp_all),
      Finset.sum_eq_zero (fun x _ ↦ by split_ifs <;> simp_all)]

private lemma blockShiftMat_pow_apply (m k : ℕ) (i j : Fin (2 * m)) :
    (blockShiftMat m ^ k) i j =
      if i.1 / 2 + k = j.1 / 2 ∧ i.1 % 2 = j.1 % 2 then 1 else 0 := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]; by_cases hij : i = j
    · subst hij; simp
    · rw [ite_eq_right_iff.mpr fun heq ↦ False.elim (hij heq),
        ite_eq_right_iff.mpr fun ⟨hd, hm⟩ ↦ False.elim (hij (Fin.ext (by omega)))]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]; simp only [ih, blockShiftMat_apply]
    by_cases h : i.1 / 2 + (k + 1) = j.1 / 2 ∧ i.1 % 2 = j.1 % 2
    · rw [ite_eq_left_iff.mpr fun hne ↦ False.elim (hne h)]
      let x₀ : Fin (2 * m) := ⟨2 * (i.1 / 2 + k) + i.1 % 2, by omega⟩
      rw [Finset.sum_eq_single x₀]
      · simp [show x₀.1 / 2 = i.1 / 2 + k by dsimp [x₀]; omega,
          show x₀.1 % 2 = i.1 % 2 by dsimp [x₀]; omega,
          show i.1 / 2 + k + 1 = j.1 / 2 by omega, h.2]
      · intro x _ hx; simp [show ¬ (i.1 / 2 + k = x.1 / 2 ∧ i.1 % 2 = x.1 % 2) from
          fun ⟨hd, hm⟩ ↦ hx (Fin.ext (by dsimp [x₀]; omega))]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · rw [ite_eq_right_iff.mpr fun heq ↦ False.elim (h heq)]
      exact Finset.sum_eq_zero fun x _ ↦ by split_ifs <;> simp_all; omega

private lemma exp_neg_smul_blockShiftMat_apply (m : ℕ) (s : ℝ) (i j : Fin (2 * m)) :
    NormedSpace.exp ((-s) • blockShiftMat m) i j =
      if i.1 / 2 ≤ j.1 / 2 ∧ i.1 % 2 = j.1 % 2 then
        (-s) ^ (j.1 / 2 - i.1 / 2) / ((j.1 / 2 - i.1 / 2).factorial : ℝ) else 0 := by
  have hpow : ((-s) • blockShiftMat m) ^ m = 0 := by
    refine Matrix.ext fun a b ↦ ?_
    rw [smul_pow, Matrix.smul_apply, blockShiftMat_pow_apply, Matrix.zero_apply,
      ite_eq_right_iff.mpr (by omega), smul_zero]
  rw [IsNilpotent.normedSpace_exp_eq_exp ⟨m, hpow⟩, IsNilpotent.exp_eq_sum hpow, Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_pow, blockShiftMat_pow_apply, Rat.smul_def, smul_eq_mul,
    Rat.cast_inv, Rat.cast_natCast]
  by_cases h : i.1 / 2 ≤ j.1 / 2 ∧ i.1 % 2 = j.1 % 2
  · rw [ite_eq_left_iff.mpr fun hne ↦ False.elim (hne h),
      Finset.sum_eq_single (j.1 / 2 - i.1 / 2)]
    · rw [ite_eq_left_iff.mpr (by omega)]; ring
    · intro k _ hk; rw [ite_eq_right_iff.mpr (by omega)]; ring
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
  · rw [ite_eq_right_iff.mpr fun hle ↦ False.elim (h hle)]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [ite_eq_right_iff.mpr (by omega)]; ring

private def pairEquivFinTwoMul (m : ℕ) : Fin 2 × Fin m ≃ Fin (2 * m) where
  toFun p := ⟨2 * p.2.1 + p.1.1, by omega⟩
  invFun i := (⟨i.1 % 2, Nat.mod_lt _ (by omega)⟩, ⟨i.1 / 2, by omega⟩)
  left_inv p := by ext <;> dsimp <;> omega
  right_inv i := by ext; dsimp; omega

private lemma neg_smul_blockRotMat_eq_reindex (m : ℕ) (s b : ℝ) :
    (-s) • blockRotMat m b = reindex (pairEquivFinTwoMul m) (pairEquivFinTwoMul m)
      (blockDiagonal fun _ : Fin m ↦ rotTwo (-(s * b))) := by
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.smul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.blockDiagonal_apply]
  simp only [blockRotMat_apply, smul_eq_mul, pairEquivFinTwoMul, Equiv.coe_fn_symm_mk,
    rotTwo_apply, Fin.ext_iff]; split_ifs <;> simp_all

private lemma exp_neg_smul_blockRotMat_apply (m : ℕ) (s b : ℝ) (i j : Fin (2 * m)) :
    NormedSpace.exp ((-s) • blockRotMat m b) i j =
      if i.1 / 2 = j.1 / 2 then
        if i.1 % 2 = j.1 % 2 then Real.cos (s * b)
        else if i.1 % 2 = 0 then Real.sin (s * b) else -Real.sin (s * b)
      else 0 := by
  rw [neg_smul_blockRotMat_eq_reindex]
  let φ : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ →+* Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
    (Matrix.reindexAlgEquiv ℝ ℝ (pairEquivFinTwoMul m)).toRingHom
  have hφ_cont : Continuous φ := continuous_matrix fun a b ↦
    continuous_id.matrix_elem ((pairEquivFinTwoMul m).symm a) ((pairEquivFinTwoMul m).symm b)
  have hmap : reindex (pairEquivFinTwoMul m) (pairEquivFinTwoMul m)
      (NormedSpace.exp (blockDiagonal fun _ : Fin m ↦ rotTwo (-(s * b)))) =
      NormedSpace.exp (reindex (pairEquivFinTwoMul m) (pairEquivFinTwoMul m)
        (blockDiagonal fun _ : Fin m ↦ rotTwo (-(s * b)))) :=
    NormedSpace.map_exp φ hφ_cont _
  rw [← hmap, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.exp_blockDiagonal,
    Matrix.blockDiagonal_apply]
  have hpi : (NormedSpace.exp (fun _ : Fin m ↦ rotTwo (-(s * b))))
      ((pairEquivFinTwoMul m).symm i).2 = NormedSpace.exp (rotTwo (-(s * b))) :=
    NormedSpace.map_exp (Pi.evalRingHom (fun _ : Fin m ↦ Matrix (Fin 2) (Fin 2) ℝ)
      ((pairEquivFinTwoMul m).symm i).2) (continuous_apply _) _
  rw [hpi, exp_rotTwo_apply]
  simp only [pairEquivFinTwoMul, Equiv.coe_fn_symm_mk, Fin.ext_iff, Real.cos_neg, Real.sin_neg]
  split_ifs <;> simp_all

/-- Explicit entrywise formula for `NormedSpace.exp ((-s) • realComplexJordanBlock m 0 b)`:
for `0 ≤ k, ℓ < m`, the `(k, ℓ)` `2 × 2`-block is `0` when `ℓ < k` and
`((-s) ^ (ℓ - k) / (ℓ - k)!) • [[cos (s * b), sin (s * b)], [-sin (s * b), cos (s * b)]]`
when `k ≤ ℓ`. -/
theorem exp_neg_smul_realComplexJordanBlock_zero_apply (m : ℕ) (s b : ℝ) (i j : Fin (2 * m)) :
    NormedSpace.exp ((-s) • realComplexJordanBlock m 0 b) i j =
      if i.1 / 2 ≤ j.1 / 2 then
        ((-s) ^ (j.1 / 2 - i.1 / 2) / ((j.1 / 2 - i.1 / 2).factorial : ℝ)) *
          (if i.1 % 2 = j.1 % 2 then Real.cos (s * b)
           else if i.1 % 2 = 0 then Real.sin (s * b) else -Real.sin (s * b))
      else 0 := by
  rw [realComplexJordanBlock_zero_eq_add, smul_add, Matrix.exp_add_of_commute _ _
      ((commute_blockRotMat_blockShiftMat m b).smul_left (-s) |>.smul_right (-s)),
    Matrix.mul_apply]
  simp only [exp_neg_smul_blockRotMat_apply, exp_neg_smul_blockShiftMat_apply]
  by_cases hle : i.1 / 2 ≤ j.1 / 2
  · rw [ite_eq_left_iff.mpr fun hne ↦ False.elim (hne hle)]
    let x₀ : Fin (2 * m) := ⟨2 * (i.1 / 2) + j.1 % 2, by omega⟩
    rw [Finset.sum_eq_single x₀]
    · simp only [show x₀.1 / 2 = i.1 / 2 by dsimp [x₀]; omega,
        show x₀.1 % 2 = j.1 % 2 by dsimp [x₀]; omega, ↓reduceIte, hle, and_self]; ring
    · intro x _ hx; split_ifs with hdiv hmod <;>
        first | (simp; done) | (exfalso; apply hx; ext; dsimp [x₀]; omega)
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · rw [ite_eq_right_iff.mpr fun hle' ↦ False.elim (hle hle')]
    exact Finset.sum_eq_zero fun x _ ↦ by split_ifs <;> simp_all

/-- Anisotropic diagonal dilation `diag(r^1, r^3, ..., r^(2n-1))` for an `n × n` nilpotent
Jordan block. -/
def nilpotentDilation (n : ℕ) {R : Type*} [Semiring R] (r : R) : Matrix (Fin n) (Fin n) R :=
  Matrix.diagonal fun i : Fin n ↦ r ^ (2 * i.1 + 1)

/-- Definitional formula for `Matrix.nilpotentDilation`. -/
theorem nilpotentDilation_def (n : ℕ) {R : Type*} [Semiring R] (r : R) :
    nilpotentDilation n r = Matrix.diagonal fun i : Fin n ↦ r ^ (2 * i.1 + 1) := by rfl

/-- Entrywise evaluation of `Matrix.nilpotentDilation`. -/
@[simp]
theorem nilpotentDilation_apply (n : ℕ) {R : Type*} [Semiring R] (r : R) (i j : Fin n) :
    nilpotentDilation n r i j = if i = j then r ^ (2 * i.1 + 1) else 0 := by
  simp [nilpotentDilation, Matrix.diagonal_apply]

/-- Anisotropic block-diagonal dilation `blockDiag(r I_2, r^3 I_2, ..., r^(2m-1) I_2)` for a
`2m × 2m` real complex-conjugate Jordan block. -/
def complexDilation (m : ℕ) {R : Type*} [Semiring R] (r : R) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) R :=
  Matrix.diagonal fun i : Fin (2 * m) ↦ r ^ (2 * (i.1 / 2) + 1)

/-- Definitional formula for `Matrix.complexDilation`. -/
theorem complexDilation_def (m : ℕ) {R : Type*} [Semiring R] (r : R) :
    complexDilation m r = Matrix.diagonal fun i : Fin (2 * m) ↦ r ^ (2 * (i.1 / 2) + 1) := by rfl

/-- Entrywise evaluation of `Matrix.complexDilation`. -/
@[simp]
theorem complexDilation_apply (m : ℕ) {R : Type*} [Semiring R] (r : R) (i j : Fin (2 * m)) :
    complexDilation m r i j = if i = j then r ^ (2 * (i.1 / 2) + 1) else 0 := by
  simp [complexDilation, Matrix.diagonal_apply]

private lemma isUnit_diagonal_of_ne_zero {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, d i ≠ 0) :
    IsUnit (Matrix.diagonal d) ∧ (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
  have hmul : Matrix.diagonal d * Matrix.diagonal (fun i ↦ (d i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply, hd]
  have hmul' : Matrix.diagonal (fun i ↦ (d i)⁻¹) * Matrix.diagonal d = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply, hd]
  exact ⟨⟨⟨Matrix.diagonal d, Matrix.diagonal (fun i ↦ (d i)⁻¹), hmul, hmul'⟩, rfl⟩,
    Matrix.inv_eq_right_inv hmul⟩

/-- Anisotropic dilation conjugation for the nilpotent Jordan block exponential:
`exp (-(σ * r^2) • TauCeti.superdiagonalShift n) = δ_r⁻¹ * exp (-σ • J_n) * δ_r`. -/
theorem exp_neg_smul_superdiagonalShift_dilation (n : ℕ) (σ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    NormedSpace.exp
        ((-(σ * r ^ 2)) • (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) ℝ)) =
      nilpotentDilation n r⁻¹ *
        NormedSpace.exp ((-σ) • (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) ℝ)) *
        nilpotentDilation n r := by
  obtain ⟨hunit, hinv⟩ :
      IsUnit (nilpotentDilation n r) ∧ (nilpotentDilation n r)⁻¹ = nilpotentDilation n r⁻¹ := by
    simpa [nilpotentDilation, inv_pow] using
      isUnit_diagonal_of_ne_zero (fun i : Fin n ↦ pow_ne_zero (2 * i.1 + 1) hr)
  have hconj : (nilpotentDilation n r)⁻¹ *
      ((-σ) • (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) ℝ)) *
      nilpotentDilation n r =
      (-(σ * r ^ 2)) • (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) ℝ) := by
    rw [hinv]; refine Matrix.ext fun i j ↦ ?_
    simp only [nilpotentDilation, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
      TauCeti.superdiagonalShift_apply, smul_eq_mul]
    by_cases h : (j : ℕ) = (i : ℕ) + 1
    · have hpow : (r⁻¹) ^ (2 * i.1 + 1) * r ^ (2 * (i.1 + 1) + 1) = r ^ 2 := by
        rw [show 2 * (i.1 + 1) + 1 = (2 * i.1 + 1) + 2 by omega, pow_add r (2 * i.1 + 1) 2,
          ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hr, one_pow, one_mul]
      simp only [h, ↓reduceIte, mul_one]
      calc
        (r⁻¹) ^ (2 * i.1 + 1) * (-σ) * r ^ (2 * (i.1 + 1) + 1)
          = (-σ) * ((r⁻¹) ^ (2 * i.1 + 1) * r ^ (2 * (i.1 + 1) + 1)) := by ring
        _ = -(σ * r ^ 2) := by rw [hpow]; ring
    · simp [h]
  rw [← hconj, Matrix.exp_conj' _ _ hunit, hinv]

/-- Anisotropic dilation conjugation for the purely imaginary complex Jordan block exponential:
`exp (-(σ * r^2) • C_m(0, b)) = δ_r⁻¹ * exp (-σ • C_m(0, r^2 * b)) * δ_r`. -/
theorem exp_neg_smul_realComplexJordanBlock_dilation (m : ℕ) (σ b : ℝ) {r : ℝ} (hr : r ≠ 0) :
    NormedSpace.exp ((-(σ * r ^ 2)) • realComplexJordanBlock m 0 b) =
      complexDilation m r⁻¹ * NormedSpace.exp ((-σ) • realComplexJordanBlock m 0 (r ^ 2 * b)) *
        complexDilation m r := by
  obtain ⟨hunit, hinv⟩ :
      IsUnit (complexDilation m r) ∧ (complexDilation m r)⁻¹ = complexDilation m r⁻¹ := by
    simpa [complexDilation, inv_pow] using
      isUnit_diagonal_of_ne_zero (fun i : Fin (2 * m) ↦ pow_ne_zero (2 * (i.1 / 2) + 1) hr)
  have hconj : (complexDilation m r)⁻¹ * ((-σ) • realComplexJordanBlock m 0 (r ^ 2 * b)) *
      complexDilation m r = (-(σ * r ^ 2)) • realComplexJordanBlock m 0 b := by
    rw [hinv]; refine Matrix.ext fun i j ↦ ?_
    simp only [complexDilation, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
      realComplexJordanBlock_apply_block, smul_eq_mul]
    by_cases hdiv : i.1 / 2 = j.1 / 2
    · have hpow : (r⁻¹) ^ (2 * (j.1 / 2) + 1) * r ^ (2 * (j.1 / 2) + 1) = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hr, one_pow]
      simp only [hdiv, ↓reduceIte]
      by_cases hmod : i.1 % 2 = j.1 % 2
      · simp [hmod]
      · simp only [hmod, ↓reduceIte]; by_cases hzero : i.1 % 2 = 0
        · simp only [hzero, ↓reduceIte]; linear_combination (σ * r ^ 2 * b) * hpow
        · simp only [hzero, ↓reduceIte]; linear_combination -(σ * r ^ 2 * b) * hpow
    · by_cases hstep : i.1 / 2 + 1 = j.1 / 2 ∧ i.1 % 2 = j.1 % 2
      · have hpow : (r⁻¹) ^ (2 * (i.1 / 2) + 1) * r ^ (2 * (j.1 / 2) + 1) = r ^ 2 := by
          rw [show 2 * (j.1 / 2) + 1 = (2 * (i.1 / 2) + 1) + 2 by omega,
            pow_add r (2 * (i.1 / 2) + 1) 2, ← mul_assoc, ← mul_pow,
            inv_mul_cancel₀ hr, one_pow, one_mul]
        simp only [hdiv, hstep, and_self, ↓reduceIte]; linear_combination -σ * hpow
      · simp [hdiv, hstep]
  rw [← hconj, Matrix.exp_conj' _ _ hunit, hinv]

/-- Block-diagonal real Jordan matrix with nilpotent blocks `TauCeti.superdiagonalShift (n k)`
(`k : Fin q`) and purely imaginary complex-conjugate blocks `realComplexJordanBlock (m ℓ) 0 (b ℓ)`
(`ℓ : Fin p`), reindexed along `e`. -/
def realImaginaryJordanMatrix {N q p : ℕ} (n : Fin q → ℕ) (m : Fin p → ℕ)
    {R : Type*} [Zero R] [One R] [Neg R] (b : Fin p → R)
    (e : (Σ k : Fin q, Fin (n k)) ⊕ (Σ ℓ : Fin p, Fin (2 * m ℓ)) ≃ Fin N) :
    Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j ↦ match e.symm i, e.symm j with
    | Sum.inl ⟨k₁, r₁⟩, Sum.inl ⟨k₂, r₂⟩ =>
        if h : k₁ = k₂ then
          (TauCeti.superdiagonalShift (n k₁) : Matrix (Fin (n k₁)) (Fin (n k₁)) R) r₁ (h ▸ r₂)
        else 0
    | Sum.inr ⟨ℓ₁, r₁⟩, Sum.inr ⟨ℓ₂, r₂⟩ =>
        if h : ℓ₁ = ℓ₂ then realComplexJordanBlock (m ℓ₁) 0 (b ℓ₁) r₁ (h ▸ r₂) else 0
    | _, _ => 0

/-- Definitional formula for `Matrix.realImaginaryJordanMatrix`. -/
theorem realImaginaryJordanMatrix_def {N q p : ℕ} (n : Fin q → ℕ) (m : Fin p → ℕ)
    {R : Type*} [Zero R] [One R] [Neg R] (b : Fin p → R)
    (e : (Σ k : Fin q, Fin (n k)) ⊕ (Σ ℓ : Fin p, Fin (2 * m ℓ)) ≃ Fin N) :
    realImaginaryJordanMatrix n m b e = Matrix.of fun i j ↦ match e.symm i, e.symm j with
      | Sum.inl ⟨k₁, r₁⟩, Sum.inl ⟨k₂, r₂⟩ =>
          if h : k₁ = k₂ then
            (TauCeti.superdiagonalShift (n k₁) : Matrix (Fin (n k₁)) (Fin (n k₁)) R) r₁ (h ▸ r₂)
          else 0
      | Sum.inr ⟨ℓ₁, r₁⟩, Sum.inr ⟨ℓ₂, r₂⟩ =>
          if h : ℓ₁ = ℓ₂ then realComplexJordanBlock (m ℓ₁) 0 (b ℓ₁) r₁ (h ▸ r₂) else 0
      | _, _ => 0 := by rfl

/-- Evaluation of `Matrix.realImaginaryJordanMatrix` on nilpotent–nilpotent coordinates. -/
@[simp]
theorem realImaginaryJordanMatrix_apply_inl {N q p : ℕ} (n : Fin q → ℕ) (m : Fin p → ℕ)
    {R : Type*} [Zero R] [One R] [Neg R] (b : Fin p → R)
    (e : (Σ k : Fin q, Fin (n k)) ⊕ (Σ ℓ : Fin p, Fin (2 * m ℓ)) ≃ Fin N)
    (k₁ k₂ : Fin q) (r₁ : Fin (n k₁)) (r₂ : Fin (n k₂)) :
    realImaginaryJordanMatrix n m b e (e (Sum.inl ⟨k₁, r₁⟩)) (e (Sum.inl ⟨k₂, r₂⟩)) =
      if h : k₁ = k₂ then
        (TauCeti.superdiagonalShift (n k₁) : Matrix (Fin (n k₁)) (Fin (n k₁)) R) r₁ (h ▸ r₂)
      else 0 := by
  simp [realImaginaryJordanMatrix]

/-- Evaluation of `Matrix.realImaginaryJordanMatrix` on oscillatory–oscillatory coordinates. -/
@[simp]
theorem realImaginaryJordanMatrix_apply_inr {N q p : ℕ} (n : Fin q → ℕ) (m : Fin p → ℕ)
    {R : Type*} [Zero R] [One R] [Neg R] (b : Fin p → R)
    (e : (Σ k : Fin q, Fin (n k)) ⊕ (Σ ℓ : Fin p, Fin (2 * m ℓ)) ≃ Fin N)
    (ℓ₁ ℓ₂ : Fin p) (r₁ : Fin (2 * m ℓ₁)) (r₂ : Fin (2 * m ℓ₂)) :
    realImaginaryJordanMatrix n m b e (e (Sum.inr ⟨ℓ₁, r₁⟩)) (e (Sum.inr ⟨ℓ₂, r₂⟩)) =
      if h : ℓ₁ = ℓ₂ then realComplexJordanBlock (m ℓ₁) 0 (b ℓ₁) r₁ (h ▸ r₂) else 0 := by
  simp [realImaginaryJordanMatrix]

/-- Evaluation of `Matrix.realImaginaryJordanMatrix` on nilpotent–oscillatory off-diagonal entries.
-/
@[simp]
theorem realImaginaryJordanMatrix_apply_inl_inr {N q p : ℕ} (n : Fin q → ℕ) (m : Fin p → ℕ)
    {R : Type*} [Zero R] [One R] [Neg R] (b : Fin p → R)
    (e : (Σ k : Fin q, Fin (n k)) ⊕ (Σ ℓ : Fin p, Fin (2 * m ℓ)) ≃ Fin N)
    (k : Fin q) (r₁ : Fin (n k)) (ℓ : Fin p) (r₂ : Fin (2 * m ℓ)) :
    realImaginaryJordanMatrix n m b e (e (Sum.inl ⟨k, r₁⟩)) (e (Sum.inr ⟨ℓ, r₂⟩)) = 0 := by
  simp [realImaginaryJordanMatrix]

/-- Evaluation of `Matrix.realImaginaryJordanMatrix` on oscillatory–nilpotent off-diagonal entries.
-/
@[simp]
theorem realImaginaryJordanMatrix_apply_inr_inl {N q p : ℕ} (n : Fin q → ℕ) (m : Fin p → ℕ)
    {R : Type*} [Zero R] [One R] [Neg R] (b : Fin p → R)
    (e : (Σ k : Fin q, Fin (n k)) ⊕ (Σ ℓ : Fin p, Fin (2 * m ℓ)) ≃ Fin N)
    (ℓ : Fin p) (r₁ : Fin (2 * m ℓ)) (k : Fin q) (r₂ : Fin (n k)) :
    realImaginaryJordanMatrix n m b e (e (Sum.inr ⟨ℓ, r₁⟩)) (e (Sum.inl ⟨k, r₂⟩)) = 0 := by
  simp [realImaginaryJordanMatrix]

end JordanBlocks

section Examples

/-- Concrete `3 × 3` nilpotent Jordan block exponential evaluation. -/
theorem exp_neg_smul_superdiagonalShift_three (s : ℝ) :
    NormedSpace.exp ((-s) • (TauCeti.superdiagonalShift 3 : Matrix (Fin 3) (Fin 3) ℝ)) 0 2 =
      s ^ 2 / 2 ∧
    NormedSpace.exp ((-s) • (TauCeti.superdiagonalShift 3 : Matrix (Fin 3) (Fin 3) ℝ)) 2 0 = 0 ∧
    NormedSpace.exp ((-s) • (TauCeti.superdiagonalShift 3 : Matrix (Fin 3) (Fin 3) ℝ)) 0 1 =
      -s := by
  rw [exp_neg_smul_superdiagonalShift_apply, exp_neg_smul_superdiagonalShift_apply,
    exp_neg_smul_superdiagonalShift_apply]; simp

/-- Concrete `2 × 2` purely imaginary real Jordan block exponential evaluation. -/
theorem exp_neg_smul_realComplexJordanBlock_one (s b : ℝ) :
    NormedSpace.exp ((-s) • realComplexJordanBlock 1 0 b) 0 0 = Real.cos (s * b) ∧
    NormedSpace.exp ((-s) • realComplexJordanBlock 1 0 b) 0 1 = Real.sin (s * b) ∧
    NormedSpace.exp ((-s) • realComplexJordanBlock 1 0 b) 1 0 = -Real.sin (s * b) ∧
    NormedSpace.exp ((-s) • realComplexJordanBlock 1 0 b) 1 1 = Real.cos (s * b) := by
  simp only [exp_neg_smul_realComplexJordanBlock_zero_apply]; simp

/-- Non-degenerate `2 × 2` skew-symmetric witness: `!![0, -b; b, 0]` equals
`realComplexJordanBlock 1 0 b` and has purely imaginary complex spectrum. -/
theorem skewSymmTwoByTwo_realJordanForm (b : ℝ) :
    (!![(0 : ℝ), -b; b, 0] : Matrix (Fin 2) (Fin 2) ℝ) = realComplexJordanBlock 1 0 b ∧
    ∀ μ ∈ spectrum ℂ ((!![(0 : ℝ), -b; b, 0] : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ)),
      μ.re = 0 := by
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · intro μ hμ
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def,
      Matrix.charpoly_fin_two] at hμ
    have htr : ((!![(0 : ℝ), -b; b, 0] : Matrix (Fin 2) (Fin 2) ℝ).map
        (algebraMap ℝ ℂ)).trace = 0 := by simp [Matrix.trace_fin_two]
    have hdet : ((!![(0 : ℝ), -b; b, 0] : Matrix (Fin 2) (Fin 2) ℝ).map
        (algebraMap ℝ ℂ)).det = (b : ℂ) ^ 2 := by simp [Matrix.det_fin_two]; ring
    have hμsq : μ ^ 2 + (b : ℂ) ^ 2 = 0 := by
      simpa only [htr, hdet, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_X_pow, Polynomial.eval_X, Polynomial.eval_C, mul_zero, zero_mul,
        sub_zero, add_zero] using hμ
    have him : 2 * (μ.re * μ.im) = 0 := by
      have h := congr_arg Complex.im hμsq
      simp only [sq, Complex.add_im, Complex.mul_im, ← Complex.ofReal_mul,
        Complex.ofReal_im, Complex.zero_im, add_zero] at h; linarith
    have hre : μ.re ^ 2 - μ.im ^ 2 + b ^ 2 = 0 := by
      have h := congr_arg Complex.re hμsq
      simp only [sq, Complex.add_re, Complex.mul_re, ← Complex.ofReal_mul,
        Complex.ofReal_re, Complex.zero_re] at h; linarith
    rcases mul_eq_zero.mp (by linarith : μ.re * μ.im = 0) with h0 | him0
    · exact h0
    · rw [him0] at hre
      exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg μ.re, sq_nonneg b])

end Examples

end Matrix
