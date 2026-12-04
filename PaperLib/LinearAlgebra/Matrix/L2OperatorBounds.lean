/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Euclidean $\ell^2$ Operator-Norm Bounds for Real Matrices

This module provides lightweight, elementary $\ell^2$ operator-norm inequalities for finite real
matrices `A : Matrix m n ℝ` expressed directly in terms of `dotProduct` and `Matrix.mulVec`:

- `PaperLib.Matrix.dotProduct_sq_le`: Cauchy–Schwarz inequality for `dotProduct`.
- `PaperLib.Matrix.dotProduct_transpose_mulVec_le_of_mulVec_le`: invariance of the $\ell^2$
  operator-norm bound under transposition (`‖A v‖₂² ≤ C ‖v‖₂²` implies `‖Aᵀ w‖₂² ≤ C ‖w‖₂²`).
- `PaperLib.Matrix.abs_entry_le_sqrt_of_mulVec_le`: entrywise bound `|A a b| ≤ √C` from an
  $\ell^2$ operator-norm bound `‖A v‖₂² ≤ C ‖v‖₂²`.
-/

public section

open scoped Matrix

namespace PaperLib.Matrix

section L2OperatorBounds

variable {ι m n : Type*}

private lemma dotProduct_self_nonneg [Fintype ι] (v : ι → ℝ) : 0 ≤ dotProduct v v :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)

private lemma sq_le_dotProduct_self [Fintype ι] (v : ι → ℝ) (i : ι) :
    (v i) ^ 2 ≤ dotProduct v v := by
  simpa only [dotProduct, sq] using
    Finset.single_le_sum (f := fun j : ι ↦ v j * v j)
      (fun j _ ↦ mul_self_nonneg (v j)) (Finset.mem_univ i)

/-- Cauchy–Schwarz inequality for `dotProduct` on `ι → ℝ`. -/
lemma dotProduct_sq_le [Fintype ι] (u v : ι → ℝ) :
    (dotProduct u v) ^ 2 ≤ dotProduct u u * dotProduct v v := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) u v
  simpa only [dotProduct, sq] using h

/-- Operator-norm bound transfers from `A` to `Aᵀ` for rectangular matrices when `0 ≤ C`:
if `‖A w‖₂² ≤ C ‖w‖₂²` for all `w`, then `‖Aᵀ v‖₂² ≤ C ‖v‖₂²` for all `v`. -/
lemma dotProduct_transpose_mulVec_le_of_mulVec_le_of_nonneg [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ w : n → ℝ, dotProduct (A.mulVec w) (A.mulVec w) ≤ C * dotProduct w w)
    (v : m → ℝ) :
    dotProduct (Aᵀ.mulVec v) (Aᵀ.mulVec v) ≤ C * dotProduct v v := by
  set w : n → ℝ := Aᵀ.mulVec v
  by_cases hw : dotProduct w w = 0
  · rw [hw]
    exact mul_nonneg hC (dotProduct_self_nonneg v)
  · have hw_pos : 0 < dotProduct w w :=
      lt_of_le_of_ne (dotProduct_self_nonneg w) (Ne.symm hw)
    have hdot : dotProduct w w = dotProduct (A.mulVec w) v := by
      dsimp only [w]
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have hsq : (dotProduct w w) ^ 2 ≤ C * dotProduct w w * dotProduct v v := by
      calc (dotProduct w w) ^ 2
          = (dotProduct (A.mulVec w) v) ^ 2 := by rw [hdot]
        _ ≤ dotProduct (A.mulVec w) (A.mulVec w) * dotProduct v v := dotProduct_sq_le _ _
        _ ≤ (C * dotProduct w w) * dotProduct v v :=
            mul_le_mul_of_nonneg_right (hA w) (dotProduct_self_nonneg v)
    nlinarith

/-- Operator-norm bound transfers from `A` to `Aᵀ` for square matrices: if `‖A w‖₂² ≤ C ‖w‖₂²`
for all `w`, then `‖Aᵀ v‖₂² ≤ C ‖v‖₂²` for all `v`. -/
lemma dotProduct_transpose_mulVec_le_of_mulVec_le [Fintype ι] {A : Matrix ι ι ℝ} {C : ℝ}
    (hA : ∀ w : ι → ℝ, dotProduct (A.mulVec w) (A.mulVec w) ≤ C * dotProduct w w)
    (v : ι → ℝ) :
    dotProduct (Aᵀ.mulVec v) (Aᵀ.mulVec v) ≤ C * dotProduct v v := by
  by_cases hv : dotProduct v v = 0
  · have hw_nonneg : 0 ≤ dotProduct (Aᵀ.mulVec v) (Aᵀ.mulVec v) := dotProduct_self_nonneg _
    have hdot : dotProduct (Aᵀ.mulVec v) (Aᵀ.mulVec v) =
        dotProduct (A.mulVec (Aᵀ.mulVec v)) v := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have hsq : (dotProduct (Aᵀ.mulVec v) (Aᵀ.mulVec v)) ^ 2 ≤ 0 := by
      calc (dotProduct (Aᵀ.mulVec v) (Aᵀ.mulVec v)) ^ 2
          = (dotProduct (A.mulVec (Aᵀ.mulVec v)) v) ^ 2 := by rw [hdot]
        _ ≤ dotProduct (A.mulVec (Aᵀ.mulVec v)) (A.mulVec (Aᵀ.mulVec v)) * dotProduct v v :=
            dotProduct_sq_le _ _
        _ = 0 := by rw [hv, mul_zero]
    have hzero : dotProduct (Aᵀ.mulVec v) (Aᵀ.mulVec v) = 0 := by nlinarith
    rw [hzero, hv, mul_zero]
  · have hv_pos : 0 < dotProduct v v :=
      lt_of_le_of_ne (dotProduct_self_nonneg v) (Ne.symm hv)
    have hC : 0 ≤ C := by
      have h1 := hA v
      have h2 : 0 ≤ dotProduct (A.mulVec v) (A.mulVec v) := dotProduct_self_nonneg _
      nlinarith
    exact dotProduct_transpose_mulVec_le_of_mulVec_le_of_nonneg hC hA v

/-- Entrywise bound from an $\ell^2$ operator-norm bound: if `‖A v‖₂² ≤ C ‖v‖₂²` for all `v`,
then `|A a b| ≤ √C`. -/
lemma abs_entry_le_sqrt_of_mulVec_le [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {C : ℝ}
    (hA : ∀ v : n → ℝ, dotProduct (A.mulVec v) (A.mulVec v) ≤ C * dotProduct v v)
    (a : m) (b : n) : |A a b| ≤ Real.sqrt C := by
  classical
  let e : n → ℝ := Pi.single b 1
  have he_dot : dotProduct e e = 1 := by
    simp [e, dotProduct, Pi.single_apply]
  have hAe : A.mulVec e a = A a b := by
    simp [e, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hsq : (A a b) ^ 2 ≤ C := by
    calc (A a b) ^ 2
        = (A.mulVec e a) ^ 2 := by rw [hAe]
      _ ≤ dotProduct (A.mulVec e) (A.mulVec e) := sq_le_dotProduct_self _ a
      _ ≤ C * dotProduct e e := hA e
      _ = C := by rw [he_dot, mul_one]
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

end L2OperatorBounds

end PaperLib.Matrix
