/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Normalized Hessian Curvature Trace Ratio

This module develops the matrix-geometric properties of the normalized Hessian curvature trace
ratio $\frac{1}{m}\mathrm{Tr}(H_p^{-1} H_q)$ comparing a target curvature matrix $H_p$ and a
reference (or Fisher information) curvature matrix $H_q$ in $M_{m \times m}(\mathbb{R})$, proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.InformationTheory.normalizedHessianTraceRatio`: the normalized curvature trace ratio
  `(H_p⁻¹ * H_q).trace / m` for `H_p H_q : Matrix (Fin m) (Fin m) ℝ`.

## Main results

* `PaperLib.InformationTheory.normalizedHessianTraceRatio_def`,
  `PaperLib.InformationTheory.normalizedHessianTraceRatio_zero_left`,
  `PaperLib.InformationTheory.normalizedHessianTraceRatio_zero_right`,
  `PaperLib.InformationTheory.normalizedHessianTraceRatio_add_right`,
  `PaperLib.InformationTheory.normalizedHessianTraceRatio_smul_right`: definitional unfolding,
  boundary evaluations, and linearity in the numerator matrix.
* `PaperLib.InformationTheory.normalizedHessianTraceRatio_self`: baseline identity
  `normalizedHessianTraceRatio H H = 1` for positive-definite `H` when `m ≠ 0`.
* `PaperLib.InformationTheory.normalizedHessianTraceRatio_conj`: congruence invariance
  `normalizedHessianTraceRatio (Jᵀ * H_p * J) (Jᵀ * H_q * J) = normalizedHessianTraceRatio H_p H_q`
  under invertible coordinate transformations `J` (`IsUnit J.det`).
* `PaperLib.InformationTheory.normalizedHessianTraceRatio_diagonal`: closed-form diagonal
  evaluation `(∑ i : Fin m, d_q i / d_p i) / m`.
* `PaperLib.InformationTheory.normalizedHessianTraceRatio_nonneg`,
  `PaperLib.InformationTheory.normalizedHessianTraceRatio_pos`: nonnegativity for
  `H_p.PosDef` and `H_q.PosSemidef`, and strict positivity when both matrices are positive definite
  and `m ≠ 0`.
* `PaperLib.InformationTheory.normalizedHessianTraceRatio_sub_one`,
  `PaperLib.InformationTheory.one_le_normalizedHessianTraceRatio_of_sub_posSemidef`,
  `PaperLib.InformationTheory.one_lt_normalizedHessianTraceRatio_of_sub_posSemidef_of_ne`,
  `PaperLib.InformationTheory.normalizedHessianTraceRatio_le_one_of_sub_posSemidef`,
  `PaperLib.InformationTheory.normalizedHessianTraceRatio_lt_one_of_sub_posSemidef_of_ne`,
  `PaperLib.InformationTheory.normalizedHessianTraceRatio_eq_one_iff_of_sub_posSemidef`:
  deviation formula and Loewner-order monotonicity, strict dominance, and equality
  characterization around `1`.

## References

* S.-i. Amari and H. Nagaoka, *Methods of Information Geometry*, Translations of Mathematical
  Monographs **191**, American Mathematical Society, 2007, `doi:10.1090/mmono/191`.
* I. Csiszár, "$I$-Divergence Geometry of Probability Distributions and Minimization Problems",
  *The Annals of Probability* **3** (1975), 146–158, `doi:10.1214/aop/1176996454`.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  `ISBN 978-0-521-54823-6`, `doi:10.1017/cbo9781139020411`.
-/

public section

open scoped Matrix

namespace PaperLib.InformationTheory

section NormalizedHessianTraceRatio

/-- Normalized Hessian curvature trace ratio $\frac{1}{m}\mathrm{Tr}(H_p^{-1} H_q)$ for
$m \times m$ real matrices `H_p` and `H_q`. -/
noncomputable def normalizedHessianTraceRatio {m : ℕ}
    (H_p H_q : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  (H_p⁻¹ * H_q).trace / m

/-- Unfolding identity for `normalizedHessianTraceRatio`. -/
theorem normalizedHessianTraceRatio_def {m : ℕ} (H_p H_q : Matrix (Fin m) (Fin m) ℝ) :
    normalizedHessianTraceRatio H_p H_q = (H_p⁻¹ * H_q).trace / m := by rfl

/-- Evaluating `normalizedHessianTraceRatio` with zero left matrix yields `0`. -/
@[simp, grind =]
theorem normalizedHessianTraceRatio_zero_left {m : ℕ} (H_q : Matrix (Fin m) (Fin m) ℝ) :
    normalizedHessianTraceRatio 0 H_q = 0 := by
  simp [normalizedHessianTraceRatio_def]

/-- Evaluating `normalizedHessianTraceRatio` with zero right matrix yields `0`. -/
@[simp, grind =]
theorem normalizedHessianTraceRatio_zero_right {m : ℕ} (H_p : Matrix (Fin m) (Fin m) ℝ) :
    normalizedHessianTraceRatio H_p 0 = 0 := by
  simp [normalizedHessianTraceRatio_def]

/-- Additivity of `normalizedHessianTraceRatio` in the numerator matrix `H_q`. -/
theorem normalizedHessianTraceRatio_add_right {m : ℕ}
    (H_p H_q₁ H_q₂ : Matrix (Fin m) (Fin m) ℝ) :
    normalizedHessianTraceRatio H_p (H_q₁ + H_q₂) =
      normalizedHessianTraceRatio H_p H_q₁ + normalizedHessianTraceRatio H_p H_q₂ := by
  simp only [normalizedHessianTraceRatio_def, Matrix.mul_add, Matrix.trace_add, add_div]

/-- Scalar homogeneity of `normalizedHessianTraceRatio` in the numerator matrix `H_q`. -/
theorem normalizedHessianTraceRatio_smul_right {m : ℕ}
    (H_p H_q : Matrix (Fin m) (Fin m) ℝ) (c : ℝ) :
    normalizedHessianTraceRatio H_p (c • H_q) = c * normalizedHessianTraceRatio H_p H_q := by
  simp only [normalizedHessianTraceRatio_def, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    mul_div_assoc]

/-- For any positive-definite matrix `H` on a nonempty index set, the self trace ratio equals
`1`. -/
@[simp, grind =]
theorem normalizedHessianTraceRatio_self {m : ℕ} [NeZero m] {H : Matrix (Fin m) (Fin m) ℝ}
    (hH : H.PosDef) :
    normalizedHessianTraceRatio H H = 1 := by
  simp [normalizedHessianTraceRatio_def,
    Matrix.nonsing_inv_mul H (IsUnit.mk0 H.det hH.det_pos.ne')]

/-- Coordinate-reparameterization invariance of `normalizedHessianTraceRatio`: for any invertible
Jacobian matrix $J \in \mathrm{GL}_m(\mathbb{R})$ (`IsUnit J.det`), congruent matrices
$J^{\mathsf{T}} H_p J$ and $J^{\mathsf{T}} H_q J$ have the same normalized trace ratio as
`H_p` and `H_q`. -/
theorem normalizedHessianTraceRatio_conj {m : ℕ}
    (H_p H_q : Matrix (Fin m) (Fin m) ℝ) {J : Matrix (Fin m) (Fin m) ℝ}
    (hJ : IsUnit J.det) :
    normalizedHessianTraceRatio (Jᵀ * H_p * J) (Jᵀ * H_q * J) =
      normalizedHessianTraceRatio H_p H_q := by
  rw [normalizedHessianTraceRatio_def, normalizedHessianTraceRatio_def]
  congr 1
  by_cases hHp : H_p.det = 0
  · have hdet0 : (Jᵀ * H_p * J).det = 0 := by
      rw [Matrix.det_mul, Matrix.det_mul, hHp, mul_zero, zero_mul]
    rw [Matrix.inv_def, Matrix.inv_def, hdet0, hHp]
    simp
  · have hHp_unit : IsUnit H_p.det := IsUnit.mk0 H_p.det hHp
    have hJT_unit : IsUnit Jᵀ.det := by simpa [Matrix.det_transpose] using hJ
    have hinv : (Jᵀ * H_p * J)⁻¹ = J⁻¹ * H_p⁻¹ * (Jᵀ)⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      calc (Jᵀ * H_p * J) * (J⁻¹ * H_p⁻¹ * (Jᵀ)⁻¹)
          = Jᵀ * H_p * (J * J⁻¹) * H_p⁻¹ * (Jᵀ)⁻¹ := by simp only [Matrix.mul_assoc]
        _ = Jᵀ * (H_p * H_p⁻¹) * (Jᵀ)⁻¹ := by
            rw [Matrix.mul_nonsing_inv J hJ, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = Jᵀ * (Jᵀ)⁻¹ := by rw [Matrix.mul_nonsing_inv H_p hHp_unit, Matrix.mul_one]
        _ = 1 := Matrix.mul_nonsing_inv Jᵀ hJT_unit
    have hprod : (Jᵀ * H_p * J)⁻¹ * (Jᵀ * H_q * J) = J⁻¹ * (H_p⁻¹ * H_q) * J := by
      rw [hinv]
      calc (J⁻¹ * H_p⁻¹ * (Jᵀ)⁻¹) * (Jᵀ * H_q * J)
          = J⁻¹ * H_p⁻¹ * ((Jᵀ)⁻¹ * Jᵀ) * H_q * J := by simp only [Matrix.mul_assoc]
        _ = J⁻¹ * (H_p⁻¹ * H_q) * J := by
            rw [Matrix.nonsing_inv_mul Jᵀ hJT_unit, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
    rw [hprod, Matrix.trace_mul_cycle, Matrix.mul_nonsing_inv J hJ, Matrix.one_mul]

/-- Closed-form diagonal specialization of `normalizedHessianTraceRatio` when all diagonal entries
of `Matrix.diagonal d_p` are nonzero. -/
theorem normalizedHessianTraceRatio_diagonal {m : ℕ}
    {d_p : Fin m → ℝ} (hd : ∀ i, d_p i ≠ 0) (d_q : Fin m → ℝ) :
    normalizedHessianTraceRatio (Matrix.diagonal d_p) (Matrix.diagonal d_q) =
      (∑ i : Fin m, d_q i / d_p i) / m := by
  have hinv : (Matrix.diagonal d_p)⁻¹ = Matrix.diagonal (fun i ↦ (d_p i)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := Fin m) (α := ℝ) with i
    exact mul_inv_cancel₀ (hd i)
  rw [normalizedHessianTraceRatio_def, hinv, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  simp [div_eq_inv_mul]

section TracePositivity
open scoped MatrixOrder

private lemma posSemidef_sqrt_mul_transpose_self {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ}
    (hB : B.PosSemidef) :
    CFC.sqrt B * (CFC.sqrt B)ᵀ = B := by
  have hB0 : 0 ≤ B := Matrix.nonneg_iff_posSemidef.mpr hB
  have hS_psd : (CFC.sqrt B).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)
  have hST : (CFC.sqrt B)ᵀ = CFC.sqrt B := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS_psd.isHermitian.eq
  rw [hST]
  exact CFC.sqrt_mul_sqrt_self B hB0

private lemma trace_mul_nonneg_of_posDef_of_posSemidef {m : ℕ}
    {A B : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  let S : Matrix (Fin m) (Fin m) ℝ := CFC.sqrt B
  have hBS : S * Sᵀ = B := posSemidef_sqrt_mul_transpose_self hB
  have hpsd : (Sᵀ * A * S).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hA.posSemidef.conjTranspose_mul_mul_same S
  rw [← hBS, Matrix.trace_mul_cycle', ← Matrix.mul_assoc]
  exact hpsd.trace_nonneg

private lemma eq_zero_of_trace_mul_eq_zero_of_posDef_of_posSemidef {m : ℕ}
    {A B : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef) (hB : B.PosSemidef)
    (htr0 : (A * B).trace = 0) :
    B = 0 := by
  let S : Matrix (Fin m) (Fin m) ℝ := CFC.sqrt B
  have hBS : S * Sᵀ = B := posSemidef_sqrt_mul_transpose_self hB
  have htr : (Sᵀ * A * S).trace = 0 := by
    rw [← htr0, ← hBS, Matrix.trace_mul_cycle', ← Matrix.mul_assoc]
  have hpsd : (Sᵀ * A * S).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hA.posSemidef.conjTranspose_mul_mul_same S
  have hdiag0 : ∀ i : Fin m, (Sᵀ * A * S) i i = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hpsd.diag_nonneg).mp htr i (Finset.mem_univ i)
  have hS0 : S = 0 := by
    ext j i
    let v : Fin m → ℝ := fun k ↦ S k i
    have hquad : star v ⬝ᵥ (A *ᵥ v) = (Sᵀ * A * S) i i := by
      simp only [v, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
        star_trivial, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      ring
    by_contra hji
    have hv_ne : v ≠ 0 := fun hv0 ↦ hji (congr_fun hv0 j)
    have hpos := hA.dotProduct_mulVec_pos hv_ne
    rw [hquad, hdiag0 i] at hpos
    exact lt_irrefl 0 hpos
  rw [← hBS, hS0, Matrix.zero_mul]

end TracePositivity

/-- When $H_p$ is positive definite and $H_q$ is positive semidefinite,
`normalizedHessianTraceRatio H_p H_q` is nonnegative. -/
theorem normalizedHessianTraceRatio_nonneg {m : ℕ}
    {H_p H_q : Matrix (Fin m) (Fin m) ℝ} (hHp : H_p.PosDef) (hHq : H_q.PosSemidef) :
    0 ≤ normalizedHessianTraceRatio H_p H_q := by
  rw [normalizedHessianTraceRatio_def]
  exact div_nonneg (trace_mul_nonneg_of_posDef_of_posSemidef hHp.inv hHq) (Nat.cast_nonneg m)

/-- When both $H_p$ and $H_q$ are positive definite on a nonempty parameter space,
`normalizedHessianTraceRatio H_p H_q` is strictly positive. -/
theorem normalizedHessianTraceRatio_pos {m : ℕ} [NeZero m]
    {H_p H_q : Matrix (Fin m) (Fin m) ℝ} (hHp : H_p.PosDef) (hHq : H_q.PosDef) :
    0 < normalizedHessianTraceRatio H_p H_q := by
  rw [normalizedHessianTraceRatio_def]
  refine div_pos ?_ (Nat.cast_pos.mpr (NeZero.pos m))
  have hnn := trace_mul_nonneg_of_posDef_of_posSemidef hHp.inv hHq.posSemidef
  refine lt_of_le_of_ne hnn fun hzero ↦ ?_
  have hHq0 := eq_zero_of_trace_mul_eq_zero_of_posDef_of_posSemidef
    hHp.inv hHq.posSemidef hzero.symm
  have hdet := hHq.det_pos
  rw [hHq0, Matrix.det_zero] at hdet
  exact lt_irrefl 0 hdet

/-- Deviation of `normalizedHessianTraceRatio H_p H_q` from `1` in terms of the curvature
difference `H_q - H_p` when $H_p$ is positive definite. -/
theorem normalizedHessianTraceRatio_sub_one {m : ℕ} [NeZero m]
    {H_p : Matrix (Fin m) (Fin m) ℝ} (hHp : H_p.PosDef) (H_q : Matrix (Fin m) (Fin m) ℝ) :
    normalizedHessianTraceRatio H_p H_q - 1 = (H_p⁻¹ * (H_q - H_p)).trace / m := by
  rw [← normalizedHessianTraceRatio_self hHp, normalizedHessianTraceRatio_def,
    normalizedHessianTraceRatio_def, ← sub_div, ← Matrix.trace_sub, Matrix.mul_sub]

/-- Loewner monotonicity above `1`: if $H_p \succ 0$ and $H_q - H_p \succeq 0$, then
`1 ≤ normalizedHessianTraceRatio H_p H_q`. -/
theorem one_le_normalizedHessianTraceRatio_of_sub_posSemidef {m : ℕ} [NeZero m]
    {H_p H_q : Matrix (Fin m) (Fin m) ℝ} (hHp : H_p.PosDef) (hsub : (H_q - H_p).PosSemidef) :
    1 ≤ normalizedHessianTraceRatio H_p H_q := by
  rw [← sub_nonneg, normalizedHessianTraceRatio_sub_one hHp]
  exact div_nonneg (trace_mul_nonneg_of_posDef_of_posSemidef hHp.inv hsub) (Nat.cast_nonneg m)

/-- Strict Loewner dominance above `1`: if $H_p \succ 0$, $H_q - H_p \succeq 0$, and
$H_p \ne H_q$, then `1 < normalizedHessianTraceRatio H_p H_q`. -/
theorem one_lt_normalizedHessianTraceRatio_of_sub_posSemidef_of_ne {m : ℕ} [NeZero m]
    {H_p H_q : Matrix (Fin m) (Fin m) ℝ} (hHp : H_p.PosDef) (hsub : (H_q - H_p).PosSemidef)
    (hne : H_p ≠ H_q) :
    1 < normalizedHessianTraceRatio H_p H_q := by
  rw [← sub_pos, normalizedHessianTraceRatio_sub_one hHp]
  refine div_pos ?_ (Nat.cast_pos.mpr (NeZero.pos m))
  have hnn := trace_mul_nonneg_of_posDef_of_posSemidef hHp.inv hsub
  refine lt_of_le_of_ne hnn fun hzero ↦ hne ?_
  have hdiff0 := eq_zero_of_trace_mul_eq_zero_of_posDef_of_posSemidef hHp.inv hsub hzero.symm
  exact (sub_eq_zero.mp hdiff0).symm

/-- Loewner monotonicity below `1`: if $H_p \succ 0$ and $H_p - H_q \succeq 0$, then
`normalizedHessianTraceRatio H_p H_q ≤ 1`. -/
theorem normalizedHessianTraceRatio_le_one_of_sub_posSemidef {m : ℕ} [NeZero m]
    {H_p H_q : Matrix (Fin m) (Fin m) ℝ} (hHp : H_p.PosDef) (hsub : (H_p - H_q).PosSemidef) :
    normalizedHessianTraceRatio H_p H_q ≤ 1 := by
  have hneg : normalizedHessianTraceRatio H_p H_q - 1 = -((H_p⁻¹ * (H_p - H_q)).trace / m) := by
    rw [normalizedHessianTraceRatio_sub_one hHp, ← neg_div, ← Matrix.trace_neg,
      ← Matrix.mul_neg, neg_sub]
  rw [← sub_nonpos, hneg, neg_nonpos]
  exact div_nonneg (trace_mul_nonneg_of_posDef_of_posSemidef hHp.inv hsub) (Nat.cast_nonneg m)

/-- Strict Loewner dominance below `1`: if $H_p \succ 0$, $H_p - H_q \succeq 0$, and
$H_p \ne H_q$, then `normalizedHessianTraceRatio H_p H_q < 1`. -/
theorem normalizedHessianTraceRatio_lt_one_of_sub_posSemidef_of_ne {m : ℕ} [NeZero m]
    {H_p H_q : Matrix (Fin m) (Fin m) ℝ} (hHp : H_p.PosDef) (hsub : (H_p - H_q).PosSemidef)
    (hne : H_p ≠ H_q) :
    normalizedHessianTraceRatio H_p H_q < 1 := by
  have hneg : normalizedHessianTraceRatio H_p H_q - 1 = -((H_p⁻¹ * (H_p - H_q)).trace / m) := by
    rw [normalizedHessianTraceRatio_sub_one hHp, ← neg_div, ← Matrix.trace_neg,
      ← Matrix.mul_neg, neg_sub]
  rw [← sub_neg, hneg, neg_neg_iff_pos]
  refine div_pos ?_ (Nat.cast_pos.mpr (NeZero.pos m))
  have hnn := trace_mul_nonneg_of_posDef_of_posSemidef hHp.inv hsub
  refine lt_of_le_of_ne hnn fun hzero ↦ hne ?_
  have hdiff0 := eq_zero_of_trace_mul_eq_zero_of_posDef_of_posSemidef hHp.inv hsub hzero.symm
  exact sub_eq_zero.mp hdiff0

/-- Exact equality characterization under Loewner dominance: if $H_p \succ 0$ and
$H_q - H_p \succeq 0$, then `normalizedHessianTraceRatio H_p H_q = 1` if and only if
$H_p = H_q$. -/
theorem normalizedHessianTraceRatio_eq_one_iff_of_sub_posSemidef {m : ℕ} [NeZero m]
    {H_p H_q : Matrix (Fin m) (Fin m) ℝ} (hHp : H_p.PosDef) (hsub : (H_q - H_p).PosSemidef) :
    normalizedHessianTraceRatio H_p H_q = 1 ↔ H_p = H_q := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · by_contra hne
    exact absurd heq (ne_of_gt
      (one_lt_normalizedHessianTraceRatio_of_sub_posSemidef_of_ne hHp hsub hne))
  · rintro rfl
    exact normalizedHessianTraceRatio_self hHp

end NormalizedHessianTraceRatio

section Witnesses

-- Non-vacuity witnesses on `Fin 2` exercising `> 1`, `< 1`, `= 1`, and congruence invariance.
example :
    let H_p : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, (1 / 2 : ℝ)]
    let H_q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 1]
    H_p.PosDef ∧ H_q.PosDef ∧
      1 < normalizedHessianTraceRatio H_p H_q ∧
      normalizedHessianTraceRatio H_p H_q = 3 / 2 := by
  intro H_p H_q
  have hHp : H_p.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hHq : H_q.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hdiag : normalizedHessianTraceRatio H_p H_q = 3 / 2 := by
    rw [normalizedHessianTraceRatio_diagonal (fun i ↦ by fin_cases i <;> norm_num)]
    simp [Fin.sum_univ_two]
    norm_num
  exact ⟨hHp, hHq, by linarith, hdiag⟩

example :
    let H_p : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let H_q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 1]
    H_p.PosDef ∧ H_q.PosDef ∧
      normalizedHessianTraceRatio H_p H_q < 1 ∧
      normalizedHessianTraceRatio H_p H_q = 3 / 4 := by
  intro H_p H_q
  have hHp : H_p.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hHq : H_q.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hdiag : normalizedHessianTraceRatio H_p H_q = 3 / 4 := by
    rw [normalizedHessianTraceRatio_diagonal (fun i ↦ by fin_cases i <;> norm_num)]
    simp [Fin.sum_univ_two]
    norm_num
  exact ⟨hHp, hHq, by linarith, hdiag⟩

example :
    let H_p : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let H_q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 1]
    let J : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
    normalizedHessianTraceRatio (Jᵀ * H_p * J) (Jᵀ * H_q * J) = 3 / 4 := by
  intro H_p H_q J
  have hJ : IsUnit J.det := by
    have hdet : J.det = 1 := by simp [J, Matrix.det_fin_two]
    rw [hdet]
    exact isUnit_one
  rw [normalizedHessianTraceRatio_conj H_p H_q hJ,
    normalizedHessianTraceRatio_diagonal (fun i ↦ by fin_cases i <;> norm_num)]
  simp [Fin.sum_univ_two]
  norm_num

end Witnesses

end PaperLib.InformationTheory
