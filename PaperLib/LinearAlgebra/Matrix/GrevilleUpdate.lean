/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.RowCol

import PaperLib.LinearAlgebra.Matrix.PartitionedPinv

/-!
# Greville Rank-One Update for Moore–Penrose Pseudoinverses

This module develops Greville's rank-one recursive update theory for the Moore–Penrose
pseudoinverse of row-augmented matrices `fromRows A r` and column-augmented matrices
`fromCols A v` over an arbitrary star-ordered field `R` (including `ℚ`, `ℝ`, and `ℂ`), together
with the Hermitian Gram recursion `(fromRows A r).pinv * (fromRows A r).pinvᴴ`, the recursive
minimum-norm vector update on `Sum.elim y y₀`, the Euclidean Pythagorean norm identity over
`[RCLike 𝕜]`, and concrete `Fin 1 × Fin 2` and `Fin 2 × Fin 1` separation witnesses, all
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* **Orthogonal row residual identities**: `Matrix.mul_conjTranspose_mul_one_sub_pinv_mul`,
  `Matrix.mul_one_sub_pinv_mul_idem`, `Matrix.one_sub_pinv_mul_mul_conjTranspose_mul_one_sub`,
  `Matrix.conjTranspose_pinv_mul_conjTranspose_mul_one_sub_pinv_mul`,
  `Matrix.pinv_mul_self_mul_conjTranspose_mul_one_sub_pinv_mul`,
  `Matrix.conjTranspose_mul_one_sub_pinv_mul_mulVec`.
* **Greville row and column updates**: `Matrix.pinv_unit_row_of_ne_zero`,
  `Matrix.isMoorePenroseInverse_fromRows_unit_of_ne_zero`, `Matrix.pinv_fromRows_unit_of_ne_zero`,
  `Matrix.isUnit_one_add_mul_conjTranspose_unit`,
  `Matrix.isMoorePenroseInverse_fromRows_unit_of_eq_zero`, `Matrix.pinv_fromRows_unit_of_eq_zero`,
  `Matrix.pinv_fromRows_unit`, `Matrix.pinv_fromCols_unit_of_ne_zero`,
  `Matrix.pinv_fromCols_unit_of_eq_zero`, `Matrix.pinv_fromCols_unit`.
* **Gram recursion, vector recursion, Pythagorean norm identity, and witnesses**:
  `Matrix.pinv_fromRows_mul_conjTranspose_of_ne_zero`,
  `Matrix.pinv_fromRows_mul_conjTranspose_of_eq_zero`,
  `Matrix.pinv_fromRows_mulVec_elim_of_ne_zero`,
  `Matrix.pinv_fromRows_mulVec_elim_of_eq_zero`, `Matrix.pinv_fromRows_mulVec_elim`,
  `Matrix.inner_pinv_mulVec_pinv_row_residual_mulVec`,
  `Matrix.norm_sq_pinv_fromRows_mulVec_of_ne_zero`,
  `Matrix.norm_sq_pinv_fromRows_mulVec_of_ne_zero'`,
  `Matrix.pinv_fromRows_replicateRow_mulVec_of_ne_zero`,
  `Matrix.norm_sq_pinv_fromRows_replicateRow_mulVec_of_ne_zero`,
  `Matrix.greville_ne_zero_fin_one_two_witness`, `Matrix.greville_eq_zero_fin_one_two_witness`,
  `Matrix.greville_fromCols_fin_two_one_witness`.

## References

* T. N. E. Greville, *Some applications of the pseudoinverse of a matrix*, SIAM Review **2**
  (1960), 15–22, doi:10.1137/1002004.
* A. Ben-Israel and T. N. E. Greville, *Generalized Inverses: Theory and Applications*, 2nd ed.,
  CMS Books in Mathematics, Springer, 2003, doi:10.1007/b97366, ISBN 978-0-387-00293-4.
* S. L. Campbell and C. D. Meyer, *Generalized Inverses of Linear Transformations*, Classics in
  Applied Mathematics, SIAM, 2009, doi:10.1137/1.9780898719048, ISBN 978-0-89871-671-9.

## Tags

Moore-Penrose pseudoinverse, Greville update, rank-one update, recursive least squares,
Gram matrix, Pythagorean norm identity
-/

public section

namespace Matrix

/-! ### 1. Orthogonal residual identities and `Unit × Unit` inversion helpers -/

section UnitScalarHelpers

private lemma unit_mul_conjTranspose_self_entry_ne_zero {R n : Type*} [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] [Fintype n] {c : Matrix Unit n R} (hc : c ≠ 0) :
    (c * cᴴ) () () ≠ 0 := by
  intro hz; apply hc; rw [← self_mul_conjTranspose_eq_zero]
  ext i j; cases i; cases j; exact hz

private lemma unit_matrix_isUnit_of_ne_zero {R : Type*} [Field R] {S : Matrix Unit Unit R}
    (hS : S () () ≠ 0) : IsUnit S := by
  refine ⟨⟨S, Matrix.of fun _ _ ↦ (S () ())⁻¹, ?_, ?_⟩, rfl⟩ <;>
    · ext i j; cases i; cases j; simp [Matrix.mul_apply, hS]

private lemma unit_matrix_inv_eq {R : Type*} [Field R] {S : Matrix Unit Unit R}
    (hS : S () () ≠ 0) : S⁻¹ = Matrix.of fun _ _ ↦ (S () ())⁻¹ := by
  refine inv_eq_right_inv ?_; ext i j; cases i; cases j; simp [Matrix.mul_apply, hS]

private lemma mul_unit_mul_eq_smul {R m p : Type*} [CommSemiring R]
    (X : Matrix m Unit R) (S : Matrix Unit Unit R) (Y : Matrix Unit p R) :
    X * S * Y = S () () • (X * Y) := by
  ext i j; simp only [Matrix.mul_apply, Fintype.univ_punit, Finset.sum_singleton,
    Matrix.smul_apply, smul_eq_mul]; ring

end UnitScalarHelpers

section ResidualOrthog

variable {R m n p : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m] [Fintype n] [DecidableEq n]

private lemma isHermitian_one_sub_pinv_mul_aux (A : Matrix m n R) :
    (1 - A.pinv * A).IsHermitian := isHermitian_one.sub (isHermitian_pinv_mul A)

private lemma mul_one_sub_pinv_mul_aux (A : Matrix m n R) : A * (1 - A.pinv * A) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, mul_pinv_mul_self, sub_self]

private lemma one_sub_pinv_mul_mul_self_aux (A : Matrix m n R) :
    (1 - A.pinv * A) * (1 - A.pinv * A) = 1 - A.pinv * A := by
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_assoc A.pinv A (A.pinv * A), ← Matrix.mul_assoc A A.pinv A, mul_pinv_mul_self,
    sub_self, sub_zero]

/-- Left-multiplying `(r * (1 - A.pinv * A))ᴴ` by `A` vanishes identically. -/
theorem mul_conjTranspose_mul_one_sub_pinv_mul (A : Matrix m n R) (r : Matrix p n R) :
    A * (r * (1 - A.pinv * A))ᴴ = 0 := by
  rw [conjTranspose_mul, (isHermitian_one_sub_pinv_mul_aux A).eq, ← Matrix.mul_assoc,
    mul_one_sub_pinv_mul_aux, Matrix.zero_mul]

/-- Right-multiplying `r * (1 - A.pinv * A)` by `1 - A.pinv * A` leaves it invariant. -/
theorem mul_one_sub_pinv_mul_idem (A : Matrix m n R) (r : Matrix p n R) :
    (r * (1 - A.pinv * A)) * (1 - A.pinv * A) = r * (1 - A.pinv * A) := by
  rw [Matrix.mul_assoc, one_sub_pinv_mul_mul_self_aux]

/-- Left-multiplying `(r * (1 - A.pinv * A))ᴴ` by `1 - A.pinv * A` leaves it invariant. -/
theorem one_sub_pinv_mul_mul_conjTranspose_mul_one_sub (A : Matrix m n R) (r : Matrix p n R) :
    (1 - A.pinv * A) * (r * (1 - A.pinv * A))ᴴ = (r * (1 - A.pinv * A))ᴴ := by
  rw [conjTranspose_mul, (isHermitian_one_sub_pinv_mul_aux A).eq, ← Matrix.mul_assoc,
    one_sub_pinv_mul_mul_self_aux]

/-- Left-multiplying `(r * (1 - A.pinv * A))ᴴ` by `A.pinvᴴ` vanishes identically. -/
theorem conjTranspose_pinv_mul_conjTranspose_mul_one_sub_pinv_mul (A : Matrix m n R)
    (r : Matrix p n R) : A.pinvᴴ * (r * (1 - A.pinv * A))ᴴ = 0 := by
  simpa only [conjTranspose_mul, conjTranspose_zero] using
    congrArg conjTranspose (mul_one_sub_pinv_mul_mul_pinv A r)

/-- Left-multiplying `(r * (1 - A.pinv * A))ᴴ` by `A.pinv * A` vanishes identically. -/
theorem pinv_mul_self_mul_conjTranspose_mul_one_sub_pinv_mul (A : Matrix m n R)
    (r : Matrix p n R) : (A.pinv * A) * (r * (1 - A.pinv * A))ᴴ = 0 := by
  rw [Matrix.mul_assoc, mul_conjTranspose_mul_one_sub_pinv_mul, Matrix.mul_zero]

/-- Action of `(r * (1 - A.pinv * A))ᴴ` on `w` equals `(1 - A.pinv * A) *ᵥ (rᴴ *ᵥ w)`. -/
theorem conjTranspose_mul_one_sub_pinv_mul_mulVec [Fintype p] (A : Matrix m n R)
    (r : Matrix p n R) (w : p → R) :
    (r * (1 - A.pinv * A))ᴴ *ᵥ w = (1 - A.pinv * A) *ᵥ (rᴴ *ᵥ w) := by
  rw [conjTranspose_mul, (isHermitian_one_sub_pinv_mul_aux A).eq, mulVec_mulVec]

end ResidualOrthog

/-! ### 2. Greville rank-one row-addition update (`fromRows A r`) -/

section FromRowsUpdate

variable {R m n : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m] [Fintype n]

/-- For a nonzero single-row matrix `c : Matrix Unit n R` over a star-ordered field `R`, `c * cᴴ`
is a unit with nonzero `((), ())` entry, and `c.pinv = cᴴ * (c * cᴴ)⁻¹`. -/
theorem pinv_unit_row_of_ne_zero {c : Matrix Unit n R} (hc : c ≠ 0) :
    (c * cᴴ) () () ≠ 0 ∧ IsUnit (c * cᴴ) ∧ c.pinv = cᴴ * (c * cᴴ)⁻¹ := by
  have hne : (c * cᴴ) () () ≠ 0 := unit_mul_conjTranspose_self_entry_ne_zero hc
  have hu : IsUnit (c * cᴴ) := unit_matrix_isUnit_of_ne_zero hne
  have hdet : IsUnit (c * cᴴ).det := (isUnit_iff_isUnit_det _).mp hu
  have hRR : (c * cᴴ) * (c * cᴴ)⁻¹ = 1 := (c * cᴴ).mul_nonsing_inv hdet
  have hLL : (c * cᴴ)⁻¹ * (c * cᴴ) = 1 := (c * cᴴ).nonsing_inv_mul hdet
  refine ⟨hne, hu, pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · calc c * (cᴴ * (c * cᴴ)⁻¹) * c = ((c * cᴴ) * (c * cᴴ)⁻¹) * c := by
          simp only [Matrix.mul_assoc]
      _ = c := by rw [hRR, Matrix.one_mul]
  · calc (cᴴ * (c * cᴴ)⁻¹) * c * (cᴴ * (c * cᴴ)⁻¹)
        = cᴴ * ((c * cᴴ)⁻¹ * (c * cᴴ)) * (c * cᴴ)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = cᴴ * (c * cᴴ)⁻¹ := by rw [hLL, Matrix.mul_one]
  · rw [← Matrix.mul_assoc, hRR]; exact isHermitian_one
  · exact isHermitian_conjTranspose_mul_mul c (isHermitian_mul_conjTranspose_self c).inv

/-- **Greville Moore–Penrose verification (`c ≠ 0` case)**: when `c = r * (1 - A.pinv * A) ≠ 0`
and `b = c.pinv`, `fromCols (A.pinv - b * r * A.pinv) b` is the Moore–Penrose inverse of
`fromRows A r`. -/
theorem isMoorePenroseInverse_fromRows_unit_of_ne_zero [DecidableEq n] (A : Matrix m n R)
    {r : Matrix Unit n R} (hc : r * (1 - A.pinv * A) ≠ 0) :
    let c := r * (1 - A.pinv * A)
    let b := c.pinv
    IsMoorePenroseInverse (fromRows A r) (fromCols (A.pinv - b * r * A.pinv) b) := by
  intro c b
  obtain ⟨_, hu, hpinv⟩ := pinv_unit_row_of_ne_zero hc
  have hcc : (c * cᴴ) * (c * cᴴ)⁻¹ = 1 :=
    (c * cᴴ).mul_nonsing_inv ((isUnit_iff_isUnit_det _).mp hu)
  have hcb : c * b = 1 := by change c * c.pinv = 1; rw [hpinv, ← Matrix.mul_assoc, hcc]
  have hrc : r * cᴴ = c * cᴴ := by
    nth_rw 1 [← one_sub_pinv_mul_mul_conjTranspose_mul_one_sub A r]; rw [← Matrix.mul_assoc]
  have hrb : r * b = 1 := by change r * c.pinv = 1; rw [hpinv, ← Matrix.mul_assoc, hrc, hcc]
  have hAb : A * b = 0 := by
    change A * c.pinv = 0
    rw [hpinv, ← Matrix.mul_assoc, mul_conjTranspose_mul_one_sub_pinv_mul, Matrix.zero_mul]
  let G₁ := A.pinv - b * r * A.pinv
  have hAG₁ : A * G₁ = A * A.pinv := by
    simp only [G₁, Matrix.mul_sub, ← Matrix.mul_assoc, hAb, Matrix.zero_mul, sub_zero]
  have hMG : fromRows A r * fromCols G₁ b = fromBlocks (A * A.pinv) 0 0 1 := by
    rw [fromRows_mul_fromCols]
    have h21 : r * G₁ = 0 := by
      simp only [G₁, Matrix.mul_sub, ← Matrix.mul_assoc, hrb, Matrix.one_mul, sub_self]
    rw [hAG₁, hAb, h21, hrb]
  have hGM : fromCols G₁ b * fromRows A r = A.pinv * A + b * c := by
    rw [fromCols_mul_fromRows]
    calc G₁ * A + b * r = A.pinv * A + (b * r - b * (r * (A.pinv * A))) := by
          simp only [G₁, Matrix.sub_mul, Matrix.mul_assoc]; abel
      _ = A.pinv * A + b * c := by simp only [c, Matrix.mul_sub, Matrix.mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hMG, fromBlocks_mul_fromRows]; simp [mul_pinv_mul_self]
  · rw [hGM, Matrix.mul_fromCols]
    have hcG₁ : c * G₁ = -(r * A.pinv) := by
      calc c * G₁ = c * A.pinv - (c * b) * (r * A.pinv) := by
            simp only [G₁, Matrix.mul_sub, Matrix.mul_assoc]
        _ = -(r * A.pinv) := by rw [mul_one_sub_pinv_mul_mul_pinv, hcb, Matrix.one_mul, zero_sub]
    have h1 : (A.pinv * A + b * c) * G₁ = G₁ := by
      rw [Matrix.add_mul, Matrix.mul_assoc A.pinv A G₁, hAG₁, ← Matrix.mul_assoc,
        pinv_mul_self_mul_pinv, Matrix.mul_assoc b c G₁, hcG₁, Matrix.mul_neg,
        ← sub_eq_add_neg, ← Matrix.mul_assoc]
    have h2 : (A.pinv * A + b * c) * b = b := by
      rw [Matrix.add_mul, Matrix.mul_assoc A.pinv A b, hAb, Matrix.mul_zero, zero_add,
        Matrix.mul_assoc, hcb, Matrix.mul_one]
    rw [h1, h2]
  · rw [hMG]; exact IsHermitian.fromBlocks (isHermitian_mul_pinv A) (by simp) isHermitian_one
  · rw [hGM]; exact (isHermitian_pinv_mul A).add (isHermitian_pinv_mul c)

/-- **Greville rank-one row update (`c ≠ 0` case)**: when `c = r * (1 - A.pinv * A) ≠ 0`,
`(fromRows A r).pinv = fromCols (A.pinv - c.pinv * r * A.pinv) c.pinv`. -/
theorem pinv_fromRows_unit_of_ne_zero [DecidableEq n] (A : Matrix m n R)
    {r : Matrix Unit n R} (hc : r * (1 - A.pinv * A) ≠ 0) :
    let c := r * (1 - A.pinv * A)
    let b := c.pinv
    (fromRows A r).pinv = fromCols (A.pinv - b * r * A.pinv) b :=
  pinv_eq_iff_isMoorePenroseInverse.mpr (isMoorePenroseInverse_fromRows_unit_of_ne_zero A hc)

/-- For any row vector `k : Matrix Unit m R` over a star-ordered field `R`, `(1 : Matrix Unit
Unit R) + k * kᴴ` has nonzero `((), ())` entry and is invertible. -/
theorem isUnit_one_add_mul_conjTranspose_unit (k : Matrix Unit m R) :
    ((1 : Matrix Unit Unit R) + k * kᴴ) () () ≠ 0 ∧
      IsUnit ((1 : Matrix Unit Unit R) + k * kᴴ) := by
  have hnn : 0 ≤ (k * kᴴ) () () := by
    simp only [Matrix.mul_apply, conjTranspose_apply]
    exact Finset.sum_nonneg fun j _ ↦ mul_star_self_nonneg (k () j)
  have h01 : (0 : R) ≤ 1 := by simp
  have hle : (1 : R) ≤ 1 + (k * kᴴ) () () := le_add_of_nonneg_right hnn
  have hne : ((1 : Matrix Unit Unit R) + k * kᴴ) () () ≠ 0 := by
    intro hz; simp only [Matrix.add_apply, Matrix.one_apply_eq] at hz
    rw [hz] at hle; exact one_ne_zero (le_antisymm hle h01)
  exact ⟨hne, unit_matrix_isUnit_of_ne_zero hne⟩

/-- **Greville Moore–Penrose verification (`c = 0` case)**: when `r * (1 - A.pinv * A) = 0`,
setting `k = r * A.pinv`, `u = A.pinv * kᴴ`, `d = 1 + k * kᴴ`, and `b = u * d⁻¹`, the matrix
`fromCols (A.pinv - b * r * A.pinv) b` is a Moore–Penrose inverse of `fromRows A r`. -/
theorem isMoorePenroseInverse_fromRows_unit_of_eq_zero [DecidableEq n] (A : Matrix m n R)
    {r : Matrix Unit n R} (hc : r * (1 - A.pinv * A) = 0) :
    let k := r * A.pinv
    let u := A.pinv * kᴴ
    let d := (1 : Matrix Unit Unit R) + k * kᴴ
    let b := u * d⁻¹
    IsMoorePenroseInverse (fromRows A r) (fromCols (A.pinv - b * r * A.pinv) b) := by
  intro k u d b
  have hsub : r - r * A.pinv * A = 0 := by
    have h0 := hc; rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc] at h0; exact h0
  have hkA : k * A = r := (sub_eq_zero.mp hsub).symm
  have hAu : A * u = kᴴ := by
    calc A * u = (A * A.pinv) * kᴴ := by simp only [u, Matrix.mul_assoc]
      _ = (A * A.pinv)ᴴ * (A.pinvᴴ * rᴴ) := by rw [(isHermitian_mul_pinv A).eq, conjTranspose_mul]
      _ = (r * (A.pinv * A * A.pinv))ᴴ := by simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = kᴴ := by rw [pinv_mul_self_mul_pinv]
  have hApu : A.pinv * A * u = u := by simp only [u, ← Matrix.mul_assoc, pinv_mul_self_mul_pinv]
  have hApb : A.pinv * A * b = b := by simp only [b, ← Matrix.mul_assoc, hApu]
  obtain ⟨_, hdu⟩ := isUnit_one_add_mul_conjTranspose_unit k
  have hdd : d * d⁻¹ = 1 := d.mul_nonsing_inv ((isUnit_iff_isUnit_det _).mp hdu)
  have hdInvHerm : (d⁻¹).IsHermitian :=
    (isHermitian_one.add (isHermitian_mul_conjTranspose_self k)).inv
  have hAb : A * b = kᴴ * d⁻¹ := by simp only [b, ← Matrix.mul_assoc, hAu]
  have hrb : r * b = 1 - d⁻¹ := by
    calc r * b = k * (A * u) * d⁻¹ := by rw [← hkA]; simp only [b, Matrix.mul_assoc]
      _ = (d - 1) * d⁻¹ := by rw [hAu, add_sub_cancel_left]
      _ = 1 - d⁻¹ := by rw [Matrix.sub_mul, Matrix.one_mul, hdd]
  let G₁ := A.pinv - b * r * A.pinv
  have hG₁ : G₁ = A.pinv - b * k := by simp only [G₁, k, Matrix.mul_assoc]
  have hMG : fromRows A r * fromCols G₁ b =
      fromBlocks (A * A.pinv - kᴴ * d⁻¹ * k) (kᴴ * d⁻¹) (d⁻¹ * k) (1 - d⁻¹) := by
    rw [fromRows_mul_fromCols]
    have h11 : A * G₁ = A * A.pinv - kᴴ * d⁻¹ * k := by
      rw [hG₁, Matrix.mul_sub, ← Matrix.mul_assoc A b k, hAb]
    have h21 : r * G₁ = d⁻¹ * k := by
      rw [hG₁, Matrix.mul_sub, ← Matrix.mul_assoc r b k, hrb, Matrix.sub_mul, Matrix.one_mul,
        sub_sub_cancel]
    rw [h11, hAb, h21, hrb]
  have hGM : fromCols G₁ b * fromRows A r = A.pinv * A := by
    rw [fromCols_mul_fromRows]
    calc G₁ * A + b * r = A.pinv * A + b * (r - r * A.pinv * A) := by
          simp only [G₁, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
      _ = A.pinv * A := by rw [hsub, Matrix.mul_zero, add_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hMG, fromBlocks_mul_fromRows]; congr 1
    · rw [Matrix.sub_mul, Matrix.mul_assoc (kᴴ * d⁻¹), mul_pinv_mul_self, hkA, sub_add_cancel]
    · rw [Matrix.mul_assoc, hkA, Matrix.sub_mul, Matrix.one_mul]; abel
  · rw [hGM, Matrix.mul_fromCols]
    rw [show A.pinv * A * G₁ = G₁ by
      rw [hG₁, Matrix.mul_sub, pinv_mul_self_mul_pinv, ← Matrix.mul_assoc (A.pinv * A) b k, hApb],
      hApb]
  · rw [hMG]; refine IsHermitian.fromBlocks ?_ ?_ ?_
    · exact (isHermitian_mul_pinv A).sub (isHermitian_conjTranspose_mul_mul k hdInvHerm)
    · rw [conjTranspose_mul, hdInvHerm.eq, conjTranspose_conjTranspose]
    · exact isHermitian_one.sub hdInvHerm
  · rw [hGM]; exact isHermitian_pinv_mul A

/-- **Greville rank-one row update (`c = 0` case)**: when `r * (1 - A.pinv * A) = 0`,
`(fromRows A r).pinv = fromCols (A.pinv - b * r * A.pinv) b` for
`b = A.pinv * (r * A.pinv)ᴴ * (1 + (r * A.pinv) * (r * A.pinv)ᴴ)⁻¹`. -/
theorem pinv_fromRows_unit_of_eq_zero [DecidableEq n] (A : Matrix m n R)
    {r : Matrix Unit n R} (hc : r * (1 - A.pinv * A) = 0) :
    let k := r * A.pinv
    let u := A.pinv * kᴴ
    let d := (1 : Matrix Unit Unit R) + k * kᴴ
    let b := u * d⁻¹
    (fromRows A r).pinv = fromCols (A.pinv - b * r * A.pinv) b :=
  pinv_eq_iff_isMoorePenroseInverse.mpr (isMoorePenroseInverse_fromRows_unit_of_eq_zero A hc)

/-- **Unified Greville rank-one row-addition recursion** for `(fromRows A r).pinv` over an
arbitrary star-ordered field `R`, handling both `r * (1 - A.pinv * A) = 0` and `≠ 0`. -/
theorem pinv_fromRows_unit [DecidableEq n] (A : Matrix m n R) (r : Matrix Unit n R) :
    let c := r * (1 - A.pinv * A)
    let k := r * A.pinv
    let b := @ite _ (c = 0) (Classical.propDecidable _)
      (A.pinv * kᴴ * ((1 : Matrix Unit Unit R) + k * kᴴ)⁻¹) c.pinv
    (fromRows A r).pinv = fromCols (A.pinv - b * r * A.pinv) b := by
  intro c k b; dsimp only [b]; split_ifs with hc
  · exact pinv_fromRows_unit_of_eq_zero A hc
  · exact pinv_fromRows_unit_of_ne_zero A hc

end FromRowsUpdate

/-! ### 3. Greville rank-one column-addition dual (`fromCols A v`) -/

section FromColsUpdate

variable {R m n : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m] [DecidableEq m] [Fintype n]

private lemma rowResidual_conjTranspose_eq_colResidual {A : Matrix m n R} {v : Matrix m Unit R} :
    vᴴ * (1 - Aᴴ.pinv * Aᴴ) = ((1 - A * A.pinv) * v)ᴴ := by
  rw [conjTranspose_mul, conjTranspose_sub, conjTranspose_one, conjTranspose_mul,
    pinv_conjTranspose]

/-- **Greville rank-one column update (`c ≠ 0` case)**: when `c = (1 - A * A.pinv) * v ≠ 0`,
`(fromCols A v).pinv = fromRows (A.pinv - A.pinv * v * c.pinv) c.pinv`. -/
theorem pinv_fromCols_unit_of_ne_zero (A : Matrix m n R) {v : Matrix m Unit R}
    (hc : (1 - A * A.pinv) * v ≠ 0) :
    let c := (1 - A * A.pinv) * v
    let b := c.pinv
    (fromCols A v).pinv = fromRows (A.pinv - A.pinv * v * b) b := by
  intro c b
  have hc' : vᴴ * (1 - Aᴴ.pinv * Aᴴ) ≠ 0 := by
    rw [rowResidual_conjTranspose_eq_colResidual]
    intro h0; apply hc
    simpa only [conjTranspose_conjTranspose, conjTranspose_zero] using congrArg conjTranspose h0
  have h1 : (fromCols A v).pinv = ((fromRows Aᴴ vᴴ).pinv)ᴴ := by
    calc (fromCols A v).pinv = ((fromCols A v)ᴴ.pinv)ᴴ := by
          rw [pinv_conjTranspose, conjTranspose_conjTranspose]
      _ = ((fromRows Aᴴ vᴴ).pinv)ᴴ := by rw [conjTranspose_fromCols_eq_fromRows_conjTranspose]
  have hbH : (vᴴ * (1 - Aᴴ.pinv * Aᴴ)).pinvᴴ = b := by
    rw [rowResidual_conjTranspose_eq_colResidual, pinv_conjTranspose, conjTranspose_conjTranspose]
  rw [h1, pinv_fromRows_unit_of_ne_zero Aᴴ hc']
  simp only [conjTranspose_fromCols_eq_fromRows_conjTranspose, conjTranspose_sub,
    conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [hbH, pinv_conjTranspose, conjTranspose_conjTranspose]

/-- **Greville rank-one column update (`c = 0` case)**: when `(1 - A * A.pinv) * v = 0`,
`(fromCols A v).pinv = fromRows (A.pinv - A.pinv * v * b) b` for
`b = (1 + (A.pinv * v)ᴴ * (A.pinv * v))⁻¹ * ((A.pinv * v)ᴴ * A.pinv)`. -/
theorem pinv_fromCols_unit_of_eq_zero (A : Matrix m n R) {v : Matrix m Unit R}
    (hc : (1 - A * A.pinv) * v = 0) :
    let k := A.pinv * v
    let u := kᴴ * A.pinv
    let d := (1 : Matrix Unit Unit R) + kᴴ * k
    let b := d⁻¹ * u
    (fromCols A v).pinv = fromRows (A.pinv - A.pinv * v * b) b := by
  intro k u d b
  have hc' : vᴴ * (1 - Aᴴ.pinv * Aᴴ) = 0 := by
    rw [rowResidual_conjTranspose_eq_colResidual, hc, conjTranspose_zero]
  have h1 : (fromCols A v).pinv = ((fromRows Aᴴ vᴴ).pinv)ᴴ := by
    rw [← conjTranspose_fromCols_eq_fromRows_conjTranspose, ← pinv_conjTranspose,
      conjTranspose_conjTranspose]
  have hk' : vᴴ * Aᴴ.pinv = kᴴ := by rw [pinv_conjTranspose, conjTranspose_mul]
  have hdHerm : d.IsHermitian := isHermitian_one.add (isHermitian_conjTranspose_mul_self k)
  have hrow : (fromRows Aᴴ vᴴ).pinv = fromCols (Aᴴ.pinv - bᴴ * vᴴ * Aᴴ.pinv) bᴴ := by
    have h := pinv_fromRows_unit_of_eq_zero Aᴴ hc'; dsimp only at h
    have hbH : Aᴴ.pinv * (vᴴ * Aᴴ.pinv)ᴴ *
        ((1 : Matrix Unit Unit R) + (vᴴ * Aᴴ.pinv) * (vᴴ * Aᴴ.pinv)ᴴ)⁻¹ = bᴴ := by
      rw [hk', conjTranspose_conjTranspose]
      change Aᴴ.pinv * k * d⁻¹ = (d⁻¹ * (kᴴ * A.pinv))ᴴ
      rw [conjTranspose_mul, conjTranspose_mul, hdHerm.inv.eq, pinv_conjTranspose,
        conjTranspose_conjTranspose, Matrix.mul_assoc]
    rwa [hbH] at h
  rw [h1, hrow, conjTranspose_fromCols_eq_fromRows_conjTranspose, conjTranspose_sub,
    conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    conjTranspose_conjTranspose, pinv_conjTranspose, conjTranspose_conjTranspose,
    Matrix.mul_assoc]

/-- **Unified Greville rank-one column-addition recursion** for `(fromCols A v).pinv` over an
arbitrary star-ordered field `R`, handling both `(1 - A * A.pinv) * v = 0` and `≠ 0`. -/
theorem pinv_fromCols_unit (A : Matrix m n R) (v : Matrix m Unit R) :
    let c := (1 - A * A.pinv) * v
    let k := A.pinv * v
    let b := @ite _ (c = 0) (Classical.propDecidable _)
      (((1 : Matrix Unit Unit R) + kᴴ * k)⁻¹ * (kᴴ * A.pinv)) c.pinv
    (fromCols A v).pinv = fromRows (A.pinv - A.pinv * v * b) b := by
  intro c k b; dsimp only [b]; split_ifs with hc
  · exact pinv_fromCols_unit_of_eq_zero A hc
  · exact pinv_fromCols_unit_of_ne_zero A hc

end FromColsUpdate

/-! ### 4. Hermitian Gram recursion `(fromRows A r).pinv * (fromRows A r).pinvᴴ` -/

section GramRecursion

variable {R m n : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m] [Fintype n]

private lemma fromCols_greville_mul_conjTranspose_self (A : Matrix m n R) (r : Matrix Unit n R)
    (b : Matrix n Unit R) :
    let G := fromCols (A.pinv - b * r * A.pinv) b
    G * Gᴴ = A.pinv * A.pinvᴴ + (1 + (r * A.pinv * A.pinvᴴ * rᴴ) () ()) • (b * bᴴ) -
      b * r * A.pinv * A.pinvᴴ - A.pinv * A.pinvᴴ * rᴴ * bᴴ := by
  intro G
  have h1 : G * Gᴴ = (A.pinv - b * r * A.pinv) * (A.pinvᴴ - A.pinvᴴ * rᴴ * bᴴ) + b * bᴴ := by
    simp only [G, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows,
      conjTranspose_sub, conjTranspose_mul, Matrix.mul_assoc]
  have hmid : b * (r * A.pinv * A.pinvᴴ * rᴴ) * bᴴ + b * bᴴ =
      (1 + (r * A.pinv * A.pinvᴴ * rᴴ) () ()) • (b * bᴴ) := by
    rw [mul_unit_mul_eq_smul b (r * A.pinv * A.pinvᴴ * rᴴ) bᴴ]
    nth_rw 2 [← one_smul R (b * bᴴ)]; rw [← add_smul, add_comm _ (1 : R)]
  calc G * Gᴴ = (A.pinv - b * r * A.pinv) * (A.pinvᴴ - A.pinvᴴ * rᴴ * bᴴ) + b * bᴴ := h1
    _ = A.pinv * A.pinvᴴ - A.pinv * (A.pinvᴴ * rᴴ * bᴴ) - b * r * A.pinv * A.pinvᴴ +
          (b * (r * A.pinv * A.pinvᴴ * rᴴ) * bᴴ + b * bᴴ) := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
    _ = A.pinv * A.pinvᴴ + (1 + (r * A.pinv * A.pinvᴴ * rᴴ) () ()) • (b * bᴴ) -
          b * r * A.pinv * A.pinvᴴ - A.pinv * A.pinvᴴ * rᴴ * bᴴ := by
          rw [hmid]; simp only [Matrix.mul_assoc]; abel

/-- **Hermitian Gram recursion (`c ≠ 0` case)**: when `c = r * (1 - A.pinv * A) ≠ 0` and
`b = c.pinv`, `(fromRows A r).pinv * (fromRows A r).pinvᴴ` equals
`A.pinv * A.pinvᴴ + (1 + (r * A.pinv * A.pinvᴴ * rᴴ) () ()) • (b * bᴴ) -`
`b * r * A.pinv * A.pinvᴴ - A.pinv * A.pinvᴴ * rᴴ * bᴴ`. -/
theorem pinv_fromRows_mul_conjTranspose_of_ne_zero [DecidableEq n] (A : Matrix m n R)
    {r : Matrix Unit n R} (hc : r * (1 - A.pinv * A) ≠ 0) :
    let c := r * (1 - A.pinv * A)
    let b := c.pinv
    (fromRows A r).pinv * (fromRows A r).pinvᴴ =
      A.pinv * A.pinvᴴ + (1 + (r * A.pinv * A.pinvᴴ * rᴴ) () ()) • (b * bᴴ) -
        b * r * A.pinv * A.pinvᴴ - A.pinv * A.pinvᴴ * rᴴ * bᴴ := by
  intro c b; rw [pinv_fromRows_unit_of_ne_zero A hc]
  exact fromCols_greville_mul_conjTranspose_self A r b

/-- **Hermitian Gram recursion (`c = 0` case)**: when `r * (1 - A.pinv * A) = 0`, setting
`u = A.pinv * A.pinvᴴ * rᴴ`, `(fromRows A r).pinv * (fromRows A r).pinvᴴ` equals
`A.pinv * A.pinvᴴ - (1 + (r * A.pinv * A.pinvᴴ * rᴴ) () ())⁻¹ • (u * uᴴ)`. -/
theorem pinv_fromRows_mul_conjTranspose_of_eq_zero [DecidableEq n] (A : Matrix m n R)
    {r : Matrix Unit n R} (hc : r * (1 - A.pinv * A) = 0) :
    let u := A.pinv * A.pinvᴴ * rᴴ
    (fromRows A r).pinv * (fromRows A r).pinvᴴ =
      A.pinv * A.pinvᴴ - (1 + (r * A.pinv * A.pinvᴴ * rᴴ) () ())⁻¹ • (u * uᴴ) := by
  intro u
  let k := r * A.pinv; let d := (1 : Matrix Unit Unit R) + k * kᴴ; let b := (A.pinv * kᴴ) * d⁻¹
  have hu : A.pinv * kᴴ = u := by simp only [u, k, conjTranspose_mul, Matrix.mul_assoc]
  have hb : b = u * d⁻¹ := by rw [← hu]
  have hd_entry : d () () = 1 + (r * A.pinv * A.pinvᴴ * rᴴ) () () := by
    simp only [d, k, Matrix.add_apply, Matrix.one_apply_eq, conjTranspose_mul, Matrix.mul_assoc]
  obtain ⟨hdne, _⟩ := isUnit_one_add_mul_conjTranspose_unit k
  have hdinv_eq : d⁻¹ = Matrix.of fun _ _ ↦ (d () ())⁻¹ := unit_matrix_inv_eq hdne
  have hdHerm : d.IsHermitian := isHermitian_one.add (isHermitian_mul_conjTranspose_self k)
  have hbH : bᴴ = d⁻¹ * uᴴ := by rw [hb, conjTranspose_mul, hdHerm.inv.eq]
  have hb_mul_u : b * r * A.pinv * A.pinvᴴ = u * d⁻¹ * uᴴ := by
    have h1 : r * A.pinv * A.pinvᴴ = uᴴ := by
      simp only [u, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [Matrix.mul_assoc b r A.pinv, Matrix.mul_assoc b (r * A.pinv) A.pinvᴴ, h1, hb]
  have hu_mul_b : A.pinv * A.pinvᴴ * rᴴ * bᴴ = u * d⁻¹ * uᴴ := by
    calc A.pinv * A.pinvᴴ * rᴴ * bᴴ = u * (d⁻¹ * uᴴ) := by change u * bᴴ = _; rw [hbH]
      _ = u * d⁻¹ * uᴴ := (Matrix.mul_assoc _ _ _).symm
  have hbb : b * bᴴ = ((d () ())⁻¹ * (d () ())⁻¹) • (u * uᴴ) := by
    have h1 : b * bᴴ = u * (d⁻¹ * d⁻¹) * uᴴ := by
      nth_rw 1 [hb]
      rw [hbH, Matrix.mul_assoc u d⁻¹ (d⁻¹ * uᴴ), ← Matrix.mul_assoc d⁻¹ d⁻¹ uᴴ,
        ← Matrix.mul_assoc u (d⁻¹ * d⁻¹) uᴴ]
    rw [h1, mul_unit_mul_eq_smul u (d⁻¹ * d⁻¹) uᴴ, hdinv_eq]
    simp only [Matrix.mul_apply, Fintype.univ_punit, Finset.sum_singleton, Matrix.of_apply]
  have hudinv : u * d⁻¹ * uᴴ = (d () ())⁻¹ • (u * uᴴ) := by
    rw [mul_unit_mul_eq_smul u d⁻¹ uᴴ, hdinv_eq, Matrix.of_apply]
  rw [pinv_fromRows_unit_of_eq_zero A hc, fromCols_greville_mul_conjTranspose_self A r b,
    hb_mul_u, hu_mul_b, hbb, ← hd_entry, hudinv, smul_smul]
  have hscalar : d () () * ((d () ())⁻¹ * (d () ())⁻¹) = (d () ())⁻¹ := by
    rw [← mul_assoc, mul_inv_cancel₀ hdne, one_mul]
  rw [hscalar]; abel_nf

end GramRecursion

/-! ### 5. Minimum-norm vector recursion and Euclidean Pythagorean norm identity -/

section MulVecAndPythagorean

variable {R m n : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m] [Fintype n]

private lemma fromCols_greville_mulVec_elim (A : Matrix m n R) (r : Matrix Unit n R)
    (b : Matrix n Unit R) (y : m → R) (y₀ : Unit → R) :
    fromCols (A.pinv - b * r * A.pinv) b *ᵥ Sum.elim y y₀ =
      A.pinv *ᵥ y + b *ᵥ (y₀ - r *ᵥ (A.pinv *ᵥ y)) := by
  rw [fromCols_mulVec_sumElim, sub_mulVec, mulVec_sub, mulVec_mulVec, mulVec_mulVec]; abel

/-- **Minimum-norm vector recursion (`c ≠ 0` case)**:
`(fromRows A r).pinv *ᵥ Sum.elim y y₀ = A.pinv *ᵥ y + c.pinv *ᵥ (y₀ - r *ᵥ (A.pinv *ᵥ y))`. -/
theorem pinv_fromRows_mulVec_elim_of_ne_zero [DecidableEq n] (A : Matrix m n R)
    {r : Matrix Unit n R} (hc : r * (1 - A.pinv * A) ≠ 0) (y : m → R) (y₀ : Unit → R) :
    let c := r * (1 - A.pinv * A)
    (fromRows A r).pinv *ᵥ Sum.elim y y₀ = A.pinv *ᵥ y + c.pinv *ᵥ (y₀ - r *ᵥ (A.pinv *ᵥ y)) := by
  intro c; rw [pinv_fromRows_unit_of_ne_zero A hc]
  exact fromCols_greville_mulVec_elim A r c.pinv y y₀

/-- **Minimum-norm vector recursion (`c = 0` case)**:
`(fromRows A r).pinv *ᵥ Sum.elim y y₀ = A.pinv *ᵥ y + b *ᵥ (y₀ - r *ᵥ (A.pinv *ᵥ y))` for
`b = A.pinv * (r * A.pinv)ᴴ * (1 + (r * A.pinv) * (r * A.pinv)ᴴ)⁻¹`. -/
theorem pinv_fromRows_mulVec_elim_of_eq_zero [DecidableEq n] (A : Matrix m n R)
    {r : Matrix Unit n R} (hc : r * (1 - A.pinv * A) = 0) (y : m → R) (y₀ : Unit → R) :
    let k := r * A.pinv
    let b := A.pinv * kᴴ * ((1 : Matrix Unit Unit R) + k * kᴴ)⁻¹
    (fromRows A r).pinv *ᵥ Sum.elim y y₀ = A.pinv *ᵥ y + b *ᵥ (y₀ - r *ᵥ (A.pinv *ᵥ y)) := by
  intro k b; rw [pinv_fromRows_unit_of_eq_zero A hc]
  exact fromCols_greville_mulVec_elim A r b y y₀

/-- **Unified minimum-norm vector recursion** for `(fromRows A r).pinv *ᵥ Sum.elim y y₀`. -/
theorem pinv_fromRows_mulVec_elim [DecidableEq n] (A : Matrix m n R) (r : Matrix Unit n R)
    (y : m → R) (y₀ : Unit → R) :
    let c := r * (1 - A.pinv * A)
    let k := r * A.pinv
    let b := @ite _ (c = 0) (Classical.propDecidable _)
      (A.pinv * kᴴ * ((1 : Matrix Unit Unit R) + k * kᴴ)⁻¹) c.pinv
    (fromRows A r).pinv *ᵥ Sum.elim y y₀ = A.pinv *ᵥ y + b *ᵥ (y₀ - r *ᵥ (A.pinv *ᵥ y)) := by
  intro c k b; rw [pinv_fromRows_unit A r]; exact fromCols_greville_mulVec_elim A r b y y₀

end MulVecAndPythagorean

section RCLikeNorm

open scoped ComplexOrder InnerProductSpace

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

private lemma conjTranspose_mulVec_dotProduct_star {p : Type*} [Fintype p]
    (M : Matrix p n 𝕜) (v : p → 𝕜) (θ : n → 𝕜) :
    (Mᴴ *ᵥ v) ⬝ᵥ star θ = v ⬝ᵥ star (M *ᵥ θ) := by
  simp only [dotProduct, mulVec, conjTranspose_apply]
  calc ∑ j : n, (∑ i : p, star (M i j) * v i) * star (θ j)
      = ∑ j : n, ∑ i : p, (star (M i j) * v i) * star (θ j) :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_mul ..
    _ = ∑ i : p, ∑ j : n, v i * (star (M i j) * star (θ j)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring
    _ = ∑ i : p, v i * star (∑ j : n, M i j * θ j) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.mul_sum, star_sum]
          refine congrArg (v i * ·) (Finset.sum_congr rfl fun j _ ↦ ?_); rw [star_mul']

/-- Over `[RCLike 𝕜]`, `A.pinv *ᵥ y` is orthogonal in `EuclideanSpace 𝕜 n` to any Greville
innovation vector `c.pinv *ᵥ w` with `c = r * (1 - A.pinv * A)`. -/
theorem inner_pinv_mulVec_pinv_row_residual_mulVec [DecidableEq n] (A : Matrix m n 𝕜)
    (r : Matrix Unit n 𝕜) (y : m → 𝕜) (w : Unit → 𝕜) :
    let c := r * (1 - A.pinv * A)
    ⟪WithLp.toLp 2 (A.pinv *ᵥ y), WithLp.toLp 2 (c.pinv *ᵥ w)⟫_𝕜 = 0 := by
  intro c; by_cases hc : c = 0
  · simp [hc]
  · obtain ⟨_, _, hpinv⟩ := pinv_unit_row_of_ne_zero hc
    rw [EuclideanSpace.inner_toLp_toLp, hpinv, ← mulVec_mulVec,
      conjTranspose_mulVec_dotProduct_star, mulVec_mulVec, mul_one_sub_pinv_mul_mul_pinv A r,
      zero_mulVec, star_zero, dotProduct_zero]

private lemma unit_mul_conjTranspose_self_eq_norm_sq (c : Matrix Unit n 𝕜) :
    (c * cᴴ) () () = ((‖WithLp.toLp 2 (cᴴ *ᵥ fun _ ↦ (1 : 𝕜))‖ ^ 2 : ℝ) : 𝕜) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Matrix.mul_apply, conjTranspose_apply, mulVec, dotProduct, Fintype.univ_punit,
    Finset.sum_singleton, mul_one, norm_star, RCLike.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [RCLike.star_def, RCLike.mul_conj, RCLike.ofReal_pow]

/-- **Pythagorean norm identity for the Greville update (`c ≠ 0` case)** over `[RCLike 𝕜]`:
`‖(fromRows A r).pinv *ᵥ Sum.elim y y₀‖² = ‖A.pinv *ᵥ y‖² + ‖y₀ () - r () ⬝ᵥ θ₀‖² / ‖cᴴ 1‖²`. -/
theorem norm_sq_pinv_fromRows_mulVec_of_ne_zero [DecidableEq n] (A : Matrix m n 𝕜)
    {r : Matrix Unit n 𝕜} (hc : r * (1 - A.pinv * A) ≠ 0) (y : m → 𝕜) (y₀ : Unit → 𝕜) :
    let c := r * (1 - A.pinv * A)
    let θ₀ := A.pinv *ᵥ y
    let θ₁ := (fromRows A r).pinv *ᵥ Sum.elim y y₀
    ‖WithLp.toLp 2 θ₁‖ ^ 2 =
      ‖WithLp.toLp 2 θ₀‖ ^ 2 +
        ‖y₀ () - r () ⬝ᵥ θ₀‖ ^ 2 / ‖WithLp.toLp 2 (cᴴ *ᵥ fun _ ↦ (1 : 𝕜))‖ ^ 2 := by
  intro c θ₀ θ₁
  let xPerp : n → 𝕜 := cᴴ *ᵥ fun _ ↦ (1 : 𝕜)
  have hθ₁ : θ₁ = θ₀ + c.pinv *ᵥ (y₀ - r *ᵥ θ₀) :=
    pinv_fromRows_mulVec_elim_of_ne_zero A hc y y₀
  have horth : ⟪WithLp.toLp 2 θ₀, WithLp.toLp 2 (c.pinv *ᵥ (y₀ - r *ᵥ θ₀))⟫_𝕜 = 0 :=
    inner_pinv_mulVec_pinv_row_residual_mulVec A r y (y₀ - r *ᵥ θ₀)
  have hadd : WithLp.toLp 2 θ₁ =
      WithLp.toLp 2 θ₀ + WithLp.toLp 2 (c.pinv *ᵥ (y₀ - r *ᵥ θ₀)) := by rw [hθ₁]; rfl
  have hpyth : ‖WithLp.toLp 2 θ₁‖ ^ 2 =
      ‖WithLp.toLp 2 θ₀‖ ^ 2 + ‖WithLp.toLp 2 (c.pinv *ᵥ (y₀ - r *ᵥ θ₀))‖ ^ 2 := by
    rw [hadd, sq, sq, sq]; exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  obtain ⟨hne, _, hpinv⟩ := pinv_unit_row_of_ne_zero hc
  have hcc : (c * cᴴ) () () = ((‖WithLp.toLp 2 xPerp‖ ^ 2 : ℝ) : 𝕜) :=
    unit_mul_conjTranspose_self_eq_norm_sq c
  have hs_ne : ‖WithLp.toLp 2 xPerp‖ ^ 2 ≠ 0 :=
    fun hs0 ↦ hne (by rw [hcc, hs0, RCLike.ofReal_zero])
  have hs_pos : 0 < ‖WithLp.toLp 2 xPerp‖ :=
    lt_of_le_of_ne (norm_nonneg _) fun h0 ↦ hs_ne (by simp [← h0])
  have hinv : (c * cᴴ)⁻¹ = Matrix.of fun _ _ ↦ ((‖WithLp.toLp 2 xPerp‖ ^ 2 : ℝ) : 𝕜)⁻¹ := by
    rw [unit_matrix_inv_eq hne, hcc]
  have hstep : WithLp.toLp 2 (c.pinv *ᵥ (y₀ - r *ᵥ θ₀)) =
      (((‖WithLp.toLp 2 xPerp‖ ^ 2 : ℝ) : 𝕜)⁻¹ * (y₀ () - r () ⬝ᵥ θ₀)) •
        WithLp.toLp 2 xPerp := by
    ext j; rw [PiLp.smul_apply, smul_eq_mul, hpinv, ← mulVec_mulVec, hinv]
    simp only [xPerp, mulVec, dotProduct, conjTranspose_apply, Matrix.of_apply,
      Fintype.univ_punit, Finset.sum_singleton, Pi.sub_apply, mul_one]
    change star (c () j) * (((‖WithLp.toLp 2 xPerp‖ ^ 2 : ℝ) : 𝕜)⁻¹ * (y₀ () - r () ⬝ᵥ θ₀)) =
      ((‖WithLp.toLp 2 xPerp‖ ^ 2 : ℝ) : 𝕜)⁻¹ * (y₀ () - r () ⬝ᵥ θ₀) * star (c () j)
    ring
  have hnorm_step : ‖WithLp.toLp 2 (c.pinv *ᵥ (y₀ - r *ᵥ θ₀))‖ ^ 2 =
      ‖y₀ () - r () ⬝ᵥ θ₀‖ ^ 2 / ‖WithLp.toLp 2 xPerp‖ ^ 2 := by
    rw [hstep, norm_smul, norm_mul, norm_inv, RCLike.norm_ofReal,
      abs_of_nonneg (sq_nonneg _), mul_pow, mul_pow, inv_pow, ← pow_mul]
    have hx_ne : ‖WithLp.toLp 2 xPerp‖ ≠ 0 := hs_pos.ne'
    field_simp [hx_ne]; ring
  rw [hpyth, hnorm_step]

/-- **Pythagorean norm identity written directly in terms of `(1 - A.pinv * A) *ᵥ (rᴴ *ᵥ 1)`**.
-/
theorem norm_sq_pinv_fromRows_mulVec_of_ne_zero' [DecidableEq n] (A : Matrix m n 𝕜)
    {r : Matrix Unit n 𝕜} (hc : r * (1 - A.pinv * A) ≠ 0) (y : m → 𝕜) (y₀ : Unit → 𝕜) :
    let θ₀ := A.pinv *ᵥ y
    let θ₁ := (fromRows A r).pinv *ᵥ Sum.elim y y₀
    let xPerp := (1 - A.pinv * A) *ᵥ (rᴴ *ᵥ fun _ ↦ (1 : 𝕜))
    ‖WithLp.toLp 2 θ₁‖ ^ 2 =
      ‖WithLp.toLp 2 θ₀‖ ^ 2 + ‖y₀ () - r () ⬝ᵥ θ₀‖ ^ 2 / ‖WithLp.toLp 2 xPerp‖ ^ 2 := by
  intro θ₀ θ₁ xPerp
  have hx : xPerp = (r * (1 - A.pinv * A))ᴴ *ᵥ fun _ ↦ (1 : 𝕜) :=
    (conjTranspose_mul_one_sub_pinv_mul_mulVec A r _).symm
  rw [hx]; exact norm_sq_pinv_fromRows_mulVec_of_ne_zero A hc y y₀

end RCLikeNorm

section RealReplicateRow

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

private lemma replicateRow_mul_one_sub_conjTranspose_mulVec (A : Matrix m n ℝ) (a : n → ℝ) :
    (replicateRow Unit a * (1 - A.pinv * A))ᴴ *ᵥ (fun _ ↦ (1 : ℝ)) =
      (1 - A.pinv * A) *ᵥ a := by
  rw [conjTranspose_mul_one_sub_pinv_mul_mulVec]; congr 1; ext j; simp [mulVec, dotProduct]

private lemma replicateRow_mul_one_sub_ne_zero_iff (A : Matrix m n ℝ) (a : n → ℝ) :
    replicateRow Unit a * (1 - A.pinv * A) ≠ 0 ↔ (1 - A.pinv * A) *ᵥ a ≠ 0 := by
  have hH := replicateRow_mul_one_sub_conjTranspose_mulVec A a
  constructor <;> intro h h0
  · apply h; ext i j; cases i
    simpa [mulVec, dotProduct, conjTranspose_apply] using congrFun (hH.trans h0) j
  · apply h; rw [← hH, h0, conjTranspose_zero, zero_mulVec]

/-- **Real Kaczmarz / Greville vector recursion** for appending a single row vector `a : n → ℝ`
(`replicateRow Unit a`) with nonzero orthogonal projection `xPerp = (1 - A.pinv * A) *ᵥ a`. -/
theorem pinv_fromRows_replicateRow_mulVec_of_ne_zero (A : Matrix m n ℝ) {a : n → ℝ}
    (hc : (1 - A.pinv * A) *ᵥ a ≠ 0) (y : m → ℝ) (y₀ : ℝ) :
    let θ₀ := A.pinv *ᵥ y
    let xPerp := (1 - A.pinv * A) *ᵥ a
    (fromRows A (replicateRow Unit a)).pinv *ᵥ Sum.elim y (fun _ ↦ y₀) =
      θ₀ + ((y₀ - a ⬝ᵥ θ₀) / ‖WithLp.toLp 2 xPerp‖ ^ 2) • xPerp := by
  intro θ₀ xPerp
  have hc' : replicateRow Unit a * (1 - A.pinv * A) ≠ 0 :=
    (replicateRow_mul_one_sub_ne_zero_iff A a).mpr hc
  let c := replicateRow Unit a * (1 - A.pinv * A)
  obtain ⟨hne, _, hpinv⟩ := pinv_unit_row_of_ne_zero hc'
  have hx : xPerp = cᴴ *ᵥ fun _ ↦ (1 : ℝ) :=
    (replicateRow_mul_one_sub_conjTranspose_mulVec A a).symm
  have hcc : (c * cᴴ) () () = ‖WithLp.toLp 2 xPerp‖ ^ 2 := by
    rw [hx]; simpa [RCLike.ofReal_real_eq_id] using unit_mul_conjTranspose_self_eq_norm_sq c
  have hinv : (c * cᴴ)⁻¹ = Matrix.of fun _ _ ↦ (‖WithLp.toLp 2 xPerp‖ ^ 2)⁻¹ := by
    rw [unit_matrix_inv_eq hne, hcc]
  rw [pinv_fromRows_mulVec_elim_of_ne_zero A hc' y (fun _ ↦ y₀)]
  congr 1; ext j
  have hcj : star (c () j) = xPerp j := by
    simpa [mulVec, dotProduct, conjTranspose_apply] using (congrFun hx j).symm
  have hrθ : (replicateRow Unit a *ᵥ θ₀) () = a ⬝ᵥ θ₀ := by simp [mulVec, dotProduct]
  rw [Pi.smul_apply, smul_eq_mul, hpinv, ← mulVec_mulVec, hinv]
  simp only [mulVec, dotProduct, conjTranspose_apply, Matrix.of_apply, Fintype.univ_punit,
    Finset.sum_singleton, Pi.sub_apply]
  change star (c () j) * ((‖WithLp.toLp 2 xPerp‖ ^ 2)⁻¹ * (y₀ - (replicateRow Unit a *ᵥ θ₀) ())) =
    (y₀ - a ⬝ᵥ θ₀) / ‖WithLp.toLp 2 xPerp‖ ^ 2 * xPerp j
  rw [hcj, hrθ]; ring

/-- **Real Pythagorean norm identity for `replicateRow Unit a`**:
`‖(fromRows A (replicateRow Unit a)).pinv *ᵥ Sum.elim y (fun _ ↦ y₀)‖² =`
`‖A.pinv *ᵥ y‖² + (y₀ - a ⬝ᵥ (A.pinv *ᵥ y)) ^ 2 / ‖(1 - A.pinv * A) *ᵥ a‖²`. -/
theorem norm_sq_pinv_fromRows_replicateRow_mulVec_of_ne_zero (A : Matrix m n ℝ) {a : n → ℝ}
    (hc : (1 - A.pinv * A) *ᵥ a ≠ 0) (y : m → ℝ) (y₀ : ℝ) :
    let θ₀ := A.pinv *ᵥ y
    let θ₁ := (fromRows A (replicateRow Unit a)).pinv *ᵥ Sum.elim y (fun _ ↦ y₀)
    let xPerp := (1 - A.pinv * A) *ᵥ a
    ‖WithLp.toLp 2 θ₁‖ ^ 2 =
      ‖WithLp.toLp 2 θ₀‖ ^ 2 + (y₀ - a ⬝ᵥ θ₀) ^ 2 / ‖WithLp.toLp 2 xPerp‖ ^ 2 := by
  intro θ₀ θ₁ xPerp
  have hc' : replicateRow Unit a * (1 - A.pinv * A) ≠ 0 :=
    (replicateRow_mul_one_sub_ne_zero_iff A a).mpr hc
  have hnorm := norm_sq_pinv_fromRows_mulVec_of_ne_zero' A hc' y (fun _ ↦ y₀)
  have hx : (1 - A.pinv * A) *ᵥ ((replicateRow Unit a)ᴴ *ᵥ fun _ ↦ (1 : ℝ)) = xPerp := by
    congr 1; ext j; simp [mulVec, dotProduct]
  have hdiff : ‖y₀ - replicateRow Unit a () ⬝ᵥ θ₀‖ ^ 2 = (y₀ - a ⬝ᵥ θ₀) ^ 2 := by
    have hdot : replicateRow Unit a () ⬝ᵥ θ₀ = a ⬝ᵥ θ₀ := rfl
    rw [hdot, Real.norm_eq_abs, sq_abs]
  change ‖WithLp.toLp 2 θ₁‖ ^ 2 =
    ‖WithLp.toLp 2 θ₀‖ ^ 2 + ‖y₀ - replicateRow Unit a () ⬝ᵥ θ₀‖ ^ 2 /
      ‖WithLp.toLp 2 ((1 - A.pinv * A) *ᵥ ((replicateRow Unit a)ᴴ *ᵥ fun _ ↦ (1 : ℝ)))‖ ^ 2
    at hnorm
  rw [hx, hdiff] at hnorm; exact hnorm

end RealReplicateRow

/-! ### 6. Concrete non-vacuity and separation witnesses -/

section Witnesses

private lemma fin_one_two_proj_pinv :
    (Matrix.of ![![(1 : ℝ), 0]]).pinv = Matrix.of ![![1], ![0]] := by
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i; fin_cases j <;> simp [Matrix.mul_apply, Fin.isValue]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue]
  · refine IsHermitian.ext fun i j ↦ ?_; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
  · refine IsHermitian.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.isValue]

/-- **Concrete `1 × 2` real Greville witness (`c ≠ 0` case)**: for `A = ![![1, 0]]`,
`r = replicateRow Unit ![0, 1]`, `y = ![3]`, and `y₀ = 4`, `c ≠ 0`,
`(fromRows A r).pinv = fromCols ![![1], ![0]] (replicateCol Unit ![0, 1])`, its Gram matrix is
`1`, and `‖θ₁‖² = 25 = 9 + 16 / 1`. -/
theorem greville_ne_zero_fin_one_two_witness :
    let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
    let r : Matrix Unit (Fin 2) ℝ := replicateRow Unit ![0, 1]
    let y : Fin 1 → ℝ := ![3]
    let y₀ : Unit → ℝ := fun _ ↦ 4
    let θ₀ := A.pinv *ᵥ y
    let θ₁ := (fromRows A r).pinv *ᵥ Sum.elim y y₀
    r * (1 - A.pinv * A) ≠ 0 ∧
      (fromRows A r).pinv =
        fromCols (Matrix.of ![![(1 : ℝ)], ![0]]) (replicateCol Unit ![0, (1 : ℝ)]) ∧
      (fromRows A r).pinv * (fromRows A r).pinvᴴ = 1 ∧
      θ₀ = ![3, 0] ∧ θ₁ = ![3, 4] ∧
      ‖WithLp.toLp 2 θ₁‖ ^ 2 = (25 : ℝ) ∧ ‖WithLp.toLp 2 θ₀‖ ^ 2 = (9 : ℝ) := by
  intro A r y y₀ θ₀ θ₁
  have hAp : A.pinv = Matrix.of ![![(1 : ℝ)], ![0]] := fin_one_two_proj_pinv
  have hc_eq : r * (1 - A.pinv * A) = r := by
    rw [hAp]; ext i j; cases i; fin_cases j <;>
      simp [A, r, Matrix.mul_apply, Matrix.sub_apply, Fin.sum_univ_two, Fin.isValue]
  have hc_ne : r * (1 - A.pinv * A) ≠ 0 := by
    rw [hc_eq]; intro h0; have h01 := congrFun₂ h0 () 1; simp [r] at h01
  have hcp : (r * (1 - A.pinv * A)).pinv = replicateCol Unit ![0, (1 : ℝ)] := by
    rw [hc_eq]; refine pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
    · ext i j; cases i; fin_cases j <;> simp [r, Matrix.mul_apply, Fin.isValue]
    · ext i j; fin_cases i <;> cases j <;>
        simp [r, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue]
    · refine IsHermitian.ext fun i j ↦ ?_; cases i; cases j; simp [r, Matrix.mul_apply]
    · refine IsHermitian.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp [r, Matrix.mul_apply, Fin.isValue]
  have hrAp : r * A.pinv = 0 := by
    rw [hAp]; ext i j; cases i; fin_cases j; simp [r, Matrix.mul_apply, Fin.sum_univ_two]
  have hMpinv : (fromRows A r).pinv =
      fromCols (Matrix.of ![![(1 : ℝ)], ![0]]) (replicateCol Unit ![0, (1 : ℝ)]) := by
    rw [pinv_fromRows_unit_of_ne_zero A hc_ne, hcp, Matrix.mul_assoc, hrAp, Matrix.mul_zero,
      sub_zero, hAp]
  have hGram : (fromRows A r).pinv * (fromRows A r).pinvᴴ = 1 := by
    rw [hMpinv, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.vecHead, Function.swap, Matrix.mul_apply, Fin.isValue]
  have hθ₀ : θ₀ = ![3, 0] := by
    simp only [θ₀, hAp]; ext i; fin_cases i <;> simp [y, Matrix.mulVec, dotProduct]
  have hθ₁ : θ₁ = ![3, 4] := by
    simp only [θ₁, hMpinv]; ext i; fin_cases i <;> simp [y, y₀, Matrix.mulVec, dotProduct]
  have hnorm1 : ‖WithLp.toLp 2 θ₁‖ ^ 2 = (25 : ℝ) := by
    rw [hθ₁, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num
  have hnorm0 : ‖WithLp.toLp 2 θ₀‖ ^ 2 = (9 : ℝ) := by
    rw [hθ₀, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num
  exact ⟨hc_ne, hMpinv, hGram, hθ₀, hθ₁, hnorm1, hnorm0⟩

/-- **Concrete `1 × 2` real Greville witness (`c = 0` case)**: for `A = ![![1, 0]]`,
`r = replicateRow Unit ![1, 0]`, `y = ![2]`, and `y₀ = 4`, `c = 0`, `(fromRows A r).pinv`
averages the two columns to `[1/2, 0]`, its Gram matrix is `diag(1/2, 0)`, and
`θ₁ = ![3, 0]`. -/
theorem greville_eq_zero_fin_one_two_witness :
    let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
    let r : Matrix Unit (Fin 2) ℝ := replicateRow Unit ![1, 0]
    let y : Fin 1 → ℝ := ![2]
    let y₀ : Unit → ℝ := fun _ ↦ 4
    let θ₀ := A.pinv *ᵥ y
    let θ₁ := (fromRows A r).pinv *ᵥ Sum.elim y y₀
    r * (1 - A.pinv * A) = 0 ∧
      (fromRows A r).pinv =
        fromCols (Matrix.of ![![(1 / 2 : ℝ)], ![0]]) (replicateCol Unit ![(1 / 2 : ℝ), 0]) ∧
      (fromRows A r).pinv * (fromRows A r).pinvᴴ =
        Matrix.of ![![(1 / 2 : ℝ), 0], ![0, 0]] ∧
      θ₀ = ![2, 0] ∧ θ₁ = ![3, 0] ∧ ‖WithLp.toLp 2 θ₁‖ ^ 2 = (9 : ℝ) := by
  intro A r y y₀ θ₀ θ₁
  have hAp : A.pinv = Matrix.of ![![(1 : ℝ)], ![0]] := fin_one_two_proj_pinv
  have hc0 : r * (1 - A.pinv * A) = 0 := by
    rw [hAp]; ext i j; cases i; fin_cases j <;>
      simp [A, r, Matrix.mul_apply, Matrix.sub_apply, Fin.sum_univ_two, Fin.isValue]
  have hdinv : ((1 : Matrix Unit Unit ℝ) + (r * A.pinv) * (r * A.pinv)ᴴ)⁻¹ =
      Matrix.of fun _ _ ↦ (1 / 2 : ℝ) := by
    refine inv_eq_right_inv ?_; rw [hAp]; ext i j; cases i; cases j
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply_eq,
      Matrix.conjTranspose_apply, Fintype.univ_punit, Finset.sum_singleton]
    norm_num [A, r]
  have hrAp : r * A.pinv = Matrix.of fun _ _ ↦ (1 : ℝ) := by
    rw [hAp]; ext i j; cases i; fin_cases j; simp [r, Matrix.mul_apply, Fin.sum_univ_two]
  have hb_eq : A.pinv * (r * A.pinv)ᴴ *
      ((1 : Matrix Unit Unit ℝ) + (r * A.pinv) * (r * A.pinv)ᴴ)⁻¹ =
      replicateCol Unit ![(1 / 2 : ℝ), 0] := by
    rw [hdinv, hrAp, hAp]; ext i j; fin_cases i <;> cases j <;>
      simp [Matrix.mul_apply, Fin.isValue]
  have hMpinv : (fromRows A r).pinv =
      fromCols (Matrix.of ![![(1 / 2 : ℝ)], ![0]]) (replicateCol Unit ![(1 / 2 : ℝ), 0]) := by
    rw [pinv_fromRows_unit_of_eq_zero A hc0, hb_eq]
    congr 1; rw [Matrix.mul_assoc, hrAp, hAp]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.isValue]; norm_num
  have hGram : (fromRows A r).pinv * (fromRows A r).pinvᴴ =
      Matrix.of ![![(1 / 2 : ℝ), 0], ![0, 0]] := by
    rw [hMpinv, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.vecHead, Function.swap, Matrix.mul_apply, Fin.isValue]; norm_num
  have hθ₀ : θ₀ = ![2, 0] := by
    simp only [θ₀, hAp]; ext i; fin_cases i <;> simp [y, Matrix.mulVec, dotProduct]
  have hθ₁ : θ₁ = ![3, 0] := by
    simp only [θ₁, hMpinv]; ext i; fin_cases i <;>
      simp [y, y₀, Matrix.mulVec, dotProduct]; norm_num
  have hnorm1 : ‖WithLp.toLp 2 θ₁‖ ^ 2 = (9 : ℝ) := by
    rw [hθ₁, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num
  exact ⟨hc0, hMpinv, hGram, hθ₀, hθ₁, hnorm1⟩

/-- **Concrete `2 × 1` column-addition Greville witness**: for `A = ![![1], ![0]]` and
`v = replicateCol Unit ![0, 1]`, the column residual `(1 - A * A.pinv) * v` is nonzero and
`(fromCols A v).pinv` equals `fromRows ![![1, 0]] (replicateRow Unit ![0, 1])`. -/
theorem greville_fromCols_fin_two_one_witness :
    let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let v : Matrix (Fin 2) Unit ℝ := replicateCol Unit ![0, 1]
    (1 - A * A.pinv) * v ≠ 0 ∧
      (fromCols A v).pinv =
        fromRows (Matrix.of ![![(1 : ℝ), 0]]) (replicateRow Unit ![0, (1 : ℝ)]) := by
  intro A v
  have hAp : A.pinv = Matrix.of ![![(1 : ℝ), 0]] := by
    have h := congrArg conjTranspose fin_one_two_proj_pinv
    rw [← pinv_conjTranspose] at h
    convert h using 2 <;> · ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hc_eq : (1 - A * A.pinv) * v = v := by
    rw [hAp]; ext i j; fin_cases i <;> cases j <;>
      simp [A, v, Matrix.mul_apply, Matrix.sub_apply, Fin.isValue]
  have hc_ne : (1 - A * A.pinv) * v ≠ 0 := by
    rw [hc_eq]; intro h0; have h10 := congrFun₂ h0 1 (); simp [v] at h10
  have hcp : ((1 - A * A.pinv) * v).pinv = replicateRow Unit ![0, (1 : ℝ)] := by
    rw [hc_eq]; refine pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> cases j <;>
        simp [v, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue]
    · ext i j; cases i; fin_cases j <;> simp [v, Matrix.mul_apply, Fin.isValue]
    · refine IsHermitian.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp [v, Matrix.mul_apply, Fin.isValue]
    · refine IsHermitian.ext fun i j ↦ ?_; cases i; cases j
      simp [v, Matrix.mul_apply, Fin.sum_univ_two]
  have hApv : A.pinv * v = 0 := by
    rw [hAp]; ext i j; fin_cases i; cases j; simp [v, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨hc_ne, ?_⟩
  rw [pinv_fromCols_unit_of_ne_zero A hc_ne, hcp, hApv, Matrix.zero_mul, sub_zero, hAp]

end Witnesses

end Matrix
