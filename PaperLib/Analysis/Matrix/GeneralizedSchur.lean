/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.IsDiag

import PaperLib.Analysis.Matrix.SchurTriangular
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.QR

/-!
# Complex Generalized Schur (QZ) Decomposition and Chordal Metric

This module develops the projective chordal metric on `ℂ² \ {0}`, generalized
eigenvalues and regularity of complex matrix pencils `(A, B)`, the Moler–Stewart complex
generalized Schur (QZ) decomposition for regular pencils, spectral factorization along the
resulting upper-triangular diagonal pairs, and concrete `Fin 2` non-vacuity witnesses.

## Main declarations

- **Projective chordal metric**: `Matrix.chordalDist`, `Matrix.chordalDist_def`,
  `Matrix.chordalDist_nonneg`, `Matrix.chordalDist_comm`, `Matrix.chordalDist_self`,
  `Matrix.chordalDist_zero_left`, `Matrix.chordalDist_zero_right`,
  `Matrix.chordalDist_le_one`, `Matrix.chordalDist_smul_left`, `Matrix.chordalDist_smul_right`,
  `Matrix.chordalDist_eq_zero_iff`, `Matrix.frobenius_norm_proj_sub_eq`, and
  `Matrix.chordalDist_triangle`.
- **Generalized eigenvalues and pencil regularity**: `Matrix.IsGenEigenvalue`,
  `Matrix.isGenEigenvalue_def`, `Matrix.isGenEigenvalue_iff`,
  `Matrix.not_isGenEigenvalue_zero_zero`,
  `Matrix.isGenEigenvalue_smul`, `Matrix.isGenEigenvalue_iff_det_eq_zero`,
  `Matrix.isGenEigenvalue_equiv`, `Matrix.isGenEigenvalue_unitary_pair`, `Matrix.IsRegularPencil`,
  `Matrix.isRegularPencil_def`, `Matrix.isRegularPencil_iff`,
  `Matrix.isRegularPencil_iff_exists_isUnit`, `Matrix.isRegularPencil_of_isUnit_left`,
  `Matrix.isRegularPencil_of_isUnit_right`, `Matrix.isRegularPencil_equiv`, and
  `Matrix.isRegularPencil_unitary_pair`.
- **Complex QZ decomposition and spectral factorization**:
  `Matrix.exists_unitary_pair_isUpperTriangular`,
  `Matrix.det_smul_sub_smul_eq_of_unitary_pair_isUpperTriangular`,
  `Matrix.exists_det_smul_sub_smul_eq_of_unitary_pair_isUpperTriangular`,
  `Matrix.diag_pair_ne_zero_of_unitary_pair_isUpperTriangular`,
  `Matrix.isGenEigenvalue_diag_of_unitary_pair_isUpperTriangular`, and
  `Matrix.isGenEigenvalue_iff_of_unitary_pair_isUpperTriangular`.
- **Concrete `Fin 2` witnesses**: `Matrix.chordalDist_one_zero_zero_one`,
  `Matrix.chordalDist_one_zero_one_one`, `Matrix.chordalDist_one_one_two_two`,
  `Matrix.isRegularPencil_swap_single_fin_two`, `Matrix.not_isDiag_equiv_swap_single_fin_two`, and
  `Matrix.qz_witness_swap_single_fin_two`.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Frobenius

namespace Matrix

/-! ### Projective Chordal Metric on `ℂ × ℂ` -/

section ChordalMetric

/-- The projective chordal distance between homogeneous coordinate pairs `z₁, z₂ : ℂ × ℂ`,
defined as `‖z₁.1 * z₂.2 - z₂.1 * z₁.2‖ / (√(‖z₁.1‖² + ‖z₁.2‖²) * √(‖z₂.1‖² + ‖z₂.2‖²))`
(defaulting to `0` if either pair vanishes). -/
def chordalDist (z₁ z₂ : ℂ × ℂ) : ℝ :=
  ‖z₁.1 * z₂.2 - z₂.1 * z₁.2‖ /
    (Real.sqrt (‖z₁.1‖ ^ 2 + ‖z₁.2‖ ^ 2) * Real.sqrt (‖z₂.1‖ ^ 2 + ‖z₂.2‖ ^ 2))

/-- Definitional expansion of `Matrix.chordalDist`. -/
lemma chordalDist_def (z₁ z₂ : ℂ × ℂ) :
    chordalDist z₁ z₂ =
      ‖z₁.1 * z₂.2 - z₂.1 * z₁.2‖ /
        (Real.sqrt (‖z₁.1‖ ^ 2 + ‖z₁.2‖ ^ 2) * Real.sqrt (‖z₂.1‖ ^ 2 + ‖z₂.2‖ ^ 2)) :=
  rfl

/-- The chordal distance is always nonnegative. -/
theorem chordalDist_nonneg (z₁ z₂ : ℂ × ℂ) : 0 ≤ chordalDist z₁ z₂ :=
  div_nonneg (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- The chordal distance is symmetric in its two arguments. -/
theorem chordalDist_comm (z₁ z₂ : ℂ × ℂ) : chordalDist z₁ z₂ = chordalDist z₂ z₁ := by
  simp only [chordalDist, norm_sub_rev, mul_comm]

/-- Every pair has chordal distance `0` to itself. -/
@[simp, grind =]
theorem chordalDist_self (z : ℂ × ℂ) : chordalDist z z = 0 := by
  simp [chordalDist]

/-- The zero pair has chordal distance `0` to any pair on the left. -/
@[simp, grind =]
theorem chordalDist_zero_left (z : ℂ × ℂ) : chordalDist 0 z = 0 := by
  simp [chordalDist]

/-- The zero pair has chordal distance `0` to any pair on the right. -/
@[simp, grind =]
theorem chordalDist_zero_right (z : ℂ × ℂ) : chordalDist z 0 = 0 := by
  simp [chordalDist]

private lemma lagrange_identity_complex (z₁ z₂ : ℂ × ℂ) :
    ‖z₁.1 * z₂.2 - z₂.1 * z₁.2‖ ^ 2 + ‖star z₁.1 * z₂.1 + star z₁.2 * z₂.2‖ ^ 2 =
      (‖z₁.1‖ ^ 2 + ‖z₁.2‖ ^ 2) * (‖z₂.1‖ ^ 2 + ‖z₂.2‖ ^ 2) := by
  have hsq : ∀ w : ℂ, (‖w‖ : ℂ) ^ 2 = w * star w := fun w ↦ by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, RCLike.star_def, Complex.mul_conj]
  apply Complex.ofReal_injective
  push_cast
  simp only [hsq, star_sub, star_add, star_mul, star_star]
  ring

private lemma pair_normSq_pos {z : ℂ × ℂ} (hz : z ≠ 0) : 0 < ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := by
  by_contra hle
  push Not at hle
  have h1 : ‖z.1‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖]
  have h2 : ‖z.2‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖]
  exact hz (Prod.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp h1))
    (norm_eq_zero.mp (sq_eq_zero_iff.mp h2)))

/-- The chordal distance is bounded above by `1`. -/
theorem chordalDist_le_one (z₁ z₂ : ℂ × ℂ) : chordalDist z₁ z₂ ≤ 1 := by
  rw [chordalDist]
  refine div_le_one_of_le₀ ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  have hid := lagrange_identity_complex z₁ z₂
  linarith [sq_nonneg ‖star z₁.1 * z₂.1 + star z₁.2 * z₂.2‖]

/-- Scaling the left argument by a nonzero complex scalar leaves `chordalDist` invariant. -/
theorem chordalDist_smul_left {c : ℂ} (hc : c ≠ 0) (z₁ z₂ : ℂ × ℂ) :
    chordalDist (c • z₁) z₂ = chordalDist z₁ z₂ := by
  have hnum : ‖(c • z₁).1 * z₂.2 - z₂.1 * (c • z₁).2‖ =
      ‖c‖ * ‖z₁.1 * z₂.2 - z₂.1 * z₁.2‖ := by
    rw [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul,
      show (c * z₁.1) * z₂.2 - z₂.1 * (c * z₁.2) = c * (z₁.1 * z₂.2 - z₂.1 * z₁.2) by ring,
      norm_mul]
  have hden : Real.sqrt (‖(c • z₁).1‖ ^ 2 + ‖(c • z₁).2‖ ^ 2) =
      ‖c‖ * Real.sqrt (‖z₁.1‖ ^ 2 + ‖z₁.2‖ ^ 2) := by
    rw [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul, norm_mul, norm_mul, mul_pow,
      mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  rw [chordalDist, hnum, hden, mul_assoc, mul_div_mul_left _ _ (norm_ne_zero_iff.mpr hc),
    chordalDist]

/-- Scaling the right argument by a nonzero complex scalar leaves `chordalDist` invariant. -/
theorem chordalDist_smul_right {c : ℂ} (hc : c ≠ 0) (z₁ z₂ : ℂ × ℂ) :
    chordalDist z₁ (c • z₂) = chordalDist z₁ z₂ := by
  rw [chordalDist_comm, chordalDist_smul_left hc, chordalDist_comm]

/-- For nonzero pairs `z₁, z₂ : ℂ × ℂ`, the chordal distance vanishes if and only if `z₁` and `z₂`
are collinear (`z₁.1 * z₂.2 = z₂.1 * z₁.2`). -/
theorem chordalDist_eq_zero_iff {z₁ z₂ : ℂ × ℂ} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) :
    chordalDist z₁ z₂ = 0 ↔ z₁.1 * z₂.2 = z₂.1 * z₁.2 := by
  have hden : Real.sqrt (‖z₁.1‖ ^ 2 + ‖z₁.2‖ ^ 2) * Real.sqrt (‖z₂.1‖ ^ 2 + ‖z₂.2‖ ^ 2) ≠ 0 :=
    mul_ne_zero (Real.sqrt_pos.mpr (pair_normSq_pos hz₁)).ne'
      (Real.sqrt_pos.mpr (pair_normSq_pos hz₂)).ne'
  rw [chordalDist, div_eq_zero_iff, or_iff_left hden, norm_eq_zero, sub_eq_zero]

/-- **Rank-one projector Frobenius identity**: for unit column vectors `u₁, u₂ : Matrix (Fin 2)
(Fin 1) ℂ` (`u₁ᴴ * u₁ = 1` and `u₂ᴴ * u₂ = 1`), the Frobenius distance between the rank-one
orthogonal projectors `u₁ * u₁ᴴ` and `u₂ * u₂ᴴ` equals `√2` times the chordal distance between
their coordinate pairs. -/
theorem frobenius_norm_proj_sub_eq {u₁ u₂ : Matrix (Fin 2) (Fin 1) ℂ}
    (hu₁ : u₁ᴴ * u₁ = 1) (hu₂ : u₂ᴴ * u₂ = 1) :
    ‖u₁ * u₁ᴴ - u₂ * u₂ᴴ‖ = Real.sqrt 2 * chordalDist (u₁ 0 0, u₁ 1 0) (u₂ 0 0, u₂ 1 0) := by
  have hunorm : ∀ u : Matrix (Fin 2) (Fin 1) ℂ, uᴴ * u = 1 →
      ‖u 0 0‖ ^ 2 + ‖u 1 0‖ ^ 2 = 1 := fun u hu ↦ by
    have h00 := congrFun (congrFun hu 0) 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at h00
    simp only [conjTranspose_apply, RCLike.star_def, Complex.conj_mul'] at h00
    exact Complex.ofReal_injective (by push_cast; exact h00)
  have h1 := hunorm u₁ hu₁
  have h2 := hunorm u₂ hu₂
  have hcd : chordalDist (u₁ 0 0, u₁ 1 0) (u₂ 0 0, u₂ 1 0) =
      ‖u₁ 0 0 * u₂ 1 0 - u₂ 0 0 * u₁ 1 0‖ := by
    simp [chordalDist, h1, h2]
  rw [hcd]
  let P₁ : Matrix (Fin 2) (Fin 2) ℂ := u₁ * u₁ᴴ
  let P₂ : Matrix (Fin 2) (Fin 2) ℂ := u₂ * u₂ᴴ
  let s : ℂ := star (u₁ 0 0) * u₂ 0 0 + star (u₁ 1 0) * u₂ 1 0
  have hP₁H : P₁ᴴ = P₁ := by simp [P₁, conjTranspose_mul]
  have hP₂H : P₂ᴴ = P₂ := by simp [P₂, conjTranspose_mul]
  have hP₁P₁ : P₁ * P₁ = P₁ := by
    simp only [P₁, Matrix.mul_assoc]; rw [← Matrix.mul_assoc u₁ᴴ u₁, hu₁, Matrix.one_mul]
  have hP₂P₂ : P₂ * P₂ = P₂ := by
    simp only [P₂, Matrix.mul_assoc]; rw [← Matrix.mul_assoc u₂ᴴ u₂, hu₂, Matrix.one_mul]
  have htr1 : P₁.trace = 1 := by
    rw [show P₁ = u₁ * u₁ᴴ from rfl, trace_mul_comm, hu₁]; simp
  have htr2 : P₂.trace = 1 := by
    rw [show P₂ = u₂ * u₂ᴴ from rfl, trace_mul_comm, hu₂]; simp
  have htr12 : (P₁ * P₂).trace = ((‖s‖ ^ 2 : ℝ) : ℂ) := by
    rw [show P₁ * P₂ = u₁ * (u₁ᴴ * u₂ * u₂ᴴ) by simp only [P₁, P₂, Matrix.mul_assoc],
      trace_mul_comm, Matrix.mul_assoc (u₁ᴴ * u₂), trace, Fin.sum_univ_one, diag_apply]
    have h12 : (u₁ᴴ * u₂) 0 0 = s := by
      simp [s, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, RCLike.star_def]
    have h21 : (u₂ᴴ * u₁) 0 0 = star s := by
      simp [s, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, RCLike.star_def, mul_comm]
    rw [Matrix.mul_apply, Fin.sum_univ_one, h12, h21, RCLike.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  have htr21 : (P₂ * P₁).trace = ((‖s‖ ^ 2 : ℝ) : ℂ) := by
    rw [trace_mul_comm, htr12]
  have hnorm_sq : ((‖P₁ - P₂‖ ^ 2 : ℝ) : ℂ) = ((2 * (1 - ‖s‖ ^ 2) : ℝ) : ℂ) := by
    have htr_norm : ((‖P₁ - P₂‖ ^ 2 : ℝ) : ℂ) = ((P₁ - P₂)ᴴ * (P₁ - P₂)).trace := by
      rw [← frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K]
      push_cast; rfl
    rw [htr_norm, conjTranspose_sub, hP₁H, hP₂H, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      hP₁P₁, hP₂P₂, trace_sub, trace_sub, trace_sub, htr1, htr2, htr12, htr21]
    push_cast; ring
  have hlag := lagrange_identity_complex (u₁ 0 0, u₁ 1 0) (u₂ 0 0, u₂ 1 0)
  rw [h1, h2, mul_one] at hlag
  have hnorm_sq_r : ‖P₁ - P₂‖ ^ 2 = 2 * ‖u₁ 0 0 * u₂ 1 0 - u₂ 0 0 * u₁ 1 0‖ ^ 2 := by
    have hr := Complex.ofReal_injective hnorm_sq; linarith
  rw [← Real.sqrt_sq (norm_nonneg (P₁ - P₂)), hnorm_sq_r,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (norm_nonneg _)]

private def unitPairCol (z : ℂ × ℂ) : Matrix (Fin 2) (Fin 1) ℂ :=
  Matrix.of fun i _ ↦ (((Real.sqrt (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2))⁻¹ : ℝ) : ℂ) *
    if i = 0 then z.1 else z.2

private lemma unitPairCol_conjTranspose_mul {z : ℂ × ℂ} (hz : z ≠ 0) :
    (unitPairCol z)ᴴ * unitPairCol z = 1 := by
  let r := Real.sqrt (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (pair_normSq_pos hz)
  have hr_sq : r ^ 2 = ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := Real.sq_sqrt (pair_normSq_pos hz).le
  ext i j
  have hi : i = 0 := Fin.eq_zero i
  have hj : j = 0 := Fin.eq_zero j
  subst hi hj
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq]
  have h0 : unitPairCol z 0 0 = (((r⁻¹ : ℝ) : ℂ) * z.1) := rfl
  have h1 : unitPairCol z 1 0 = (((r⁻¹ : ℝ) : ℂ) * z.2) := rfl
  rw [conjTranspose_apply, conjTranspose_apply, h0, h1]
  simp only [RCLike.star_def, map_mul, Complex.conj_ofReal]
  have hnorm : ∀ w : ℂ, (starRingEnd ℂ) w * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := fun w ↦ by
    rw [Complex.conj_mul', ← Complex.ofReal_pow]
  have hsum : ((r⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) z.1 * (((r⁻¹ : ℝ) : ℂ) * z.1) +
      ((r⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) z.2 * (((r⁻¹ : ℝ) : ℂ) * z.2) =
      (((r⁻¹ ^ 2 * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) : ℝ) : ℂ)) := by
    calc ((r⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) z.1 * (((r⁻¹ : ℝ) : ℂ) * z.1) +
          ((r⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) z.2 * (((r⁻¹ : ℝ) : ℂ) * z.2)
        = (((r⁻¹ : ℝ) : ℂ) ^ 2) * ((starRingEnd ℂ) z.1 * z.1 + (starRingEnd ℂ) z.2 * z.2) := by
          ring
      _ = (((r⁻¹ ^ 2 * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) : ℝ) : ℂ)) := by
          rw [hnorm, hnorm]; push_cast; ring
  rw [hsum, ← Complex.ofReal_one, Complex.ofReal_inj, ← hr_sq,
    inv_pow, inv_mul_cancel₀ (sq_pos_of_pos hr_pos).ne']

private lemma chordalDist_unitPairCol {z₁ z₂ : ℂ × ℂ} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) :
    chordalDist (unitPairCol z₁ 0 0, unitPairCol z₁ 1 0)
      (unitPairCol z₂ 0 0, unitPairCol z₂ 1 0) = chordalDist z₁ z₂ := by
  have hc : ∀ {z : ℂ × ℂ}, z ≠ 0 →
      (unitPairCol z 0 0, unitPairCol z 1 0) =
        (((Real.sqrt (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2))⁻¹ : ℝ) : ℂ) • z := fun {z} _ ↦ by
    ext <;> simp [unitPairCol, smul_eq_mul]
  have hne : ∀ {z : ℂ × ℂ}, z ≠ 0 →
      (((Real.sqrt (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2))⁻¹ : ℝ) : ℂ) ≠ 0 := fun {z} hz ↦
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr (pair_normSq_pos hz)).ne')
  rw [hc hz₁, hc hz₂, chordalDist_smul_left (hne hz₁), chordalDist_smul_right (hne hz₂)]

/-- **Triangle inequality for the projective chordal metric** on nonzero pairs `z₁, z₂, z₃ : ℂ × ℂ`,
established via the rank-one Frobenius projector embedding `z ↦ u uᴴ`. -/
theorem chordalDist_triangle {z₁ z₂ z₃ : ℂ × ℂ} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hz₃ : z₃ ≠ 0) :
    chordalDist z₁ z₃ ≤ chordalDist z₁ z₂ + chordalDist z₂ z₃ := by
  let u₁ := unitPairCol z₁
  let u₂ := unitPairCol z₂
  let u₃ := unitPairCol z₃
  have hP13 := frobenius_norm_proj_sub_eq
    (unitPairCol_conjTranspose_mul hz₁) (unitPairCol_conjTranspose_mul hz₃)
  have hP12 := frobenius_norm_proj_sub_eq
    (unitPairCol_conjTranspose_mul hz₁) (unitPairCol_conjTranspose_mul hz₂)
  have hP23 := frobenius_norm_proj_sub_eq
    (unitPairCol_conjTranspose_mul hz₂) (unitPairCol_conjTranspose_mul hz₃)
  rw [chordalDist_unitPairCol hz₁ hz₃] at hP13
  rw [chordalDist_unitPairCol hz₁ hz₂] at hP12
  rw [chordalDist_unitPairCol hz₂ hz₃] at hP23
  have htri : ‖u₁ * u₁ᴴ - u₃ * u₃ᴴ‖ ≤ ‖u₁ * u₁ᴴ - u₂ * u₂ᴴ‖ + ‖u₂ * u₂ᴴ - u₃ * u₃ᴴ‖ :=
    norm_sub_le_norm_sub_add_norm_sub (u₁ * u₁ᴴ) (u₂ * u₂ᴴ) (u₃ * u₃ᴴ)
  rw [hP13, hP12, hP23, ← mul_add] at htri
  exact le_of_mul_le_mul_left htri (Real.sqrt_pos.mpr (by norm_num))

end ChordalMetric

/-! ### Complex Generalized Eigenvalues and Regular Matrix Pencils -/

section GenEigenvalue

variable {m : Type*} [Fintype m]

/-- `IsGenEigenvalue A B α β` states that `(α, β) ≠ (0, 0)` is a homogeneous generalized
eigenvalue of the complex matrix pencil `(A, B)`, i.e., there exists `x ≠ 0` such that
`β • (A *ᵥ x) = α • (B *ᵥ x)`. -/
def IsGenEigenvalue (A B : Matrix m m ℂ) (α β : ℂ) : Prop :=
  (α, β) ≠ (0, 0) ∧ ∃ x : m → ℂ, x ≠ 0 ∧ β • (A *ᵥ x) = α • (B *ᵥ x)

/-- Definitional expansion of `Matrix.IsGenEigenvalue`. -/
lemma isGenEigenvalue_def (A B : Matrix m m ℂ) (α β : ℂ) :
    IsGenEigenvalue A B α β =
      ((α, β) ≠ (0, 0) ∧ ∃ x : m → ℂ, x ≠ 0 ∧ β • (A *ᵥ x) = α • (B *ᵥ x)) :=
  rfl

/-- Characterization of `Matrix.IsGenEigenvalue`. -/
@[simp, grind =]
theorem isGenEigenvalue_iff {A B : Matrix m m ℂ} {α β : ℂ} :
    IsGenEigenvalue A B α β ↔
      (α, β) ≠ (0, 0) ∧ ∃ x : m → ℂ, x ≠ 0 ∧ β • (A *ᵥ x) = α • (B *ᵥ x) :=
  Iff.rfl

/-- `(0, 0)` is never a generalized eigenvalue. -/
theorem not_isGenEigenvalue_zero_zero (A B : Matrix m m ℂ) : ¬IsGenEigenvalue A B 0 0 := by
  simp

/-- Scaling `(α, β)` by a nonzero complex scalar `c` preserves generalized eigenvalues. -/
theorem isGenEigenvalue_smul {A B : Matrix m m ℂ} {c α β : ℂ} (hc : c ≠ 0) :
    IsGenEigenvalue A B (c * α) (c * β) ↔ IsGenEigenvalue A B α β := by
  have hne : ((c * α, c * β) ≠ (0, 0)) ↔ ((α, β) ≠ (0, 0)) := by
    simp [Prod.ext_iff, hc]
  have hvec : ∀ x : m → ℂ,
      (c * β) • (A *ᵥ x) = (c * α) • (B *ᵥ x) ↔ β • (A *ᵥ x) = α • (B *ᵥ x) := fun x ↦ by
    rw [mul_smul, mul_smul, smul_right_inj hc]
  simp only [isGenEigenvalue_iff, hne, hvec]

end GenEigenvalue

section GenEigenvalueDet

variable {m : Type*} [Fintype m] [DecidableEq m]

private lemma isUnit_of_mem_unitaryGroup {U : Matrix m m ℂ} (hU : U ∈ unitaryGroup m ℂ) :
    IsUnit U :=
  (Unitary.toUnits ⟨U, hU⟩).isUnit

private lemma isUnit_conjTranspose_of_mem_unitaryGroup {U : Matrix m m ℂ}
    (hU : U ∈ unitaryGroup m ℂ) : IsUnit Uᴴ :=
  ⟨⟨Uᴴ, U, by simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU,
    by simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU⟩, rfl⟩

/-- **Determinant characterization of generalized eigenvalues**: `(α, β)` is a generalized
eigenvalue of `(A, B)` if and only if `(α, β) ≠ (0, 0)` and `(β • A - α • B).det = 0`. -/
theorem isGenEigenvalue_iff_det_eq_zero {A B : Matrix m m ℂ} {α β : ℂ} :
    IsGenEigenvalue A B α β ↔ (α, β) ≠ (0, 0) ∧ (β • A - α • B).det = 0 := by
  rw [isGenEigenvalue_iff, ← exists_mulVec_eq_zero_iff]
  refine and_congr_right fun _ ↦ exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
  rw [sub_mulVec, smul_mulVec, smul_mulVec, sub_eq_zero]

/-- Generalized eigenvalues are invariant under strict equivalence `(S * A * T, S * B * T)` for
invertible matrices `S, T`. -/
theorem isGenEigenvalue_equiv {A B S T : Matrix m m ℂ} (hS : IsUnit S) (hT : IsUnit T)
    {α β : ℂ} :
    IsGenEigenvalue (S * A * T) (S * B * T) α β ↔ IsGenEigenvalue A B α β := by
  rw [isGenEigenvalue_iff_det_eq_zero, isGenEigenvalue_iff_det_eq_zero]
  have hmul : β • (S * A * T) - α • (S * B * T) = S * (β • A - α • B) * T := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.smul_mul]
  have hSdet : S.det ≠ 0 := ((isUnit_iff_isUnit_det S).mp hS).ne_zero
  have hTdet : T.det ≠ 0 := ((isUnit_iff_isUnit_det T).mp hT).ne_zero
  simp [hmul, hSdet, hTdet]

/-- Generalized eigenvalues are invariant under unitary pairs `(Qᴴ * A * Z, Qᴴ * B * Z)`. -/
theorem isGenEigenvalue_unitary_pair {A B Q Z : Matrix m m ℂ} (hQ : Q ∈ unitaryGroup m ℂ)
    (hZ : Z ∈ unitaryGroup m ℂ) {α β : ℂ} :
    IsGenEigenvalue (Qᴴ * A * Z) (Qᴴ * B * Z) α β ↔ IsGenEigenvalue A B α β :=
  isGenEigenvalue_equiv (isUnit_conjTranspose_of_mem_unitaryGroup hQ)
    (isUnit_of_mem_unitaryGroup hZ)

end GenEigenvalueDet

section RegularPencil

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- `IsRegularPencil A B` asserts that the complex matrix pencil `(A, B)` is regular, i.e., there
exist `α, β : ℂ` with `(β • A - α • B).det ≠ 0`. -/
def IsRegularPencil (A B : Matrix m m ℂ) : Prop :=
  ∃ α β : ℂ, (β • A - α • B).det ≠ 0

/-- Definitional expansion of `Matrix.IsRegularPencil`. -/
lemma isRegularPencil_def (A B : Matrix m m ℂ) :
    IsRegularPencil A B = (∃ α β : ℂ, (β • A - α • B).det ≠ 0) :=
  rfl

/-- Characterization of `Matrix.IsRegularPencil`. -/
@[simp, grind =]
theorem isRegularPencil_iff {A B : Matrix m m ℂ} :
    IsRegularPencil A B ↔ ∃ α β : ℂ, (β • A - α • B).det ≠ 0 :=
  Iff.rfl

/-- A complex matrix pencil `(A, B)` is regular if and only if some linear combination
`β • A - α • B` is invertible (`IsUnit`). -/
theorem isRegularPencil_iff_exists_isUnit {A B : Matrix m m ℂ} :
    IsRegularPencil A B ↔ ∃ α β : ℂ, IsUnit (β • A - α • B) := by
  simp only [isRegularPencil_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- If `A` is invertible, then `(A, B)` is a regular matrix pencil. -/
theorem isRegularPencil_of_isUnit_left {A B : Matrix m m ℂ} (hA : IsUnit A) :
    IsRegularPencil A B :=
  isRegularPencil_iff_exists_isUnit.mpr ⟨0, 1, by simpa using hA⟩

/-- If `B` is invertible, then `(A, B)` is a regular matrix pencil. -/
theorem isRegularPencil_of_isUnit_right {A B : Matrix m m ℂ} (hB : IsUnit B) :
    IsRegularPencil A B :=
  isRegularPencil_iff_exists_isUnit.mpr ⟨1, 0, by simpa using hB.neg⟩

/-- Pencil regularity is invariant under strict equivalence `(S * A * T, S * B * T)` for
invertible matrices `S, T`. -/
theorem isRegularPencil_equiv {A B S T : Matrix m m ℂ} (hS : IsUnit S) (hT : IsUnit T) :
    IsRegularPencil (S * A * T) (S * B * T) ↔ IsRegularPencil A B := by
  have hmul : ∀ α β : ℂ, β • (S * A * T) - α • (S * B * T) = S * (β • A - α • B) * T :=
    fun α β ↦ by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.smul_mul]
  have hSdet : S.det ≠ 0 := ((isUnit_iff_isUnit_det S).mp hS).ne_zero
  have hTdet : T.det ≠ 0 := ((isUnit_iff_isUnit_det T).mp hT).ne_zero
  simp [hmul, det_mul, hSdet, hTdet]

/-- Pencil regularity is invariant under unitary pairs `(Qᴴ * A * Z, Qᴴ * B * Z)`. -/
theorem isRegularPencil_unitary_pair {A B Q Z : Matrix m m ℂ} (hQ : Q ∈ unitaryGroup m ℂ)
    (hZ : Z ∈ unitaryGroup m ℂ) :
    IsRegularPencil (Qᴴ * A * Z) (Qᴴ * B * Z) ↔ IsRegularPencil A B :=
  isRegularPencil_equiv (isUnit_conjTranspose_of_mem_unitaryGroup hQ)
    (isUnit_of_mem_unitaryGroup hZ)

end RegularPencil

/-! ### Complex QZ (Generalized Schur) Decomposition and Spectral Factorization -/

section QZDecomposition

variable {m : Type*} [Fintype m] [LinearOrder m]

omit [Fintype m] in
private lemma isUpperTriangular_smul {M : Matrix m m ℂ} (c : ℂ) (hM : M.IsUpperTriangular) :
    (c • M).IsUpperTriangular :=
  fun i j hij ↦ by change c * M i j = 0; rw [hM hij, mul_zero]

private lemma exists_unitary_pair_isUpperTriangular_of_isUnit_right {X N : Matrix m m ℂ}
    (hN : IsUnit N) :
    ∃ Q ∈ unitaryGroup m ℂ, ∃ Z ∈ unitaryGroup m ℂ,
      (Qᴴ * X * Z).IsUpperTriangular ∧ (Qᴴ * N * Z).IsUpperTriangular := by
  let Ninv : Matrix m m ℂ := (hN.unit⁻¹ : (Matrix m m ℂ)ˣ)
  have hN_mul_inv : N * Ninv = 1 := Units.mul_inv hN.unit
  obtain ⟨Z, hZ, hT₁⟩ := exists_mem_unitaryGroup_isUpperTriangular (Ninv * X)
  have hZ_unit : IsUnit Z := isUnit_of_mem_unitaryGroup hZ
  let g : GL m ℂ := (hN.mul hZ_unit).unit
  have hg_val : (g : Matrix m m ℂ) = N * Z := rfl
  obtain ⟨Q, R, hR_mem, hQR⟩ := GeneralLinearGroup.exists_mem_upperTriangularGroup_toUnits_mul_eq g
  have hQR_mat : (Q : Matrix m m ℂ) * (R : Matrix m m ℂ) = N * Z := by
    have h := congrArg (fun u : GL m ℂ ↦ (u : Matrix m m ℂ)) hQR
    simpa only [Units.val_mul, Unitary.val_toUnits_apply, hg_val] using h
  have hQ_mem : (Q : Matrix m m ℂ) ∈ unitaryGroup m ℂ := Q.2
  have hQ_left : (Q : Matrix m m ℂ)ᴴ * (Q : Matrix m m ℂ) = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hQ_mem
  have hZ_right : Z * Zᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hZ
  have hQNZ : (Q : Matrix m m ℂ)ᴴ * N * Z = (R : Matrix m m ℂ) := by
    calc (Q : Matrix m m ℂ)ᴴ * N * Z
        = (Q : Matrix m m ℂ)ᴴ * (N * Z) := Matrix.mul_assoc _ _ _
      _ = (Q : Matrix m m ℂ)ᴴ * ((Q : Matrix m m ℂ) * (R : Matrix m m ℂ)) := by rw [hQR_mat]
      _ = ((Q : Matrix m m ℂ)ᴴ * (Q : Matrix m m ℂ)) * (R : Matrix m m ℂ) := by
          rw [← Matrix.mul_assoc]
      _ = (R : Matrix m m ℂ) := by rw [hQ_left, Matrix.one_mul]
  have hQXZ : (Q : Matrix m m ℂ)ᴴ * X * Z =
      (R : Matrix m m ℂ) * (star Z * (Ninv * X) * Z) := by
    have hinner : N * (Z * (Zᴴ * (Ninv * (X * Z)))) = X * Z := by
      calc N * (Z * (Zᴴ * (Ninv * (X * Z))))
          = N * ((Z * Zᴴ) * (Ninv * (X * Z))) := by simp only [Matrix.mul_assoc]
        _ = (N * Ninv) * (X * Z) := by rw [hZ_right, Matrix.one_mul, Matrix.mul_assoc]
        _ = X * Z := by rw [hN_mul_inv, Matrix.one_mul]
    rw [← hQNZ]
    simp only [star_eq_conjTranspose, Matrix.mul_assoc, hinner]
  have hR_tri : ((R : Matrix m m ℂ)).IsUpperTriangular :=
    TauCeti.UpperTriangularGroup.mem_iff.mp hR_mem
  refine ⟨(Q : Matrix m m ℂ), hQ_mem, Z, hZ, ?_, ?_⟩
  · rw [hQXZ]; exact hR_tri.mul hT₁
  · rw [hQNZ]; exact hR_tri

/-- **Complex QZ (generalized Schur) decomposition**: every regular complex matrix pencil `(A, B)`
on a finite linearly ordered index set admits unitary matrices `Q, Z ∈ unitaryGroup m ℂ` such that
both `Qᴴ * A * Z` and `Qᴴ * B * Z` are upper triangular. -/
theorem exists_unitary_pair_isUpperTriangular {A B : Matrix m m ℂ} (hAB : IsRegularPencil A B) :
    ∃ Q ∈ unitaryGroup m ℂ, ∃ Z ∈ unitaryGroup m ℂ,
      (Qᴴ * A * Z).IsUpperTriangular ∧ (Qᴴ * B * Z).IsUpperTriangular := by
  obtain ⟨α₀, β₀, hdet⟩ := isRegularPencil_iff.mp hAB
  by_cases hβ : β₀ = 0
  · subst hβ
    have hB_det : B.det ≠ 0 := by
      rw [zero_smul, zero_sub, det_neg, det_smul] at hdet
      exact right_ne_zero_of_mul (right_ne_zero_of_mul hdet)
    exact exists_unitary_pair_isUpperTriangular_of_isUnit_right
      ((isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr hB_det))
  · have hM : IsUnit (β₀ • A - α₀ • B) :=
      (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
    obtain ⟨Q, hQ, Z, hZ, hTB, hTM⟩ := exists_unitary_pair_isUpperTriangular_of_isUnit_right hM
    refine ⟨Q, hQ, Z, hZ, ?_, hTB⟩
    have hA_eq : Qᴴ * A * Z = β₀⁻¹ • (Qᴴ * (β₀ • A - α₀ • B) * Z + α₀ • (Qᴴ * B * Z)) := by
      have hsub : Qᴴ * (β₀ • A - α₀ • B) * Z = β₀ • (Qᴴ * A * Z) - α₀ • (Qᴴ * B * Z) := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
      rw [hsub, sub_add_cancel, smul_smul, inv_mul_cancel₀ hβ, one_smul]
    rw [hA_eq]
    exact isUpperTriangular_smul β₀⁻¹ (hTM.add (isUpperTriangular_smul α₀ hTB))

private lemma norm_det_of_mem_unitaryGroup {U : Matrix m m ℂ} (hU : U ∈ unitaryGroup m ℂ) :
    ‖U.det‖ = 1 := by
  have h1 : U.det * star U.det = 1 := (det_of_mem_unitary hU).2
  rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h1
  have h2 : ‖U.det‖ ^ 2 = 1 := Complex.ofReal_injective (by simpa using h1)
  nlinarith [norm_nonneg U.det]

/-- Under any unitary pair `(Q, Z)` putting `(A, B)` into upper-triangular form
`(T_A, T_B) = (Qᴴ * A * Z, Qᴴ * B * Z)`, the pencil determinant factors explicitly as
`(Q.det * Zᴴ.det) * ∏ j, (β * T_A j j - α * T_B j j)`. -/
theorem det_smul_sub_smul_eq_of_unitary_pair_isUpperTriangular {A B Q Z : Matrix m m ℂ}
    (hQ : Q ∈ unitaryGroup m ℂ) (hZ : Z ∈ unitaryGroup m ℂ)
    (hTA : (Qᴴ * A * Z).IsUpperTriangular) (hTB : (Qᴴ * B * Z).IsUpperTriangular)
    (α β : ℂ) :
    (β • A - α • B).det =
      (Q.det * Zᴴ.det) * ∏ j : m, (β * (Qᴴ * A * Z) j j - α * (Qᴴ * B * Z) j j) := by
  have hQ_right : Q * Qᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hQ
  have hZ_right : Z * Zᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hZ
  have hrec (X : Matrix m m ℂ) : Q * (Qᴴ * X * Z) * Zᴴ = X := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q Qᴴ, hQ_right, Matrix.one_mul, hZ_right, Matrix.mul_one]
  have hpencil : β • A - α • B = Q * (β • (Qᴴ * A * Z) - α • (Qᴴ * B * Z)) * Zᴴ := by
    conv_lhs => rw [← hrec A, ← hrec B]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  have htri : (β • (Qᴴ * A * Z) - α • (Qᴴ * B * Z)).IsUpperTriangular :=
    (isUpperTriangular_smul β hTA).sub (isUpperTriangular_smul α hTB)
  rw [hpencil, det_mul, det_mul, det_of_isUpperTriangular htri]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Existential unit-modulus form of the QZ pencil determinant factorization: there exists `c : ℂ`
with `‖c‖ = 1` such that `(β • A - α • B).det = c * ∏ j, (β * T_A j j - α * T_B j j)` for all
`α, β : ℂ`. -/
theorem exists_det_smul_sub_smul_eq_of_unitary_pair_isUpperTriangular {A B Q Z : Matrix m m ℂ}
    (hQ : Q ∈ unitaryGroup m ℂ) (hZ : Z ∈ unitaryGroup m ℂ)
    (hTA : (Qᴴ * A * Z).IsUpperTriangular) (hTB : (Qᴴ * B * Z).IsUpperTriangular) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ α β : ℂ,
      (β • A - α • B).det = c * ∏ j : m, (β * (Qᴴ * A * Z) j j - α * (Qᴴ * B * Z) j j) := by
  have hZH : Zᴴ ∈ unitaryGroup m ℂ := by
    simpa only [star_eq_conjTranspose] using Unitary.star_mem hZ
  refine ⟨Q.det * Zᴴ.det, ?_, fun α β ↦
    det_smul_sub_smul_eq_of_unitary_pair_isUpperTriangular hQ hZ hTA hTB α β⟩
  rw [norm_mul, norm_det_of_mem_unitaryGroup hQ, norm_det_of_mem_unitaryGroup hZH, mul_one]

/-- For a regular complex pencil `(A, B)`, no diagonal pair `((Qᴴ * A * Z) j j, (Qᴴ * B * Z) j j)`
in a QZ upper triangularization vanishes identically. -/
theorem diag_pair_ne_zero_of_unitary_pair_isUpperTriangular {A B Q Z : Matrix m m ℂ}
    (hreg : IsRegularPencil A B) (hQ : Q ∈ unitaryGroup m ℂ) (hZ : Z ∈ unitaryGroup m ℂ)
    (hTA : (Qᴴ * A * Z).IsUpperTriangular) (hTB : (Qᴴ * B * Z).IsUpperTriangular) (j : m) :
    ((Qᴴ * A * Z) j j, (Qᴴ * B * Z) j j) ≠ (0, 0) := by
  obtain ⟨α, β, hdet⟩ := isRegularPencil_iff.mp hreg
  rw [det_smul_sub_smul_eq_of_unitary_pair_isUpperTriangular hQ hZ hTA hTB α β] at hdet
  intro hzero
  have hA0 : (Qᴴ * A * Z) j j = 0 := congrArg Prod.fst hzero
  have hB0 : (Qᴴ * B * Z) j j = 0 := congrArg Prod.snd hzero
  have hprod0 : ∏ i : m, (β * (Qᴴ * A * Z) i i - α * (Qᴴ * B * Z) i i) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hA0, hB0]; ring)
  exact hdet (by rw [hprod0, mul_zero])

/-- Each diagonal pair `((Qᴴ * A * Z) j j, (Qᴴ * B * Z) j j)` of a QZ upper triangularization of
a regular pencil is a generalized eigenvalue of `(A, B)`. -/
theorem isGenEigenvalue_diag_of_unitary_pair_isUpperTriangular {A B Q Z : Matrix m m ℂ}
    (hreg : IsRegularPencil A B) (hQ : Q ∈ unitaryGroup m ℂ) (hZ : Z ∈ unitaryGroup m ℂ)
    (hTA : (Qᴴ * A * Z).IsUpperTriangular) (hTB : (Qᴴ * B * Z).IsUpperTriangular) (j : m) :
    IsGenEigenvalue A B ((Qᴴ * A * Z) j j) ((Qᴴ * B * Z) j j) := by
  rw [isGenEigenvalue_iff_det_eq_zero]
  refine ⟨diag_pair_ne_zero_of_unitary_pair_isUpperTriangular hreg hQ hZ hTA hTB j, ?_⟩
  rw [det_smul_sub_smul_eq_of_unitary_pair_isUpperTriangular hQ hZ hTA hTB]
  have hprod0 : ∏ i : m, ((Qᴴ * B * Z) j j * (Qᴴ * A * Z) i i -
      (Qᴴ * A * Z) j j * (Qᴴ * B * Z) i i) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (by ring)
  rw [hprod0, mul_zero]

/-- Complete generalized eigenvalue characterization under any QZ upper triangularization:
`(α, β)` is a generalized eigenvalue of `(A, B)` if and only if `(α, β) ≠ (0, 0)` and
`α * T_B j j = β * T_A j j` for some diagonal index `j : m`. -/
theorem isGenEigenvalue_iff_of_unitary_pair_isUpperTriangular {A B Q Z : Matrix m m ℂ}
    (hQ : Q ∈ unitaryGroup m ℂ) (hZ : Z ∈ unitaryGroup m ℂ)
    (hTA : (Qᴴ * A * Z).IsUpperTriangular) (hTB : (Qᴴ * B * Z).IsUpperTriangular)
    {α β : ℂ} :
    IsGenEigenvalue A B α β ↔
      (α, β) ≠ (0, 0) ∧ ∃ j : m, α * (Qᴴ * B * Z) j j = β * (Qᴴ * A * Z) j j := by
  obtain ⟨c, hc_norm, hfac⟩ :=
    exists_det_smul_sub_smul_eq_of_unitary_pair_isUpperTriangular hQ hZ hTA hTB
  have hc_ne : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc_norm]; exact one_ne_zero)
  rw [isGenEigenvalue_iff_det_eq_zero, hfac α β, mul_eq_zero, or_iff_right hc_ne,
    Finset.prod_eq_zero_iff]
  refine and_congr_right fun _ ↦ ?_
  simp only [Finset.mem_univ, true_and, sub_eq_zero, eq_comm]

end QZDecomposition

/-! ### Concrete `Fin 2` Non-Vacuity Witnesses -/

section Witnesses

/-- Orthogonal poles `(1, 0)` and `(0, 1)` have chordal distance `1`. -/
theorem chordalDist_one_zero_zero_one :
    chordalDist ((1 : ℂ), (0 : ℂ)) (0, 1) = 1 := by
  simp [chordalDist]

/-- `(1, 0)` and `(1, 1)` have chordal distance `1 / √2`. -/
theorem chordalDist_one_zero_one_one :
    chordalDist ((1 : ℂ), (0 : ℂ)) (1, 1) = 1 / Real.sqrt 2 := by
  simp [chordalDist]; norm_num

/-- Collinear representatives `(1, 1)` and `(2, 2)` have chordal distance `0`. -/
theorem chordalDist_one_one_two_two :
    chordalDist ((1 : ℂ), (1 : ℂ)) (2, 2) = 0 := by
  simp [chordalDist]

/-- On `Fin 2`, the pair `A = [[0, 1], [1, 0]]`, `B = [[0, 0], [0, 1]]` is a regular complex
matrix pencil despite `B` being singular (`B.det = 0`). -/
theorem isRegularPencil_swap_single_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = j then 0 else 1
    let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 1 1
    IsRegularPencil A B ∧ B.det = 0 := by
  intro A B
  refine ⟨isRegularPencil_iff.mpr ⟨0, 1, ?_⟩, ?_⟩
  · have hA_det : A.det = -1 := by
      rw [Matrix.det_fin_two]
      simp [A]
    simp [hA_det]
  · rw [Matrix.det_fin_two]
    simp [B]

/-- The regular pencil `A = [[0, 1], [1, 0]]`, `B = [[0, 0], [0, 1]]` on `Fin 2` is not
simultaneously diagonalizable under any invertible strict equivalence `(S * A * T, S * B * T)`. -/
theorem not_isDiag_equiv_swap_single_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = j then 0 else 1
    let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 1 1
    ¬ ∃ S T : Matrix (Fin 2) (Fin 2) ℂ, IsUnit S ∧ IsUnit T ∧
      (S * A * T).IsDiag ∧ (S * B * T).IsDiag := by
  intro A B ⟨S, T, hS, hT, hDA, hDB⟩
  have hA_sq : A * A = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
  have hA_unit : IsUnit A := ⟨⟨A, A, hA_sq, hA_sq⟩, rfl⟩
  have hDA_unit : IsUnit (S * A * T) := (hS.mul hA_unit).mul hT
  have hDA_diag_ne : ∀ i : Fin 2, (S * A * T) i i ≠ 0 := fun i ↦ by
    have hdet : (S * A * T).det ≠ 0 := ((isUnit_iff_isUnit_det _).mp hDA_unit).ne_zero
    have htri : (S * A * T).IsUpperTriangular := fun a b hba ↦ hDA hba.ne'
    rw [det_of_isUpperTriangular htri, Fin.prod_univ_two, mul_ne_zero_iff] at hdet
    fin_cases i
    · exact hdet.1
    · exact hdet.2
  let Tinv : Matrix (Fin 2) (Fin 2) ℂ := (hT.unit⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ)
  have hT_inv : T * Tinv = 1 := Units.mul_inv hT.unit
  let M : Matrix (Fin 2) (Fin 2) ℂ := Tinv * (A * B) * T
  have hDAM : (S * A * T) * M = S * B * T := by
    simp only [M, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc T Tinv, hT_inv, Matrix.one_mul,
      ← Matrix.mul_assoc A A, hA_sq, Matrix.one_mul]
  have hM_diag : M.IsDiag := fun i j hij ↦ by
    have hij_eq := congrFun (congrFun hDAM i) j
    rw [Matrix.mul_apply, Finset.sum_eq_single i] at hij_eq
    · rw [hDB hij] at hij_eq; exact (mul_eq_zero.mp hij_eq).resolve_left (hDA_diag_ne i)
    · intro k _ hki; rw [hDA hki.symm, zero_mul]
    · exact fun h ↦ absurd (Finset.mem_univ i) h
  have hAB_sq : (A * B) * (A * B) = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
  have hM_sq : M * M = 0 := by
    calc M * M = Tinv * ((A * B) * (T * Tinv) * (A * B)) * T := by simp only [M, Matrix.mul_assoc]
      _ = 0 := by rw [hT_inv, Matrix.mul_one, hAB_sq, Matrix.mul_zero, Matrix.zero_mul]
  have hM_zero : M = 0 := by
    ext i j
    by_cases hij : i = j
    · subst hij; have hii := congrFun (congrFun hM_sq i) i
      rw [Matrix.mul_apply, Finset.sum_eq_single i] at hii
      · exact sq_eq_zero_iff.mp (by simpa [sq] using hii)
      · intro k _ hki; rw [hM_diag hki, mul_zero]
      · exact fun h ↦ absurd (Finset.mem_univ i) h
    · exact hM_diag hij
  have hB_zero : B = 0 := by
    have hAB_zero : A * B = 0 := by
      calc A * B = (T * Tinv) * (A * B) * (T * Tinv) := by
            rw [hT_inv, Matrix.one_mul, Matrix.mul_one]
        _ = T * M * Tinv := by simp only [M, Matrix.mul_assoc]
        _ = 0 := by rw [hM_zero, Matrix.mul_zero, Matrix.zero_mul]
    calc B = (A * A) * B := by rw [hA_sq, Matrix.one_mul]
      _ = 0 := by rw [Matrix.mul_assoc, hAB_zero, Matrix.mul_zero]
  have h11 : B 1 1 = 0 := by rw [hB_zero]; rfl
  simp [B] at h11

/-- Explicit QZ upper triangularization and generalized spectrum of the non-diagonalizable
singular pencil `A = [[0, 1], [1, 0]]`, `B = [[0, 0], [0, 1]]` on `Fin 2`: taking `Q = A`, `Z = 1`
(`Q ≠ Z`) yields upper-triangular `Qᴴ * A * Z = 1` and `Qᴴ * B * Z = Matrix.single 0 1 1`, with
sole generalized eigenvalues `(α, 0)` (`α ≠ 0`). -/
theorem qz_witness_swap_single_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = j then 0 else 1
    let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 1 1
    ∃ Q ∈ unitaryGroup (Fin 2) ℂ, ∃ Z ∈ unitaryGroup (Fin 2) ℂ,
      Q ≠ Z ∧ (Qᴴ * A * Z).IsUpperTriangular ∧ (Qᴴ * B * Z).IsUpperTriangular ∧
      Qᴴ * A * Z = 1 ∧ Qᴴ * B * Z = Matrix.single 0 1 1 ∧
      ∀ α β : ℂ, IsGenEigenvalue A B α β ↔ (α, β) ≠ (0, 0) ∧ β = 0 := by
  intro A B
  have hQ_mem : A ∈ unitaryGroup (Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff']
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
  have hQ_neq : A ≠ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro h; have h01 := congrFun (congrFun h 0) 1; simp [A] at h01
  have hTA_eq : Aᴴ * A * 1 = 1 := by
    rw [Matrix.mul_one]
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hQ_mem
  have hTB_eq : Aᴴ * B * 1 = Matrix.single 0 1 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
  have hTA_tri : (Aᴴ * A * 1).IsUpperTriangular := by
    rw [hTA_eq]; exact blockTriangular_one
  have hTB_tri : (Aᴴ * B * 1).IsUpperTriangular := by
    rw [hTB_eq]; exact blockTriangular_single (by decide) _
  refine ⟨A, hQ_mem, 1, Submonoid.one_mem _, hQ_neq, hTA_tri, hTB_tri, hTA_eq, hTB_eq,
    fun α β ↦ ?_⟩
  rw [isGenEigenvalue_iff_of_unitary_pair_isUpperTriangular hQ_mem (Submonoid.one_mem _)
    hTA_tri hTB_tri, hTA_eq, hTB_eq]
  refine and_congr_right fun _ ↦ ⟨fun ⟨j, hj⟩ ↦ ?_, fun hβ ↦ ⟨0, by simp [hβ]⟩⟩
  fin_cases j
  · simpa using hj.symm
  · simpa using hj.symm

end Witnesses

end Matrix
