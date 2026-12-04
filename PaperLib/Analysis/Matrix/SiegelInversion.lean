module

public import PaperLib.AlgebraicGeometry.HodgeStructure.SiegelSpace.Basic
public import PaperLib.Analysis.Matrix.NumericalRange
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosDef

/-!
# Siegel Upper Half-Space Inversion, Spectral Localization, and the Real PSD Cone

Analytic and algebraic theory extending
`PaperLib.AlgebraicGeometry.HodgeStructure.SiegelSpace.Basic` and
`PaperLib.Analysis.Matrix.NumericalRange`: complexification of real/complex matrices `A + i B`,
explicit Siegel inversion rules (both without and with `IsUnit A`), upper-half-plane localization of
numerical ranges and spectra, block-diagonal Siegel matrices, `GL_ι(ℝ)` congruence and orthogonal
similarity (with a `2 × 2` non-orthogonal obstruction witness), and the intrinsic interior and
open-ball stability of the real symmetric PSD cone.

## Main declarations

- **Complexification**: `Matrix.map_re_ofReal_add_I_smul`, `Matrix.map_im_ofReal_add_I_smul`,
  `Matrix.eq_map_re_add_I_smul_map_im`, `Matrix.isSymm_ofReal_add_I_smul_iff`,
  `Matrix.ofReal_add_I_smul_mul`, `Matrix.isSiegelUpperHalf_ofReal_add_I_smul_iff`,
  `Matrix.IsSiegelUpperHalf.isSymm_re`.
- **General complexified inversion rules**: `Matrix.isUnit_add_mul_inv_mul_of_isUnit_complex`,
  `Matrix.map_re_inv_ofReal_add_I_smul_of_isUnit_complex`,
  `Matrix.map_im_inv_ofReal_add_I_smul_of_isUnit_complex_left`,
  `Matrix.isUnit_neg_sub_mul_inv_mul_of_isUnit_complex`,
  `Matrix.map_im_inv_ofReal_add_I_smul_of_isUnit_complex`,
  `Matrix.map_re_inv_ofReal_add_I_smul_of_isUnit_complex_right`.
- **Siegel inversion**: `Matrix.posDef_add_mul_inv_mul`, `Matrix.isUnit_add_mul_inv_mul`,
  `Matrix.inv_ofReal_add_I_smul`, `Matrix.map_im_inv_ofReal_add_I_smul`,
  `Matrix.map_im_inv_ofReal_add_I_smul_eq_neg_inv`, `Matrix.map_re_inv_ofReal_add_I_smul`,
  `Matrix.map_re_inv_ofReal_add_I_smul_eq_right`, `Matrix.posDef_neg_map_im_inv_ofReal_add_I_smul`,
  `Matrix.isUnit_add_mul_inv_mul_of_isUnit`, `Matrix.map_re_inv_ofReal_add_I_smul_of_isUnit`,
  `Matrix.dotProduct_map_im_inv_mulVec_neg`, `Matrix.IsSiegelUpperHalf.isSymm_inv`,
  `Matrix.IsSiegelUpperHalf.map_im_inv`, `Matrix.IsSiegelUpperHalf.map_re_inv`,
  `Matrix.IsSiegelUpperHalf.map_re_inv_of_isUnit`,
  `Matrix.IsSiegelUpperHalf.dotProduct_map_im_inv_mulVec_neg`.
- **Spectral localization**: `Matrix.IsSiegelUpperHalf.im_mem_numericalRange_pos`,
  `Matrix.IsSiegelUpperHalf.im_eigenvalue_pos`,
  `Matrix.IsSiegelUpperHalf.im_pos_of_det_sub_eq_zero`,
  `Matrix.IsSiegelUpperHalf.im_pos_of_isRoot_charpoly`,
  `Matrix.IsSiegelUpperHalf.isUnit_ofReal_smul_one_sub`.
- **Block-diagonal matrices**: `Matrix.isSiegelUpperHalf_fromBlocks_zero_iff`,
  `Matrix.isSiegelUpperHalf_blockDiagonal_iff`.
- **Congruence and similarity**: `Matrix.IsSiegelUpperHalf.conj_ofReal_iff`,
  `Matrix.IsSiegelUpperHalf.conj_transpose_ofReal_iff`,
  `Matrix.IsSiegelUpperHalf.conj_orthogonal_iff`,
  `Matrix.not_isSiegelUpperHalf_conj_inv_of_non_orthogonal`.
- **Real PSD cone and intrinsic interior**: `Matrix.posSemidefSet`, `Matrix.posSemidefSet_def`,
  `Matrix.mem_posSemidefSet_iff`, `Matrix.zero_mem_posSemidefSet`, `Matrix.one_mem_posSemidefSet`,
  `Matrix.add_mem_posSemidefSet`, `Matrix.smul_mem_posSemidefSet`, `Matrix.convex_posSemidefSet`,
  `Matrix.isClosed_posSemidefSet`, `Matrix.IsSymm.exists_pos_posDef_add_smul_one`,
  `Matrix.mem_affineSpan_posSemidefSet_iff`, `Matrix.affineSpan_posSemidefSet_eq_isSymm`,
  `Matrix.intrinsicInterior_posSemidefSet_eq_posDef`,
  `Matrix.mem_intrinsicInterior_posSemidefSet_iff`, `Matrix.PosDef.exists_pos_forall_abs_sub_lt`,
  `Matrix.PosDef.exists_pos_forall_elementwise_norm_sub_lt`,
  `Matrix.PosDef.exists_pos_forall_l2_opNorm_sub_lt`.
- **Witnesses**: `Matrix.inv_one_add_I_smul_one_fin_two`,
  `Matrix.inv_singular_diag_add_I_smul_one_fin_two`,
  `Matrix.inv_nonSymm_nonPosSemidef_add_I_smul_fin_two`,
  `Matrix.rankOneWitness_mem_posSemidefSet`,
  `Matrix.rankOneWitness_notMem_intrinsicInterior_posSemidefSet`.
-/

public section

open Topology

namespace Matrix

/-! ### Complexification and Real/Imaginary Decomposition -/

section Complexification

variable {m n p : Type*}

/-- The entrywise real part of `A + i B` (with real matrices `A, B`) is `A`. -/
@[simp, grind =]
theorem map_re_ofReal_add_I_smul (A B : Matrix m n ℝ) :
    (A.map Complex.ofReal + Complex.I • B.map Complex.ofReal).map Complex.re = A := by
  ext i j; simp

/-- The entrywise imaginary part of `A + i B` (with real matrices `A, B`) is `B`. -/
@[simp, grind =]
theorem map_im_ofReal_add_I_smul (A B : Matrix m n ℝ) :
    (A.map Complex.ofReal + Complex.I • B.map Complex.ofReal).map Complex.im = B := by
  ext i j; simp

/-- Every complex matrix splits canonically as `Re(C) + i • Im(C)`. -/
theorem eq_map_re_add_I_smul_map_im (C : Matrix m n ℂ) :
    C = (C.map Complex.re).map Complex.ofReal +
      Complex.I • (C.map Complex.im).map Complex.ofReal := by
  ext i j; apply Complex.ext <;> simp

private lemma ofReal_add_I_smul_eq_iff {A₁ B₁ A₂ B₂ : Matrix m n ℝ} :
    A₁.map Complex.ofReal + Complex.I • B₁.map Complex.ofReal =
      A₂.map Complex.ofReal + Complex.I • B₂.map Complex.ofReal ↔ A₁ = A₂ ∧ B₁ = B₂ :=
  ⟨fun h ↦ ⟨by simpa only [map_re_ofReal_add_I_smul] using congrArg (Matrix.map · Complex.re) h,
      by simpa only [map_im_ofReal_add_I_smul] using congrArg (Matrix.map · Complex.im) h⟩,
    fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩

private lemma ofReal_add_I_smul_transpose (A B : Matrix m n ℝ) :
    (A.map Complex.ofReal + Complex.I • B.map Complex.ofReal)ᵀ =
      Aᵀ.map Complex.ofReal + Complex.I • Bᵀ.map Complex.ofReal := by ext i j; simp

/-- A complex matrix `A + i B` (`A, B` real) is symmetric iff both `A` and `B` are symmetric. -/
theorem isSymm_ofReal_add_I_smul_iff {ι : Type*} {A B : Matrix ι ι ℝ} :
    (A.map Complex.ofReal + Complex.I • B.map Complex.ofReal).IsSymm ↔
      A.IsSymm ∧ B.IsSymm := by
  rw [IsSymm, ofReal_add_I_smul_transpose, ofReal_add_I_smul_eq_iff]; rfl

/-- Product formula `(A₁ + i B₁) * (A₂ + i B₂) = (A₁ A₂ - B₁ B₂) + i (A₁ B₂ + B₁ A₂)`. -/
theorem ofReal_add_I_smul_mul [Fintype n] (A₁ B₁ : Matrix m n ℝ) (A₂ B₂ : Matrix n p ℝ) :
    (A₁.map Complex.ofReal + Complex.I • B₁.map Complex.ofReal) *
        (A₂.map Complex.ofReal + Complex.I • B₂.map Complex.ofReal) =
      (A₁ * A₂ - B₁ * B₂).map Complex.ofReal +
        Complex.I • (A₁ * B₂ + B₁ * A₂).map Complex.ofReal := by
  ext i j; apply Complex.ext
  · simp [Matrix.mul_apply, Complex.re_sum, Finset.sum_sub_distrib]
  · simp [Matrix.mul_apply, Complex.im_sum, Finset.sum_add_distrib]

/-- For real square matrices `A, B`, `A + i B` belongs to the Siegel upper half-space iff `A` is
symmetric and `B` is positive definite. -/
theorem isSiegelUpperHalf_ofReal_add_I_smul_iff {ι : Type*} {A B : Matrix ι ι ℝ} :
    (A.map Complex.ofReal + Complex.I • B.map Complex.ofReal).IsSiegelUpperHalf ↔
      A.IsSymm ∧ B.PosDef := by
  rw [isSiegelUpperHalf_iff, isSymm_ofReal_add_I_smul_iff, map_im_ofReal_add_I_smul]
  exact ⟨fun ⟨⟨hA, _⟩, hB⟩ ↦ ⟨hA, hB⟩,
    fun ⟨hA, hB⟩ ↦ ⟨⟨hA, isHermitian_iff_isSymm.mp hB.isHermitian⟩, hB⟩⟩

/-- The entrywise real part of a matrix in the Siegel upper half-space is symmetric. -/
theorem IsSiegelUpperHalf.isSymm_re {ι : Type*} {τ : Matrix ι ι ℂ} (hτ : τ.IsSiegelUpperHalf) :
    (τ.map Complex.re).IsSymm := hτ.isSymm.map Complex.re

end Complexification

/-! ### Siegel Inversion Computation Rules -/

section SiegelInversion

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma inv_neg_of_isUnit {M : Matrix ι ι ℝ} (hM : IsUnit M) : (-M)⁻¹ = -M⁻¹ :=
  inv_eq_right_inv (by rw [neg_mul_neg, mul_nonsing_inv M ((isUnit_iff_isUnit_det M).mp hM)])

private lemma mul_map_re_im_inv_ofReal_add_I_smul {A B : Matrix ι ι ℝ}
    (hC : IsUnit (A.map Complex.ofReal + Complex.I • B.map Complex.ofReal)) :
    let C := A.map Complex.ofReal + Complex.I • B.map Complex.ofReal
    A * C⁻¹.map Complex.re - B * C⁻¹.map Complex.im = 1 ∧
      A * C⁻¹.map Complex.im + B * C⁻¹.map Complex.re = 0 := by
  intro C
  have h1 : (A * C⁻¹.map Complex.re - B * C⁻¹.map Complex.im).map Complex.ofReal +
      Complex.I • (A * C⁻¹.map Complex.im + B * C⁻¹.map Complex.re).map Complex.ofReal = 1 := by
    rw [← ofReal_add_I_smul_mul A B, ← eq_map_re_add_I_smul_map_im C⁻¹]
    exact mul_nonsing_inv C ((isUnit_iff_isUnit_det C).mp hC)
  refine ⟨?_, ?_⟩
  · have hre := congrArg (Matrix.map · Complex.re) h1; rw [map_re_ofReal_add_I_smul] at hre
    exact hre.trans (by ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij])
  · have him := congrArg (Matrix.map · Complex.im) h1; rw [map_im_ofReal_add_I_smul] at him
    exact him.trans (by ext i j; by_cases hij : i = j <;> simp [hij])

private lemma mul_re_inv_of_isUnit_left {A B : Matrix ι ι ℝ}
    (hC : IsUnit (A.map Complex.ofReal + Complex.I • B.map Complex.ofReal)) (hA : IsUnit A) :
    (A + B * A⁻¹ * B) *
      (A.map Complex.ofReal + Complex.I • B.map Complex.ofReal)⁻¹.map Complex.re = 1 := by
  set U := (A.map Complex.ofReal + Complex.I • B.map Complex.ofReal)⁻¹.map Complex.re
  set V := (A.map Complex.ofReal + Complex.I • B.map Complex.ofReal)⁻¹.map Complex.im
  obtain ⟨hre, him⟩ := mul_map_re_im_inv_ofReal_add_I_smul hC
  have h1 := congrArg (A⁻¹ * ·) him
  simp only [Matrix.mul_add, Matrix.mul_zero, ← Matrix.mul_assoc,
    nonsing_inv_mul A ((isUnit_iff_isUnit_det A).mp hA), Matrix.one_mul] at h1
  have hV : V = -(A⁻¹ * B * U) := eq_neg_of_add_eq_zero_left h1
  calc (A + B * A⁻¹ * B) * U = A * U + B * (A⁻¹ * B * U) := by
            simp only [Matrix.add_mul, Matrix.mul_assoc]
    _ = A * U - B * V := by rw [hV, Matrix.mul_neg, sub_neg_eq_add]
    _ = 1 := hre

/-- For arbitrary real square matrices `A, B` with `A + i B` and `A` invertible,
`A + B * A⁻¹ * B` is invertible (without assuming symmetry of `A` or definiteness of `B`). -/
theorem isUnit_add_mul_inv_mul_of_isUnit_complex {A B : Matrix ι ι ℝ}
    (hC : IsUnit (A.map Complex.ofReal + Complex.I • B.map Complex.ofReal)) (hA : IsUnit A) :
    IsUnit (A + B * A⁻¹ * B) := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact det_ne_zero_of_right_inverse (mul_re_inv_of_isUnit_left hC hA)

/-- General real-part inversion rule for arbitrary real square matrices `A, B` with `A + i B` and
`A` invertible: `Re((A + i B)⁻¹) = (A + B * A⁻¹ * B)⁻¹`. -/
theorem map_re_inv_ofReal_add_I_smul_of_isUnit_complex {A B : Matrix ι ι ℝ}
    (hC : IsUnit (A.map Complex.ofReal + Complex.I • B.map Complex.ofReal)) (hA : IsUnit A) :
    (A.map Complex.ofReal + Complex.I • B.map Complex.ofReal)⁻¹.map Complex.re =
      (A + B * A⁻¹ * B)⁻¹ :=
  (inv_eq_right_inv (mul_re_inv_of_isUnit_left hC hA)).symm

/-- Companion imaginary-part formula for arbitrary real square matrices `A, B` with `A + i B` and
`A` invertible: `Im((A + i B)⁻¹) = -(A⁻¹ * B * (A + B * A⁻¹ * B)⁻¹)`. -/
theorem map_im_inv_ofReal_add_I_smul_of_isUnit_complex_left {A B : Matrix ι ι ℝ}
    (hC : IsUnit (A.map Complex.ofReal + Complex.I • B.map Complex.ofReal)) (hA : IsUnit A) :
    (A.map Complex.ofReal + Complex.I • B.map Complex.ofReal)⁻¹.map Complex.im =
      -(A⁻¹ * B * (A + B * A⁻¹ * B)⁻¹) := by
  have h1 := congrArg (A⁻¹ * ·) (mul_map_re_im_inv_ofReal_add_I_smul hC).2
  simp only [Matrix.mul_add, Matrix.mul_zero, ← Matrix.mul_assoc,
    nonsing_inv_mul A ((isUnit_iff_isUnit_det A).mp hA), Matrix.one_mul] at h1
  rw [eq_neg_of_add_eq_zero_left h1, map_re_inv_ofReal_add_I_smul_of_isUnit_complex hC hA]

private lemma mul_im_inv_of_isUnit_right {A B : Matrix ι ι ℝ}
    (hC : IsUnit (A.map Complex.ofReal + Complex.I • B.map Complex.ofReal)) (hB : IsUnit B) :
    (-B - A * B⁻¹ * A) *
      (A.map Complex.ofReal + Complex.I • B.map Complex.ofReal)⁻¹.map Complex.im = 1 := by
  set U := (A.map Complex.ofReal + Complex.I • B.map Complex.ofReal)⁻¹.map Complex.re
  set V := (A.map Complex.ofReal + Complex.I • B.map Complex.ofReal)⁻¹.map Complex.im
  obtain ⟨hre, him⟩ := mul_map_re_im_inv_ofReal_add_I_smul hC
  have h1 := congrArg (B⁻¹ * ·) him
  simp only [Matrix.mul_add, Matrix.mul_zero, ← Matrix.mul_assoc,
    nonsing_inv_mul B ((isUnit_iff_isUnit_det B).mp hB), Matrix.one_mul] at h1
  have hU : U = -(B⁻¹ * A * V) := eq_neg_of_add_eq_zero_right h1
  calc (-B - A * B⁻¹ * A) * V = -(B * V) - A * (B⁻¹ * A * V) := by
            simp only [Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_assoc]
    _ = A * U - B * V := by rw [hU, Matrix.mul_neg]; abel
    _ = 1 := hre

/-- For arbitrary real square matrices `A, B` with `A + i B` and `B` invertible,
`-B - A * B⁻¹ * A` is invertible (without assuming symmetry of `A` or definiteness of `B`). -/
theorem isUnit_neg_sub_mul_inv_mul_of_isUnit_complex {A B : Matrix ι ι ℝ}
    (hC : IsUnit (A.map Complex.ofReal + Complex.I • B.map Complex.ofReal)) (hB : IsUnit B) :
    IsUnit (-B - A * B⁻¹ * A) := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact det_ne_zero_of_right_inverse (mul_im_inv_of_isUnit_right hC hB)

/-- General imaginary-part inversion rule for arbitrary real square matrices `A, B` with `A + i B`
and `B` invertible: `Im((A + i B)⁻¹) = (-B - A * B⁻¹ * A)⁻¹`. -/
theorem map_im_inv_ofReal_add_I_smul_of_isUnit_complex {A B : Matrix ι ι ℝ}
    (hC : IsUnit (A.map Complex.ofReal + Complex.I • B.map Complex.ofReal)) (hB : IsUnit B) :
    (A.map Complex.ofReal + Complex.I • B.map Complex.ofReal)⁻¹.map Complex.im =
      (-B - A * B⁻¹ * A)⁻¹ :=
  (inv_eq_right_inv (mul_im_inv_of_isUnit_right hC hB)).symm

/-- Companion real-part formula for arbitrary real square matrices `A, B` with `A + i B` and `B`
invertible: `Re((A + i B)⁻¹) = -(B⁻¹ * A * (-B - A * B⁻¹ * A)⁻¹)`. -/
theorem map_re_inv_ofReal_add_I_smul_of_isUnit_complex_right {A B : Matrix ι ι ℝ}
    (hC : IsUnit (A.map Complex.ofReal + Complex.I • B.map Complex.ofReal)) (hB : IsUnit B) :
    (A.map Complex.ofReal + Complex.I • B.map Complex.ofReal)⁻¹.map Complex.re =
      -(B⁻¹ * A * (-B - A * B⁻¹ * A)⁻¹) := by
  have h1 := congrArg (B⁻¹ * ·) (mul_map_re_im_inv_ofReal_add_I_smul hC).2
  simp only [Matrix.mul_add, Matrix.mul_zero, ← Matrix.mul_assoc,
    nonsing_inv_mul B ((isUnit_iff_isUnit_det B).mp hB), Matrix.one_mul] at h1
  rw [eq_neg_of_add_eq_zero_right h1, map_im_inv_ofReal_add_I_smul_of_isUnit_complex hC hB]

/-- If `A` is real symmetric and `B` is positive definite, then `B + A * B⁻¹ * A` is positive
definite. -/
theorem posDef_add_mul_inv_mul {A B : Matrix ι ι ℝ} (hA : A.IsSymm) (hB : B.PosDef) :
    (B + A * B⁻¹ * A).PosDef := by
  have hconj : A * B⁻¹ * A = Aᴴ * B⁻¹ * A := by rw [conjTranspose_eq_transpose_of_trivial, hA.eq]
  exact hB.add_posSemidef (hconj ▸ hB.inv.posSemidef.conjTranspose_mul_mul_same A)

/-- If `A` is real symmetric and `B` is positive definite, then `B + A * B⁻¹ * A` is invertible. -/
theorem isUnit_add_mul_inv_mul {A B : Matrix ι ι ℝ} (hA : A.IsSymm) (hB : B.PosDef) :
    IsUnit (B + A * B⁻¹ * A) := (posDef_add_mul_inv_mul hA hB).isUnit

/-- Explicit real/imaginary inversion formula for `A + i B` (`A` symmetric, `B` positive definite),
valid without assuming `IsUnit A`. -/
theorem inv_ofReal_add_I_smul {A B : Matrix ι ι ℝ} (hA : A.IsSymm) (hB : B.PosDef) :
    (A.map Complex.ofReal + Complex.I • B.map Complex.ofReal)⁻¹ =
      (B⁻¹ * A * (B + A * B⁻¹ * A)⁻¹).map Complex.ofReal +
        Complex.I • (-(B + A * B⁻¹ * A)⁻¹).map Complex.ofReal := by
  refine inv_eq_right_inv ?_
  rw [ofReal_add_I_smul_mul]
  have hBdet := (isUnit_iff_isUnit_det B).mp hB.isUnit
  have hDdet := (isUnit_iff_isUnit_det _).mp (isUnit_add_mul_inv_mul hA hB)
  have hre : A * (B⁻¹ * A * (B + A * B⁻¹ * A)⁻¹) - B * -(B + A * B⁻¹ * A)⁻¹ = 1 := by
    calc _ = (A * B⁻¹ * A) * (B + A * B⁻¹ * A)⁻¹ + B * (B + A * B⁻¹ * A)⁻¹ := by
              simp only [Matrix.mul_neg, sub_neg_eq_add, Matrix.mul_assoc]
      _ = (B + A * B⁻¹ * A) * (B + A * B⁻¹ * A)⁻¹ := by rw [← Matrix.add_mul, add_comm]
      _ = 1 := mul_nonsing_inv _ hDdet
  have him : A * -(B + A * B⁻¹ * A)⁻¹ + B * (B⁻¹ * A * (B + A * B⁻¹ * A)⁻¹) = 0 := by
    calc _ = -(A * (B + A * B⁻¹ * A)⁻¹) + (B * B⁻¹) * A * (B + A * B⁻¹ * A)⁻¹ := by
              simp only [Matrix.mul_neg, Matrix.mul_assoc]
      _ = -(A * (B + A * B⁻¹ * A)⁻¹) + A * (B + A * B⁻¹ * A)⁻¹ := by
              rw [mul_nonsing_inv B hBdet, Matrix.one_mul]
      _ = 0 := neg_add_cancel _
  rw [hre, him]; ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

/-- Explicit imaginary part of `(A + i B)⁻¹`: `Im((A + i B)⁻¹) = -(B + A * B⁻¹ * A)⁻¹`. -/
theorem map_im_inv_ofReal_add_I_smul {A B : Matrix ι ι ℝ} (hA : A.IsSymm) (hB : B.PosDef) :
    (A.map Complex.ofReal + Complex.I • B.map Complex.ofReal)⁻¹.map Complex.im =
      -(B + A * B⁻¹ * A)⁻¹ := by rw [inv_ofReal_add_I_smul hA hB, map_im_ofReal_add_I_smul]

/-- Alternate form of the imaginary part: `Im((A + i B)⁻¹) = (-B - A * B⁻¹ * A)⁻¹`. -/
theorem map_im_inv_ofReal_add_I_smul_eq_neg_inv {A B : Matrix ι ι ℝ} (hA : A.IsSymm)
    (hB : B.PosDef) :
    (A.map Complex.ofReal + Complex.I • B.map Complex.ofReal)⁻¹.map Complex.im =
      (-B - A * B⁻¹ * A)⁻¹ := by
  rw [map_im_inv_ofReal_add_I_smul hA hB, show -B - A * B⁻¹ * A = -(B + A * B⁻¹ * A) by abel,
    inv_neg_of_isUnit (isUnit_add_mul_inv_mul hA hB)]

/-- Explicit real part of `(A + i B)⁻¹` without assuming `IsUnit A`:
`Re((A + i B)⁻¹) = B⁻¹ * A * (B + A * B⁻¹ * A)⁻¹`. -/
theorem map_re_inv_ofReal_add_I_smul {A B : Matrix ι ι ℝ} (hA : A.IsSymm) (hB : B.PosDef) :
    (A.map Complex.ofReal + Complex.I • B.map Complex.ofReal)⁻¹.map Complex.re =
      B⁻¹ * A * (B + A * B⁻¹ * A)⁻¹ := by rw [inv_ofReal_add_I_smul hA hB, map_re_ofReal_add_I_smul]

/-- Transposed form of the real part: `Re((A + i B)⁻¹) = (B + A * B⁻¹ * A)⁻¹ * A * B⁻¹`. -/
theorem map_re_inv_ofReal_add_I_smul_eq_right {A B : Matrix ι ι ℝ} (hA : A.IsSymm)
    (hB : B.PosDef) :
    (A.map Complex.ofReal + Complex.I • B.map Complex.ofReal)⁻¹.map Complex.re =
      (B + A * B⁻¹ * A)⁻¹ * A * B⁻¹ := by
  have hC := (isSiegelUpperHalf_ofReal_add_I_smul_iff.mpr ⟨hA, hB⟩).isSymm
  have hCinv : (A.map Complex.ofReal + Complex.I • B.map Complex.ofReal)⁻¹.IsSymm := by
    rw [IsSymm, transpose_nonsing_inv, hC.eq]
  have hBsymm : B⁻¹.IsSymm := isHermitian_iff_isSymm.mp hB.inv.isHermitian
  have hDsymm : (B + A * B⁻¹ * A)⁻¹.IsSymm :=
    isHermitian_iff_isSymm.mp (posDef_add_mul_inv_mul hA hB).inv.isHermitian
  rw [← (hCinv.map Complex.re).eq, map_re_inv_ofReal_add_I_smul hA hB, transpose_mul,
    transpose_mul, hDsymm.eq, hA.eq, hBsymm.eq, ← Matrix.mul_assoc]

/-- The negated imaginary part `-Im((A + i B)⁻¹)` is positive definite. -/
theorem posDef_neg_map_im_inv_ofReal_add_I_smul {A B : Matrix ι ι ℝ} (hA : A.IsSymm)
    (hB : B.PosDef) :
    (-((A.map Complex.ofReal + Complex.I • B.map Complex.ofReal)⁻¹.map Complex.im)).PosDef := by
  rw [map_im_inv_ofReal_add_I_smul hA hB, neg_neg]; exact (posDef_add_mul_inv_mul hA hB).inv

/-- When `A` is symmetric and invertible and `B` is positive definite, `A + B * A⁻¹ * B` is
invertible. -/
theorem isUnit_add_mul_inv_mul_of_isUnit {A B : Matrix ι ι ℝ} (hA : A.IsSymm) (hB : B.PosDef)
    (hAu : IsUnit A) : IsUnit (A + B * A⁻¹ * B) :=
  isUnit_add_mul_inv_mul_of_isUnit_complex
    (isSiegelUpperHalf_ofReal_add_I_smul_iff.mpr ⟨hA, hB⟩).isUnit hAu

/-- Dual real-part inversion formula when `IsUnit A`:
`Re((A + i B)⁻¹) = (A + B * A⁻¹ * B)⁻¹`. -/
theorem map_re_inv_ofReal_add_I_smul_of_isUnit {A B : Matrix ι ι ℝ} (hA : A.IsSymm)
    (hB : B.PosDef) (hAu : IsUnit A) :
    (A.map Complex.ofReal + Complex.I • B.map Complex.ofReal)⁻¹.map Complex.re =
      (A + B * A⁻¹ * B)⁻¹ :=
  map_re_inv_ofReal_add_I_smul_of_isUnit_complex
    (isSiegelUpperHalf_ofReal_add_I_smul_iff.mpr ⟨hA, hB⟩).isUnit hAu

/-- For real symmetric `A`, positive definite `B`, and nonzero `x : ι → ℝ`, the quadratic form of
`Im((A + i B)⁻¹)` is strictly negative. -/
theorem dotProduct_map_im_inv_mulVec_neg {A B : Matrix ι ι ℝ} (hA : A.IsSymm) (hB : B.PosDef)
    {x : ι → ℝ} (hx : x ≠ 0) :
    x ⬝ᵥ ((A.map Complex.ofReal + Complex.I • B.map Complex.ofReal)⁻¹.map Complex.im *ᵥ x) < 0 := by
  have hpos := (posDef_neg_map_im_inv_ofReal_add_I_smul hA hB).dotProduct_mulVec_pos hx
  simp only [star_trivial, neg_mulVec, dotProduct_neg] at hpos; linarith

/-- The inverse of a matrix in the Siegel upper half-space is symmetric. -/
theorem IsSiegelUpperHalf.isSymm_inv {τ : Matrix ι ι ℂ} (hτ : τ.IsSiegelUpperHalf) :
    τ⁻¹.IsSymm := by rw [IsSymm, transpose_nonsing_inv, hτ.isSymm.eq]

/-- Imaginary part of `τ⁻¹` for `τ` in the Siegel upper half-space. -/
theorem IsSiegelUpperHalf.map_im_inv {τ : Matrix ι ι ℂ} (hτ : τ.IsSiegelUpperHalf) :
    τ⁻¹.map Complex.im =
      -(τ.map Complex.im + τ.map Complex.re * (τ.map Complex.im)⁻¹ * τ.map Complex.re)⁻¹ := by
  conv_lhs => rw [eq_map_re_add_I_smul_map_im τ]
  exact map_im_inv_ofReal_add_I_smul hτ.isSymm_re hτ.posDef_im

/-- Real part of `τ⁻¹` for `τ` in the Siegel upper half-space (without assuming `IsUnit Re(τ)`). -/
theorem IsSiegelUpperHalf.map_re_inv {τ : Matrix ι ι ℂ} (hτ : τ.IsSiegelUpperHalf) :
    τ⁻¹.map Complex.re =
      (τ.map Complex.im)⁻¹ * τ.map Complex.re *
        (τ.map Complex.im + τ.map Complex.re * (τ.map Complex.im)⁻¹ * τ.map Complex.re)⁻¹ := by
  conv_lhs => rw [eq_map_re_add_I_smul_map_im τ]
  exact map_re_inv_ofReal_add_I_smul hτ.isSymm_re hτ.posDef_im

/-- Dual real-part formula for `τ⁻¹` when `Re(τ)` is invertible. -/
theorem IsSiegelUpperHalf.map_re_inv_of_isUnit {τ : Matrix ι ι ℂ} (hτ : τ.IsSiegelUpperHalf)
    (hre : IsUnit (τ.map Complex.re)) :
    τ⁻¹.map Complex.re =
      (τ.map Complex.re + τ.map Complex.im * (τ.map Complex.re)⁻¹ * τ.map Complex.im)⁻¹ := by
  conv_lhs => rw [eq_map_re_add_I_smul_map_im τ]
  exact map_re_inv_ofReal_add_I_smul_of_isUnit hτ.isSymm_re hτ.posDef_im hre

/-- For `τ` in the Siegel upper half-space and nonzero `x : ι → ℝ`, `x ⬝ᵥ (Im(τ⁻¹) *ᵥ x) < 0`. -/
theorem IsSiegelUpperHalf.dotProduct_map_im_inv_mulVec_neg {τ : Matrix ι ι ℂ}
    (hτ : τ.IsSiegelUpperHalf) {x : ι → ℝ} (hx : x ≠ 0) :
    x ⬝ᵥ (τ⁻¹.map Complex.im *ᵥ x) < 0 := by
  conv_lhs => rw [eq_map_re_add_I_smul_map_im τ]
  exact Matrix.dotProduct_map_im_inv_mulVec_neg hτ.isSymm_re hτ.posDef_im hx

end SiegelInversion

/-! ### Upper-Half-Plane Eigenvalue and Numerical-Range Localization -/

section SpectralLocalization

variable {ι : Type*} [Fintype ι]

/-- Every eigenvalue of a matrix in the Siegel upper half-space has strictly positive imaginary
part. -/
theorem IsSiegelUpperHalf.im_eigenvalue_pos {C : Matrix ι ι ℂ} (hC : C.IsSiegelUpperHalf)
    {v : ι → ℂ} {α : ℂ} (hv : v ≠ 0) (heig : C *ᵥ v = α • v) : 0 < α.im := by
  have hpos : 0 < (star v ⬝ᵥ (C *ᵥ v)).im := hC.im_star_dotProduct_mulVec_pos hv
  have hsum_pos : 0 < ∑ i : ι, Complex.normSq (v i) := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun i _ ↦ Complex.normSq_nonneg (v i))
      ⟨i₀, Finset.mem_univ i₀, Complex.normSq_pos.mpr hi₀⟩
  have hnorm_eq : star v ⬝ᵥ v = ((∑ i : ι, Complex.normSq (v i) : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm, Complex.mul_conj]
  rw [heig, dotProduct_smul, smul_eq_mul, mul_comm, hnorm_eq] at hpos
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hpos
  exact (mul_pos_iff_of_pos_left hsum_pos).mp hpos

variable [DecidableEq ι]

/-- Every point of the numerical range of a matrix in the Siegel upper half-space lies strictly in
the open upper half-plane `{z : ℂ | 0 < z.im}`. -/
theorem IsSiegelUpperHalf.im_mem_numericalRange_pos {C : Matrix ι ι ℂ} (hC : C.IsSiegelUpperHalf)
    {z : ℂ} (hz : z ∈ C.numericalRange) : 0 < z.im := by
  obtain ⟨x, hx, rfl⟩ := mem_numericalRange_iff_exists_dotProduct.mp hz
  exact hC.im_star_dotProduct_mulVec_pos fun h0 ↦ by simp [WithLp.ofLp_injective 2 h0] at hx

/-- If `det (α • 1 - C) = 0` for `C` in the Siegel upper half-space, then `0 < α.im`. -/
theorem IsSiegelUpperHalf.im_pos_of_det_sub_eq_zero {C : Matrix ι ι ℂ} (hC : C.IsSiegelUpperHalf)
    {α : ℂ} (hdet : (α • (1 : Matrix ι ι ℂ) - C).det = 0) : 0 < α.im := by
  obtain ⟨v, hv, hmul⟩ := exists_mulVec_eq_zero_iff.mpr hdet
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hmul
  exact hC.im_eigenvalue_pos hv hmul.symm

/-- Every root of the characteristic polynomial of a matrix in the Siegel upper half-space lies in
the open upper half-plane. -/
theorem IsSiegelUpperHalf.im_pos_of_isRoot_charpoly {C : Matrix ι ι ℂ} (hC : C.IsSiegelUpperHalf)
    {α : ℂ} (hα : C.charpoly.IsRoot α) : 0 < α.im := by
  have hdiag : (diagonal fun _ : ι ↦ α) = α • (1 : Matrix ι ι ℂ) := by
    ext i j; by_cases h : i = j <;> simp [h]
  have hdet : (α • (1 : Matrix ι ι ℂ) - C).det = 0 := by
    have hev := eval_charpoly C α; rw [hα.eq_zero] at hev; rw [← hdiag]
    simpa [Matrix.scalar_apply] using hev.symm
  exact hC.im_pos_of_det_sub_eq_zero hdet

/-- A matrix in the Siegel upper half-space has no real eigenvalues: `(r : ℂ) • 1 - C` is invertible
for every `r : ℝ`. -/
theorem IsSiegelUpperHalf.isUnit_ofReal_smul_one_sub {C : Matrix ι ι ℂ} (hC : C.IsSiegelUpperHalf)
    (r : ℝ) : IsUnit ((r : ℂ) • (1 : Matrix ι ι ℂ) - C) := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet; have hpos := hC.im_pos_of_det_sub_eq_zero hdet; simp at hpos

end SpectralLocalization

/-! ### Block-Diagonal Matrices in the Siegel Upper Half-Space -/

section BlockDiagonal

/-- A `2 × 2` block-diagonal complex matrix `fromBlocks Z₁ 0 0 Z₂` belongs to the Siegel upper
half-space iff both diagonal blocks `Z₁` and `Z₂` belong to the Siegel upper half-space. -/
theorem isSiegelUpperHalf_fromBlocks_zero_iff {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    (Z₁ : Matrix ι₁ ι₁ ℂ) (Z₂ : Matrix ι₂ ι₂ ℂ) :
    (fromBlocks Z₁ 0 0 Z₂).IsSiegelUpperHalf ↔
      Z₁.IsSiegelUpperHalf ∧ Z₂.IsSiegelUpperHalf := by
  cases nonempty_fintype ι₁; cases nonempty_fintype ι₂
  let Y₁ := Z₁.map Complex.im
  let Y₂ := Z₂.map Complex.im
  have him : (fromBlocks Z₁ 0 0 Z₂).map Complex.im = fromBlocks Y₁ 0 0 Y₂ := by
    ext i j; cases i <;> cases j <;> simp [Y₁, Y₂]
  have hsym_iff : (fromBlocks Z₁ 0 0 Z₂).IsSymm ↔ Z₁.IsSymm ∧ Z₂.IsSymm := by
    rw [IsSymm, fromBlocks_transpose, transpose_zero, fromBlocks_inj]; simp [IsSymm]
  constructor
  · intro h
    have hsym := hsym_iff.mp h.isSymm; have hpd := h.posDef_im; rw [him] at hpd
    have hpd₁ : Y₁.PosDef :=
      (show (fromBlocks Y₁ 0 0 Y₂).submatrix Sum.inl Sum.inl = Y₁ by ext i j; simp) ▸
        hpd.submatrix Sum.inl_injective
    have hpd₂ : Y₂.PosDef :=
      (show (fromBlocks Y₁ 0 0 Y₂).submatrix Sum.inr Sum.inr = Y₂ by ext i j; simp) ▸
        hpd.submatrix Sum.inr_injective
    exact ⟨isSiegelUpperHalf_iff.mpr ⟨hsym.1, hpd₁⟩, isSiegelUpperHalf_iff.mpr ⟨hsym.2, hpd₂⟩⟩
  · rintro ⟨h₁, h₂⟩
    refine isSiegelUpperHalf_iff.mpr ⟨hsym_iff.mpr ⟨h₁.isSymm, h₂.isSymm⟩, ?_⟩
    rw [him]
    have hsym_im : (fromBlocks Y₁ 0 0 Y₂).IsSymm := by
      simp only [IsSymm, fromBlocks_transpose, transpose_zero, Y₁, Y₂, h₁.isSymm_im.eq,
        h₂.isSymm_im.eq]
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hsym_im) fun x hx ↦ ?_
    have hdot : x ⬝ᵥ (fromBlocks Y₁ 0 0 Y₂ *ᵥ x) =
        (x ∘ Sum.inl) ⬝ᵥ (Y₁ *ᵥ (x ∘ Sum.inl)) + (x ∘ Sum.inr) ⬝ᵥ (Y₂ *ᵥ (x ∘ Sum.inr)) := by
      simp [dotProduct, mulVec, Fintype.sum_sum_type]
    rw [star_trivial, hdot]
    have hne : x ∘ Sum.inl ≠ 0 ∨ x ∘ Sum.inr ≠ 0 := by
      by_contra! hb
      exact hx (funext fun i ↦ by cases i with
        | inl a => exact congrFun hb.1 a | inr b => exact congrFun hb.2 b)
    rcases hne with hne₁ | hne₂
    · exact add_pos_of_pos_of_nonneg (h₁.posDef_im.dotProduct_mulVec_pos hne₁)
        (h₂.posDef_im.posSemidef.dotProduct_mulVec_nonneg _)
    · exact add_pos_of_nonneg_of_pos (h₁.posDef_im.posSemidef.dotProduct_mulVec_nonneg _)
        (h₂.posDef_im.dotProduct_mulVec_pos hne₂)

/-- A uniform block-diagonal complex matrix `blockDiagonal Z` belongs to the Siegel upper
half-space iff every diagonal block `Z k` belongs to the Siegel upper half-space. -/
theorem isSiegelUpperHalf_blockDiagonal_iff {ι κ : Type*} [Finite ι] [Finite κ]
    [DecidableEq κ] (Z : κ → Matrix ι ι ℂ) :
    (blockDiagonal Z).IsSiegelUpperHalf ↔ ∀ k, (Z k).IsSiegelUpperHalf := by
  cases nonempty_fintype ι; cases nonempty_fintype κ
  let Y : κ → Matrix ι ι ℝ := fun k ↦ (Z k).map Complex.im
  have him : (blockDiagonal Z).map Complex.im = blockDiagonal Y := by
    ext ⟨i, k⟩ ⟨j, l⟩; by_cases hkl : k = l <;> simp [Y, blockDiagonal_apply, hkl]
  have hsym_iff : (blockDiagonal Z).IsSymm ↔ ∀ k, (Z k).IsSymm :=
    ⟨fun h k ↦ by
        ext i j; simpa [blockDiagonal_apply_eq] using congrFun (congrFun h.eq (i, k)) (j, k),
      fun h ↦ by rw [IsSymm, blockDiagonal_transpose]; congr 1; exact funext fun k ↦ (h k).eq⟩
  constructor
  · intro h k
    have hpd := h.posDef_im; rw [him] at hpd
    have he : Function.Injective (fun i : ι ↦ (i, k)) := fun _ _ hij ↦ (Prod.ext_iff.mp hij).1
    have hsub : (blockDiagonal Y).submatrix (fun i ↦ (i, k)) (fun i ↦ (i, k)) = Y k := by
      ext i j; exact blockDiagonal_apply_eq Y i j k
    have hpk : (Y k).PosDef := hsub ▸ hpd.submatrix he
    exact isSiegelUpperHalf_iff.mpr ⟨hsym_iff.mp h.isSymm k, hpk⟩
  · intro h
    refine isSiegelUpperHalf_iff.mpr ⟨hsym_iff.mpr fun k ↦ (h k).isSymm, ?_⟩
    rw [him]
    have hsym_im : (blockDiagonal Y).IsSymm := by
      rw [IsSymm, blockDiagonal_transpose]; congr 1; exact funext fun k ↦ (h k).isSymm_im.eq
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hsym_im) fun x hx ↦ ?_
    have hdot : x ⬝ᵥ (blockDiagonal Y *ᵥ x) =
        ∑ k : κ, (fun i ↦ x (i, k)) ⬝ᵥ (Y k *ᵥ fun i ↦ x (i, k)) := by
      simp only [dotProduct, mulVec, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1; rw [Finset.sum_eq_single k]
      · simp [blockDiagonal_apply_eq]
      · intro l _ hlk; exact Finset.sum_eq_zero fun j _ ↦ by
          simp [blockDiagonal_apply, Ne.symm hlk]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    rw [star_trivial, hdot]
    obtain ⟨⟨i₀, k₀⟩, hik⟩ := Function.ne_iff.mp hx
    refine Finset.sum_pos' (fun k _ ↦ by
        simpa only [star_trivial] using (h k).posDef_im.posSemidef.dotProduct_mulVec_nonneg _)
      ⟨k₀, Finset.mem_univ k₀, by simpa only [star_trivial] using
        (h k₀).posDef_im.dotProduct_mulVec_pos fun h0 ↦ hik (congrFun h0 i₀)⟩

end BlockDiagonal

/-! ### Congruence, Orthogonal Similarity, and Non-Orthogonal Obstruction -/

section Congruence

private lemma map_ofReal_mul {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) :
    A.map Complex.ofReal * B.map Complex.ofReal = (A * B).map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply]

private lemma map_ofReal_one {ι : Type*} [DecidableEq ι] :
    (1 : Matrix ι ι ℝ).map Complex.ofReal = (1 : Matrix ι ι ℂ) := by
  ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

private lemma map_ofReal_inv {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ}
    (hS : IsUnit S) : (S.map Complex.ofReal)⁻¹ = S⁻¹.map Complex.ofReal :=
  inv_eq_right_inv (by rw [map_ofReal_mul, mul_nonsing_inv S ((isUnit_iff_isUnit_det S).mp hS),
    map_ofReal_one])

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Real invertible congruence invariance: for invertible real `S`, `S * C * Sᵀ` lies in the Siegel
upper half-space iff `C` does. -/
theorem IsSiegelUpperHalf.conj_ofReal_iff {S : Matrix ι ι ℝ} (hS : IsUnit S) (C : Matrix ι ι ℂ) :
    (S.map Complex.ofReal * C * (S.map Complex.ofReal)ᵀ).IsSiegelUpperHalf ↔
      C.IsSiegelUpperHalf := by
  let u : GeneralLinearGroup ι ℝ := hS.unit
  have hu : (u : Matrix ι ι ℝ) = S := hS.unit_spec
  refine ⟨fun h ↦ ?_, fun hC ↦ by
    simpa only [hu, ← transpose_map] using hC.conj_generalLinearGroup u⟩
  have h' := h.conj_generalLinearGroup u⁻¹
  have hmul : ((u⁻¹ : GeneralLinearGroup ι ℝ) : Matrix ι ι ℝ) * S = 1 := by
    rw [← hu]; exact Units.inv_mul u
  have hmulT : Sᵀ * ((u⁻¹ : GeneralLinearGroup ι ℝ) : Matrix ι ι ℝ)ᵀ = 1 := by
    rw [← transpose_mul, hmul, transpose_one]
  have hrec :
      ((u⁻¹ : GeneralLinearGroup ι ℝ) : Matrix ι ι ℝ).map Complex.ofReal *
          (S.map Complex.ofReal * C * (S.map Complex.ofReal)ᵀ) *
          ((u⁻¹ : GeneralLinearGroup ι ℝ) : Matrix ι ι ℝ)ᵀ.map Complex.ofReal = C := by
    calc _ = (((u⁻¹ : GeneralLinearGroup ι ℝ) : Matrix ι ι ℝ).map Complex.ofReal *
              S.map Complex.ofReal) * C * (Sᵀ.map Complex.ofReal *
                ((u⁻¹ : GeneralLinearGroup ι ℝ) : Matrix ι ι ℝ)ᵀ.map Complex.ofReal) := by
            simp only [transpose_map, Matrix.mul_assoc]
      _ = C := by
            rw [map_ofReal_mul, hmul, map_ofReal_one, map_ofReal_mul, hmulT, map_ofReal_one,
              Matrix.one_mul, Matrix.mul_one]
  rwa [hrec] at h'

/-- Transpose variant of real invertible congruence invariance: for invertible real `S`,
`Sᵀ * C * S` lies in the Siegel upper half-space iff `C` does. -/
theorem IsSiegelUpperHalf.conj_transpose_ofReal_iff {S : Matrix ι ι ℝ} (hS : IsUnit S)
    (C : Matrix ι ι ℂ) :
    ((S.map Complex.ofReal)ᵀ * C * S.map Complex.ofReal).IsSiegelUpperHalf ↔
      C.IsSiegelUpperHalf := by
  have hST : IsUnit Sᵀ := by
    rwa [isUnit_iff_isUnit_det, det_transpose, ← isUnit_iff_isUnit_det]
  simpa only [transpose_map, transpose_transpose] using IsSiegelUpperHalf.conj_ofReal_iff hST C

/-- Real orthogonal similarity invariance: for `Q ∈ Matrix.orthogonalGroup ι ℝ`, `Q * C * Q⁻¹` lies
in the Siegel upper half-space iff `C` does. -/
theorem IsSiegelUpperHalf.conj_orthogonal_iff {Q : Matrix ι ι ℝ}
    (hQ : Q ∈ orthogonalGroup ι ℝ) (C : Matrix ι ι ℂ) :
    (Q.map Complex.ofReal * C * (Q.map Complex.ofReal)⁻¹).IsSiegelUpperHalf ↔
      C.IsSiegelUpperHalf := by
  have hQT : Q * Qᵀ = 1 := (mem_orthogonalGroup_iff ι ℝ).mp hQ
  have hQu : IsUnit Q := by
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; exact det_ne_zero_of_right_inverse hQT
  rw [map_ofReal_inv hQu, inv_eq_right_inv hQT, transpose_map]
  exact IsSiegelUpperHalf.conj_ofReal_iff hQu C

end Congruence

/-- Non-orthogonal real similarity fails to preserve the Siegel upper half-space: with the
invertible shear `S = ![![1, 1], ![0, 1]]` and positive definite `B = ![![1, -1], ![-1, 2]]`,
`i • B` belongs to the Siegel upper half-space while `S * (i • B) * S⁻¹` does not. -/
theorem not_isSiegelUpperHalf_conj_inv_of_non_orthogonal :
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -1], ![-1, 2]]
    let τ : Matrix (Fin 2) (Fin 2) ℂ := Complex.I • B.map Complex.ofReal
    IsUnit S ∧ τ.IsSiegelUpperHalf ∧
      ¬ (S.map Complex.ofReal * τ * (S.map Complex.ofReal)⁻¹).IsSiegelUpperHalf := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
  let Sinv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -1], ![0, 1]]
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -1], ![-1, 2]]
  let τ : Matrix (Fin 2) (Fin 2) ℂ := Complex.I • B.map Complex.ofReal
  have hSSinv : S * Sinv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, Sinv, Matrix.mul_apply, Fin.sum_univ_two]
  have hSu : IsUnit S := by
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; exact det_ne_zero_of_right_inverse hSSinv
  have hBsym : B.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  have hBpd : B.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hBsym) fun x hx ↦ ?_
    have hval : x ⬝ᵥ (B *ᵥ x) = (x 0 - x 1) ^ 2 + (x 1) ^ 2 := by
      simp only [dotProduct, mulVec, Fin.sum_univ_two, B, of_apply, cons_val_zero, cons_val_one]
      ring
    rw [star_trivial, hval]
    by_cases h1 : x 1 = 0
    · have h0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i <;> assumption)
      rw [h1, sub_zero, zero_pow two_ne_zero, add_zero]; exact sq_pos_of_ne_zero h0
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)
  have hτ : τ.IsSiegelUpperHalf := by
    have hEq : τ = (0 : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal +
        Complex.I • B.map Complex.ofReal := by ext i j; simp [τ]
    rw [hEq, isSiegelUpperHalf_ofReal_add_I_smul_iff]; exact ⟨isSymm_zero, hBpd⟩
  refine ⟨hSu, hτ, fun hbad ↦ ?_⟩
  have hSinv_eq : (S.map Complex.ofReal)⁻¹ = Sinv.map Complex.ofReal := by
    rw [map_ofReal_inv hSu, inv_eq_right_inv hSSinv]
  have hprod : S.map Complex.ofReal * τ * Sinv.map Complex.ofReal =
      Complex.I • (S * B * Sinv).map Complex.ofReal := by
    simp only [τ, Matrix.mul_smul, Matrix.smul_mul, map_ofReal_mul]
  have hsym := congrFun (congrFun hbad.isSymm.eq 0) 1
  rw [hSinv_eq, hprod, transpose_apply, Matrix.smul_apply, Matrix.smul_apply, map_apply,
    map_apply] at hsym
  have h10 : (S * B * Sinv) 1 0 = -1 := by
    norm_num [S, Sinv, B, Matrix.mul_apply, Fin.sum_univ_two]
  have h01 : (S * B * Sinv) 0 1 = 1 := by
    norm_num [S, Sinv, B, Matrix.mul_apply, Fin.sum_univ_two]
  rw [h10, h01] at hsym
  have him := congrArg Complex.im hsym; norm_num at him

/-! ### Intrinsic Interior of the Real Symmetric PSD Cone -/

section PosSemidefCone

variable (ι : Type*) in
/-- The cone of real symmetric positive semidefinite `ι × ι` matrices in `Matrix ι ι ℝ`. -/
def posSemidefSet : Set (Matrix ι ι ℝ) := {A | A.PosSemidef}

variable {ι : Type*}

/-- Definitional unfolding of `Matrix.posSemidefSet`. -/
@[grind =]
theorem posSemidefSet_def : posSemidefSet ι = {A : Matrix ι ι ℝ | A.PosSemidef} := by rfl

/-- Membership characterization for `Matrix.posSemidefSet`. -/
@[simp, grind =]
theorem mem_posSemidefSet_iff {A : Matrix ι ι ℝ} : A ∈ posSemidefSet ι ↔ A.PosSemidef := by rfl

/-- The zero matrix belongs to `Matrix.posSemidefSet ι`. -/
theorem zero_mem_posSemidefSet : (0 : Matrix ι ι ℝ) ∈ posSemidefSet ι := PosSemidef.zero

/-- The identity matrix belongs to `Matrix.posSemidefSet ι`. -/
theorem one_mem_posSemidefSet [DecidableEq ι] : (1 : Matrix ι ι ℝ) ∈ posSemidefSet ι :=
  PosSemidef.one

/-- `Matrix.posSemidefSet ι` is closed under matrix addition. -/
theorem add_mem_posSemidefSet {A B : Matrix ι ι ℝ} (hA : A ∈ posSemidefSet ι)
    (hB : B ∈ posSemidefSet ι) : A + B ∈ posSemidefSet ι := hA.add hB

/-- `Matrix.posSemidefSet ι` is a cone: closed under nonnegative real scalar multiplication. -/
theorem smul_mem_posSemidefSet {A : Matrix ι ι ℝ} (hA : A ∈ posSemidefSet ι)
    {c : ℝ} (hc : 0 ≤ c) : c • A ∈ posSemidefSet ι := hA.smul hc

/-- The real positive semidefinite cone `Matrix.posSemidefSet ι` is convex over `ℝ`. -/
theorem convex_posSemidefSet : Convex ℝ (posSemidefSet ι) :=
  fun _ hA _ hB _ _ ha hb _ ↦ (hA.smul ha).add (hB.smul hb)

/-- The real positive semidefinite cone `Matrix.posSemidefSet ι` is closed in `Matrix ι ι ℝ`. -/
theorem isClosed_posSemidefSet : IsClosed (posSemidefSet ι) := isClosed_setOfPred_posSemidef

end PosSemidefCone

section PosSemidefIntrinsicInterior

private lemma dotProduct_self_pos {ι : Type*} [Fintype ι] {x : ι → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ x := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (x i))
    ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩

/-- Every real symmetric matrix `A` becomes positive definite after adding a sufficiently large
positive scalar multiple of the identity: `∃ c > 0, (A + c • 1).PosDef`. -/
theorem IsSymm.exists_pos_posDef_add_smul_one {ι : Type*} [Finite ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    ∃ c : ℝ, 0 < c ∧ (A + c • (1 : Matrix ι ι ℝ)).PosDef := by
  cases nonempty_fintype ι
  let M : ℝ := ∑ i : ι, ∑ j : ι, |A i j|
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨M + 1, by linarith, PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr (hA.add (isSymm_one.smul (M + 1)))) fun x hx ↦ ?_⟩
  rw [star_trivial, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul]
  have hxx : 0 < x ⬝ᵥ x := dotProduct_self_pos hx
  have hstep1 : |x ⬝ᵥ (A *ᵥ x)| ≤ ∑ i : ι, ∑ j : ι, |A i j| * (|x i| * |x j|) := by
    calc |x ⬝ᵥ (A *ᵥ x)| = |∑ i : ι, ∑ j : ι, x i * (A i j * x j)| := by
            simp only [dotProduct, mulVec, Finset.mul_sum]
      _ ≤ ∑ i : ι, |∑ j : ι, x i * (A i j * x j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : ι, ∑ j : ι, |x i * (A i j * x j)| :=
          Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : ι, ∑ j : ι, |A i j| * (|x i| * |x j|) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
            rw [abs_mul, abs_mul]; ring
  have hstep2 : ∀ i j : ι, |x i| * |x j| ≤ x ⬝ᵥ x := fun i j ↦ by
    have hsq : ∀ k, x k ^ 2 ≤ x ⬝ᵥ x := fun k ↦ by
      simpa only [dotProduct, sq] using
        Finset.single_le_sum (fun r _ ↦ sq_nonneg (x r)) (Finset.mem_univ k)
    have h := sq_nonneg (|x i| - |x j|); simp only [sub_sq, sq_abs] at h
    linarith [hsq i, hsq j]
  have hbound : |x ⬝ᵥ (A *ᵥ x)| ≤ M * (x ⬝ᵥ x) :=
    hstep1.trans ((Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (hstep2 i j) (abs_nonneg _)).trans_eq
        (by simp only [M, Finset.sum_mul]))
  nlinarith [neg_le_of_abs_le hbound]

variable {ι : Type*} [Finite ι]

/-- Membership in the affine span of `Matrix.posSemidefSet ι`: a real square matrix belongs to
`affineSpan ℝ (Matrix.posSemidefSet ι)` iff it is symmetric. -/
theorem mem_affineSpan_posSemidefSet_iff {A : Matrix ι ι ℝ} :
    A ∈ affineSpan ℝ (posSemidefSet ι) ↔ A.IsSymm := by
  classical
  let symSub : Submodule ℝ (Matrix ι ι ℝ) :=
    { carrier := {M | M.IsSymm}, add_mem' := fun h₁ h₂ ↦ h₁.add h₂,
      zero_mem' := isSymm_zero, smul_mem' := fun c _ h ↦ h.smul c }
  constructor
  · intro hA
    have hle : affineSpan ℝ (posSemidefSet ι) ≤ symSub.toAffineSubspace := by
      rw [affineSpan_le]; exact fun _ hM ↦ isHermitian_iff_isSymm.mp hM.isHermitian
    exact hle hA
  · intro hA
    obtain ⟨c, hc, hpd⟩ := hA.exists_pos_posDef_add_smul_one
    have h1 := subset_affineSpan ℝ (posSemidefSet ι) hpd.posSemidef
    have h2 := subset_affineSpan ℝ (posSemidefSet ι) (one_mem_posSemidefSet.smul hc.le)
    have h0 := subset_affineSpan ℝ (posSemidefSet ι) zero_mem_posSemidefSet
    simpa [vsub_eq_sub, vadd_eq_add] using
      AffineSubspace.vadd_mem_of_mem_direction (AffineSubspace.vsub_mem_direction h1 h2) h0

/-- The underlying set of the affine span of `Matrix.posSemidefSet ι` is the subspace of real
symmetric matrices. -/
theorem affineSpan_posSemidefSet_eq_isSymm :
    (affineSpan ℝ (posSemidefSet ι) : Set (Matrix ι ι ℝ)) = {A : Matrix ι ι ℝ | A.IsSymm} := by
  ext A; exact mem_affineSpan_posSemidefSet_iff

/-- The intrinsic interior of the real symmetric positive semidefinite cone is the positive
definite cone: `intrinsicInterior ℝ (Matrix.posSemidefSet ι) = {A | A.PosDef}`. -/
theorem intrinsicInterior_posSemidefSet_eq_posDef :
    intrinsicInterior ℝ (posSemidefSet ι) = {A : Matrix ι ι ℝ | A.PosDef} := by
  classical
  cases nonempty_fintype ι
  ext A; simp only [mem_intrinsicInterior, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨B, hB_aff⟩, hB_int, rfl⟩
    have hB_psd : B.PosSemidef := interior_subset hB_int
    have hB_sym : B.IsSymm := isHermitian_iff_isSymm.mp hB_psd.isHermitian
    let f : ℝ → affineSpan ℝ (posSemidefSet ι) := fun t ↦
      ⟨B - t • (1 : Matrix ι ι ℝ), mem_affineSpan_posSemidefSet_iff.mpr
        (hB_sym.sub (isSymm_one.smul t))⟩
    have hf_cont : Continuous f :=
      Continuous.subtype_mk (continuous_const.sub (continuous_id.smul continuous_const)) _
    have hf0 : f 0 = ⟨B, hB_aff⟩ := by ext i j; simp [f]
    have hnhds : ((↑) ⁻¹' posSemidefSet ι : Set (affineSpan ℝ (posSemidefSet ι))) ∈ 𝓝 (f 0) := by
      rw [hf0]; exact mem_interior_iff_mem_nhds.mp hB_int
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp ((hf_cont.tendsto 0).eventually hnhds)
    have ht_psd : (B - (δ / 2) • (1 : Matrix ι ι ℝ)).PosSemidef :=
      hball (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith)
    refine PosDef.of_dotProduct_mulVec_pos hB_psd.isHermitian fun x hx ↦ ?_
    have hnonneg : 0 ≤ x ⬝ᵥ ((B - (δ / 2) • (1 : Matrix ι ι ℝ)) *ᵥ x) := by
      simpa only [star_trivial] using ht_psd.dotProduct_mulVec_nonneg x
    rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      at hnonneg
    have hxx : 0 < x ⬝ᵥ x := dotProduct_self_pos hx
    rw [star_trivial]; nlinarith
  · intro hA
    refine ⟨⟨A, mem_affineSpan_posSemidefSet_iff.mpr (isHermitian_iff_isSymm.mp hA.isHermitian)⟩,
      ?_, rfl⟩
    let U : Set (Matrix ι ι ℝ) :=
      {M | ∀ x : ι → ℝ, x ≠ 0 → 0 < RCLike.re (star x ⬝ᵥ M *ᵥ x)}
    have hV_open : IsOpen ((Subtype.val : affineSpan ℝ (posSemidefSet ι) → Matrix ι ι ℝ) ⁻¹' U) :=
      (TauCeti.isOpen_setOfPred_re_dotProduct_pos (ι := ι) (𝕜 := ℝ)).preimage
        continuous_subtype_val
    refine mem_interior.mpr ⟨_, fun ⟨Y, hY_aff⟩ hYU ↦ ?_, hV_open, fun x hx ↦ by
        simpa only [RCLike.re_to_real] using hA.dotProduct_mulVec_pos hx⟩
    exact (PosDef.of_dotProduct_mulVec_pos
      (isHermitian_iff_isSymm.mpr (mem_affineSpan_posSemidefSet_iff.mp hY_aff))
      fun x hx ↦ by simpa only [RCLike.re_to_real] using hYU x hx).posSemidef

/-- Membership criterion for `intrinsicInterior ℝ (Matrix.posSemidefSet ι)`. -/
@[grind =]
theorem mem_intrinsicInterior_posSemidefSet_iff {A : Matrix ι ι ℝ} :
    A ∈ intrinsicInterior ℝ (posSemidefSet ι) ↔ A.PosDef := by
  rw [intrinsicInterior_posSemidefSet_eq_posDef, Set.mem_ofPred_eq]

end PosSemidefIntrinsicInterior

section PosDefOpenBall

/-- Entrywise open-ball stability of real positive definiteness: for every real positive definite
matrix `B`, there exists `ε > 0` such that every symmetric matrix `Y` satisfying
`|Y i j - B i j| < ε` for all `i, j` is positive definite. -/
theorem PosDef.exists_pos_forall_abs_sub_lt {ι : Type*} [Finite ι] {B : Matrix ι ι ℝ}
    (hB : B.PosDef) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ Y : Matrix ι ι ℝ, Y.IsSymm → (∀ i j, |Y i j - B i j| < ε) → Y.PosDef := by
  cases nonempty_fintype ι
  open scoped Matrix.Norms.Elementwise in
  have hU_open : IsOpen {M : Matrix ι ι ℝ | ∀ x : ι → ℝ, x ≠ 0 →
      0 < RCLike.re (star x ⬝ᵥ M *ᵥ x)} :=
    TauCeti.isOpen_setOfPred_re_dotProduct_pos (ι := ι) (𝕜 := ℝ)
  have hB_mem : B ∈ {M : Matrix ι ι ℝ | ∀ x : ι → ℝ, x ≠ 0 →
      0 < RCLike.re (star x ⬝ᵥ M *ᵥ x)} := fun x hx ↦ by
    simpa only [RCLike.re_to_real] using hB.dotProduct_mulVec_pos hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open B hB_mem
  refine ⟨ε, hε, fun Y hY_sym hY_near ↦ ?_⟩
  have hY_ball : Y ∈ Metric.ball B ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact (Matrix.norm_lt_iff hε).mpr fun i j ↦ by
      rw [Matrix.sub_apply, Real.norm_eq_abs]; exact hY_near i j
  exact PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hY_sym) fun x hx ↦ by
    simpa only [RCLike.re_to_real] using hball hY_ball x hx

open scoped Matrix.Norms.Elementwise in
/-- Elementwise max-norm open-ball stability of real positive definiteness. -/
theorem PosDef.exists_pos_forall_elementwise_norm_sub_lt {ι : Type*} [Fintype ι]
    {B : Matrix ι ι ℝ} (hB : B.PosDef) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ Y : Matrix ι ι ℝ, Y.IsSymm → ‖Y - B‖ < ε → Y.PosDef := by
  obtain ⟨ε, hε, h⟩ := hB.exists_pos_forall_abs_sub_lt
  exact ⟨ε, hε, fun Y hY hnorm ↦ h Y hY fun i j ↦
    calc |Y i j - B i j| = ‖(Y - B) i j‖ := by rw [Matrix.sub_apply, Real.norm_eq_abs]
      _ ≤ ‖Y - B‖ := Matrix.norm_apply_le_norm (Y - B)
      _ < ε := hnorm⟩

open scoped Matrix.Norms.L2Operator in
/-- Euclidean spectral operator-norm open-ball stability of real positive definiteness. -/
theorem PosDef.exists_pos_forall_l2_opNorm_sub_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.PosDef) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ Y : Matrix ι ι ℝ, Y.IsSymm → ‖Y - B‖ < ε → Y.PosDef := by
  obtain ⟨ε, hε, h⟩ := hB.exists_pos_forall_abs_sub_lt
  exact ⟨ε, hε, fun Y hY hnorm ↦ h Y hY fun i j ↦
    calc |Y i j - B i j| = ‖(Y - B) i j‖ := by rw [Matrix.sub_apply, Real.norm_eq_abs]
      _ ≤ ‖Y - B‖ := Matrix.norm_apply_le_l2_opNorm (Y - B) i j
      _ < ε := hnorm⟩

end PosDefOpenBall

/-! ### Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Explicit Siegel inversion witness at `A = I₂`, `B = I₂`: `I₂` is positive definite,
`I₂ + i • I₂` lies in the Siegel upper half-space, and its inverse has real part `(1 / 2) • I₂` and
imaginary part `-(1 / 2) • I₂`. -/
theorem inv_one_add_I_smul_one_fin_two :
    let I2 : Matrix (Fin 2) (Fin 2) ℝ := 1
    let C : Matrix (Fin 2) (Fin 2) ℂ := I2.map Complex.ofReal + Complex.I • I2.map Complex.ofReal
    I2.PosDef ∧ C.IsSiegelUpperHalf ∧
      C⁻¹.map Complex.re = (1 / 2 : ℝ) • I2 ∧
      C⁻¹.map Complex.im = (-(1 / 2 : ℝ)) • I2 := by
  let I2 : Matrix (Fin 2) (Fin 2) ℝ := 1
  have h2inv : (I2 + I2)⁻¹ = (1 / 2 : ℝ) • I2 := by
    refine inv_eq_right_inv ?_
    rw [← two_smul ℝ I2, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_one]
    norm_num [I2]
  refine ⟨PosDef.one, isSiegelUpperHalf_ofReal_add_I_smul_iff.mpr ⟨isSymm_one, PosDef.one⟩, ?_, ?_⟩
  · rw [map_re_inv_ofReal_add_I_smul isSymm_one PosDef.one, inv_one, Matrix.one_mul,
      Matrix.one_mul, Matrix.mul_one, h2inv]
  · rw [map_im_inv_ofReal_add_I_smul isSymm_one PosDef.one, inv_one, Matrix.one_mul,
      Matrix.mul_one, h2inv, neg_smul]

/-- Explicit Siegel inversion witness with singular real part `A = diag(1, 0)` and `B = I₂`:
`A` is not invertible, yet `Re((A + i I₂)⁻¹) = diag(1/2, 0)` and
`Im((A + i I₂)⁻¹) = diag(-1/2, -1)`. -/
theorem inv_singular_diag_add_I_smul_one_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let C : Matrix (Fin 2) (Fin 2) ℂ := A.map Complex.ofReal + Complex.I • B.map Complex.ofReal
    ¬ IsUnit A ∧ C.IsSiegelUpperHalf ∧
      C⁻¹.map Complex.re = Matrix.of ![![1 / 2, 0], ![0, 0]] ∧
      C⁻¹.map Complex.im = Matrix.of ![![-(1 / 2), 0], ![0, -1]] := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
  let B : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hAsym : A.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hAnot : ¬ IsUnit A := by
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; push Not; simp [A, det_fin_two]
  have hDinv : (B + A * B⁻¹ * A)⁻¹ = Matrix.of ![![1 / 2, 0], ![0, 1]] := by
    refine inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨hAnot, isSiegelUpperHalf_ofReal_add_I_smul_iff.mpr ⟨hAsym, PosDef.one⟩, ?_, ?_⟩
  · rw [map_re_inv_ofReal_add_I_smul hAsym PosDef.one, hDinv, inv_one, Matrix.one_mul]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [map_im_inv_ofReal_add_I_smul hAsym PosDef.one, hDinv]
    ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Non-symmetric, non-PSD `Fin 2` witness for the general complexified inversion rules:
with `A = ![![1, 1], ![0, 1]]` (not symmetric) and `B = ![![1, 0], ![0, -1]]` (not PSD),
`A`, `B`, and `C = A + i B` are invertible, `Re(C⁻¹) = (A + B A⁻¹ B)⁻¹`, and
`Im(C⁻¹) = (-B - A B⁻¹ A)⁻¹`. -/
theorem inv_nonSymm_nonPosSemidef_add_I_smul_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, -1]]
    let C : Matrix (Fin 2) (Fin 2) ℂ := A.map Complex.ofReal + Complex.I • B.map Complex.ofReal
    ¬ A.IsSymm ∧ ¬ B.PosSemidef ∧ IsUnit A ∧ IsUnit B ∧ IsUnit C ∧
      C⁻¹.map Complex.re = (A + B * A⁻¹ * B)⁻¹ ∧
      C⁻¹.map Complex.im = (-B - A * B⁻¹ * A)⁻¹ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, -1]]
  let C : Matrix (Fin 2) (Fin 2) ℂ := A.map Complex.ofReal + Complex.I • B.map Complex.ofReal
  have hAnot : ¬ A.IsSymm := fun h ↦ by
    have := congrFun (congrFun h.eq 0) 1; norm_num [A] at this
  have hBnot : ¬ B.PosSemidef := fun h ↦ by
    have := h.diag_nonneg (i := (1 : Fin 2)); norm_num [B] at this
  have hAu : IsUnit A :=
    (isUnit_iff_isUnit_det A).mpr (by rw [isUnit_iff_ne_zero]; norm_num [A, det_fin_two])
  have hBu : IsUnit B :=
    (isUnit_iff_isUnit_det B).mpr (by rw [isUnit_iff_ne_zero]; norm_num [B, det_fin_two])
  have hCu : IsUnit C := (isUnit_iff_isUnit_det C).mpr (by
    rw [isUnit_iff_ne_zero]; intro h
    have hre := congrArg Complex.re h; simp [C, A, B, det_fin_two] at hre)
  exact ⟨hAnot, hBnot, hAu, hBu, hCu, map_re_inv_ofReal_add_I_smul_of_isUnit_complex hCu hAu,
    map_im_inv_ofReal_add_I_smul_of_isUnit_complex hCu hBu⟩

/-- The rank-one orthogonal projection `![![1, 0], ![0, 0]]` belongs to
`Matrix.posSemidefSet (Fin 2)`. -/
theorem rankOneWitness_mem_posSemidefSet :
    Matrix.of ![![1, 0], ![0, (0 : ℝ)]] ∈ posSemidefSet (Fin 2) := by
  rw [mem_posSemidefSet_iff]
  have hsym : (Matrix.of ![![1, 0], ![0, (0 : ℝ)]]).IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hsym) fun x ↦ ?_
  rw [star_trivial]
  simp only [dotProduct, mulVec, Fin.sum_univ_two, of_apply, cons_val_zero, cons_val_one]
  nlinarith [sq_nonneg (x 0)]

/-- The rank-one boundary witness `![![1, 0], ![0, 0]]` does not belong to the intrinsic interior
of `Matrix.posSemidefSet (Fin 2)`. -/
theorem rankOneWitness_notMem_intrinsicInterior_posSemidefSet :
    Matrix.of ![![1, 0], ![0, (0 : ℝ)]] ∉ intrinsicInterior ℝ (posSemidefSet (Fin 2)) := by
  rw [mem_intrinsicInterior_posSemidefSet_iff]
  intro hpd; have hpos := hpd.diag_pos (i := (1 : Fin 2)); simp at hpos

end Witnesses

end Matrix
