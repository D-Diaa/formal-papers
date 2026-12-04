/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.MMatrix

import PaperLib.LinearAlgebra.Matrix.InverseMMatrix
import PaperLib.LinearAlgebra.Matrix.PerronContinuity

/-!
# Stieltjes Matrices and Symmetric Nonsingular M-Matrices

Equivalence between Stieltjes matrices (`Matrix.IsStieltjes`), symmetric nonsingular M-matrices,
and symmetric positive-definite Z-matrices, together with structural properties, diagonal
perturbation and comparison monotonicity, inverse antitonicity, Berman–Plemmons strict inverse
positivity, off-diagonal zeroing, strict diagonal dominance criteria, and `2 × 2` existence and
separation examples.

## Main results

* **Equivalence with symmetric nonsingular M-matrices**:
  `Matrix.IsNonsingularMMatrix.posDef_of_isSymm`,
  `Matrix.IsNonsingularMMatrix.isStieltjes_of_isSymm`, `Matrix.IsStieltjes.isPMatrix`,
  `Matrix.IsStieltjes.toIsNonsingularMMatrix`, `Matrix.IsStieltjes.isMMatrix`, and
  `Matrix.isStieltjes_iff_isNonsingularMMatrix_and_isSymm`.
* **Minors, diagonal perturbations, comparison, and strict inverse positivity**:
  `Matrix.IsStieltjes.principalMinor_pos`, `Matrix.IsStieltjes.det_pos`,
  `Matrix.IsStieltjes.add_diagonal`, `Matrix.IsStieltjes.of_le_of_isZMatrix_of_isSymm`,
  `Matrix.IsStieltjes.inv_anti`, and `Matrix.IsStieltjes.inv_apply_pos_of_isBlockIrreducible`.
* **Zeroing off-diagonal entries**:
  `Matrix.IsNonsingularMMatrix.of_zeroOffDiag` and `Matrix.IsStieltjes.of_zeroOffDiag`.
* **Strict diagonal dominance criteria**:
  `Matrix.isNonsingularMMatrix_of_isZMatrix_of_isStrictlyRowDiagDominant`,
  `Matrix.isNonsingularMMatrix_of_isZMatrix_of_isStrictlyColDiagDominant`, and
  `Matrix.isStieltjes_of_isSymm_of_isZMatrix_of_isStrictlyRowDiagDominant`.
* **`Fin 2` existence and separation examples**:
  `Matrix.exists_isStieltjes_fin_two`,
  `Matrix.exists_isNonsingularMMatrix_not_isStieltjes_fin_two`, and
  `Matrix.exists_isSymm_isZMatrix_not_isStieltjes_fin_two`.

## References

* A. Berman and R. J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*, Classics in
  Applied Mathematics 9, Society for Industrial and Applied Mathematics, 1994,
  `doi:10.1137/1.9781611971262`, ISBN 978-0-89871-321-3.
* R. S. Varga, *Matrix Iterative Analysis*, 2nd ed., Springer Series in Computational Mathematics
  27, Springer, 2000, `doi:10.1007/978-3-642-05156-2`, ISBN 978-3-642-05154-8.

## Tags

Stieltjes matrix, M-matrix, Z-matrix, P-matrix, positive definite, inverse positivity
-/

public section

open scoped Matrix

namespace Matrix

/-! ### 1. Equivalence of Stieltjes matrices and symmetric nonsingular M-matrices -/

section Equivalence

/-- Every symmetric real nonsingular M-matrix is positive definite. -/
theorem IsNonsingularMMatrix.posDef_of_isSymm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsNonsingularMMatrix) (hsym : A.IsSymm) : A.PosDef := by
  obtain ⟨α, N, _, _, hρ, hEq⟩ := hA
  have hHerm : A.IsHermitian := isHermitian_iff_isSymm.mpr hsym
  rw [hHerm.posDef_iff_eigenvalues_pos]
  intro i
  let v : ι → ℝ := ⇑(hHerm.eigenvectorBasis i)
  have hv_ne : v ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.2 <| hHerm.eigenvectorBasis.orthonormal.ne_zero i
  have hNv : N *ᵥ v = (α - hHerm.eigenvalues i) • v := by
    have hN_eq : N = α • (1 : Matrix ι ι ℝ) - A := by rw [hEq, sub_sub_cancel]
    rw [hN_eq, sub_mulVec, smul_mulVec, one_mulVec, hHerm.mulVec_eigenvectorBasis i, sub_smul]
  have hle : α - hHerm.eigenvalues i ≤ perronRoot N := le_perronRoot_of_mulVec_eq_smul hv_ne hNv
  linarith

/-- Every symmetric real nonsingular M-matrix is a Stieltjes matrix. -/
theorem IsNonsingularMMatrix.isStieltjes_of_isSymm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsNonsingularMMatrix) (hsym : A.IsSymm) : A.IsStieltjes :=
  isStieltjes_iff_posDef.mpr ⟨hA.isZMatrix, hA.posDef_of_isSymm hsym⟩

/-- Every Stieltjes matrix over a strictly ordered commutative ring is a P-matrix. -/
theorem IsStieltjes.isPMatrix {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [PartialOrder R] [IsStrictOrderedRing R] [PosMulReflectLT R]
    {A : Matrix ι ι R} (hA : A.IsStieltjes) : A.IsPMatrix := by
  let _ : StarRing R :=
    { star := id
      star_involutive := fun _ ↦ rfl
      star_mul := mul_comm
      star_add := fun _ _ ↦ rfl }
  let _ : TrivialStar R := ⟨fun _ ↦ rfl⟩
  exact isPMatrix_of_posDef hA.posDef

/-- Every real Stieltjes matrix is a nonsingular M-matrix. -/
theorem IsStieltjes.toIsNonsingularMMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsStieltjes) : A.IsNonsingularMMatrix :=
  isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr ⟨hA.isZMatrix, hA.isPMatrix⟩

/-- Every real Stieltjes matrix is an M-matrix. -/
theorem IsStieltjes.isMMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsStieltjes) : A.IsMMatrix :=
  hA.toIsNonsingularMMatrix.isMMatrix

/-- A real square matrix is a Stieltjes matrix if and only if it is both a nonsingular M-matrix
and symmetric. -/
theorem isStieltjes_iff_isNonsingularMMatrix_and_isSymm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} : A.IsStieltjes ↔ A.IsNonsingularMMatrix ∧ A.IsSymm :=
  ⟨fun h ↦ ⟨h.toIsNonsingularMMatrix, h.isSymm⟩,
    fun ⟨hns, hsym⟩ ↦ hns.isStieltjes_of_isSymm hsym⟩

end Equivalence

/-! ### 2. Minors, diagonal perturbations, comparison, and strict inverse positivity -/

section Structure

/-- Every finite principal minor of a Stieltjes matrix is strictly positive. -/
theorem IsStieltjes.principalMinor_pos {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [PartialOrder R] [IsStrictOrderedRing R] [PosMulReflectLT R]
    {A : Matrix ι ι R} (hA : A.IsStieltjes) (s : Finset ι) : 0 < A.principalMinor s := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · exact hA.isPMatrix.principalMinor_pos hs

/-- Every Stieltjes matrix over a strictly ordered commutative ring has strictly positive
determinant. -/
theorem IsStieltjes.det_pos {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [PartialOrder R] [IsStrictOrderedRing R] [PosMulReflectLT R]
    {A : Matrix ι ι R} (hA : A.IsStieltjes) : 0 < A.det :=
  hA.isPMatrix.det_pos

/-- Adding any nonnegative diagonal matrix to a Stieltjes matrix preserves the Stieltjes
property. -/
theorem IsStieltjes.add_diagonal {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [LinearOrder R] [IsOrderedRing R]
    {A : Matrix ι ι R} (hA : A.IsStieltjes) {d : ι → R} (hd : ∀ i, 0 ≤ d i) :
    (A + diagonal d).IsStieltjes := by
  refine isStieltjes_iff.mpr ⟨hA.isSymm.add (isSymm_diagonal d),
    hA.isZMatrix.add (isZMatrix_diagonal d), fun x hx ↦ ?_⟩
  have hdiag : 0 ≤ x ⬝ᵥ (diagonal d) *ᵥ x := by
    simp only [dotProduct, mulVec_diagonal]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [mul_left_comm]
    exact mul_nonneg (hd i) (mul_self_nonneg (x i))
  rw [add_mulVec, dotProduct_add]
  exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos hx) hdiag

/-- **Comparison monotonicity for Stieltjes matrices**: if `M₁` is a Stieltjes matrix, `M₂` is a
symmetric Z-matrix, and `M₁ ≤ M₂` entrywise, then `M₂` is also a Stieltjes matrix. -/
theorem IsStieltjes.of_le_of_isZMatrix_of_isSymm {ι R : Type*} [Fintype ι]
    [CommRing R] [LinearOrder R] [IsOrderedRing R] {M₁ M₂ : Matrix ι ι R}
    (hM₁ : M₁.IsStieltjes) (hM₂_symm : M₂.IsSymm) (hM₂_Z : M₂.IsZMatrix)
    (hle : ∀ i j, M₁ i j ≤ M₂ i j) : M₂.IsStieltjes := by
  classical
  refine isStieltjes_iff.mpr ⟨hM₂_symm, hM₂_Z, fun x hx ↦ ?_⟩
  let y : ι → R := fun i ↦ |x i|
  have hy_ne : y ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact Function.ne_iff.mpr ⟨i, by simpa [y] using hi⟩
  have h1 : 0 < y ⬝ᵥ M₁ *ᵥ y := hM₁.dotProduct_mulVec_pos hy_ne
  have h2 : y ⬝ᵥ M₁ *ᵥ y ≤ y ⬝ᵥ M₂ *ᵥ y := by
    simp only [dotProduct, mulVec]
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg (x i))
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hle i j) (abs_nonneg (x j))
  have h3 : y ⬝ᵥ M₂ *ᵥ y ≤ x ⬝ᵥ M₂ *ᵥ x := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij
      have hsq : |x i| * (M₂ i i * |x i|) = x i * (M₂ i i * x i) := by
        calc |x i| * (M₂ i i * |x i|) = M₂ i i * (|x i| * |x i|) := by ring
          _ = M₂ i i * (x i * x i) := by rw [← abs_mul, abs_mul_self]
          _ = x i * (M₂ i i * x i) := by ring
      exact hsq.le
    · have hmul : M₂ i j * (|x i| * |x j|) ≤ M₂ i j * (x i * x j) :=
        mul_le_mul_of_nonpos_left (by rw [← abs_mul]; exact le_abs_self (x i * x j))
          (hM₂_Z.offDiag_nonpos hij)
      calc |x i| * (M₂ i j * |x j|) = M₂ i j * (|x i| * |x j|) := by ring
        _ ≤ M₂ i j * (x i * x j) := hmul
        _ = x i * (M₂ i j * x j) := by ring
  exact h1.trans_le (h2.trans h3)

/-- **Inverse antitonicity for Stieltjes matrices**: if `M₁` is a Stieltjes matrix, `M₂` is a
symmetric Z-matrix, and `M₁ ≤ M₂` entrywise, then `M₂⁻¹ ≤ M₁⁻¹` entrywise. -/
theorem IsStieltjes.inv_anti {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] {M₁ M₂ : Matrix ι ι K}
    (hM₁ : M₁.IsStieltjes) (hM₂_symm : M₂.IsSymm) (hM₂_Z : M₂.IsZMatrix)
    (hle : ∀ i j, M₁ i j ≤ M₂ i j) (i j : ι) : M₂⁻¹ i j ≤ M₁⁻¹ i j := by
  have hM₂ : M₂.IsStieltjes := hM₁.of_le_of_isZMatrix_of_isSymm hM₂_symm hM₂_Z hle
  have hdiff_eq : M₁⁻¹ - M₂⁻¹ = M₂⁻¹ * (M₂ - M₁) * M₁⁻¹ := by
    rw [Matrix.mul_sub, Matrix.nonsing_inv_mul M₂ hM₂.det_ne_zero.isUnit, Matrix.sub_mul,
      Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv M₁ hM₁.det_ne_zero.isUnit,
      Matrix.mul_one]
  have hsub_nn : (M₂ - M₁).IsEntrywiseNonneg := fun a b ↦ sub_nonneg.mpr (hle a b)
  have hinv₁_nn : M₁⁻¹.IsEntrywiseNonneg := fun a b ↦ hM₁.inv_apply_nonneg a b
  have hinv₂_nn : M₂⁻¹.IsEntrywiseNonneg := fun a b ↦ hM₂.inv_apply_nonneg a b
  have hprod_nn : (M₂⁻¹ * (M₂ - M₁) * M₁⁻¹).IsEntrywiseNonneg :=
    (hinv₂_nn.mul hsub_nn).mul hinv₁_nn
  have hnn : 0 ≤ (M₁⁻¹ - M₂⁻¹) i j := by
    rw [hdiff_eq]
    exact hprod_nn.apply i j
  exact sub_nonneg.mp hnn

/-- Every block-irreducible Stieltjes matrix over a strictly ordered field has strictly positive
inverse entries everywhere (`0 < A⁻¹ i j`). -/
theorem IsStieltjes.inv_apply_pos_of_isBlockIrreducible {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] {A : Matrix ι ι K}
    (hA : A.IsStieltjes) (hirr : A.IsBlockIrreducible) (i j : ι) : 0 < A⁻¹ i j := by
  -- Step 1: Collect strictly positive entries in column `j` of `A⁻¹`.
  let s : Finset ι := Finset.univ.filter fun k ↦ 0 < A⁻¹ k j
  have hj_mem : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hA.inv_diag_pos j⟩
  have hs_ne : s.Nonempty := ⟨j, hj_mem⟩
  by_cases hsu : s = Finset.univ
  · have hi_mem : i ∈ s := by rw [hsu]; exact Finset.mem_univ i
    exact (Finset.mem_filter.mp hi_mem).2
  · -- Step 2: Any proper nonempty `s` induces a zero off-diagonal block in `A` via `A * A⁻¹ = 1`.
    exfalso
    apply hirr.not_isBlockReducible
    refine ⟨s, hs_ne, hsu, fun a ha k hk ↦ ?_⟩
    have haj : a ≠ j := fun h ↦ ha (h ▸ hj_mem)
    have hprod : (A * A⁻¹) a j = 0 := by
      rw [Matrix.mul_nonsing_inv A hA.det_ne_zero.isUnit, Matrix.one_apply_ne haj]
    have hsum_s : ∑ l ∈ s, A a l * A⁻¹ l j = 0 := by
      rw [Matrix.mul_apply, ← Finset.sum_add_sum_compl s] at hprod
      have hcompl : ∑ l ∈ sᶜ, A a l * A⁻¹ l j = 0 := Finset.sum_eq_zero fun l hl ↦ by
        have hl_not : l ∉ s := Finset.mem_compl.mp hl
        have hl0 : A⁻¹ l j = 0 :=
          le_antisymm
            (not_lt.mp fun hlt ↦ hl_not (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hlt⟩))
            (hA.inv_apply_nonneg l j)
        rw [hl0, mul_zero]
      linarith
    have hnonpos : ∀ l ∈ s, A a l * A⁻¹ l j ≤ 0 := fun l hl ↦ by
      have hal : a ≠ l := fun h ↦ ha (h ▸ hl)
      have hl_pos : 0 < A⁻¹ l j := (Finset.mem_filter.mp hl).2
      exact mul_nonpos_of_nonpos_of_nonneg (hA.isZMatrix.offDiag_nonpos hal) hl_pos.le
    have hk_term : A a k * A⁻¹ k j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonpos hnonpos).mp hsum_s k hk
    have hk_pos : 0 < A⁻¹ k j := (Finset.mem_filter.mp hk).2
    exact (mul_eq_zero.mp hk_term).resolve_right hk_pos.ne'

end Structure

/-! ### 3. Zeroing off-diagonal entries -/

section ZeroOffDiag

private lemma isZMatrix_of_zeroOffDiag {ι R : Type*} [DecidableEq ι] [Preorder R] [Zero R]
    {A B : Matrix ι ι R} (hA : A.IsZMatrix) {S : ι → ι → Prop} [DecidableRel S]
    (hB : ∀ i j, B i j = if i ≠ j ∧ S i j then 0 else A i j) : B.IsZMatrix := by
  rw [isZMatrix_iff]
  intro i j hij
  rw [hB i j]
  split_ifs
  · exact le_rfl
  · exact hA.offDiag_nonpos hij

private lemma le_of_zeroOffDiag {ι R : Type*} [DecidableEq ι] [Preorder R] [Zero R]
    {A B : Matrix ι ι R} (hA : A.IsZMatrix) {S : ι → ι → Prop} [DecidableRel S]
    (hB : ∀ i j, B i j = if i ≠ j ∧ S i j then 0 else A i j) (i j : ι) : A i j ≤ B i j := by
  rw [hB i j]
  split_ifs with h
  · exact hA.offDiag_nonpos h.1
  · exact le_rfl

/-- Zeroing any subset of off-diagonal entries of a nonsingular M-matrix produces a nonsingular
M-matrix. -/
theorem IsNonsingularMMatrix.of_zeroOffDiag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.IsNonsingularMMatrix) {S : ι → ι → Prop} [DecidableRel S]
    (hB : ∀ i j, B i j = if i ≠ j ∧ S i j then 0 else A i j) :
    B.IsNonsingularMMatrix :=
  hA.of_le_of_isZMatrix (isZMatrix_of_zeroOffDiag hA.isZMatrix hB)
    (le_of_zeroOffDiag hA.isZMatrix hB)

/-- Zeroing a symmetric subset of off-diagonal entries (`S i j ↔ S j i`) of a Stieltjes matrix
produces a Stieltjes matrix. -/
theorem IsStieltjes.of_zeroOffDiag {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [LinearOrder R] [IsOrderedRing R] {A B : Matrix ι ι R}
    (hA : A.IsStieltjes) {S : ι → ι → Prop} [DecidableRel S]
    (hS : ∀ i j, S i j ↔ S j i)
    (hB : ∀ i j, B i j = if i ≠ j ∧ S i j then 0 else A i j) :
    B.IsStieltjes := by
  have hBsymm : B.IsSymm := by
    ext i j
    rw [transpose_apply, hB j i, hB i j]
    by_cases hij : i ≠ j ∧ S i j
    · have hji : j ≠ i ∧ S j i := ⟨hij.1.symm, (hS i j).mp hij.2⟩
      simp [hij.1, hij.2, hji.1, hji.2]
    · have hji : ¬ (j ≠ i ∧ S j i) := fun ⟨h1, h2⟩ ↦ hij ⟨h1.symm, (hS j i).mp h2⟩
      simp [hij, hji, hA.isSymm.apply i j]
  exact hA.of_le_of_isZMatrix_of_isSymm hBsymm (isZMatrix_of_zeroOffDiag hA.isZMatrix hB)
    (le_of_zeroOffDiag hA.isZMatrix hB)

end ZeroOffDiag

/-! ### 4. Strict diagonal dominance criteria -/

section DiagDominant

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every strictly row diagonally dominant real Z-matrix with positive diagonal is a nonsingular
M-matrix. -/
theorem isNonsingularMMatrix_of_isZMatrix_of_isStrictlyRowDiagDominant {A : Matrix ι ι ℝ}
    (hZ : A.IsZMatrix) (hdom : A.IsStrictlyRowDiagDominant) (hdiag : ∀ i, 0 < A i i) :
    A.IsNonsingularMMatrix :=
  isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
    ⟨hZ, isPMatrix_of_isStrictlyRowDiagDominant_of_diag_pos hdom hdiag⟩

/-- Every strictly column diagonally dominant real Z-matrix with positive diagonal is a
nonsingular M-matrix. -/
theorem isNonsingularMMatrix_of_isZMatrix_of_isStrictlyColDiagDominant {A : Matrix ι ι ℝ}
    (hZ : A.IsZMatrix) (hdom : A.IsStrictlyColDiagDominant) (hdiag : ∀ i, 0 < A i i) :
    A.IsNonsingularMMatrix :=
  isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
    ⟨hZ, isPMatrix_of_isStrictlyColDiagDominant_of_diag_pos hdom hdiag⟩

/-- Every symmetric strictly row diagonally dominant real Z-matrix with positive diagonal is a
Stieltjes matrix. -/
theorem isStieltjes_of_isSymm_of_isZMatrix_of_isStrictlyRowDiagDominant {A : Matrix ι ι ℝ}
    (hsym : A.IsSymm) (hZ : A.IsZMatrix) (hdom : A.IsStrictlyRowDiagDominant)
    (hdiag : ∀ i, 0 < A i i) : A.IsStieltjes :=
  have hns : A.IsNonsingularMMatrix :=
    isNonsingularMMatrix_of_isZMatrix_of_isStrictlyRowDiagDominant hZ hdom hdiag
  hns.isStieltjes_of_isSymm hsym

end DiagDominant

/-! ### 5. `Fin 2` existence and separation examples -/

section Witnesses

private lemma fin_two_proper_nonempty_eq_aux {s : Finset (Fin 2)} (hs : s.Nonempty)
    (hs_ne : s ≠ Finset.univ) : s = {0} ∨ s = {1} := by
  have hcard : s.card < 2 := by simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hs_ne)
  have hpos : 0 < s.card := Finset.card_pos.mpr hs
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (by omega : s.card = 1)
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- There exists a `2 × 2` real Stieltjes matrix (hence a positive-definite nonsingular M-matrix)
whose inverse has strictly positive entries everywhere (witnessed by `![![2, -1], ![-1, 2]]`). -/
theorem exists_isStieltjes_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsStieltjes ∧ A.IsNonsingularMMatrix ∧ A.PosDef ∧
        ∀ i j : Fin 2, 0 < A⁻¹ i j := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), -1], ![-1, 2]]
  have hsym : A.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A]
  have hZ : A.IsZMatrix := by
    rw [isZMatrix_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num [A]
  have hdom : A.IsStrictlyRowDiagDominant := by
    intro i
    fin_cases i <;>
      simp [offDiagRowSum_def, Fin.sum_univ_two, A, Real.norm_eq_abs]
  have hdiag : ∀ i : Fin 2, 0 < A i i := fun i ↦ by fin_cases i <;> norm_num [A]
  have hSt : A.IsStieltjes :=
    isStieltjes_of_isSymm_of_isZMatrix_of_isStrictlyRowDiagDominant hsym hZ hdom hdiag
  have hbirr : A.IsBlockIrreducible := by
    refine ⟨inferInstance, fun ⟨s, hs, hs_ne, hzero⟩ ↦ ?_⟩
    rcases fin_two_proper_nonempty_eq_aux hs hs_ne with rfl | rfl
    · have := hzero 1 (by decide) 0 (by decide)
      norm_num [A] at this
    · have := hzero 0 (by decide) 1 (by decide)
      norm_num [A] at this
  exact ⟨A, hSt, hSt.toIsNonsingularMMatrix, hSt.posDef,
    hSt.inv_apply_pos_of_isBlockIrreducible hbirr⟩

/-- There exists a `2 × 2` real nonsingular M-matrix that is not symmetric, hence not a Stieltjes
matrix (witnessed by the upper-triangular matrix `![![1, -1], ![0, 1]]`). -/
theorem exists_isNonsingularMMatrix_not_isStieltjes_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsNonsingularMMatrix ∧ ¬ A.IsSymm ∧ ¬ A.IsStieltjes := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), -1], ![0, 1]]
  have hZ : A.IsZMatrix := by
    rw [isZMatrix_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num [A]
  have hP : A.IsPMatrix := by
    rw [isPMatrix_iff]
    intro s hs
    by_cases hsu : s = Finset.univ
    · subst hsu
      rw [principalMinor_univ, det_fin_two]
      norm_num [A]
    · rcases fin_two_proper_nonempty_eq_aux hs hsu with rfl | rfl <;>
        simp [principalMinor_singleton, A]
  have hns : A.IsNonsingularMMatrix := isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr ⟨hZ, hP⟩
  have hnot_sym : ¬ A.IsSymm := fun h ↦ by
    have h01 := h.apply 0 1
    norm_num [A] at h01
  exact ⟨A, hns, hnot_sym, fun hSt ↦ hnot_sym hSt.isSymm⟩

/-- There exists a `2 × 2` real symmetric Z-matrix that is an M-matrix, yet neither a nonsingular
M-matrix nor a Stieltjes matrix (witnessed by the singular Laplacian `![![1, -1], ![-1, 1]]`). -/
theorem exists_isSymm_isZMatrix_not_isStieltjes_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsSymm ∧ A.IsZMatrix ∧ A.IsMMatrix ∧
        ¬ A.IsNonsingularMMatrix ∧ ¬ A.IsStieltjes := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), -1], ![-1, 1]]
  have hsym : A.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A]
  have hZ : A.IsZMatrix := by
    rw [isZMatrix_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num [A]
  have hker : A *ᵥ ![1, 1] = 0 := by
    ext i
    fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two]
  have hpos : ∀ i : Fin 2, 0 < (![(1 : ℝ), 1] : Fin 2 → ℝ) i := fun i ↦ by
    fin_cases i <;> norm_num
  have hM : A.IsMMatrix := hZ.isMMatrix_of_exists_pos_mulVec_eq_zero ⟨![1, 1], hpos, hker⟩
  have hdet : A.det = 0 := by
    rw [det_fin_two]
    norm_num [A]
  exact ⟨A, hsym, hZ, hM, fun hns ↦ hns.det_ne_zero hdet, fun hSt ↦ hSt.det_ne_zero hdet⟩

end Witnesses

end Matrix
