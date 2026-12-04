module

public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.LinearAlgebra.Matrix.HMatrix
public import PaperLib.LinearAlgebra.Matrix.InverseMMatrix
public import Mathlib.Algebra.Order.Star.Real

/-!
# Entrywise Diagonal Dominance of Inverses and Pseudoinverses

For any invertible row-diagonally dominant matrix `A : Matrix n n K` over a normed field,
every column of `A⁻¹` attains its maximum modulus on the diagonal: `‖A⁻¹ i j‖ ≤ ‖A⁻¹ j j‖`
for all `i, j : n` (Willoughby, *Linear Algebra Appl.* 18 (1977), 75–94; Horn & Johnson,
*Matrix Analysis*, 2nd ed., Cambridge University Press, 2012, Problem 2.5.P32). Consequently,
every diagonal entry of `A⁻¹` is nonzero, off-diagonal inverse entries satisfy the sharper
row-sum bound `‖A i i‖ * ‖A⁻¹ i j‖ ≤ A.offDiagRowSum i * ‖A⁻¹ j j‖`, and strict row dominance
at row `i` forces strict off-diagonal decay `‖A⁻¹ i j‖ < ‖A⁻¹ j j‖` (`i ≠ j`).

This module develops:
1. Reindexing equivariance and block-diagonal formulas for Moore–Penrose `{1,2,3,4}`-inverses
   and `Matrix.pinv` (Ben-Israel & Greville, *Generalized Inverses*, 2nd ed., Springer, 2003).
2. Willoughby's entrywise column-diagonal dominance inequalities for `A⁻¹` under weak and
   strict row diagonal dominance, dual row-diagonal dominance inequalities under column
   diagonal dominance, and corresponding bounds for `Matrix.pinv` over `RCLike` scalars.
3. The real `Z`-matrix bridge: every invertible row- or column-diagonally dominant real
   `Z`-matrix with nonnegative diagonal is a nonsingular `M`-matrix, so `A⁻¹` (and `A.pinv`)
   is entrywise nonnegative and column- or row-diagonal-dominant entrywise.
4. Concrete `2 × 2` and `3 × 3` separation and sharpness witnesses under standard Lean axioms.

## Main declarations

* `Matrix.IsMoorePenroseInverse.submatrix_equiv`, `Matrix.pinv_submatrix_equiv`,
  `Matrix.IsMoorePenroseInverse.fromBlocks_zero_offDiag`, `Matrix.pinv_fromBlocks_zero_offDiag`.
* `Matrix.IsRowDiagDominant.norm_inv_le_diag`, `Matrix.IsRowDiagDominant.diag_inv_ne_zero`,
  `Matrix.IsRowDiagDominant.norm_diag_inv_pos`,
  `Matrix.IsRowDiagDominant.norm_diag_mul_inv_le_offDiagRowSum`,
  `Matrix.IsRowDiagDominant.norm_inv_lt_diag_of_offDiagRowSum_lt`,
  `Matrix.IsStrictlyRowDiagDominant.norm_inv_lt_diag`.
* `Matrix.IsColDiagDominant.norm_inv_le_diag`, `Matrix.IsColDiagDominant.diag_inv_ne_zero`,
  `Matrix.IsColDiagDominant.norm_diag_inv_pos`,
  `Matrix.IsColDiagDominant.norm_diag_mul_inv_le_offDiagColSum`,
  `Matrix.IsColDiagDominant.norm_inv_lt_diag_of_offDiagColSum_lt`,
  `Matrix.IsStrictlyColDiagDominant.norm_inv_lt_diag`,
  `Matrix.IsRowDiagDominant.norm_pinv_le_diag`, `Matrix.IsColDiagDominant.norm_pinv_le_diag`,
  `Matrix.IsStrictlyRowDiagDominant.norm_pinv_lt_diag`,
  `Matrix.IsStrictlyColDiagDominant.norm_pinv_lt_diag`.
* `Matrix.IsZMatrix.isNonsingularMMatrix_of_isRowDiagDominant_of_isUnit`,
  `Matrix.IsZMatrix.isNonsingularMMatrix_of_isColDiagDominant_of_isUnit`,
  `Matrix.IsZMatrix.inv_nonneg_and_le_diag_of_isRowDiagDominant_of_isUnit`,
  `Matrix.IsZMatrix.inv_nonneg_and_le_diag_of_isColDiagDominant_of_isUnit`,
  `Matrix.IsZMatrix.pinv_nonneg_and_le_diag_of_isRowDiagDominant_of_isUnit`,
  `Matrix.IsZMatrix.pinv_nonneg_and_le_diag_of_isColDiagDominant_of_isUnit`.
* `Matrix.exists_isRowDiagDominant_isUnit_not_isHMatrix_fin_two`,
  `Matrix.exists_isNonsingularMMatrix_isRowDiagDominant_inv_not_diagDominant_fin_three`.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace Matrix

/-! ### 1. Moore–Penrose pseudoinverse equivariance and block-diagonal formulas -/

section PinvEquivarianceSemiring

variable {m n m' n' p q R : Type*} [Semiring R] [StarRing R]
  [Fintype m] [Fintype n] [Fintype m'] [Fintype n'] [Fintype p] [Fintype q]

/-- Reindexing rows along `e₁ : m' ≃ m` and columns along `e₂ : n' ≃ n` preserves the four
Penrose equations for a Moore–Penrose `{1,2,3,4}`-inverse. -/
theorem IsMoorePenroseInverse.submatrix_equiv {A : Matrix m n R} {G : Matrix n m R}
    (h : IsMoorePenroseInverse A G) (e₁ : m' ≃ m) (e₂ : n' ≃ n) :
    IsMoorePenroseInverse (A.submatrix e₁ e₂) (G.submatrix e₂ e₁) := by
  rcases isMoorePenroseInverse_iff.mp h with ⟨hAGA, hGAG, hAG, hGA⟩
  refine isMoorePenroseInverse_iff.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [submatrix_mul_equiv, submatrix_mul_equiv, hAGA]
  · rw [submatrix_mul_equiv, submatrix_mul_equiv, hGAG]
  · rw [IsHermitian, submatrix_mul_equiv, conjTranspose_submatrix, hAG.eq]
  · rw [IsHermitian, submatrix_mul_equiv, conjTranspose_submatrix, hGA.eq]

/-- Direct-sum block-diagonal matrices preserve the Moore–Penrose `{1,2,3,4}`-inverse relation. -/
theorem IsMoorePenroseInverse.fromBlocks_zero_offDiag {A : Matrix m n R} {G : Matrix n m R}
    {B : Matrix p q R} {H : Matrix q p R}
    (hA : IsMoorePenroseInverse A G) (hB : IsMoorePenroseInverse B H) :
    IsMoorePenroseInverse (fromBlocks A 0 0 B) (fromBlocks G 0 0 H) := by
  rcases isMoorePenroseInverse_iff.mp hA with ⟨hAGA, hGAG, hAG, hGA⟩
  rcases isMoorePenroseInverse_iff.mp hB with ⟨hBHB, hHBH, hBH, hHB⟩
  refine isMoorePenroseInverse_iff.mpr ⟨?_, ?_, ?_, ?_⟩
  · simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      hAGA, hBHB]
  · simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      hGAG, hHBH]
  · rw [IsHermitian, fromBlocks_multiply, fromBlocks_conjTranspose]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, conjTranspose_zero,
      hAG.eq, hBH.eq]
  · rw [IsHermitian, fromBlocks_multiply, fromBlocks_conjTranspose]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, conjTranspose_zero,
      hGA.eq, hHB.eq]

end PinvEquivarianceSemiring

section PinvEquivarianceField

variable {m n m' n' p q R : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m] [Fintype n] [Fintype m'] [Fintype n'] [Fintype p] [Fintype q]

/-- Reindexing rows along `e₁ : m' ≃ m` and columns along `e₂ : n' ≃ n` commutes with the
canonical Moore–Penrose pseudoinverse `Matrix.pinv` (swapping row and column equivalences). -/
theorem pinv_submatrix_equiv (A : Matrix m n R) (e₁ : m' ≃ m) (e₂ : n' ≃ n) :
    (A.submatrix e₁ e₂).pinv = A.pinv.submatrix e₂ e₁ :=
  pinv_eq_iff_isMoorePenroseInverse.mpr ((isMoorePenroseInverse_pinv A).submatrix_equiv e₁ e₂)

/-- The Moore–Penrose pseudoinverse of a block-diagonal matrix `fromBlocks A 0 0 B` is the
block-diagonal matrix `fromBlocks A.pinv 0 0 B.pinv` of the block pseudoinverses. -/
theorem pinv_fromBlocks_zero_offDiag (A : Matrix m n R) (B : Matrix p q R) :
    (fromBlocks A 0 0 B).pinv = fromBlocks A.pinv 0 0 B.pinv :=
  pinv_eq_iff_isMoorePenroseInverse.mpr
    ((isMoorePenroseInverse_pinv A).fromBlocks_zero_offDiag (isMoorePenroseInverse_pinv B))

end PinvEquivarianceField

/-! ### 2. Entrywise diagonal dominance of `A⁻¹` and `A.pinv` -/

section PrivateHelpers

private lemma isUnit_transpose_of_isUnit {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {A : Matrix n n R} (hu : IsUnit A) : IsUnit Aᵀ :=
  Aᵀ.isUnit_iff_isUnit_det.mpr (by rw [det_transpose]; exact A.isUnit_iff_isUnit_det.mp hu)

/-- If rows in `S : Finset n` vanish outside `S` (`A m k = 0` for `m ∈ S`, `k ∉ S`) and the
principal submatrix `A.submatrix Subtype.val Subtype.val` kills a nonzero vector `g : S → K`,
then `A` is not a unit in `Matrix n n K`. -/
private lemma not_isUnit_of_submatrix_mulVec_eq_zero {n K : Type*} [Fintype n] [DecidableEq n]
    [Field K] {A : Matrix n n K} {S : Finset n} (hzero : ∀ m ∈ S, ∀ k ∉ S, A m k = 0)
    {g : S → K} (hg_ne : g ≠ 0)
    (hg_ker : (A.submatrix (Subtype.val : S → n) Subtype.val) *ᵥ g = 0) :
    ¬ IsUnit A := by
  let A_S : Matrix S S K := A.submatrix Subtype.val Subtype.val
  have hnot_inj : ¬ Function.Injective A_S.mulVec := fun hinj ↦
    hg_ne (hinj (by rw [hg_ker, mulVec_zero]))
  have hnot_unit_S : ¬ IsUnit A_S := mt mulVec_injective_iff_isUnit.mpr hnot_inj
  have hnot_unit_ST : ¬ IsUnit A_Sᵀ := fun huT ↦
    hnot_unit_S (by simpa only [transpose_transpose] using isUnit_transpose_of_isUnit huT)
  obtain ⟨u₁, u₂, hu_eq, hu_ne⟩ :=
    Function.not_injective_iff.mp (mt mulVec_injective_iff_isUnit.mp hnot_unit_ST)
  let u_S : S → K := u₁ - u₂
  have huS_ne : u_S ≠ 0 := sub_ne_zero.mpr hu_ne
  have huS_ker : A_Sᵀ *ᵥ u_S = 0 := by
    change A_Sᵀ *ᵥ (u₁ - u₂) = 0; rw [mulVec_sub, hu_eq, sub_self]
  let u : n → K := fun i ↦ if hi : i ∈ S then u_S ⟨i, hi⟩ else 0
  have hu_ne_zero : u ≠ 0 := by
    obtain ⟨m₀, hm₀⟩ := Function.ne_iff.mp huS_ne
    exact fun hu0 ↦
      hm₀ (by simpa only [u, m₀.2, ↓reduceDIte, Pi.zero_apply] using congrFun hu0 m₀.1)
  have hAT_u : Aᵀ *ᵥ u = 0 := by
    ext k
    rw [Pi.zero_apply, mulVec, dotProduct]
    simp_rw [transpose_apply]
    have hsum_S : ∑ m : n, A m k * u m = ∑ m ∈ S, A m k * u m :=
      (Finset.sum_subset (Finset.subset_univ S) fun m _ hm_not ↦ by simp [u, hm_not]).symm
    rw [hsum_S]
    by_cases hk : k ∈ S
    · rw [← Finset.sum_coe_sort S (fun m ↦ A m k * u m)]
      have hterm : ∑ m : S, A m.1 k * u m.1 = (A_Sᵀ *ᵥ u_S) ⟨k, hk⟩ := by
        rw [mulVec, dotProduct]
        exact Finset.sum_congr rfl fun m _ ↦ by
          simp only [A_S, transpose_apply, submatrix_apply, u, m.2, ↓reduceDIte]
      rw [hterm, huS_ker, Pi.zero_apply]
    · exact Finset.sum_eq_zero fun m hm ↦ by rw [hzero m hm k hk, zero_mul]
  exact fun hu ↦ hu_ne_zero
    ((mulVec_injective_iff_isUnit.mpr (isUnit_transpose_of_isUnit hu))
      (by rw [hAT_u, mulVec_zero]))

/-- Triangle inequality along an off-diagonal entry of a vanishing matrix product entry. -/
private lemma norm_diag_mul_le_sum_offDiag_of_mul_apply_eq_zero {n K : Type*}
    [Fintype n] [DecidableEq n] [SeminormedRing K] [NormMulClass K]
    {A B : Matrix n n K} {i j : n} (h0 : (A * B) i j = 0) :
    ‖A i i‖ * ‖B i j‖ ≤ ∑ k ∈ Finset.univ.erase i, ‖A i k‖ * ‖B k j‖ := by
  have hsum : A i i * B i j + ∑ k ∈ Finset.univ.erase i, A i k * B k j = 0 := by
    rw [Finset.add_sum_erase Finset.univ (fun k ↦ A i k * B k j) (Finset.mem_univ i)]
    simpa only [Matrix.mul_apply] using h0
  calc
    ‖A i i‖ * ‖B i j‖ = ‖A i i * B i j‖ := (norm_mul _ _).symm
    _ = ‖∑ k ∈ Finset.univ.erase i, A i k * B k j‖ := by
      rw [eq_neg_of_add_eq_zero_left hsum, norm_neg]
    _ ≤ ∑ k ∈ Finset.univ.erase i, ‖A i k * B k j‖ := norm_sum_le _ _
    _ = ∑ k ∈ Finset.univ.erase i, ‖A i k‖ * ‖B k j‖ := by simp_rw [norm_mul]

end PrivateHelpers

section NormedFieldInverse

variable {n K : Type*} [Fintype n] [DecidableEq n] [NormedField K]

/-- **Willoughby's inverse diagonal dominance theorem (row form)**: if `A : Matrix n n K` is a
row-diagonally dominant unit over a normed field, then every column `j` of `A⁻¹` attains its
maximum modulus on the diagonal: `‖A⁻¹ i j‖ ≤ ‖A⁻¹ j j‖` for all `i, j : n`. -/
theorem IsRowDiagDominant.norm_inv_le_diag {A : Matrix n n K} (hdom : A.IsRowDiagDominant)
    (hu : IsUnit A) (i j : n) :
    ‖A⁻¹ i j‖ ≤ ‖A⁻¹ j j‖ := by
  let G : Matrix n n K := A⁻¹
  have hAG : A * G = 1 := Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hu)
  have : Nonempty n := ⟨j⟩
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun k ↦ ‖G k j‖)
  have hle_M : ∀ k : n, ‖G k j‖ ≤ M := fun k ↦
    Finset.le_sup' (fun r ↦ ‖G r j‖) (Finset.mem_univ k)
  refine (hle_M i).trans ?_
  by_contra! hM_gt
  have hM_pos : 0 < M := lt_of_le_of_lt (norm_nonneg (G j j)) hM_gt
  let S : Finset n := Finset.univ.filter (fun m ↦ ‖G m j‖ = M)
  obtain ⟨m₀, -, hm₀_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k ↦ ‖G k j‖)
  have hm₀_S : m₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ m₀, hm₀_eq.symm⟩
  have hj_not_S : j ∉ S := fun hj ↦ hM_gt.ne (Finset.mem_filter.mp hj).2
  have hzero : ∀ m ∈ S, ∀ k ∉ S, A m k = 0 := by
    intro m hm k hk
    have hm_eq : ‖G m j‖ = M := (Finset.mem_filter.mp hm).2
    have hAG_mj : (A * G) m j = 0 := by
      rw [hAG, one_apply_ne (fun h : m = j ↦ hj_not_S (h ▸ hm))]
    have htri := norm_diag_mul_le_sum_offDiag_of_mul_apply_eq_zero hAG_mj
    rw [hm_eq] at htri
    have hupper : ∑ l ∈ Finset.univ.erase m, ‖A m l‖ * ‖G l j‖ ≤
        ∑ l ∈ Finset.univ.erase m, ‖A m l‖ * M :=
      Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (hle_M l) (norm_nonneg _)
    have hdom_M : ∑ l ∈ Finset.univ.erase m, ‖A m l‖ * M ≤ ‖A m m‖ * M := by
      rw [← Finset.sum_mul, ← offDiagRowSum_def]
      exact mul_le_mul_of_nonneg_right (hdom m) hM_pos.le
    have hdiff_zero : ∑ l ∈ Finset.univ.erase m, ‖A m l‖ * (M - ‖G l j‖) = 0 := by
      have hsub : ∑ l ∈ Finset.univ.erase m, ‖A m l‖ * (M - ‖G l j‖) =
          (∑ l ∈ Finset.univ.erase m, ‖A m l‖ * M) -
            ∑ l ∈ Finset.univ.erase m, ‖A m l‖ * ‖G l j‖ := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun l _ ↦ mul_sub (‖A m l‖) M (‖G l j‖)
      linarith
    have hterm_nn : ∀ l ∈ Finset.univ.erase m, 0 ≤ ‖A m l‖ * (M - ‖G l j‖) := fun l _ ↦
      mul_nonneg (norm_nonneg _) (sub_nonneg.mpr (hle_M l))
    have hk_erase : k ∈ Finset.univ.erase m :=
      Finset.mem_erase.mpr ⟨fun h ↦ hk (h ▸ hm), Finset.mem_univ k⟩
    have hk_term := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hdiff_zero k hk_erase
    have hk_ne_M : ‖G k j‖ ≠ M := fun hEq ↦ hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hEq⟩)
    exact norm_eq_zero.mp ((mul_eq_zero.mp hk_term).resolve_right (sub_ne_zero.mpr hk_ne_M.symm))
  let g : S → K := fun m ↦ G m.1 j
  have hg_ne : g ≠ 0 := fun hg0 ↦ by
    have hnorm0 : ‖G m₀ j‖ = 0 := by
      simpa only [g, Pi.zero_apply, norm_zero] using congrArg norm (congrFun hg0 ⟨m₀, hm₀_S⟩)
    linarith [hm₀_eq]
  have hg_ker : (A.submatrix (Subtype.val : S → n) Subtype.val) *ᵥ g = 0 := by
    ext m
    rw [Pi.zero_apply, mulVec, dotProduct]
    simp_rw [submatrix_apply]
    rw [show (∑ k : S, A m.1 k.1 * g k) = ∑ k ∈ S, A m.1 k * G k j from
      Finset.sum_coe_sort S (fun k ↦ A m.1 k * G k j)]
    have hfull : ∑ k ∈ S, A m.1 k * G k j = ∑ k : n, A m.1 k * G k j :=
      Finset.sum_subset (Finset.subset_univ S) fun k _ hk_not ↦ by
        rw [hzero m.1 m.2 k hk_not, zero_mul]
    rw [hfull, ← Matrix.mul_apply, hAG, one_apply_ne (fun h : m.1 = j ↦ hj_not_S (h ▸ m.2))]
  exact not_isUnit_of_submatrix_mulVec_eq_zero hzero hg_ne hg_ker hu

/-- Every diagonal entry of `A⁻¹` is nonzero whenever `A` is a row-diagonally dominant unit
over a normed field. -/
theorem IsRowDiagDominant.diag_inv_ne_zero {A : Matrix n n K} (hdom : A.IsRowDiagDominant)
    (hu : IsUnit A) (j : n) : A⁻¹ j j ≠ 0 := by
  intro h0
  have hcol_zero : ∀ i : n, A⁻¹ i j = 0 := fun i ↦
    norm_le_zero_iff.mp (by simpa only [h0, norm_zero] using hdom.norm_inv_le_diag hu i j)
  have hmul : (A * A⁻¹) j j = 1 := by
    rw [Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hu), one_apply_eq]
  rw [Matrix.mul_apply, Finset.sum_eq_zero fun i _ ↦ by rw [hcol_zero i, mul_zero]] at hmul
  exact zero_ne_one hmul

/-- Every diagonal entry of `A⁻¹` has strictly positive norm whenever `A` is a row-diagonally
dominant unit over a normed field. -/
theorem IsRowDiagDominant.norm_diag_inv_pos {A : Matrix n n K} (hdom : A.IsRowDiagDominant)
    (hu : IsUnit A) (j : n) : 0 < ‖A⁻¹ j j‖ :=
  norm_pos_iff.mpr (hdom.diag_inv_ne_zero hu j)

/-- Sharpened off-diagonal bound for the inverse of a row-diagonally dominant unit: for `i ≠ j`,
`‖A i i‖ * ‖A⁻¹ i j‖ ≤ A.offDiagRowSum i * ‖A⁻¹ j j‖`. -/
theorem IsRowDiagDominant.norm_diag_mul_inv_le_offDiagRowSum {A : Matrix n n K}
    (hdom : A.IsRowDiagDominant) (hu : IsUnit A) {i j : n} (hij : i ≠ j) :
    ‖A i i‖ * ‖A⁻¹ i j‖ ≤ A.offDiagRowSum i * ‖A⁻¹ j j‖ := by
  have hAG_ij : (A * A⁻¹) i j = 0 := by
    rw [Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hu), one_apply_ne hij]
  calc
    ‖A i i‖ * ‖A⁻¹ i j‖ ≤ ∑ k ∈ Finset.univ.erase i, ‖A i k‖ * ‖A⁻¹ k j‖ :=
      norm_diag_mul_le_sum_offDiag_of_mul_apply_eq_zero hAG_ij
    _ ≤ ∑ k ∈ Finset.univ.erase i, ‖A i k‖ * ‖A⁻¹ j j‖ :=
      Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left (hdom.norm_inv_le_diag hu k j) (norm_nonneg _)
    _ = A.offDiagRowSum i * ‖A⁻¹ j j‖ := by rw [offDiagRowSum_def, Finset.sum_mul]

/-- If `A` is a row-diagonally dominant unit and row `i` is strictly diagonally dominant, then
every off-diagonal inverse entry in row `i` satisfies strict column-diagonal dominance
`‖A⁻¹ i j‖ < ‖A⁻¹ j j‖` (`i ≠ j`). -/
theorem IsRowDiagDominant.norm_inv_lt_diag_of_offDiagRowSum_lt {A : Matrix n n K}
    (hdom : A.IsRowDiagDominant) (hu : IsUnit A) {i j : n} (hij : i ≠ j)
    (hstrict : A.offDiagRowSum i < ‖A i i‖) :
    ‖A⁻¹ i j‖ < ‖A⁻¹ j j‖ :=
  lt_of_mul_lt_mul_left
    ((hdom.norm_diag_mul_inv_le_offDiagRowSum hu hij).trans_lt
      (mul_lt_mul_of_pos_right hstrict (hdom.norm_diag_inv_pos hu j)))
    (norm_nonneg (A i i))

/-- **Strict Willoughby theorem (row form)**: if `A` is strictly row diagonally dominant over a
normed field, then `‖A⁻¹ i j‖ < ‖A⁻¹ j j‖` for all `i ≠ j`. -/
theorem IsStrictlyRowDiagDominant.norm_inv_lt_diag {A : Matrix n n K}
    (hdom : A.IsStrictlyRowDiagDominant) {i j : n} (hij : i ≠ j) :
    ‖A⁻¹ i j‖ < ‖A⁻¹ j j‖ :=
  hdom.isRowDiagDominant.norm_inv_lt_diag_of_offDiagRowSum_lt hdom.isUnit hij (hdom i)

/-- **Willoughby's inverse diagonal dominance theorem (column form)**: if `A : Matrix n n K` is
a column-diagonally dominant unit over a normed field, then every row `i` of `A⁻¹` attains its
maximum modulus on the diagonal: `‖A⁻¹ i j‖ ≤ ‖A⁻¹ i i‖` for all `i, j : n`. -/
theorem IsColDiagDominant.norm_inv_le_diag {A : Matrix n n K} (hdom : A.IsColDiagDominant)
    (hu : IsUnit A) (i j : n) : ‖A⁻¹ i j‖ ≤ ‖A⁻¹ i i‖ := by
  have hT := (isColDiagDominant_iff_transpose.mp hdom).norm_inv_le_diag
    (isUnit_transpose_of_isUnit hu) j i
  simpa only [← transpose_nonsing_inv, transpose_apply] using hT

/-- Every diagonal entry of `A⁻¹` is nonzero whenever `A` is a column-diagonally dominant unit
over a normed field. -/
theorem IsColDiagDominant.diag_inv_ne_zero {A : Matrix n n K} (hdom : A.IsColDiagDominant)
    (hu : IsUnit A) (i : n) : A⁻¹ i i ≠ 0 := by
  have hT := (isColDiagDominant_iff_transpose.mp hdom).diag_inv_ne_zero
    (isUnit_transpose_of_isUnit hu) i
  simpa only [← transpose_nonsing_inv, transpose_apply] using hT

/-- Every diagonal entry of `A⁻¹` has strictly positive norm whenever `A` is a column-diagonally
dominant unit over a normed field. -/
theorem IsColDiagDominant.norm_diag_inv_pos {A : Matrix n n K} (hdom : A.IsColDiagDominant)
    (hu : IsUnit A) (i : n) : 0 < ‖A⁻¹ i i‖ :=
  norm_pos_iff.mpr (hdom.diag_inv_ne_zero hu i)

/-- Sharpened off-diagonal bound for the inverse of a column-diagonally dominant unit: for
`i ≠ j`, `‖A j j‖ * ‖A⁻¹ i j‖ ≤ A.offDiagColSum j * ‖A⁻¹ i i‖`. -/
theorem IsColDiagDominant.norm_diag_mul_inv_le_offDiagColSum {A : Matrix n n K}
    (hdom : A.IsColDiagDominant) (hu : IsUnit A) {i j : n} (hij : i ≠ j) :
    ‖A j j‖ * ‖A⁻¹ i j‖ ≤ A.offDiagColSum j * ‖A⁻¹ i i‖ := by
  have hT := (isColDiagDominant_iff_transpose.mp hdom).norm_diag_mul_inv_le_offDiagRowSum
    (isUnit_transpose_of_isUnit hu) hij.symm
  simpa only [← transpose_nonsing_inv, transpose_apply, offDiagRowSum_transpose] using hT

/-- If `A` is a column-diagonally dominant unit and column `j` is strictly diagonally dominant,
then `‖A⁻¹ i j‖ < ‖A⁻¹ i i‖` for every `i ≠ j`. -/
theorem IsColDiagDominant.norm_inv_lt_diag_of_offDiagColSum_lt {A : Matrix n n K}
    (hdom : A.IsColDiagDominant) (hu : IsUnit A) {i j : n} (hij : i ≠ j)
    (hstrict : A.offDiagColSum j < ‖A j j‖) :
    ‖A⁻¹ i j‖ < ‖A⁻¹ i i‖ := by
  have hT := (isColDiagDominant_iff_transpose.mp hdom).norm_inv_lt_diag_of_offDiagRowSum_lt
    (isUnit_transpose_of_isUnit hu) hij.symm
    (by simpa only [offDiagRowSum_transpose, transpose_apply] using hstrict)
  simpa only [← transpose_nonsing_inv, transpose_apply] using hT

/-- **Strict Willoughby theorem (column form)**: if `A` is strictly column diagonally dominant
over a normed field, then `‖A⁻¹ i j‖ < ‖A⁻¹ i i‖` for all `i ≠ j`. -/
theorem IsStrictlyColDiagDominant.norm_inv_lt_diag {A : Matrix n n K}
    (hdom : A.IsStrictlyColDiagDominant) {i j : n} (hij : i ≠ j) :
    ‖A⁻¹ i j‖ < ‖A⁻¹ i i‖ :=
  hdom.isColDiagDominant.norm_inv_lt_diag_of_offDiagColSum_lt hdom.isUnit hij (hdom j)

end NormedFieldInverse

section RCLikePinv

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- For an invertible row-diagonally dominant matrix `A : Matrix n n 𝕜` over `ℝ` or `ℂ`, every
column of the Moore–Penrose pseudoinverse `A.pinv` attains its maximum modulus on the diagonal:
`‖A.pinv i j‖ ≤ ‖A.pinv j j‖`. -/
theorem IsRowDiagDominant.norm_pinv_le_diag {A : Matrix n n 𝕜} (hdom : A.IsRowDiagDominant)
    (hu : IsUnit A) (i j : n) : ‖A.pinv i j‖ ≤ ‖A.pinv j j‖ := by
  rw [IsUnit.pinv_eq_inv hu]; exact hdom.norm_inv_le_diag hu i j

/-- For a strictly row-diagonally dominant matrix `A : Matrix n n 𝕜` over `ℝ` or `ℂ`, the
Moore–Penrose pseudoinverse satisfies strict off-diagonal decay `‖A.pinv i j‖ < ‖A.pinv j j‖`
for all `i ≠ j`. -/
theorem IsStrictlyRowDiagDominant.norm_pinv_lt_diag {A : Matrix n n 𝕜}
    (hdom : A.IsStrictlyRowDiagDominant) {i j : n} (hij : i ≠ j) :
    ‖A.pinv i j‖ < ‖A.pinv j j‖ := by
  rw [IsUnit.pinv_eq_inv hdom.isUnit]; exact hdom.norm_inv_lt_diag hij

/-- For an invertible column-diagonally dominant matrix `A : Matrix n n 𝕜` over `ℝ` or `ℂ`,
every row of the Moore–Penrose pseudoinverse `A.pinv` attains its maximum modulus on the
diagonal: `‖A.pinv i j‖ ≤ ‖A.pinv i i‖`. -/
theorem IsColDiagDominant.norm_pinv_le_diag {A : Matrix n n 𝕜} (hdom : A.IsColDiagDominant)
    (hu : IsUnit A) (i j : n) : ‖A.pinv i j‖ ≤ ‖A.pinv i i‖ := by
  rw [IsUnit.pinv_eq_inv hu]; exact hdom.norm_inv_le_diag hu i j

/-- For a strictly column-diagonally dominant matrix `A : Matrix n n 𝕜` over `ℝ` or `ℂ`, the
Moore–Penrose pseudoinverse satisfies strict off-diagonal decay `‖A.pinv i j‖ < ‖A.pinv i i‖`
for all `i ≠ j`. -/
theorem IsStrictlyColDiagDominant.norm_pinv_lt_diag {A : Matrix n n 𝕜}
    (hdom : A.IsStrictlyColDiagDominant) {i j : n} (hij : i ≠ j) :
    ‖A.pinv i j‖ < ‖A.pinv i i‖ := by
  rw [IsUnit.pinv_eq_inv hdom.isUnit]; exact hdom.norm_inv_lt_diag hij

end RCLikePinv

/-! ### 3. Real `Z`-matrix and nonsingular `M`-matrix bridge -/

section RealZMatrixBridge

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Every invertible row-diagonally dominant real `Z`-matrix with nonnegative diagonal entries
is a nonsingular `M`-matrix. -/
theorem IsZMatrix.isNonsingularMMatrix_of_isRowDiagDominant_of_isUnit {A : Matrix n n ℝ}
    (hZ : A.IsZMatrix) (hdiag : ∀ i, 0 ≤ A i i) (hdom : A.IsRowDiagDominant) (hu : IsUnit A) :
    A.IsNonsingularMMatrix := by
  rw [← isHMatrix_iff_isNonsingularMMatrix_of_isZMatrix hZ hdiag]
  refine isHMatrix_of_isRowDiagDominant_of_reachable hdom fun i₀ ↦ ?_
  classical
  by_contra hnoreach
  push Not at hnoreach
  let S : Finset n := Finset.univ.filter (fun k ↦ Relation.ReflTransGen A.OffDiagAdj i₀ k)
  have hi₀_S : i₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, Relation.ReflTransGen.refl⟩
  have hzero : ∀ k ∈ S, ∀ l ∉ S, A k l = 0 := fun k hk l hl ↦ by
    by_contra hkl_ne
    have hadj : A.OffDiagAdj k l := offDiagAdj_iff.mpr ⟨fun h ↦ hl (h ▸ hk), hkl_ne⟩
    exact hl (Finset.mem_filter.mpr ⟨Finset.mem_univ l, (Finset.mem_filter.mp hk).2.tail hadj⟩)
  let g : S → ℝ := fun _ ↦ 1
  have hg_ne : g ≠ 0 := fun hg0 ↦ one_ne_zero (congrFun hg0 ⟨i₀, hi₀_S⟩)
  have hg_ker : (A.submatrix (Subtype.val : S → n) Subtype.val) *ᵥ g = 0 := by
    ext k
    rw [Pi.zero_apply, mulVec, dotProduct]
    simp_rw [submatrix_apply, g, mul_one]
    rw [Finset.sum_coe_sort S (fun l ↦ A k.1 l),
      Finset.sum_subset (Finset.subset_univ S) fun l _ hl_not ↦ hzero k.1 k.2 l hl_not,
      ← Finset.add_sum_erase Finset.univ (fun l ↦ A k.1 l) (Finset.mem_univ k.1)]
    have hk_eq : A.offDiagRowSum k.1 = ‖A k.1 k.1‖ :=
      le_antisymm (hdom k.1) (hnoreach k.1 (Finset.mem_filter.mp k.2).2)
    have hoff_neg : ∑ l ∈ Finset.univ.erase k.1, A k.1 l = -A.offDiagRowSum k.1 := by
      rw [offDiagRowSum_def, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonpos (isZMatrix_iff.mp hZ (Finset.mem_erase.mp hl).1.symm),
        neg_neg]
    linarith [Real.norm_of_nonneg (hdiag k.1)]
  exact not_isUnit_of_submatrix_mulVec_eq_zero hzero hg_ne hg_ker hu

/-- Every invertible column-diagonally dominant real `Z`-matrix with nonnegative diagonal
entries is a nonsingular `M`-matrix. -/
theorem IsZMatrix.isNonsingularMMatrix_of_isColDiagDominant_of_isUnit {A : Matrix n n ℝ}
    (hZ : A.IsZMatrix) (hdiag : ∀ i, 0 ≤ A i i) (hdom : A.IsColDiagDominant) (hu : IsUnit A) :
    A.IsNonsingularMMatrix := by
  have hMT : Aᵀ.IsNonsingularMMatrix :=
    (isZMatrix_transpose_iff.mpr hZ).isNonsingularMMatrix_of_isRowDiagDominant_of_isUnit
      (fun i ↦ hdiag i) (isColDiagDominant_iff_transpose.mp hdom) (isUnit_transpose_of_isUnit hu)
  exact isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
    ⟨hZ, isPMatrix_transpose_iff.mp hMT.isPMatrix⟩

/-- For an invertible row-diagonally dominant real `Z`-matrix `A` with nonnegative diagonal,
every entry of `A⁻¹` is nonnegative and bounded above by the corresponding diagonal entry in the
same column: `0 ≤ A⁻¹ i j ∧ A⁻¹ i j ≤ A⁻¹ j j`. -/
theorem IsZMatrix.inv_nonneg_and_le_diag_of_isRowDiagDominant_of_isUnit {A : Matrix n n ℝ}
    (hZ : A.IsZMatrix) (hdiag : ∀ i, 0 ≤ A i i) (hdom : A.IsRowDiagDominant) (hu : IsUnit A)
    (i j : n) : 0 ≤ A⁻¹ i j ∧ A⁻¹ i j ≤ A⁻¹ j j := by
  have hM := hZ.isNonsingularMMatrix_of_isRowDiagDominant_of_isUnit hdiag hdom hu
  have hnorm := hdom.norm_inv_le_diag hu i j
  rw [Real.norm_of_nonneg (hM.inv_nonneg i j), Real.norm_of_nonneg (hM.inv_nonneg j j)] at hnorm
  exact ⟨hM.inv_nonneg i j, hnorm⟩

/-- For an invertible column-diagonally dominant real `Z`-matrix `A` with nonnegative diagonal,
every entry of `A⁻¹` is nonnegative and bounded above by the corresponding diagonal entry in the
same row: `0 ≤ A⁻¹ i j ∧ A⁻¹ i j ≤ A⁻¹ i i`. -/
theorem IsZMatrix.inv_nonneg_and_le_diag_of_isColDiagDominant_of_isUnit {A : Matrix n n ℝ}
    (hZ : A.IsZMatrix) (hdiag : ∀ i, 0 ≤ A i i) (hdom : A.IsColDiagDominant) (hu : IsUnit A)
    (i j : n) : 0 ≤ A⁻¹ i j ∧ A⁻¹ i j ≤ A⁻¹ i i := by
  have hM := hZ.isNonsingularMMatrix_of_isColDiagDominant_of_isUnit hdiag hdom hu
  have hnorm := hdom.norm_inv_le_diag hu i j
  rw [Real.norm_of_nonneg (hM.inv_nonneg i j), Real.norm_of_nonneg (hM.inv_nonneg i i)] at hnorm
  exact ⟨hM.inv_nonneg i j, hnorm⟩

/-- For an invertible row-diagonally dominant real `Z`-matrix `A` with nonnegative diagonal,
every entry of the Moore–Penrose pseudoinverse `A.pinv` satisfies
`0 ≤ A.pinv i j ∧ A.pinv i j ≤ A.pinv j j`. -/
theorem IsZMatrix.pinv_nonneg_and_le_diag_of_isRowDiagDominant_of_isUnit {A : Matrix n n ℝ}
    (hZ : A.IsZMatrix) (hdiag : ∀ i, 0 ≤ A i i) (hdom : A.IsRowDiagDominant) (hu : IsUnit A)
    (i j : n) : 0 ≤ A.pinv i j ∧ A.pinv i j ≤ A.pinv j j := by
  rw [IsUnit.pinv_eq_inv hu]
  exact hZ.inv_nonneg_and_le_diag_of_isRowDiagDominant_of_isUnit hdiag hdom hu i j

/-- For an invertible column-diagonally dominant real `Z`-matrix `A` with nonnegative diagonal,
every entry of the Moore–Penrose pseudoinverse `A.pinv` satisfies
`0 ≤ A.pinv i j ∧ A.pinv i j ≤ A.pinv i i`. -/
theorem IsZMatrix.pinv_nonneg_and_le_diag_of_isColDiagDominant_of_isUnit {A : Matrix n n ℝ}
    (hZ : A.IsZMatrix) (hdiag : ∀ i, 0 ≤ A i i) (hdom : A.IsColDiagDominant) (hu : IsUnit A)
    (i j : n) : 0 ≤ A.pinv i j ∧ A.pinv i j ≤ A.pinv i i := by
  rw [IsUnit.pinv_eq_inv hu]
  exact hZ.inv_nonneg_and_le_diag_of_isColDiagDominant_of_isUnit hdiag hdom hu i j

end RealZMatrixBridge

/-! ### 4. Concrete separation and sharpness witnesses -/

section Witnesses

/-- **Separation witness (`Fin 2`)**: `A = Matrix.of ![![1, 1], ![1, -1]]` is an invertible
row-diagonally dominant real matrix that is **not** an `H`-matrix (its Ostrowski comparison
matrix `![![1, -1], ![-1, 1]]` is singular), yet Willoughby's column-diagonal dominance bound
`‖A⁻¹ i j‖ ≤ ‖A⁻¹ j j‖` still holds across all entries (with equality `1 / 2 = 1 / 2`). -/
theorem exists_isRowDiagDominant_isUnit_not_isHMatrix_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsRowDiagDominant ∧ IsUnit A ∧ ¬ A.IsHMatrix ∧ ∀ i j, ‖A⁻¹ i j‖ ≤ ‖A⁻¹ j j‖ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![1, -1]]
  have hdom : A.IsRowDiagDominant := fun i ↦ by
    fin_cases i <;> simp [A, offDiagRowSum_def, Fin.sum_univ_two]
  have hdet : A.det = -2 := by rw [Matrix.det_fin_two]; norm_num [A]
  have hu : IsUnit A := A.isUnit_iff_isUnit_det.mpr (by rw [hdet]; norm_num)
  have hnotH : ¬ A.IsHMatrix := by rw [isHMatrix_finTwo_iff]; norm_num [A]
  exact ⟨A, hdom, hu, hnotH, fun i j ↦ hdom.norm_inv_le_diag hu i j⟩

/-- **Sharpness witness (`Fin 3`)**: `A = Matrix.of ![![3, -2, 0], ![-2, 4, -2], ![0, -2, 3]]`
is a symmetric positive definite row- and column-diagonally dominant nonsingular `M`-matrix
whose inverse `A⁻¹ = (1 / 12) • ![![8, 6, 4], ![6, 9, 6], ![4, 6, 8]]` is strictly positive and
satisfies `A⁻¹ i j ≤ A⁻¹ j j` for all `i, j`, yet `A⁻¹` is neither row- nor column-diagonally
dominant in the `ℓ₁` off-diagonal sum sense (`(6 + 4) / 12 > 8 / 12`). -/
theorem exists_isNonsingularMMatrix_isRowDiagDominant_inv_not_diagDominant_fin_three :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
      A.IsSymm ∧ A.PosDef ∧ A.IsZMatrix ∧ A.IsRowDiagDominant ∧ A.IsColDiagDominant ∧
        A.IsNonsingularMMatrix ∧ (∀ i j, 0 < A⁻¹ i j ∧ A⁻¹ i j ≤ A⁻¹ j j) ∧
        ¬ (A⁻¹).IsRowDiagDominant ∧ ¬ (A⁻¹).IsColDiagDominant := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![(3 : ℝ), -2, 0], ![-2, 4, -2], ![0, -2, 3]]
  let B : Matrix (Fin 3) (Fin 3) ℝ :=
    (1 / 12 : ℝ) • Matrix.of ![![(8 : ℝ), 6, 4], ![6, 9, 6], ![4, 6, 8]]
  have hSymm : A.IsSymm := IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [A]
  have hHerm : A.IsHermitian := IsHermitian.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [A]
  have hZ : A.IsZMatrix := isZMatrix_iff.mpr fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [A] at hij ⊢
  have hdiag : ∀ i : Fin 3, 0 ≤ A i i := fun i ↦ by fin_cases i <;> norm_num [A]
  have hdiag_re : ∀ i : Fin 3, 0 ≤ RCLike.re (A i i) := fun i ↦ by fin_cases i <;> norm_num [A]
  have hdom : A.IsRowDiagDominant := fun i ↦ by
    fin_cases i <;> (simp [A, offDiagRowSum_def, Fin.sum_univ_three]; norm_num)
  have hcol : A.IsColDiagDominant := isColDiagDominant_iff_transpose.mpr (by rwa [hSymm.eq])
  have hrow0 : A.offDiagRowSum 0 < ‖A 0 0‖ := by
    simp [A, offDiagRowSum_def, Fin.sum_univ_three]; norm_num
  have hrow2 : A.offDiagRowSum 2 < ‖A 2 2‖ := by
    simp [A, offDiagRowSum_def, Fin.sum_univ_three]; norm_num
  have h10 : A.OffDiagAdj 1 0 := offDiagAdj_iff.mpr ⟨by decide, by norm_num [A]⟩
  have hreach : ∀ i : Fin 3,
      ∃ k : Fin 3, Relation.ReflTransGen A.OffDiagAdj i k ∧ A.offDiagRowSum k < ‖A k k‖ := by
    intro i; fin_cases i
    exacts [⟨0, .refl, hrow0⟩, ⟨0, .single h10, hrow0⟩, ⟨2, .refl, hrow2⟩]
  have hpd : A.PosDef := hHerm.posDef_of_isRowDiagDominant_of_reachable hdiag_re hdom hreach
  have hu : IsUnit A := isUnit_of_isRowDiagDominant_of_reachable hdom hreach
  have hM : A.IsNonsingularMMatrix :=
    hZ.isNonsingularMMatrix_of_isRowDiagDominant_of_isUnit hdiag hdom hu
  have hAB : A * B = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hinv : A⁻¹ = B := Matrix.inv_eq_right_inv hAB
  have hpos_le : ∀ i j : Fin 3, 0 < A⁻¹ i j ∧ A⁻¹ i j ≤ A⁻¹ j j := fun i j ↦ by
    refine ⟨?_, (hZ.inv_nonneg_and_le_diag_of_isRowDiagDominant_of_isUnit hdiag hdom hu i j).2⟩
    rw [hinv]; fin_cases i <;> fin_cases j <;> simp [B]
  have hB00 : ‖B 0 0‖ = 8 / 12 := by norm_num [B]
  have hnot_inv_row : ¬ (A⁻¹).IsRowDiagDominant := fun hinv_row ↦ by
    have h0 : B.offDiagRowSum 0 ≤ ‖B 0 0‖ := by simpa only [hinv] using hinv_row 0
    have hsum : ‖B 0 0‖ + B.offDiagRowSum 0 = 18 / 12 := by
      rw [offDiagRowSum_def,
        Finset.add_sum_erase Finset.univ (fun j ↦ ‖B 0 j‖) (Finset.mem_univ 0),
        Fin.sum_univ_three]
      norm_num [B]
    linarith
  have hnot_inv_col : ¬ (A⁻¹).IsColDiagDominant := fun hinv_col ↦ by
    have h0 : B.offDiagColSum 0 ≤ ‖B 0 0‖ := by simpa only [hinv] using hinv_col 0
    have hsum : ‖B 0 0‖ + B.offDiagColSum 0 = 18 / 12 := by
      rw [offDiagColSum_def,
        Finset.add_sum_erase Finset.univ (fun i ↦ ‖B i 0‖) (Finset.mem_univ 0),
        Fin.sum_univ_three]
      norm_num [B]
    linarith
  exact ⟨A, hSymm, hpd, hZ, hdom, hcol, hM, hpos_le, hnot_inv_row, hnot_inv_col⟩

end Witnesses

end Matrix
