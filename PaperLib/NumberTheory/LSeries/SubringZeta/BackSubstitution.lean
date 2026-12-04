module

public import PaperLib.NumberTheory.LSeries.SubringZeta.SubringMatrix

/-!
# Triangular Back-Substitution for Subring Matrices and Separating Examples

This module establishes the structural last-column properties of subring matrices, the
upper-triangular back-substitution and shifted column-product criteria used to decide column-product
membership in `Matrix.intLatticeSubgroup A`, and concrete `Fin 2` and `Fin 3` examples separating
every defining clause of `Matrix.IsSubringMatrix`.

## Main declarations

* `Matrix.IsSubringMatrix.last_diag_eq_one`,
  `Matrix.IsSubringMatrix.last_col_eq_one_of_diag_gt_one`,
  `Matrix.IsSubringMatrix.col_last_eq_one_of_diag_gt_one`:
  unit bottom-right diagonal entry and all-ones last column criteria.
* `Matrix.IsUpperTriangular.sub_div_smul_col_eq_zero`,
  `Matrix.IsUpperTriangular.mem_intLatticeSubgroup_iff_of_trailing_zero`,
  `Matrix.IsUpperTriangular.mem_intLatticeSubgroup_iff_of_pos_eq_zero`,
  `Matrix.col_mul_sub_smul_apply`, `Matrix.col_mul_mem_iff_sub_smul`,
  `Matrix.IsUpperTriangular.col_mul_sub_smul_eq_zero`,
  `Matrix.IsUpperTriangular.col_mul_mem_iff_shift`,
  `Matrix.IsUpperTriangular.col_succ_mul_mem_iff`,
  `Matrix.IsColHermiteNormalForm.zero_col_mul_mem`, `Matrix.col_mul_one_mem`,
  `Matrix.one_col_mul_mem`: upper-triangular back-substitution and shifted column-product criteria.
* `Matrix.isSubringMatrix_finTwo_example`, `Matrix.isSubringMatrix_finThree_example`,
  `Matrix.not_isSubringMatrix_last_diag_example`, `Matrix.not_isSubringMatrix_col_mul_example`:
  concrete two- and three-dimensional positive and negative examples.
-/

@[expose] public section

open scoped Matrix

namespace Matrix

section BackSubstitution

/-- In dimension `m + 1`, the bottom-right diagonal entry of any subring matrix equals `1`. -/
theorem IsSubringMatrix.last_diag_eq_one {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ} (hA : A.IsSubringMatrix) :
    A (Fin.last m) (Fin.last m) = 1 := by
  have hHNF := hA.isColHermiteNormalForm
  have hdiag_ne : ∀ i : Fin (m + 1), A i i ≠ 0 := fun i ↦ (hHNF.diag_pos i).ne'
  have hdvd : A (Fin.last m) (Fin.last m) ∣ (1 : Fin (m + 1) → ℤ) (Fin.last m) :=
    hHNF.isUpperTriangular.diag_dvd_of_mem_intLatticeSubgroup hdiag_ne hA.one_mem
      fun k hk ↦ absurd hk (Fin.le_last k).not_gt
  exact Int.eq_one_of_dvd_one (hHNF.diag_pos (Fin.last m)).le (by simpa using hdvd)

/-- If a subring matrix `A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ` has `1 < A i i` for every
`i < Fin.last m`, then every entry in its last column equals `1`. -/
theorem IsSubringMatrix.last_col_eq_one_of_diag_gt_one {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ} (hA : A.IsSubringMatrix)
    (hgt : ∀ i : Fin (m + 1), i < Fin.last m → 1 < A i i) :
    ∀ i : Fin (m + 1), A i (Fin.last m) = 1 := by
  classical
  have hHNF := hA.isColHermiteNormalForm
  have hdiag_ne : ∀ i : Fin (m + 1), A i i ≠ 0 := fun i ↦ (hHNF.diag_pos i).ne'
  let w : Fin (m + 1) → ℤ := 1 - A.col (Fin.last m)
  have hw_mem : w ∈ Matrix.intLatticeSubgroup A :=
    (Matrix.intLatticeSubgroup A).sub_mem hA.one_mem (col_mem_intLatticeSubgroup A (Fin.last m))
  have hw_last : w (Fin.last m) = 0 := by
    simp [w, hA.last_diag_eq_one]
  intro i
  by_contra hi_ne
  let S : Finset (Fin (m + 1)) := Finset.univ.filter fun k : Fin (m + 1) ↦ w k ≠ 0
  have hi_mem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by
    simp [w, sub_ne_zero, Ne.symm hi_ne]⟩
  let i₀ : Fin (m + 1) := S.max' ⟨i, hi_mem⟩
  have hi₀_ne : w i₀ ≠ 0 := (Finset.mem_filter.mp (S.max'_mem ⟨i, hi_mem⟩)).2
  have hi₀_above : ∀ k : Fin (m + 1), i₀ < k → w k = 0 := by
    intro k hk
    by_contra hwk
    exact (S.le_max' k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hwk⟩)).not_gt hk
  have hi₀_lt : i₀ < Fin.last m := by
    rcases (Fin.le_last i₀).lt_or_eq with hlt | heq
    · exact hlt
    · exact absurd (heq ▸ hw_last) hi₀_ne
  have hdvd : A i₀ i₀ ∣ w i₀ :=
    hHNF.isUpperTriangular.diag_dvd_of_mem_intLatticeSubgroup hdiag_ne hw_mem hi₀_above
  obtain ⟨q, hq⟩ := hdvd
  have hnonneg : 0 ≤ A i₀ (Fin.last m) := hHNF.entry_nonneg hi₀_lt
  have hlt_diag : A i₀ (Fin.last m) < A i₀ i₀ := hHNF.entry_lt_diag hi₀_lt
  have h1_lt : 1 < A i₀ i₀ := hgt i₀ hi₀_lt
  have hw_eq : w i₀ = 1 - A i₀ (Fin.last m) := rfl
  have hq0 : q = 0 := by nlinarith
  exact hi₀_ne (by rw [hq, hq0, mul_zero])

/-- If a subring matrix `A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ` has `1 < A i i` for every
`i < Fin.last m`, then its last column equals `(1 : Fin (m + 1) → ℤ)`. -/
theorem IsSubringMatrix.col_last_eq_one_of_diag_gt_one {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ} (hA : A.IsSubringMatrix)
    (hgt : ∀ i : Fin (m + 1), i < Fin.last m → 1 < A i i) :
    A.col (Fin.last m) = 1 :=
  funext (hA.last_col_eq_one_of_diag_gt_one hgt)

/-- Subtracting `(w m / A m m) • A.col m` from a vector `w` vanishing above `m` produces a vector
vanishing on all coordinates `k ≥ m` whenever `A` is upper triangular and `A m m ∣ w m`. -/
theorem IsUpperTriangular.sub_div_smul_col_eq_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hU : A.IsUpperTriangular) {w : Fin n → ℤ} {m : Fin n}
    (hm : ∀ k : Fin n, m < k → w k = 0) (hdvd : A m m ∣ w m)
    {k : Fin n} (hmk : m ≤ k) :
    (w - (w m / A m m) • A.col m) k = 0 := by
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply]
  rcases hmk.eq_or_lt with rfl | hlt
  · rw [Int.ediv_mul_cancel hdvd, sub_self]
  · rw [hm k hlt, hU hlt, mul_zero, sub_zero]

/-- **Upper-triangular back-substitution step**: if `A` is upper triangular with nonzero diagonal
entries and `w` vanishes for all `k > m`, then `w ∈ Matrix.intLatticeSubgroup A` if and only if
`A m m ∣ w m` and `w - (w m / A m m) • A.col m ∈ Matrix.intLatticeSubgroup A`. -/
theorem IsUpperTriangular.mem_intLatticeSubgroup_iff_of_trailing_zero {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℤ} (hU : A.IsUpperTriangular)
    (hdiag : ∀ i : Fin n, A i i ≠ 0) {w : Fin n → ℤ} {m : Fin n}
    (hm : ∀ k : Fin n, m < k → w k = 0) :
    w ∈ Matrix.intLatticeSubgroup A ↔
      A m m ∣ w m ∧ (w - (w m / A m m) • A.col m) ∈ Matrix.intLatticeSubgroup A := by
  refine ⟨fun hw ↦ ⟨hU.diag_dvd_of_mem_intLatticeSubgroup hdiag hw hm, ?_⟩, fun ⟨_, hsub⟩ ↦ ?_⟩
  · exact (Matrix.intLatticeSubgroup A).sub_mem hw
      ((Matrix.intLatticeSubgroup A).zsmul_mem (col_mem_intLatticeSubgroup A m) _)
  · have hsum : (w - (w m / A m m) • A.col m) + (w m / A m m) • A.col m = w :=
      sub_add_cancel _ _
    rw [← hsum]
    exact (Matrix.intLatticeSubgroup A).add_mem hsub
      ((Matrix.intLatticeSubgroup A).zsmul_mem (col_mem_intLatticeSubgroup A m) _)

/-- **Base step of back-substitution**: if `A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ` is upper
triangular with nonzero diagonal entries and `w` vanishes on all positive coordinates `0 < k`, then
`w ∈ Matrix.intLatticeSubgroup A` if and only if `A 0 0 ∣ w 0`. -/
theorem IsUpperTriangular.mem_intLatticeSubgroup_iff_of_pos_eq_zero {d : ℕ}
    {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ} (hU : A.IsUpperTriangular)
    (hdiag : ∀ i : Fin (d + 1), A i i ≠ 0) {w : Fin (d + 1) → ℤ}
    (hw : ∀ k : Fin (d + 1), 0 < k → w k = 0) :
    w ∈ Matrix.intLatticeSubgroup A ↔ A 0 0 ∣ w 0 := by
  rw [hU.mem_intLatticeSubgroup_iff_of_trailing_zero hdiag hw]
  refine ⟨fun h ↦ h.1, fun hdvd ↦ ⟨hdvd, ?_⟩⟩
  have hzero : w - (w 0 / A 0 0) • A.col 0 = 0 :=
    funext fun k ↦ hU.sub_div_smul_col_eq_zero hw hdvd (Fin.zero_le k)
  rw [hzero]
  exact (Matrix.intLatticeSubgroup A).zero_mem

/-- Entrywise formula for the shifted column product `A.col i * A.col j - A i j • A.col i`. -/
theorem col_mul_sub_smul_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (i j r : Fin n) :
    (A.col i * A.col j - A i j • A.col i) r = A r i * (A r j - A i j) := by
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply]
  ring

/-- Membership of `A.col i * A.col j` in `Matrix.intLatticeSubgroup A` is equivalent to membership
of the shifted vector `A.col i * A.col j - A i j • A.col i`. -/
theorem col_mul_mem_iff_sub_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    A.col i * A.col j ∈ Matrix.intLatticeSubgroup A ↔
      (A.col i * A.col j - A i j • A.col i) ∈ Matrix.intLatticeSubgroup A := by
  refine ⟨fun h ↦ (Matrix.intLatticeSubgroup A).sub_mem h
    ((Matrix.intLatticeSubgroup A).zsmul_mem (col_mem_intLatticeSubgroup A i) _), fun h ↦ ?_⟩
  rw [← sub_add_cancel (A.col i * A.col j) (A i j • A.col i)]
  exact (Matrix.intLatticeSubgroup A).add_mem h
    ((Matrix.intLatticeSubgroup A).zsmul_mem (col_mem_intLatticeSubgroup A i) _)

/-- For an upper-triangular matrix `A`, the shifted column product
`A.col i * A.col j - A i j • A.col i` vanishes on all coordinates `k ≥ i`. -/
theorem IsUpperTriangular.col_mul_sub_smul_eq_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hU : A.IsUpperTriangular) (i j : Fin n) {k : Fin n} (hik : i ≤ k) :
    (A.col i * A.col j - A i j • A.col i) k = 0 := by
  rw [col_mul_sub_smul_apply]
  rcases hik.eq_or_lt with rfl | hlt
  · simp
  · rw [hU hlt, zero_mul]

/-- **Shifted column-product reduction**: for an upper-triangular integer matrix `A`, membership of
`A.col i * A.col j` in `Matrix.intLatticeSubgroup A` is equivalent to membership of the shifted
vector `A.col i * A.col j - A i j • A.col i`, which vanishes on all coordinates `k ≥ i`. -/
theorem IsUpperTriangular.col_mul_mem_iff_shift {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hU : A.IsUpperTriangular) (i j : Fin n) :
    (A.col i * A.col j ∈ Matrix.intLatticeSubgroup A ↔
      (A.col i * A.col j - A i j • A.col i) ∈ Matrix.intLatticeSubgroup A) ∧
    (∀ k : Fin n, i ≤ k → (A.col i * A.col j - A i j • A.col i) k = 0) :=
  ⟨col_mul_mem_iff_sub_smul A i j, fun _ hik ↦ hU.col_mul_sub_smul_eq_zero i j hik⟩

/-- **One-step shifted column-product reduction**: if `A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ`
is upper triangular with nonzero diagonal entries, then for any `m : Fin d` and `j : Fin (d + 1)`,
`A.col m.succ * A.col j ∈ Matrix.intLatticeSubgroup A` reduces to divisibility at row
`m.castSucc` and membership of the twice-shifted vector. -/
theorem IsUpperTriangular.col_succ_mul_mem_iff {d : ℕ}
    {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ} (hU : A.IsUpperTriangular)
    (hdiag : ∀ k : Fin (d + 1), A k k ≠ 0) (m : Fin d) (j : Fin (d + 1)) :
    A.col m.succ * A.col j ∈ Matrix.intLatticeSubgroup A ↔
      A m.castSucc m.castSucc ∣ (A m.castSucc m.succ * (A m.castSucc j - A m.succ j)) ∧
        ((A.col m.succ * A.col j - A m.succ j • A.col m.succ) -
          ((A m.castSucc m.succ * (A m.castSucc j - A m.succ j)) / A m.castSucc m.castSucc) •
            A.col m.castSucc) ∈ Matrix.intLatticeSubgroup A := by
  have hshift := hU.col_mul_mem_iff_shift m.succ j
  have htail : ∀ k : Fin (d + 1), m.castSucc < k →
      (A.col m.succ * A.col j - A m.succ j • A.col m.succ) k = 0 := fun k hk ↦
    hshift.2 k (Fin.castSucc_lt_iff_succ_le.mp hk)
  rw [hshift.1, hU.mem_intLatticeSubgroup_iff_of_trailing_zero hdiag htail,
    col_mul_sub_smul_apply]

/-- For any column Hermite normal form matrix `A` of size `(m + 1) × (m + 1)`, the product of the
zeroth column with any column `A.col j` automatically lies in `Matrix.intLatticeSubgroup A`. -/
theorem IsColHermiteNormalForm.zero_col_mul_mem {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ} (hA : A.IsColHermiteNormalForm)
    (j : Fin (m + 1)) :
    A.col 0 * A.col j ∈ Matrix.intLatticeSubgroup A := by
  rw [(hA.isUpperTriangular.col_mul_mem_iff_shift 0 j).1]
  have hzero : A.col 0 * A.col j - A 0 j • A.col 0 = 0 :=
    funext fun k ↦ hA.isUpperTriangular.col_mul_sub_smul_eq_zero 0 j (Fin.zero_le k)
  rw [hzero]
  exact (Matrix.intLatticeSubgroup A).zero_mem

/-- Whenever column `k` of `A` equals `(1 : Fin n → ℤ)`, `A.col j * A.col k` belongs to
`Matrix.intLatticeSubgroup A` for every `j`. -/
theorem col_mul_one_mem {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) {k : Fin n}
    (hk : A.col k = 1) (j : Fin n) :
    A.col j * A.col k ∈ Matrix.intLatticeSubgroup A := by
  rw [hk, mul_one]
  exact col_mem_intLatticeSubgroup A j

/-- Whenever column `k` of `A` equals `(1 : Fin n → ℤ)`, `A.col k * A.col j` belongs to
`Matrix.intLatticeSubgroup A` for every `j`. -/
theorem one_col_mul_mem {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) {k : Fin n}
    (hk : A.col k = 1) (j : Fin n) :
    A.col k * A.col j ∈ Matrix.intLatticeSubgroup A := by
  rw [hk, one_mul]
  exact col_mem_intLatticeSubgroup A j

end BackSubstitution

/-! ### Concrete `Fin 2` and `Fin 3` examples -/

section Examples

/-- Positive `Fin 2` example: `[[2, 1], [0, 1]]` is a subring matrix of determinant `2`, and it
equals the canonical column Hermite normal form of `NumberTheory.pairSubring 2 2 0 1`. -/
theorem isSubringMatrix_finTwo_example :
    let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 2
      | 0, 1 => 1
      | 1, 0 => 0
      | 1, 1 => 1
    A.IsSubringMatrix ∧ A.det = 2 ∧
      ∃ hS : (NumberTheory.pairSubring 2 2 0 1).toAddSubgroup.FiniteIndex,
        (NumberTheory.pairSubring 2 2 0 1).toAddSubgroup.hermiteNormalForm hS = A := by
  intro A
  have hHNF : A.IsColHermiteNormalForm := by
    rw [Matrix.isColHermiteNormalForm_iff]
    refine ⟨?_, ?_, ?_⟩
    · simp only [Matrix.IsUpperTriangular, Matrix.BlockTriangular, id_eq, Fin.forall_fin_two]
      decide
    · simp only [Fin.forall_fin_two]
      decide
    · simp only [Fin.forall_fin_two]
      decide
  have hlat : (NumberTheory.pairSubring 2 2 0 1).toAddSubgroup = Matrix.intLatticeSubgroup A := by
    ext v
    rw [Subring.mem_toAddSubgroup, NumberTheory.mem_pairSubring,
      ZMod.intCast_eq_intCast_iff_dvd_sub, Matrix.mem_intLatticeSubgroup_iff]
    constructor
    · rintro ⟨q, hq⟩
      norm_cast at hq
      refine ⟨![-q, v 1], funext fun i ↦ ?_⟩
      fin_cases i <;>
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, A]
      · change 2 * -q + 1 * v 1 = v 0
        linarith
      · change 0 * -q + 1 * v 1 = v 1
        linarith
    · rintro ⟨x, rfl⟩
      refine ⟨-x 0, ?_⟩
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, A]
      ring
  have hsub : A.IsSubringMatrix :=
    isSubringMatrix_iff_exists_subring.mpr ⟨hHNF, NumberTheory.pairSubring 2 2 0 1, hlat⟩
  have hdet : A.det = 2 := by
    rw [Matrix.det_fin_two]
    simp [A]
  have hfin : (NumberTheory.pairSubring 2 2 0 1).toAddSubgroup.FiniteIndex := by
    rw [hlat]
    exact hHNF.finiteIndex_intLatticeSubgroup
  refine ⟨hsub, hdet, hfin, ?_⟩
  rw [AddSubgroup.hermiteNormalForm_eq_iff]
  exact ⟨hHNF, hlat⟩

/-- Positive `Fin 3` example: `[[2, 0, 1], [0, 2, 1], [0, 0, 1]]` is a subring matrix of
determinant `4`. -/
theorem isSubringMatrix_finThree_example :
    let A : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 2
      | 0, 1 => 0
      | 0, 2 => 1
      | 1, 0 => 0
      | 1, 1 => 2
      | 1, 2 => 1
      | 2, 0 => 0
      | 2, 1 => 0
      | 2, 2 => 1
    A.IsSubringMatrix ∧ A.det = 4 := by
  intro A
  have hHNF : A.IsColHermiteNormalForm := by
    rw [Matrix.isColHermiteNormalForm_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      revert hij
      revert j
      revert i
      simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
      decide
    · simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
      decide
    · intro i j hij
      revert hij
      revert j
      revert i
      simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
      decide
  have hcol2 : A.col 2 = (1 : Fin 3 → ℤ) := by
    ext i
    fin_cases i <;> rfl
  have h1 : (1 : Fin 3 → ℤ) ∈ Matrix.intLatticeSubgroup A := by
    rw [← hcol2]
    exact col_mem_intLatticeSubgroup A 2
  have hcol : ∀ i j : Fin 3, A.col i * A.col j ∈ Matrix.intLatticeSubgroup A := by
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp only
    · exact hHNF.zero_col_mul_mem 0
    · exact hHNF.zero_col_mul_mem 1
    · exact hHNF.zero_col_mul_mem 2
    · rw [mul_comm]
      exact hHNF.zero_col_mul_mem 1
    · have h11 : A.col 1 * A.col 1 = (2 : ℤ) • A.col 1 := by
        ext r
        fin_cases r <;> rfl
      change A.col 1 * A.col 1 ∈ Matrix.intLatticeSubgroup A
      rw [h11]
      exact (Matrix.intLatticeSubgroup A).zsmul_mem (col_mem_intLatticeSubgroup A 1) 2
    · exact A.col_mul_one_mem hcol2 1
    · exact A.one_col_mul_mem hcol2 0
    · exact A.one_col_mul_mem hcol2 1
    · exact A.one_col_mul_mem hcol2 2
  refine ⟨Matrix.isSubringMatrix_iff.mpr ⟨hHNF, h1, hcol⟩, ?_⟩
  rw [hHNF.det_eq_prod, Fin.prod_univ_three]
  simp [A]

/-- Negative `Fin 2` example (failing `1 ∈ Col(A)`): `[[2, 0], [0, 2]]` is in column Hermite
normal form and closed under pairwise column products, yet `(1 : Fin 2 → ℤ)` does not belong to
`Matrix.intLatticeSubgroup A`, so it is not a subring matrix. -/
theorem not_isSubringMatrix_last_diag_example :
    let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 2
      | 0, 1 => 0
      | 1, 0 => 0
      | 1, 1 => 2
    A.IsColHermiteNormalForm ∧
      (∀ i j : Fin 2, A.col i * A.col j ∈ Matrix.intLatticeSubgroup A) ∧
      (1 : Fin 2 → ℤ) ∉ Matrix.intLatticeSubgroup A ∧
      ¬ A.IsSubringMatrix := by
  intro A
  have hHNF : A.IsColHermiteNormalForm := by
    rw [Matrix.isColHermiteNormalForm_iff]
    refine ⟨?_, ?_, ?_⟩
    · simp only [Matrix.IsUpperTriangular, Matrix.BlockTriangular, id_eq, Fin.forall_fin_two]
      decide
    · simp only [Fin.forall_fin_two]
      decide
    · simp only [Fin.forall_fin_two]
      decide
  have hcol : ∀ i j : Fin 2, A.col i * A.col j ∈ Matrix.intLatticeSubgroup A := by
    intro i j
    fin_cases i <;> fin_cases j
    · have h00 : A.col 0 * A.col 0 = (2 : ℤ) • A.col 0 := by
        ext r
        fin_cases r <;> rfl
      change A.col 0 * A.col 0 ∈ Matrix.intLatticeSubgroup A
      rw [h00]
      exact (Matrix.intLatticeSubgroup A).zsmul_mem (col_mem_intLatticeSubgroup A 0) 2
    · have h01 : A.col 0 * A.col 1 = 0 := by
        ext r
        fin_cases r <;> rfl
      change A.col 0 * A.col 1 ∈ Matrix.intLatticeSubgroup A
      rw [h01]
      exact (Matrix.intLatticeSubgroup A).zero_mem
    · have h10 : A.col 1 * A.col 0 = 0 := by
        ext r
        fin_cases r <;> rfl
      change A.col 1 * A.col 0 ∈ Matrix.intLatticeSubgroup A
      rw [h10]
      exact (Matrix.intLatticeSubgroup A).zero_mem
    · have h11 : A.col 1 * A.col 1 = (2 : ℤ) • A.col 1 := by
        ext r
        fin_cases r <;> rfl
      change A.col 1 * A.col 1 ∈ Matrix.intLatticeSubgroup A
      rw [h11]
      exact (Matrix.intLatticeSubgroup A).zsmul_mem (col_mem_intLatticeSubgroup A 1) 2
  have hnot_sub : ¬ A.IsSubringMatrix := by
    intro hA
    have hdiag1 := hA.last_diag_eq_one
    simp [A] at hdiag1
  have hnot_one : (1 : Fin 2 → ℤ) ∉ Matrix.intLatticeSubgroup A :=
    fun h1 ↦ hnot_sub (Matrix.isSubringMatrix_iff.mpr ⟨hHNF, h1, hcol⟩)
  exact ⟨hHNF, hcol, hnot_one, hnot_sub⟩

/-- Negative `Fin 3` example (failing `v₁² ∈ Col(A)`): `[[4, 1, 1], [0, 2, 1], [0, 0, 1]]` is in
column Hermite normal form and contains `(1 : Fin 3 → ℤ)` in its column lattice, yet
`A.col 1 * A.col 1 ∉ Matrix.intLatticeSubgroup A`, so it is not a subring matrix. -/
theorem not_isSubringMatrix_col_mul_example :
    let A : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 4
      | 0, 1 => 1
      | 0, 2 => 1
      | 1, 0 => 0
      | 1, 1 => 2
      | 1, 2 => 1
      | 2, 0 => 0
      | 2, 1 => 0
      | 2, 2 => 1
    A.IsColHermiteNormalForm ∧
      (1 : Fin 3 → ℤ) ∈ Matrix.intLatticeSubgroup A ∧
      A.col 1 * A.col 1 ∉ Matrix.intLatticeSubgroup A ∧
      ¬ A.IsSubringMatrix := by
  intro A
  have hHNF : A.IsColHermiteNormalForm := by
    rw [Matrix.isColHermiteNormalForm_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      revert hij
      revert j
      revert i
      simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
      decide
    · simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
      decide
    · intro i j hij
      revert hij
      revert j
      revert i
      simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
      decide
  have hcol2 : A.col 2 = (1 : Fin 3 → ℤ) := by
    ext i
    fin_cases i <;> rfl
  have h1 : (1 : Fin 3 → ℤ) ∈ Matrix.intLatticeSubgroup A := by
    rw [← hcol2]
    exact col_mem_intLatticeSubgroup A 2
  have h11_not_mem : A.col 1 * A.col 1 ∉ Matrix.intLatticeSubgroup A := by
    intro hmem
    have hshift := hHNF.isUpperTriangular.col_mul_mem_iff_shift 1 1
    have hw_mem : (A.col 1 * A.col 1 - A 1 1 • A.col 1) ∈ Matrix.intLatticeSubgroup A :=
      hshift.1.mp hmem
    have hw_tail : ∀ k : Fin 3, 0 < k → (A.col 1 * A.col 1 - A 1 1 • A.col 1) k = 0 := by
      intro k hk
      refine hshift.2 k ?_
      fin_cases k <;> simp_all
    have hdiag_ne : ∀ i : Fin 3, A i i ≠ 0 := fun i ↦ (hHNF.diag_pos i).ne'
    have hdvd := (hHNF.isUpperTriangular.mem_intLatticeSubgroup_iff_of_pos_eq_zero hdiag_ne
      hw_tail).mp hw_mem
    rw [col_mul_sub_smul_apply] at hdvd
    simp only [Matrix.of_apply, A] at hdvd
    omega
  refine ⟨hHNF, h1, h11_not_mem, fun hA ↦ h11_not_mem (hA.col_mul_mem 1 1)⟩

end Examples

end Matrix
