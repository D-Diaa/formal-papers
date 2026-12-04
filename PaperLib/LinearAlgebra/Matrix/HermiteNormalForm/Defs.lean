module

public import PaperLib.LinearAlgebra.Matrix.IntegerLattice

/-!
# Column Hermite Normal Form: Predicate, Determinant, and Uniqueness

This module defines the column Hermite normal form (HNF) predicate on square integer matrices and
proves canonical uniqueness of the column Hermite normal form generating a given integer lattice
subgroup of `Fin n → ℤ`:

1. **Column Hermite normal form matrices (`Matrix.IsColHermiteNormalForm`)**: upper-triangular
   square integer matrices `A : Matrix (Fin n) (Fin n) ℤ` with strictly positive diagonal entries
   `0 < A i i` and reduced superdiagonal entries `0 ≤ A i j < A i i` for `i < j`, together with
   identity and positive-diagonal specializations, entrywise nonnegativity, determinant formulas
   (`det_eq_prod`, `det_pos`, `det_ne_zero`), and lattice-index formulas
   (`index_intLatticeSubgroup`, `intCast_index_intLatticeSubgroup`,
   `finiteIndex_intLatticeSubgroup`).
2. **Triangular divisibility, remainder reduction, and uniqueness**: upper-triangular trailing-zero
   elimination and diagonal divisibility (`diag_dvd_of_mem_intLatticeSubgroup`), upper-triangular
   Euclidean remainder decomposition (`exists_mulVec_add_remainder`), and canonical uniqueness
   (`Matrix.eq_of_isColHermiteNormalForm_of_intLatticeSubgroup_eq`).

## Main declarations

* `Matrix.IsColHermiteNormalForm`, `Matrix.isColHermiteNormalForm_def`,
  `Matrix.isColHermiteNormalForm_iff`, `Matrix.IsColHermiteNormalForm.isUpperTriangular`,
  `Matrix.IsColHermiteNormalForm.eq_zero_of_lt`, `Matrix.IsColHermiteNormalForm.diag_pos`,
  `Matrix.IsColHermiteNormalForm.entry_nonneg`, `Matrix.IsColHermiteNormalForm.entry_lt_diag`,
  `Matrix.IsColHermiteNormalForm.nonneg`, `Matrix.IsColHermiteNormalForm.one`,
  `Matrix.IsColHermiteNormalForm.diagonal`: predicate and structural API for column HNF matrices.
* `Matrix.IsColHermiteNormalForm.det_eq_prod`, `Matrix.IsColHermiteNormalForm.det_pos`,
  `Matrix.IsColHermiteNormalForm.det_ne_zero`,
  `Matrix.IsColHermiteNormalForm.index_intLatticeSubgroup`,
  `Matrix.IsColHermiteNormalForm.intCast_index_intLatticeSubgroup`,
  `Matrix.IsColHermiteNormalForm.finiteIndex_intLatticeSubgroup`: determinant positivity and
  finite-index lattice formulas for column HNF matrices.
* `Matrix.IsUpperTriangular.diag_dvd_of_mem_intLatticeSubgroup`,
  `Matrix.IsUpperTriangular.exists_mulVec_add_remainder`,
  `Matrix.eq_of_isColHermiteNormalForm_of_intLatticeSubgroup_eq`,
  `Matrix.intLatticeSubgroup_eq_iff_eq_of_isColHermiteNormalForm`: triangular divisibility,
  Euclidean remainder reduction, and uniqueness of column Hermite normal forms.
-/

@[expose] public section

open scoped Matrix

/-! ### Column Hermite normal form predicate and determinant/index API -/

namespace Matrix

section DefinitionAndBasic

/-- A square integer matrix `A : Matrix (Fin n) (Fin n) ℤ` is in *column Hermite normal form* if
it is upper triangular (`A i j = 0` whenever `j < i`), every diagonal entry satisfies `0 < A i i`,
and every strictly superdiagonal entry satisfies `0 ≤ A i j` and `A i j < A i i` for `i < j`. -/
def IsColHermiteNormalForm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  A.IsUpperTriangular ∧ (∀ i : Fin n, 0 < A i i) ∧
    (∀ i j : Fin n, i < j → 0 ≤ A i j ∧ A i j < A i i)

/-- Definitional equation for `Matrix.IsColHermiteNormalForm`. -/
theorem isColHermiteNormalForm_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    A.IsColHermiteNormalForm = (A.IsUpperTriangular ∧ (∀ i : Fin n, 0 < A i i) ∧
      (∀ i j : Fin n, i < j → 0 ≤ A i j ∧ A i j < A i i)) :=
  rfl

/-- Characterization of `Matrix.IsColHermiteNormalForm` in terms of upper triangularity, positive
diagonal entries, and reduced superdiagonal entries. -/
@[simp, grind =]
theorem isColHermiteNormalForm_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} :
    A.IsColHermiteNormalForm ↔ A.IsUpperTriangular ∧ (∀ i : Fin n, 0 < A i i) ∧
      (∀ i j : Fin n, i < j → 0 ≤ A i j ∧ A i j < A i i) :=
  Iff.rfl

/-- A matrix in column Hermite normal form is upper triangular. -/
theorem IsColHermiteNormalForm.isUpperTriangular {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : A.IsColHermiteNormalForm) : A.IsUpperTriangular :=
  hA.1

/-- Every strictly subdiagonal entry of a column Hermite normal form matrix is zero. -/
theorem IsColHermiteNormalForm.eq_zero_of_lt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : A.IsColHermiteNormalForm) {i j : Fin n} (hij : j < i) : A i j = 0 :=
  hA.1 hij

/-- Every diagonal entry of a column Hermite normal form matrix is strictly positive. -/
theorem IsColHermiteNormalForm.diag_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : A.IsColHermiteNormalForm) (i : Fin n) : 0 < A i i :=
  hA.2.1 i

/-- Every strictly superdiagonal entry of a column Hermite normal form matrix is nonnegative. -/
theorem IsColHermiteNormalForm.entry_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : A.IsColHermiteNormalForm) {i j : Fin n} (hij : i < j) : 0 ≤ A i j :=
  (hA.2.2 i j hij).1

/-- Every strictly superdiagonal entry of a column Hermite normal form matrix is strictly less than
the diagonal entry in its row. -/
theorem IsColHermiteNormalForm.entry_lt_diag {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : A.IsColHermiteNormalForm) {i j : Fin n} (hij : i < j) : A i j < A i i :=
  (hA.2.2 i j hij).2

/-- Every entry of a column Hermite normal form matrix is nonnegative. -/
theorem IsColHermiteNormalForm.nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : A.IsColHermiteNormalForm) (i j : Fin n) : 0 ≤ A i j := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact hA.entry_nonneg hij
  · exact (hA.diag_pos i).le
  · rw [hA.eq_zero_of_lt hij]

/-- The `n × n` integer identity matrix is in column Hermite normal form. -/
theorem IsColHermiteNormalForm.one {n : ℕ} :
    (1 : Matrix (Fin n) (Fin n) ℤ).IsColHermiteNormalForm := by
  refine ⟨Matrix.blockTriangular_one, fun i ↦ by simp, fun i j hij ↦ ?_⟩
  rw [Matrix.one_apply_ne hij.ne, Matrix.one_apply_eq]
  exact ⟨le_rfl, zero_lt_one⟩

/-- Any diagonal integer matrix with strictly positive diagonal entries is in column Hermite
normal form. -/
theorem IsColHermiteNormalForm.diagonal {n : ℕ} {d : Fin n → ℤ} (hd : ∀ i : Fin n, 0 < d i) :
    (Matrix.diagonal d).IsColHermiteNormalForm := by
  refine ⟨Matrix.blockTriangular_diagonal d, fun i ↦ by simpa using hd i, fun i j hij ↦ ?_⟩
  rw [Matrix.diagonal_apply_ne d hij.ne, Matrix.diagonal_apply_eq]
  exact ⟨le_rfl, hd i⟩

/-- The determinant of a column Hermite normal form matrix equals the product of its diagonal
entries. -/
theorem IsColHermiteNormalForm.det_eq_prod {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : A.IsColHermiteNormalForm) : A.det = ∏ i : Fin n, A i i :=
  Matrix.det_of_isUpperTriangular hA.1

/-- The determinant of a column Hermite normal form matrix is strictly positive. -/
theorem IsColHermiteNormalForm.det_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : A.IsColHermiteNormalForm) : 0 < A.det := by
  rw [hA.det_eq_prod]
  exact Finset.prod_pos fun i _ ↦ hA.diag_pos i

/-- The determinant of a column Hermite normal form matrix is nonzero. -/
theorem IsColHermiteNormalForm.det_ne_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : A.IsColHermiteNormalForm) : A.det ≠ 0 :=
  hA.det_pos.ne'

/-- The index of the integer lattice subgroup generated by a column Hermite normal form matrix
`A` equals `A.det.natAbs`. -/
theorem IsColHermiteNormalForm.index_intLatticeSubgroup {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : A.IsColHermiteNormalForm) : (Matrix.intLatticeSubgroup A).index = A.det.natAbs :=
  Matrix.index_intLatticeSubgroup hA.det_ne_zero

/-- The integer-cast index of `Matrix.intLatticeSubgroup A` equals `A.det` when `A` is in column
Hermite normal form. -/
theorem IsColHermiteNormalForm.intCast_index_intLatticeSubgroup {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℤ} (hA : A.IsColHermiteNormalForm) :
    ((Matrix.intLatticeSubgroup A).index : ℤ) = A.det := by
  rw [hA.index_intLatticeSubgroup, Int.natAbs_of_nonneg hA.det_pos.le]

/-- The integer lattice subgroup generated by a column Hermite normal form matrix has finite
index in `Fin n → ℤ`. -/
theorem IsColHermiteNormalForm.finiteIndex_intLatticeSubgroup {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℤ} (hA : A.IsColHermiteNormalForm) :
    (Matrix.intLatticeSubgroup A).FiniteIndex := by
  rw [AddSubgroup.finiteIndex_iff, hA.index_intLatticeSubgroup]
  exact Int.natAbs_ne_zero.mpr hA.det_ne_zero

end DefinitionAndBasic

/-! ### Triangular divisibility, Euclidean remainder reduction, and uniqueness -/

section Uniqueness

private lemma mulVec_eq_zero_of_isUpperTriangular {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hU : A.IsUpperTriangular) (hdiag : ∀ i : Fin n, A i i ≠ 0) {x : Fin n → ℤ}
    {m : Fin n} (hm : ∀ k : Fin n, m < k → (A *ᵥ x) k = 0) :
    ∀ k : Fin n, m < k → x k = 0 := by
  classical
  by_contra hne
  push Not at hne
  let S : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ m < k ∧ x k ≠ 0
  have hS : S.Nonempty := by
    rcases hne with ⟨k, hmk, hxk⟩
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hmk, hxk⟩⟩
  let k₀ : Fin n := S.max' hS
  have hk₀_mem : k₀ ∈ S := S.max'_mem hS
  have hk₀_gt : m < k₀ := (Finset.mem_filter.mp hk₀_mem).2.1
  have hk₀_ne : x k₀ ≠ 0 := (Finset.mem_filter.mp hk₀_mem).2.2
  have hsum : (A *ᵥ x) k₀ = A k₀ k₀ * x k₀ := by
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_single k₀ ?_ (fun h ↦ absurd (Finset.mem_univ k₀) h)
    intro j _ hjk₀
    rcases lt_or_gt_of_ne hjk₀ with hlt | hgt
    · have hAkj : A k₀ j = 0 := hU hlt
      rw [hAkj, zero_mul]
    · have hj_not : j ∉ S := fun hjS ↦ (S.le_max' j hjS).not_gt hgt
      have hj_gt : m < j := hk₀_gt.trans hgt
      have hxj : x j = 0 := by
        by_contra hxj_ne
        exact hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_gt, hxj_ne⟩)
      rw [hxj, mul_zero]
  have hzero : A k₀ k₀ * x k₀ = 0 := hsum.symm.trans (hm k₀ hk₀_gt)
  exact (mul_ne_zero (hdiag k₀) hk₀_ne) hzero

/-- If `A : Matrix (Fin n) (Fin n) ℤ` is upper triangular with nonzero diagonal entries and
`v ∈ Matrix.intLatticeSubgroup A` vanishes on all coordinates strictly below index `m`, then
`A m m` divides `v m`. -/
theorem IsUpperTriangular.diag_dvd_of_mem_intLatticeSubgroup {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℤ} (hU : A.IsUpperTriangular) (hdiag : ∀ i : Fin n, A i i ≠ 0)
    {v : Fin n → ℤ} (hv : v ∈ Matrix.intLatticeSubgroup A) {m : Fin n}
    (hm : ∀ k : Fin n, m < k → v k = 0) : A m m ∣ v m := by
  obtain ⟨x, rfl⟩ := Matrix.mem_intLatticeSubgroup_iff.mp hv
  have hx : ∀ k : Fin n, m < k → x k = 0 := mulVec_eq_zero_of_isUpperTriangular hU hdiag hm
  refine ⟨x m, ?_⟩
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_single m ?_ (fun h ↦ absurd (Finset.mem_univ m) h)
  intro j _ hjm
  rcases lt_or_gt_of_ne hjm with hlt | hgt
  · have hAmj : A m j = 0 := hU hlt
    rw [hAmj, zero_mul]
  · rw [hx j hgt, mul_zero]

/-- Any upper-triangular integer matrix `A : Matrix (Fin n) (Fin n) ℤ` with strictly positive
diagonal entries reduces any vector `b : Fin n → ℤ` as `b = A *ᵥ y + r` with `0 ≤ r i < A i i`
for every coordinate `i`. -/
theorem IsUpperTriangular.exists_mulVec_add_remainder :
    ∀ {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ},
      A.IsUpperTriangular → (∀ i : Fin n, 0 < A i i) → ∀ b : Fin n → ℤ,
        ∃ y r : Fin n → ℤ, b = A *ᵥ y + r ∧ ∀ i : Fin n, 0 ≤ r i ∧ r i < A i i
  | 0, _, _, _, _ =>
    ⟨0, 0, funext fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | n + 1, A, hU, hdiag, b => by
    let A' : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j ↦ A i.castSucc j.castSucc
    have hU' : A'.IsUpperTriangular := fun i j hij ↦ hU (Fin.castSucc_lt_castSucc_iff.mpr hij)
    have hdiag' : ∀ i : Fin n, 0 < A' i i := fun i ↦ hdiag i.castSucc
    let d : ℤ := A (Fin.last n) (Fin.last n)
    have hd : 0 < d := hdiag (Fin.last n)
    let yLast : ℤ := b (Fin.last n) / d
    let rLast : ℤ := b (Fin.last n) % d
    let b' : Fin n → ℤ := fun i ↦ b i.castSucc - A i.castSucc (Fin.last n) * yLast
    obtain ⟨y', r', hb', hr'⟩ :=
      IsUpperTriangular.exists_mulVec_add_remainder hU' hdiag' b'
    refine ⟨Fin.snoc y' yLast, Fin.snoc r' rLast, ?_, ?_⟩
    · ext k
      refine Fin.lastCases ?_ ?_ k
      · simp only [Pi.add_apply, Fin.snoc_last, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
        have hzero : ∀ j : Fin n, A (Fin.last n) j.castSucc * y' j = 0 := fun j ↦ by
          have hAj : A (Fin.last n) j.castSucc = 0 := hU (Fin.castSucc_lt_last j)
          rw [hAj, zero_mul]
        simp only [Fin.snoc_castSucc, hzero, Finset.sum_const_zero, zero_add]
        exact (Int.mul_ediv_add_emod (b (Fin.last n)) d).symm
      · intro i
        have hi := congrFun hb' i
        simp only [b', Pi.add_apply, Fin.snoc_castSucc, Fin.snoc_last, Matrix.mulVec, dotProduct,
          Fin.sum_univ_castSucc] at hi ⊢
        simp only [A', Matrix.of_apply] at hi
        linarith
    · intro k
      refine Fin.lastCases ?_ ?_ k
      · simp only [Fin.snoc_last]
        exact ⟨Int.emod_nonneg _ hd.ne', Int.emod_lt_of_pos _ hd⟩
      · intro i
        simp only [Fin.snoc_castSucc]
        exact hr' i

/-- **Uniqueness of column Hermite normal form**: if two matrices `A, B : Matrix (Fin n) (Fin n) ℤ`
are both in column Hermite normal form and generate the same integer lattice subgroup, then
`A = B`. -/
theorem eq_of_isColHermiteNormalForm_of_intLatticeSubgroup_eq {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℤ} (hA : A.IsColHermiteNormalForm)
    (hB : B.IsColHermiteNormalForm)
    (heq : Matrix.intLatticeSubgroup A = Matrix.intLatticeSubgroup B) :
    A = B := by
  classical
  have hdiagA_ne : ∀ i : Fin n, A i i ≠ 0 := fun i ↦ (hA.diag_pos i).ne'
  have hdiagB_ne : ∀ i : Fin n, B i i ≠ 0 := fun i ↦ (hB.diag_pos i).ne'
  have hdiag_eq : ∀ j : Fin n, A j j = B j j := by
    intro j
    have hBcol_mem : B.col j ∈ Matrix.intLatticeSubgroup A := by
      rw [heq, Matrix.intLatticeSubgroup_eq_closure_cols]
      exact AddSubgroup.subset_closure (Set.mem_range_self j)
    have hAcol_mem : A.col j ∈ Matrix.intLatticeSubgroup B := by
      rw [← heq, Matrix.intLatticeSubgroup_eq_closure_cols]
      exact AddSubgroup.subset_closure (Set.mem_range_self j)
    have hAB_dvd : A j j ∣ B j j :=
      hA.isUpperTriangular.diag_dvd_of_mem_intLatticeSubgroup hdiagA_ne hBcol_mem
        fun k hk ↦ hB.eq_zero_of_lt hk
    have hBA_dvd : B j j ∣ A j j :=
      hB.isUpperTriangular.diag_dvd_of_mem_intLatticeSubgroup hdiagB_ne hAcol_mem
        fun k hk ↦ hA.eq_zero_of_lt hk
    exact Int.dvd_antisymm (hA.diag_pos j).le (hB.diag_pos j).le hAB_dvd hBA_dvd
  ext i j
  by_contra hij_ne
  let w : Fin n → ℤ := B.col j - A.col j
  have hw_mem : w ∈ Matrix.intLatticeSubgroup A := by
    refine (Matrix.intLatticeSubgroup A).sub_mem ?_ ?_
    · rw [heq, Matrix.intLatticeSubgroup_eq_closure_cols]
      exact AddSubgroup.subset_closure (Set.mem_range_self j)
    · rw [Matrix.intLatticeSubgroup_eq_closure_cols]
      exact AddSubgroup.subset_closure (Set.mem_range_self j)
  let S : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ w k ≠ 0
  have hi_mem : i ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, sub_ne_zero.mpr (Ne.symm hij_ne)⟩
  let i₀ : Fin n := S.max' ⟨i, hi_mem⟩
  have hi₀_ne : w i₀ ≠ 0 := (Finset.mem_filter.mp (S.max'_mem ⟨i, hi_mem⟩)).2
  have hi₀_above : ∀ k : Fin n, i₀ < k → w k = 0 := by
    intro k hk
    by_contra hwk
    have hk_mem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hwk⟩
    exact (S.le_max' k hk_mem).not_gt hk
  have hi₀_lt_j : i₀ < j := by
    by_contra hge
    have hj_le : j ≤ i₀ := not_lt.mp hge
    rcases lt_or_eq_of_le hj_le with hgt | hjeq
    · apply hi₀_ne
      simp [w, hB.eq_zero_of_lt hgt, hA.eq_zero_of_lt hgt]
    · apply hi₀_ne
      simp [w, hjeq, hdiag_eq i₀]
  have hdvd : A i₀ i₀ ∣ w i₀ :=
    hA.isUpperTriangular.diag_dvd_of_mem_intLatticeSubgroup hdiagA_ne hw_mem hi₀_above
  obtain ⟨q, hq⟩ := hdvd
  have hA_bounds : 0 ≤ A i₀ j ∧ A i₀ j < A i₀ i₀ :=
    ⟨hA.entry_nonneg hi₀_lt_j, hA.entry_lt_diag hi₀_lt_j⟩
  have hB_bounds : 0 ≤ B i₀ j ∧ B i₀ j < A i₀ i₀ :=
    ⟨hB.entry_nonneg hi₀_lt_j, (hB.entry_lt_diag hi₀_lt_j).trans_eq (hdiag_eq i₀).symm⟩
  have hq0 : q = 0 := by
    have hw_eq : w i₀ = B i₀ j - A i₀ j := rfl
    nlinarith
  apply hi₀_ne
  rw [hq, hq0, mul_zero]

/-- Two column Hermite normal form matrices generate the same integer lattice subgroup if and only
if they are equal. -/
theorem intLatticeSubgroup_eq_iff_eq_of_isColHermiteNormalForm {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℤ} (hA : A.IsColHermiteNormalForm)
    (hB : B.IsColHermiteNormalForm) :
    Matrix.intLatticeSubgroup A = Matrix.intLatticeSubgroup B ↔ A = B :=
  ⟨eq_of_isColHermiteNormalForm_of_intLatticeSubgroup_eq hA hB, congrArg Matrix.intLatticeSubgroup⟩

end Uniqueness

end Matrix
