/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.LinearAlgebra.CompressedSparseRow

/-!
# Compressed Sparse Column (CSC), ELLPACK, and Compressed Diagonal (CDS) Storage

Reusable numerical linear algebra infrastructure for column-oriented and fixed-width sparse matrix
storage formats together with algebraic Sparse Matrix-Vector Multiplication (SpMV). All results are
proved unconditionally under standard Lean axioms:

1. **Compressed Sparse Column (`Matrix.CSC`)**: monotone column pointers `colptr : Fin (n + 1) → ℕ`,
   column-wise duplicate-free row indices `rowids : Fin nnz → Fin m`, values `values : Fin nnz → R`,
   column slices `colSlice`, owning column `colOfIdx`, matrix reconstruction `toMatrix`, transpose
   duality `CSC.transposeCSR : CSC m n nnz R ≃ CSR n m nnz R`, nonzero bound `nnz_toMatrix_le`,
   and column-scatter SpMV `CSC.mulVec` (`mulVec_eq_toMatrix_mulVec`).
2. **Row-Compressed ELLPACK (`Matrix.EllpackRow`)**: fixed row-width `vals` and `colids` with
   duplicate-free active column indices `colids_nodup_active`, matrix reconstruction `toMatrix`,
   row-wise SpMV `mulVec`, and trailing zero-slot column-index repetition `padColids`.
3. **Column-Compressed ELLPACK (`Matrix.EllpackCol`)**: fixed column-width `vals` and `rowids` with
   duplicate-free active row indices `rowids_nodup_active`, duality `transposeEllpackRow`,
   matrix reconstruction `toMatrix`, column-scatter SpMV `mulVec`, and trailing zero-slot
   row-index repetition `padRowids`.
4. **Compressed Diagonal (`Matrix.CompressedDiag`)**: injective diagonal offsets
   `offsets : Fin k → ℤ`, diagonal entries `vals : Matrix (Fin n) (Fin k) R`, clipped loop bounds
   `diagStartNat` and `diagEndNat`, reconstruction `toMatrix`, and clipped-loop `mulVec`.
5. **Non-Vacuity & Sharpness Witnesses (`Matrix.exists_ellpack_cds_witnesses`)**: positive `3 × 3`
   witnesses across CSC, ELLPACK (with padding), and CDS, plus negative width/diagonal bounds.

## Main definitions

- `Matrix.CSC`, `Matrix.CSC.transposeCSR`, `Matrix.CSC.colSlice`, `Matrix.CSC.colOfIdx`,
  `Matrix.CSC.toMatrix`, `Matrix.CSC.mulVec`: CSC representation, CSR transpose duality, column
  slices, dense reconstruction, and column-scatter SpMV.
- `Matrix.EllpackRow`, `Matrix.EllpackRow.toMatrix`, `Matrix.EllpackRow.mulVec`,
  `Matrix.EllpackRow.padColids`: row-compressed ELLPACK representation, reconstruction, row-wise
  SpMV, and trailing-zero column-index padding.
- `Matrix.EllpackCol`, `Matrix.EllpackCol.transposeEllpackRow`, `Matrix.EllpackCol.toMatrix`,
  `Matrix.EllpackCol.mulVec`, `Matrix.EllpackCol.padRowids`: column-compressed ELLPACK
  representation, row-ELLPACK transpose duality, reconstruction, column-scatter SpMV, and
  trailing-zero row-index padding.
- `Matrix.CompressedDiag`, `Matrix.CompressedDiag.toMatrix`, `Matrix.CompressedDiag.diagStartNat`,
  `Matrix.CompressedDiag.diagEndNat`, `Matrix.CompressedDiag.mulVec`: Compressed Diagonal Storage
  (CDS / DIA), clipped row-loop bounds, reconstruction, and diagonal-wise SpMV.

## Main results

- `Matrix.CSC.toMatrix_transposeCSR`, `Matrix.CSC.nnz_toMatrix_le`,
  `Matrix.CSC.mulVec_eq_toMatrix_mulVec`: transpose duality, entry-count sparsity bound, and CSC
  SpMV correctness over arbitrary semirings.
- `Matrix.EllpackRow.toMatrix_apply_colids`, `Matrix.EllpackRow.mulVec_eq_toMatrix_mulVec`,
  `Matrix.EllpackRow.padColids_toMatrix`, `Matrix.EllpackRow.padColids_mulVec`: active-slot
  recovery, SpMV correctness, and padding invariance for row-compressed ELLPACK.
- `Matrix.EllpackCol.toMatrix_transposeEllpackRow`, `Matrix.EllpackCol.toMatrix_apply_rowids`,
  `Matrix.EllpackCol.mulVec_eq_toMatrix_mulVec`, `Matrix.EllpackCol.padRowids_toMatrix`,
  `Matrix.EllpackCol.padRowids_mulVec`: transpose duality, SpMV correctness, and padding invariance
  for column-compressed ELLPACK.
- `Matrix.CompressedDiag.toMatrix_apply_add`,
  `Matrix.CompressedDiag.mem_Ico_diagStartNat_diagEndNat_iff`,
  `Matrix.CompressedDiag.mulVec_eq_toMatrix_mulVec`: diagonal recovery, clipped-loop interval
  characterization, and CDS SpMV correctness.
- `Matrix.exists_ellpack_cds_witnesses`: `Fin 3` positive and negative sharpness witnesses.

## References

* Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., Society for Industrial and
  Applied Mathematics (SIAM), Philadelphia, PA, 2003, Chapter 3, §3.4, doi:10.1137/1.9780898718003,
  ISBN 978-0-89871-534-7.
* T. A. Davis, *Direct Methods for Sparse Linear Systems*, Society for Industrial and Applied
  Mathematics (SIAM), Philadelphia, PA, 2006, Chapter 2, doi:10.1137/1.9780898718881.
* G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University Press,
  Baltimore, MD, 2013, §11.1, doi:10.56021/9781421407944, ISBN 978-1-4214-0794-4.

## Tags

sparse matrix, CSC, ELLPACK, compressed diagonal storage, SpMV
-/

public section

namespace Matrix

/-! ### 1. Compressed Sparse Column (CSC) Storage and SpMV -/

/-- Compressed Sparse Column (CSC) representation of an `m × n` matrix with `nnz` stored slots. -/
@[ext]
structure CSC (m n nnz : ℕ) (R : Type*) where
  /-- Column pointer array of length `n + 1` (0-based CSR/CSC offsets). -/
  colptr : Fin (n + 1) → ℕ
  /-- Row index array of length `nnz`. -/
  rowids : Fin nnz → Fin m
  /-- Stored entry value array of length `nnz`. -/
  values : Fin nnz → R
  /-- Initial column pointer is `0`. -/
  colptr_zero : colptr 0 = 0
  /-- Terminal column pointer equals `nnz`. -/
  colptr_last : colptr (Fin.last n) = nnz
  /-- Column pointers are monotone nondecreasing. -/
  colptr_mono : Monotone colptr
  /-- Row indices are duplicate-free within every column slice. -/
  rowids_nodup_per_col :
    ∀ (c : Fin n) (i j : Fin nnz),
      colptr c.castSucc ≤ i.val → i.val < colptr c.succ →
      colptr c.castSucc ≤ j.val → j.val < colptr c.succ →
      rowids i = rowids j → i = j

namespace CSC

variable {m n nnz : ℕ} {R : Type*}

/-- Canonical duality equivalence between `CSC m n nnz R` and `CSR n m nnz R`. -/
@[expose]
def transposeCSR : CSC m n nnz R ≃ CSR n m nnz R where
  toFun C := ⟨C.colptr, C.rowids, C.values, C.colptr_zero, C.colptr_last, C.colptr_mono,
    C.rowids_nodup_per_col⟩
  invFun D := ⟨D.rowptr, D.colids, D.values, D.rowptr_zero, D.rowptr_last, D.rowptr_mono,
    D.colids_nodup_per_row⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The finite set of CSC storage indices belonging to column `c : Fin n`. -/
@[expose]
def colSlice (C : CSC m n nnz R) (c : Fin n) : Finset (Fin nnz) :=
  Finset.univ.filter fun i : Fin nnz ↦ C.colptr c.castSucc ≤ i.val ∧ i.val < C.colptr c.succ

/-- Definitional unfolding of `CSC.colSlice`. -/
theorem colSlice_def (C : CSC m n nnz R) (c : Fin n) :
    C.colSlice c = Finset.univ.filter fun i : Fin nnz ↦
      C.colptr c.castSucc ≤ i.val ∧ i.val < C.colptr c.succ := rfl

/-- Membership characterization for `CSC.colSlice`. -/
@[simp, grind =]
theorem mem_colSlice_iff (C : CSC m n nnz R) (c : Fin n) (i : Fin nnz) :
    i ∈ C.colSlice c ↔ C.colptr c.castSucc ≤ i.val ∧ i.val < C.colptr c.succ := by
  simp [colSlice_def]

/-- Distinct columns have disjoint column slices. -/
theorem disjoint_colSlice (C : CSC m n nnz R) {c₁ c₂ : Fin n} (h : c₁ ≠ c₂) :
    Disjoint (C.colSlice c₁) (C.colSlice c₂) := C.transposeCSR.disjoint_rowSlice h

/-- The unique owning column `c : Fin n` of a CSC storage index `i : Fin nnz`. -/
@[expose]
def colOfIdx (C : CSC m n nnz R) (i : Fin nnz) : Fin n := C.transposeCSR.rowOfIdx i

/-- Definitional unfolding of `CSC.colOfIdx`. -/
theorem colOfIdx_def (C : CSC m n nnz R) (i : Fin nnz) :
    C.colOfIdx i = C.transposeCSR.rowOfIdx i := rfl

/-- Characterization of `C.colOfIdx i = c` in terms of column-pointer bounds. -/
@[simp]
theorem colOfIdx_eq_iff (C : CSC m n nnz R) (i : Fin nnz) (c : Fin n) :
    C.colOfIdx i = c ↔ C.colptr c.castSucc ≤ i.val ∧ i.val < C.colptr c.succ :=
  C.transposeCSR.rowOfIdx_eq_iff i c

/-- Every CSC storage index `i` lies in the slice of its owning column `C.colOfIdx i`. -/
theorem mem_colSlice_colOfIdx (C : CSC m n nnz R) (i : Fin nnz) :
    i ∈ C.colSlice (C.colOfIdx i) := C.transposeCSR.mem_rowSlice_rowOfIdx i

/-- Column slices partition `Finset.univ : Finset (Fin nnz)`. -/
@[simp]
theorem biUnion_colSlice (C : CSC m n nnz R) :
    Finset.univ.biUnion C.colSlice = Finset.univ := C.transposeCSR.biUnion_rowSlice

/-- Matrix reconstruction from a CSC representation over any additive commutative monoid. -/
@[expose]
def toMatrix [AddCommMonoid R] (C : CSC m n nnz R) : Matrix (Fin m) (Fin n) R :=
  Matrix.of fun r c ↦ ∑ i ∈ C.colSlice c, if C.rowids i = r then C.values i else 0

/-- Definitional unfolding of `CSC.toMatrix`. -/
theorem toMatrix_def [AddCommMonoid R] (C : CSC m n nnz R) :
    C.toMatrix = Matrix.of fun r c ↦
      ∑ i ∈ C.colSlice c, if C.rowids i = r then C.values i else 0 := rfl

/-- Entrywise evaluation formula for `CSC.toMatrix`. -/
@[simp, grind =]
theorem toMatrix_apply [AddCommMonoid R] (C : CSC m n nnz R) (r : Fin m) (c : Fin n) :
    C.toMatrix r c = ∑ i ∈ C.colSlice c, if C.rowids i = r then C.values i else 0 := rfl

/-- Reconstructing from `C.transposeCSR` yields the transpose `C.toMatrixᵀ`. -/
@[simp]
theorem toMatrix_transposeCSR [AddCommMonoid R] (C : CSC m n nnz R) :
    C.transposeCSR.toMatrix = C.toMatrixᵀ := by ext c r; rfl

/-- On any active column-slice slot `i`, `C.toMatrix (C.rowids i) c` recovers `C.values i`. -/
@[grind =]
theorem toMatrix_apply_rowids_of_mem_colSlice [AddCommMonoid R] (C : CSC m n nnz R)
    {c : Fin n} {i : Fin nnz} (hi : i ∈ C.colSlice c) :
    C.toMatrix (C.rowids i) c = C.values i :=
  C.transposeCSR.toMatrix_apply_colids_of_mem_rowSlice hi

/-- At any CSC storage slot `i`, `C.toMatrix (C.rowids i) (C.colOfIdx i)` equals `C.values i`. -/
theorem toMatrix_rowids_colOfIdx [AddCommMonoid R] (C : CSC m n nnz R) (i : Fin nnz) :
    C.toMatrix (C.rowids i) (C.colOfIdx i) = C.values i :=
  C.toMatrix_apply_rowids_of_mem_colSlice (C.mem_colSlice_colOfIdx i)

private lemma nnz_transpose_eq [Zero R] (A : Matrix (Fin m) (Fin n) R) :
    (Aᵀ).nnz = A.nnz := by
  rw [nnz_def, nnz_def]
  have himg : (Aᵀ).supportPattern = Prod.swap '' A.supportPattern := by
    ext ⟨c, r⟩; simp [mem_supportPattern_iff]
  rw [himg, Set.ncard_image_of_injective _ Prod.swap_injective]

/-- The number of nonzero entries in `C.toMatrix` is at most the CSC slot count `nnz`. -/
theorem nnz_toMatrix_le [AddCommMonoid R] (C : CSC m n nnz R) : C.toMatrix.nnz ≤ nnz := by
  rw [← nnz_transpose_eq C.toMatrix, ← C.toMatrix_transposeCSR]
  exact C.transposeCSR.nnz_toMatrix_le

/-- Column-scatter sparse matrix-vector product over any semiring `R`. -/
@[expose]
def mulVec [Semiring R] (C : CSC m n nnz R) (x : Fin n → R) : Fin m → R :=
  ∑ c : Fin n, ∑ i ∈ C.colSlice c, Pi.single (C.rowids i) (C.values i * x c)

/-- Definitional unfolding of `CSC.mulVec`. -/
theorem mulVec_def [Semiring R] (C : CSC m n nnz R) (x : Fin n → R) :
    C.mulVec x = ∑ c : Fin n, ∑ i ∈ C.colSlice c, Pi.single (C.rowids i) (C.values i * x c) := rfl

/-- Row-wise coordinate evaluation of `CSC.mulVec`. -/
@[simp, grind =]
theorem mulVec_apply [Semiring R] (C : CSC m n nnz R) (x : Fin n → R) (r : Fin m) :
    C.mulVec x r =
      ∑ c : Fin n, ∑ i ∈ C.colSlice c, if C.rowids i = r then C.values i * x c else 0 := by
  simp only [mulVec_def, Finset.sum_apply, Pi.single_apply, eq_comm]

/-- `CSC.mulVec` coincides with dense matrix-vector multiplication `C.toMatrix *ᵥ x`. -/
@[simp]
theorem mulVec_eq_toMatrix_mulVec [Semiring R] (C : CSC m n nnz R) (x : Fin n → R) :
    C.mulVec x = C.toMatrix *ᵥ x := by
  ext r
  rw [mulVec_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [toMatrix_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with h
  · rfl
  · exact (zero_mul (x c)).symm

end CSC

/-! ### 2. Row-Compressed ELLPACK Storage and SpMV -/

/-- Fixed-width row-compressed ELLPACK storage of an `m × n` matrix with row width `k`. -/
@[ext]
structure EllpackRow (m n k : ℕ) (R : Type*) [Zero R] where
  /-- Stored entry value matrix of size `m × k`. -/
  vals : Matrix (Fin m) (Fin k) R
  /-- Column index matrix of size `m × k`. -/
  colids : Matrix (Fin m) (Fin k) (Fin n)
  /-- Nonzero entries within each row have distinct column indices. -/
  colids_nodup_active :
    ∀ (r : Fin m) (j₁ j₂ : Fin k),
      vals r j₁ ≠ 0 → vals r j₂ ≠ 0 → colids r j₁ = colids r j₂ → j₁ = j₂

namespace EllpackRow

variable {m n k : ℕ} {R : Type*}

/-- Matrix reconstruction from a row-compressed ELLPACK representation. -/
@[expose]
def toMatrix [AddCommMonoid R] (E : EllpackRow m n k R) : Matrix (Fin m) (Fin n) R :=
  Matrix.of fun r c ↦ ∑ j : Fin k, if E.colids r j = c then E.vals r j else 0

/-- Definitional unfolding of `EllpackRow.toMatrix`. -/
theorem toMatrix_def [AddCommMonoid R] (E : EllpackRow m n k R) :
    E.toMatrix = Matrix.of fun r c ↦ ∑ j : Fin k, if E.colids r j = c then E.vals r j else 0 := rfl

/-- Entrywise evaluation formula for `EllpackRow.toMatrix`. -/
@[simp, grind =]
theorem toMatrix_apply [AddCommMonoid R] (E : EllpackRow m n k R) (r : Fin m) (c : Fin n) :
    E.toMatrix r c = ∑ j : Fin k, if E.colids r j = c then E.vals r j else 0 := rfl

/-- On any active slot (`E.vals r j ≠ 0`), `E.toMatrix r (E.colids r j)` recovers `E.vals r j`. -/
theorem toMatrix_apply_colids [AddCommMonoid R] (E : EllpackRow m n k R) (r : Fin m) (j : Fin k)
    (hne : E.vals r j ≠ 0) :
    E.toMatrix r (E.colids r j) = E.vals r j := by
  rw [toMatrix_apply, Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'
    by_cases hval : E.vals r j' = 0
    · simp [hval]
    · have hcol : E.colids r j' ≠ E.colids r j := fun hc ↦
        hj' (E.colids_nodup_active r j' j hval hne hc)
      simp [hcol]
  · intro hnot; exact (hnot (Finset.mem_univ _)).elim

/-- Row-wise sparse matrix-vector product over any semiring `R`. -/
@[expose]
def mulVec [Semiring R] (E : EllpackRow m n k R) (x : Fin n → R) : Fin m → R :=
  fun r ↦ ∑ j : Fin k, E.vals r j * x (E.colids r j)

/-- Definitional unfolding of `EllpackRow.mulVec`. -/
theorem mulVec_def [Semiring R] (E : EllpackRow m n k R) (x : Fin n → R) :
    E.mulVec x = fun r ↦ ∑ j : Fin k, E.vals r j * x (E.colids r j) := rfl

/-- Row-wise coordinate evaluation of `EllpackRow.mulVec`. -/
@[simp, grind =]
theorem mulVec_apply [Semiring R] (E : EllpackRow m n k R) (x : Fin n → R) (r : Fin m) :
    E.mulVec x r = ∑ j : Fin k, E.vals r j * x (E.colids r j) := rfl

/-- `EllpackRow.mulVec` coincides with dense matrix-vector multiplication `E.toMatrix *ᵥ x`. -/
@[simp]
theorem mulVec_eq_toMatrix_mulVec [Semiring R] (E : EllpackRow m n k R) (x : Fin n → R) :
    E.mulVec x = E.toMatrix *ᵥ x := by
  ext r
  rw [mulVec_apply, Matrix.mulVec, dotProduct]
  have hsum : ∀ c : Fin n,
      E.toMatrix r c * x c = ∑ j : Fin k, if E.colids r j = c then E.vals r j * x c else 0 := by
    intro c
    rw [toMatrix_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with h
    · rfl
    · exact zero_mul (x c)
  simp_rw [hsum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single (E.colids r j)]
  · simp
  · intro c _ hne; simp [Ne.symm hne]
  · intro hnot; exact (hnot (Finset.mem_univ _)).elim

private noncomputable def paddedColid [Zero R] (E : EllpackRow m n k R) (r : Fin m)
    (j : Fin k) : Fin n := by
  classical
  let S := Finset.univ.filter fun l : Fin k ↦ l ≤ j ∧ E.vals r l ≠ 0
  exact if h : S.Nonempty then E.colids r (S.max' h) else E.colids r j

private lemma paddedColid_eq_of_max [Zero R] (E : EllpackRow m n k R) (r : Fin m)
    {ℓ j : Fin k} (hℓ : E.vals r ℓ ≠ 0) (hle : ℓ ≤ j)
    (hzero : ∀ t : Fin k, ℓ < t → t ≤ j → E.vals r t = 0) :
    paddedColid E r j = E.colids r ℓ := by
  classical
  unfold paddedColid
  set S := Finset.univ.filter fun l : Fin k ↦ l ≤ j ∧ E.vals r l ≠ 0
  have hℓ_mem : ℓ ∈ S := by simp [S, hle, hℓ]
  have hne_set : S.Nonempty := ⟨ℓ, hℓ_mem⟩
  have hmax : S.max' hne_set = ℓ := by
    refine le_antisymm ?_ (Finset.le_max' S ℓ hℓ_mem)
    have hmem := Finset.max'_mem S hne_set
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    by_contra hlt
    push Not at hlt
    exact hmem.2 (hzero _ hlt hmem.1)
  simp [hne_set, hmax]

private lemma paddedColid_of_ne_zero [Zero R] (E : EllpackRow m n k R) (r : Fin m) (j : Fin k)
    (hne : E.vals r j ≠ 0) :
    paddedColid E r j = E.colids r j :=
  paddedColid_eq_of_max E r hne le_rfl fun _ hlt hle ↦ (not_le_of_gt hlt hle).elim

/-- Trailing-zero column-index padding repeating the last active column index in each row. -/
noncomputable def padColids [Zero R] (E : EllpackRow m n k R) : EllpackRow m n k R where
  vals := E.vals
  colids := Matrix.of fun r j ↦ paddedColid E r j
  colids_nodup_active r j₁ j₂ h₁ h₂ hc := by
    simp only [Matrix.of_apply, paddedColid_of_ne_zero E r j₁ h₁,
      paddedColid_of_ne_zero E r j₂ h₂] at hc
    exact E.colids_nodup_active r j₁ j₂ h₁ h₂ hc

/-- Padding column indices leaves the stored value matrix `vals` unchanged. -/
@[simp]
theorem padColids_vals [Zero R] (E : EllpackRow m n k R) : E.padColids.vals = E.vals := by
  unfold padColids; rfl

/-- Active slots preserve their original column indices under `padColids`. -/
theorem padColids_colids_of_ne_zero [Zero R] (E : EllpackRow m n k R) (r : Fin m) (j : Fin k)
    (hne : E.vals r j ≠ 0) : E.padColids.colids r j = E.colids r j := by
  unfold padColids; exact paddedColid_of_ne_zero E r j hne

/-- Trailing zero slots `ℓ + 1, ..., j` after an active slot `ℓ` copy `E.colids r ℓ`. -/
theorem padColids_colids_eq_of_trailing_zero [Zero R] (E : EllpackRow m n k R) (r : Fin m)
    {ℓ j : Fin k} (hℓ : E.vals r ℓ ≠ 0) (hle : ℓ ≤ j)
    (hzero : ∀ t : Fin k, ℓ < t → t ≤ j → E.vals r t = 0) :
    E.padColids.colids r j = E.colids r ℓ := by
  unfold padColids
  exact paddedColid_eq_of_max E r hℓ hle hzero

/-- Trailing-zero column-index padding preserves dense matrix reconstruction `toMatrix`. -/
@[simp]
theorem padColids_toMatrix [AddCommMonoid R] (E : EllpackRow m n k R) :
    E.padColids.toMatrix = E.toMatrix := by
  ext r c
  simp only [toMatrix_apply, padColids_vals]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hval : E.vals r j = 0
  · simp [hval]
  · simp [padColids_colids_of_ne_zero E r j hval]

/-- Trailing-zero column-index padding preserves row-wise ELLPACK SpMV. -/
theorem padColids_mulVec [Semiring R] (E : EllpackRow m n k R) (x : Fin n → R) :
    E.padColids.mulVec x = E.mulVec x := by
  rw [mulVec_eq_toMatrix_mulVec, mulVec_eq_toMatrix_mulVec, padColids_toMatrix]

end EllpackRow

/-! ### 3. Column-Compressed ELLPACK Storage and SpMV -/

/-- Fixed-width column-compressed ELLPACK storage of an `m × n` matrix with column height `k`. -/
@[ext]
structure EllpackCol (m n k : ℕ) (R : Type*) [Zero R] where
  /-- Stored entry value matrix of size `k × n`. -/
  vals : Matrix (Fin k) (Fin n) R
  /-- Row index matrix of size `k × n`. -/
  rowids : Matrix (Fin k) (Fin n) (Fin m)
  /-- Nonzero entries within each column have distinct row indices. -/
  rowids_nodup_active :
    ∀ (c : Fin n) (i₁ i₂ : Fin k),
      vals i₁ c ≠ 0 → vals i₂ c ≠ 0 → rowids i₁ c = rowids i₂ c → i₁ = i₂

namespace EllpackCol

variable {m n k : ℕ} {R : Type*}

/-- Canonical duality equivalence between `EllpackCol m n k R` and `EllpackRow n m k R`. -/
@[expose]
def transposeEllpackRow [Zero R] : EllpackCol m n k R ≃ EllpackRow n m k R where
  toFun E := ⟨E.valsᵀ, E.rowidsᵀ, fun c i₁ i₂ h₁ h₂ hr ↦ E.rowids_nodup_active c i₁ i₂ h₁ h₂ hr⟩
  invFun F := ⟨F.valsᵀ, F.colidsᵀ, fun c i₁ i₂ h₁ h₂ hr ↦ F.colids_nodup_active c i₁ i₂ h₁ h₂ hr⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Matrix reconstruction from a column-compressed ELLPACK representation. -/
@[expose]
def toMatrix [AddCommMonoid R] (E : EllpackCol m n k R) : Matrix (Fin m) (Fin n) R :=
  Matrix.of fun r c ↦ ∑ i : Fin k, if E.rowids i c = r then E.vals i c else 0

/-- Definitional unfolding of `EllpackCol.toMatrix`. -/
theorem toMatrix_def [AddCommMonoid R] (E : EllpackCol m n k R) :
    E.toMatrix = Matrix.of fun r c ↦ ∑ i : Fin k, if E.rowids i c = r then E.vals i c else 0 := rfl

/-- Entrywise evaluation formula for `EllpackCol.toMatrix`. -/
@[simp, grind =]
theorem toMatrix_apply [AddCommMonoid R] (E : EllpackCol m n k R) (r : Fin m) (c : Fin n) :
    E.toMatrix r c = ∑ i : Fin k, if E.rowids i c = r then E.vals i c else 0 := rfl

/-- Reconstructing from `E.transposeEllpackRow` yields the transpose `E.toMatrixᵀ`. -/
@[simp]
theorem toMatrix_transposeEllpackRow [AddCommMonoid R] (E : EllpackCol m n k R) :
    E.transposeEllpackRow.toMatrix = E.toMatrixᵀ := by ext c r; rfl

/-- On any active slot (`E.vals i c ≠ 0`), `E.toMatrix (E.rowids i c) c` recovers `E.vals i c`. -/
theorem toMatrix_apply_rowids [AddCommMonoid R] (E : EllpackCol m n k R) (i : Fin k) (c : Fin n)
    (hne : E.vals i c ≠ 0) :
    E.toMatrix (E.rowids i c) c = E.vals i c :=
  E.transposeEllpackRow.toMatrix_apply_colids c i hne

/-- Column-scatter sparse matrix-vector product over any semiring `R`. -/
@[expose]
def mulVec [Semiring R] (E : EllpackCol m n k R) (x : Fin n → R) : Fin m → R :=
  ∑ c : Fin n, ∑ i : Fin k, Pi.single (E.rowids i c) (E.vals i c * x c)

/-- Definitional unfolding of `EllpackCol.mulVec`. -/
theorem mulVec_def [Semiring R] (E : EllpackCol m n k R) (x : Fin n → R) :
    E.mulVec x = ∑ c : Fin n, ∑ i : Fin k, Pi.single (E.rowids i c) (E.vals i c * x c) := rfl

/-- Row-wise coordinate evaluation of `EllpackCol.mulVec`. -/
@[simp, grind =]
theorem mulVec_apply [Semiring R] (E : EllpackCol m n k R) (x : Fin n → R) (r : Fin m) :
    E.mulVec x r = ∑ c : Fin n, ∑ i : Fin k, if E.rowids i c = r then E.vals i c * x c else 0 := by
  simp only [mulVec_def, Finset.sum_apply, Pi.single_apply, eq_comm]

/-- `EllpackCol.mulVec` coincides with dense matrix-vector multiplication `E.toMatrix *ᵥ x`. -/
@[simp]
theorem mulVec_eq_toMatrix_mulVec [Semiring R] (E : EllpackCol m n k R) (x : Fin n → R) :
    E.mulVec x = E.toMatrix *ᵥ x := by
  ext r
  rw [mulVec_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [toMatrix_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with h
  · rfl
  · exact (zero_mul (x c)).symm

/-- Trailing-zero row-index padding repeating the last active row index in each column. -/
@[expose]
noncomputable def padRowids [Zero R] (E : EllpackCol m n k R) : EllpackCol m n k R :=
  (transposeEllpackRow (m := m) (n := n) (k := k) (R := R)).symm E.transposeEllpackRow.padColids

/-- Padding row indices leaves the stored value matrix `vals` unchanged. -/
@[simp]
theorem padRowids_vals [Zero R] (E : EllpackCol m n k R) : E.padRowids.vals = E.vals := by
  change (E.transposeEllpackRow.padColids.vals)ᵀ = E.vals
  rw [EllpackRow.padColids_vals]; rfl

/-- Active slots preserve their original row indices under `padRowids`. -/
theorem padRowids_rowids_of_ne_zero [Zero R] (E : EllpackCol m n k R) (i : Fin k) (c : Fin n)
    (hne : E.vals i c ≠ 0) : E.padRowids.rowids i c = E.rowids i c :=
  E.transposeEllpackRow.padColids_colids_of_ne_zero c i hne

/-- Trailing zero slots `ℓ + 1, ..., i` after an active slot `ℓ` copy `E.rowids ℓ c`. -/
theorem padRowids_rowids_eq_of_trailing_zero [Zero R] (E : EllpackCol m n k R) (c : Fin n)
    {ℓ i : Fin k} (hℓ : E.vals ℓ c ≠ 0) (hle : ℓ ≤ i)
    (hzero : ∀ t : Fin k, ℓ < t → t ≤ i → E.vals t c = 0) :
    E.padRowids.rowids i c = E.rowids ℓ c :=
  E.transposeEllpackRow.padColids_colids_eq_of_trailing_zero c hℓ hle hzero

/-- Trailing-zero row-index padding preserves dense matrix reconstruction `toMatrix`. -/
@[simp]
theorem padRowids_toMatrix [AddCommMonoid R] (E : EllpackCol m n k R) :
    E.padRowids.toMatrix = E.toMatrix := by
  rw [← Matrix.transpose_transpose E.padRowids.toMatrix, ← toMatrix_transposeEllpackRow]
  change (E.transposeEllpackRow.padColids.toMatrix)ᵀ = E.toMatrix
  rw [EllpackRow.padColids_toMatrix, toMatrix_transposeEllpackRow, Matrix.transpose_transpose]

/-- Trailing-zero row-index padding preserves column-wise ELLPACK SpMV. -/
theorem padRowids_mulVec [Semiring R] (E : EllpackCol m n k R) (x : Fin n → R) :
    E.padRowids.mulVec x = E.mulVec x := by
  rw [mulVec_eq_toMatrix_mulVec, mulVec_eq_toMatrix_mulVec, padRowids_toMatrix]

end EllpackCol

/-! ### 4. Compressed Diagonal Storage (CDS / DIA) and SpMV -/

/-- Compressed Diagonal Storage (CDS / DIA) of an `n × n` matrix with `k` stored diagonals. -/
@[ext]
structure CompressedDiag (n k : ℕ) (R : Type*) where
  /-- Diagonal offsets `ν = j - i` for each of the `k` stored diagonals. -/
  offsets : Fin k → ℤ
  /-- Stored diagonal entries `vals i r = a_{i, i + offsets r}` (`n × k`). -/
  vals : Matrix (Fin n) (Fin k) R
  /-- Stored diagonal offsets are pairwise distinct. -/
  offsets_inj : Function.Injective offsets

namespace CompressedDiag

variable {n k : ℕ} {R : Type*}

/-- Matrix reconstruction from a Compressed Diagonal Storage representation. -/
@[expose]
def toMatrix [AddCommMonoid R] (D : CompressedDiag n k R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    ∑ r : Fin k, if (j.val : ℤ) - (i.val : ℤ) = D.offsets r then D.vals i r else 0

/-- Definitional unfolding of `CompressedDiag.toMatrix`. -/
theorem toMatrix_def [AddCommMonoid R] (D : CompressedDiag n k R) :
    D.toMatrix = Matrix.of fun i j ↦
      ∑ r : Fin k, if (j.val : ℤ) - (i.val : ℤ) = D.offsets r then D.vals i r else 0 := rfl

/-- Entrywise evaluation formula for `CompressedDiag.toMatrix`. -/
@[simp, grind =]
theorem toMatrix_apply [AddCommMonoid R] (D : CompressedDiag n k R) (i j : Fin n) :
    D.toMatrix i j =
      ∑ r : Fin k, if (j.val : ℤ) - (i.val : ℤ) = D.offsets r then D.vals i r else 0 := rfl

/-- Along any valid diagonal coordinate `j = i + D.offsets r`, `D.toMatrix i j = D.vals i r`. -/
theorem toMatrix_apply_add [AddCommMonoid R] (D : CompressedDiag n k R) (i : Fin n) (r : Fin k)
    (h : 0 ≤ (i.val : ℤ) + D.offsets r ∧ (i.val : ℤ) + D.offsets r < n) :
    D.toMatrix i ⟨Int.toNat ((i.val : ℤ) + D.offsets r), by omega⟩ = D.vals i r := by
  rw [toMatrix_apply, Finset.sum_eq_single r]
  · split_ifs with hdiff
    · rfl
    · exfalso; apply hdiff; dsimp only; omega
  · intro r' _ hr'
    split_ifs with hdiff
    · exfalso; apply hr'; apply D.offsets_inj; dsimp only at hdiff; omega
    · rfl
  · intro hnot; exact (hnot (Finset.mem_univ _)).elim

/-- 0-based inclusive start row index `max(0, -ν)` for diagonal offset `ν` in dimension `n`. -/
@[expose]
def diagStartNat (_n : ℕ) (ν : ℤ) : ℕ := Int.toNat (max 0 (-ν))

/-- Definitional unfolding of `CompressedDiag.diagStartNat`. -/
theorem diagStartNat_def (n : ℕ) (ν : ℤ) : diagStartNat n ν = Int.toNat (max 0 (-ν)) := rfl

/-- 0-based exclusive end row index `max(0, min(n, n - ν))` for diagonal offset `ν`. -/
@[expose]
def diagEndNat (n : ℕ) (ν : ℤ) : ℕ := Int.toNat (max 0 (min (n : ℤ) ((n : ℤ) - ν)))

/-- Definitional unfolding of `CompressedDiag.diagEndNat`. -/
theorem diagEndNat_def (n : ℕ) (ν : ℤ) :
    diagEndNat n ν = Int.toNat (max 0 (min (n : ℤ) ((n : ℤ) - ν))) := rfl

/-- Membership in the clipped row range `[diagStartNat n ν, diagEndNat n ν)` is equivalent to
both `i` and `i + ν` lying in `[0, n)`. -/
theorem mem_Ico_diagStartNat_diagEndNat_iff (n i : ℕ) (ν : ℤ) :
    i ∈ Finset.Ico (diagStartNat n ν) (diagEndNat n ν) ↔
      i < n ∧ 0 ≤ (i : ℤ) + ν ∧ (i : ℤ) + ν < (n : ℤ) := by
  simp only [Finset.mem_Ico, diagStartNat_def, diagEndNat_def]
  omega

/-- Diagonal-by-diagonal clipped-loop sparse matrix-vector product over any semiring `R`. -/
@[expose]
def mulVec [Semiring R] (D : CompressedDiag n k R) (x : Fin n → R) : Fin n → R :=
  ∑ r : Fin k, ∑ i ∈ Finset.Ico (diagStartNat n (D.offsets r)) (diagEndNat n (D.offsets r)),
    if hi : i < n then
      Pi.single (⟨i, hi⟩ : Fin n)
        (D.vals ⟨i, hi⟩ r *
          x ⟨Int.toNat ((i : ℤ) + D.offsets r) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt hi)⟩)
    else 0

/-- Definitional unfolding of `CompressedDiag.mulVec`. -/
theorem mulVec_def [Semiring R] (D : CompressedDiag n k R) (x : Fin n → R) :
    D.mulVec x =
      ∑ r : Fin k, ∑ i ∈ Finset.Ico (diagStartNat n (D.offsets r)) (diagEndNat n (D.offsets r)),
        if hi : i < n then
          Pi.single (⟨i, hi⟩ : Fin n)
            (D.vals ⟨i, hi⟩ r *
              x ⟨Int.toNat ((i : ℤ) + D.offsets r) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt hi)⟩)
        else 0 :=
  rfl

/-- Row-wise coordinate evaluation of `CompressedDiag.mulVec`. -/
theorem mulVec_apply [Semiring R] (D : CompressedDiag n k R) (x : Fin n → R) (i₀ : Fin n) :
    D.mulVec x i₀ =
      ∑ r : Fin k,
        if h : 0 ≤ (i₀.val : ℤ) + D.offsets r ∧ (i₀.val : ℤ) + D.offsets r < n then
          D.vals i₀ r * x ⟨Int.toNat ((i₀.val : ℤ) + D.offsets r), by omega⟩
        else 0 := by
  rw [mulVec_def]
  simp only [Finset.sum_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases h : 0 ≤ (i₀.val : ℤ) + D.offsets r ∧ (i₀.val : ℤ) + D.offsets r < n
  · -- Step 1: When `i₀ + offsets r` is in bounds, only `i = i₀.val` contributes.
    have hmem : i₀.val ∈ Finset.Ico (diagStartNat n (D.offsets r)) (diagEndNat n (D.offsets r)) :=
      (mem_Ico_diagStartNat_diagEndNat_iff n i₀.val (D.offsets r)).mpr ⟨i₀.isLt, h⟩
    rw [Finset.sum_eq_single i₀.val]
    · split_ifs with hi
      · have hmod :
            Int.toNat ((i₀.val : ℤ) + D.offsets r) % n =
              Int.toNat ((i₀.val : ℤ) + D.offsets r) :=
          Nat.mod_eq_of_lt (by omega)
        simp only [Pi.single_eq_same]; congr 2; exact Fin.ext hmod
      · exact absurd i₀.isLt hi
    · intro i _ hne
      split_ifs with hi
      · have hfin : (⟨i, hi⟩ : Fin n) ≠ i₀ := fun heq ↦ hne (congrArg Fin.val heq)
        exact Pi.single_eq_of_ne hfin.symm _
      · rfl
    · intro hnot; exact (hnot hmem).elim
  · -- Step 2: When `i₀ + offsets r` is out of bounds, no index in the clipped range hits `i₀`.
    split_ifs
    refine Finset.sum_eq_zero fun i hi_mem ↦ ?_
    have hi_prop := (mem_Ico_diagStartNat_diagEndNat_iff n i (D.offsets r)).mp hi_mem
    split_ifs with hi
    · have hfin : (⟨i, hi⟩ : Fin n) ≠ i₀ := by intro heq; subst heq; exact h hi_prop.2
      exact Pi.single_eq_of_ne hfin.symm _
    · rfl

/-- `CompressedDiag.mulVec` coincides with dense matrix-vector multiplication `D.toMatrix *ᵥ x`. -/
@[simp]
theorem mulVec_eq_toMatrix_mulVec [Semiring R] (D : CompressedDiag n k R) (x : Fin n → R) :
    D.mulVec x = D.toMatrix *ᵥ x := by
  ext i₀
  rw [mulVec_apply, Matrix.mulVec, dotProduct]
  -- Step 1: Expand `(D.toMatrix *ᵥ x) i₀` and swap the sums over columns `j` and diagonals `r`.
  have hsum : ∀ j : Fin n,
      D.toMatrix i₀ j * x j =
        ∑ r : Fin k, if (j.val : ℤ) - (i₀.val : ℤ) = D.offsets r then D.vals i₀ r * x j else 0 := by
    intro j
    rw [toMatrix_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs with h
    · rfl
    · exact zero_mul (x j)
  simp_rw [hsum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  -- Step 2: Match each diagonal `r` term against `j₀ = i₀ + offsets r` when in bounds.
  by_cases h : 0 ≤ (i₀.val : ℤ) + D.offsets r ∧ (i₀.val : ℤ) + D.offsets r < n
  · split_ifs
    let j₀ : Fin n := ⟨Int.toNat ((i₀.val : ℤ) + D.offsets r), by omega⟩
    symm
    rw [Finset.sum_eq_single j₀]
    · split_ifs with hdiff
      · rfl
      · exfalso; apply hdiff; dsimp [j₀]; omega
    · intro j _ hne
      split_ifs with hdiff
      · exfalso; apply hne; ext; dsimp [j₀]; omega
      · rfl
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  · split_ifs
    symm
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with hdiff
    · exact absurd ⟨by omega, by omega⟩ h
    · rfl

end CompressedDiag

/-! ### 5. Non-Vacuity and Sharpness Witnesses on `Fin 3` -/

/-- Positive and negative non-vacuity witnesses on `Fin 3` over `ℤ`. -/
theorem exists_ellpack_cds_witnesses :
    (∃ C : CSC 3 3 4 ℤ,
      C.mulVec ![1, 2, 3] = C.toMatrix *ᵥ ![1, 2, 3] ∧ C.toMatrix.nnz ≤ 4) ∧
    (∃ E : EllpackRow 3 3 2 ℤ,
      E.vals 0 1 = 0 ∧ E.colids 0 1 ≠ E.colids 0 0 ∧
      E.padColids.colids 0 1 = E.colids 0 0 ∧
      E.padColids.toMatrix = E.toMatrix ∧
      E.mulVec ![1, 2, 3] = E.toMatrix *ᵥ ![1, 2, 3]) ∧
    (∃ F : EllpackCol 3 3 2 ℤ,
      F.mulVec ![1, 2, 3] = F.toMatrix *ᵥ ![1, 2, 3]) ∧
    (∃ D : CompressedDiag 3 3 ℤ,
      D.mulVec ![1, 2, 3] = D.toMatrix *ᵥ ![1, 2, 3]) ∧
    (¬ ∃ E₁ : EllpackRow 3 3 1 ℤ,
      E₁.toMatrix = ![![1, 1, 0], ![0, 0, 0], ![0, 0, 0]]) ∧
    (¬ ∃ D₁ : CompressedDiag 3 1 ℤ,
      D₁.toMatrix = ![![1, 1, 0], ![0, 1, 0], ![0, 0, 1]]) := by
  let C : CSC 3 3 4 ℤ :=
    { colptr := ![0, 2, 3, 4], rowids := ![0, 1, 1, 2], values := ![2, -1, 3, 4],
      colptr_zero := rfl, colptr_last := rfl,
      colptr_mono := fun a b hab ↦ by revert a b hab; decide,
      rowids_nodup_per_col := fun c i j hi₁ hi₂ hj₁ hj₂ hr ↦ by
        revert c i j hi₁ hi₂ hj₁ hj₂ hr; decide }
  let E : EllpackRow 3 3 2 ℤ :=
    { vals := ![![5, 0], ![-1, 2], ![0, 3]], colids := ![![1, 2], ![0, 1], ![0, 2]],
      colids_nodup_active := fun r j₁ j₂ h₁ h₂ hc ↦ by
        fin_cases r <;> fin_cases j₁ <;> fin_cases j₂ <;> simp_all }
  let F : EllpackCol 3 3 2 ℤ :=
    { vals := ![![2, 0, 4], ![-1, 3, 0]], rowids := ![![0, 0, 2], ![1, 1, 0]],
      rowids_nodup_active := fun c i₁ i₂ h₁ h₂ hr ↦ by
        fin_cases c <;> fin_cases i₁ <;> fin_cases i₂ <;> simp_all }
  let D : CompressedDiag 3 3 ℤ :=
    { offsets := ![-1, 0, 1], vals := ![![0, 2, -1], ![-1, 2, -1], ![-1, 2, 0]],
      offsets_inj := fun a b hab ↦ by revert a b hab; decide }
  refine ⟨⟨C, C.mulVec_eq_toMatrix_mulVec _, C.nnz_toMatrix_le⟩,
    ⟨E, by simp [E], by simp [E], ?_, E.padColids_toMatrix, E.mulVec_eq_toMatrix_mulVec _⟩,
    ⟨F, F.mulVec_eq_toMatrix_mulVec _⟩, ⟨D, D.mulVec_eq_toMatrix_mulVec _⟩, ?_, ?_⟩
  · exact E.padColids_colids_eq_of_trailing_zero 0 (ℓ := 0) (j := 1) (by simp [E]) (by decide)
      (fun t ht₁ ht₂ ↦ by fin_cases t <;> simp [E] at ht₁ ht₂ ⊢)
  · rintro ⟨E₁, hmat⟩
    have h00 := congrFun (congrFun hmat 0) 0
    have h01 := congrFun (congrFun hmat 0) 1
    simp only [EllpackRow.toMatrix_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h01
    split_ifs at h00 h01 <;> omega
  · rintro ⟨D₁, hmat⟩
    have h00 := congrFun (congrFun hmat 0) 0
    have h01 := congrFun (congrFun hmat 0) 1
    simp only [CompressedDiag.toMatrix_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h01
    split_ifs at h00 h01 <;> omega

end Matrix
