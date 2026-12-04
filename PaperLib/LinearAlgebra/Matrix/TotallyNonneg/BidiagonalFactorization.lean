module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyNonneg
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import TauCeti.LinearAlgebra.Matrix.Minor

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import PaperLib.Analysis.TotalPositivity.Basic
import PaperLib.LinearAlgebra.Matrix.TotallyNonneg.Basic
import PaperLib.LinearAlgebra.Matrix.TotallyNonneg.CrossSymmetric
import PaperLib.LinearAlgebra.Matrix.TotallyNonneg.Whitney
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Whitney Bidiagonal Factorization, Cryer LDU Decomposition, and Karlin Principal Minors

This module establishes the three structural theorems for invertible totally nonnegative matrices
over an arbitrary strictly linearly ordered field `K`:

1. **Whitney's Bidiagonal Factorization (1952; Fallat–Johnson, Theorem 2.2.2)**:
   Every totally nonnegative matrix `A : Matrix (Fin n) (Fin n) K` with `A.det ≠ 0` factors as
   `A = whitneyLowerProd n w * diagonal d * whitneyUpperProd n w'`
   for nonnegative weights `w, w' : ℕ → ℕ → K` and strictly positive diagonal `d : Fin n → K`,
   as well as in list-product form
   (`PaperLib.Matrix.IsTotallyNonneg.exists_list_bidiagonal_factorization`) and upper-diagonal-lower
   order (`PaperLib.Matrix.IsTotallyNonneg.exists_bidiagonal_factorization_upper_left`).
2. **Cryer's Gaussian LDU Decomposition (1973/1976)**:
   `A.IsTotallyNonneg ∧ A.det ≠ 0` holds if and only if `A = L * diagonal d * U` with `L` lower
   unitriangular and totally nonnegative, `U` upper unitriangular and totally nonnegative, and
   `∀ i, 0 < d i` (`PaperLib.Matrix.IsTotallyNonneg.exists_ldu_decomposition`,
   `PaperLib.Matrix.isTotallyNonneg_and_det_ne_zero_iff_ldu`).
3. **Karlin's Principal Minors Positivity Theorem (1968)**:
   Every principal minor of an invertible totally nonnegative matrix is strictly positive:
   `0 < (A.submatrix r r).det` for every `StrictMono r : Fin k → Fin n`
   (`PaperLib.Matrix.IsTotallyNonneg.det_submatrix_self_pos_of_det_ne_zero`), and
   `0 < A.principalMinor I` for every `I : Finset (Fin n)`
   (`PaperLib.Matrix.IsTotallyNonneg.forall_principalMinor_pos_of_det_ne_zero`).

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Matrix.lowerBidiagElem`, `PaperLib.Matrix.upperBidiagElem`: elementary adjacent
  bidiagonal matrices.
* `PaperLib.Matrix.whitneyLowerCol`, `PaperLib.Matrix.whitneyUpperCol`,
  `PaperLib.Matrix.whitneyLowerProd`, `PaperLib.Matrix.whitneyUpperProd`: ordered Whitney
  bidiagonal products.

## Main results

* `PaperLib.Matrix.diagonal_mul_transvection`, `PaperLib.Matrix.transvection_mul_diagonal`,
  `PaperLib.Matrix.diagonal_mul_whitneyLowerProd`, `PaperLib.Matrix.whitneyUpperProd_mul_diagonal`:
  commutation of diagonal matrices across transvections and Whitney bidiagonal products.
* `PaperLib.Matrix.IsTotallyNonneg.exists_bidiagonal_factorization`,
  `PaperLib.Matrix.IsTotallyNonneg.exists_list_bidiagonal_factorization`,
  `PaperLib.Matrix.IsTotallyNonneg.exists_bidiagonal_factorization_upper_left`,
  `PaperLib.Matrix.isTotallyNonneg_and_det_ne_zero_iff_bidiagonal`.
* `PaperLib.Matrix.IsTotallyNonneg.exists_ldu_decomposition`,
  `PaperLib.Matrix.isTotallyNonneg_and_det_ne_zero_iff_ldu`.
* `PaperLib.Matrix.IsTotallyNonneg.det_submatrix_self_pos_of_det_ne_zero`,
  `PaperLib.Matrix.IsTotallyNonneg.forall_principalMinor_pos_of_det_ne_zero`,
  `PaperLib.Matrix.IsTotallyNonneg.det_ne_zero_iff_forall_principalMinor_pos`.

## References

* A. M. Whitney, *A reduction theorem for totally positive matrices*, J. Analyse Math. 2 (1952),
  88–92.
* C. W. Cryer, *The LU-factorization of totally positive matrices*, Linear Algebra Appl. 7 (1973),
  83–92.
* C. W. Cryer, *Some properties of totally positive matrices*, Linear Algebra Appl. 15 (1976),
  1–25.
* S. Karlin, *Total Positivity*, Vol. I, Stanford University Press, 1968.
* S. Fomin and A. Zelevinsky, *Total positivity: tests and parametrizations*, Math. Intelligencer
  22 (2000), 23–33.
* S. M. Fallat and C. R. Johnson, *Totally Nonnegative Matrices*, Princeton University Press, 2011.
* A. Pinkus, *Totally Positive Matrices*, Cambridge University Press, 2010.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

section TransvectionAPI

private lemma list_prod_transpose {n : ℕ} {R : Type*} [CommRing R]
    (L : List (Matrix (Fin n) (Fin n) R)) :
    L.prodᵀ = (L.reverse.map Matrix.transpose).prod := by
  induction L with
  | nil => simp
  | cons M Ms ih =>
    simp [Matrix.transpose_mul, ih, List.prod_append]

private lemma prod_map_prod {n : ℕ} {R : Type*} [CommRing R] {α : Type*}
    (L : List α) (g : α → List (Matrix (Fin n) (Fin n) R)) :
    (L.map fun x ↦ (g x).prod).prod = (L.flatMap g).prod := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp [List.flatMap_cons, List.prod_append, ih]

private lemma list_prod_isTotallyNonneg {n : ℕ} {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (L : List (Matrix (Fin n) (Fin n) R))
    (hL : ∀ M ∈ L, M.IsTotallyNonneg) : L.prod.IsTotallyNonneg := by
  induction L with
  | nil => simp
  | cons M Ms ih =>
    simp only [List.prod_cons]
    exact IsTotallyNonneg.mul_of_ordered (hL M List.mem_cons_self)
      (ih fun N hN ↦ hL N (List.mem_cons_of_mem M hN))

private lemma list_prod_isLowerTriangular {n : ℕ} {R : Type*} [CommRing R]
    (L : List (Matrix (Fin n) (Fin n) R))
    (hL : ∀ M ∈ L, M.IsLowerTriangular) : L.prod.IsLowerTriangular := by
  induction L with
  | nil => simpa using blockTriangular_one
  | cons M Ms ih =>
    simp only [List.prod_cons]
    exact (hL M List.mem_cons_self).mul (ih fun N hN ↦ hL N (List.mem_cons_of_mem M hN))

private lemma list_prod_diag_eq_one_of_lower {n : ℕ} {R : Type*} [CommRing R]
    (L : List (Matrix (Fin n) (Fin n) R))
    (hL : ∀ M ∈ L, M.IsLowerTriangular) (hd : ∀ M ∈ L, ∀ i, M i i = 1) (i : Fin n) :
    L.prod i i = 1 := by
  induction L with
  | nil => simp
  | cons M Ms ih =>
    simp only [List.prod_cons]
    rw [mul_apply_diag_of_isLowerTriangular (hL M List.mem_cons_self)
      (list_prod_isLowerTriangular Ms fun N hN ↦ hL N (List.mem_cons_of_mem M hN)) i,
      hd M List.mem_cons_self i,
      ih (fun N hN ↦ hL N (List.mem_cons_of_mem M hN))
        (fun N hN ↦ hd N (List.mem_cons_of_mem M hN)),
      mul_one]

/-- Transposing a transvection matrix exchanges its row and column indices. -/
theorem transvection_transpose {ι R : Type*} [DecidableEq ι] [CommRing R]
    (i j : ι) (c : R) : (transvection i j c)ᵀ = transvection j i c := by
  ext a b
  simp only [transpose_apply, transvection, Matrix.add_apply, Matrix.one_apply,
    Matrix.single, Matrix.of_apply, eq_comm, and_comm]

/-- A transvection `transvection i j c` with `j < i` is lower triangular. -/
theorem isLowerTriangular_transvection_of_lt {ι R : Type*} [Preorder ι] [DecidableEq ι]
    [CommRing R] {i j : ι} (hij : j < i) (c : R) :
    (transvection i j c).IsLowerTriangular :=
  blockTriangular_transvection' hij.le c

/-- A transvection `transvection i j c` with `i < j` is upper triangular. -/
theorem isUpperTriangular_transvection_of_lt {ι R : Type*} [Preorder ι] [DecidableEq ι]
    [CommRing R] {i j : ι} (hij : i < j) (c : R) :
    (transvection i j c).IsUpperTriangular :=
  blockTriangular_transvection hij.le c

/-- Diagonal entries of `transvection i j c` equal `1` whenever `i ≠ j`. -/
theorem transvection_apply_diag {ι R : Type*} [DecidableEq ι] [CommRing R]
    {i j : ι} (hij : i ≠ j) (c : R) (a : ι) :
    transvection i j c a a = 1 := by
  simp only [transvection, Matrix.add_apply, Matrix.one_apply, ite_true,
    Matrix.single, Matrix.of_apply]
  split_ifs with h
  · exact absurd (h.1.trans h.2.symm) hij
  · exact add_zero 1

/-- Commuting a diagonal matrix past a transvection over any commutative ring, provided
`d i * c = c' * d j`. -/
theorem diagonal_mul_transvection_eq {ι R : Type*} [DecidableEq ι] [Fintype ι] [CommRing R]
    (d : ι → R) (i j : ι) (c c' : R) (hc : d i * c = c' * d j) :
    diagonal d * transvection i j c = transvection i j c' * diagonal d := by
  ext a b
  simp only [diagonal_mul, mul_diagonal, transvection, Matrix.add_apply, Matrix.one_apply,
    Matrix.single, Matrix.of_apply, mul_add, add_mul]
  congr 1
  · by_cases hab : a = b <;> simp [hab, mul_comm]
  · simp only [mul_ite, ite_mul, mul_zero, zero_mul]
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩
      exact hc
    · rfl

/-- Commuting a diagonal matrix left-to-right past a transvection over a field when `d j ≠ 0`. -/
theorem diagonal_mul_transvection {ι K : Type*} [DecidableEq ι] [Fintype ι] [Field K]
    (d : ι → K) (i j : ι) (c : K) (hd : d j ≠ 0) :
    diagonal d * transvection i j c = transvection i j (d i * c * (d j)⁻¹) * diagonal d :=
  diagonal_mul_transvection_eq d i j c (d i * c * (d j)⁻¹) (by
    rw [mul_assoc, inv_mul_cancel₀ hd, mul_one])

/-- Commuting a diagonal matrix right-to-left past a transvection over a field when `d i ≠ 0`. -/
theorem transvection_mul_diagonal {ι K : Type*} [DecidableEq ι] [Fintype ι] [Field K]
    (d : ι → K) (i j : ι) (c : K) (hd : d i ≠ 0) :
    transvection i j c * diagonal d = diagonal d * transvection i j ((d i)⁻¹ * c * d j) :=
  (diagonal_mul_transvection_eq d i j ((d i)⁻¹ * c * d j) c (by
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hd, one_mul])).symm

end TransvectionAPI

section BidiagElemAndProducts

/-- The elementary lower bidiagonal matrix `1 + c E_{k+1, k}` of size `n × n`, defaulting to `1`
when `n ≤ k + 1`. -/
def lowerBidiagElem (n k : ℕ) {R : Type*} [CommRing R] (c : R) : Matrix (Fin n) (Fin n) R :=
  if hk : k + 1 < n then transvection ⟨k + 1, hk⟩ ⟨k, Nat.lt_of_succ_lt hk⟩ c else 1

/-- Definitional equation for `PaperLib.Matrix.lowerBidiagElem`. -/
theorem lowerBidiagElem_def (n k : ℕ) {R : Type*} [CommRing R] (c : R) :
    lowerBidiagElem n k c =
      if hk : k + 1 < n then transvection ⟨k + 1, hk⟩ ⟨k, Nat.lt_of_succ_lt hk⟩ c else 1 := by
  rfl

@[simp]
theorem lowerBidiagElem_of_lt {n k : ℕ} {R : Type*} [CommRing R] (hk : k + 1 < n) (c : R) :
    lowerBidiagElem n k c = transvection ⟨k + 1, hk⟩ ⟨k, Nat.lt_of_succ_lt hk⟩ c := by
  rw [lowerBidiagElem_def]
  split_ifs
  rfl

@[simp]
theorem lowerBidiagElem_of_ge {n k : ℕ} {R : Type*} [CommRing R] (hk : n ≤ k + 1) (c : R) :
    lowerBidiagElem n k c = 1 := by
  rw [lowerBidiagElem_def]
  split_ifs with h
  · exact absurd h (not_lt_of_ge hk)
  · rfl

@[simp]
theorem lowerBidiagElem_zero (n k : ℕ) {R : Type*} [CommRing R] :
    lowerBidiagElem n k (0 : R) = 1 := by
  rw [lowerBidiagElem_def]
  split_ifs <;> simp

/-- The elementary upper bidiagonal matrix `1 + c E_{k, k+1}` of size `n × n`, defaulting to `1`
when `n ≤ k + 1`. -/
def upperBidiagElem (n k : ℕ) {R : Type*} [CommRing R] (c : R) : Matrix (Fin n) (Fin n) R :=
  if hk : k + 1 < n then transvection ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ c else 1

/-- Definitional equation for `PaperLib.Matrix.upperBidiagElem`. -/
theorem upperBidiagElem_def (n k : ℕ) {R : Type*} [CommRing R] (c : R) :
    upperBidiagElem n k c =
      if hk : k + 1 < n then transvection ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ c else 1 := by
  rfl

@[simp]
theorem upperBidiagElem_of_lt {n k : ℕ} {R : Type*} [CommRing R] (hk : k + 1 < n) (c : R) :
    upperBidiagElem n k c = transvection ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ c := by
  rw [upperBidiagElem_def]
  split_ifs
  rfl

@[simp]
theorem upperBidiagElem_of_ge {n k : ℕ} {R : Type*} [CommRing R] (hk : n ≤ k + 1) (c : R) :
    upperBidiagElem n k c = 1 := by
  rw [upperBidiagElem_def]
  split_ifs with h
  · exact absurd h (not_lt_of_ge hk)
  · rfl

@[simp]
theorem upperBidiagElem_zero (n k : ℕ) {R : Type*} [CommRing R] :
    upperBidiagElem n k (0 : R) = 1 := by
  rw [upperBidiagElem_def]
  split_ifs <;> simp

@[simp]
theorem lowerBidiagElem_transpose (n k : ℕ) {R : Type*} [CommRing R] (c : R) :
    (lowerBidiagElem n k c)ᵀ = upperBidiagElem n k c := by
  rw [lowerBidiagElem_def, upperBidiagElem_def]
  split_ifs with hk
  · exact transvection_transpose _ _ c
  · exact transpose_one

@[simp]
theorem upperBidiagElem_transpose (n k : ℕ) {R : Type*} [CommRing R] (c : R) :
    (upperBidiagElem n k c)ᵀ = lowerBidiagElem n k c := by
  rw [← lowerBidiagElem_transpose, transpose_transpose]

theorem isLowerTriangular_lowerBidiagElem (n k : ℕ) {R : Type*} [CommRing R] (c : R) :
    (lowerBidiagElem n k c).IsLowerTriangular := by
  rw [lowerBidiagElem_def]
  split_ifs with hk
  · exact isLowerTriangular_transvection_of_lt (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k)) c
  · exact blockTriangular_one

theorem isUpperTriangular_upperBidiagElem (n k : ℕ) {R : Type*} [CommRing R] (c : R) :
    (upperBidiagElem n k c).IsUpperTriangular := by
  rw [← lowerBidiagElem_transpose]
  exact (isLowerTriangular_lowerBidiagElem n k c).transpose

@[simp]
theorem lowerBidiagElem_apply_diag (n k : ℕ) {R : Type*} [CommRing R] (c : R) (i : Fin n) :
    lowerBidiagElem n k c i i = 1 := by
  rw [lowerBidiagElem_def]
  split_ifs with hk
  · exact transvection_apply_diag (Fin.ne_of_gt (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))) c i
  · simp

@[simp]
theorem upperBidiagElem_apply_diag (n k : ℕ) {R : Type*} [CommRing R] (c : R) (i : Fin n) :
    upperBidiagElem n k c i i = 1 := by
  rw [← lowerBidiagElem_transpose, transpose_apply, lowerBidiagElem_apply_diag]

@[simp]
theorem det_lowerBidiagElem (n k : ℕ) {R : Type*} [CommRing R] (c : R) :
    (lowerBidiagElem n k c).det = 1 := by
  rw [det_of_isLowerTriangular _ (isLowerTriangular_lowerBidiagElem n k c)]
  exact Finset.prod_eq_one fun i _ ↦ lowerBidiagElem_apply_diag n k c i

@[simp]
theorem det_upperBidiagElem (n k : ℕ) {R : Type*} [CommRing R] (c : R) :
    (upperBidiagElem n k c).det = 1 := by
  rw [← det_transpose, upperBidiagElem_transpose, det_lowerBidiagElem]

theorem isTotallyNonneg_lowerBidiagElem (n k : ℕ) {R : Type*} [CommRing R] [PartialOrder R]
    [IsOrderedRing R] {c : R} (hc : 0 ≤ c) :
    (lowerBidiagElem n k c).IsTotallyNonneg := by
  rw [lowerBidiagElem_def]
  split_ifs with hk
  · exact isTotallyNonneg_transvection_succ_left rfl hc
  · exact _root_.Matrix.IsTotallyNonneg.one

theorem isTotallyNonneg_upperBidiagElem (n k : ℕ) {R : Type*} [CommRing R] [PartialOrder R]
    [IsOrderedRing R] {c : R} (hc : 0 ≤ c) :
    (upperBidiagElem n k c).IsTotallyNonneg := by
  rw [← lowerBidiagElem_transpose]
  exact (isTotallyNonneg_lowerBidiagElem n k hc).transpose

/-- Column-`j` lower Whitney bidiagonal product: the left-to-right product for `k` from `n - 2`
down to `j` of `lowerBidiagElem n k (w j k)`. -/
def whitneyLowerCol (n j : ℕ) {R : Type*} [CommRing R] (w : ℕ → ℕ → R) :
    Matrix (Fin n) (Fin n) R :=
  (((List.range (n - 1)).drop j).reverse.map fun k ↦ lowerBidiagElem n k (w j k)).prod

/-- Definitional equation for `PaperLib.Matrix.whitneyLowerCol`. -/
theorem whitneyLowerCol_def (n j : ℕ) {R : Type*} [CommRing R] (w : ℕ → ℕ → R) :
    whitneyLowerCol n j w =
      (((List.range (n - 1)).drop j).reverse.map fun k ↦ lowerBidiagElem n k (w j k)).prod := by
  rfl

/-- Column-`j` upper Whitney bidiagonal product: the left-to-right product for `k` from `j` up to
`n - 2` of `upperBidiagElem n k (w' j k)`. -/
def whitneyUpperCol (n j : ℕ) {R : Type*} [CommRing R] (w' : ℕ → ℕ → R) :
    Matrix (Fin n) (Fin n) R :=
  (((List.range (n - 1)).drop j).map fun k ↦ upperBidiagElem n k (w' j k)).prod

/-- Definitional equation for `PaperLib.Matrix.whitneyUpperCol`. -/
theorem whitneyUpperCol_def (n j : ℕ) {R : Type*} [CommRing R] (w' : ℕ → ℕ → R) :
    whitneyUpperCol n j w' =
      (((List.range (n - 1)).drop j).map fun k ↦ upperBidiagElem n k (w' j k)).prod := by
  rfl

/-- Ordered lower Whitney bidiagonal product `whitneyLowerProd n w`: the left-to-right product
for `j` from `0` to `n - 2` of `whitneyLowerCol n j w` (inner `k` from `n - 2` down to `j`). -/
def whitneyLowerProd (n : ℕ) {R : Type*} [CommRing R] (w : ℕ → ℕ → R) :
    Matrix (Fin n) (Fin n) R :=
  ((List.range (n - 1)).map fun j ↦ whitneyLowerCol n j w).prod

/-- Definitional equation for `PaperLib.Matrix.whitneyLowerProd`. -/
theorem whitneyLowerProd_def (n : ℕ) {R : Type*} [CommRing R] (w : ℕ → ℕ → R) :
    whitneyLowerProd n w =
      ((List.range (n - 1)).map fun j ↦ whitneyLowerCol n j w).prod := by
  rfl

/-- Ordered upper Whitney bidiagonal product `whitneyUpperProd n w'`: the left-to-right product
for `j` from `n - 2` down to `0` of `whitneyUpperCol n j w'` (inner `k` from `j` up to `n - 2`),
matching `(whitneyLowerProd n w')ᵀ`. -/
def whitneyUpperProd (n : ℕ) {R : Type*} [CommRing R] (w' : ℕ → ℕ → R) :
    Matrix (Fin n) (Fin n) R :=
  ((List.range (n - 1)).reverse.map fun j ↦ whitneyUpperCol n j w').prod

/-- Definitional equation for `PaperLib.Matrix.whitneyUpperProd`. -/
theorem whitneyUpperProd_def (n : ℕ) {R : Type*} [CommRing R] (w' : ℕ → ℕ → R) :
    whitneyUpperProd n w' =
      ((List.range (n - 1)).reverse.map fun j ↦ whitneyUpperCol n j w').prod := by
  rfl

@[simp]
theorem whitneyLowerCol_transpose (n j : ℕ) {R : Type*} [CommRing R] (w : ℕ → ℕ → R) :
    (whitneyLowerCol n j w)ᵀ = whitneyUpperCol n j w := by
  rw [whitneyLowerCol_def, whitneyUpperCol_def, list_prod_transpose]
  simp only [List.map_reverse, List.reverse_reverse, List.map_map, Function.comp_def,
    lowerBidiagElem_transpose]

@[simp]
theorem whitneyUpperCol_transpose (n j : ℕ) {R : Type*} [CommRing R] (w' : ℕ → ℕ → R) :
    (whitneyUpperCol n j w')ᵀ = whitneyLowerCol n j w' := by
  rw [← whitneyLowerCol_transpose, transpose_transpose]

@[simp]
theorem whitneyLowerProd_transpose (n : ℕ) {R : Type*} [CommRing R] (w : ℕ → ℕ → R) :
    (whitneyLowerProd n w)ᵀ = whitneyUpperProd n w := by
  rw [whitneyLowerProd_def, whitneyUpperProd_def, list_prod_transpose]
  simp only [List.map_reverse, List.map_map, Function.comp_def, whitneyLowerCol_transpose]

@[simp]
theorem whitneyUpperProd_transpose (n : ℕ) {R : Type*} [CommRing R] (w' : ℕ → ℕ → R) :
    (whitneyUpperProd n w')ᵀ = whitneyLowerProd n w' := by
  rw [← whitneyLowerProd_transpose, transpose_transpose]

@[simp]
theorem whitneyLowerProd_zero {R : Type*} [CommRing R] (w : ℕ → ℕ → R) :
    whitneyLowerProd 0 w = 1 := by
  simp [whitneyLowerProd_def]

@[simp]
theorem whitneyLowerProd_one {R : Type*} [CommRing R] (w : ℕ → ℕ → R) :
    whitneyLowerProd 1 w = 1 := by
  simp [whitneyLowerProd_def]

@[simp]
theorem whitneyUpperProd_zero {R : Type*} [CommRing R] (w' : ℕ → ℕ → R) :
    whitneyUpperProd 0 w' = 1 := by
  simp [whitneyUpperProd_def]

@[simp]
theorem whitneyUpperProd_one {R : Type*} [CommRing R] (w' : ℕ → ℕ → R) :
    whitneyUpperProd 1 w' = 1 := by
  simp [whitneyUpperProd_def]

theorem whitneyLowerCol_of_ge {n j : ℕ} {R : Type*} [CommRing R] (hj : n - 1 ≤ j)
    (w : ℕ → ℕ → R) : whitneyLowerCol n j w = 1 := by
  rw [whitneyLowerCol_def, List.drop_of_length_le (by simpa using hj), List.reverse_nil,
    List.map_nil, List.prod_nil]

theorem whitneyUpperCol_of_ge {n j : ℕ} {R : Type*} [CommRing R] (hj : n - 1 ≤ j)
    (w' : ℕ → ℕ → R) : whitneyUpperCol n j w' = 1 := by
  rw [← whitneyLowerCol_transpose, whitneyLowerCol_of_ge hj, transpose_one]

private lemma isLowerTriangular_whitneyLowerCol (n j : ℕ) {R : Type*} [CommRing R]
    (w : ℕ → ℕ → R) : (whitneyLowerCol n j w).IsLowerTriangular := by
  rw [whitneyLowerCol_def]
  refine list_prod_isLowerTriangular _ fun N hN ↦ ?_
  rcases List.mem_map.mp hN with ⟨k, _, rfl⟩
  exact isLowerTriangular_lowerBidiagElem n k (w j k)

private lemma whitneyLowerCol_apply_diag (n j : ℕ) {R : Type*} [CommRing R] (w : ℕ → ℕ → R)
    (i : Fin n) : whitneyLowerCol n j w i i = 1 := by
  rw [whitneyLowerCol_def]
  refine list_prod_diag_eq_one_of_lower _ (fun N hN ↦ ?_) (fun N hN b ↦ ?_) i
  · rcases List.mem_map.mp hN with ⟨k, _, rfl⟩
    exact isLowerTriangular_lowerBidiagElem n k (w j k)
  · rcases List.mem_map.mp hN with ⟨k, _, rfl⟩
    exact lowerBidiagElem_apply_diag n k (w j k) b

theorem isLowerTriangular_whitneyLowerProd (n : ℕ) {R : Type*} [CommRing R] (w : ℕ → ℕ → R) :
    (whitneyLowerProd n w).IsLowerTriangular := by
  rw [whitneyLowerProd_def]
  refine list_prod_isLowerTriangular _ fun M hM ↦ ?_
  rcases List.mem_map.mp hM with ⟨j, _, rfl⟩
  exact isLowerTriangular_whitneyLowerCol n j w

theorem isUpperTriangular_whitneyUpperProd (n : ℕ) {R : Type*} [CommRing R] (w' : ℕ → ℕ → R) :
    (whitneyUpperProd n w').IsUpperTriangular := by
  rw [← whitneyLowerProd_transpose]
  exact (isLowerTriangular_whitneyLowerProd n w').transpose

@[simp]
theorem whitneyLowerProd_apply_diag (n : ℕ) {R : Type*} [CommRing R] (w : ℕ → ℕ → R)
    (i : Fin n) : whitneyLowerProd n w i i = 1 := by
  rw [whitneyLowerProd_def]
  refine list_prod_diag_eq_one_of_lower _ (fun M hM ↦ ?_) (fun M hM a ↦ ?_) i
  · rcases List.mem_map.mp hM with ⟨j, _, rfl⟩
    exact isLowerTriangular_whitneyLowerCol n j w
  · rcases List.mem_map.mp hM with ⟨j, _, rfl⟩
    exact whitneyLowerCol_apply_diag n j w a

@[simp]
theorem whitneyUpperProd_apply_diag (n : ℕ) {R : Type*} [CommRing R] (w' : ℕ → ℕ → R)
    (i : Fin n) : whitneyUpperProd n w' i i = 1 := by
  rw [← whitneyLowerProd_transpose, transpose_apply, whitneyLowerProd_apply_diag]

@[simp]
theorem det_whitneyLowerProd (n : ℕ) {R : Type*} [CommRing R] (w : ℕ → ℕ → R) :
    (whitneyLowerProd n w).det = 1 := by
  rw [det_of_isLowerTriangular _ (isLowerTriangular_whitneyLowerProd n w)]
  exact Finset.prod_eq_one fun i _ ↦ whitneyLowerProd_apply_diag n w i

@[simp]
theorem det_whitneyUpperProd (n : ℕ) {R : Type*} [CommRing R] (w' : ℕ → ℕ → R) :
    (whitneyUpperProd n w').det = 1 := by
  rw [← det_transpose, whitneyUpperProd_transpose, det_whitneyLowerProd]

theorem isTotallyNonneg_whitneyLowerProd (n : ℕ) {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {w : ℕ → ℕ → R}
    (hw : ∀ j k, j ≤ k → k + 1 < n → 0 ≤ w j k) :
    (whitneyLowerProd n w).IsTotallyNonneg := by
  rw [whitneyLowerProd_def]
  refine list_prod_isTotallyNonneg _ fun M hM ↦ ?_
  rcases List.mem_map.mp hM with ⟨j, _, rfl⟩
  rw [whitneyLowerCol_def]
  refine list_prod_isTotallyNonneg _ fun N hN ↦ ?_
  rcases List.mem_map.mp hN with ⟨k, hk, rfl⟩
  rw [List.mem_reverse] at hk
  have hk_range : k < n - 1 := List.mem_range.mp (List.mem_of_mem_drop hk)
  have hjk : j ≤ k := by
    obtain ⟨idx, hidx, hval⟩ := List.mem_iff_getElem.mp hk
    rw [List.getElem_drop, List.getElem_range] at hval
    omega
  exact isTotallyNonneg_lowerBidiagElem n k (hw j k hjk (by omega))

theorem isTotallyNonneg_whitneyUpperProd (n : ℕ) {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {w' : ℕ → ℕ → R}
    (hw' : ∀ j k, j ≤ k → k + 1 < n → 0 ≤ w' j k) :
    (whitneyUpperProd n w').IsTotallyNonneg := by
  rw [← whitneyLowerProd_transpose]
  exact (isTotallyNonneg_whitneyLowerProd n hw').transpose

private lemma diagonal_mul_list_prod {n : ℕ} {R : Type*} [CommRing R] (d : Fin n → R)
    {α : Type*} (L : List α) (f g : α → Matrix (Fin n) (Fin n) R)
    (hcomm : ∀ x ∈ L, diagonal d * f x = g x * diagonal d) :
    diagonal d * (L.map f).prod = (L.map g).prod * diagonal d := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, ← Matrix.mul_assoc]
    rw [hcomm x List.mem_cons_self, Matrix.mul_assoc,
      ih (fun y hy ↦ hcomm y (List.mem_cons_of_mem x hy)), Matrix.mul_assoc]

/-- Commuting a nonsingular diagonal matrix left-to-right across `whitneyLowerProd`. -/
theorem diagonal_mul_whitneyLowerProd {n : ℕ} {K : Type*} [Field K] (d : Fin n → K)
    (hd : ∀ i, d i ≠ 0) (w : ℕ → ℕ → K) :
    diagonal d * whitneyLowerProd n w =
      whitneyLowerProd n (fun j k ↦
        if hk : k + 1 < n then d ⟨k + 1, hk⟩ * w j k * (d ⟨k, Nat.lt_of_succ_lt hk⟩)⁻¹
        else w j k) * diagonal d := by
  rw [whitneyLowerProd_def, whitneyLowerProd_def]
  refine diagonal_mul_list_prod d _ _ _ fun j _ ↦ ?_
  rw [whitneyLowerCol_def, whitneyLowerCol_def]
  refine diagonal_mul_list_prod d _ _ _ fun k _ ↦ ?_
  by_cases hk : k + 1 < n
  · have hcond :
        (if h : k + 1 < n then d ⟨k + 1, h⟩ * w j k * (d ⟨k, Nat.lt_of_succ_lt h⟩)⁻¹
         else w j k) =
        d ⟨k + 1, hk⟩ * w j k * (d ⟨k, Nat.lt_of_succ_lt hk⟩)⁻¹ := by
      split_ifs
      rfl
    rw [hcond, lowerBidiagElem_of_lt hk, lowerBidiagElem_of_lt hk]
    exact diagonal_mul_transvection d ⟨k + 1, hk⟩ ⟨k, Nat.lt_of_succ_lt hk⟩ (w j k) (hd _)
  · have hge : n ≤ k + 1 := not_lt.mp hk
    simp [lowerBidiagElem_of_ge hge]

/-- Commuting a nonsingular diagonal matrix right-to-left across `whitneyUpperProd`. -/
theorem whitneyUpperProd_mul_diagonal {n : ℕ} {K : Type*} [Field K] (d : Fin n → K)
    (hd : ∀ i, d i ≠ 0) (w' : ℕ → ℕ → K) :
    whitneyUpperProd n w' * diagonal d =
      diagonal d * whitneyUpperProd n (fun j k ↦
        if hk : k + 1 < n then (d ⟨k, Nat.lt_of_succ_lt hk⟩)⁻¹ * w' j k * d ⟨k + 1, hk⟩
        else w' j k) := by
  have htr : (diagonal d * whitneyLowerProd n w')ᵀ = whitneyUpperProd n w' * diagonal d := by
    rw [Matrix.transpose_mul, diagonal_transpose, whitneyLowerProd_transpose]
  rw [← htr, diagonal_mul_whitneyLowerProd d hd w', Matrix.transpose_mul, diagonal_transpose,
    whitneyLowerProd_transpose]
  congr 2
  ext j k
  split_ifs with hk
  · ring
  · rfl

end BidiagElemAndProducts

section WhitneyFactorization

private lemma drop_range_eq_cons {m a : ℕ} (ha : a < m) :
    (List.range m).drop a = a :: (List.range m).drop (a + 1) := by
  have hlen : a < (List.range m).length := by simpa using ha
  simpa [List.getElem_range] using (List.getElem_cons_drop hlen).symm

private lemma prod_drop_range_reverse_step {n m a : ℕ} {R : Type*} [CommRing R] (ha : a < m)
    (f : ℕ → Matrix (Fin n) (Fin n) R) :
    (((List.range m).drop a).reverse.map f).prod =
      (((List.range m).drop (a + 1)).reverse.map f).prod * f a := by
  rw [drop_range_eq_cons ha, List.reverse_cons, List.map_append, List.map_singleton,
    List.prod_append, List.prod_singleton]

private lemma drop_map_ite_eq {n m k a : ℕ} {R : Type*} [CommRing R] (ha : k + 1 = m - a)
    (c : R) (f₀ : ℕ → R) :
    (((List.range m).drop (k + 1)).reverse.map
        fun x ↦ lowerBidiagElem n x (if x = k then c else f₀ x)) =
      (((List.range m).drop (m - a)).reverse.map fun x ↦ lowerBidiagElem n x (f₀ x)) := by
  rw [← ha]
  refine List.map_congr_left fun x hx ↦ ?_
  rw [List.mem_reverse] at hx
  obtain ⟨_, _, hval⟩ := List.mem_iff_getElem.mp hx
  rw [List.getElem_drop, List.getElem_range] at hval
  have hxk : x ≠ k := by omega
  simp [hxk]

private lemma elim_column {n : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (B : Matrix (Fin n) (Fin n) K) (hB : B.IsTotallyNonneg) (hBdet : B.det ≠ 0)
    (j : ℕ) (hj : j + 1 < n) (hz_prev : ∀ i c : Fin n, c < i → c.1 < j → B i c = 0)
    (m : ℕ) (hm : m ≤ (n - 1) - j) :
    ∃ (f : ℕ → K) (B' : Matrix (Fin n) (Fin n) K),
      (∀ k, 0 ≤ f k) ∧
      B = (((List.range (n - 1)).drop ((n - 1) - m)).reverse.map
        fun k ↦ lowerBidiagElem n k (f k)).prod * B' ∧
      B'.IsTotallyNonneg ∧
      B'.det ≠ 0 ∧
      (∀ i c : Fin n, c < i → c.1 < j → B' i c = 0) ∧
      (∀ i : Fin n, (n - 1) - m < i.1 → B' i ⟨j, by omega⟩ = 0) ∧
      (B.IsLowerTriangular → B'.IsLowerTriangular) := by
  induction m with
  | zero =>
    refine ⟨fun _ ↦ 0, B, fun _ ↦ le_rfl, ?_, hB, hBdet, hz_prev, fun i hi ↦ ?_, id⟩
    · have hge : (List.range (n - 1)).length ≤ (n - 1) - 0 := by simp
      rw [List.drop_of_length_le hge, List.reverse_nil, List.map_nil, List.prod_nil,
        Matrix.one_mul]
    · exfalso
      have hi_lt : i.1 < n := i.isLt
      omega
  | succ m ih =>
    obtain ⟨f₀, B₀, hf₀_nn, hfac₀, hB₀, hB₀det, hz_prev₀, hz_below₀, hlow₀⟩ :=
      ih (Nat.le_of_succ_le hm)
    let k : ℕ := (n - 1) - (m + 1)
    have hk_lt : k < n - 1 := by omega
    have hk_succ_lt : k + 1 < n := by omega
    have hjk : j ≤ k := by omega
    have hk_succ_eq : k + 1 = (n - 1) - m := by omega
    let s : Fin n := ⟨k, Nat.lt_of_succ_lt hk_succ_lt⟩
    let s₁ : Fin n := ⟨k + 1, hk_succ_lt⟩
    let t : Fin n := ⟨j, by omega⟩
    have hss₁ : s < s₁ := Fin.mk_lt_mk.mpr (Nat.lt_succ_self k)
    have hts : t ≤ s := Fin.mk_le_mk.mpr hjk
    by_cases h0 : B₀ s₁ t = 0
    · let f : ℕ → K := fun x ↦ if x = k then 0 else f₀ x
      refine ⟨f, B₀, fun x ↦ by by_cases hxk : x = k <;> simp [f, hxk, hf₀_nn],
        ?_, hB₀, hB₀det, hz_prev₀, ?_, hlow₀⟩
      · have hstep := prod_drop_range_reverse_step hk_lt
          (fun x ↦ lowerBidiagElem n x (f x))
        have hdrop_eq := drop_map_ite_eq (n := n) hk_succ_eq (0 : K) f₀
        have hfk : lowerBidiagElem n k (f k) = 1 := by simp [f]
        rw [hfac₀, show (n - 1) - (m + 1) = k from rfl, hstep, hdrop_eq, hfk, Matrix.mul_one]
      · intro i hi
        have hi_ge : k + 1 ≤ i.1 := by change k < i.1 at hi; omega
        rcases eq_or_lt_of_le hi_ge with heq | hgt
        · have his₁ : i = s₁ := Fin.ext heq.symm
          rw [his₁]
          exact h0
        · exact hz_below₀ i (by omega)
    · have hst_ne : B₀ s t ≠ 0 := by
        refine IsTotallyNonneg.ne_zero_of_row_succ_ne_zero hB₀ hB₀det hss₁ (fun c hc ↦ ?_) h0
        exact hz_prev₀ s c (hc.trans_le hts) hc
      have hst_pos : 0 < B₀ s t := lt_of_le_of_ne (hB₀.nonneg s t) hst_ne.symm
      let c : K := B₀ s₁ t / B₀ s t
      have hc_nn : 0 ≤ c := div_nonneg (hB₀.nonneg s₁ t) hst_pos.le
      let B' : Matrix (Fin n) (Fin n) K := transvection s₁ s (-c) * B₀
      have hB'def : B' = transvection s₁ s (-c) * B₀ := rfl
      let f : ℕ → K := fun x ↦ if x = k then c else f₀ x
      refine ⟨f, B', fun x ↦ by by_cases hxk : x = k <;> simp [f, hxk, hc_nn, hf₀_nn],
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have hstep := prod_drop_range_reverse_step hk_lt
          (fun x ↦ lowerBidiagElem n x (f x))
        have hdrop_eq := drop_map_ite_eq (n := n) hk_succ_eq c f₀
        have hfk : lowerBidiagElem n k (f k) = transvection s₁ s c := by
          simp [f, lowerBidiagElem_of_lt hk_succ_lt, s, s₁]
        have hcancel : transvection s₁ s c * B' = B₀ := by
          rw [hB'def, ← Matrix.mul_assoc, transvection_mul_transvection_same _ _ hss₁.ne',
            add_neg_cancel, transvection_zero, Matrix.one_mul]
        rw [hfac₀, show (n - 1) - (m + 1) = k from rfl, hstep, hdrop_eq, hfk,
          Matrix.mul_assoc, hcancel]
      · exact IsTotallyNonneg.whitney_mul hB₀ rfl (fun i c' hi hc' ↦
          hz_prev₀ i c' (hc'.trans_le (hts.trans hi)) hc')
          hst_ne (fun i hi ↦ hz_below₀ i (by have hi' : k + 1 < i.1 := hi; omega))
      · rw [hB'def, Matrix.det_mul, det_transvection_of_ne _ _ hss₁.ne', one_mul]
        exact hB₀det
      · intro i c' hc'i hc'j
        by_cases his₁ : i = s₁
        · subst his₁
          rw [hB'def, transvection_mul_apply_same, hz_prev₀ s₁ c' hc'i hc'j,
            hz_prev₀ s c' ((Fin.lt_def.mpr hc'j).trans_le hts) hc'j, mul_zero, add_zero]
        · rw [hB'def, transvection_mul_apply_of_ne _ _ _ _ his₁, hz_prev₀ i c' hc'i hc'j]
      · intro i hi
        have hi_ge : k + 1 ≤ i.1 := by change k < i.1 at hi; omega
        rcases eq_or_lt_of_le hi_ge with heq | hgt
        · have his₁ : i = s₁ := Fin.ext heq.symm
          rw [his₁, hB'def, transvection_mul_apply_same, neg_mul, ← sub_eq_add_neg]
          dsimp only [c, t]
          rw [div_mul_cancel₀ _ hst_ne, sub_self]
        · have his₁ : i ≠ s₁ := Fin.ne_of_gt (by change k + 1 < i.1 at hgt; exact hgt)
          rw [hB'def, transvection_mul_apply_of_ne _ _ _ _ his₁]
          exact hz_below₀ i (by omega)
      · intro hBlow i c' hic'
        have hB₀low := hlow₀ hBlow
        by_cases his₁ : i = s₁
        · subst his₁
          rw [hB'def, transvection_mul_apply_same, hB₀low hic', hB₀low (hss₁.trans hic'),
            mul_zero, add_zero]
        · rw [hB'def, transvection_mul_apply_of_ne _ _ _ _ his₁, hB₀low hic']

private lemma elim_cols {n : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (A : Matrix (Fin n) (Fin n) K) (hA : A.IsTotallyNonneg) (hdet : A.det ≠ 0)
    (t : ℕ) (ht : t ≤ n - 1) :
    ∃ (w : ℕ → ℕ → K) (B : Matrix (Fin n) (Fin n) K),
      (∀ j k, 0 ≤ w j k) ∧
      A = ((List.range t).map fun j ↦ whitneyLowerCol n j w).prod * B ∧
      B.IsTotallyNonneg ∧
      B.det ≠ 0 ∧
      (∀ i c : Fin n, c < i → c.1 < t → B i c = 0) ∧
      (A.IsLowerTriangular → B.IsLowerTriangular) := by
  induction t with
  | zero =>
    refine ⟨fun _ _ ↦ 0, A, fun _ _ ↦ le_rfl, by simp, hA, hdet, ?_, id⟩
    intro i c _ hc
    omega
  | succ t ih =>
    obtain ⟨w₀, B₀, hw₀_nn, hfac₀, hB₀, hB₀det, hz₀, hlow₀⟩ := ih (Nat.le_of_succ_le ht)
    have ht_lt : t + 1 < n := by omega
    obtain ⟨f, B', hf_nn, hfac_col, hB', hB'det, hz_prev', hz_col', hlow'⟩ :=
      elim_column B₀ hB₀ hB₀det t ht_lt hz₀ ((n - 1) - t) le_rfl
    have hdrop_t : (n - 1) - ((n - 1) - t) = t := by omega
    rw [hdrop_t] at hfac_col hz_col'
    let w : ℕ → ℕ → K := fun j k ↦ if j = t then f k else w₀ j k
    refine ⟨w, B', fun j k ↦ by by_cases hjt : j = t <;> simp [w, hjt, hf_nn, hw₀_nn],
      ?_, hB', hB'det, ?_, fun hAlow ↦ hlow' (hlow₀ hAlow)⟩
    · have hpref :
          ((List.range t).map fun j ↦ whitneyLowerCol n j w) =
          ((List.range t).map fun j ↦ whitneyLowerCol n j w₀) := by
        refine List.map_congr_left fun j hj ↦ ?_
        rw [List.mem_range] at hj
        have hjt : j ≠ t := by omega
        rw [whitneyLowerCol_def, whitneyLowerCol_def]
        congr 2; ext k; simp [w, hjt]
      have hcur : whitneyLowerCol n t w =
          (((List.range (n - 1)).drop t).reverse.map
            fun k ↦ lowerBidiagElem n k (f k)).prod := by
        rw [whitneyLowerCol_def]; congr 2; ext k; simp [w]
      rw [List.range_succ, List.map_append, List.map_singleton, List.prod_append,
        List.prod_singleton, hpref, Matrix.mul_assoc, hcur, ← hfac_col, ← hfac₀]
    · intro i c hci hct
      rcases (by omega : c.1 < t ∨ c.1 = t) with hlt | heq
      · exact hz_prev' i c hci hlt
      · have hct_fin : c = ⟨t, by omega⟩ := Fin.ext heq
        rw [hct_fin]
        exact hz_col' i (heq ▸ (hci : c.1 < i.1))

private lemma exists_whitneyLowerProd_mul_isUpperTriangular {n : ℕ} {K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] (A : Matrix (Fin n) (Fin n) K)
    (hA : A.IsTotallyNonneg) (hdet : A.det ≠ 0) :
    ∃ (w : ℕ → ℕ → K) (U : Matrix (Fin n) (Fin n) K),
      (∀ j k, 0 ≤ w j k) ∧
      U.IsTotallyNonneg ∧
      U.det ≠ 0 ∧
      U.IsUpperTriangular ∧
      A = whitneyLowerProd n w * U := by
  obtain ⟨w, U, hw_nn, hfac, hU, hUdet, hUz, _⟩ := elim_cols A hA hdet (n - 1) le_rfl
  refine ⟨w, U, hw_nn, hU, hUdet, fun i c hci ↦ hUz i c hci ?_, ?_⟩
  · have h1 : c.1 < i.1 := hci
    have h2 : i.1 < n := i.isLt
    omega
  · simpa [whitneyLowerProd_def] using hfac

private lemma exists_whitneyLowerProd_mul_diagonal_of_isLowerTriangular {n : ℕ} {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] (A : Matrix (Fin n) (Fin n) K)
    (hA : A.IsTotallyNonneg) (hdet : A.det ≠ 0) (hAlow : A.IsLowerTriangular) :
    ∃ (w : ℕ → ℕ → K) (d : Fin n → K),
      (∀ j k, 0 ≤ w j k) ∧
      (∀ i, 0 < d i) ∧
      A = whitneyLowerProd n w * diagonal d := by
  obtain ⟨w, D, hw_nn, hfac, hD, hDdet, hDz, hDlow⟩ := elim_cols A hA hdet (n - 1) le_rfl
  have hDlow' : D.IsLowerTriangular := hDlow hAlow
  have hDup' : D.IsUpperTriangular := fun i c hci ↦ hDz i c hci (by
    have h1 : c.1 < i.1 := hci
    have h2 : i.1 < n := i.isLt
    omega)
  have hDeq : D = diagonal D.diag := by
    ext i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [hDlow' hij, diagonal_apply_ne _ hij.ne]
    · simp
    · rw [hDup' hji, diagonal_apply_ne _ hji.ne']
  refine ⟨w, D.diag, hw_nn, fun i ↦ IsTotallyNonneg.diag_pos_of_det_ne_zero hD hDdet i, ?_⟩
  rw [whitneyLowerProd_def, hfac, ← hDeq]

private lemma exists_whitneyLowerProd_of_isLowerUnitriangular {n : ℕ} {K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] (L : Matrix (Fin n) (Fin n) K)
    (hL : L.IsTotallyNonneg) (hLlow : L.IsLowerTriangular) (hLdiag : ∀ i, L i i = 1) :
    ∃ w : ℕ → ℕ → K, (∀ j k, 0 ≤ w j k) ∧ L = whitneyLowerProd n w := by
  have hLdet : L.det ≠ 0 := by
    rw [det_of_isLowerTriangular _ hLlow]
    simp [hLdiag]
  obtain ⟨w, d, hw_nn, _, hfac⟩ :=
    exists_whitneyLowerProd_mul_diagonal_of_isLowerTriangular L hL hLdet hLlow
  have hd_eq : d = 1 := by
    ext i
    have hi := congrFun (congrFun hfac i) i
    rw [mul_diagonal, whitneyLowerProd_apply_diag, one_mul, hLdiag] at hi
    exact hi.symm
  refine ⟨w, hw_nn, ?_⟩
  simp [hfac, hd_eq]

/-- **Whitney's Bidiagonal Factorization** (Whitney 1952; Fallat–Johnson, Theorem 2.2.2):
every invertible totally nonnegative matrix `A : Matrix (Fin n) (Fin n) K` over a strictly
linearly ordered field `K` factors as
`A = whitneyLowerProd n w * diagonal d * whitneyUpperProd n w'`
with `∀ j k, 0 ≤ w j k`, `∀ j k, 0 ≤ w' j k`, and `∀ i, 0 < d i`. -/
theorem IsTotallyNonneg.exists_bidiagonal_factorization {n : ℕ} {K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] {A : Matrix (Fin n) (Fin n) K}
    (hA : A.IsTotallyNonneg) (hdet : A.det ≠ 0) :
    ∃ (w w' : ℕ → ℕ → K) (d : Fin n → K),
      (∀ j k, 0 ≤ w j k) ∧ (∀ j k, 0 ≤ w' j k) ∧ (∀ i, 0 < d i) ∧
      A = whitneyLowerProd n w * diagonal d * whitneyUpperProd n w' := by
  obtain ⟨w, U, hw_nn, hU, hUdet, hUup, hA_eq⟩ :=
    exists_whitneyLowerProd_mul_isUpperTriangular A hA hdet
  have hUt_det : Uᵀ.det ≠ 0 := by simpa [det_transpose] using hUdet
  obtain ⟨w', d, hw'_nn, hd_pos, hUt_eq⟩ :=
    exists_whitneyLowerProd_mul_diagonal_of_isLowerTriangular
      Uᵀ hU.transpose hUt_det hUup.transpose
  have hU_eq : U = diagonal d * whitneyUpperProd n w' := by
    calc
      U = (Uᵀ)ᵀ := (transpose_transpose U).symm
      _ = (whitneyLowerProd n w' * diagonal d)ᵀ := by rw [hUt_eq]
      _ = (diagonal d)ᵀ * (whitneyLowerProd n w')ᵀ := Matrix.transpose_mul _ _
      _ = diagonal d * whitneyUpperProd n w' := by
        rw [diagonal_transpose, whitneyLowerProd_transpose]
  refine ⟨w, w', d, hw_nn, hw'_nn, hd_pos, ?_⟩
  rw [hA_eq, hU_eq, Matrix.mul_assoc]

/-- List-product form of Whitney's bidiagonal factorization: `A = Ls.prod * diagonal d * Us.prod`
where `Ls` consists of nonnegative lower elementary bidiagonal matrices
`transvection ⟨k+1,_⟩ ⟨k,_⟩ w`, `Us` consists of nonnegative upper elementary bidiagonal matrices
`transvection ⟨k,_⟩ ⟨k+1,_⟩ w'`, and `∀ i, 0 < d i`. -/
theorem IsTotallyNonneg.exists_list_bidiagonal_factorization {n : ℕ} {K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] {A : Matrix (Fin n) (Fin n) K}
    (hA : A.IsTotallyNonneg) (hdet : A.det ≠ 0) :
    ∃ (Ls Us : List (Matrix (Fin n) (Fin n) K)) (d : Fin n → K),
      (∀ M ∈ Ls, ∃ (k : ℕ) (hk : k + 1 < n) (c : K),
        0 ≤ c ∧ M = transvection ⟨k + 1, hk⟩ ⟨k, Nat.lt_of_succ_lt hk⟩ c) ∧
      (∀ M ∈ Us, ∃ (k : ℕ) (hk : k + 1 < n) (c : K),
        0 ≤ c ∧ M = transvection ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ c) ∧
      (∀ i, 0 < d i) ∧
      A = Ls.prod * diagonal d * Us.prod := by
  obtain ⟨w, w', d, hw_nn, hw'_nn, hd_pos, hfac⟩ :=
    IsTotallyNonneg.exists_bidiagonal_factorization hA hdet
  let Ls : List (Matrix (Fin n) (Fin n) K) := (List.range (n - 1)).flatMap fun j ↦
    ((List.range (n - 1)).drop j).reverse.map fun k ↦ lowerBidiagElem n k (w j k)
  let Us : List (Matrix (Fin n) (Fin n) K) := (List.range (n - 1)).reverse.flatMap fun j ↦
    ((List.range (n - 1)).drop j).map fun k ↦ upperBidiagElem n k (w' j k)
  refine ⟨Ls, Us, d, ?_, ?_, hd_pos, ?_⟩
  · intro M hM
    rcases List.mem_flatMap.mp hM with ⟨j, _, hMk⟩
    rcases List.mem_map.mp hMk with ⟨k, hk, rfl⟩
    rw [List.mem_reverse] at hk
    have hk_lt : k < n - 1 := List.mem_range.mp (List.mem_of_mem_drop hk)
    have hkn : k + 1 < n := by omega
    exact ⟨k, hkn, w j k, hw_nn j k, lowerBidiagElem_of_lt hkn (w j k)⟩
  · intro M hM
    rcases List.mem_flatMap.mp hM with ⟨j, _, hMk⟩
    rcases List.mem_map.mp hMk with ⟨k, hk, rfl⟩
    have hk_lt : k < n - 1 := List.mem_range.mp (List.mem_of_mem_drop hk)
    have hkn : k + 1 < n := by omega
    exact ⟨k, hkn, w' j k, hw'_nn j k, upperBidiagElem_of_lt hkn (w' j k)⟩
  · have hLs : Ls.prod = whitneyLowerProd n w := by
      dsimp only [Ls]
      rw [← prod_map_prod, whitneyLowerProd_def]
      rfl
    have hUs : Us.prod = whitneyUpperProd n w' := by
      dsimp only [Us]
      rw [← prod_map_prod, whitneyUpperProd_def]
      rfl
    rw [hLs, hUs]
    exact hfac

/-- **Reversed Whitney Bidiagonal Factorization (`U * D * L`)** obtained via antidiagonal reversal
`PaperLib.Matrix.crossSymm`: `A = whitneyUpperProd n w' * diagonal d * whitneyLowerProd n w` with
nonnegative weights and strictly positive diagonal. -/
theorem IsTotallyNonneg.exists_bidiagonal_factorization_upper_left {n : ℕ} {K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] {A : Matrix (Fin n) (Fin n) K}
    (hA : A.IsTotallyNonneg) (hdet : A.det ≠ 0) :
    ∃ (w' w : ℕ → ℕ → K) (d : Fin n → K),
      (∀ j k, 0 ≤ w' j k) ∧ (∀ j k, 0 ≤ w j k) ∧ (∀ i, 0 < d i) ∧
      A = whitneyUpperProd n w' * diagonal d * whitneyLowerProd n w := by
  have hAc_tn : (crossSymm A).IsTotallyNonneg := (isTotallyNonneg_crossSymm_iff A).mpr hA
  have hAc_det : (crossSymm A).det ≠ 0 := by
    have hsub : (crossSymm A).det = A.det := by
      rw [crossSymm_def]
      exact Matrix.det_submatrix_equiv_self Fin.revPerm A
    rw [hsub]
    exact hdet
  obtain ⟨w₁, w₂, d₁, hw₁_nn, hw₂_nn, hd₁_pos, hfac⟩ :=
    IsTotallyNonneg.exists_bidiagonal_factorization hAc_tn hAc_det
  have hA_eq : A = crossSymm (whitneyLowerProd n w₁) * diagonal (d₁ ∘ Fin.rev) *
      crossSymm (whitneyUpperProd n w₂) := by
    have hc := congrArg crossSymm hfac
    simpa [crossSymm_crossSymm, crossSymm_mul, crossSymm_diagonal] using hc
  let U₀ : Matrix (Fin n) (Fin n) K := crossSymm (whitneyLowerProd n w₁)
  have hU₀_tn : U₀.IsTotallyNonneg :=
    (isTotallyNonneg_crossSymm_iff _).mpr
      (isTotallyNonneg_whitneyLowerProd n fun j k _ _ ↦ hw₁_nn j k)
  have hU₀_up : U₀.IsUpperTriangular := by
    intro i j hji
    dsimp only [U₀]
    rw [crossSymm_apply]
    exact isLowerTriangular_whitneyLowerProd n w₁ (Fin.rev_lt_rev.mpr hji)
  have hU₀_diag : ∀ i, U₀ i i = 1 := fun i ↦ by
    dsimp only [U₀]
    rw [crossSymm_apply]
    exact whitneyLowerProd_apply_diag n w₁ i.rev
  obtain ⟨w', hw'_nn, hU₀t_eq⟩ := exists_whitneyLowerProd_of_isLowerUnitriangular U₀ᵀ
    hU₀_tn.transpose hU₀_up.transpose (fun i ↦ by simpa using hU₀_diag i)
  have hU₀_eq : U₀ = whitneyUpperProd n w' := by
    calc
      U₀ = (U₀ᵀ)ᵀ := (transpose_transpose U₀).symm
      _ = (whitneyLowerProd n w')ᵀ := by rw [hU₀t_eq]
      _ = whitneyUpperProd n w' := whitneyLowerProd_transpose n w'
  let L₀ : Matrix (Fin n) (Fin n) K := crossSymm (whitneyUpperProd n w₂)
  have hL₀_tn : L₀.IsTotallyNonneg :=
    (isTotallyNonneg_crossSymm_iff _).mpr
      (isTotallyNonneg_whitneyUpperProd n fun j k _ _ ↦ hw₂_nn j k)
  have hL₀_low : L₀.IsLowerTriangular := by
    intro i j hij
    dsimp only [L₀]
    rw [crossSymm_apply]
    exact isUpperTriangular_whitneyUpperProd n w₂ (Fin.rev_lt_rev.mpr hij)
  have hL₀_diag : ∀ i, L₀ i i = 1 := fun i ↦ by
    dsimp only [L₀]
    rw [crossSymm_apply]
    exact whitneyUpperProd_apply_diag n w₂ i.rev
  obtain ⟨w, hw_nn, hL₀_eq⟩ :=
    exists_whitneyLowerProd_of_isLowerUnitriangular L₀ hL₀_tn hL₀_low hL₀_diag
  refine ⟨w', w, d₁ ∘ Fin.rev, hw'_nn, hw_nn, fun i ↦ hd₁_pos i.rev, ?_⟩
  rw [hA_eq, ← hU₀_eq, ← hL₀_eq]

/-- Full iff characterization of invertible totally nonnegative matrices via Whitney's
bidiagonal factorization. -/
theorem isTotallyNonneg_and_det_ne_zero_iff_bidiagonal {n : ℕ} {K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] (A : Matrix (Fin n) (Fin n) K) :
    (A.IsTotallyNonneg ∧ A.det ≠ 0) ↔
      ∃ (w w' : ℕ → ℕ → K) (d : Fin n → K),
        (∀ j k, 0 ≤ w j k) ∧ (∀ j k, 0 ≤ w' j k) ∧ (∀ i, 0 < d i) ∧
        A = whitneyLowerProd n w * diagonal d * whitneyUpperProd n w' := by
  constructor
  · rintro ⟨hA, hdet⟩
    exact IsTotallyNonneg.exists_bidiagonal_factorization hA hdet
  · rintro ⟨w, w', d, hw, hw', hd, rfl⟩
    refine ⟨?_, ?_⟩
    · refine IsTotallyNonneg.mul_of_ordered
        (IsTotallyNonneg.mul_of_ordered
          (isTotallyNonneg_whitneyLowerProd n fun j k _ _ ↦ hw j k)
          (_root_.Matrix.IsTotallyNonneg.diagonal fun i ↦ (hd i).le))
        (isTotallyNonneg_whitneyUpperProd n fun j k _ _ ↦ hw' j k)
    · rw [Matrix.det_mul, Matrix.det_mul, det_whitneyLowerProd, det_whitneyUpperProd, one_mul,
        mul_one, det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hd i).ne'

end WhitneyFactorization

section CryerLDU

/-- **Cryer's Gaussian (LDU) Decomposition** (Cryer 1973/1976):
every invertible totally nonnegative matrix `A : Matrix (Fin n) (Fin n) K` factors as
`A = L * diagonal d * U` where `L` is lower unitriangular and totally nonnegative, `U` is upper
unitriangular and totally nonnegative, and `∀ i, 0 < d i`. -/
theorem IsTotallyNonneg.exists_ldu_decomposition {n : ℕ} {K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] {A : Matrix (Fin n) (Fin n) K}
    (hA : A.IsTotallyNonneg) (hdet : A.det ≠ 0) :
    ∃ (L : Matrix (Fin n) (Fin n) K) (d : Fin n → K) (U : Matrix (Fin n) (Fin n) K),
      L.IsTotallyNonneg ∧ L.IsLowerTriangular ∧ (∀ i, L i i = 1) ∧
      (∀ i, 0 < d i) ∧
      U.IsTotallyNonneg ∧ U.IsUpperTriangular ∧ (∀ i, U i i = 1) ∧
      A = L * diagonal d * U := by
  obtain ⟨w, w', d, hw, hw', hd, hfac⟩ :=
    IsTotallyNonneg.exists_bidiagonal_factorization hA hdet
  exact ⟨whitneyLowerProd n w, d, whitneyUpperProd n w',
    isTotallyNonneg_whitneyLowerProd n (fun j k _ _ ↦ hw j k),
    isLowerTriangular_whitneyLowerProd n w, whitneyLowerProd_apply_diag n w, hd,
    isTotallyNonneg_whitneyUpperProd n (fun j k _ _ ↦ hw' j k),
    isUpperTriangular_whitneyUpperProd n w', whitneyUpperProd_apply_diag n w', hfac⟩

/-- Full iff characterization of invertible totally nonnegative matrices via Cryer's
LDU decomposition. -/
theorem isTotallyNonneg_and_det_ne_zero_iff_ldu {n : ℕ} {K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] (A : Matrix (Fin n) (Fin n) K) :
    (A.IsTotallyNonneg ∧ A.det ≠ 0) ↔
      ∃ (L : Matrix (Fin n) (Fin n) K) (d : Fin n → K) (U : Matrix (Fin n) (Fin n) K),
        L.IsTotallyNonneg ∧ L.IsLowerTriangular ∧ (∀ i, L i i = 1) ∧
        (∀ i, 0 < d i) ∧
        U.IsTotallyNonneg ∧ U.IsUpperTriangular ∧ (∀ i, U i i = 1) ∧
        A = L * diagonal d * U := by
  constructor
  · rintro ⟨hA, hdet⟩
    exact IsTotallyNonneg.exists_ldu_decomposition hA hdet
  · rintro ⟨L, d, U, hL, hLlow, hLdiag, hd, hU, hUup, hUdiag, rfl⟩
    refine ⟨IsTotallyNonneg.mul_of_ordered
      (IsTotallyNonneg.mul_of_ordered hL
        (_root_.Matrix.IsTotallyNonneg.diagonal fun i ↦ (hd i).le)) hU, ?_⟩
    rw [Matrix.det_mul, Matrix.det_mul, det_of_isLowerTriangular _ hLlow,
      det_of_isUpperTriangular hUup, det_diagonal]
    simp only [hLdiag, hUdiag, Finset.prod_const_one, one_mul, mul_one]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hd i).ne'

end CryerLDU

section KarlinPrincipalMinors

private lemma det_submatrix_self_of_isLowerTriangular_diag_one {n k : ℕ} {R : Type*}
    [CommRing R] {M : Matrix (Fin n) (Fin n) R} (hM : M.IsLowerTriangular)
    (hd : ∀ i, M i i = 1) {r : Fin k → Fin n} (hr : StrictMono r) :
    (M.submatrix r r).det = 1 := by
  have hsub_low : (M.submatrix r r).IsLowerTriangular := fun i j hij ↦ hM (hr hij)
  rw [det_of_isLowerTriangular _ hsub_low]
  exact Finset.prod_eq_one fun i _ ↦ hd (r i)

private lemma det_submatrix_self_of_isUpperTriangular_diag_one {n k : ℕ} {R : Type*}
    [CommRing R] {M : Matrix (Fin n) (Fin n) R} (hM : M.IsUpperTriangular)
    (hd : ∀ i, M i i = 1) {r : Fin k → Fin n} (hr : StrictMono r) :
    (M.submatrix r r).det = 1 := by
  have hsub_up : (M.submatrix r r).IsUpperTriangular := fun i j hij ↦ hM (hr hij)
  rw [det_of_isUpperTriangular hsub_up]
  exact Finset.prod_eq_one fun i _ ↦ hd (r i)

private lemma pos_principal_minors_mul {n : ℕ} {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {X Y : Matrix (Fin n) (Fin n) R}
    (hX : X.IsTotallyNonneg) (hY : Y.IsTotallyNonneg)
    (hXp : ∀ ⦃k : ℕ⦄ ⦃r : Fin k → Fin n⦄, StrictMono r → 0 < (X.submatrix r r).det)
    (hYp : ∀ ⦃k : ℕ⦄ ⦃r : Fin k → Fin n⦄, StrictMono r → 0 < (Y.submatrix r r).det)
    {k : ℕ} {r : Fin k → Fin n} (hr : StrictMono r) :
    0 < ((X * Y).submatrix r r).det := by
  rw [det_submatrix_mul_eq_sum_powersetCard]
  let s₀ : Finset (Fin n) := Finset.univ.image r
  have hs₀_card : s₀.card = k := by
    rw [Finset.card_image_of_injective _ hr.injective, Finset.card_univ, Fintype.card_fin]
  have hs₀_emb : (s₀.orderEmbOfFin hs₀_card : Fin k → Fin n) = r := by
    refine (s₀.orderEmbOfFin hs₀_card).strictMono.eq_of_range_eq hr ?_
    rw [Finset.range_orderEmbOfFin]
    ext x
    simp [s₀]
  refine Finset.sum_pos' (fun s _ ↦ ?_) ⟨⟨s₀, hs₀_card⟩, Finset.mem_univ _, ?_⟩
  · exact mul_nonneg (hX hr (s.1.orderEmbOfFin s.2).strictMono)
      (hY (s.1.orderEmbOfFin s.2).strictMono hr)
  · simp only
    rw [hs₀_emb]
    exact mul_pos (hXp hr) (hYp hr)

/-- **Karlin's Principal Minors Positivity Theorem** (Karlin 1968):
every principal submatrix `A.submatrix r r` (`StrictMono r`) of an invertible totally nonnegative
matrix over a strictly linearly ordered field `K` has strictly positive determinant. -/
theorem IsTotallyNonneg.det_submatrix_self_pos_of_det_ne_zero {n : ℕ} {K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] {A : Matrix (Fin n) (Fin n) K}
    (hA : A.IsTotallyNonneg) (hdet : A.det ≠ 0) {k : ℕ} {r : Fin k → Fin n}
    (hr : StrictMono r) : 0 < (A.submatrix r r).det := by
  obtain ⟨L, d, U, hL, hLlow, hLdiag, hd, hU, hUup, hUdiag, rfl⟩ :=
    IsTotallyNonneg.exists_ldu_decomposition hA hdet
  have hD_tn : (diagonal d).IsTotallyNonneg :=
    _root_.Matrix.IsTotallyNonneg.diagonal fun i ↦ (hd i).le
  have hD_pos : ∀ ⦃m : ℕ⦄ ⦃r' : Fin m → Fin n⦄, StrictMono r' →
      0 < ((diagonal d).submatrix r' r').det := by
    intro m r' hr'
    rw [det_submatrix_diagonal d hr'.injective]
    exact Finset.prod_pos fun u _ ↦ hd (r' u)
  have hLD_tn : (L * diagonal d).IsTotallyNonneg := IsTotallyNonneg.mul_of_ordered hL hD_tn
  have hLD_pos : ∀ ⦃m : ℕ⦄ ⦃r' : Fin m → Fin n⦄, StrictMono r' →
      0 < ((L * diagonal d).submatrix r' r').det := by
    intro m r' hr'
    exact pos_principal_minors_mul hL hD_tn
      (fun m' s hs ↦ by
        rw [det_submatrix_self_of_isLowerTriangular_diag_one hLlow hLdiag hs]
        exact zero_lt_one)
      hD_pos hr'
  exact pos_principal_minors_mul hLD_tn hU hLD_pos
    (fun m' s hs ↦ by
      rw [det_submatrix_self_of_isUpperTriangular_diag_one hUup hUdiag hs]
      exact zero_lt_one)
    hr

/-- **Karlin's Principal Minors Positivity Theorem (`Finset` form)**:
every principal minor `A.principalMinor I` (`I : Finset (Fin n)`) of an invertible totally
nonnegative matrix over a strictly linearly ordered field `K` is strictly positive. -/
theorem IsTotallyNonneg.forall_principalMinor_pos_of_det_ne_zero {n : ℕ} {K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] {A : Matrix (Fin n) (Fin n) K}
    (hA : A.IsTotallyNonneg) (hdet : A.det ≠ 0) (I : Finset (Fin n)) :
    0 < A.principalMinor I := by
  rw [principalMinor_def]
  let e : Fin I.card ≃ I := (I.orderIsoOfFin rfl).toEquiv
  have hdet_eq : (A.submatrix (Subtype.val : I → Fin n) Subtype.val).det =
      (A.submatrix (Subtype.val ∘ e) (Subtype.val ∘ e)).det := by
    rw [← det_submatrix_equiv_self e]
    rfl
  rw [hdet_eq]
  have he_mono : StrictMono (Subtype.val ∘ e) := fun _ _ h ↦
    (I.orderIsoOfFin rfl).strictMono h
  exact IsTotallyNonneg.det_submatrix_self_pos_of_det_ne_zero hA hdet he_mono

private lemma principalMinor_univ_eq_det {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) :
    A.principalMinor Finset.univ = A.det := by
  rw [principalMinor_def]
  let e : (Finset.univ : Finset (Fin n)) ≃ Fin n :=
    ⟨Subtype.val, fun i ↦ ⟨i, Finset.mem_univ i⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
  rw [← det_submatrix_equiv_self e.symm]
  rfl

/-- For a totally nonnegative square matrix `A` over a strictly linearly ordered field,
`A.det ≠ 0` if and only if every principal minor `A.principalMinor I` is strictly positive. -/
theorem IsTotallyNonneg.det_ne_zero_iff_forall_principalMinor_pos {n : ℕ} {K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] {A : Matrix (Fin n) (Fin n) K}
    (hA : A.IsTotallyNonneg) :
    A.det ≠ 0 ↔ ∀ I : Finset (Fin n), 0 < A.principalMinor I := by
  refine ⟨fun hdet I ↦ IsTotallyNonneg.forall_principalMinor_pos_of_det_ne_zero hA hdet I,
    fun hpos ↦ ?_⟩
  have huniv := hpos Finset.univ
  rw [principalMinor_univ_eq_det] at huniv
  exact huniv.ne'

end KarlinPrincipalMinors

section Witnesses

/-- Concrete `3 × 3` positive witness over `ℚ`: the `3 × 3` Pascal matrix
`!![1, 1, 1; 1, 2, 3; 1, 3, 6]` has strictly positive entries, admits the explicit Whitney
factorization
`whitneyLowerProd 3 (fun _ _ ↦ 1) * diagonal 1 * whitneyUpperProd 3 (fun _ _ ↦ 1)`,
is invertible and totally nonnegative, and has every principal minor strictly positive. -/
private theorem exists_isTotallyNonneg_pos_entries_witness :
    ∃ A : Matrix (Fin 3) (Fin 3) ℚ,
      A.IsTotallyNonneg ∧ A.det ≠ 0 ∧ (∀ i j, 0 < A i j) ∧
      A = whitneyLowerProd 3 (fun _ _ ↦ 1) * diagonal 1 * whitneyUpperProd 3 (fun _ _ ↦ 1) ∧
      ∀ I : Finset (Fin 3), 0 < A.principalMinor I := by
  let L : Matrix (Fin 3) (Fin 3) ℚ := whitneyLowerProd 3 (fun _ _ ↦ 1)
  let U : Matrix (Fin 3) (Fin 3) ℚ := whitneyUpperProd 3 (fun _ _ ↦ 1)
  let A : Matrix (Fin 3) (Fin 3) ℚ := L * diagonal 1 * U
  have hL : L.IsTotallyNonneg := isTotallyNonneg_whitneyLowerProd 3 (fun _ _ _ _ ↦ zero_le_one)
  have hU : U.IsTotallyNonneg := isTotallyNonneg_whitneyUpperProd 3 (fun _ _ _ _ ↦ zero_le_one)
  have hA : A.IsTotallyNonneg :=
    IsTotallyNonneg.mul_of_ordered
      (IsTotallyNonneg.mul_of_ordered hL _root_.Matrix.IsTotallyNonneg.one) hU
  have hdet : A.det ≠ 0 := by
    simp [A, L, U]
  refine ⟨A, hA, hdet, fun i j ↦ ?_, rfl,
    fun I ↦ IsTotallyNonneg.forall_principalMinor_pos_of_det_ne_zero hA hdet I⟩
  have hL_val : L = Matrix.of ![![1, 0, 0], ![1, 1, 0], ![1, 2, 1]] := by
    have hL_eq : L = transvection 2 1 1 * transvection 1 0 1 * transvection 2 1 1 := by
      simp [L, whitneyLowerProd_def, whitneyLowerCol_def, List.range_succ,
        List.drop_succ_cons, lowerBidiagElem_def, Matrix.mul_assoc]
    rw [hL_eq]
    ext a b
    fin_cases a <;> fin_cases b <;>
      norm_num [transvection, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.one_apply, Matrix.single]
  have hU_val : U = (Matrix.of ![![1, 0, 0], ![1, 1, 0], ![1, 2, 1]])ᵀ := by
    rw [← hL_val]
    exact (whitneyLowerProd_transpose 3 _).symm
  have hA_val : A = Matrix.of ![![1, 1, 1], ![1, 2, 3], ![1, 3, 6]] := by
    rw [show A = L * 1 * U by simp [A], Matrix.mul_one, hL_val, hU_val]
    ext a b
    fin_cases a <;> fin_cases b <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_three]
  rw [hA_val]
  fin_cases i <;> fin_cases j <;> norm_num

/-- Sharpness witness over `ℚ`: the singular rank-1 matrix `!![1, 1; 1, 1]` is totally
nonnegative (with all entries strictly positive) yet has `det = 0` and fails principal-minor
positivity on `Finset.univ`. -/
private theorem exists_isTotallyNonneg_singular_principalMinor_zero_witness :
    ∃ B : Matrix (Fin 2) (Fin 2) ℚ,
      B.IsTotallyNonneg ∧ B.det = 0 ∧ (∀ i j, 0 < B i j) ∧
      ¬ (∀ I : Finset (Fin 2), 0 < B.principalMinor I) := by
  let B : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![1, 1], ![1, 1]]
  have hB : B.IsTotallyNonneg := (isTotallyNonneg_fin_two_iff B).mpr
    ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [B],
     by simp [B, det_fin_two]⟩
  have hdet : B.det = 0 := by simp [B, det_fin_two]
  refine ⟨B, hB, hdet, fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [B], fun hpos ↦ ?_⟩
  have huniv := hpos Finset.univ
  rw [principalMinor_univ_eq_det, hdet] at huniv
  exact lt_irrefl 0 huniv

end Witnesses

end PaperLib.Matrix
