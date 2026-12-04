module

public import PaperLib.Analysis.TotalPositivity.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.GolubKahan

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Bidiagonal Minors, Total Nonnegativity, and Singularity-Free Bidiagonal Decomposition

Minor formulas and total nonnegativity for lower and upper bidiagonal matrices, ordinary
bidiagonal decomposition (`BD`), singularity-free bidiagonal decomposition (`[B, C] = SBD(A)`), and
unit bottom-right normalization of `SBD` factors via diagonal factor walking.

## Main definitions

* Singularity-free and ordinary bidiagonal decomposition:
  `PaperLib.Matrix.sbdLowerFactor`, `PaperLib.Matrix.sbdUpperFactor`,
  `PaperLib.Matrix.sbdDiagFactor`, `PaperLib.Matrix.sbdProduct`,
  `PaperLib.Matrix.bdLowerFactor`, `PaperLib.Matrix.bdUpperFactor`,
  `PaperLib.Matrix.bdProduct`, `PaperLib.Matrix.IsSBD`, `PaperLib.Matrix.IsBD`.
* Bottom-right unit normalization:
  `PaperLib.Matrix.sbdLowerBottomProd`, `PaperLib.Matrix.sbdUpperBottomProd`,
  `PaperLib.Matrix.sbdUnitBottomRightB`, `PaperLib.Matrix.sbdUnitBottomRightC`.

## Main results

* Bidiagonal minors and total nonnegativity:
  `PaperLib.Matrix.det_submatrix_eq_prod_of_isLowerBidiagonal`,
  `PaperLib.Matrix.det_submatrix_eq_prod_of_isUpperBidiagonal`,
  `PaperLib.Matrix.IsLowerBidiagonal.isTotallyNonnegRect`,
  `PaperLib.Matrix.IsLowerBidiagonal.isTotallyNonneg`,
  `PaperLib.Matrix.IsUpperBidiagonal.isTotallyNonnegRect`,
  `PaperLib.Matrix.IsUpperBidiagonal.isTotallyNonneg`,
  `PaperLib.Matrix.isTotallyNonneg_diagonal`, `PaperLib.Matrix.isTotallyNonneg_one`,
  `PaperLib.Matrix.isTotallyNonneg_list_prod`.
* Singularity-free and ordinary bidiagonal decomposition properties:
  `PaperLib.Matrix.isLowerBidiagonal_sbdLowerFactor`,
  `PaperLib.Matrix.isUpperBidiagonal_sbdUpperFactor`,
  `PaperLib.Matrix.isTotallyNonneg_sbdProduct`,
  `PaperLib.Matrix.isTotallyNonneg_sbdProduct_of_nonneg`,
  `PaperLib.Matrix.isTotallyNonneg_bdProduct`, `PaperLib.Matrix.IsSBD.eq`,
  `PaperLib.Matrix.IsBD.eq`, `PaperLib.Matrix.IsSBD.isTotallyNonneg`,
  `PaperLib.Matrix.IsBD.isTotallyNonneg`.
* Bottom-right unit normalization:
  `PaperLib.Matrix.mul_isLowerBidiagonal_unitBottomRight`,
  `PaperLib.Matrix.isUpperBidiagonal_mul_unitBottomRight`,
  `PaperLib.Matrix.sbdLowerBottomProd_def`, `PaperLib.Matrix.sbdUpperBottomProd_def`,
  `PaperLib.Matrix.sbd_unitBottomRight`, `PaperLib.Matrix.sbd_unitBottomRight_nonneg`.
* Concrete `Fin 3` witnesses:
  `PaperLib.Matrix.exists_isTotallyNonneg_lowerBidiag_finThree`,
  `PaperLib.Matrix.exists_isSBD_unitBottomRight_finThree`.

## References

* G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University Press,
  Baltimore, MD, 2013, `doi:10.56021/9781421407944`.
* L. N. Trefethen and D. Bau III, *Numerical Linear Algebra*, SIAM, Philadelphia, PA, 1997,
  `doi:10.1137/1.9780898719574`.
* M. Gasca and J. M. Peña, *Total positivity and Neville elimination*, Linear Algebra Appl.
  (1992), `doi:10.1016/0024-3795(92)90226-z`.
* J. W. Demmel and P. Koev, *The accurate and efficient solution of a totally positive generalized
  Vandermonde linear system*, SIAM J. Matrix Anal. Appl. (2005),
  `doi:10.1137/s0895479804440335`.
* P. Koev, *Accurate computations with totally nonnegative matrices*, SIAM J. Matrix Anal. Appl.
  (2007), `doi:10.1137/04061903x`.
* A. Barreras and J. M. Peña, *Accurate computations of matrices with bidiagonal decomposition
  using methods for totally positive matrices*, Numer. Linear Algebra Appl. (2012),
  `doi:10.1002/nla.1832`.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix Finset

/-! ### 1. Bidiagonal minors and total nonnegativity -/

section BidiagonalMinors

/-- Every `k × k` minor of a lower bidiagonal matrix `L` with strictly increasing row and column
indices equals the product `∏ u, L (rows u) (cols u)`. -/
theorem det_submatrix_eq_prod_of_isLowerBidiagonal {m n k : ℕ} {R : Type*} [CommRing R]
    {L : Matrix (Fin m) (Fin n) R} (hL : L.IsLowerBidiagonal)
    {rows : Fin k → Fin m} {cols : Fin k → Fin n}
    (hrows : StrictMono rows) (hcols : StrictMono cols) :
    (L.submatrix rows cols).det = ∏ u : Fin k, L (rows u) (cols u) := by
  revert rows cols
  induction k with
  | zero => intro _ _ _ _; simp [det_isEmpty]
  | succ k ih =>
    intro rows cols hrows hcols
    by_cases hrc : (rows 0 : ℕ) ≤ (cols 0 : ℕ)
    · rw [det_succ_row_zero, Finset.sum_eq_single (0 : Fin (k + 1))]
      · simp only [Fin.val_zero, pow_zero, one_mul, submatrix_apply, Fin.succAbove_zero]
        have hsub : (L.submatrix rows cols).submatrix Fin.succ Fin.succ =
            L.submatrix (rows ∘ Fin.succ) (cols ∘ Fin.succ) := rfl
        rw [hsub, ih (hrows.comp Fin.strictMono_succ) (hcols.comp Fin.strictMono_succ),
          Fin.prod_univ_succ]; rfl
      · intro j _ hj
        have hcol_lt : (cols 0 : ℕ) < (cols j : ℕ) := hcols (Fin.pos_of_ne_zero hj)
        simp [hL (rows 0) (cols j) ⟨by omega, by omega⟩]
      · intro h; exact absurd (Finset.mem_univ 0) h
    · rw [det_succ_column_zero, Finset.sum_eq_single (0 : Fin (k + 1))]
      · simp only [Fin.val_zero, pow_zero, one_mul, submatrix_apply, Fin.succAbove_zero]
        have hsub : (L.submatrix rows cols).submatrix Fin.succ Fin.succ =
            L.submatrix (rows ∘ Fin.succ) (cols ∘ Fin.succ) := rfl
        rw [hsub, ih (hrows.comp Fin.strictMono_succ) (hcols.comp Fin.strictMono_succ),
          Fin.prod_univ_succ]; rfl
      · intro i _ hi
        have hrow_lt : (rows 0 : ℕ) < (rows i : ℕ) := hrows (Fin.pos_of_ne_zero hi)
        simp [hL (rows i) (cols 0) ⟨by omega, by omega⟩]
      · intro h; exact absurd (Finset.mem_univ 0) h

/-- Every `k × k` minor of an upper bidiagonal matrix `U` with strictly increasing row and column
indices equals the product `∏ u, U (rows u) (cols u)`. -/
theorem det_submatrix_eq_prod_of_isUpperBidiagonal {m n k : ℕ} {R : Type*} [CommRing R]
    {U : Matrix (Fin m) (Fin n) R} (hU : U.IsUpperBidiagonal)
    {rows : Fin k → Fin m} {cols : Fin k → Fin n}
    (hrows : StrictMono rows) (hcols : StrictMono cols) :
    (U.submatrix rows cols).det = ∏ u : Fin k, U (rows u) (cols u) := by
  rw [← det_transpose, transpose_submatrix,
    det_submatrix_eq_prod_of_isLowerBidiagonal (isLowerBidiagonal_transpose_iff.mpr hU) hcols hrows]
  simp [transpose_apply]

/-- An entrywise nonnegative lower bidiagonal matrix is rectangularly totally nonnegative. -/
theorem IsLowerBidiagonal.isTotallyNonnegRect {m n : ℕ} {R : Type*} [CommRing R]
    [PartialOrder R] [IsOrderedRing R] {L : Matrix (Fin m) (Fin n) R}
    (hL : L.IsLowerBidiagonal) (hnn : ∀ i j, 0 ≤ L i j) : L.IsTotallyNonnegRect := by
  intro k rows cols hrows hcols
  rw [det_submatrix_eq_prod_of_isLowerBidiagonal hL hrows hcols]
  exact Finset.prod_nonneg fun u _ ↦ hnn _ _

/-- An entrywise nonnegative square lower bidiagonal matrix is totally nonnegative. -/
theorem IsLowerBidiagonal.isTotallyNonneg {n : ℕ} {R : Type*} [CommRing R]
    [PartialOrder R] [IsOrderedRing R] {L : Matrix (Fin n) (Fin n) R}
    (hL : L.IsLowerBidiagonal) (hnn : ∀ i j, 0 ≤ L i j) : L.IsTotallyNonneg :=
  IsLowerBidiagonal.isTotallyNonnegRect hL hnn

/-- An entrywise nonnegative upper bidiagonal matrix is rectangularly totally nonnegative. -/
theorem IsUpperBidiagonal.isTotallyNonnegRect {m n : ℕ} {R : Type*} [CommRing R]
    [PartialOrder R] [IsOrderedRing R] {U : Matrix (Fin m) (Fin n) R}
    (hU : U.IsUpperBidiagonal) (hnn : ∀ i j, 0 ≤ U i j) : U.IsTotallyNonnegRect := by
  intro k rows cols hrows hcols
  rw [det_submatrix_eq_prod_of_isUpperBidiagonal hU hrows hcols]
  exact Finset.prod_nonneg fun u _ ↦ hnn _ _

/-- An entrywise nonnegative square upper bidiagonal matrix is totally nonnegative. -/
theorem IsUpperBidiagonal.isTotallyNonneg {n : ℕ} {R : Type*} [CommRing R]
    [PartialOrder R] [IsOrderedRing R] {U : Matrix (Fin n) (Fin n) R}
    (hU : U.IsUpperBidiagonal) (hnn : ∀ i j, 0 ≤ U i j) : U.IsTotallyNonneg :=
  IsUpperBidiagonal.isTotallyNonnegRect hU hnn

/-- A diagonal matrix with nonnegative diagonal entries is totally nonnegative. -/
theorem isTotallyNonneg_diagonal {ι R : Type*} [PartialOrder ι] [DecidableEq ι]
    [CommRing R] [PartialOrder R] [IsOrderedRing R] {d : ι → R} (hd : ∀ i, 0 ≤ d i) :
    (diagonal d).IsTotallyNonneg :=
  IsTotallyNonneg.diagonal hd

/-- The identity matrix is totally nonnegative. -/
theorem isTotallyNonneg_one {ι R : Type*} [PartialOrder ι] [DecidableEq ι]
    [CommRing R] [PartialOrder R] [IsOrderedRing R] :
    (1 : Matrix ι ι R).IsTotallyNonneg :=
  IsTotallyNonneg.one

/-- A product of a list of totally nonnegative square matrices is totally nonnegative. -/
theorem isTotallyNonneg_list_prod {n : ℕ} {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {l : List (Matrix (Fin n) (Fin n) R)}
    (hl : ∀ M ∈ l, M.IsTotallyNonneg) : l.prod.IsTotallyNonneg := by
  induction l with
  | nil => rw [List.prod_nil]; exact isTotallyNonneg_one
  | cons M ms ih =>
    rw [List.prod_cons]
    exact (hl M (by simp)).mul (ih fun N hN ↦ hl N (by simp [hN]))

end BidiagonalMinors

/-! ### 2. Ordinary BD and Singularity-Free Bidiagonal Decomposition (`[B, C] = SBD(A)`) -/

section SBDDefs

variable {R : Type*}

/-- The `(k + 1)`-th lower bidiagonal factor `L_{k+1}` (`k : Fin (n - 1)`) in the
singularity-free bidiagonal decomposition `[B, C] = SBD(A)`. -/
def sbdLowerFactor [Zero R] [One R] (n : ℕ) (B : Matrix (Fin n) (Fin n) R)
    (C : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (k : Fin (n - 1)) :
    Matrix (Fin n) (Fin n) R :=
  lowerBidiag
    (fun r : Fin n ↦
      if h : n - 2 - k.1 ≤ r.1 then C ⟨r.1 + 1, by omega⟩ ⟨r.1 - (n - 2 - k.1), by omega⟩
      else 1)
    (fun r : Fin (n - 1) ↦
      if h : n - 2 - k.1 ≤ r.1 then B ⟨r.1 + 1, by omega⟩ ⟨r.1 - (n - 2 - k.1), by omega⟩
      else 0)

theorem sbdLowerFactor_def [Zero R] [One R] (n : ℕ) (B : Matrix (Fin n) (Fin n) R)
    (C : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (k : Fin (n - 1)) :
    sbdLowerFactor n B C k =
      lowerBidiag
        (fun r : Fin n ↦
          if h : n - 2 - k.1 ≤ r.1 then C ⟨r.1 + 1, by omega⟩ ⟨r.1 - (n - 2 - k.1), by omega⟩
          else 1)
        (fun r : Fin (n - 1) ↦
          if h : n - 2 - k.1 ≤ r.1 then B ⟨r.1 + 1, by omega⟩ ⟨r.1 - (n - 2 - k.1), by omega⟩
          else 0) := by rfl

@[simp, grind =] theorem sbdLowerFactor_apply_self [Zero R] [One R] (n : ℕ)
    (B : Matrix (Fin n) (Fin n) R) (C : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (k : Fin (n - 1)) (r : Fin n) :
    sbdLowerFactor n B C k r r =
      if h : n - 2 - k.1 ≤ r.1 then C ⟨r.1 + 1, by omega⟩ ⟨r.1 - (n - 2 - k.1), by omega⟩
      else 1 := by simp [sbdLowerFactor]

@[simp, grind =] theorem sbdLowerFactor_apply_subdiag [Zero R] [One R] (n : ℕ)
    (B : Matrix (Fin n) (Fin n) R) (C : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (k : Fin (n - 1)) (r : Fin (n - 1)) :
    sbdLowerFactor n B C k ⟨r.1 + 1, by omega⟩ ⟨r.1, by omega⟩ =
      if h : n - 2 - k.1 ≤ r.1 then B ⟨r.1 + 1, by omega⟩ ⟨r.1 - (n - 2 - k.1), by omega⟩
      else 0 := by simp [sbdLowerFactor]

/-- Subdiagonal entry `(i, j)` of `PaperLib.Matrix.sbdLowerFactor n B C k` when `i = j + 1`. -/
theorem sbdLowerFactor_apply_of_eq_add_one [Zero R] [One R] (n : ℕ)
    (B : Matrix (Fin n) (Fin n) R) (C : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (k : Fin (n - 1)) {i j : Fin n} (hij : (i : ℕ) = (j : ℕ) + 1) :
    sbdLowerFactor n B C k i j =
      if h : n - 2 - k.1 ≤ j.1 then B ⟨j.1 + 1, by omega⟩ ⟨j.1 - (n - 2 - k.1), by omega⟩
      else 0 := by rw [sbdLowerFactor_def, lowerBidiag_apply_of_eq_add_one _ _ hij]

/-- Off-band entries of `PaperLib.Matrix.sbdLowerFactor n B C k` vanish. -/
theorem sbdLowerFactor_apply_ne [Zero R] [One R] (n : ℕ)
    (B : Matrix (Fin n) (Fin n) R) (C : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (k : Fin (n - 1)) {i j : Fin n} (hij : (i : ℕ) ≠ (j : ℕ) ∧ (i : ℕ) ≠ (j : ℕ) + 1) :
    sbdLowerFactor n B C k i j = 0 := by rw [sbdLowerFactor_def, lowerBidiag_apply_ne _ _ hij]

/-- Every `PaperLib.Matrix.sbdLowerFactor n B C k` is lower bidiagonal. -/
theorem isLowerBidiagonal_sbdLowerFactor [Zero R] [One R] (n : ℕ)
    (B : Matrix (Fin n) (Fin n) R) (C : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (k : Fin (n - 1)) : (sbdLowerFactor n B C k).IsLowerBidiagonal :=
  isLowerBidiagonal_lowerBidiag _ _

/-- The `(k + 1)`-th upper bidiagonal factor `U_{k+1}` (`k : Fin (n - 1)`) in the
singularity-free bidiagonal decomposition `[B, C] = SBD(A)`. -/
def sbdUpperFactor [Zero R] [One R] (n : ℕ) (B : Matrix (Fin n) (Fin n) R)
    (C : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (k : Fin (n - 1)) :
    Matrix (Fin n) (Fin n) R :=
  upperBidiag
    (fun r : Fin n ↦
      if h : n - 2 - k.1 ≤ r.1 then C ⟨r.1 - (n - 2 - k.1), by omega⟩ ⟨r.1 + 1, by omega⟩
      else 1)
    (fun r : Fin (n - 1) ↦
      if h : n - 2 - k.1 ≤ r.1 then B ⟨r.1 - (n - 2 - k.1), by omega⟩ ⟨r.1 + 1, by omega⟩
      else 0)

theorem sbdUpperFactor_def [Zero R] [One R] (n : ℕ) (B : Matrix (Fin n) (Fin n) R)
    (C : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (k : Fin (n - 1)) :
    sbdUpperFactor n B C k =
      upperBidiag
        (fun r : Fin n ↦
          if h : n - 2 - k.1 ≤ r.1 then C ⟨r.1 - (n - 2 - k.1), by omega⟩ ⟨r.1 + 1, by omega⟩
          else 1)
        (fun r : Fin (n - 1) ↦
          if h : n - 2 - k.1 ≤ r.1 then B ⟨r.1 - (n - 2 - k.1), by omega⟩ ⟨r.1 + 1, by omega⟩
          else 0) := by rfl

@[simp, grind =] theorem sbdUpperFactor_apply_self [Zero R] [One R] (n : ℕ)
    (B : Matrix (Fin n) (Fin n) R) (C : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (k : Fin (n - 1)) (r : Fin n) :
    sbdUpperFactor n B C k r r =
      if h : n - 2 - k.1 ≤ r.1 then C ⟨r.1 - (n - 2 - k.1), by omega⟩ ⟨r.1 + 1, by omega⟩
      else 1 := by simp [sbdUpperFactor]

@[simp, grind =] theorem sbdUpperFactor_apply_superdiag [Zero R] [One R] (n : ℕ)
    (B : Matrix (Fin n) (Fin n) R) (C : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (k : Fin (n - 1)) (r : Fin (n - 1)) :
    sbdUpperFactor n B C k ⟨r.1, by omega⟩ ⟨r.1 + 1, by omega⟩ =
      if h : n - 2 - k.1 ≤ r.1 then B ⟨r.1 - (n - 2 - k.1), by omega⟩ ⟨r.1 + 1, by omega⟩
      else 0 := by simp [sbdUpperFactor]

/-- Superdiagonal entry `(i, j)` of `PaperLib.Matrix.sbdUpperFactor n B C k` when `j = i + 1`. -/
theorem sbdUpperFactor_apply_of_eq_add_one [Zero R] [One R] (n : ℕ)
    (B : Matrix (Fin n) (Fin n) R) (C : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (k : Fin (n - 1)) {i j : Fin n} (hij : (j : ℕ) = (i : ℕ) + 1) :
    sbdUpperFactor n B C k i j =
      if h : n - 2 - k.1 ≤ i.1 then B ⟨i.1 - (n - 2 - k.1), by omega⟩ ⟨i.1 + 1, by omega⟩
      else 0 := by rw [sbdUpperFactor_def, upperBidiag_apply_of_eq_add_one _ _ hij]

/-- Off-band entries of `PaperLib.Matrix.sbdUpperFactor n B C k` vanish. -/
theorem sbdUpperFactor_apply_ne [Zero R] [One R] (n : ℕ)
    (B : Matrix (Fin n) (Fin n) R) (C : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (k : Fin (n - 1)) {i j : Fin n} (hij : (j : ℕ) ≠ i ∧ (j : ℕ) ≠ (i : ℕ) + 1) :
    sbdUpperFactor n B C k i j = 0 := by rw [sbdUpperFactor_def, upperBidiag_apply_of_ne _ _ hij]

/-- Every `PaperLib.Matrix.sbdUpperFactor n B C k` is upper bidiagonal. -/
theorem isUpperBidiagonal_sbdUpperFactor [Zero R] [One R] (n : ℕ)
    (B : Matrix (Fin n) (Fin n) R) (C : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (k : Fin (n - 1)) : (sbdUpperFactor n B C k).IsUpperBidiagonal :=
  isUpperBidiagonal_upperBidiag _ _

@[simp, grind =] theorem sbdLowerFactor_transpose [Zero R] [One R] (n : ℕ)
    (B : Matrix (Fin n) (Fin n) R) (C : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (k : Fin (n - 1)) :
    (sbdLowerFactor n B C k)ᵀ = sbdUpperFactor n Bᵀ Cᵀ k := by
  rw [sbdLowerFactor_def, lowerBidiag_transpose]; rfl

@[simp, grind =] theorem sbdUpperFactor_transpose [Zero R] [One R] (n : ℕ)
    (B : Matrix (Fin n) (Fin n) R) (C : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (k : Fin (n - 1)) :
    (sbdUpperFactor n B C k)ᵀ = sbdLowerFactor n Bᵀ Cᵀ k := by
  rw [show sbdUpperFactor n B C k = (sbdLowerFactor n Bᵀ Cᵀ k)ᵀ from
    (sbdLowerFactor_transpose n Bᵀ Cᵀ k).symm, transpose_transpose]

/-- The central diagonal factor `D = diag(B_{0,0}, ..., B_{n-1,n-1})` in `SBD` and `BD`. -/
def sbdDiagFactor [Zero R] (n : ℕ) (B : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  diagonal fun i ↦ B i i

theorem sbdDiagFactor_def [Zero R] (n : ℕ) (B : Matrix (Fin n) (Fin n) R) :
    sbdDiagFactor n B = diagonal fun i ↦ B i i := by rfl

@[simp, grind =] theorem sbdDiagFactor_apply [Zero R] (n : ℕ) (B : Matrix (Fin n) (Fin n) R)
    (i j : Fin n) : sbdDiagFactor n B i j = if i = j then B i i else 0 := by
  simp [sbdDiagFactor, diagonal_apply]

@[simp] theorem sbdDiagFactor_transpose [Zero R] (n : ℕ) (B : Matrix (Fin n) (Fin n) R) :
    (sbdDiagFactor n B)ᵀ = sbdDiagFactor n Bᵀ := by
  ext i j; by_cases h : i = j <;> simp [transpose_apply, h, eq_comm]

/-- Full product `L_1 ⋯ L_{n-1} D U_{n-1} ⋯ U_1` of a singularity-free bidiagonal
decomposition `[B, C]`. -/
def sbdProduct [Semiring R] (n : ℕ) (B : Matrix (Fin n) (Fin n) R)
    (C : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : Matrix (Fin n) (Fin n) R :=
  (List.ofFn (sbdLowerFactor n B C)).prod * sbdDiagFactor n B *
    (List.ofFn (sbdUpperFactor n B C)).reverse.prod

theorem sbdProduct_def [Semiring R] (n : ℕ) (B : Matrix (Fin n) (Fin n) R)
    (C : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    sbdProduct n B C =
      (List.ofFn (sbdLowerFactor n B C)).prod * sbdDiagFactor n B *
        (List.ofFn (sbdUpperFactor n B C)).reverse.prod := by rfl

@[simp, grind =] theorem sbdProduct_zero [Semiring R] (B : Matrix (Fin 0) (Fin 0) R)
    (C : Matrix (Fin 1) (Fin 1) R) : sbdProduct 0 B C = 1 := by ext i; exact Fin.elim0 i

@[simp, grind =] theorem sbdProduct_one [Semiring R] (B : Matrix (Fin 1) (Fin 1) R)
    (C : Matrix (Fin 2) (Fin 2) R) : sbdProduct 1 B C = sbdDiagFactor 1 B := by simp [sbdProduct]

/-- Ordinary unit-lower bidiagonal factor (`sbdLowerFactor` with all `C`-entries equal to `1`). -/
def bdLowerFactor [Zero R] [One R] (n : ℕ) (M : Matrix (Fin n) (Fin n) R)
    (k : Fin (n - 1)) : Matrix (Fin n) (Fin n) R :=
  sbdLowerFactor n M (of fun _ _ ↦ 1) k

theorem bdLowerFactor_def [Zero R] [One R] (n : ℕ) (M : Matrix (Fin n) (Fin n) R)
    (k : Fin (n - 1)) :
    bdLowerFactor n M k = sbdLowerFactor n M (of fun _ _ ↦ 1) k := by rfl

@[simp, grind =] theorem sbdLowerFactor_of_one [Zero R] [One R] (n : ℕ)
    (M : Matrix (Fin n) (Fin n) R) (k : Fin (n - 1)) :
    sbdLowerFactor n M (of fun _ _ ↦ 1) k = bdLowerFactor n M k := by rfl

@[simp, grind =] theorem bdLowerFactor_apply_self [Zero R] [One R] (n : ℕ)
    (M : Matrix (Fin n) (Fin n) R) (k : Fin (n - 1)) (r : Fin n) :
    bdLowerFactor n M k r r = 1 := by
  rw [bdLowerFactor_def, sbdLowerFactor_apply_self]; split_ifs <;> rfl

@[simp, grind =] theorem bdLowerFactor_apply_subdiag [Zero R] [One R] (n : ℕ)
    (M : Matrix (Fin n) (Fin n) R) (k : Fin (n - 1)) (r : Fin (n - 1)) :
    bdLowerFactor n M k ⟨r.1 + 1, by omega⟩ ⟨r.1, by omega⟩ =
      if h : n - 2 - k.1 ≤ r.1 then M ⟨r.1 + 1, by omega⟩ ⟨r.1 - (n - 2 - k.1), by omega⟩
      else 0 := by rw [bdLowerFactor_def, sbdLowerFactor_apply_subdiag]

theorem isLowerBidiagonal_bdLowerFactor [Zero R] [One R] (n : ℕ)
    (M : Matrix (Fin n) (Fin n) R) (k : Fin (n - 1)) :
    (bdLowerFactor n M k).IsLowerBidiagonal := isLowerBidiagonal_sbdLowerFactor n M _ k

/-- Ordinary unit-upper bidiagonal factor (`sbdUpperFactor` with all `C`-entries equal to `1`). -/
def bdUpperFactor [Zero R] [One R] (n : ℕ) (M : Matrix (Fin n) (Fin n) R)
    (k : Fin (n - 1)) : Matrix (Fin n) (Fin n) R :=
  sbdUpperFactor n M (of fun _ _ ↦ 1) k

theorem bdUpperFactor_def [Zero R] [One R] (n : ℕ) (M : Matrix (Fin n) (Fin n) R)
    (k : Fin (n - 1)) :
    bdUpperFactor n M k = sbdUpperFactor n M (of fun _ _ ↦ 1) k := by rfl

@[simp, grind =] theorem sbdUpperFactor_of_one [Zero R] [One R] (n : ℕ)
    (M : Matrix (Fin n) (Fin n) R) (k : Fin (n - 1)) :
    sbdUpperFactor n M (of fun _ _ ↦ 1) k = bdUpperFactor n M k := by rfl

@[simp, grind =] theorem bdUpperFactor_apply_self [Zero R] [One R] (n : ℕ)
    (M : Matrix (Fin n) (Fin n) R) (k : Fin (n - 1)) (r : Fin n) :
    bdUpperFactor n M k r r = 1 := by
  rw [bdUpperFactor_def, sbdUpperFactor_apply_self]; split_ifs <;> rfl

@[simp, grind =] theorem bdUpperFactor_apply_superdiag [Zero R] [One R] (n : ℕ)
    (M : Matrix (Fin n) (Fin n) R) (k : Fin (n - 1)) (r : Fin (n - 1)) :
    bdUpperFactor n M k ⟨r.1, by omega⟩ ⟨r.1 + 1, by omega⟩ =
      if h : n - 2 - k.1 ≤ r.1 then M ⟨r.1 - (n - 2 - k.1), by omega⟩ ⟨r.1 + 1, by omega⟩
      else 0 := by rw [bdUpperFactor_def, sbdUpperFactor_apply_superdiag]

theorem isUpperBidiagonal_bdUpperFactor [Zero R] [One R] (n : ℕ)
    (M : Matrix (Fin n) (Fin n) R) (k : Fin (n - 1)) :
    (bdUpperFactor n M k).IsUpperBidiagonal := isUpperBidiagonal_sbdUpperFactor n M _ k

/-- Full product of an ordinary bidiagonal decomposition `BD(M)`. -/
def bdProduct [Semiring R] (n : ℕ) (M : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  (List.ofFn (bdLowerFactor n M)).prod * sbdDiagFactor n M *
    (List.ofFn (bdUpperFactor n M)).reverse.prod

theorem bdProduct_def [Semiring R] (n : ℕ) (M : Matrix (Fin n) (Fin n) R) :
    bdProduct n M =
      (List.ofFn (bdLowerFactor n M)).prod * sbdDiagFactor n M *
        (List.ofFn (bdUpperFactor n M)).reverse.prod := by rfl

theorem bdProduct_eq_sbdProduct [Semiring R] (n : ℕ) (M : Matrix (Fin n) (Fin n) R) :
    bdProduct n M = sbdProduct n M (of fun _ _ ↦ 1) := by rfl

@[simp, grind =] theorem sbdProduct_of_one [Semiring R] (n : ℕ) (M : Matrix (Fin n) (Fin n) R) :
    sbdProduct n M (of fun _ _ ↦ 1) = bdProduct n M := by rfl

@[simp, grind =] theorem bdProduct_zero [Semiring R] (M : Matrix (Fin 0) (Fin 0) R) :
    bdProduct 0 M = 1 := sbdProduct_zero M _

@[simp, grind =] theorem bdProduct_one [Semiring R] (M : Matrix (Fin 1) (Fin 1) R) :
    bdProduct 1 M = sbdDiagFactor 1 M := sbdProduct_one M _

private theorem list_prod_map_transpose {n : ℕ} [CommSemiring R]
    (l : List (Matrix (Fin n) (Fin n) R)) : l.prodᵀ = (l.map transpose).reverse.prod := by
  induction l with
  | nil => simp
  | cons A as ih =>
    rw [List.prod_cons, show (A * as.prod)ᵀ = as.prodᵀ * Aᵀ from transpose_mul A as.prod,
      ih, List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton]

/-- Transposing an `SBD` product transposes `B` and `C`. -/
@[simp, grind =] theorem sbdProduct_transpose [CommRing R] (n : ℕ)
    (B : Matrix (Fin n) (Fin n) R) (C : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    (sbdProduct n B C)ᵀ = sbdProduct n Bᵀ Cᵀ := by
  rw [sbdProduct_def, transpose_mul, transpose_mul, list_prod_map_transpose,
    list_prod_map_transpose, sbdDiagFactor_transpose, List.map_reverse, List.reverse_reverse,
    List.map_ofFn, List.map_ofFn]
  have h1 : (transpose ∘ sbdUpperFactor n B C) = sbdLowerFactor n Bᵀ Cᵀ :=
    funext (sbdUpperFactor_transpose n B C)
  have h2 : (transpose ∘ sbdLowerFactor n B C) = sbdUpperFactor n Bᵀ Cᵀ :=
    funext (sbdLowerFactor_transpose n B C)
  rw [h1, h2, sbdProduct_def, _root_.Matrix.mul_assoc]

/-- Transposing an ordinary `BD` product transposes `M`. -/
@[simp, grind =] theorem bdProduct_transpose [CommRing R] (n : ℕ) (M : Matrix (Fin n) (Fin n) R) :
    (bdProduct n M)ᵀ = bdProduct n Mᵀ := by
  have h1 : (of fun _ _ : Fin (n + 1) ↦ (1 : R))ᵀ = of fun _ _ ↦ 1 := by ext; rfl
  rw [bdProduct_eq_sbdProduct, sbdProduct_transpose, h1, sbdProduct_of_one]

/-- Predicate stating that `[B, C]` is a singularity-free bidiagonal decomposition of `A`. -/
def IsSBD [Semiring R] {n : ℕ} (A B : Matrix (Fin n) (Fin n) R)
    (C : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : Prop :=
  A = sbdProduct n B C

theorem isSBD_def [Semiring R] {n : ℕ} (A B : Matrix (Fin n) (Fin n) R)
    (C : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    IsSBD A B C ↔ A = sbdProduct n B C := by exact Iff.rfl

@[simp, grind =] theorem isSBD_iff [Semiring R] {n : ℕ} {A B : Matrix (Fin n) (Fin n) R}
    {C : Matrix (Fin (n + 1)) (Fin (n + 1)) R} :
    IsSBD A B C ↔ A = sbdProduct n B C := by exact Iff.rfl

/-- Unwrap `PaperLib.Matrix.IsSBD` into the underlying matrix product equality. -/
theorem IsSBD.eq [Semiring R] {n : ℕ} {A B : Matrix (Fin n) (Fin n) R}
    {C : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (h : IsSBD A B C) :
    A = sbdProduct n B C := by exact h

/-- Predicate stating that `M` is an ordinary bidiagonal decomposition of `A`. -/
def IsBD [Semiring R] {n : ℕ} (A M : Matrix (Fin n) (Fin n) R) : Prop :=
  A = bdProduct n M

theorem isBD_def [Semiring R] {n : ℕ} (A M : Matrix (Fin n) (Fin n) R) :
    IsBD A M ↔ A = bdProduct n M := by exact Iff.rfl

@[simp, grind =] theorem isBD_iff [Semiring R] {n : ℕ} {A M : Matrix (Fin n) (Fin n) R} :
    IsBD A M ↔ A = bdProduct n M := by exact Iff.rfl

/-- Unwrap `PaperLib.Matrix.IsBD` into the underlying matrix product equality. -/
theorem IsBD.eq [Semiring R] {n : ℕ} {A M : Matrix (Fin n) (Fin n) R} (h : IsBD A M) :
    A = bdProduct n M := by exact h

theorem isBD_iff_isSBD [Semiring R] {n : ℕ} (A M : Matrix (Fin n) (Fin n) R) :
    IsBD A M ↔ IsSBD A M (of fun _ _ ↦ 1) := by exact Iff.rfl

private theorem sbdLowerFactor_nonneg {n : ℕ} [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {B : Matrix (Fin n) (Fin n) R} {C : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    (hB : ∀ i j, 0 ≤ B i j)
    (hC : ∀ i j : Fin (n + 1),
      ((j : ℕ) < i ∧ (i : ℕ) - j < n) ∨ ((i : ℕ) < j ∧ (j : ℕ) - i < n) → 0 ≤ C i j)
    (k : Fin (n - 1)) (i j : Fin n) : 0 ≤ sbdLowerFactor n B C k i j := by
  by_cases h1 : (i : ℕ) = (j : ℕ)
  · rcases Fin.ext h1 with rfl
    rw [sbdLowerFactor_apply_self]
    split_ifs with h
    · exact hC _ _ (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩)
    · exact zero_le_one
  · by_cases h2 : (i : ℕ) = (j : ℕ) + 1
    · rw [sbdLowerFactor_apply_of_eq_add_one n B C k h2]
      split_ifs <;> [exact hB _ _; exact le_rfl]
    · rw [sbdLowerFactor_apply_ne n B C k ⟨h1, h2⟩]

private theorem sbdUpperFactor_nonneg {n : ℕ} [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {B : Matrix (Fin n) (Fin n) R} {C : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    (hB : ∀ i j, 0 ≤ B i j)
    (hC : ∀ i j : Fin (n + 1),
      ((j : ℕ) < i ∧ (i : ℕ) - j < n) ∨ ((i : ℕ) < j ∧ (j : ℕ) - i < n) → 0 ≤ C i j)
    (k : Fin (n - 1)) (i j : Fin n) : 0 ≤ sbdUpperFactor n B C k i j := by
  by_cases h1 : (j : ℕ) = (i : ℕ)
  · rcases Fin.ext h1.symm with rfl
    rw [sbdUpperFactor_apply_self]
    split_ifs with h
    · exact hC _ _ (Or.inr ⟨by dsimp; omega, by dsimp; omega⟩)
    · exact zero_le_one
  · by_cases h2 : (j : ℕ) = (i : ℕ) + 1
    · rw [sbdUpperFactor_apply_of_eq_add_one n B C k h2]
      split_ifs <;> [exact hB _ _; exact le_rfl]
    · rw [sbdUpperFactor_apply_ne n B C k ⟨h1, h2⟩]

/-- Any `SBD` product whose active entries in `B` and `C` are nonnegative is totally
nonnegative. -/
theorem isTotallyNonneg_sbdProduct {n : ℕ} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {B : Matrix (Fin n) (Fin n) R} {C : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    (hB : ∀ i j, 0 ≤ B i j)
    (hC : ∀ i j : Fin (n + 1),
      ((j : ℕ) < i ∧ (i : ℕ) - j < n) ∨ ((i : ℕ) < j ∧ (j : ℕ) - i < n) → 0 ≤ C i j) :
    (sbdProduct n B C).IsTotallyNonneg := by
  rw [sbdProduct_def]
  have hL : (List.ofFn (sbdLowerFactor n B C)).prod.IsTotallyNonneg := by
    refine isTotallyNonneg_list_prod fun M hM ↦ ?_
    rcases List.mem_ofFn.mp hM with ⟨k, rfl⟩
    exact IsLowerBidiagonal.isTotallyNonneg (isLowerBidiagonal_sbdLowerFactor n B C k)
      (sbdLowerFactor_nonneg hB hC k)
  have hD : (sbdDiagFactor n B).IsTotallyNonneg := isTotallyNonneg_diagonal fun i ↦ hB i i
  have hU : (List.ofFn (sbdUpperFactor n B C)).reverse.prod.IsTotallyNonneg := by
    refine isTotallyNonneg_list_prod fun M hM ↦ ?_
    rw [List.mem_reverse] at hM
    rcases List.mem_ofFn.mp hM with ⟨k, rfl⟩
    exact IsUpperBidiagonal.isTotallyNonneg (isUpperBidiagonal_sbdUpperFactor n B C k)
      (sbdUpperFactor_nonneg hB hC k)
  exact (hL.mul hD).mul hU

/-- Entrywise nonnegative `B` and `C` give a totally nonnegative `SBD` product. -/
theorem isTotallyNonneg_sbdProduct_of_nonneg {n : ℕ} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {B : Matrix (Fin n) (Fin n) R}
    {C : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    (hB : ∀ i j, 0 ≤ B i j) (hC : ∀ i j, 0 ≤ C i j) :
    (sbdProduct n B C).IsTotallyNonneg :=
  isTotallyNonneg_sbdProduct hB fun i j _ ↦ hC i j

/-- If `A` has an `SBD` with nonnegative active entries, then `A` is totally nonnegative. -/
theorem IsSBD.isTotallyNonneg {n : ℕ} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {A B : Matrix (Fin n) (Fin n) R} {C : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    (hA : IsSBD A B C) (hB : ∀ i j, 0 ≤ B i j)
    (hC : ∀ i j : Fin (n + 1),
      ((j : ℕ) < i ∧ (i : ℕ) - j < n) ∨ ((i : ℕ) < j ∧ (j : ℕ) - i < n) → 0 ≤ C i j) :
    A.IsTotallyNonneg := by exact hA ▸ isTotallyNonneg_sbdProduct hB hC

/-- Any ordinary `BD` product of an entrywise nonnegative matrix `M` is totally nonnegative. -/
theorem isTotallyNonneg_bdProduct {n : ℕ} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {M : Matrix (Fin n) (Fin n) R} (hM : ∀ i j, 0 ≤ M i j) :
    (bdProduct n M).IsTotallyNonneg :=
  isTotallyNonneg_sbdProduct hM fun _ _ _ ↦ zero_le_one

/-- If `A` has an ordinary `BD` with entrywise nonnegative parameter matrix `M`, then `A` is
totally nonnegative. -/
theorem IsBD.isTotallyNonneg {n : ℕ} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {A M : Matrix (Fin n) (Fin n) R} (hA : IsBD A M) (hM : ∀ i j, 0 ≤ M i j) :
    A.IsTotallyNonneg := by exact hA ▸ isTotallyNonneg_bdProduct hM

end SBDDefs

/-! ### 3. Bottom-right `(n, n)` unit normalization via diagonal factor walking -/

section UnitBottomRight

/-- Walking a bottom-right diagonal matrix from left to right across a lower bidiagonal factor `L`,
normalizing `L ⟨n - 1, _⟩ ⟨n - 1, _⟩` to `1` and scaling `L ⟨n - 1, _⟩ ⟨n - 2, _⟩` by `x`. -/
theorem mul_isLowerBidiagonal_unitBottomRight {n : ℕ} {R : Type*} [CommRing R] (hn : 1 ≤ n)
    {L L' : Matrix (Fin n) (Fin n) R} (hL : L.IsLowerBidiagonal) (x : R)
    (hdiag : L' ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ = 1)
    (hsub : ∀ h : 2 ≤ n,
      L' ⟨n - 1, by omega⟩ ⟨n - 2, by omega⟩ = L ⟨n - 1, by omega⟩ ⟨n - 2, by omega⟩ * x)
    (hother : ∀ i j : Fin n, ¬(i.1 = n - 1 ∧ j.1 = n - 1) →
      ¬(2 ≤ n ∧ i.1 = n - 1 ∧ j.1 = n - 2) → L' i j = L i j) :
    diagonal (fun i : Fin n ↦ if i.1 = n - 1 then x else 1) * L =
      L' * diagonal (fun i : Fin n ↦
        if i.1 = n - 1 then x * L ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ else 1) := by
  ext i j
  rw [diagonal_mul, mul_diagonal]
  by_cases hi : i.1 = n - 1 <;> by_cases hj : j.1 = n - 1
  · have hi' : i = ⟨n - 1, Nat.sub_one_lt_of_lt hn⟩ := Fin.ext hi
    have hj' : j = ⟨n - 1, Nat.sub_one_lt_of_lt hn⟩ := Fin.ext hj
    rw [hi', hj']; simp [hdiag]
  · by_cases hj2 : 2 ≤ n ∧ j.1 = n - 2
    · have hi' : i = ⟨n - 1, Nat.sub_one_lt_of_lt hn⟩ := Fin.ext hi
      have hj' : j = ⟨n - 2, by omega⟩ := Fin.ext hj2.2
      rw [hi', hj']; simp [show n - 2 ≠ n - 1 by omega, hsub hj2.1]; ring
    · have hL0 : L i j = 0 := hL i j ⟨by omega, by omega⟩
      have hL'0 : L' i j = 0 :=
        (hother i j (fun h ↦ hj h.2) (fun h ↦ hj2 ⟨h.1, h.2.2⟩)).trans hL0
      simp [hi, hj, hL0, hL'0]
  · have hL0 : L i j = 0 := hL i j ⟨by omega, by omega⟩
    have hL'0 : L' i j = 0 := (hother i j (fun h ↦ hi h.1) (fun h ↦ hi h.2.1)).trans hL0
    simp [hi, hj, hL0, hL'0]
  · have hL'eq : L' i j = L i j := hother i j (fun h ↦ hi h.1) (fun h ↦ hi h.2.1)
    simp [hi, hj, hL'eq]

/-- Dual walking lemma for an upper bidiagonal factor `U`: walking a bottom-right diagonal matrix
from right to left across `U`, normalizing `U ⟨n - 1, _⟩ ⟨n - 1, _⟩` to `1` and scaling
`U ⟨n - 2, _⟩ ⟨n - 1, _⟩` by `y`. -/
theorem isUpperBidiagonal_mul_unitBottomRight {n : ℕ} {R : Type*} [CommRing R] (hn : 1 ≤ n)
    {U U' : Matrix (Fin n) (Fin n) R} (hU : U.IsUpperBidiagonal) (y : R)
    (hdiag : U' ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ = 1)
    (hsub : ∀ h : 2 ≤ n,
      U' ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ = U ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ * y)
    (hother : ∀ i j : Fin n, ¬(i.1 = n - 1 ∧ j.1 = n - 1) →
      ¬(2 ≤ n ∧ i.1 = n - 2 ∧ j.1 = n - 1) → U' i j = U i j) :
    U * diagonal (fun i : Fin n ↦ if i.1 = n - 1 then y else 1) =
      diagonal (fun i : Fin n ↦
        if i.1 = n - 1 then y * U ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ else 1) * U' := by
  refine transpose_inj.mp ?_
  rw [transpose_mul, transpose_mul, diagonal_transpose, diagonal_transpose]
  exact mul_isLowerBidiagonal_unitBottomRight hn (isLowerBidiagonal_transpose_iff.mpr hU) y
    hdiag hsub fun i j h1 h2 ↦ hother j i (by tauto) (by tauto)

/-- Running product of the bottom-right entries of the first `k` lower `SBD` factors. -/
def sbdLowerBottomProd {R : Type*} [CommMonoid R] (n : ℕ)
    (C : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (k : ℕ) : R :=
  ∏ j : Fin k, if h : j.1 < n - 1 then C ⟨n, Nat.lt_succ_self n⟩ ⟨j.1 + 1, by omega⟩ else 1

/-- Running product of the bottom-right entries of the first `k` upper `SBD` factors. -/
def sbdUpperBottomProd {R : Type*} [CommMonoid R] (n : ℕ)
    (C : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (k : ℕ) : R :=
  ∏ j : Fin k, if h : j.1 < n - 1 then C ⟨j.1 + 1, by omega⟩ ⟨n, Nat.lt_succ_self n⟩ else 1

theorem sbdLowerBottomProd_def {R : Type*} [CommMonoid R] (n : ℕ)
    (C : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (k : ℕ) :
    sbdLowerBottomProd n C k =
      ∏ j : Fin k,
        if h : j.1 < n - 1 then C ⟨n, Nat.lt_succ_self n⟩ ⟨j.1 + 1, by omega⟩ else 1 := by rfl

theorem sbdUpperBottomProd_def {R : Type*} [CommMonoid R] (n : ℕ)
    (C : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (k : ℕ) :
    sbdUpperBottomProd n C k =
      ∏ j : Fin k,
        if h : j.1 < n - 1 then C ⟨j.1 + 1, by omega⟩ ⟨n, Nat.lt_succ_self n⟩ else 1 := by rfl

@[simp] theorem sbdLowerBottomProd_zero {R : Type*} [CommMonoid R] (n : ℕ)
    (C : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : sbdLowerBottomProd n C 0 = 1 := by
  simp [sbdLowerBottomProd]

@[simp] theorem sbdUpperBottomProd_zero {R : Type*} [CommMonoid R] (n : ℕ)
    (C : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : sbdUpperBottomProd n C 0 = 1 := by
  simp [sbdUpperBottomProd]

theorem sbdLowerBottomProd_succ {R : Type*} [CommMonoid R] (n : ℕ)
    (C : Matrix (Fin (n + 1)) (Fin (n + 1)) R) {k : ℕ} (hk : k < n - 1) :
    sbdLowerBottomProd n C (k + 1) =
      sbdLowerBottomProd n C k * C ⟨n, Nat.lt_succ_self n⟩ ⟨k + 1, by omega⟩ := by
  simp [sbdLowerBottomProd, Fin.prod_univ_castSucc, hk]

theorem sbdUpperBottomProd_succ {R : Type*} [CommMonoid R] (n : ℕ)
    (C : Matrix (Fin (n + 1)) (Fin (n + 1)) R) {k : ℕ} (hk : k < n - 1) :
    sbdUpperBottomProd n C (k + 1) =
      sbdUpperBottomProd n C k * C ⟨k + 1, by omega⟩ ⟨n, Nat.lt_succ_self n⟩ := by
  simp [sbdUpperBottomProd, Fin.prod_univ_castSucc, hk]

/-- Normalized `B` matrix obtained by walking bottom-right diagonal entries of `C` into row
`n - 1`, column `n - 1`, and entry `(n - 1, n - 1)` of `B`. -/
def sbdUnitBottomRightB {R : Type*} [CommMonoid R] (n : ℕ) (B : Matrix (Fin n) (Fin n) R)
    (C : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : Matrix (Fin n) (Fin n) R :=
  of fun i j ↦
    if i.1 = n - 1 ∧ j.1 = n - 1 then
      sbdLowerBottomProd n C (n - 1) * B i j * sbdUpperBottomProd n C (n - 1)
    else if i.1 = n - 1 then B i j * sbdLowerBottomProd n C j.1
    else if j.1 = n - 1 then B i j * sbdUpperBottomProd n C i.1
    else B i j

/-- Normalized `C` matrix obtained by setting the `(n - 1, n - 1)` entries of every factor
`L_k, U_k` (`k < n - 1`) to `1`. -/
def sbdUnitBottomRightC {R : Type*} [One R] (n : ℕ) (C : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  of fun i j ↦
    if (i.1 = n ∧ 0 < j.1 ∧ j.1 < n) ∨ (j.1 = n ∧ 0 < i.1 ∧ i.1 < n) then 1 else C i j

theorem sbdUnitBottomRightB_def {R : Type*} [CommMonoid R] (n : ℕ)
    (B : Matrix (Fin n) (Fin n) R) (C : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    sbdUnitBottomRightB n B C = of fun i j ↦
      if i.1 = n - 1 ∧ j.1 = n - 1 then
        sbdLowerBottomProd n C (n - 1) * B i j * sbdUpperBottomProd n C (n - 1)
      else if i.1 = n - 1 then B i j * sbdLowerBottomProd n C j.1
      else if j.1 = n - 1 then B i j * sbdUpperBottomProd n C i.1
      else B i j := by rfl

theorem sbdUnitBottomRightC_def {R : Type*} [One R] (n : ℕ)
    (C : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    sbdUnitBottomRightC n C = of fun i j ↦
      if (i.1 = n ∧ 0 < j.1 ∧ j.1 < n) ∨ (j.1 = n ∧ 0 < i.1 ∧ i.1 < n) then 1 else C i j := by
  rfl

@[grind =] theorem sbdUnitBottomRightB_apply {R : Type*} [CommMonoid R] (n : ℕ)
    (B : Matrix (Fin n) (Fin n) R) (C : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (i j : Fin n) :
    sbdUnitBottomRightB n B C i j =
      if i.1 = n - 1 ∧ j.1 = n - 1 then
        sbdLowerBottomProd n C (n - 1) * B i j * sbdUpperBottomProd n C (n - 1)
      else if i.1 = n - 1 then B i j * sbdLowerBottomProd n C j.1
      else if j.1 = n - 1 then B i j * sbdUpperBottomProd n C i.1
      else B i j := by rfl

@[grind =] theorem sbdUnitBottomRightC_apply {R : Type*} [One R] (n : ℕ)
    (C : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (i j : Fin (n + 1)) :
    sbdUnitBottomRightC n C i j =
      if (i.1 = n ∧ 0 < j.1 ∧ j.1 < n) ∨ (j.1 = n ∧ 0 < i.1 ∧ i.1 < n) then 1 else C i j := by
  rfl

/-- Every lower `SBD` factor of `(sbdUnitBottomRightB n B C, sbdUnitBottomRightC n C)` has
bottom-right diagonal entry `1`. -/
theorem sbdLowerFactor_sbdUnitBottomRight_last {R : Type*} [CommMonoid R] [Zero R]
    {n : ℕ} (hn : 0 < n) (B : Matrix (Fin n) (Fin n) R)
    (C : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (k : Fin (n - 1)) :
    sbdLowerFactor n (sbdUnitBottomRightB n B C) (sbdUnitBottomRightC n C) k
      ⟨n - 1, Nat.sub_one_lt_of_lt hn⟩ ⟨n - 1, Nat.sub_one_lt_of_lt hn⟩ = 1 := by
  rw [sbdLowerFactor_apply_self, dite_eq_left_of_eq_true (eq_true (by dsimp; omega)),
    sbdUnitBottomRightC_apply, ite_eq_left_of_eq_true]
  exact eq_true (Or.inl ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega⟩)

/-- Every upper `SBD` factor of `(sbdUnitBottomRightB n B C, sbdUnitBottomRightC n C)` has
bottom-right diagonal entry `1`. -/
theorem sbdUpperFactor_sbdUnitBottomRight_last {R : Type*} [CommMonoid R] [Zero R]
    {n : ℕ} (hn : 0 < n) (B : Matrix (Fin n) (Fin n) R)
    (C : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (k : Fin (n - 1)) :
    sbdUpperFactor n (sbdUnitBottomRightB n B C) (sbdUnitBottomRightC n C) k
      ⟨n - 1, Nat.sub_one_lt_of_lt hn⟩ ⟨n - 1, Nat.sub_one_lt_of_lt hn⟩ = 1 := by
  rw [sbdUpperFactor_apply_self, dite_eq_left_of_eq_true (eq_true (by dsimp; omega)),
    sbdUnitBottomRightC_apply, ite_eq_left_of_eq_true]
  exact eq_true (Or.inr ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega⟩)

private theorem list_prod_ofFn_succ' {α : Type*} [Monoid α] {m : ℕ} (f : Fin (m + 1) → α) :
    (List.ofFn f).prod = (List.ofFn (f ∘ Fin.castSucc)).prod * f (Fin.last m) := by
  rw [List.ofFn_succ', List.prod_concat]; rfl

private theorem list_reverse_prod_ofFn_succ' {α : Type*} [Monoid α] {m : ℕ} (f : Fin (m + 1) → α) :
    (List.ofFn f).reverse.prod = f (Fin.last m) * (List.ofFn (f ∘ Fin.castSucc)).reverse.prod := by
  rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.reverse_singleton,
    List.singleton_append, List.prod_cons]; rfl

private theorem sbdLower_walk_prefix {n : ℕ} {R : Type*} [CommRing R] (hn : 1 ≤ n)
    (B : Matrix (Fin n) (Fin n) R) (C : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    ∀ (m : ℕ) (hm : m ≤ n - 1),
      (List.ofFn fun k : Fin m ↦ sbdLowerFactor n B C ⟨k.1, by omega⟩).prod =
        (List.ofFn fun k : Fin m ↦
          sbdLowerFactor n (sbdUnitBottomRightB n B C) (sbdUnitBottomRightC n C)
            ⟨k.1, by omega⟩).prod *
          diagonal (fun i : Fin n ↦ if i.1 = n - 1 then sbdLowerBottomProd n C m else 1) := by
  intro m hm
  let B' := sbdUnitBottomRightB n B C
  let C' := sbdUnitBottomRightC n C
  induction m with
  | zero =>
    simp only [List.ofFn_zero, List.prod_nil, sbdLowerBottomProd_zero, ite_self, one_mul]
    ext i j; simp [_root_.Matrix.one_apply, diagonal_apply]
  | succ m ih =>
    have hm' : m ≤ n - 1 := by omega
    rw [list_prod_ofFn_succ', list_prod_ofFn_succ']
    change (List.ofFn fun k : Fin m ↦ sbdLowerFactor n B C ⟨k.1, by omega⟩).prod *
        sbdLowerFactor n B C ⟨m, hm⟩ =
      (List.ofFn fun k : Fin m ↦ sbdLowerFactor n B' C' ⟨k.1, by omega⟩).prod *
        sbdLowerFactor n B' C' ⟨m, hm⟩ *
        diagonal (fun i : Fin n ↦ if i.1 = n - 1 then sbdLowerBottomProd n C (m + 1) else 1)
    rw [ih hm', _root_.Matrix.mul_assoc]
    have hstep := mul_isLowerBidiagonal_unitBottomRight hn
      (isLowerBidiagonal_sbdLowerFactor n B C ⟨m, hm⟩) (sbdLowerBottomProd n C m)
      (sbdLowerFactor_sbdUnitBottomRight_last hn B C ⟨m, hm⟩)
      (fun hn2 ↦ by
        let r₀ : Fin (n - 1) := ⟨n - 2, by omega⟩
        have hr₀ : r₀.1 = n - 2 := rfl
        have hr1 : (⟨n - 1, by omega⟩ : Fin n) = ⟨r₀.1 + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have hr2 : (⟨n - 2, by omega⟩ : Fin n) = ⟨r₀.1, by omega⟩ := rfl
        rw [hr1, hr2, sbdLowerFactor_apply_subdiag, sbdLowerFactor_apply_subdiag,
          dite_eq_left_of_eq_true (eq_true (by dsimp; omega)),
          dite_eq_left_of_eq_true (eq_true (by dsimp; omega))]
        have hi : (⟨r₀.1 + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have hj : (⟨r₀.1 - (n - 2 - m), by omega⟩ : Fin n) = ⟨m, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hi, hj]; simp [sbdUnitBottomRightB_apply, show m ≠ n - 1 by omega])
      (fun i j h1 h2 ↦ by
        by_cases hij1 : (i : ℕ) = (j : ℕ)
        · rcases Fin.ext hij1 with rfl
          rw [sbdLowerFactor_apply_self, sbdLowerFactor_apply_self]
          split_ifs with h
          · have hi_lt : i.1 ≠ n - 1 := fun e ↦ h1 ⟨e, e⟩
            simp only [sbdUnitBottomRightC_apply]
            split_ifs with hor
            · rcases hor with ⟨h0, _⟩ | ⟨h0, _⟩ <;> omega
            · rfl
          · rfl
        · by_cases hij2 : (i : ℕ) = (j : ℕ) + 1
          · rw [sbdLowerFactor_apply_of_eq_add_one n B' C' ⟨m, hm⟩ hij2,
              sbdLowerFactor_apply_of_eq_add_one n B C ⟨m, hm⟩ hij2]
            split_ifs with h
            · have hi_ne : i.1 ≠ n - 1 := fun e ↦ h2 ⟨by omega, e, by omega⟩
              simp only [B', sbdUnitBottomRightB_apply]
              split_ifs <;> first | rfl | omega
            · rfl
          · rw [sbdLowerFactor_apply_ne n B' C' ⟨m, hm⟩ ⟨hij1, hij2⟩,
              sbdLowerFactor_apply_ne n B C ⟨m, hm⟩ ⟨hij1, hij2⟩])
    have hlast : sbdLowerFactor n B C ⟨m, hm⟩ ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ =
        C ⟨n, Nat.lt_succ_self n⟩ ⟨m + 1, by omega⟩ := by
      rw [sbdLowerFactor_apply_self, dite_eq_left_of_eq_true (eq_true (by dsimp; omega))]
      congr 1 <;> ext <;> dsimp <;> omega
    rw [hlast, ← sbdLowerBottomProd_succ n C hm] at hstep
    rw [hstep, _root_.Matrix.mul_assoc]

private theorem sbdUpper_walk_prefix {n : ℕ} {R : Type*} [CommRing R] (hn : 1 ≤ n)
    (B : Matrix (Fin n) (Fin n) R) (C : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    ∀ (m : ℕ) (hm : m ≤ n - 1),
      (List.ofFn fun k : Fin m ↦ sbdUpperFactor n B C ⟨k.1, by omega⟩).reverse.prod =
        diagonal (fun i : Fin n ↦ if i.1 = n - 1 then sbdUpperBottomProd n C m else 1) *
          (List.ofFn fun k : Fin m ↦
            sbdUpperFactor n (sbdUnitBottomRightB n B C) (sbdUnitBottomRightC n C)
              ⟨k.1, by omega⟩).reverse.prod := by
  intro m hm
  let B' := sbdUnitBottomRightB n B C
  let C' := sbdUnitBottomRightC n C
  induction m with
  | zero =>
    simp only [List.ofFn_zero, List.reverse_nil, List.prod_nil, sbdUpperBottomProd_zero,
      ite_self, mul_one]
    ext i j; simp [_root_.Matrix.one_apply, diagonal_apply]
  | succ m ih =>
    have hm' : m ≤ n - 1 := by omega
    rw [list_reverse_prod_ofFn_succ', list_reverse_prod_ofFn_succ']
    change sbdUpperFactor n B C ⟨m, hm⟩ *
        (List.ofFn fun k : Fin m ↦ sbdUpperFactor n B C ⟨k.1, by omega⟩).reverse.prod =
      diagonal (fun i : Fin n ↦ if i.1 = n - 1 then sbdUpperBottomProd n C (m + 1) else 1) *
        (sbdUpperFactor n B' C' ⟨m, hm⟩ *
          (List.ofFn fun k : Fin m ↦ sbdUpperFactor n B' C' ⟨k.1, by omega⟩).reverse.prod)
    rw [ih hm', ← _root_.Matrix.mul_assoc]
    have hstep := isUpperBidiagonal_mul_unitBottomRight hn
      (isUpperBidiagonal_sbdUpperFactor n B C ⟨m, hm⟩) (sbdUpperBottomProd n C m)
      (sbdUpperFactor_sbdUnitBottomRight_last hn B C ⟨m, hm⟩)
      (fun hn2 ↦ by
        let r₀ : Fin (n - 1) := ⟨n - 2, by omega⟩
        have hr₀ : r₀.1 = n - 2 := rfl
        have hr1 : (⟨n - 2, by omega⟩ : Fin n) = ⟨r₀.1, by omega⟩ := rfl
        have hr2 : (⟨n - 1, by omega⟩ : Fin n) = ⟨r₀.1 + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hr1, hr2, sbdUpperFactor_apply_superdiag, sbdUpperFactor_apply_superdiag,
          dite_eq_left_of_eq_true (eq_true (by dsimp; omega)),
          dite_eq_left_of_eq_true (eq_true (by dsimp; omega))]
        have hi : (⟨r₀.1 - (n - 2 - m), by omega⟩ : Fin n) = ⟨m, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have hj : (⟨r₀.1 + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hi, hj]; simp [sbdUnitBottomRightB_apply, show m ≠ n - 1 by omega])
      (fun i j h1 h2 ↦ by
        by_cases hij1 : (j : ℕ) = (i : ℕ)
        · rcases Fin.ext hij1.symm with rfl
          rw [sbdUpperFactor_apply_self, sbdUpperFactor_apply_self]
          split_ifs with h
          · have hi_lt : i.1 ≠ n - 1 := fun e ↦ h1 ⟨e, e⟩
            simp only [sbdUnitBottomRightC_apply]
            split_ifs with hor
            · rcases hor with ⟨h0, _⟩ | ⟨h0, _⟩ <;> omega
            · rfl
          · rfl
        · by_cases hij2 : (j : ℕ) = (i : ℕ) + 1
          · rw [sbdUpperFactor_apply_of_eq_add_one n B' C' ⟨m, hm⟩ hij2,
              sbdUpperFactor_apply_of_eq_add_one n B C ⟨m, hm⟩ hij2]
            split_ifs with h
            · have hj_ne : j.1 ≠ n - 1 := fun e ↦ h2 ⟨by omega, by omega, e⟩
              simp only [B', sbdUnitBottomRightB_apply]
              split_ifs <;> first | rfl | omega
            · rfl
          · rw [sbdUpperFactor_apply_ne n B' C' ⟨m, hm⟩ ⟨hij1, hij2⟩,
              sbdUpperFactor_apply_ne n B C ⟨m, hm⟩ ⟨hij1, hij2⟩])
    have hlast : sbdUpperFactor n B C ⟨m, hm⟩ ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ =
        C ⟨m + 1, by omega⟩ ⟨n, Nat.lt_succ_self n⟩ := by
      rw [sbdUpperFactor_apply_self, dite_eq_left_of_eq_true (eq_true (by dsimp; omega))]
      congr 1 <;> ext <;> dsimp <;> omega
    rw [hlast, ← sbdUpperBottomProd_succ n C hm] at hstep
    rw [hstep, _root_.Matrix.mul_assoc]

/-- The normalized matrices `(sbdUnitBottomRightB n B C, sbdUnitBottomRightC n C)` realize the
same `SBD` product as `(B, C)`. -/
theorem sbdProduct_sbdUnitBottomRight {n : ℕ} {R : Type*} [CommRing R]
    (B : Matrix (Fin n) (Fin n) R) (C : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    sbdProduct n (sbdUnitBottomRightB n B C) (sbdUnitBottomRightC n C) = sbdProduct n B C := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [sbdProduct_def, sbdProduct_def]
    have hL := sbdLower_walk_prefix hn B C (n - 1) le_rfl
    have hU := sbdUpper_walk_prefix hn B C (n - 1) le_rfl
    have hD : diagonal (fun i : Fin n ↦ if i.1 = n - 1 then sbdLowerBottomProd n C (n - 1) else 1) *
        sbdDiagFactor n B *
        diagonal (fun i : Fin n ↦ if i.1 = n - 1 then sbdUpperBottomProd n C (n - 1) else 1) =
        sbdDiagFactor n (sbdUnitBottomRightB n B C) := by
      rw [sbdDiagFactor_def, sbdDiagFactor_def, diagonal_mul_diagonal, diagonal_mul_diagonal]
      congr 1; ext i; by_cases hi : i.1 = n - 1 <;> simp [hi, sbdUnitBottomRightB_apply]
    rw [hL, hU, ← hD]; simp only [_root_.Matrix.mul_assoc]

theorem sbdLowerBottomProd_nonneg {n : ℕ} {R : Type*} [CommRing R] [PartialOrder R]
    [IsOrderedRing R] (C : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (hC : ∀ i j : Fin (n + 1),
      ((j : ℕ) < i ∧ (i : ℕ) - j < n) ∨ ((i : ℕ) < j ∧ (j : ℕ) - i < n) → 0 ≤ C i j) (k : ℕ) :
    0 ≤ sbdLowerBottomProd n C k :=
  Finset.prod_nonneg fun j _ ↦ by
    split_ifs <;> [exact hC _ _ (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩); exact zero_le_one]

theorem sbdUpperBottomProd_nonneg {n : ℕ} {R : Type*} [CommRing R] [PartialOrder R]
    [IsOrderedRing R] (C : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (hC : ∀ i j : Fin (n + 1),
      ((j : ℕ) < i ∧ (i : ℕ) - j < n) ∨ ((i : ℕ) < j ∧ (j : ℕ) - i < n) → 0 ≤ C i j) (k : ℕ) :
    0 ≤ sbdUpperBottomProd n C k :=
  Finset.prod_nonneg fun j _ ↦ by
    split_ifs <;> [exact hC _ _ (Or.inr ⟨by dsimp; omega, by dsimp; omega⟩); exact zero_le_one]

theorem sbdUnitBottomRightB_nonneg {n : ℕ} {R : Type*} [CommRing R] [PartialOrder R]
    [IsOrderedRing R] {B : Matrix (Fin n) (Fin n) R} {C : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    (hB : ∀ i j, 0 ≤ B i j)
    (hC : ∀ i j : Fin (n + 1),
      ((j : ℕ) < i ∧ (i : ℕ) - j < n) ∨ ((i : ℕ) < j ∧ (j : ℕ) - i < n) → 0 ≤ C i j)
    (i j : Fin n) : 0 ≤ sbdUnitBottomRightB n B C i j := by
  rw [sbdUnitBottomRightB_apply]
  split_ifs
  · exact mul_nonneg (mul_nonneg (sbdLowerBottomProd_nonneg C hC _) (hB i j))
      (sbdUpperBottomProd_nonneg C hC _)
  · exact mul_nonneg (hB i j) (sbdLowerBottomProd_nonneg C hC _)
  · exact mul_nonneg (hB i j) (sbdUpperBottomProd_nonneg C hC _)
  · exact hB i j

theorem sbdUnitBottomRightC_nonneg {n : ℕ} {R : Type*} [CommRing R] [PartialOrder R]
    [IsOrderedRing R] {C : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    (hC : ∀ i j : Fin (n + 1),
      ((j : ℕ) < i ∧ (i : ℕ) - j < n) ∨ ((i : ℕ) < j ∧ (j : ℕ) - i < n) → 0 ≤ C i j)
    {i j : Fin (n + 1)}
    (hij : ((j : ℕ) < i ∧ (i : ℕ) - j < n) ∨ ((i : ℕ) < j ∧ (j : ℕ) - i < n)) :
    0 ≤ sbdUnitBottomRightC n C i j := by
  rw [sbdUnitBottomRightC_apply]; split_ifs <;> [exact zero_le_one; exact hC i j hij]

/-- **Singularity-free bidiagonal decomposition bottom-right unit normalization**: over any
commutative ring `R`, any `[B, C] = SBD(A)` can be transformed to `[B', C']` with the same
`SBD` product and all bottom-right factor entries `(L_k)_{n-1,n-1} = (U_k)_{n-1,n-1} = 1`,
preserving nonnegativity of all active entries under any compatible strict ring order. -/
theorem sbd_unitBottomRight {n : ℕ} {R : Type*} [CommRing R]
    (B : Matrix (Fin n) (Fin n) R) (C : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    ∃ (B' : Matrix (Fin n) (Fin n) R) (C' : Matrix (Fin (n + 1)) (Fin (n + 1)) R),
      sbdProduct n B' C' = sbdProduct n B C ∧
      (∀ (hn : 0 < n) (k : Fin (n - 1)),
        sbdLowerFactor n B' C' k ⟨n - 1, Nat.sub_one_lt_of_lt hn⟩
          ⟨n - 1, Nat.sub_one_lt_of_lt hn⟩ = 1 ∧
        sbdUpperFactor n B' C' k ⟨n - 1, Nat.sub_one_lt_of_lt hn⟩
          ⟨n - 1, Nat.sub_one_lt_of_lt hn⟩ = 1) ∧
      (∀ [LinearOrder R] [IsStrictOrderedRing R],
        (∀ i j, 0 ≤ B i j) →
        (∀ i j : Fin (n + 1),
          ((j : ℕ) < i ∧ (i : ℕ) - j < n) ∨ ((i : ℕ) < j ∧ (j : ℕ) - i < n) → 0 ≤ C i j) →
        (∀ i j, 0 ≤ B' i j) ∧
        (∀ i j : Fin (n + 1),
          ((j : ℕ) < i ∧ (i : ℕ) - j < n) ∨ ((i : ℕ) < j ∧ (j : ℕ) - i < n) → 0 ≤ C' i j)) :=
  ⟨sbdUnitBottomRightB n B C, sbdUnitBottomRightC n C, sbdProduct_sbdUnitBottomRight B C,
    fun hn k ↦ ⟨sbdLowerFactor_sbdUnitBottomRight_last hn B C k,
      sbdUpperFactor_sbdUnitBottomRight_last hn B C k⟩,
    fun hB hC ↦ ⟨sbdUnitBottomRightB_nonneg hB hC, fun _ _ hij ↦
      sbdUnitBottomRightC_nonneg hC hij⟩⟩

/-- Ordered-ring specialization of `PaperLib.Matrix.sbd_unitBottomRight`. -/
theorem sbd_unitBottomRight_nonneg {n : ℕ} {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (B : Matrix (Fin n) (Fin n) R)
    (C : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (hB : ∀ i j, 0 ≤ B i j)
    (hC : ∀ i j : Fin (n + 1),
      ((j : ℕ) < i ∧ (i : ℕ) - j < n) ∨ ((i : ℕ) < j ∧ (j : ℕ) - i < n) → 0 ≤ C i j) :
    ∃ (B' : Matrix (Fin n) (Fin n) R) (C' : Matrix (Fin (n + 1)) (Fin (n + 1)) R),
      sbdProduct n B' C' = sbdProduct n B C ∧
      (∀ (hn : 0 < n) (k : Fin (n - 1)),
        sbdLowerFactor n B' C' k ⟨n - 1, Nat.sub_one_lt_of_lt hn⟩
          ⟨n - 1, Nat.sub_one_lt_of_lt hn⟩ = 1 ∧
        sbdUpperFactor n B' C' k ⟨n - 1, Nat.sub_one_lt_of_lt hn⟩
          ⟨n - 1, Nat.sub_one_lt_of_lt hn⟩ = 1) ∧
      (∀ i j, 0 ≤ B' i j) ∧
      (∀ i j : Fin (n + 1),
        ((j : ℕ) < i ∧ (i : ℕ) - j < n) ∨ ((i : ℕ) < j ∧ (j : ℕ) - i < n) → 0 ≤ C' i j) := by
  obtain ⟨B', C', hprod, hunit, hnn⟩ := sbd_unitBottomRight B C
  exact ⟨B', C', hprod, hunit, hnn hB hC⟩

end UnitBottomRight

/-! ### 4. Concrete `Fin 3` witnesses -/

section Witnesses

/-- Positive and negative total nonnegativity witnesses for `3 × 3` lower bidiagonal matrices. -/
theorem exists_isTotallyNonneg_lowerBidiag_finThree :
    (∃ L : Matrix (Fin 3) (Fin 3) ℝ, L.IsLowerBidiagonal ∧ L 2 1 ≠ 0 ∧ L.IsTotallyNonneg) ∧
      (∃ L : Matrix (Fin 3) (Fin 3) ℝ, L.IsLowerBidiagonal ∧ ¬ L.IsTotallyNonneg) := by
  refine ⟨⟨lowerBidiag ![2, 3, 5] ![1, 4], isLowerBidiagonal_lowerBidiag _ _,
    by rw [lowerBidiag_def]; norm_num,
    IsLowerBidiagonal.isTotallyNonneg (isLowerBidiagonal_lowerBidiag _ _) fun i j ↦ by
      rw [lowerBidiag_def]; fin_cases i <;> fin_cases j <;> norm_num⟩,
    ⟨lowerBidiag ![2, 3, 5] ![-1, 4], isLowerBidiagonal_lowerBidiag _ _, fun hTN ↦ by
      have hneg : (0 : ℝ) ≤ lowerBidiag ![2, 3, 5] ![-1, 4] (1 : Fin 3) (0 : Fin 3) :=
        hTN.nonneg 1 0
      rw [lowerBidiag_def] at hneg; norm_num at hneg⟩⟩

/-- Nontrivial `Fin 3` witness of `SBD` and its bottom-right unit normalization. -/
theorem exists_isSBD_unitBottomRight_finThree :
    ∃ (B B' : Matrix (Fin 3) (Fin 3) ℝ) (C C' : Matrix (Fin 4) (Fin 4) ℝ),
      (sbdProduct 3 B C).IsTotallyNonneg ∧
      sbdLowerFactor 3 B C 0 2 2 ≠ 1 ∧
      sbdProduct 3 B' C' = sbdProduct 3 B C ∧
      (∀ k : Fin 2, sbdLowerFactor 3 B' C' k 2 2 = 1 ∧ sbdUpperFactor 3 B' C' k 2 2 = 1) ∧
      (sbdProduct 3 B' C').IsTotallyNonneg := by
  let B : Matrix (Fin 3) (Fin 3) ℝ := of fun i j ↦ (i.1 : ℝ) + (j.1 : ℝ) + 1
  let C : Matrix (Fin 4) (Fin 4) ℝ := of fun i j ↦ (i.1 : ℝ) + 2 * (j.1 : ℝ) + 2
  have hB : ∀ i j, 0 ≤ B i j := fun i j ↦ by dsimp [B]; positivity
  have hC : ∀ i j : Fin 4,
      ((j : ℕ) < i ∧ (i : ℕ) - j < 3) ∨ ((i : ℕ) < j ∧ (j : ℕ) - i < 3) → 0 ≤ C i j :=
    fun i j _ ↦ by dsimp [C]; positivity
  obtain ⟨B', C', hprod, hunit, hB', hC'⟩ := sbd_unitBottomRight_nonneg B C hB hC
  refine ⟨B, B', C, C', isTotallyNonneg_sbdProduct hB hC, ?_, hprod,
    fun k ↦ hunit (by decide) k, isTotallyNonneg_sbdProduct hB' hC'⟩
  have hval : sbdLowerFactor 3 B C 0 2 2 = C 3 1 := by
    rw [sbdLowerFactor_apply_self]; simp
  rw [hval]; norm_num [C]

end Witnesses

end PaperLib.Matrix
