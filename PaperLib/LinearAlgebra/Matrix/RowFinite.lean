module

public import PaperLib.Combinatorics.Riordan.Basic
public import PaperLib.LinearAlgebra.ColFiniteMatrix.LowerToeplitz
public import PaperLib.LinearAlgebra.ColFiniteMatrix.Ring
public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.LinearAlgebra.Matrix.Block

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-!
# Row-Finite Infinite Matrices, Lower-Triangular Inverses, and Row-Generating Polynomials

Algebraic API for infinite (`ℕ × ℕ`) row-finite and column-finite matrices over arbitrary
semirings and rings, built on `Matrix.IsRowFinite` and `Matrix.IsColFinite` from
`PaperLib.LinearAlgebra.ColFiniteMatrix.Ring` and compatible with `Matrix.ltMul` and
`Matrix.ltMulVec` from `PaperLib.Combinatorics.Riordan.Basic`.

All results are proved under standard Lean axioms.

## Main declarations

* Support-finiteness utilities: `Matrix.isRowFinite_iff_exists_bound`,
  `Matrix.IsRowFinite.exists_bound`, `Matrix.isColFinite_iff_exists_bound`,
  `Matrix.IsColFinite.exists_bound`, `Matrix.isRowFinite_transpose_iff`,
  `Matrix.isColFinite_transpose_iff`, `Matrix.IsLowerTriangular.isRowFinite`.
* Lower-Hessenberg matrices and superdiagonal shift: `Matrix.IsLowerHessenbergInf`,
  `Matrix.IsUnitLowerHessenbergInf`, `Matrix.shiftUp`.
* Infinite matrix multiplication, powers, and matrix-vector action: `Matrix.finMul`,
  `Matrix.finPow`, `Matrix.finMulVec`, including associativity across all three finiteness
  regimes and binomial expansion of `(a • 1 + b • P).finPow n`.
* Lower-triangular matrix inverse: `Matrix.ltInv`, with two-sided invertibility, uniqueness,
  and conjugation of `Matrix.shiftUp`.
* Structured infinite matrices: `Matrix.hankelInf`, `Matrix.weightedBinomial`, and
  `Matrix.finMul` identities for `Matrix.lowerToeplitzInf` (imported from
  `PaperLib.LinearAlgebra.ColFiniteMatrix.LowerToeplitz`).
* Row-generating polynomials and Hasse derivatives: `Matrix.rowFinitePoly`,
  `Matrix.binomRowGenMatrix`, `Matrix.binomRowGenMatrix_eq_hasseDeriv`.
-/

public section

open scoped Polynomial

universe u v w

namespace Matrix

private theorem isLT_zero {R : Type u} [Zero R] {A : Matrix ℕ ℕ R}
    (hA : A.IsLowerTriangular) {i j : ℕ} (h : i < j) : A i j = 0 :=
  hA (OrderDual.toDual_lt_toDual.mpr h)

/-! ### Row-finite and column-finite utilities -/

section Finiteness

variable {I : Type u} {R : Type v} {S : Type w}

/-- A `ℕ × ℕ` matrix is row-finite if and only if each row vanishes past some column index. -/
theorem isRowFinite_iff_exists_bound [Zero R] {A : Matrix ℕ ℕ R} :
    A.IsRowFinite ↔ ∀ i : ℕ, ∃ N : ℕ, ∀ j ≥ N, A i j = 0 := by
  simp only [isRowFinite_iff]
  refine ⟨fun hA i ↦ ?_, fun h i ↦ ?_⟩
  · obtain ⟨N, hN⟩ := (hA i).bddAbove
    exact ⟨N + 1, fun j hj ↦ by_contra fun hne ↦ by have := hN hne; omega⟩
  · obtain ⟨N, hN⟩ := h i
    exact (Set.finite_lt_nat N).subset fun j hj ↦ by_contra fun hge ↦
      hj (hN j (Nat.le_of_not_lt hge))

/-- Each row of a row-finite `ℕ × ℕ` matrix vanishes past some column index. -/
theorem IsRowFinite.exists_bound [Zero R] {A : Matrix ℕ ℕ R} (hA : A.IsRowFinite) (i : ℕ) :
    ∃ N : ℕ, ∀ j ≥ N, A i j = 0 :=
  isRowFinite_iff_exists_bound.mp hA i

/-- A `ℕ × ℕ` matrix is column-finite if and only if each column vanishes past some row index. -/
theorem isColFinite_iff_exists_bound [Zero R] {A : Matrix ℕ ℕ R} :
    A.IsColFinite ↔ ∀ j : ℕ, ∃ N : ℕ, ∀ i ≥ N, A i j = 0 := by
  simp only [isColFinite_iff]
  refine ⟨fun hA j ↦ ?_, fun h j ↦ ?_⟩
  · obtain ⟨N, hN⟩ := (hA j).bddAbove
    exact ⟨N + 1, fun i hi ↦ by_contra fun hne ↦ by have := hN hne; omega⟩
  · obtain ⟨N, hN⟩ := h j
    exact (Set.finite_lt_nat N).subset fun i hi ↦ by_contra fun hge ↦
      hi (hN i (Nat.le_of_not_lt hge))

/-- Each column of a column-finite `ℕ × ℕ` matrix vanishes past some row index. -/
theorem IsColFinite.exists_bound [Zero R] {A : Matrix ℕ ℕ R} (hA : A.IsColFinite) (j : ℕ) :
    ∃ N : ℕ, ∀ i ≥ N, A i j = 0 :=
  isColFinite_iff_exists_bound.mp hA j

/-- The transpose of a matrix is row-finite if and only if the original matrix is column-finite. -/
theorem isRowFinite_transpose_iff [Zero R] {A : Matrix I I R} :
    Aᵀ.IsRowFinite ↔ A.IsColFinite := by
  simp only [isRowFinite_iff, isColFinite_iff, transpose_apply]

/-- The transpose of a matrix is column-finite if and only if the original matrix is row-finite. -/
theorem isColFinite_transpose_iff [Zero R] {A : Matrix I I R} :
    Aᵀ.IsColFinite ↔ A.IsRowFinite := by
  simp only [isColFinite_iff, isRowFinite_iff, transpose_apply]

/-- Every lower-triangular `ℕ × ℕ` matrix is row-finite. -/
theorem IsLowerTriangular.isRowFinite [Zero R] {A : Matrix ℕ ℕ R}
    (hA : A.IsLowerTriangular) : A.IsRowFinite :=
  isRowFinite_iff_exists_bound.mpr fun i ↦ ⟨i + 1, fun j hj ↦ isLT_zero hA (by omega)⟩

/-- Every diagonal matrix is row-finite. -/
theorem isRowFinite_diagonal [DecidableEq I] [Zero R] (d : I → R) :
    (Matrix.diagonal d).IsRowFinite := by
  rw [isRowFinite_iff]
  intro i
  exact (Set.finite_singleton i).subset fun j hj ↦ by_contra fun hne ↦
    hj (diagonal_apply_ne d (Ne.symm hne))

/-- Every diagonal matrix is column-finite. -/
theorem isColFinite_diagonal [DecidableEq I] [Zero R] (d : I → R) :
    (Matrix.diagonal d).IsColFinite := by
  rw [isColFinite_iff]
  intro j
  exact (Set.finite_singleton j).subset fun i hi ↦ by_contra fun hne ↦
    hi (diagonal_apply_ne d hne)

/-- The identity matrix is row-finite. -/
theorem isRowFinite_one [DecidableEq I] [Zero R] [One R] :
    (1 : Matrix I I R).IsRowFinite := by
  rw [← diagonal_one]
  exact isRowFinite_diagonal _

/-- The identity matrix is column-finite. -/
theorem isColFinite_one [DecidableEq I] [Zero R] [One R] :
    (1 : Matrix I I R).IsColFinite := by
  rw [← diagonal_one]
  exact isColFinite_diagonal _

/-- Scalar multiplication preserves row-finiteness. -/
theorem IsRowFinite.smul [Zero R] [SMulZeroClass S R] {A : Matrix I I R}
    (hA : A.IsRowFinite) (c : S) : (c • A).IsRowFinite := by
  rw [isRowFinite_iff] at hA ⊢
  exact fun i ↦ (hA i).subset fun j hj h0 ↦ hj (by simp [h0])

/-- Scalar multiplication preserves column-finiteness. -/
theorem IsColFinite.smul [Zero R] [SMulZeroClass S R] {A : Matrix I I R}
    (hA : A.IsColFinite) (c : S) : (c • A).IsColFinite := by
  rw [isColFinite_iff] at hA ⊢
  exact fun j ↦ (hA j).subset fun i hi h0 ↦ hi (by simp [h0])

/-- Entrywise application of a zero-preserving map preserves row-finiteness. -/
theorem IsRowFinite.map [Zero R] [Zero S] {A : Matrix I I R}
    (hA : A.IsRowFinite) {f : R → S} (hf : f 0 = 0) : (A.map f).IsRowFinite := by
  rw [isRowFinite_iff] at hA ⊢
  exact fun i ↦ (hA i).subset fun j hj h0 ↦ hj (by simp [h0, hf])

/-- Entrywise application of a zero-preserving map preserves column-finiteness. -/
theorem IsColFinite.map [Zero R] [Zero S] {A : Matrix I I R}
    (hA : A.IsColFinite) {f : R → S} (hf : f 0 = 0) : (A.map f).IsColFinite := by
  rw [isColFinite_iff] at hA ⊢
  exact fun j ↦ (hA j).subset fun i hi h0 ↦ hi (by simp [h0, hf])

private theorem isRowFinite_add' [AddZeroClass R] {A B : Matrix I I R}
    (hA : A.IsRowFinite) (hB : B.IsRowFinite) : (A + B).IsRowFinite := by
  rw [isRowFinite_iff] at hA hB ⊢
  intro i
  refine ((hA i).union (hB i)).subset fun j hj ↦ ?_
  by_contra hnot
  have h1 : A i j = 0 := by_contra fun h ↦ hnot (Or.inl h)
  have h2 : B i j = 0 := by_contra fun h ↦ hnot (Or.inr h)
  exact hj (by simp [h1, h2])

private theorem isColFinite_add' [AddZeroClass R] {A B : Matrix I I R}
    (hA : A.IsColFinite) (hB : B.IsColFinite) : (A + B).IsColFinite := by
  rw [← isRowFinite_transpose_iff, transpose_add]
  exact isRowFinite_add' (isRowFinite_transpose_iff.mpr hA) (isRowFinite_transpose_iff.mpr hB)

end Finiteness

/-! ### Lower-Hessenberg matrices and superdiagonal shift -/

section Hessenberg

variable {R : Type u}

/-- An infinite `ℕ × ℕ` matrix is lower-Hessenberg if all entries strictly above the first
superdiagonal vanish. -/
def IsLowerHessenbergInf [Zero R] (A : Matrix ℕ ℕ R) : Prop :=
  ∀ i j : ℕ, i + 1 < j → A i j = 0

/-- Definitional characterization of `Matrix.IsLowerHessenbergInf`. -/
theorem isLowerHessenbergInf_def [Zero R] (A : Matrix ℕ ℕ R) :
    A.IsLowerHessenbergInf = ∀ i j : ℕ, i + 1 < j → A i j = 0 := by rfl

/-- Characterization of `Matrix.IsLowerHessenbergInf` as an equivalence. -/
@[simp]
theorem isLowerHessenbergInf_iff [Zero R] {A : Matrix ℕ ℕ R} :
    A.IsLowerHessenbergInf ↔ ∀ i j : ℕ, i + 1 < j → A i j = 0 := Iff.rfl

/-- Every infinite lower-Hessenberg matrix is row-finite. -/
theorem IsLowerHessenbergInf.isRowFinite [Zero R] {A : Matrix ℕ ℕ R}
    (hA : A.IsLowerHessenbergInf) : A.IsRowFinite :=
  isRowFinite_iff_exists_bound.mpr fun i ↦ ⟨i + 2, fun j hj ↦ hA i j (by omega)⟩

/-- Every lower-triangular `ℕ × ℕ` matrix is lower-Hessenberg. -/
theorem IsLowerTriangular.isLowerHessenbergInf [Zero R] {A : Matrix ℕ ℕ R}
    (hA : A.IsLowerTriangular) : A.IsLowerHessenbergInf :=
  fun _ _ hij ↦ isLT_zero hA (by omega)

/-- An infinite `ℕ × ℕ` matrix is unit lower-Hessenberg if it is lower-Hessenberg and every
entry on the first superdiagonal equals `1`. -/
def IsUnitLowerHessenbergInf [Zero R] [One R] (A : Matrix ℕ ℕ R) : Prop :=
  A.IsLowerHessenbergInf ∧ ∀ i : ℕ, A i (i + 1) = 1

/-- Definitional characterization of `Matrix.IsUnitLowerHessenbergInf`. -/
theorem isUnitLowerHessenbergInf_def [Zero R] [One R] (A : Matrix ℕ ℕ R) :
    A.IsUnitLowerHessenbergInf = (A.IsLowerHessenbergInf ∧ ∀ i : ℕ, A i (i + 1) = 1) := by rfl

/-- Characterization of `Matrix.IsUnitLowerHessenbergInf` as an equivalence. -/
@[simp]
theorem isUnitLowerHessenbergInf_iff [Zero R] [One R] {A : Matrix ℕ ℕ R} :
    A.IsUnitLowerHessenbergInf ↔ A.IsLowerHessenbergInf ∧ ∀ i : ℕ, A i (i + 1) = 1 := Iff.rfl

/-- Every unit lower-Hessenberg matrix is row-finite. -/
theorem IsUnitLowerHessenbergInf.isRowFinite [Zero R] [One R] {A : Matrix ℕ ℕ R}
    (hA : A.IsUnitLowerHessenbergInf) : A.IsRowFinite :=
  hA.1.isRowFinite

/-- The superdiagonal shift matrix $\Delta$ with $\Delta_{i, j} = \delta_{i + 1, j}$. -/
def shiftUp [Zero R] [One R] : Matrix ℕ ℕ R :=
  Matrix.of fun i j ↦ if i + 1 = j then 1 else 0

/-- Definitional equation for `Matrix.shiftUp`. -/
theorem shiftUp_def [Zero R] [One R] :
    (shiftUp : Matrix ℕ ℕ R) = Matrix.of fun i j ↦ if i + 1 = j then 1 else 0 := by rfl

/-- Entrywise evaluation of `Matrix.shiftUp`. -/
@[simp]
theorem shiftUp_apply [Zero R] [One R] (i j : ℕ) :
    (shiftUp : Matrix ℕ ℕ R) i j = if i + 1 = j then 1 else 0 := by rfl

/-- The superdiagonal shift matrix is row-finite. -/
theorem isRowFinite_shiftUp [Zero R] [One R] : (shiftUp : Matrix ℕ ℕ R).IsRowFinite :=
  isRowFinite_iff_exists_bound.mpr fun i ↦ ⟨i + 2, fun j hj ↦ by simp; omega⟩

/-- The superdiagonal shift matrix is column-finite. -/
theorem isColFinite_shiftUp [Zero R] [One R] : (shiftUp : Matrix ℕ ℕ R).IsColFinite :=
  isColFinite_iff_exists_bound.mpr fun j ↦ ⟨j, fun i hi ↦ by simp; omega⟩

/-- The superdiagonal shift matrix is lower-Hessenberg. -/
theorem isLowerHessenbergInf_shiftUp [Zero R] [One R] :
    (shiftUp : Matrix ℕ ℕ R).IsLowerHessenbergInf :=
  fun i j hij ↦ by simp; omega

/-- The superdiagonal shift matrix is unit lower-Hessenberg. -/
theorem isUnitLowerHessenbergInf_shiftUp [Zero R] [One R] :
    (shiftUp : Matrix ℕ ℕ R).IsUnitLowerHessenbergInf :=
  ⟨isLowerHessenbergInf_shiftUp, fun i ↦ by simp⟩

end Hessenberg

/-! ### Finsum multiplication, powers, and matrix-vector action -/

section FinMul

variable {R : Type u} {S : Type v}

/-- Infinite matrix product $(A B)_{i, k} = \sum^{\mathrm{fin}}_j A_{i, j} B_{j, k}$ defined
via `finsum`. -/
noncomputable def finMul [NonUnitalNonAssocSemiring R] (A B : Matrix ℕ ℕ R) : Matrix ℕ ℕ R :=
  Matrix.of fun i k ↦ ∑ᶠ j : ℕ, A i j * B j k

/-- Definitional equation for `Matrix.finMul`. -/
theorem finMul_def [NonUnitalNonAssocSemiring R] (A B : Matrix ℕ ℕ R) :
    A.finMul B = Matrix.of fun i k ↦ ∑ᶠ j : ℕ, A i j * B j k := by rfl

/-- Entrywise evaluation of `Matrix.finMul`. -/
@[simp]
theorem finMul_apply [NonUnitalNonAssocSemiring R] (A B : Matrix ℕ ℕ R) (i k : ℕ) :
    (A.finMul B) i k = ∑ᶠ j : ℕ, A i j * B j k := by rfl

private theorem support_mul_finite_of_row_or_col [NonUnitalNonAssocSemiring R]
    {A B : Matrix ℕ ℕ R} (hAB : A.IsRowFinite ∨ B.IsColFinite) (i k : ℕ) :
    (Function.support fun j : ℕ ↦ A i j * B j k).Finite := by
  rcases hAB with hA | hB
  · exact (hA i).subset fun j hj h0 ↦ hj (by simp [h0])
  · exact (hB k).subset fun j hj h0 ↦ hj (by simp [h0])

/-- When row `i` of `A` vanishes from `N` onward, `(A.finMul B) i k` is a finite sum over
`Finset.range N`. -/
theorem finMul_eq_sum_range_of_rowFinite [NonUnitalNonAssocSemiring R]
    {A B : Matrix ℕ ℕ R} {i k N : ℕ} (hN : ∀ j ≥ N, A i j = 0) :
    (A.finMul B) i k = ∑ j ∈ Finset.range N, A i j * B j k := by
  rw [finMul_apply]
  refine finsum_eq_sum_of_support_subset _ fun j hj ↦ ?_
  rw [Finset.coe_range, Set.mem_Iio]
  exact by_contra fun hge ↦ hj (by simp [hN j (Nat.le_of_not_lt hge)])

/-- When column `k` of `B` vanishes from `N` onward, `(A.finMul B) i k` is a finite sum over
`Finset.range N`. -/
theorem finMul_eq_sum_range_of_colFinite [NonUnitalNonAssocSemiring R]
    {A B : Matrix ℕ ℕ R} {i k N : ℕ} (hN : ∀ j ≥ N, B j k = 0) :
    (A.finMul B) i k = ∑ j ∈ Finset.range N, A i j * B j k := by
  rw [finMul_apply]
  refine finsum_eq_sum_of_support_subset _ fun j hj ↦ ?_
  rw [Finset.coe_range, Set.mem_Iio]
  exact by_contra fun hge ↦ hj (by simp [hN j (Nat.le_of_not_lt hge)])

/-- For a lower-triangular left factor, `Matrix.finMul` coincides with `Matrix.ltMul`. -/
theorem finMul_eq_ltMul_of_isLowerTriangular [NonUnitalNonAssocSemiring R]
    {A B : Matrix ℕ ℕ R} (hA : A.IsLowerTriangular) :
    A.finMul B = A.ltMul B := by
  ext i k
  rw [ltMul_apply]
  exact finMul_eq_sum_range_of_rowFinite (fun j hj ↦ isLT_zero hA (by omega))

/-- The product of two row-finite matrices is row-finite. -/
theorem IsRowFinite.finMul [NonUnitalNonAssocSemiring R] {A B : Matrix ℕ ℕ R}
    (hA : A.IsRowFinite) (hB : B.IsRowFinite) : (A.finMul B).IsRowFinite := by
  rw [isRowFinite_iff] at hA hB ⊢
  intro i
  refine ((hA i).biUnion fun j _ ↦ hB j).subset fun k hk ↦ ?_
  change (A.finMul B) i k ≠ 0 at hk
  rw [finMul_apply] at hk
  by_contra hnot
  apply hk
  refine finsum_eq_zero_of_forall_eq_zero fun j ↦ ?_
  by_cases hA0 : A i j = 0
  · simp [hA0]
  · have hB0 : B j k = 0 := by_contra fun hBne ↦ hnot (Set.mem_biUnion hA0 hBne)
    simp [hB0]

/-- The product of two column-finite matrices is column-finite. -/
theorem IsColFinite.finMul [NonUnitalNonAssocSemiring R] {A B : Matrix ℕ ℕ R}
    (hA : A.IsColFinite) (hB : B.IsColFinite) : (A.finMul B).IsColFinite := by
  rw [isColFinite_iff] at hA hB ⊢
  intro k
  refine ((hB k).biUnion fun j _ ↦ hA j).subset fun i hi ↦ ?_
  change (A.finMul B) i k ≠ 0 at hi
  rw [finMul_apply] at hi
  by_contra hnot
  apply hi
  refine finsum_eq_zero_of_forall_eq_zero fun j ↦ ?_
  by_cases hB0 : B j k = 0
  · simp [hB0]
  · have hA0 : A i j = 0 := by_contra fun hAne ↦ hnot (Set.mem_biUnion hB0 hAne)
    simp [hA0]

/-- The product of two lower-triangular matrices is lower-triangular. -/
theorem IsLowerTriangular.finMul [NonUnitalNonAssocSemiring R] {A B : Matrix ℕ ℕ R}
    (hA : A.IsLowerTriangular) (hB : B.IsLowerTriangular) :
    (A.finMul B).IsLowerTriangular := by
  rw [finMul_eq_ltMul_of_isLowerTriangular hA]
  exact hB.ltMul

/-- Left identity law for `Matrix.finMul`. -/
@[simp]
theorem one_finMul [NonAssocSemiring R] (A : Matrix ℕ ℕ R) :
    (1 : Matrix ℕ ℕ R).finMul A = A := by
  ext i k
  rw [finMul_eq_sum_range_of_rowFinite (N := i + 1) (fun j hj ↦ one_apply_ne (by omega)),
    Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [one_apply_ne hji.symm]
  · intro hi; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self i)) hi

/-- Right identity law for `Matrix.finMul`. -/
@[simp]
theorem finMul_one [NonAssocSemiring R] (A : Matrix ℕ ℕ R) :
    A.finMul 1 = A := by
  ext i k
  rw [finMul_eq_sum_range_of_colFinite (N := k + 1) (fun j hj ↦ one_apply_ne (by omega)),
    Finset.sum_eq_single k]
  · simp
  · intro j _ hjk; simp [one_apply_ne hjk]
  · intro hk; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hk

/-- Left zero law for `Matrix.finMul`. -/
@[simp]
theorem zero_finMul [NonUnitalNonAssocSemiring R] (A : Matrix ℕ ℕ R) :
    (0 : Matrix ℕ ℕ R).finMul A = 0 := by
  ext i k; simp [finMul_apply]

/-- Right zero law for `Matrix.finMul`. -/
@[simp]
theorem finMul_zero [NonUnitalNonAssocSemiring R] (A : Matrix ℕ ℕ R) :
    A.finMul 0 = 0 := by
  ext i k; simp [finMul_apply]

/-- Right distributivity of `Matrix.finMul` over addition under finiteness hypotheses. -/
theorem finMul_add [NonUnitalNonAssocSemiring R] {A B C : Matrix ℕ ℕ R}
    (hAB : A.IsRowFinite ∨ B.IsColFinite) (hAC : A.IsRowFinite ∨ C.IsColFinite) :
    A.finMul (B + C) = A.finMul B + A.finMul C := by
  ext i k
  simp only [finMul_apply, Matrix.add_apply, mul_add]
  exact finsum_add_distrib
    (support_mul_finite_of_row_or_col hAB i k)
    (support_mul_finite_of_row_or_col hAC i k)

/-- Left distributivity of `Matrix.finMul` over addition under finiteness hypotheses. -/
theorem add_finMul [NonUnitalNonAssocSemiring R] {A B C : Matrix ℕ ℕ R}
    (hAC : A.IsRowFinite ∨ C.IsColFinite) (hBC : B.IsRowFinite ∨ C.IsColFinite) :
    (A + B).finMul C = A.finMul C + B.finMul C := by
  ext i k
  simp only [finMul_apply, Matrix.add_apply, add_mul]
  exact finsum_add_distrib
    (support_mul_finite_of_row_or_col hAC i k)
    (support_mul_finite_of_row_or_col hBC i k)

/-- Left scalar compatibility for `Matrix.finMul` under finiteness hypotheses. -/
theorem smul_finMul [NonUnitalNonAssocSemiring R] [DistribSMul S R] [IsScalarTower S R R]
    {A B : Matrix ℕ ℕ R} (hAB : A.IsRowFinite ∨ B.IsColFinite) (c : S) :
    (c • A).finMul B = c • (A.finMul B) := by
  ext i k
  rw [Matrix.smul_apply]
  rcases hAB with hA | hB
  · obtain ⟨N, hN⟩ := hA.exists_bound i
    rw [finMul_eq_sum_range_of_rowFinite (N := N) (fun j hj ↦ by simp [hN j hj]),
      finMul_eq_sum_range_of_rowFinite hN, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [smul_mul_assoc]
  · obtain ⟨N, hN⟩ := hB.exists_bound k
    rw [finMul_eq_sum_range_of_colFinite hN, finMul_eq_sum_range_of_colFinite hN, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [smul_mul_assoc]

/-- Right scalar compatibility for `Matrix.finMul` under finiteness hypotheses. -/
theorem finMul_smul [NonUnitalNonAssocSemiring R] [DistribSMul S R] [SMulCommClass S R R]
    {A B : Matrix ℕ ℕ R} (hAB : A.IsRowFinite ∨ B.IsColFinite) (c : S) :
    A.finMul (c • B) = c • (A.finMul B) := by
  ext i k
  rw [Matrix.smul_apply]
  rcases hAB with hA | hB
  · obtain ⟨N, hN⟩ := hA.exists_bound i
    rw [finMul_eq_sum_range_of_rowFinite hN, finMul_eq_sum_range_of_rowFinite hN, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_smul_comm]
  · obtain ⟨N, hN⟩ := hB.exists_bound k
    rw [finMul_eq_sum_range_of_colFinite (N := N) (fun j hj ↦ by simp [hN j hj]),
      finMul_eq_sum_range_of_colFinite hN, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_smul_comm]

/-- Transpose reverses `Matrix.finMul` over a commutative semiring. -/
theorem transpose_finMul [CommSemiring R] (A B : Matrix ℕ ℕ R) :
    (A.finMul B)ᵀ = Bᵀ.finMul Aᵀ := by
  ext k i
  simp only [transpose_apply, finMul_apply]
  congr 1; funext j; exact mul_comm (A i j) (B j k)

private theorem finMul_assoc_entry_of_bounds [Semiring R] {A B C : Matrix ℕ ℕ R}
    {i l M N : ℕ}
    (hLHS : ((A.finMul B).finMul C) i l = ∑ k ∈ Finset.range N, (A.finMul B) i k * C k l)
    (hRHS : (A.finMul (B.finMul C)) i l = ∑ j ∈ Finset.range M, A i j * (B.finMul C) j l)
    (hAB : ∀ k ∈ Finset.range N, (A.finMul B) i k = ∑ j ∈ Finset.range M, A i j * B j k)
    (hBC : ∀ j ∈ Finset.range M, (B.finMul C) j l = ∑ k ∈ Finset.range N, B j k * C k l) :
    ((A.finMul B).finMul C) i l = (A.finMul (B.finMul C)) i l := by
  rw [hLHS, hRHS]
  calc
    ∑ k ∈ Finset.range N, (A.finMul B) i k * C k l
      = ∑ k ∈ Finset.range N, (∑ j ∈ Finset.range M, A i j * B j k) * C k l :=
          Finset.sum_congr rfl fun k hk ↦ by rw [hAB k hk]
    _ = ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range M, A i j * B j k * C k l :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_mul _ _ _
    _ = ∑ j ∈ Finset.range M, ∑ k ∈ Finset.range N, A i j * (B j k * C k l) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
    _ = ∑ j ∈ Finset.range M, A i j * ∑ k ∈ Finset.range N, B j k * C k l :=
          Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ j ∈ Finset.range M, A i j * (B.finMul C) j l :=
          Finset.sum_congr rfl fun j hj ↦ by rw [hBC j hj]

/-- Associativity of `Matrix.finMul` when the first two factors are row-finite. -/
theorem finMul_assoc_of_rowFinite [Semiring R] {A B C : Matrix ℕ ℕ R}
    (hA : A.IsRowFinite) (hB : B.IsRowFinite) :
    (A.finMul B).finMul C = A.finMul (B.finMul C) := by
  ext i l
  obtain ⟨M, hM⟩ := hA.exists_bound i
  choose f hf using hB.exists_bound
  let N : ℕ := (Finset.range M).sup f
  have hB_bound : ∀ j < M, ∀ k ≥ N, B j k = 0 := fun j hj k hk ↦
    hf j k (le_trans (Finset.le_sup (f := f) (Finset.mem_range.mpr hj)) hk)
  have hAB_bound : ∀ k ≥ N, (A.finMul B) i k = 0 := fun k hk ↦ by
    rw [finMul_eq_sum_range_of_rowFinite hM]
    exact Finset.sum_eq_zero fun j hj ↦ by simp [hB_bound j (Finset.mem_range.mp hj) k hk]
  exact finMul_assoc_entry_of_bounds
    (finMul_eq_sum_range_of_rowFinite hAB_bound) (finMul_eq_sum_range_of_rowFinite hM)
    (fun _ _ ↦ finMul_eq_sum_range_of_rowFinite hM)
    (fun j hj ↦ finMul_eq_sum_range_of_rowFinite (hB_bound j (Finset.mem_range.mp hj)))

/-- Associativity of `Matrix.finMul` when the last two factors are column-finite. -/
theorem finMul_assoc_of_colFinite [Semiring R] {A B C : Matrix ℕ ℕ R}
    (hB : B.IsColFinite) (hC : C.IsColFinite) :
    (A.finMul B).finMul C = A.finMul (B.finMul C) := by
  ext i l
  obtain ⟨N, hN⟩ := hC.exists_bound l
  choose f hf using hB.exists_bound
  let M : ℕ := (Finset.range N).sup f
  have hB_bound : ∀ k < N, ∀ j ≥ M, B j k = 0 := fun k hk j hj ↦
    hf k j (le_trans (Finset.le_sup (f := f) (Finset.mem_range.mpr hk)) hj)
  have hBC_bound : ∀ j ≥ M, (B.finMul C) j l = 0 := fun j hj ↦ by
    rw [finMul_eq_sum_range_of_colFinite hN]
    exact Finset.sum_eq_zero fun k hk ↦ by simp [hB_bound k (Finset.mem_range.mp hk) j hj]
  exact finMul_assoc_entry_of_bounds
    (finMul_eq_sum_range_of_colFinite hN) (finMul_eq_sum_range_of_colFinite hBC_bound)
    (fun k hk ↦ finMul_eq_sum_range_of_colFinite (hB_bound k (Finset.mem_range.mp hk)))
    (fun _ _ ↦ finMul_eq_sum_range_of_colFinite hN)

/-- Associativity of `Matrix.finMul` when the outer factors are row-finite and column-finite. -/
theorem finMul_assoc_of_rowFinite_colFinite [Semiring R] {A B C : Matrix ℕ ℕ R}
    (hA : A.IsRowFinite) (hC : C.IsColFinite) :
    (A.finMul B).finMul C = A.finMul (B.finMul C) := by
  ext i l
  obtain ⟨M, hM⟩ := hA.exists_bound i
  obtain ⟨N, hN⟩ := hC.exists_bound l
  exact finMul_assoc_entry_of_bounds
    (finMul_eq_sum_range_of_colFinite hN) (finMul_eq_sum_range_of_rowFinite hM)
    (fun _ _ ↦ finMul_eq_sum_range_of_rowFinite hM)
    (fun _ _ ↦ finMul_eq_sum_range_of_colFinite hN)

/-- Unified associativity of `Matrix.finMul` across all three finiteness regimes. -/
theorem finMul_assoc [Semiring R] {A B C : Matrix ℕ ℕ R}
    (h : (A.IsRowFinite ∧ B.IsRowFinite) ∨
         (B.IsColFinite ∧ C.IsColFinite) ∨
         (A.IsRowFinite ∧ C.IsColFinite)) :
    (A.finMul B).finMul C = A.finMul (B.finMul C) := by
  rcases h with ⟨hA, hB⟩ | ⟨hB, hC⟩ | ⟨hA, hC⟩
  · exact finMul_assoc_of_rowFinite hA hB
  · exact finMul_assoc_of_colFinite hB hC
  · exact finMul_assoc_of_rowFinite_colFinite hA hC

/-- Left multiplication by `Matrix.shiftUp` shifts rows upward by one. -/
theorem shiftUp_finMul_apply [NonAssocSemiring R] (A : Matrix ℕ ℕ R) (i j : ℕ) :
    (shiftUp.finMul A) i j = A (i + 1) j := by
  rw [finMul_eq_sum_range_of_rowFinite (N := i + 2) (fun k hk ↦ by simp; omega),
    Finset.sum_eq_single (i + 1)]
  · simp
  · intro k _ hk; simp [Ne.symm hk]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

/-- Right multiplication by `Matrix.shiftUp` shifts columns rightward by one, inserting zeros in
column `0`. -/
theorem finMul_shiftUp_apply [NonAssocSemiring R] (A : Matrix ℕ ℕ R) (i j : ℕ) :
    (A.finMul shiftUp) i j = if j = 0 then 0 else A i (j - 1) := by
  rw [finMul_eq_sum_range_of_colFinite (N := j) (fun k hk ↦ by simp; omega)]
  cases j with
  | zero => simp
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [Finset.sum_eq_single m]
    · simp
    · intro k _ hkm; simp [shiftUp_apply, hkm]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) h

/-- Entrywise application of a ring homomorphism commutes with `Matrix.finMul` under finiteness
hypotheses. -/
theorem map_finMul [NonAssocSemiring R] [NonAssocSemiring S] (f : R →+* S)
    {A B : Matrix ℕ ℕ R} (hAB : A.IsRowFinite ∨ B.IsColFinite) :
    (A.finMul B).map f = (A.map f).finMul (B.map f) := by
  ext i k
  rw [map_apply]
  rcases hAB with hA | hB
  · obtain ⟨N, hN⟩ := hA.exists_bound i
    rw [finMul_eq_sum_range_of_rowFinite hN,
      finMul_eq_sum_range_of_rowFinite (N := N) (fun j hj ↦ by simp [hN j hj]), map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp
  · obtain ⟨N, hN⟩ := hB.exists_bound k
    rw [finMul_eq_sum_range_of_colFinite hN,
      finMul_eq_sum_range_of_colFinite (N := N) (fun j hj ↦ by simp [hN j hj]), map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp

/-- Infinite matrix powers defined by left-associated `Matrix.finMul`. -/
noncomputable def finPow [Semiring R] (P : Matrix ℕ ℕ R) : ℕ → Matrix ℕ ℕ R
  | 0 => 1
  | n + 1 => (P.finPow n).finMul P

/-- Zero-th power under `Matrix.finPow` is the identity matrix. -/
@[simp]
theorem finPow_zero [Semiring R] (P : Matrix ℕ ℕ R) : P.finPow 0 = 1 := by rfl

/-- Successor recurrence for `Matrix.finPow`. -/
theorem finPow_succ [Semiring R] (P : Matrix ℕ ℕ R) (n : ℕ) :
    P.finPow (n + 1) = (P.finPow n).finMul P := by rfl

/-- Definitional equation for `Matrix.finPow`. -/
theorem finPow_def [Semiring R] (P : Matrix ℕ ℕ R) :
    P.finPow = fun n ↦ Nat.rec 1 (fun _ acc ↦ acc.finMul P) n := by
  funext n
  induction n with
  | zero => exact finPow_zero P
  | succ n ih => rw [finPow_succ, ih]

/-- First power under `Matrix.finPow` is the matrix itself. -/
@[simp]
theorem finPow_one [Semiring R] (P : Matrix ℕ ℕ R) : P.finPow 1 = P := by
  rw [finPow_succ, finPow_zero, one_finMul]

/-- Powers of a row-finite matrix are row-finite. -/
theorem IsRowFinite.finPow [Semiring R] {P : Matrix ℕ ℕ R} (hP : P.IsRowFinite) (n : ℕ) :
    (P.finPow n).IsRowFinite := by
  induction n with
  | zero => exact isRowFinite_one
  | succ n ih => exact ih.finMul hP

/-- Powers of a column-finite matrix are column-finite. -/
theorem IsColFinite.finPow [Semiring R] {P : Matrix ℕ ℕ R} (hP : P.IsColFinite) (n : ℕ) :
    (P.finPow n).IsColFinite := by
  induction n with
  | zero => exact isColFinite_one
  | succ n ih => exact ih.finMul hP

/-- Left-multiplication recurrence `P^(n+1) = P * P^n` for row-finite or column-finite `P`. -/
theorem finPow_succ' [Semiring R] {P : Matrix ℕ ℕ R}
    (hP : P.IsRowFinite ∨ P.IsColFinite) (n : ℕ) :
    P.finPow (n + 1) = P.finMul (P.finPow n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      P.finPow (n + 2) = (P.finPow (n + 1)).finMul P := finPow_succ P (n + 1)
      _ = (P.finMul (P.finPow n)).finMul P := by rw [ih]
      _ = P.finMul ((P.finPow n).finMul P) := by
            rcases hP with hR | hC
            · exact finMul_assoc_of_rowFinite hR (hR.finPow n)
            · exact finMul_assoc_of_colFinite (hC.finPow n) hC
      _ = P.finMul (P.finPow (n + 1)) := by rw [← finPow_succ]

/-- Exponent addition law `P^(m+n) = P^m * P^n` for row-finite or column-finite `P`. -/
theorem finPow_add [Semiring R] {P : Matrix ℕ ℕ R}
    (hP : P.IsRowFinite ∨ P.IsColFinite) (m n : ℕ) :
    P.finPow (m + n) = (P.finPow m).finMul (P.finPow n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, finPow_succ, ih, finPow_succ]
    rcases hP with hR | hC
    · exact finMul_assoc_of_rowFinite (hR.finPow m) (hR.finPow n)
    · exact finMul_assoc_of_colFinite (hC.finPow n) hC

/-- Transpose commutes with `Matrix.finPow` over a commutative semiring. -/
theorem finPow_transpose [CommSemiring R] {P : Matrix ℕ ℕ R}
    (hP : P.IsRowFinite ∨ P.IsColFinite) (n : ℕ) :
    (Pᵀ).finPow n = (P.finPow n)ᵀ := by
  induction n with
  | zero => simp
  | succ n ih => rw [finPow_succ, ih, ← transpose_finMul, ← finPow_succ' hP]

/-- Entrywise application of a ring homomorphism commutes with `Matrix.finPow`. -/
theorem map_finPow [Semiring R] [Semiring S] (f : R →+* S) {P : Matrix ℕ ℕ R}
    (hP : P.IsRowFinite ∨ P.IsColFinite) (n : ℕ) :
    (P.finPow n).map f = (P.map f).finPow n := by
  induction n with
  | zero =>
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [one_apply_ne h]
  | succ n ih =>
    rw [finPow_succ, finPow_succ,
      map_finMul f (hP.elim (fun hR ↦ Or.inl (hR.finPow n)) Or.inr), ih]

private theorem isRowFinite_sum [AddCommMonoid R] {ι : Type*} (s : Finset ι)
    (F : ι → Matrix ℕ ℕ R) (h : ∀ x ∈ s, (F x).IsRowFinite) :
    (∑ x ∈ s, F x).IsRowFinite := by
  classical
  induction s using Finset.induction_on with
  | empty => exact isRowFinite_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isRowFinite_add' (h a (Finset.mem_insert_self a s))
      (ih fun x hx ↦ h x (Finset.mem_insert_of_mem hx))

private theorem sum_finMul [Semiring R] {ι : Type*} (s : Finset ι)
    (F : ι → Matrix ℕ ℕ R) (B : Matrix ℕ ℕ R)
    (h : (∀ x ∈ s, (F x).IsRowFinite) ∨ B.IsColFinite) :
    (∑ x ∈ s, F x).finMul B = ∑ x ∈ s, (F x).finMul B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hF : (F a).IsRowFinite ∨ B.IsColFinite :=
      h.elim (fun hR ↦ Or.inl (hR a (Finset.mem_insert_self a s))) Or.inr
    have hS : (∑ x ∈ s, F x).IsRowFinite ∨ B.IsColFinite :=
      h.elim (fun hR ↦ Or.inl (isRowFinite_sum s F fun x hx ↦ hR x (Finset.mem_insert_of_mem hx)))
        Or.inr
    rw [add_finMul hF hS,
      ih (h.elim (fun hR ↦ Or.inl fun x hx ↦ hR x (Finset.mem_insert_of_mem hx)) Or.inr)]

/-- Binomial expansion of `(a • 1 + b • P).finPow n` for a row-finite or column-finite matrix `P`
over a commutative semiring. -/
theorem finPow_smul_one_add_smul [CommSemiring R] {P : Matrix ℕ ℕ R}
    (hP : P.IsRowFinite ∨ P.IsColFinite) (a b : R) (n : ℕ) :
    (a • (1 : Matrix ℕ ℕ R) + b • P).finPow n =
      ∑ j ∈ Finset.range (n + 1),
        (a ^ (n - j) * b ^ j * (n.choose j : R)) • P.finPow j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [finPow_succ, ih]
    have hBCol : P.IsColFinite → (a • (1 : Matrix ℕ ℕ R) + b • P).IsColFinite :=
      fun hC ↦ isColFinite_add' (isColFinite_one.smul a) (hC.smul b)
    have hB : (∀ j ∈ Finset.range (n + 1),
        ((a ^ (n - j) * b ^ j * (n.choose j : R)) • P.finPow j).IsRowFinite) ∨
        (a • (1 : Matrix ℕ ℕ R) + b • P).IsColFinite :=
      hP.elim (fun hR ↦ Or.inl fun j _ ↦ (hR.finPow j).smul _) (fun hC ↦ Or.inr (hBCol hC))
    rw [sum_finMul _ _ _ hB]
    have hterm : ∀ j ∈ Finset.range (n + 1),
        ((a ^ (n - j) * b ^ j * (n.choose j : R)) • P.finPow j).finMul
          (a • (1 : Matrix ℕ ℕ R) + b • P) =
          (a ^ (n - j) * a * b ^ j * (n.choose j : R)) • P.finPow j +
          (a ^ (n - j) * (b ^ j * b) * (n.choose j : R)) • P.finPow (j + 1) := by
      intro j _
      have hPB : (P.finPow j).IsRowFinite ∨ (a • (1 : Matrix ℕ ℕ R) + b • P).IsColFinite :=
        hP.elim (fun hR ↦ Or.inl (hR.finPow j)) (fun hC ↦ Or.inr (hBCol hC))
      have hP1 : (P.finPow j).IsRowFinite ∨ (a • (1 : Matrix ℕ ℕ R)).IsColFinite :=
        Or.inr (isColFinite_one.smul a)
      have hPP : (P.finPow j).IsRowFinite ∨ (b • P).IsColFinite :=
        hP.elim (fun hR ↦ Or.inl (hR.finPow j)) (fun hC ↦ Or.inr (hC.smul b))
      have hPP' : (P.finPow j).IsRowFinite ∨ P.IsColFinite :=
        hP.elim (fun hR ↦ Or.inl (hR.finPow j)) Or.inr
      rw [smul_finMul hPB, finMul_add hP1 hPP, finMul_smul (Or.inr isColFinite_one),
        finMul_smul hPP', finMul_one, ← finPow_succ, smul_add, smul_smul, smul_smul]
      congr 1 <;> (congr 1; ring)
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have hS1 :
        ∑ j ∈ Finset.range (n + 1),
          (a ^ (n - j) * a * b ^ j * (n.choose j : R)) • P.finPow j =
        (a ^ (n + 1) * b ^ 0 * ((n + 1).choose 0 : R)) • P.finPow 0 +
        ∑ j ∈ Finset.range n,
          (a ^ (n - (j + 1)) * a * b ^ (j + 1) * (n.choose (j + 1) : R)) • P.finPow (j + 1) := by
      rw [Finset.sum_range_succ', add_comm]; congr 1; simp [pow_succ]
    have hS2 :
        ∑ j ∈ Finset.range (n + 1),
          (a ^ (n - j) * (b ^ j * b) * (n.choose j : R)) • P.finPow (j + 1) =
        ∑ j ∈ Finset.range n,
          (a ^ (n - j) * (b ^ j * b) * (n.choose j : R)) • P.finPow (j + 1) +
        (a ^ 0 * b ^ (n + 1) * ((n + 1).choose (n + 1) : R)) • P.finPow (n + 1) := by
      rw [Finset.sum_range_succ]; congr 1; simp [pow_succ]
    have hRHS :
        ∑ j ∈ Finset.range (n + 2),
          (a ^ (n + 1 - j) * b ^ j * ((n + 1).choose j : R)) • P.finPow j =
        (a ^ (n + 1) * b ^ 0 * ((n + 1).choose 0 : R)) • P.finPow 0 +
        (∑ j ∈ Finset.range n,
          (a ^ (n - j) * b ^ (j + 1) * ((n + 1).choose (j + 1) : R)) • P.finPow (j + 1)) +
        (a ^ 0 * b ^ (n + 1) * ((n + 1).choose (n + 1) : R)) • P.finPow (n + 1) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.sub_self, Nat.succ_sub_succ_eq_sub, add_comm]
    rw [hS1, hS2, hRHS, add_assoc, ← add_assoc (∑ j ∈ Finset.range n, _),
      ← Finset.sum_add_distrib, ← add_assoc]
    congr 2
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j < n := Finset.mem_range.mp hj
    rw [← add_smul]
    congr 1
    have hpow : a ^ (n - (j + 1)) * a = a ^ (n - j) := by
      rw [← pow_succ, show n - (j + 1) + 1 = n - j by omega]
    rw [hpow, ← pow_succ, Nat.choose_succ_succ, Nat.cast_add]
    ring

/-- Infinite matrix-vector product $(A v)_i = \sum^{\mathrm{fin}}_j A_{i, j} v_j$. -/
noncomputable def finMulVec [NonUnitalNonAssocSemiring R] (A : Matrix ℕ ℕ R)
    (v : ℕ → R) : ℕ → R :=
  fun i ↦ ∑ᶠ j : ℕ, A i j * v j

/-- Definitional equation for `Matrix.finMulVec`. -/
theorem finMulVec_def [NonUnitalNonAssocSemiring R] (A : Matrix ℕ ℕ R) (v : ℕ → R) :
    A.finMulVec v = fun i ↦ ∑ᶠ j : ℕ, A i j * v j := by rfl

/-- Entrywise evaluation of `Matrix.finMulVec`. -/
@[simp]
theorem finMulVec_apply [NonUnitalNonAssocSemiring R] (A : Matrix ℕ ℕ R) (v : ℕ → R) (i : ℕ) :
    A.finMulVec v i = ∑ᶠ j : ℕ, A i j * v j := by rfl

/-- For a lower-triangular matrix, `Matrix.finMulVec` coincides with `Matrix.ltMulVec`. -/
theorem finMulVec_eq_ltMulVec_of_isLowerTriangular [NonUnitalNonAssocSemiring R]
    {A : Matrix ℕ ℕ R} (hA : A.IsLowerTriangular) (v : ℕ → R) :
    A.finMulVec v = A.ltMulVec v := by
  funext i
  rw [finMulVec_apply, ltMulVec_apply]
  refine finsum_eq_sum_of_support_subset _ fun j hj ↦ ?_
  rw [Finset.coe_range, Set.mem_Iio]
  exact by_contra fun hge ↦ hj (by simp [isLT_zero hA (by omega : i < j)])

end FinMul

/-! ### Lower-triangular matrix inverse -/

section LTInv

variable {R : Type u}

private noncomputable def ltInvAux [Ring R] (B : Matrix ℕ ℕ R)
    (hdiag : ∀ i : ℕ, IsUnit (B i i)) (i j : ℕ) : R :=
  if i < j then 0
  else if i = j then ((hdiag i).unit⁻¹).val
  else -((hdiag i).unit⁻¹).val *
    ∑ k ∈ (Finset.Ico j i).attach, B i k.1 * ltInvAux B hdiag k.1 j
termination_by i
decreasing_by
  exact (Finset.mem_Ico.mp k.2).2

/-- Two-sided inverse of a lower-triangular `ℕ × ℕ` matrix with invertible diagonal entries,
constructed by strong recursion on the row index. -/
noncomputable def ltInv [Ring R] (B : Matrix ℕ ℕ R)
    (hdiag : ∀ i : ℕ, IsUnit (B i i)) : Matrix ℕ ℕ R :=
  Matrix.of (ltInvAux B hdiag)

/-- Entrywise recurrence equation for `Matrix.ltInv`. -/
theorem ltInv_apply [Ring R] (B : Matrix ℕ ℕ R) (hdiag : ∀ i : ℕ, IsUnit (B i i)) (i j : ℕ) :
    ltInv B hdiag i j =
      if i < j then 0
      else if i = j then ((hdiag i).unit⁻¹).val
      else -((hdiag i).unit⁻¹).val *
        ∑ k ∈ Finset.Ico j i, B i k * ltInv B hdiag k j := by
  change ltInvAux B hdiag i j = _
  rw [ltInvAux]
  split_ifs with hlt heq
  · rfl
  · rfl
  · congr 1
    exact Finset.sum_attach (Finset.Ico j i) (fun k ↦ B i k * ltInvAux B hdiag k j)

/-- Definitional equation for `Matrix.ltInv`. -/
theorem ltInv_def [Ring R] (B : Matrix ℕ ℕ R) (hdiag : ∀ i : ℕ, IsUnit (B i i)) :
    ltInv B hdiag = Matrix.of fun i j ↦
      if i < j then 0
      else if i = j then ((hdiag i).unit⁻¹).val
      else -((hdiag i).unit⁻¹).val *
        ∑ k ∈ Finset.Ico j i, B i k * ltInv B hdiag k j := by
  ext i j
  exact ltInv_apply B hdiag i j

/-- `Matrix.ltInv` vanishes strictly above the main diagonal. -/
theorem isLowerTriangular_ltInv [Ring R] (B : Matrix ℕ ℕ R)
    (hdiag : ∀ i : ℕ, IsUnit (B i i)) : (ltInv B hdiag).IsLowerTriangular := by
  intro i j hij
  have h : i < j := OrderDual.toDual_lt_toDual.mp hij
  rw [ltInv_apply]
  simp [h]

/-- Diagonal entries of `Matrix.ltInv` are the inverses of the diagonal entries of `B`. -/
@[simp]
theorem ltInv_diag [Ring R] (B : Matrix ℕ ℕ R) (hdiag : ∀ i : ℕ, IsUnit (B i i)) (i : ℕ) :
    ltInv B hdiag i i = ((hdiag i).unit⁻¹).val := by
  rw [ltInv_apply]; simp

/-- Row `0` of `Matrix.ltInv`. -/
@[simp]
theorem ltInv_zero_apply [Ring R] (B : Matrix ℕ ℕ R) (hdiag : ∀ i : ℕ, IsUnit (B i i)) (j : ℕ) :
    ltInv B hdiag 0 j = if j = 0 then ((hdiag 0).unit⁻¹).val else 0 := by
  cases j with
  | zero => simp
  | succ m => rw [ltInv_apply]; simp

/-- Right inverse property `B.finMul (ltInv B hdiag) = 1`. -/
theorem finMul_ltInv [Ring R] {B : Matrix ℕ ℕ R} (hB : B.IsLowerTriangular)
    (hdiag : ∀ i : ℕ, IsUnit (B i i)) : B.finMul (ltInv B hdiag) = 1 := by
  ext i j
  rw [finMul_eq_sum_range_of_rowFinite (N := i + 1) (fun k hk ↦ isLT_zero hB (by omega))]
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [one_apply_ne (ne_of_lt hij)]
    exact Finset.sum_eq_zero fun k hk ↦ by
      have hklt : k < j := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hij
      simp [isLT_zero (isLowerTriangular_ltInv B hdiag) hklt]
  · rw [one_apply_eq, Finset.sum_eq_single i]
    · rw [ltInv_diag]; exact (hdiag i).mul_val_inv
    · intro k hk hki
      have hklt : k < i := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hki
      simp [isLT_zero (isLowerTriangular_ltInv B hdiag) hklt]
    · intro hi; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self i)) hi
  · rw [one_apply_ne (ne_of_gt hji), Finset.sum_range_succ]
    have hsub : Finset.Ico j i ⊆ Finset.range i :=
      fun k hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
    have hsplit :
        ∑ k ∈ Finset.range i, B i k * ltInv B hdiag k j =
          ∑ k ∈ Finset.Ico j i, B i k * ltInv B hdiag k j := by
      refine (Finset.sum_subset hsub fun k hk hnot ↦ ?_).symm
      have hki : k < i := Finset.mem_range.mp hk
      have hkj : k < j := by_contra fun hge ↦
        hnot (Finset.mem_Ico.mpr ⟨Nat.le_of_not_lt hge, hki⟩)
      simp [isLT_zero (isLowerTriangular_ltInv B hdiag) hkj]
    rw [hsplit]
    have hrec : ltInv B hdiag i j =
        -((hdiag i).unit⁻¹).val * ∑ k ∈ Finset.Ico j i, B i k * ltInv B hdiag k j := by
      rw [ltInv_apply]; simp [not_lt.mpr (le_of_lt hji), ne_of_gt hji]
    rw [hrec, neg_mul, mul_neg, ← mul_assoc, (hdiag i).mul_val_inv, one_mul, add_neg_cancel]

/-- Left inverse property `(ltInv B hdiag).finMul B = 1`. -/
theorem ltInv_finMul [Ring R] {B : Matrix ℕ ℕ R} (hB : B.IsLowerTriangular)
    (hdiag : ∀ i : ℕ, IsUnit (B i i)) : (ltInv B hdiag).finMul B = 1 := by
  let C : Matrix ℕ ℕ R := ltInv B hdiag
  have hC : C.IsLowerTriangular := isLowerTriangular_ltInv B hdiag
  have hdiagC : ∀ i : ℕ, IsUnit (C i i) := fun i ↦ by
    change IsUnit (ltInv B hdiag i i)
    rw [ltInv_diag]
    exact (hdiag i).unit⁻¹.isUnit
  let D : Matrix ℕ ℕ R := ltInv C hdiagC
  have hBC : B.finMul C = 1 := finMul_ltInv hB hdiag
  have hCD : C.finMul D = 1 := finMul_ltInv hC hdiagC
  have hBD : B = D := by
    calc
      B = B.finMul 1 := (finMul_one B).symm
      _ = B.finMul (C.finMul D) := by rw [hCD]
      _ = (B.finMul C).finMul D :=
            (finMul_assoc_of_rowFinite hB.isRowFinite hC.isRowFinite).symm
      _ = (1 : Matrix ℕ ℕ R).finMul D := by rw [hBC]
      _ = D := one_finMul D
  change C.finMul B = 1
  rw [hBD]
  exact hCD

/-- Uniqueness of a row-finite left inverse for a lower-triangular matrix with unit diagonal. -/
theorem ltInv_unique_left [Ring R] {A B : Matrix ℕ ℕ R} (hA : A.IsRowFinite)
    (hB : B.IsLowerTriangular) (hdiag : ∀ i : ℕ, IsUnit (B i i)) (h : A.finMul B = 1) :
    A = ltInv B hdiag := by
  calc
    A = A.finMul 1 := (finMul_one A).symm
    _ = A.finMul (B.finMul (ltInv B hdiag)) := by rw [finMul_ltInv hB hdiag]
    _ = (A.finMul B).finMul (ltInv B hdiag) :=
          (finMul_assoc_of_rowFinite hA hB.isRowFinite).symm
    _ = (1 : Matrix ℕ ℕ R).finMul (ltInv B hdiag) := by rw [h]
    _ = ltInv B hdiag := one_finMul _

/-- Uniqueness of a right inverse for a lower-triangular matrix with unit diagonal. -/
theorem ltInv_unique_right [Ring R] {B C : Matrix ℕ ℕ R} (hB : B.IsLowerTriangular)
    (hdiag : ∀ i : ℕ, IsUnit (B i i)) (h : B.finMul C = 1) :
    C = ltInv B hdiag := by
  calc
    C = (1 : Matrix ℕ ℕ R).finMul C := (one_finMul C).symm
    _ = ((ltInv B hdiag).finMul B).finMul C := by rw [ltInv_finMul hB hdiag]
    _ = (ltInv B hdiag).finMul (B.finMul C) :=
          finMul_assoc_of_rowFinite (isLowerTriangular_ltInv B hdiag).isRowFinite hB.isRowFinite
    _ = (ltInv B hdiag).finMul 1 := by rw [h]
    _ = ltInv B hdiag := finMul_one _

/-- Right-multiplying a lower-Hessenberg matrix by a lower-triangular matrix preserves the
lower-Hessenberg property. -/
theorem IsLowerHessenbergInf.finMul_of_isLowerTriangular [NonUnitalNonAssocSemiring R]
    {H A : Matrix ℕ ℕ R} (hH : H.IsLowerHessenbergInf) (hA : A.IsLowerTriangular) :
    (H.finMul A).IsLowerHessenbergInf := by
  intro i j hij
  rw [finMul_eq_sum_range_of_rowFinite (N := i + 2) (fun k hk ↦ hH i k (by omega))]
  exact Finset.sum_eq_zero fun k hk ↦ by
    have hkj : k < j := by have := Finset.mem_range.mp hk; omega
    simp [isLT_zero hA hkj]

/-- Conjugating `Matrix.shiftUp` by a lower-triangular matrix with invertible diagonal yields a
lower-Hessenberg matrix. -/
theorem isLowerHessenbergInf_ltInv_finMul_shiftUp_finMul [Ring R] {A : Matrix ℕ ℕ R}
    (hA : A.IsLowerTriangular) (hdiag : ∀ i : ℕ, IsUnit (A i i)) :
    (((ltInv A hdiag).finMul shiftUp).finMul A).IsLowerHessenbergInf := by
  have hH : ((ltInv A hdiag).finMul shiftUp).IsLowerHessenbergInf := by
    intro i j hij
    rw [finMul_shiftUp_apply, ite_eq_right_iff.mpr (fun hj0 ↦ by omega)]
    exact isLT_zero (isLowerTriangular_ltInv A hdiag) (by omega)
  exact hH.finMul_of_isLowerTriangular hA

/-- Conjugating `Matrix.shiftUp` by a unit lower-triangular matrix yields a unit
lower-Hessenberg matrix. -/
theorem isUnitLowerHessenbergInf_ltInv_finMul_shiftUp_finMul [Ring R] {A : Matrix ℕ ℕ R}
    (hA : A.IsLowerTriangular) (hdiag : ∀ i : ℕ, IsUnit (A i i))
    (h1 : ∀ i : ℕ, A i i = 1) :
    (((ltInv A hdiag).finMul shiftUp).finMul A).IsUnitLowerHessenbergInf := by
  refine ⟨isLowerHessenbergInf_ltInv_finMul_shiftUp_finMul hA hdiag, fun i ↦ ?_⟩
  have hH : ((ltInv A hdiag).finMul shiftUp).IsLowerHessenbergInf := by
    intro r c hrc
    rw [finMul_shiftUp_apply, ite_eq_right_iff.mpr (fun hc0 ↦ by omega)]
    exact isLT_zero (isLowerTriangular_ltInv A hdiag) (by omega)
  rw [finMul_eq_sum_range_of_rowFinite (N := i + 2) (fun k hk ↦ hH i k (by omega)),
    Finset.sum_eq_single (i + 1)]
  · rw [finMul_shiftUp_apply]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ltInv_diag, h1 (i + 1), mul_one]
    have hmul : A i i * ((hdiag i).unit⁻¹).val = 1 := (hdiag i).mul_val_inv
    calc
      ((hdiag i).unit⁻¹).val = 1 * ((hdiag i).unit⁻¹).val := (one_mul _).symm
      _ = A i i * ((hdiag i).unit⁻¹).val := congrArg (· * _) (h1 i).symm
      _ = 1 := hmul
  · intro k hk hki
    have hlt : k < i + 1 := by have := Finset.mem_range.mp hk; omega
    simp [isLT_zero hA hlt]
  · intro hi; exact absurd (Finset.mem_range.mpr (by omega)) hi

end LTInv

/-! ### Infinite Hankel, lower-Toeplitz, and weighted binomial matrices -/

section Structured

variable {R : Type u}

/-- Infinite Hankel matrix $H(a)_{i, j} = a_{i + j}$. -/
def hankelInf (a : ℕ → R) : Matrix ℕ ℕ R :=
  Matrix.of fun i j ↦ a (i + j)

/-- Definitional equation for `Matrix.hankelInf`. -/
theorem hankelInf_def (a : ℕ → R) :
    hankelInf a = Matrix.of fun i j ↦ a (i + j) := by rfl

/-- Entrywise evaluation of `Matrix.hankelInf`. -/
@[simp]
theorem hankelInf_apply (a : ℕ → R) (i j : ℕ) : hankelInf a i j = a (i + j) := by rfl

/-- Every infinite Hankel matrix is symmetric. -/
@[simp]
theorem hankelInf_transpose (a : ℕ → R) : (hankelInf a)ᵀ = hankelInf a := by
  ext i j; simp [add_comm]

/-- Every infinite lower-Toeplitz matrix is lower-triangular. -/
theorem isLowerTriangular_lowerToeplitzInf [Zero R] (a : ℕ → R) :
    (lowerToeplitzInf a).IsLowerTriangular := by
  intro i j hij
  have h : i < j := OrderDual.toDual_lt_toDual.mp hij
  simp [not_le.mpr h]

/-- Product of two lower-Toeplitz matrices is the lower-Toeplitz matrix of their Cauchy
convolution. -/
theorem lowerToeplitzInf_finMul [NonUnitalNonAssocSemiring R] (a b : ℕ → R) :
    (lowerToeplitzInf a).finMul (lowerToeplitzInf b) =
      lowerToeplitzInf (fun n ↦ ∑ k ∈ Finset.range (n + 1), a k * b (n - k)) := by
  ext i j
  rw [finMul_eq_sum_range_of_rowFinite (N := i + 1)
    (fun k hk ↦ isLT_zero (isLowerTriangular_lowerToeplitzInf a) (by omega)),
    lowerToeplitzInf_apply]
  split_ifs with hji
  · have hIccSub : Finset.Icc j i ⊆ Finset.range (i + 1) :=
      fun k hk ↦ Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hk).2; omega)
    have hsub :
        ∑ k ∈ Finset.range (i + 1), lowerToeplitzInf a i k * lowerToeplitzInf b k j =
          ∑ k ∈ Finset.Icc j i, a (i - k) * b (k - j) := by
      rw [← Finset.sum_subset hIccSub]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        obtain ⟨hjk, hki⟩ := Finset.mem_Icc.mp hk
        simp [hki, hjk]
      · intro k hk hnot
        have hki : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hkj : ¬ j ≤ k := fun hjk ↦ hnot (Finset.mem_Icc.mpr ⟨hjk, hki⟩)
        simp [hki, hkj]
    rw [hsub]
    refine Finset.sum_nbij' (fun k ↦ i - k) (fun m ↦ i - m) ?_ ?_ ?_ ?_ ?_
    · intro k hk; obtain ⟨_, _⟩ := Finset.mem_Icc.mp hk; exact Finset.mem_range.mpr (by omega)
    · intro m hm
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      exact Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le i m⟩
    · intro k hk; have := (Finset.mem_Icc.mp hk).2; omega
    · intro m hm; have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm); omega
    · intro k hk; obtain ⟨_, _⟩ := Finset.mem_Icc.mp hk; congr 2; omega
  · exact Finset.sum_eq_zero fun k hk ↦ by
      have hki : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hkj : ¬ j ≤ k := by omega
      simp [hkj]

/-- Infinite lower-Toeplitz matrices commute over a commutative semiring. -/
theorem lowerToeplitzInf_finMul_comm [CommSemiring R] (a b : ℕ → R) :
    (lowerToeplitzInf a).finMul (lowerToeplitzInf b) =
      (lowerToeplitzInf b).finMul (lowerToeplitzInf a) := by
  rw [lowerToeplitzInf_finMul, lowerToeplitzInf_finMul]
  congr 1; funext n
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp [Nat.sub_sub_self hkn, mul_comm]

/-- Weighted binomial matrix $(B_{x, y})_{n, k} = x^{n - k} y^k \binom{n}{k}$. -/
def weightedBinomial [Semiring R] (x y : R) : Matrix ℕ ℕ R :=
  Matrix.of fun n k ↦ x ^ (n - k) * y ^ k * (n.choose k : R)

/-- Definitional equation for `Matrix.weightedBinomial`. -/
theorem weightedBinomial_def [Semiring R] (x y : R) :
    weightedBinomial x y = Matrix.of fun n k ↦ x ^ (n - k) * y ^ k * (n.choose k : R) := by rfl

/-- Entrywise evaluation of `Matrix.weightedBinomial`. -/
@[simp]
theorem weightedBinomial_apply [Semiring R] (x y : R) (n k : ℕ) :
    weightedBinomial x y n k = x ^ (n - k) * y ^ k * (n.choose k : R) := by rfl

/-- Every weighted binomial matrix is lower-triangular. -/
theorem isLowerTriangular_weightedBinomial [Semiring R] (x y : R) :
    (weightedBinomial x y).IsLowerTriangular := by
  intro n k hnk
  have h : n < k := OrderDual.toDual_lt_toDual.mp hnk
  simp [Nat.choose_eq_zero_of_lt h]

/-- Diagonal entries of `Matrix.weightedBinomial x y`. -/
theorem weightedBinomial_diag [Semiring R] (x y : R) (n : ℕ) :
    weightedBinomial x y n n = y ^ n := by simp

/-- At `(0, 1)`, the weighted binomial matrix is the identity matrix. -/
@[simp]
theorem weightedBinomial_zero_one [Semiring R] :
    weightedBinomial (0 : R) 1 = 1 := by
  ext n k
  rcases lt_trichotomy n k with hlt | rfl | hgt
  · simp [one_apply_ne (ne_of_lt hlt), Nat.choose_eq_zero_of_lt hlt]
  · simp
  · simp [one_apply_ne (ne_of_gt hgt), zero_pow (by omega : n - k ≠ 0)]

/-- Group law `B_x * B_y = B_{x+y}` for weighted binomial matrices with `y = 1`. -/
theorem weightedBinomial_one_mul [CommSemiring R] (x y : R) :
    (weightedBinomial x 1).finMul (weightedBinomial y 1) = weightedBinomial (x + y) 1 := by
  ext n k
  rw [finMul_eq_sum_range_of_rowFinite (N := n + 1)
    (fun j hj ↦ isLT_zero (isLowerTriangular_weightedBinomial x 1) (by omega))]
  by_cases hkn : k ≤ n
  · have hIccSub : Finset.Icc k n ⊆ Finset.range (n + 1) :=
      fun j hj ↦ Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hj).2; omega)
    have hIcc :
        ∑ j ∈ Finset.range (n + 1), weightedBinomial x 1 n j * weightedBinomial y 1 j k =
          ∑ j ∈ Finset.Icc k n,
            x ^ (n - j) * y ^ (j - k) * ((n.choose j * j.choose k : ℕ) : R) := by
      rw [← Finset.sum_subset hIccSub]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [weightedBinomial_apply, one_pow, mul_one, Nat.cast_mul]; ring
      · intro j hj hnot
        have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hjk : j < k := by_contra fun hge ↦
          hnot (Finset.mem_Icc.mpr ⟨Nat.le_of_not_lt hge, hjn⟩)
        simp [Nat.choose_eq_zero_of_lt hjk]
    have hsub :
        ∑ j ∈ Finset.Icc k n,
          x ^ (n - j) * y ^ (j - k) * ((n.choose j * j.choose k : ℕ) : R) =
        ∑ m ∈ Finset.range (n - k + 1),
          x ^ (n - (k + m)) * y ^ m * ((n.choose (k + m) * (k + m).choose k : ℕ) : R) := by
      refine Finset.sum_nbij' (fun j ↦ j - k) (fun m ↦ k + m) ?_ ?_ ?_ ?_ ?_
      · intro j hj; obtain ⟨_, _⟩ := Finset.mem_Icc.mp hj; exact Finset.mem_range.mpr (by omega)
      · intro m hm
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        exact Finset.mem_Icc.mpr ⟨Nat.le_add_right k m, by omega⟩
      · intro j hj; have := (Finset.mem_Icc.mp hj).1; omega
      · intro m _; omega
      · intro j hj
        have hkj := (Finset.mem_Icc.mp hj).1
        rw [Nat.add_sub_of_le hkj]
    rw [hIcc, hsub]
    have hbinom :
        ∑ m ∈ Finset.range (n - k + 1),
          x ^ (n - (k + m)) * y ^ m * ((n.choose (k + m) * (k + m).choose k : ℕ) : R) =
        (n.choose k : R) *
          ∑ m ∈ Finset.range (n - k + 1),
            y ^ m * x ^ ((n - k) - m) * ((n - k).choose m : R) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hmul : n.choose (k + m) * (k + m).choose k = n.choose k * (n - k).choose m := by
        simpa [Nat.add_sub_cancel_left] using
          Nat.choose_mul (n := n) (k := k + m) (s := k) (Nat.le_add_right k m)
      have hexp : n - (k + m) = (n - k) - m := by omega
      rw [hmul, hexp, Nat.cast_mul]; ring
    rw [hbinom, ← add_pow y x (n - k), add_comm y x, weightedBinomial_apply]; ring
  · have hnk : n < k := Nat.lt_of_not_ge hkn
    rw [weightedBinomial_apply, Nat.choose_eq_zero_of_lt hnk]
    simp only [Nat.cast_zero, mul_zero]
    exact Finset.sum_eq_zero fun j hj ↦ by
      have hjk : j < k := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hnk
      simp [Nat.choose_eq_zero_of_lt hjk]

/-- Two-sided inverse law for `weightedBinomial x 1` over a commutative ring. -/
theorem weightedBinomial_one_inv [CommRing R] (x : R) :
    (weightedBinomial x 1).finMul (weightedBinomial (-x) 1) = 1 ∧
      (weightedBinomial (-x) 1).finMul (weightedBinomial x 1) = 1 :=
  ⟨by rw [weightedBinomial_one_mul, add_neg_cancel, weightedBinomial_zero_one],
   by rw [weightedBinomial_one_mul, neg_add_cancel, weightedBinomial_zero_one]⟩

/-- Shift commutation identity `Δ * B_x = B_x * (x • 1 + Δ)`. -/
theorem shiftUp_finMul_weightedBinomial_one [CommSemiring R] (x : R) :
    shiftUp.finMul (weightedBinomial x 1) =
      (weightedBinomial x 1).finMul (x • (1 : Matrix ℕ ℕ R) + shiftUp) := by
  ext n k
  have hRow : (weightedBinomial x 1).IsRowFinite :=
    (isLowerTriangular_weightedBinomial x 1).isRowFinite
  rw [shiftUp_finMul_apply, finMul_add (Or.inl hRow) (Or.inl hRow), Matrix.add_apply,
    finMul_smul (Or.inl hRow), finMul_one, Matrix.smul_apply, finMul_shiftUp_apply]
  cases k with
  | zero => simp [pow_succ']
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, weightedBinomial_apply,
      one_pow, mul_one, smul_eq_mul]
    rcases lt_trichotomy n m with hlt | rfl | hgt
    · simp [Nat.choose_eq_zero_of_lt (by omega : n + 1 < m + 1),
        Nat.choose_eq_zero_of_lt (by omega : n < m + 1), Nat.choose_eq_zero_of_lt hlt]
    · simp
    · have hsub : n + 1 - (m + 1) = n - m := by omega
      have hpow : x * x ^ (n - (m + 1)) = x ^ (n - m) := by
        rw [← pow_succ', show n - (m + 1) + 1 = n - m by omega]
      rw [hsub, Nat.choose_succ_succ, Nat.cast_add, mul_add, ← mul_assoc, hpow, add_comm]

end Structured

/-! ### Row-generating polynomials and binomial row-generating matrix -/

section RowGen

variable {R : Type u}

/-- Row-generating polynomial $P_n(X) = \sum^{\mathrm{fin}}_k A_{n, k} X^k$ of row `n` of `A`. -/
noncomputable def rowFinitePoly [Semiring R] (A : Matrix ℕ ℕ R) (n : ℕ) : R[X] :=
  ∑ᶠ k : ℕ, Polynomial.C (A n k) * Polynomial.X ^ k

/-- Definitional equation for `Matrix.rowFinitePoly`. -/
theorem rowFinitePoly_def [Semiring R] (A : Matrix ℕ ℕ R) (n : ℕ) :
    rowFinitePoly A n = ∑ᶠ k : ℕ, Polynomial.C (A n k) * Polynomial.X ^ k := by rfl

/-- Finite-sum formula for `Matrix.rowFinitePoly` when row `n` vanishes from `N` onward. -/
theorem rowFinitePoly_eq_sum_range [Semiring R] {A : Matrix ℕ ℕ R} {n N : ℕ}
    (hN : ∀ k ≥ N, A n k = 0) :
    rowFinitePoly A n = ∑ k ∈ Finset.range N, Polynomial.C (A n k) * Polynomial.X ^ k := by
  rw [rowFinitePoly_def]
  refine finsum_eq_sum_of_support_subset _ fun k hk ↦ ?_
  rw [Finset.coe_range, Set.mem_Iio]
  exact by_contra fun hge ↦ hk (by simp [hN k (Nat.le_of_not_lt hge)])

/-- For a lower-triangular matrix, the `n`-th row-generating polynomial is a finite sum over
`Finset.range (n + 1)`. -/
theorem rowFinitePoly_eq_sum_range_of_isLowerTriangular [Semiring R] {A : Matrix ℕ ℕ R}
    (hA : A.IsLowerTriangular) (n : ℕ) :
    rowFinitePoly A n = ∑ k ∈ Finset.range (n + 1), Polynomial.C (A n k) * Polynomial.X ^ k :=
  rowFinitePoly_eq_sum_range fun k hk ↦ isLT_zero hA (by omega)

/-- The `k`-th coefficient of `rowFinitePoly A n` equals `A n k` when `A` is row-finite. -/
theorem coeff_rowFinitePoly_of_isRowFinite [Semiring R] {A : Matrix ℕ ℕ R}
    (hA : A.IsRowFinite) (n k : ℕ) :
    (rowFinitePoly A n).coeff k = A n k := by
  obtain ⟨N, hN⟩ := hA.exists_bound n
  let M : ℕ := max N (k + 1)
  have hM : ∀ j ≥ M, A n j = 0 := fun j hj ↦ hN j (le_trans (le_max_left N (k + 1)) hj)
  rw [rowFinitePoly_eq_sum_range hM]
  change Polynomial.lcoeff R k (∑ j ∈ Finset.range M, Polynomial.C (A n j) * Polynomial.X ^ j) = _
  rw [map_sum, Finset.sum_eq_single k]
  · simp
  · intro j _ hjk; simp [Ne.symm hjk]
  · intro hkM
    exact absurd (Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self k)
      (le_max_right N (k + 1)))) hkM

/-- Binomial row-generating matrix $A \cdot B_{X, 1}$ over $R[X]$. -/
noncomputable def binomRowGenMatrix [Semiring R] (A : Matrix ℕ ℕ R) : Matrix ℕ ℕ R[X] :=
  (A.map Polynomial.C).finMul (weightedBinomial Polynomial.X 1)

/-- Definitional equation for `Matrix.binomRowGenMatrix`. -/
theorem binomRowGenMatrix_def [Semiring R] (A : Matrix ℕ ℕ R) :
    binomRowGenMatrix A = (A.map Polynomial.C).finMul (weightedBinomial Polynomial.X 1) := by rfl

/-- Entrywise evaluation of `Matrix.binomRowGenMatrix`. -/
@[simp]
theorem binomRowGenMatrix_apply [Semiring R] (A : Matrix ℕ ℕ R) (n k : ℕ) :
    binomRowGenMatrix A n k =
      ∑ᶠ j : ℕ, Polynomial.C (A n j) * (Polynomial.X ^ (j - k) * (j.choose k : R[X])) := by
  rw [binomRowGenMatrix_def, finMul_apply]
  congr 1; funext j; simp [weightedBinomial_apply]

/-- Finite-sum formula for `binomRowGenMatrix A n k` when row `n` vanishes from `N` onward. -/
theorem binomRowGenMatrix_apply_of_isRowFinite [Semiring R] {A : Matrix ℕ ℕ R}
    {n k N : ℕ} (hN : ∀ j ≥ N, A n j = 0) :
    binomRowGenMatrix A n k =
      ∑ j ∈ Finset.range N,
        Polynomial.C (A n j) * (Polynomial.X ^ (j - k) * (j.choose k : R[X])) := by
  rw [binomRowGenMatrix_def,
    finMul_eq_sum_range_of_rowFinite (N := N) (fun j hj ↦ by simp [hN j hj])]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [weightedBinomial_apply]

/-- Column `0` of `binomRowGenMatrix A` consists of the row-generating polynomials of `A`. -/
theorem binomRowGenMatrix_col_zero [Semiring R] (A : Matrix ℕ ℕ R) (n : ℕ) :
    binomRowGenMatrix A n 0 = rowFinitePoly A n := by
  rw [binomRowGenMatrix_apply, rowFinitePoly_def]
  congr 1; funext j; simp

/-- Column `k` of `binomRowGenMatrix A` equals the `k`-th Hasse derivative of the row-generating
polynomial when `A` is row-finite. -/
theorem binomRowGenMatrix_eq_hasseDeriv [Semiring R] {A : Matrix ℕ ℕ R}
    (hA : A.IsRowFinite) (n k : ℕ) :
    binomRowGenMatrix A n k = Polynomial.hasseDeriv k (rowFinitePoly A n) := by
  obtain ⟨N, hN⟩ := hA.exists_bound n
  rw [binomRowGenMatrix_apply_of_isRowFinite hN, rowFinitePoly_eq_sum_range hN, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.hasseDeriv_monomial,
    ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_natCast, ← mul_assoc,
    (Nat.commute_cast (Polynomial.C (A n j) * Polynomial.X ^ (j - k)) (j.choose k)).eq,
    mul_assoc]

end RowGen

end Matrix
