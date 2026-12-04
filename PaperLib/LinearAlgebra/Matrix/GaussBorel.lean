module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Data.Matrix.Basic

/-!
# Semi-Infinite Triangular Matrices, Gauss–Borel Factorization, and Bidiagonal Steps

Algebraic infrastructure for semi-infinite matrices `ℕ → ℕ → R` with finite row or column support,
unitriangular Gauss–Borel factorizations `M = L⁻¹ D U⁻¹`, left and right normalizations,
$(p, q)$-banded recurrence operators, and one-step Hessenberg-to-bidiagonal Christoffel steps:

1. **Finite-support semi-infinite matrix algebra (`Matrix.infOne`, `Matrix.infDiag`,
   `Matrix.infMul`, `Matrix.leadingPrincipal`)**: `finsum`-based matrix multiplication over any
   semiring `R : Type*`, reduction to `Finset.sum` for row-bounded or column-bounded factors,
   associativity on finitely supported chains, and compatibility with `N × N` leading principal
   submatrices (`Matrix.leadingPrincipal_infMul_of_lower`,
   `Matrix.leadingPrincipal_infMul_of_upper`).
2. **Triangular, unitriangular, bidiagonal, and $(p, q)$-banded predicates and inverses
   (`Matrix.IsInfLowerTriangular`, `Matrix.IsInfUpperTriangular`,
   `Matrix.IsInfUnitLowerTriangular`, `Matrix.IsInfUnitUpperTriangular`,
   `Matrix.IsInfLowerBidiagonal`, `Matrix.IsInfUpperBidiagonal`,
   `Matrix.IsInfUnitLowerBidiagonal`, `Matrix.IsInfUnitUpperBidiagonal`, `Matrix.IsInfBanded`,
   `Matrix.infLowerInv`, `Matrix.infUpperInv`)**: closure under multiplication, diagonal
   conjugation, explicit two-sided triangular inversion over a division ring, and exact
   first-subdiagonal / first-superdiagonal inverse entries.
3. **Gauss–Borel factorization (`Matrix.HasGaussBorel`,
   `Matrix.existsUnique_unitriangular_gaussBorel`, `Matrix.exists_unitriangular_gaussBorel`,
   `Matrix.unique_unitriangular_gaussBorel`, `Matrix.gaussBorel_left_normalization`,
   `Matrix.gaussBorel_right_normalization`)**: over any field `K : Type*`, nonvanishing of all
   leading principal minors implies existence and uniqueness of `M = L_L⁻¹ D U_R⁻¹` with unit
   lower triangular `L_L`, invertible diagonal `D`, and unit upper triangular `U_R`, together with
   left/right normalization bridges.
4. **Shift operators, $(p, q)$-bandedness, and one-step bidiagonal Christoffel steps
   (`Matrix.infShift`, `Matrix.infShiftTranspose`, `Matrix.infShiftPow`,
   `Matrix.infShiftTransposePow`, `Matrix.isInfBanded_of_triangular_conj`,
   `Matrix.lowerBidiagStep`, `Matrix.lowerBidiagStep_props`,
   `Matrix.upperBidiagStep`, `Matrix.upperBidiagStep_props`)**: Hankel intertwining
   `Λ^q M = M (Λ^p)ᵀ` yields a $(p, q)$-banded similarity transform `L Λ^q L⁻¹ = U⁻¹ (Λ^p)ᵀ U`,
   and multiplying `M` on the right by `Λᵀ` or on the left by `Λ` factors out a unit-diagonal
   bidiagonal matrix `L₁` or `U₁` with explicit entry formulas.

## Main declarations

* `Matrix.infOne`, `Matrix.infDiag`, `Matrix.infMul`, `Matrix.leadingPrincipal`
* `Matrix.IsInfLowerTriangular`, `Matrix.IsInfUpperTriangular`,
  `Matrix.IsInfUnitLowerTriangular`, `Matrix.IsInfUnitUpperTriangular`,
  `Matrix.IsInfLowerBidiagonal`, `Matrix.IsInfUpperBidiagonal`,
  `Matrix.IsInfUnitLowerBidiagonal`, `Matrix.IsInfUnitUpperBidiagonal`, `Matrix.IsInfBanded`
* `Matrix.infLowerInv`, `Matrix.infUpperInv`
* `Matrix.HasGaussBorel`, `Matrix.existsUnique_unitriangular_gaussBorel`,
  `Matrix.exists_unitriangular_gaussBorel`, `Matrix.unique_unitriangular_gaussBorel`,
  `Matrix.gaussBorel_left_normalization`, `Matrix.gaussBorel_right_normalization`
* `Matrix.infShift`, `Matrix.infShiftTranspose`, `Matrix.infShiftPow`,
  `Matrix.infShiftTransposePow`, `Matrix.isInfBanded_of_triangular_conj`
* `Matrix.lowerBidiagStep`, `Matrix.lowerBidiagStep_props`,
  `Matrix.upperBidiagStep`, `Matrix.upperBidiagStep_props`
-/

@[expose] public section

open Finset

namespace Matrix

/-! ### 1. Semi-infinite matrix definitions and finite-support multiplication -/

section SemiInfiniteDefs

variable {R : Type*}

/-- The semi-infinite identity matrix `ℕ → ℕ → R`. -/
def infOne [Zero R] [One R] : ℕ → ℕ → R := fun i j ↦ if i = j then 1 else 0

@[simp] theorem infOne_apply_eq [Zero R] [One R] (i : ℕ) : (infOne : ℕ → ℕ → R) i i = 1 := by
  simp [infOne]

@[simp] theorem infOne_apply_ne [Zero R] [One R] {i j : ℕ} (h : i ≠ j) :
    (infOne : ℕ → ℕ → R) i j = 0 := by
  simp [infOne, h]

/-- The semi-infinite diagonal matrix with diagonal entries `d : ℕ → R`. -/
def infDiag [Zero R] (d : ℕ → R) : ℕ → ℕ → R := fun i j ↦ if i = j then d i else 0

@[simp] theorem infDiag_apply_eq [Zero R] (d : ℕ → R) (i : ℕ) : infDiag d i i = d i := by
  simp [infDiag]

@[simp] theorem infDiag_apply_ne [Zero R] (d : ℕ → R) {i j : ℕ} (h : i ≠ j) :
    infDiag d i j = 0 := by
  simp [infDiag, h]

/-- Semi-infinite matrix product via `finsum`, exact whenever each `(i, j)` product sequence has
finite support (in particular when the left factor is row-finite or the right factor is
column-finite). -/
noncomputable def infMul [NonUnitalNonAssocSemiring R] (A B : ℕ → ℕ → R) : ℕ → ℕ → R :=
  fun i j ↦ ∑ᶠ k : ℕ, A i k * B k j

/-- Leading `N × N` principal submatrix of `A : ℕ → ℕ → R`. -/
def leadingPrincipal (A : ℕ → ℕ → R) (N : ℕ) : Matrix (Fin N) (Fin N) R :=
  fun i j ↦ A i.val j.val

@[simp] theorem leadingPrincipal_apply (A : ℕ → ℕ → R) (N : ℕ) (i j : Fin N) :
    leadingPrincipal A N i j = A i.val j.val := rfl

/-- `A : ℕ → ℕ → R` is *row-bounded* if every row vanishes past some finite column index. -/
def IsInfRowBounded [Zero R] (A : ℕ → ℕ → R) : Prop :=
  ∀ i : ℕ, ∃ B : ℕ, ∀ k : ℕ, B ≤ k → A i k = 0

/-- `B : ℕ → ℕ → R` is *column-bounded* if every column vanishes past some finite row index. -/
def IsInfColBounded [Zero R] (B : ℕ → ℕ → R) : Prop :=
  ∀ j : ℕ, ∃ C : ℕ, ∀ k : ℕ, C ≤ k → B k j = 0

/-- `L : ℕ → ℕ → R` is *lower triangular* if `L i j = 0` for `i < j`. -/
def IsInfLowerTriangular [Zero R] (L : ℕ → ℕ → R) : Prop :=
  ∀ i j : ℕ, i < j → L i j = 0

/-- `U : ℕ → ℕ → R` is *upper triangular* if `U i j = 0` for `j < i`. -/
def IsInfUpperTriangular [Zero R] (U : ℕ → ℕ → R) : Prop :=
  ∀ i j : ℕ, j < i → U i j = 0

/-- `L : ℕ → ℕ → R` is *unit lower triangular* if it is lower triangular with `1`s on the
diagonal. -/
def IsInfUnitLowerTriangular [Zero R] [One R] (L : ℕ → ℕ → R) : Prop :=
  IsInfLowerTriangular L ∧ ∀ i : ℕ, L i i = 1

/-- `U : ℕ → ℕ → R` is *unit upper triangular* if it is upper triangular with `1`s on the
diagonal. -/
def IsInfUnitUpperTriangular [Zero R] [One R] (U : ℕ → ℕ → R) : Prop :=
  IsInfUpperTriangular U ∧ ∀ i : ℕ, U i i = 1

/-- `L : ℕ → ℕ → R` is *lower bidiagonal* if every entry outside `i = j` and `i = j + 1`
vanishes. -/
def IsInfLowerBidiagonal [Zero R] (L : ℕ → ℕ → R) : Prop :=
  ∀ i j : ℕ, i ≠ j ∧ i ≠ j + 1 → L i j = 0

/-- `U : ℕ → ℕ → R` is *upper bidiagonal* if every entry outside `j = i` and `j = i + 1`
vanishes. -/
def IsInfUpperBidiagonal [Zero R] (U : ℕ → ℕ → R) : Prop :=
  ∀ i j : ℕ, j ≠ i ∧ j ≠ i + 1 → U i j = 0

/-- `L : ℕ → ℕ → R` is *unit lower bidiagonal* if it is lower bidiagonal with `1`s on the
diagonal. -/
def IsInfUnitLowerBidiagonal [Zero R] [One R] (L : ℕ → ℕ → R) : Prop :=
  IsInfLowerBidiagonal L ∧ ∀ i : ℕ, L i i = 1

/-- `U : ℕ → ℕ → R` is *unit upper bidiagonal* if it is upper bidiagonal with `1`s on the
diagonal. -/
def IsInfUnitUpperBidiagonal [Zero R] [One R] (U : ℕ → ℕ → R) : Prop :=
  IsInfUpperBidiagonal U ∧ ∀ i : ℕ, U i i = 1

/-- `T : ℕ → ℕ → R` is *(p, q)-banded* (at most `p` subdiagonals and `q` superdiagonals) if
`T i j = 0` whenever `j + p < i` or `i + q < j`. -/
def IsInfBanded [Zero R] (p q : ℕ) (T : ℕ → ℕ → R) : Prop :=
  ∀ i j : ℕ, j + p < i ∨ i + q < j → T i j = 0

theorem IsInfLowerTriangular.isInfRowBounded [Zero R] {L : ℕ → ℕ → R}
    (hL : IsInfLowerTriangular L) : IsInfRowBounded L :=
  fun i ↦ ⟨i + 1, fun k hk ↦ hL i k (by omega)⟩

theorem IsInfUpperTriangular.isInfColBounded [Zero R] {U : ℕ → ℕ → R}
    (hU : IsInfUpperTriangular U) : IsInfColBounded U :=
  fun j ↦ ⟨j + 1, fun k hk ↦ hU k j (by omega)⟩

theorem IsInfLowerBidiagonal.isInfLowerTriangular [Zero R] {L : ℕ → ℕ → R}
    (hL : IsInfLowerBidiagonal L) : IsInfLowerTriangular L :=
  fun i j hij ↦ hL i j ⟨by omega, by omega⟩

theorem IsInfUpperBidiagonal.isInfUpperTriangular [Zero R] {U : ℕ → ℕ → R}
    (hU : IsInfUpperBidiagonal U) : IsInfUpperTriangular U :=
  fun i j hij ↦ hU i j ⟨by omega, by omega⟩

theorem IsInfUnitLowerBidiagonal.isInfUnitLowerTriangular [Zero R] [One R] {L : ℕ → ℕ → R}
    (hL : IsInfUnitLowerBidiagonal L) : IsInfUnitLowerTriangular L :=
  ⟨hL.1.isInfLowerTriangular, hL.2⟩

theorem IsInfUnitUpperBidiagonal.isInfUnitUpperTriangular [Zero R] [One R] {U : ℕ → ℕ → R}
    (hU : IsInfUnitUpperBidiagonal U) : IsInfUnitUpperTriangular U :=
  ⟨hU.1.isInfUpperTriangular, hU.2⟩

theorem isInfLowerBidiagonal_iff_isInfBanded [Zero R] (L : ℕ → ℕ → R) :
    IsInfLowerBidiagonal L ↔ IsInfBanded 1 0 L :=
  ⟨fun hL i j hij ↦ hL i j ⟨by omega, by omega⟩, fun hB i j hij ↦ hB i j (by omega)⟩

theorem isInfUpperBidiagonal_iff_isInfBanded [Zero R] (U : ℕ → ℕ → R) :
    IsInfUpperBidiagonal U ↔ IsInfBanded 0 1 U :=
  ⟨fun hU i j hij ↦ hU i j ⟨by omega, by omega⟩, fun hB i j hij ↦ hB i j (by omega)⟩

theorem isInfDiag_isInfLowerTriangular [Zero R] (d : ℕ → R) :
    IsInfLowerTriangular (infDiag d) :=
  fun _ _ hij ↦ infDiag_apply_ne d (by omega)

theorem isInfDiag_isInfUpperTriangular [Zero R] (d : ℕ → R) :
    IsInfUpperTriangular (infDiag d) :=
  fun _ _ hij ↦ infDiag_apply_ne d (by omega)

end SemiInfiniteDefs

/-! ### 2. Finite-sum reductions and associativity for `infMul` -/

section SemiInfiniteAlgebra

variable {R : Type*}

/-- Reduction of `infMul` to a finite sum when row `i` of the left factor vanishes from `M`. -/
theorem infMul_eq_sum_range_of_row_bound [NonUnitalNonAssocSemiring R]
    {A B : ℕ → ℕ → R} {i j M : ℕ} (hA : ∀ k, M ≤ k → A i k = 0) :
    infMul A B i j = ∑ k ∈ range M, A i k * B k j := by
  unfold infMul; rw [finsum_eq_sum_of_support_subset]; intro k hk
  simp only [Function.mem_support, mem_coe, mem_range] at hk ⊢
  by_contra! hle; exact hk (by rw [hA k hle, zero_mul])

/-- Reduction of `infMul` to a finite sum when column `j` of the right factor vanishes from `M`. -/
theorem infMul_eq_sum_range_of_col_bound [NonUnitalNonAssocSemiring R]
    {A B : ℕ → ℕ → R} {i j M : ℕ} (hB : ∀ k, M ≤ k → B k j = 0) :
    infMul A B i j = ∑ k ∈ range M, A i k * B k j := by
  unfold infMul; rw [finsum_eq_sum_of_support_subset]; intro k hk
  simp only [Function.mem_support, mem_coe, mem_range] at hk ⊢
  by_contra! hle; exact hk (by rw [hB k hle, mul_zero])

/-- Finite-sum formula for `infMul L B` when `L` is lower triangular. -/
theorem infMul_eq_sum_of_lower [NonUnitalNonAssocSemiring R]
    {L : ℕ → ℕ → R} (hL : IsInfLowerTriangular L) (B : ℕ → ℕ → R) (i j : ℕ) :
    infMul L B i j = ∑ k ∈ range (i + 1), L i k * B k j :=
  infMul_eq_sum_range_of_row_bound fun k hk ↦ hL i k (by omega)

/-- Finite-sum formula for `infMul A U` when `U` is upper triangular. -/
theorem infMul_eq_sum_of_upper [NonUnitalNonAssocSemiring R]
    (A : ℕ → ℕ → R) {U : ℕ → ℕ → R} (hU : IsInfUpperTriangular U) (i j : ℕ) :
    infMul A U i j = ∑ k ∈ range (j + 1), A i k * U k j :=
  infMul_eq_sum_range_of_col_bound fun k hk ↦ hU k j (by omega)

@[simp] theorem infOne_infMul [NonAssocSemiring R] (A : ℕ → ℕ → R) :
    infMul infOne A = A := by
  ext i j
  rw [infMul_eq_sum_range_of_row_bound (M := i + 1) (fun k hk ↦ infOne_apply_ne (by omega)),
    sum_eq_single i]
  · simp
  · intro k _ hk; simp [hk.symm]
  · intro hi; simp at hi

@[simp] theorem infMul_infOne [NonAssocSemiring R] (A : ℕ → ℕ → R) :
    infMul A infOne = A := by
  ext i j
  rw [infMul_eq_sum_range_of_col_bound (M := j + 1) (fun k hk ↦ infOne_apply_ne (by omega)),
    sum_eq_single j]
  · simp
  · intro k _ hk; simp [hk]
  · intro hj; simp at hj

@[simp] theorem infDiag_infMul [NonAssocSemiring R] (d : ℕ → R) (A : ℕ → ℕ → R) (i j : ℕ) :
    infMul (infDiag d) A i j = d i * A i j := by
  rw [infMul_eq_sum_range_of_row_bound (M := i + 1) (fun k hk ↦ infDiag_apply_ne d (by omega)),
    sum_eq_single i]
  · simp
  · intro k _ hk; simp [hk.symm]
  · intro hi; simp at hi

@[simp] theorem infMul_infDiag [NonAssocSemiring R] (A : ℕ → ℕ → R) (d : ℕ → R) (i j : ℕ) :
    infMul A (infDiag d) i j = A i j * d j := by
  rw [infMul_eq_sum_range_of_col_bound (M := j + 1) (fun k hk ↦ infDiag_apply_ne d (by omega)),
    sum_eq_single j]
  · simp
  · intro k _ hk; simp [hk]
  · intro hj; simp at hj

theorem IsInfRowBounded.infMul [NonUnitalNonAssocSemiring R] {A B : ℕ → ℕ → R}
    (hA : IsInfRowBounded A) (hB : IsInfRowBounded B) : IsInfRowBounded (infMul A B) := by
  intro i
  obtain ⟨M₁, hM₁⟩ := hA i
  choose N hN using fun k (_ : k ∈ range M₁) ↦ hB k
  let M₂ := (range M₁).attach.sup fun k ↦ N k.1 k.2
  refine ⟨M₂ + 1, fun j hj ↦ ?_⟩
  rw [infMul_eq_sum_range_of_row_bound hM₁]
  refine sum_eq_zero fun k hk ↦ ?_
  rw [hN k hk j (le_trans (le_sup (f := fun x : {x // x ∈ range M₁} ↦ N x.1 x.2)
    (mem_attach _ ⟨k, hk⟩)) (le_trans (Nat.le_succ _) hj)), mul_zero]

theorem IsInfColBounded.infMul [NonUnitalNonAssocSemiring R] {A B : ℕ → ℕ → R}
    (hA : IsInfColBounded A) (hB : IsInfColBounded B) : IsInfColBounded (infMul A B) := by
  intro j
  obtain ⟨M₁, hM₁⟩ := hB j
  choose N hN using fun k (_ : k ∈ range M₁) ↦ hA k
  let M₂ := (range M₁).attach.sup fun k ↦ N k.1 k.2
  refine ⟨M₂ + 1, fun i hi ↦ ?_⟩
  rw [infMul_eq_sum_range_of_col_bound hM₁]
  refine sum_eq_zero fun k hk ↦ ?_
  rw [hN k hk i (le_trans (le_sup (f := fun x : {x // x ∈ range M₁} ↦ N x.1 x.2)
    (mem_attach _ ⟨k, hk⟩)) (le_trans (Nat.le_succ _) hi)), zero_mul]

/-- Associativity of `infMul` when `A` and `B` are row-bounded. -/
theorem infMul_assoc_of_row_bounded [Semiring R] {A B : ℕ → ℕ → R}
    (hA : IsInfRowBounded A) (hB : IsInfRowBounded B) (C : ℕ → ℕ → R) :
    infMul (infMul A B) C = infMul A (infMul B C) := by
  ext i j
  obtain ⟨M₁, hM₁⟩ := hA i
  obtain ⟨M₂, hM₂⟩ := (hA.infMul hB) i
  choose N hN using fun k (_ : k ∈ range M₁) ↦ hB k
  let M₃ := max M₂ ((range M₁).attach.sup fun k ↦ N k.1 k.2) + 1
  rw [infMul_eq_sum_range_of_row_bound (M := M₃) (fun l hl ↦ hM₂ l (by omega)),
    infMul_eq_sum_range_of_row_bound hM₁]
  simp_rw [infMul_eq_sum_range_of_row_bound hM₁, sum_mul, mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [← mul_sum]
  congr 1; symm
  refine infMul_eq_sum_range_of_row_bound fun l hl ↦ hN k hk l (le_trans ?_ hl)
  exact le_trans (le_sup (f := fun x : {x // x ∈ range M₁} ↦ N x.1 x.2) (mem_attach _ ⟨k, hk⟩))
    (le_trans (le_max_right _ _) (Nat.le_succ _))

/-- Associativity of `infMul` when `B` and `C` are column-bounded. -/
theorem infMul_assoc_of_col_bounded [Semiring R] (A : ℕ → ℕ → R) {B C : ℕ → ℕ → R}
    (hB : IsInfColBounded B) (hC : IsInfColBounded C) :
    infMul (infMul A B) C = infMul A (infMul B C) := by
  ext i j
  obtain ⟨M₁, hM₁⟩ := hC j
  obtain ⟨M₂, hM₂⟩ := (hB.infMul hC) j
  choose N hN using fun l (_ : l ∈ range M₁) ↦ hB l
  let M₃ := max M₂ ((range M₁).attach.sup fun l ↦ N l.1 l.2) + 1
  rw [infMul_eq_sum_range_of_col_bound (M := M₃) (fun k hk ↦ hM₂ k (by omega)),
    infMul_eq_sum_range_of_col_bound hM₁]
  simp_rw [infMul_eq_sum_range_of_col_bound hM₁]
  have hlhs : ∑ l ∈ range M₁, infMul A B i l * C l j =
      ∑ l ∈ range M₁, (∑ k ∈ range M₃, A i k * B k l) * C l j := by
    refine sum_congr rfl fun l hl ↦ ?_
    rw [infMul_eq_sum_range_of_col_bound (M := M₃) fun k hk ↦ hN l hl k (le_trans ?_ hk)]
    exact le_trans (le_sup (f := fun x : {x // x ∈ range M₁} ↦ N x.1 x.2) (mem_attach _ ⟨l, hl⟩))
      (le_trans (le_max_right _ _) (Nat.le_succ _))
  rw [hlhs]
  simp_rw [sum_mul, mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun k _ ↦ (mul_sum ..).symm

/-- Associativity of `infMul` when `A` is row-bounded and `C` is column-bounded (for example
`L * M * U` with lower triangular `L` and upper triangular `U`). -/
theorem infMul_assoc_of_row_col_bounded [Semiring R] {A : ℕ → ℕ → R}
    (hA : IsInfRowBounded A) (B : ℕ → ℕ → R) {C : ℕ → ℕ → R} (hC : IsInfColBounded C) :
    infMul (infMul A B) C = infMul A (infMul B C) := by
  ext i j
  obtain ⟨M₁, hM₁⟩ := hA i
  obtain ⟨M₂, hM₂⟩ := hC j
  rw [infMul_eq_sum_range_of_col_bound hM₂, infMul_eq_sum_range_of_row_bound hM₁]
  simp_rw [infMul_eq_sum_range_of_row_bound hM₁, infMul_eq_sum_range_of_col_bound hM₂,
    sum_mul, mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ (mul_sum ..).symm

/-- Leading principal submatrix of `infMul L B` when `L` is lower triangular. -/
theorem leadingPrincipal_infMul_of_lower [Semiring R] {L : ℕ → ℕ → R}
    (hL : IsInfLowerTriangular L) (B : ℕ → ℕ → R) (N : ℕ) :
    leadingPrincipal (infMul L B) N = leadingPrincipal L N * leadingPrincipal B N := by
  ext i j
  simp only [leadingPrincipal_apply, Matrix.mul_apply,
    sum_fin_eq_sum_range (fun k : Fin N ↦ L i.val k.val * B k.val j.val)]
  have hsub : range (i.val + 1) ⊆ range N := range_mono (Nat.succ_le_of_lt i.isLt)
  rw [infMul_eq_sum_of_lower hL, ← sum_subset hsub]
  · refine sum_congr rfl fun k hk ↦ ?_
    rw [mem_range] at hk
    have hkN : k < N := by omega
    simp [hkN]
  · intro k hk hknot
    rw [mem_range] at hk hknot; simp [hk, hL i.val k (by omega)]

/-- Leading principal submatrix of `infMul A U` when `U` is upper triangular. -/
theorem leadingPrincipal_infMul_of_upper [Semiring R] (A : ℕ → ℕ → R)
    {U : ℕ → ℕ → R} (hU : IsInfUpperTriangular U) (N : ℕ) :
    leadingPrincipal (infMul A U) N = leadingPrincipal A N * leadingPrincipal U N := by
  ext i j
  simp only [leadingPrincipal_apply, Matrix.mul_apply,
    sum_fin_eq_sum_range (fun k : Fin N ↦ A i.val k.val * U k.val j.val)]
  have hsub : range (j.val + 1) ⊆ range N := range_mono (Nat.succ_le_of_lt j.isLt)
  rw [infMul_eq_sum_of_upper A hU, ← sum_subset hsub]
  · refine sum_congr rfl fun k hk ↦ ?_
    rw [mem_range] at hk
    have hkN : k < N := by omega
    simp [hkN]
  · intro k hk hknot
    rw [mem_range] at hk hknot; simp [hk, hU k j.val (by omega)]

end SemiInfiniteAlgebra

/-! ### 3. Triangular closure properties and explicit triangular inverses -/

section TriangularInverses

variable {R : Type*}

/-- Product of two lower triangular semi-infinite matrices is lower triangular. -/
theorem IsInfLowerTriangular.infMul [Semiring R] {L₁ L₂ : ℕ → ℕ → R}
    (h₁ : IsInfLowerTriangular L₁) (h₂ : IsInfLowerTriangular L₂) :
    IsInfLowerTriangular (Matrix.infMul L₁ L₂) := by
  intro i j hij
  rw [infMul_eq_sum_of_lower h₁]
  refine sum_eq_zero fun k hk ↦ ?_
  rw [mem_range] at hk; rw [h₂ k j (by omega), mul_zero]

/-- Product of two upper triangular semi-infinite matrices is upper triangular. -/
theorem IsInfUpperTriangular.infMul [Semiring R] {U₁ U₂ : ℕ → ℕ → R}
    (h₁ : IsInfUpperTriangular U₁) (h₂ : IsInfUpperTriangular U₂) :
    IsInfUpperTriangular (Matrix.infMul U₁ U₂) := by
  intro i j hij
  rw [infMul_eq_sum_of_upper U₁ h₂]
  refine sum_eq_zero fun k hk ↦ ?_
  rw [mem_range] at hk; rw [h₁ i k (by omega), zero_mul]

@[simp] theorem IsInfLowerTriangular.infMul_diag [Semiring R] {L₁ L₂ : ℕ → ℕ → R}
    (h₁ : IsInfLowerTriangular L₁) (h₂ : IsInfLowerTriangular L₂) (i : ℕ) :
    Matrix.infMul L₁ L₂ i i = L₁ i i * L₂ i i := by
  rw [infMul_eq_sum_of_lower h₁, sum_eq_single i]
  · intro k hk hki; rw [mem_range] at hk; rw [h₂ k i (by omega), mul_zero]
  · intro hi; simp at hi

@[simp] theorem IsInfUpperTriangular.infMul_diag [Semiring R] {U₁ U₂ : ℕ → ℕ → R}
    (h₁ : IsInfUpperTriangular U₁) (h₂ : IsInfUpperTriangular U₂) (i : ℕ) :
    Matrix.infMul U₁ U₂ i i = U₁ i i * U₂ i i := by
  rw [infMul_eq_sum_of_upper U₁ h₂, sum_eq_single i]
  · intro k hk hki; rw [mem_range] at hk; rw [h₁ i k (by omega), zero_mul]
  · intro hi; simp at hi

/-- Product of two unit lower triangular semi-infinite matrices is unit lower triangular. -/
theorem IsInfUnitLowerTriangular.infMul [Semiring R] {L₁ L₂ : ℕ → ℕ → R}
    (h₁ : IsInfUnitLowerTriangular L₁) (h₂ : IsInfUnitLowerTriangular L₂) :
    IsInfUnitLowerTriangular (Matrix.infMul L₁ L₂) :=
  ⟨h₁.1.infMul h₂.1, fun i ↦ by rw [h₁.1.infMul_diag h₂.1, h₁.2, h₂.2, mul_one]⟩

/-- Product of two unit upper triangular semi-infinite matrices is unit upper triangular. -/
theorem IsInfUnitUpperTriangular.infMul [Semiring R] {U₁ U₂ : ℕ → ℕ → R}
    (h₁ : IsInfUnitUpperTriangular U₁) (h₂ : IsInfUnitUpperTriangular U₂) :
    IsInfUnitUpperTriangular (Matrix.infMul U₁ U₂) :=
  ⟨h₁.1.infMul h₂.1, fun i ↦ by rw [h₁.1.infMul_diag h₂.1, h₁.2, h₂.2, mul_one]⟩

private lemma sum_range_split {M : Type*} [AddCommMonoid M] (f : ℕ → M) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ range b, f k = (∑ k ∈ range a, f k) + ∑ k ∈ Ico a b, f k := by
  simp only [range_eq_Ico]
  rw [← sum_union (disjoint_left.mpr fun x hx1 hx2 ↦ by simp only [mem_Ico] at hx1 hx2; omega),
    Ico_union_Ico_eq_Ico (Nat.zero_le a) hab]

/-- Recursive two-sided inverse of a lower triangular semi-infinite matrix `L : ℕ → ℕ → K` over a
division ring `K` with nonzero diagonal entries. -/
noncomputable def infLowerInv {K : Type*} [DivisionRing K] (L : ℕ → ℕ → K) (i j : ℕ) : K :=
  if i < j then 0
  else if i = j then (L i i)⁻¹
  else -(L i i)⁻¹ * ∑ k ∈ (Ico j i).attach, L i k.1 * infLowerInv L k.1 j
termination_by i
decreasing_by
  exact (mem_Ico.mp k.2).2

theorem infLowerInv_of_lt {K : Type*} [DivisionRing K] (L : ℕ → ℕ → K) {i j : ℕ} (h : i < j) :
    infLowerInv L i j = 0 := by
  rw [infLowerInv]; simp only [h, ↓reduceIte]

theorem infLowerInv_isInfLowerTriangular {K : Type*} [DivisionRing K] (L : ℕ → ℕ → K) :
    IsInfLowerTriangular (infLowerInv L) :=
  fun _ _ h ↦ infLowerInv_of_lt L h

@[simp] theorem infLowerInv_diag {K : Type*} [DivisionRing K] (L : ℕ → ℕ → K) (i : ℕ) :
    infLowerInv L i i = (L i i)⁻¹ := by
  rw [infLowerInv]; simp only [lt_irrefl i, ↓reduceIte]

theorem infLowerInv_of_gt {K : Type*} [DivisionRing K] (L : ℕ → ℕ → K) {i j : ℕ} (h : j < i) :
    infLowerInv L i j = -(L i i)⁻¹ * ∑ k ∈ Ico j i, L i k * infLowerInv L k j := by
  rw [infLowerInv]
  simp only [show ¬ i < j by omega, show ¬ i = j by omega, ↓reduceIte,
    sum_attach (Ico j i) (fun k ↦ L i k * infLowerInv L k j)]

/-- Right inverse identity `L * L⁻¹ = I` for lower triangular matrices with nonzero diagonal. -/
theorem infMul_infLowerInv {K : Type*} [DivisionRing K] {L : ℕ → ℕ → K}
    (hL : IsInfLowerTriangular L) (hdiag : ∀ i, L i i ≠ 0) :
    Matrix.infMul L (infLowerInv L) = infOne := by
  ext i j
  rw [infMul_eq_sum_of_lower hL]
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [infOne_apply_ne hij.ne]
    refine sum_eq_zero fun k hk ↦ ?_
    rw [mem_range] at hk; rw [infLowerInv_of_lt L (by omega), mul_zero]
  · rw [infOne_apply_eq, sum_eq_single i]
    · rw [infLowerInv_diag, mul_inv_cancel₀ (hdiag i)]
    · intro k hk hki; rw [mem_range] at hk; rw [infLowerInv_of_lt L (by omega), mul_zero]
    · intro hi; simp at hi
  · rw [infOne_apply_ne hij.ne', sum_range_succ, sum_range_split _ hij.le]
    have hzero : ∑ k ∈ range j, L i k * infLowerInv L k j = 0 := by
      refine sum_eq_zero fun k hk ↦ ?_
      rw [mem_range] at hk; rw [infLowerInv_of_lt L hk, mul_zero]
    rw [hzero, zero_add, infLowerInv_of_gt L hij, neg_mul, mul_neg, ← mul_assoc,
      mul_inv_cancel₀ (hdiag i), one_mul, add_neg_cancel]

/-- Involution `(L⁻¹)⁻¹ = L` for lower triangular matrices with nonzero diagonal. -/
theorem infLowerInv_infLowerInv {K : Type*} [DivisionRing K] {L : ℕ → ℕ → K}
    (hL : IsInfLowerTriangular L) (hdiag : ∀ i, L i i ≠ 0) :
    infLowerInv (infLowerInv L) = L := by
  have h1 := infMul_infLowerInv hL hdiag
  have h2 := infMul_infLowerInv (infLowerInv_isInfLowerTriangular L)
    (fun i ↦ by rw [infLowerInv_diag]; exact inv_ne_zero (hdiag i))
  calc
    infLowerInv (infLowerInv L)
      = Matrix.infMul infOne (infLowerInv (infLowerInv L)) := (infOne_infMul _).symm
    _ = Matrix.infMul (Matrix.infMul L (infLowerInv L)) (infLowerInv (infLowerInv L)) := by rw [h1]
    _ = Matrix.infMul L (Matrix.infMul (infLowerInv L) (infLowerInv (infLowerInv L))) :=
        infMul_assoc_of_row_bounded hL.isInfRowBounded
          (infLowerInv_isInfLowerTriangular L).isInfRowBounded _
    _ = Matrix.infMul L infOne := by rw [h2]
    _ = L := infMul_infOne L

/-- Left inverse identity `L⁻¹ * L = I` for lower triangular matrices with nonzero diagonal. -/
theorem infLowerInv_infMul {K : Type*} [DivisionRing K] {L : ℕ → ℕ → K}
    (hL : IsInfLowerTriangular L) (hdiag : ∀ i, L i i ≠ 0) :
    Matrix.infMul (infLowerInv L) L = infOne := by
  have h2 := infMul_infLowerInv (infLowerInv_isInfLowerTriangular L)
    (fun i ↦ by rw [infLowerInv_diag]; exact inv_ne_zero (hdiag i))
  rwa [infLowerInv_infLowerInv hL hdiag] at h2

theorem IsInfUnitLowerTriangular.infLowerInv {K : Type*} [DivisionRing K] {L : ℕ → ℕ → K}
    (hL : IsInfUnitLowerTriangular L) : IsInfUnitLowerTriangular (infLowerInv L) :=
  ⟨infLowerInv_isInfLowerTriangular L, fun i ↦ by rw [infLowerInv_diag, hL.2, inv_one]⟩

theorem IsInfUnitLowerTriangular.infLowerInv_subdiag {K : Type*} [DivisionRing K] {L : ℕ → ℕ → K}
    (hL : IsInfUnitLowerTriangular L) (n : ℕ) :
    Matrix.infLowerInv L (n + 1) n = -L (n + 1) n := by
  rw [infLowerInv_of_gt L (Nat.lt_succ_self n), hL.2, inv_one,
    Nat.Ico_succ_singleton, sum_singleton, infLowerInv_diag, hL.2, inv_one, mul_one,
    neg_mul, one_mul]

/-- Recursive two-sided inverse of an upper triangular semi-infinite matrix `U : ℕ → ℕ → K` over a
division ring `K` with nonzero diagonal entries. -/
noncomputable def infUpperInv {K : Type*} [DivisionRing K] (U : ℕ → ℕ → K) (i j : ℕ) : K :=
  if j < i then 0
  else if i = j then (U j j)⁻¹
  else -(∑ k ∈ (Ico i j).attach, infUpperInv U i k.1 * U k.1 j) * (U j j)⁻¹
termination_by j
decreasing_by
  exact (mem_Ico.mp k.2).2

theorem infUpperInv_of_gt {K : Type*} [DivisionRing K] (U : ℕ → ℕ → K) {i j : ℕ} (h : j < i) :
    infUpperInv U i j = 0 := by
  rw [infUpperInv]; simp only [h, ↓reduceIte]

theorem infUpperInv_isInfUpperTriangular {K : Type*} [DivisionRing K] (U : ℕ → ℕ → K) :
    IsInfUpperTriangular (infUpperInv U) :=
  fun _ _ h ↦ infUpperInv_of_gt U h

@[simp] theorem infUpperInv_diag {K : Type*} [DivisionRing K] (U : ℕ → ℕ → K) (i : ℕ) :
    infUpperInv U i i = (U i i)⁻¹ := by
  rw [infUpperInv]; simp only [lt_irrefl i, ↓reduceIte]

theorem infUpperInv_of_lt {K : Type*} [DivisionRing K] (U : ℕ → ℕ → K) {i j : ℕ} (h : i < j) :
    infUpperInv U i j = -(∑ k ∈ Ico i j, infUpperInv U i k * U k j) * (U j j)⁻¹ := by
  rw [infUpperInv]
  simp only [show ¬ j < i by omega, show ¬ i = j by omega, ↓reduceIte,
    sum_attach (Ico i j) (fun k ↦ infUpperInv U i k * U k j)]

/-- Left inverse identity `U⁻¹ * U = I` for upper triangular matrices with nonzero diagonal. -/
theorem infUpperInv_infMul {K : Type*} [DivisionRing K] {U : ℕ → ℕ → K}
    (hU : IsInfUpperTriangular U) (hdiag : ∀ i, U i i ≠ 0) :
    Matrix.infMul (infUpperInv U) U = infOne := by
  ext i j
  rw [infMul_eq_sum_of_upper _ hU]
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [infOne_apply_ne hij.ne, sum_range_succ, sum_range_split _ hij.le]
    have hzero : ∑ k ∈ range i, infUpperInv U i k * U k j = 0 := by
      refine sum_eq_zero fun k hk ↦ ?_
      rw [mem_range] at hk; rw [infUpperInv_of_gt U hk, zero_mul]
    rw [hzero, zero_add, infUpperInv_of_lt U hij, mul_assoc,
      inv_mul_cancel₀ (hdiag j), mul_one, add_neg_cancel]
  · rw [infOne_apply_eq, sum_eq_single i]
    · rw [infUpperInv_diag, inv_mul_cancel₀ (hdiag i)]
    · intro k hk hki; rw [mem_range] at hk; rw [infUpperInv_of_gt U (by omega), zero_mul]
    · intro hi; simp at hi
  · rw [infOne_apply_ne hij.ne']
    refine sum_eq_zero fun k hk ↦ ?_
    rw [mem_range] at hk; rw [infUpperInv_of_gt U (by omega), zero_mul]

/-- Involution `(U⁻¹)⁻¹ = U` for upper triangular matrices with nonzero diagonal. -/
theorem infUpperInv_infUpperInv {K : Type*} [DivisionRing K] {U : ℕ → ℕ → K}
    (hU : IsInfUpperTriangular U) (hdiag : ∀ i, U i i ≠ 0) :
    infUpperInv (infUpperInv U) = U := by
  have h1 := infUpperInv_infMul hU hdiag
  have h2 := infUpperInv_infMul (infUpperInv_isInfUpperTriangular U)
    (fun i ↦ by rw [infUpperInv_diag]; exact inv_ne_zero (hdiag i))
  calc
    infUpperInv (infUpperInv U)
      = Matrix.infMul (infUpperInv (infUpperInv U)) infOne := (infMul_infOne _).symm
    _ = Matrix.infMul (infUpperInv (infUpperInv U)) (Matrix.infMul (infUpperInv U) U) := by rw [h1]
    _ = Matrix.infMul (Matrix.infMul (infUpperInv (infUpperInv U)) (infUpperInv U)) U :=
        (infMul_assoc_of_col_bounded _ (infUpperInv_isInfUpperTriangular U).isInfColBounded
          hU.isInfColBounded).symm
    _ = Matrix.infMul infOne U := by rw [h2]
    _ = U := infOne_infMul U

/-- Right inverse identity `U * U⁻¹ = I` for upper triangular matrices with nonzero diagonal. -/
theorem infMul_infUpperInv {K : Type*} [DivisionRing K] {U : ℕ → ℕ → K}
    (hU : IsInfUpperTriangular U) (hdiag : ∀ i, U i i ≠ 0) :
    Matrix.infMul U (infUpperInv U) = infOne := by
  have h2 := infUpperInv_infMul (infUpperInv_isInfUpperTriangular U)
    (fun i ↦ by rw [infUpperInv_diag]; exact inv_ne_zero (hdiag i))
  rwa [infUpperInv_infUpperInv hU hdiag] at h2

theorem IsInfUnitUpperTriangular.infUpperInv {K : Type*} [DivisionRing K] {U : ℕ → ℕ → K}
    (hU : IsInfUnitUpperTriangular U) : IsInfUnitUpperTriangular (infUpperInv U) :=
  ⟨infUpperInv_isInfUpperTriangular U, fun i ↦ by rw [infUpperInv_diag, hU.2, inv_one]⟩

theorem IsInfUnitUpperTriangular.infUpperInv_superdiag {K : Type*} [DivisionRing K] {U : ℕ → ℕ → K}
    (hU : IsInfUnitUpperTriangular U) (n : ℕ) :
    Matrix.infUpperInv U n (n + 1) = -U n (n + 1) := by
  rw [infUpperInv_of_lt U (Nat.lt_succ_self n), hU.2, inv_one,
    Nat.Ico_succ_singleton, sum_singleton, infUpperInv_diag, hU.2, inv_one, one_mul, mul_one]

end TriangularInverses

/-! ### 4. Gauss–Borel factorization over a field -/

section GaussBorel

variable {K : Type*} [Field K]

/-- A semi-infinite matrix `M : ℕ → ℕ → K` admits a *Gauss–Borel factorization* if every leading
`N × N` principal submatrix is nonsingular. -/
def HasGaussBorel (M : ℕ → ℕ → K) : Prop :=
  ∀ N : ℕ, (leadingPrincipal M N).det ≠ 0

private def IsFinUnitLower {N : ℕ} (A : Matrix (Fin N) (Fin N) K) : Prop :=
  (∀ i j : Fin N, i < j → A i j = 0) ∧ (∀ i : Fin N, A i i = 1)

private def IsFinUnitUpper {N : ℕ} (A : Matrix (Fin N) (Fin N) K) : Prop :=
  (∀ i j : Fin N, j < i → A i j = 0) ∧ (∀ i : Fin N, A i i = 1)

private lemma det_of_finLower {N : ℕ} (A : Matrix (Fin N) (Fin N) K)
    (hA : ∀ i j : Fin N, i < j → A i j = 0) : A.det = ∏ i : Fin N, A i i := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    have hrest : ∑ i : Fin n, (-1) ^ i.succ.val * A 0 i.succ *
        (A.submatrix Fin.succ i.succ.succAbove).det = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [hA 0 i.succ (Fin.succ_pos i), mul_zero, zero_mul]
    rw [hrest, add_zero, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, Fin.prod_univ_succ]
    congr 1
    exact ih (A.submatrix Fin.succ Fin.succ) fun i j hij ↦
      hA i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)

private lemma det_of_finUpper {N : ℕ} (A : Matrix (Fin N) (Fin N) K)
    (hA : ∀ i j : Fin N, j < i → A i j = 0) : A.det = ∏ i : Fin N, A i i := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have hrest : ∑ i : Fin n, (-1) ^ i.succ.val * A i.succ 0 *
        (A.submatrix i.succ.succAbove Fin.succ).det = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [hA i.succ 0 (Fin.succ_pos i), mul_zero, zero_mul]
    rw [hrest, add_zero, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, Fin.prod_univ_succ]
    congr 1
    exact ih (A.submatrix Fin.succ Fin.succ) fun i j hij ↦
      hA i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)

private def solveLRow {n : ℕ} (M : ℕ → ℕ → K)
    (d₀ : Fin n → K) (U₀ : Matrix (Fin n) (Fin n) K) (j : ℕ) : K :=
  if hj : j < n then
    (M n j - ∑ k ∈ (Finset.range j).attach,
      solveLRow M d₀ U₀ k.1 * d₀ ⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩ *
        U₀ ⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩ ⟨j, hj⟩) * (d₀ ⟨j, hj⟩)⁻¹
  else 0
termination_by j
decreasing_by
  exact Finset.mem_range.mp k.2

private lemma solveLRow_spec {n : ℕ} (M : ℕ → ℕ → K)
    (d₀ : Fin n → K) (U₀ : Matrix (Fin n) (Fin n) K) (j : Fin n) :
    solveLRow M d₀ U₀ j.val =
      (M n j.val - ∑ k ∈ Finset.range j.val,
        if hk : k < n then solveLRow M d₀ U₀ k * d₀ ⟨k, hk⟩ * U₀ ⟨k, hk⟩ j else 0) *
      (d₀ j)⁻¹ := by
  rw [solveLRow]; simp only [j.isLt, ↓reduceDIte]
  rw [← Finset.sum_attach (Finset.range j.val)
    (fun k ↦ if hk : k < n then solveLRow M d₀ U₀ k * d₀ ⟨k, hk⟩ * U₀ ⟨k, hk⟩ j else 0)]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : k.1 < n := by have := Finset.mem_range.mp k.2; omega
  simp [hk]

private lemma sum_fin_of_upper {n : ℕ} (r : ℕ → K) (d₀ : Fin n → K)
    {U₀ : Matrix (Fin n) (Fin n) K} (hU₀ : IsFinUnitUpper U₀) (j : Fin n) :
    ∑ k : Fin n, r k.val * d₀ k * U₀ k j =
      (∑ k ∈ Finset.range j.val,
        if hk : k < n then r k * d₀ ⟨k, hk⟩ * U₀ ⟨k, hk⟩ j else 0) + r j.val * d₀ j := by
  rw [Finset.sum_fin_eq_sum_range, sum_range_split _ (Nat.succ_le_of_lt j.isLt),
    Finset.sum_range_succ]
  have hzero : ∑ k ∈ Finset.Ico (j.val + 1) n,
      (if hk : k < n then r k * d₀ ⟨k, hk⟩ * U₀ ⟨k, hk⟩ j else 0) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    simp only [Finset.mem_Ico] at hk
    simp only [hk.2, ↓reduceDIte, hU₀.1 ⟨k, hk.2⟩ j hk.1, mul_zero]
  rw [hzero, add_zero]
  simp only [j.isLt, ↓reduceDIte, hU₀.2 j, mul_one]

private lemma sum_fin_of_lower {n : ℕ} {L₀ : Matrix (Fin n) (Fin n) K}
    (hL₀ : IsFinUnitLower L₀) (d₀ : Fin n → K) (c : ℕ → K) (i : Fin n) :
    ∑ k : Fin n, L₀ i k * d₀ k * c k.val =
      (∑ k ∈ Finset.range i.val,
        if hk : k < n then L₀ i ⟨k, hk⟩ * d₀ ⟨k, hk⟩ * c k else 0) + d₀ i * c i.val := by
  rw [Finset.sum_fin_eq_sum_range, sum_range_split _ (Nat.succ_le_of_lt i.isLt),
    Finset.sum_range_succ]
  have hzero : ∑ k ∈ Finset.Ico (i.val + 1) n,
      (if hk : k < n then L₀ i ⟨k, hk⟩ * d₀ ⟨k, hk⟩ * c k else 0) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    simp only [Finset.mem_Ico] at hk
    simp only [hk.2, ↓reduceDIte, hL₀.1 i ⟨k, hk.2⟩ hk.1, zero_mul]
  rw [hzero, add_zero]
  simp only [i.isLt, ↓reduceDIte, hL₀.2 i, one_mul]

private lemma solveLRow_mul_eq {n : ℕ} (M : ℕ → ℕ → K)
    {d₀ : Fin n → K} (hd₀ : ∀ i, d₀ i ≠ 0) {U₀ : Matrix (Fin n) (Fin n) K}
    (hU₀ : IsFinUnitUpper U₀) (j : Fin n) :
    ∑ k : Fin n, solveLRow M d₀ U₀ k.val * d₀ k * U₀ k j = M n j.val := by
  rw [sum_fin_of_upper _ d₀ hU₀ j, solveLRow_spec, mul_assoc, inv_mul_cancel₀ (hd₀ j),
    mul_one, add_sub_cancel]

private lemma solveLRow_unique {n : ℕ} (M : ℕ → ℕ → K)
    {d₀ : Fin n → K} (hd₀ : ∀ i, d₀ i ≠ 0) {U₀ : Matrix (Fin n) (Fin n) K}
    (hU₀ : IsFinUnitUpper U₀) (r : Fin n → K)
    (hr : ∀ j : Fin n, ∑ k : Fin n, r k * d₀ k * U₀ k j = M n j.val) :
    r = fun j ↦ solveLRow M d₀ U₀ j.val := by
  ext ⟨j, hj⟩
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have h1 : ∑ k : Fin n, (if hk : k.val < n then r ⟨k.val, hk⟩ else 0) * d₀ k * U₀ k ⟨j, hj⟩ =
        M n j := by simpa using hr ⟨j, hj⟩
    rw [sum_fin_of_upper (fun k ↦ if hk : k < n then r ⟨k, hk⟩ else 0) d₀ hU₀ ⟨j, hj⟩] at h1
    simp only [hj, ↓reduceDIte] at h1
    have hsum : ∑ k ∈ range j,
        (if hk : k < n then (if hk' : k < n then r ⟨k, hk'⟩ else 0) * d₀ ⟨k, hk⟩ *
          U₀ ⟨k, hk⟩ ⟨j, hj⟩ else 0) =
        ∑ k ∈ range j,
          if hk : k < n then solveLRow M d₀ U₀ k * d₀ ⟨k, hk⟩ * U₀ ⟨k, hk⟩ ⟨j, hj⟩ else 0 := by
      refine sum_congr rfl fun k hk ↦ ?_
      rw [mem_range] at hk; have hkn : k < n := by omega
      simp only [hkn, ↓reduceDIte, ih k hk hkn]
    rw [solveLRow_spec, ← hsum, ← h1, add_sub_cancel_left, mul_assoc,
      mul_inv_cancel₀ (hd₀ ⟨j, hj⟩), mul_one]

private def solveUCol {n : ℕ} (M : ℕ → ℕ → K) (L₀ : Matrix (Fin n) (Fin n) K)
    (d₀ : Fin n → K) (i : ℕ) : K :=
  if hi : i < n then
    (d₀ ⟨i, hi⟩)⁻¹ * (M i n - ∑ k ∈ (range i).attach,
      L₀ ⟨i, hi⟩ ⟨k.1, by have := mem_range.mp k.2; omega⟩ *
        d₀ ⟨k.1, by have := mem_range.mp k.2; omega⟩ * solveUCol M L₀ d₀ k.1)
  else 0
termination_by i
decreasing_by
  exact mem_range.mp k.2

private lemma solveUCol_spec {n : ℕ} (M : ℕ → ℕ → K) (L₀ : Matrix (Fin n) (Fin n) K)
    (d₀ : Fin n → K) (i : Fin n) :
    solveUCol M L₀ d₀ i.val =
      (d₀ i)⁻¹ * (M i.val n - ∑ k ∈ range i.val,
        if hk : k < n then L₀ i ⟨k, hk⟩ * d₀ ⟨k, hk⟩ * solveUCol M L₀ d₀ k else 0) := by
  rw [solveUCol]; simp only [i.isLt, ↓reduceDIte]
  rw [← sum_attach (range i.val)
    (fun k ↦ if hk : k < n then L₀ i ⟨k, hk⟩ * d₀ ⟨k, hk⟩ * solveUCol M L₀ d₀ k else 0)]
  congr 2; refine sum_congr rfl fun k _ ↦ ?_
  have hk : k.1 < n := by have := mem_range.mp k.2; omega
  simp [hk]

private lemma solveUCol_mul_eq {n : ℕ} (M : ℕ → ℕ → K) {L₀ : Matrix (Fin n) (Fin n) K}
    (hL₀ : IsFinUnitLower L₀) {d₀ : Fin n → K} (hd₀ : ∀ i, d₀ i ≠ 0) (i : Fin n) :
    ∑ k : Fin n, L₀ i k * d₀ k * solveUCol M L₀ d₀ k.val = M i.val n := by
  rw [sum_fin_of_lower hL₀ d₀ _ i, solveUCol_spec, ← mul_assoc, mul_inv_cancel₀ (hd₀ i),
    one_mul, add_sub_cancel]

private lemma solveUCol_unique {n : ℕ} (M : ℕ → ℕ → K) {L₀ : Matrix (Fin n) (Fin n) K}
    (hL₀ : IsFinUnitLower L₀) {d₀ : Fin n → K} (hd₀ : ∀ i, d₀ i ≠ 0) (c : Fin n → K)
    (hc : ∀ i : Fin n, ∑ k : Fin n, L₀ i k * d₀ k * c k = M i.val n) :
    c = fun i ↦ solveUCol M L₀ d₀ i.val := by
  ext ⟨i, hi⟩
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have h1 : ∑ k : Fin n, L₀ ⟨i, hi⟩ k * d₀ k * (if hk : k.val < n then c ⟨k.val, hk⟩ else 0) =
        M i n := by simpa using hc ⟨i, hi⟩
    rw [sum_fin_of_lower hL₀ d₀ (fun k ↦ if hk : k < n then c ⟨k, hk⟩ else 0) ⟨i, hi⟩] at h1
    simp only [hi, ↓reduceDIte] at h1
    have hsum : ∑ k ∈ range i,
        (if hk : k < n then L₀ ⟨i, hi⟩ ⟨k, hk⟩ * d₀ ⟨k, hk⟩ *
          (if hk' : k < n then c ⟨k, hk'⟩ else 0) else 0) =
        ∑ k ∈ range i,
          if hk : k < n then L₀ ⟨i, hi⟩ ⟨k, hk⟩ * d₀ ⟨k, hk⟩ * solveUCol M L₀ d₀ k else 0 := by
      refine sum_congr rfl fun k hk ↦ ?_
      rw [mem_range] at hk; have hkn : k < n := by omega
      simp only [hkn, ↓reduceDIte, ih k hk hkn]
    rw [solveUCol_spec, ← hsum, ← h1, add_sub_cancel_left, ← mul_assoc,
      inv_mul_cancel₀ (hd₀ ⟨i, hi⟩), one_mul]

private def extendFinLower {n : ℕ} (L₀ : Matrix (Fin n) (Fin n) K) (lrow : Fin n → K) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Fin.lastCases (Fin.lastCases 1 lrow) (fun i ↦ Fin.lastCases 0 (fun j ↦ L₀ i j))

private def extendFinUpper {n : ℕ} (U₀ : Matrix (Fin n) (Fin n) K) (ucol : Fin n → K) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Fin.lastCases (Fin.lastCases 1 (fun _ ↦ 0)) (fun i ↦ Fin.lastCases (ucol i) (fun j ↦ U₀ i j))

private lemma extendFinLower_isFinUnitLower {n : ℕ} {L₀ : Matrix (Fin n) (Fin n) K}
    (hL₀ : IsFinUnitLower L₀) (lrow : Fin n → K) :
    IsFinUnitLower (extendFinLower L₀ lrow) := by
  refine ⟨fun a b hab ↦ ?_, fun a ↦ ?_⟩
  · revert b; induction a using Fin.lastCases with
    | last => intro b hab; exact absurd hab (not_lt_of_ge (Fin.le_last b))
    | cast i => intro b hab; induction b using Fin.lastCases with
      | last => simp [extendFinLower]
      | cast j => simp only [extendFinLower, Fin.lastCases_castSucc]
                  exact hL₀.1 i j (Fin.castSucc_lt_castSucc_iff.mp hab)
  · induction a using Fin.lastCases <;> simp [extendFinLower, hL₀.2]

private lemma extendFinUpper_isFinUnitUpper {n : ℕ} {U₀ : Matrix (Fin n) (Fin n) K}
    (hU₀ : IsFinUnitUpper U₀) (ucol : Fin n → K) :
    IsFinUnitUpper (extendFinUpper U₀ ucol) := by
  refine ⟨fun a b hab ↦ ?_, fun a ↦ ?_⟩
  · revert b; induction a using Fin.lastCases with
    | last => intro b hab; induction b using Fin.lastCases with
      | last => exact absurd hab (lt_irrefl _)
      | cast j => simp [extendFinUpper]
    | cast i => intro b hab; induction b using Fin.lastCases with
      | last => exact absurd hab (not_lt_of_ge (Fin.le_last _))
      | cast j => simp only [extendFinUpper, Fin.lastCases_castSucc]
                  exact hU₀.1 i j (Fin.castSucc_lt_castSucc_iff.mp hab)
  · induction a using Fin.lastCases <;> simp [extendFinUpper, hU₀.2]

private lemma ldu_apply {N : ℕ} (L : Matrix (Fin N) (Fin N) K) (d : Fin N → K)
    (U : Matrix (Fin N) (Fin N) K) (a b : Fin N) :
    (L * Matrix.diagonal d * U) a b = ∑ k : Fin N, L a k * d k * U k b := by
  simp [Matrix.mul_apply, Matrix.diagonal]

private lemma extendFin_mul_eq {n : ℕ} (M : ℕ → ℕ → K)
    {L₀ : Matrix (Fin n) (Fin n) K} (hL₀ : IsFinUnitLower L₀)
    {d₀ : Fin n → K} (hd₀ : ∀ i, d₀ i ≠ 0)
    {U₀ : Matrix (Fin n) (Fin n) K} (hU₀ : IsFinUnitUpper U₀)
    (hM₀ : leadingPrincipal M n = L₀ * Matrix.diagonal d₀ * U₀) :
    let lrow : Fin n → K := fun j ↦ solveLRow M d₀ U₀ j.val
    let ucol : Fin n → K := fun i ↦ solveUCol M L₀ d₀ i.val
    let dn := M n n - ∑ k : Fin n, lrow k * d₀ k * ucol k
    leadingPrincipal M (n + 1) =
      extendFinLower L₀ lrow * Matrix.diagonal (Fin.lastCases dn d₀) * extendFinUpper U₀ ucol := by
  intro lrow ucol dn
  ext a b
  rw [ldu_apply, Fin.sum_univ_castSucc]
  revert b; induction a using Fin.lastCases with
  | last => intro b; induction b using Fin.lastCases with
    | last =>
      simp only [leadingPrincipal_apply, Fin.val_last, extendFinLower, extendFinUpper,
        Fin.lastCases_last, Fin.lastCases_castSucc, mul_one, one_mul]
      dsimp only [dn]; ring
    | cast j =>
      simp only [leadingPrincipal_apply, Fin.val_last, Fin.val_castSucc, extendFinLower,
        extendFinUpper, Fin.lastCases_last, Fin.lastCases_castSucc, mul_zero, add_zero]
      exact (solveLRow_mul_eq M hd₀ hU₀ j).symm
  | cast i => intro b; induction b using Fin.lastCases with
    | last =>
      simp only [leadingPrincipal_apply, Fin.val_castSucc, Fin.val_last, extendFinLower,
        extendFinUpper, Fin.lastCases_castSucc, Fin.lastCases_last, zero_mul, add_zero]
      exact (solveUCol_mul_eq M hL₀ hd₀ i).symm
    | cast j =>
      have hij := congr_fun (congr_fun hM₀ i) j
      rw [leadingPrincipal_apply, ldu_apply] at hij
      simp only [leadingPrincipal_apply, Fin.val_castSucc, extendFinLower, extendFinUpper,
        Fin.lastCases_castSucc, Fin.lastCases_last, zero_mul, add_zero]
      exact hij

private lemma finite_gaussBorel_existsUnique {M : ℕ → ℕ → K} (hM : HasGaussBorel M) (N : ℕ) :
    ∃ (Linv Uinv : Matrix (Fin N) (Fin N) K) (d : Fin N → K),
      IsFinUnitLower Linv ∧ IsFinUnitUpper Uinv ∧ (∀ i : Fin N, d i ≠ 0) ∧
      leadingPrincipal M N = Linv * Matrix.diagonal d * Uinv ∧
      ∀ (Linv' Uinv' : Matrix (Fin N) (Fin N) K) (d' : Fin N → K),
        IsFinUnitLower Linv' → IsFinUnitUpper Uinv' → (∀ i : Fin N, d' i ≠ 0) →
        leadingPrincipal M N = Linv' * Matrix.diagonal d' * Uinv' →
        Linv' = Linv ∧ d' = d ∧ Uinv' = Uinv := by
  induction N with
  | zero =>
    refine ⟨1, 1, Fin.elim0, ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩,
      ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩, fun i ↦ Fin.elim0 i, by ext i; exact Fin.elim0 i,
      fun _ _ _ _ _ _ _ ↦ ⟨by ext i; exact Fin.elim0 i, by ext i; exact Fin.elim0 i,
        by ext i; exact Fin.elim0 i⟩⟩
  | succ n ih =>
    obtain ⟨L₀, U₀, d₀, hL₀, hU₀, hd₀, hM₀, huniq₀⟩ := ih
    let lrow : Fin n → K := fun j ↦ solveLRow M d₀ U₀ j.val
    let ucol : Fin n → K := fun i ↦ solveUCol M L₀ d₀ i.val
    let dn := M n n - ∑ k : Fin n, lrow k * d₀ k * ucol k
    let L₁ := extendFinLower L₀ lrow
    let d₁ : Fin (n + 1) → K := Fin.lastCases dn d₀
    let U₁ := extendFinUpper U₀ ucol
    have hL₁ : IsFinUnitLower L₁ := extendFinLower_isFinUnitLower hL₀ lrow
    have hU₁ : IsFinUnitUpper U₁ := extendFinUpper_isFinUnitUpper hU₀ ucol
    have hM₁ : leadingPrincipal M (n + 1) = L₁ * Matrix.diagonal d₁ * U₁ :=
      extendFin_mul_eq M hL₀ hd₀ hU₀ hM₀
    have hdn : dn ≠ 0 := by
      intro hdn0
      have hdet := congr_arg Matrix.det hM₁
      rw [Matrix.det_mul, Matrix.det_mul, det_of_finLower L₁ hL₁.1,
        det_of_finUpper U₁ hU₁.1, Matrix.det_diagonal] at hdet
      simp only [hL₁.2, hU₁.2, prod_const_one, mul_one] at hdet
      have hprod : ∏ i : Fin (n + 1), d₁ i = (∏ i : Fin n, d₀ i) * dn := by
        rw [Fin.prod_univ_castSucc]; simp [d₁]
      rw [hprod, hdn0, mul_zero, one_mul] at hdet
      exact hM (n + 1) hdet
    have hd₁ : ∀ i : Fin (n + 1), d₁ i ≠ 0 := by
      intro i; induction i using Fin.lastCases with
      | last => simpa [d₁] using hdn
      | cast i => simpa [d₁] using hd₀ i
    refine ⟨L₁, U₁, d₁, hL₁, hU₁, hd₁, hM₁, ?_⟩
    intro L' U' d' hL' hU' hd' hM'
    have hM'_ab : ∀ a b : Fin (n + 1), M a.val b.val = ∑ k : Fin (n + 1), L' a k * d' k * U' k b :=
      fun a b ↦ by simpa [leadingPrincipal_apply, ldu_apply] using congr_fun (congr_fun hM' a) b
    let L'₀ : Matrix (Fin n) (Fin n) K := fun i j ↦ L' i.castSucc j.castSucc
    let d'₀ : Fin n → K := fun i ↦ d' i.castSucc
    let U'₀ : Matrix (Fin n) (Fin n) K := fun i j ↦ U' i.castSucc j.castSucc
    have hM'₀ : leadingPrincipal M n = L'₀ * Matrix.diagonal d'₀ * U'₀ := by
      ext i j
      have hij := hM'_ab i.castSucc j.castSucc
      rw [Fin.sum_univ_castSucc, hL'.1 i.castSucc (Fin.last n) (Fin.castSucc_lt_last i),
        zero_mul, zero_mul, add_zero] at hij
      simpa [leadingPrincipal_apply, ldu_apply] using hij
    obtain ⟨hLeq, hdeq, hUeq⟩ := huniq₀ L'₀ U'₀ d'₀
      ⟨fun i j hij ↦ hL'.1 _ _ (Fin.castSucc_lt_castSucc_iff.mpr hij), fun i ↦ hL'.2 _⟩
      ⟨fun i j hij ↦ hU'.1 _ _ (Fin.castSucc_lt_castSucc_iff.mpr hij), fun i ↦ hU'.2 _⟩
      (fun i ↦ hd' i.castSucc) hM'₀
    have hlrow_eq : (fun j : Fin n ↦ L' (Fin.last n) j.castSucc) = lrow := by
      refine solveLRow_unique M hd₀ hU₀ _ fun j ↦ ?_
      have hlj := hM'_ab (Fin.last n) j.castSucc
      rw [Fin.val_last, Fin.val_castSucc, Fin.sum_univ_castSucc,
        hU'.1 (Fin.last n) j.castSucc (Fin.castSucc_lt_last j), mul_zero, add_zero] at hlj
      have hsum : ∑ k : Fin n, L' (Fin.last n) k.castSucc * d₀ k * U₀ k j =
          ∑ k : Fin n, L' (Fin.last n) k.castSucc * d' k.castSucc * U' k.castSucc j.castSucc :=
        sum_congr rfl fun k _ ↦ by
          rw [← congr_fun hdeq k, ← congr_fun (congr_fun hUeq k) j]
      rw [hsum, ← hlj]
    have hucol_eq : (fun i : Fin n ↦ U' i.castSucc (Fin.last n)) = ucol := by
      refine solveUCol_unique M hL₀ hd₀ _ fun i ↦ ?_
      have hil := hM'_ab i.castSucc (Fin.last n)
      rw [Fin.val_castSucc, Fin.val_last, Fin.sum_univ_castSucc,
        hL'.1 i.castSucc (Fin.last n) (Fin.castSucc_lt_last i), zero_mul, zero_mul, add_zero] at hil
      have hsum : ∑ k : Fin n, L₀ i k * d₀ k * U' k.castSucc (Fin.last n) =
          ∑ k : Fin n, L' i.castSucc k.castSucc * d' k.castSucc * U' k.castSucc (Fin.last n) :=
        sum_congr rfl fun k _ ↦ by
          rw [← congr_fun (congr_fun hLeq i) k, ← congr_fun hdeq k]
      rw [hsum, ← hil]
    have hdn_eq : d' (Fin.last n) = dn := by
      have hll := hM'_ab (Fin.last n) (Fin.last n)
      rw [Fin.val_last, Fin.sum_univ_castSucc,
        hL'.2 (Fin.last n), hU'.2 (Fin.last n), one_mul, mul_one] at hll
      have hsub :
          ∑ k : Fin n, L' (Fin.last n) k.castSucc * d' k.castSucc * U' k.castSucc (Fin.last n) =
          ∑ k : Fin n, lrow k * d₀ k * ucol k := by
        refine sum_congr rfl fun k _ ↦ ?_
        have h2 : d' k.castSucc = d₀ k := congr_fun hdeq k
        rw [congr_fun hlrow_eq k, h2, congr_fun hucol_eq k]
      dsimp only [dn]; rw [← hsub, hll]; ring
    refine ⟨?_, ?_, ?_⟩
    · ext a b; revert b; induction a using Fin.lastCases with
      | last => intro b; induction b using Fin.lastCases with
        | last => simp [L₁, extendFinLower, hL'.2 (Fin.last n)]
        | cast j => simp only [L₁, extendFinLower, Fin.lastCases_last, Fin.lastCases_castSucc]
                    exact congr_fun hlrow_eq j
      | cast i => intro b; induction b using Fin.lastCases with
        | last => simp only [L₁, extendFinLower, Fin.lastCases_castSucc, Fin.lastCases_last]
                  exact hL'.1 i.castSucc (Fin.last n) (Fin.castSucc_lt_last i)
        | cast j => simp only [L₁, extendFinLower, Fin.lastCases_castSucc]
                    exact congr_fun (congr_fun hLeq i) j
    · ext a; induction a using Fin.lastCases with
      | last => simp only [d₁, Fin.lastCases_last]; exact hdn_eq
      | cast i => simp only [d₁, Fin.lastCases_castSucc]; exact congr_fun hdeq i
    · ext a b; revert b; induction a using Fin.lastCases with
      | last => intro b; induction b using Fin.lastCases with
        | last => simp [U₁, extendFinUpper, hU'.2 (Fin.last n)]
        | cast j => simp only [U₁, extendFinUpper, Fin.lastCases_last, Fin.lastCases_castSucc]
                    exact hU'.1 (Fin.last n) j.castSucc (Fin.castSucc_lt_last j)
      | cast i => intro b; induction b using Fin.lastCases with
        | last => simp only [U₁, extendFinUpper, Fin.lastCases_castSucc, Fin.lastCases_last]
                  exact congr_fun hucol_eq i
        | cast j => simp only [U₁, extendFinUpper, Fin.lastCases_castSucc]
                    exact congr_fun (congr_fun hUeq i) j

private lemma existsUnique_unitriangular_gaussBorel_inv {M : ℕ → ℕ → K} (hM : HasGaussBorel M) :
    ∃! triple : (ℕ → ℕ → K) × (ℕ → K) × (ℕ → ℕ → K),
      IsInfUnitLowerTriangular triple.1 ∧ (∀ i, triple.2.1 i ≠ 0) ∧
      IsInfUnitUpperTriangular triple.2.2 ∧
      M = infMul (infMul triple.1 (infDiag triple.2.1)) triple.2.2 := by
  choose LinvN UinvN dN hLinvN hUinvN hdN hMN huniqN using finite_gaussBorel_existsUnique hM
  have hcoh : ∀ {N N' : ℕ} (hNN' : N ≤ N'),
      (∀ i j : Fin N, LinvN N' (Fin.castLE hNN' i) (Fin.castLE hNN' j) = LinvN N i j) ∧
      (∀ i : Fin N, dN N' (Fin.castLE hNN' i) = dN N i) ∧
      (∀ i j : Fin N, UinvN N' (Fin.castLE hNN' i) (Fin.castLE hNN' j) = UinvN N i j) := by
    intro N N' hNN'
    let Lr : Matrix (Fin N) (Fin N) K := fun i j ↦ LinvN N' (Fin.castLE hNN' i) (Fin.castLE hNN' j)
    let dr : Fin N → K := fun i ↦ dN N' (Fin.castLE hNN' i)
    let Ur : Matrix (Fin N) (Fin N) K := fun i j ↦ UinvN N' (Fin.castLE hNN' i) (Fin.castLE hNN' j)
    have hMr : leadingPrincipal M N = Lr * Matrix.diagonal dr * Ur := by
      ext i j
      have hij := congr_fun (congr_fun (hMN N') (Fin.castLE hNN' i)) (Fin.castLE hNN' j)
      rw [leadingPrincipal_apply, Fin.val_castLE, Fin.val_castLE, ldu_apply] at hij
      rw [leadingPrincipal_apply, ldu_apply, hij]
      have hsub : ∑ k ∈ univ.map (Fin.castLEEmb hNN'),
          LinvN N' (Fin.castLE hNN' i) k * dN N' k * UinvN N' k (Fin.castLE hNN' j) =
          ∑ k : Fin N',
            LinvN N' (Fin.castLE hNN' i) k * dN N' k * UinvN N' k (Fin.castLE hNN' j) := by
        refine sum_subset (subset_univ _) fun k _ hk ↦ ?_
        rw [mem_map] at hk; push Not at hk
        have hlt : (Fin.castLE hNN' i).val < k.val := by
          by_contra! hle
          exact hk ⟨k.val, Nat.lt_of_le_of_lt hle i.isLt⟩ (mem_univ _) (Fin.ext rfl)
        rw [(hLinvN N').1 _ _ hlt, zero_mul, zero_mul]
      rw [← hsub, sum_map]; rfl
    obtain ⟨h1, h2, h3⟩ := huniqN N Lr Ur dr
      ⟨fun i j hij ↦ (hLinvN N').1 _ _ hij, fun i ↦ (hLinvN N').2 _⟩
      ⟨fun i j hij ↦ (hUinvN N').1 _ _ hij, fun i ↦ (hUinvN N').2 _⟩
      (fun i ↦ hdN N' _) hMr
    exact ⟨fun i j ↦ congr_fun (congr_fun h1 i) j, fun i ↦ congr_fun h2 i,
      fun i j ↦ congr_fun (congr_fun h3 i) j⟩
  let Linv : ℕ → ℕ → K := fun i j ↦ LinvN (max i j + 1) ⟨i, by omega⟩ ⟨j, by omega⟩
  let d : ℕ → K := fun i ↦ dN (i + 1) ⟨i, by omega⟩
  let Uinv : ℕ → ℕ → K := fun i j ↦ UinvN (max i j + 1) ⟨i, by omega⟩ ⟨j, by omega⟩
  have hLinv_eval : ∀ (N : ℕ) (i j : Fin N), Linv i.val j.val = LinvN N i j := fun N i j ↦
    ((hcoh (N := max i.val j.val + 1) (N' := N) (by omega)).1
      ⟨i.val, by omega⟩ ⟨j.val, by omega⟩).symm
  have hd_eval : ∀ (N : ℕ) (i : Fin N), d i.val = dN N i := fun N i ↦
    ((hcoh (N := i.val + 1) (N' := N) (by omega)).2.1 ⟨i.val, by omega⟩).symm
  have hUinv_eval : ∀ (N : ℕ) (i j : Fin N), Uinv i.val j.val = UinvN N i j := fun N i j ↦
    ((hcoh (N := max i.val j.val + 1) (N' := N) (by omega)).2.2
      ⟨i.val, by omega⟩ ⟨j.val, by omega⟩).symm
  have hLinv : IsInfUnitLowerTriangular Linv :=
    ⟨fun i j hij ↦ (hLinvN (max i j + 1)).1 ⟨i, by omega⟩ ⟨j, by omega⟩ hij,
     fun i ↦ (hLinvN (max i i + 1)).2 ⟨i, by omega⟩⟩
  have hd : ∀ i, d i ≠ 0 := fun i ↦ hdN (i + 1) ⟨i, by omega⟩
  have hUinv : IsInfUnitUpperTriangular Uinv :=
    ⟨fun i j hij ↦ (hUinvN (max i j + 1)).1 ⟨i, by omega⟩ ⟨j, by omega⟩ hij,
     fun i ↦ (hUinvN (max i i + 1)).2 ⟨i, by omega⟩⟩
  have hfac : M = infMul (infMul Linv (infDiag d)) Uinv := by
    ext i j
    let N := max i j + 1
    have hMNij := congr_fun (congr_fun (hMN N) ⟨i, by omega⟩) ⟨j, by omega⟩
    have hsub : range (j + 1) ⊆ range N := range_mono (by omega)
    rw [leadingPrincipal_apply, ldu_apply, sum_fin_eq_sum_range] at hMNij
    rw [hMNij, infMul_eq_sum_of_upper _ hUinv.1, ← sum_subset hsub]
    · refine sum_congr rfl fun k hk ↦ ?_
      rw [mem_range] at hk; have hkN : k < N := by omega
      simp only [hkN, ↓reduceDIte, infMul_infDiag, hLinv_eval N ⟨i, by omega⟩ ⟨k, hkN⟩,
        hd_eval N ⟨k, hkN⟩, hUinv_eval N ⟨k, hkN⟩ ⟨j, by omega⟩]
    · intro k hkN hknot
      rw [mem_range] at hkN hknot
      simp only [hkN, ↓reduceDIte, ← hUinv_eval N ⟨k, hkN⟩ ⟨j, by omega⟩,
        hUinv.1 k j (by omega), mul_zero]
  refine ⟨⟨Linv, d, Uinv⟩, ⟨hLinv, hd, hUinv, hfac⟩, ?_⟩
  rintro ⟨L', d', U'⟩ ⟨hL', hd', hU', hfac'⟩
  have hlevel : ∀ N : ℕ,
      (fun i j : Fin N ↦ L' i.val j.val) = LinvN N ∧
      (fun i : Fin N ↦ d' i.val) = dN N ∧
      (fun i j : Fin N ↦ U' i.val j.val) = UinvN N := by
    intro N
    refine huniqN N (fun i j ↦ L' i.val j.val) (fun i j ↦ U' i.val j.val) (fun i ↦ d' i.val)
      ⟨fun i j hij ↦ hL'.1 i.val j.val hij, fun i ↦ hL'.2 i.val⟩
      ⟨fun i j hij ↦ hU'.1 i.val j.val hij, fun i ↦ hU'.2 i.val⟩
      (fun i ↦ hd' i.val) ?_
    have hlp := congr_arg (fun A ↦ leadingPrincipal A N) hfac'
    rw [leadingPrincipal_infMul_of_upper _ hU'.1 N,
      leadingPrincipal_infMul_of_lower hL'.1 _ N] at hlp
    have hdiag_lp : leadingPrincipal (infDiag d') N =
        Matrix.diagonal (fun i : Fin N ↦ d' i.val) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Fin.val_ne_of_ne hij]
    rwa [hdiag_lp] at hlp
  ext1
  · ext i j; exact congr_fun (congr_fun (hlevel (max i j + 1)).1 ⟨i, by omega⟩) ⟨j, by omega⟩
  · ext1
    · ext i; exact congr_fun (hlevel (i + 1)).2.1 ⟨i, by omega⟩
    · ext i j; exact congr_fun (congr_fun (hlevel (max i j + 1)).2.2 ⟨i, by omega⟩) ⟨j, by omega⟩

/-- Existence and uniqueness of the unitriangular Gauss–Borel decomposition
`M = L_L⁻¹ * D * U_R⁻¹` whenever every leading principal submatrix of `M` is nonsingular. -/
theorem existsUnique_unitriangular_gaussBorel {M : ℕ → ℕ → K} (hM : HasGaussBorel M) :
    ∃! triple : (ℕ → ℕ → K) × (ℕ → K) × (ℕ → ℕ → K),
      IsInfUnitLowerTriangular triple.1 ∧ (∀ i, triple.2.1 i ≠ 0) ∧
      IsInfUnitUpperTriangular triple.2.2 ∧
      M = infMul (infMul (infLowerInv triple.1) (infDiag triple.2.1)) (infUpperInv triple.2.2) := by
  obtain ⟨⟨Linv, d, Uinv⟩, ⟨hLinv, hd, hUinv, hfac⟩, huniq⟩ :=
    existsUnique_unitriangular_gaussBorel_inv hM
  refine ⟨⟨infLowerInv Linv, d, infUpperInv Uinv⟩, ?_, ?_⟩
  · refine ⟨hLinv.infLowerInv, hd, hUinv.infUpperInv, ?_⟩
    rw [infLowerInv_infLowerInv hLinv.1 (fun i ↦ by rw [hLinv.2]; exact one_ne_zero),
      infUpperInv_infUpperInv hUinv.1 (fun i ↦ by rw [hUinv.2]; exact one_ne_zero)]
    exact hfac
  · rintro ⟨L', d', U'⟩ ⟨hL', hd', hU', hfac'⟩
    have hinv_eq := huniq ⟨infLowerInv L', d', infUpperInv U'⟩
      ⟨hL'.infLowerInv, hd', hU'.infUpperInv, hfac'⟩
    have h1 : infLowerInv L' = Linv := congr_arg Prod.fst hinv_eq
    have h3 : infUpperInv U' = Uinv := congr_arg (fun p ↦ p.2.2) hinv_eq
    ext1
    · rw [← h1, infLowerInv_infLowerInv hL'.1 (fun i ↦ by rw [hL'.2]; exact one_ne_zero)]
    · ext1
      · exact congr_arg (fun p ↦ p.2.1) hinv_eq
      · rw [← h3, infUpperInv_infUpperInv hU'.1 (fun i ↦ by rw [hU'.2]; exact one_ne_zero)]

/-- Existence of the unitriangular Gauss–Borel decomposition `M = L⁻¹ * D * U⁻¹` whenever every
leading principal submatrix of `M` is nonsingular. -/
theorem exists_unitriangular_gaussBorel {M : ℕ → ℕ → K} (hM : HasGaussBorel M) :
    ∃ (L : ℕ → ℕ → K) (d : ℕ → K) (U : ℕ → ℕ → K),
      IsInfUnitLowerTriangular L ∧
      (∀ i, d i ≠ 0) ∧
      IsInfUnitUpperTriangular U ∧
      M = infMul (infMul (infLowerInv L) (infDiag d)) (infUpperInv U) := by
  obtain ⟨⟨L, d, U⟩, hprops, _⟩ := existsUnique_unitriangular_gaussBorel hM
  exact ⟨L, d, U, hprops⟩

/-- Uniqueness of the unitriangular Gauss–Borel decomposition `M = L⁻¹ * D * U⁻¹`. -/
theorem unique_unitriangular_gaussBorel {M : ℕ → ℕ → K} (hM : HasGaussBorel M)
    {L₁ L₂ : ℕ → ℕ → K} {d₁ d₂ : ℕ → K} {U₁ U₂ : ℕ → ℕ → K}
    (hL₁ : IsInfUnitLowerTriangular L₁) (hd₁ : ∀ i, d₁ i ≠ 0) (hU₁ : IsInfUnitUpperTriangular U₁)
    (hM₁ : M = infMul (infMul (infLowerInv L₁) (infDiag d₁)) (infUpperInv U₁))
    (hL₂ : IsInfUnitLowerTriangular L₂) (hd₂ : ∀ i, d₂ i ≠ 0) (hU₂ : IsInfUnitUpperTriangular U₂)
    (hM₂ : M = infMul (infMul (infLowerInv L₂) (infDiag d₂)) (infUpperInv U₂)) :
    L₁ = L₂ ∧ d₁ = d₂ ∧ U₁ = U₂ := by
  obtain ⟨triple, _, huniq⟩ := existsUnique_unitriangular_gaussBorel hM
  have heq := (huniq ⟨L₁, d₁, U₁⟩ ⟨hL₁, hd₁, hU₁, hM₁⟩).trans
    (huniq ⟨L₂, d₂, U₂⟩ ⟨hL₂, hd₂, hU₂, hM₂⟩).symm
  exact ⟨congr_arg Prod.fst heq, congr_arg (fun p ↦ p.2.1) heq, congr_arg (fun p ↦ p.2.2) heq⟩

/-- Left normalization bridge: absorbs the invertible diagonal `D = infDiag d` into the upper
triangular factor `U_L = U * D⁻¹` so `M = L⁻¹ * U_L⁻¹` with `U_L` upper triangular with nonzero
diagonal. -/
theorem gaussBorel_left_normalization {M L U : ℕ → ℕ → K} {d : ℕ → K}
    (hd : ∀ i, d i ≠ 0) (hU : IsInfUnitUpperTriangular U)
    (hM : M = infMul (infMul (infLowerInv L) (infDiag d)) (infUpperInv U)) :
    let U_L := infMul U (infDiag fun i ↦ (d i)⁻¹)
    IsInfUpperTriangular U_L ∧ (∀ i, U_L i i ≠ 0) ∧
      M = infMul (infLowerInv L) (infUpperInv U_L) := by
  intro U_L
  have hU_L : IsInfUpperTriangular U_L := hU.1.infMul (isInfDiag_isInfUpperTriangular _)
  have hU_L_diag : ∀ i, U_L i i ≠ 0 := fun i ↦ by simp [U_L, hU.2, inv_ne_zero (hd i)]
  have h1 : infMul U_L (infMul (infDiag d) (infUpperInv U)) = infOne := by
    rw [← infMul_assoc_of_col_bounded _ (isInfDiag_isInfUpperTriangular d).isInfColBounded
      (infUpperInv_isInfUpperTriangular U).isInfColBounded,
      show infMul U_L (infDiag d) = U by ext i j; simp [U_L, mul_assoc, inv_mul_cancel₀ (hd j)],
      infMul_infUpperInv hU.1 (fun i ↦ by rw [hU.2]; exact one_ne_zero)]
  have hU_L_inv : infUpperInv U_L = infMul (infDiag d) (infUpperInv U) := by
    rw [← infMul_infOne (infUpperInv U_L), ← h1,
      ← infMul_assoc_of_col_bounded _ hU_L.isInfColBounded
        ((isInfDiag_isInfUpperTriangular d).infMul
          (infUpperInv_isInfUpperTriangular U)).isInfColBounded,
      infUpperInv_infMul hU_L hU_L_diag, infOne_infMul]
  refine ⟨hU_L, hU_L_diag, ?_⟩
  rw [hM, hU_L_inv, ← infMul_assoc_of_row_col_bounded
    (infLowerInv_isInfLowerTriangular L).isInfRowBounded (infDiag d)
    (infUpperInv_isInfUpperTriangular U).isInfColBounded]

/-- Right normalization bridge: absorbs the invertible diagonal `D = infDiag d` into the lower
triangular factor `L_R = D⁻¹ * L` so `M = L_R⁻¹ * U⁻¹` with `L_R` lower triangular with nonzero
diagonal. -/
theorem gaussBorel_right_normalization {M L U : ℕ → ℕ → K} {d : ℕ → K}
    (hL : IsInfUnitLowerTriangular L) (hd : ∀ i, d i ≠ 0)
    (hM : M = infMul (infMul (infLowerInv L) (infDiag d)) (infUpperInv U)) :
    let L_R := infMul (infDiag fun i ↦ (d i)⁻¹) L
    IsInfLowerTriangular L_R ∧ (∀ i, L_R i i ≠ 0) ∧
      M = infMul (infLowerInv L_R) (infUpperInv U) := by
  intro L_R
  have hL_R : IsInfLowerTriangular L_R := (isInfDiag_isInfLowerTriangular _).infMul hL.1
  have hL_R_diag : ∀ i, L_R i i ≠ 0 := fun i ↦ by simp [L_R, hL.2, inv_ne_zero (hd i)]
  have h1 : infMul (infMul (infLowerInv L) (infDiag d)) L_R = infOne := by
    rw [infMul_assoc_of_row_bounded (infLowerInv_isInfLowerTriangular L).isInfRowBounded
      (isInfDiag_isInfLowerTriangular d).isInfRowBounded L_R,
      show infMul (infDiag d) L_R = L by ext i j; simp [L_R, ← mul_assoc, mul_inv_cancel₀ (hd i)],
      infLowerInv_infMul hL.1 (fun i ↦ by rw [hL.2]; exact one_ne_zero)]
  have hL_R_inv : infLowerInv L_R = infMul (infLowerInv L) (infDiag d) := by
    rw [← infOne_infMul (infLowerInv L_R), ← h1,
      infMul_assoc_of_row_bounded ((infLowerInv_isInfLowerTriangular L).infMul
        (isInfDiag_isInfLowerTriangular d)).isInfRowBounded hL_R.isInfRowBounded _,
      infMul_infLowerInv hL_R hL_R_diag, infMul_infOne]
  exact ⟨hL_R, hL_R_diag, by rw [hM, hL_R_inv]⟩

end GaussBorel

/-! ### 5. Shift operators, $(p, q)$-bandedness, and bidiagonal Christoffel steps -/

section ShiftAndBidiagonal

variable {R : Type*}

/-- Semi-infinite upper shift matrix `Λ` with `Λ i j = 1` iff `i + 1 = j`. -/
def infShift [Zero R] [One R] : ℕ → ℕ → R := fun i j ↦ if i + 1 = j then 1 else 0

@[simp] theorem infShift_apply [Zero R] [One R] (i j : ℕ) :
    (infShift : ℕ → ℕ → R) i j = if i + 1 = j then 1 else 0 := rfl

/-- Semi-infinite lower shift matrix `Λᵀ` with `Λᵀ i j = 1` iff `i = j + 1`. -/
def infShiftTranspose [Zero R] [One R] : ℕ → ℕ → R := fun i j ↦ if i = j + 1 then 1 else 0

@[simp] theorem infShiftTranspose_apply [Zero R] [One R] (i j : ℕ) :
    (infShiftTranspose : ℕ → ℕ → R) i j = if i = j + 1 then 1 else 0 := rfl

/-- The `r`-th power `Λ^r` of the semi-infinite upper shift matrix (`Λ^r i j = 1` iff
`i + r = j`). -/
def infShiftPow [Zero R] [One R] (r : ℕ) : ℕ → ℕ → R := fun i j ↦ if i + r = j then 1 else 0

@[simp] theorem infShiftPow_apply [Zero R] [One R] (r i j : ℕ) :
    (infShiftPow r : ℕ → ℕ → R) i j = if i + r = j then 1 else 0 := rfl

/-- The `r`-th power `(Λᵀ)^r` of the semi-infinite lower shift matrix (`(Λᵀ)^r i j = 1` iff
`i = j + r`). -/
def infShiftTransposePow [Zero R] [One R] (r : ℕ) : ℕ → ℕ → R :=
  fun i j ↦ if i = j + r then 1 else 0

@[simp] theorem infShiftTransposePow_apply [Zero R] [One R] (r i j : ℕ) :
    (infShiftTransposePow r : ℕ → ℕ → R) i j = if i = j + r then 1 else 0 := rfl

@[simp] theorem infShiftPow_zero [Zero R] [One R] :
    (infShiftPow 0 : ℕ → ℕ → R) = infOne := by ext i j; simp [infShiftPow, infOne]

@[simp] theorem infShiftTransposePow_zero [Zero R] [One R] :
    (infShiftTransposePow 0 : ℕ → ℕ → R) = infOne := by ext i j; simp [infShiftTransposePow, infOne]

@[simp] theorem infShiftPow_one [Zero R] [One R] :
    (infShiftPow 1 : ℕ → ℕ → R) = infShift := rfl

@[simp] theorem infShiftTransposePow_one [Zero R] [One R] :
    (infShiftTransposePow 1 : ℕ → ℕ → R) = infShiftTranspose := rfl

theorem infShift_isInfUpperBidiagonal [Zero R] [One R] :
    IsInfUpperBidiagonal (infShift : ℕ → ℕ → R) :=
  fun i j hij ↦ by simp [infShift, show i + 1 ≠ j by omega]

theorem infShiftTranspose_isInfLowerBidiagonal [Zero R] [One R] :
    IsInfLowerBidiagonal (infShiftTranspose : ℕ → ℕ → R) :=
  fun i j hij ↦ by simp [infShiftTranspose, show i ≠ j + 1 by omega]

theorem infShiftPow_isInfRowBounded [Zero R] [One R] (r : ℕ) :
    IsInfRowBounded (infShiftPow r : ℕ → ℕ → R) :=
  fun i ↦ ⟨i + r + 1, fun k hk ↦ by simp [infShiftPow, show i + r ≠ k by omega]⟩

theorem infShiftPow_isInfColBounded [Zero R] [One R] (r : ℕ) :
    IsInfColBounded (infShiftPow r : ℕ → ℕ → R) :=
  fun j ↦ ⟨j + 1, fun k hk ↦ by simp [infShiftPow, show k + r ≠ j by omega]⟩

theorem infShiftTransposePow_isInfRowBounded [Zero R] [One R] (r : ℕ) :
    IsInfRowBounded (infShiftTransposePow r : ℕ → ℕ → R) :=
  fun i ↦ ⟨i + 1, fun k hk ↦ by simp [infShiftTransposePow, show i ≠ k + r by omega]⟩

theorem infShiftTransposePow_isInfColBounded [Zero R] [One R] (r : ℕ) :
    IsInfColBounded (infShiftTransposePow r : ℕ → ℕ → R) :=
  fun j ↦ ⟨j + r + 1, fun k hk ↦ by simp [infShiftTransposePow, show k ≠ j + r by omega]⟩

/-- Left multiplication by `Λ^r` shifts row indices up by `r`: `(Λ^r * A)_{i, j} = A_{i + r, j}`. -/
@[simp] theorem infShiftPow_infMul [NonAssocSemiring R] (r : ℕ) (A : ℕ → ℕ → R) (i j : ℕ) :
    infMul (infShiftPow r) A i j = A (i + r) j := by
  rw [infMul_eq_sum_range_of_row_bound (M := i + r + 1)
    (fun k hk ↦ by simp [infShiftPow, show i + r ≠ k by omega]),
    sum_eq_single_of_mem (i + r) (mem_range.mpr (by omega)) (fun k _ hk ↦ by simp [hk.symm])]
  simp

/-- Left multiplication by `Λ` shifts row indices up by `1`: `(Λ * A)_{i, j} = A_{i + 1, j}`. -/
@[simp] theorem infShift_infMul [NonAssocSemiring R] (A : ℕ → ℕ → R) (i j : ℕ) :
    infMul infShift A i j = A (i + 1) j := infShiftPow_infMul 1 A i j

/-- Right multiplication by `(Λᵀ)^r` shifts column indices up by `r`:
`(A * (Λᵀ)^r)_{i, j} = A_{i, j + r}`. -/
@[simp] theorem infMul_infShiftTransposePow [NonAssocSemiring R] (A : ℕ → ℕ → R) (r i j : ℕ) :
    infMul A (infShiftTransposePow r) i j = A i (j + r) := by
  rw [infMul_eq_sum_range_of_col_bound (M := j + r + 1)
    (fun k hk ↦ by simp [infShiftTransposePow, show k ≠ j + r by omega]),
    sum_eq_single_of_mem (j + r) (mem_range.mpr (by omega)) (fun k _ hk ↦ by simp [hk])]
  simp

/-- Right multiplication by `Λᵀ` shifts column indices up by `1`:
`(A * Λᵀ)_{i, j} = A_{i, j + 1}`. -/
@[simp] theorem infMul_infShiftTranspose [NonAssocSemiring R] (A : ℕ → ℕ → R) (i j : ℕ) :
    infMul A infShiftTranspose i j = A i (j + 1) := infMul_infShiftTransposePow A 1 i j

theorem infShiftPow_succ [NonAssocSemiring R] (r : ℕ) :
    (infShiftPow (r + 1) : ℕ → ℕ → R) = infMul infShift (infShiftPow r) := by
  ext i j; simp only [infShiftPow_apply, infShift_infMul, Nat.add_assoc, Nat.add_comm 1 r]

theorem infShiftTransposePow_succ [NonAssocSemiring R] (r : ℕ) :
    (infShiftTransposePow (r + 1) : ℕ → ℕ → R) =
      infMul infShiftTranspose (infShiftTransposePow r) := by
  ext i j
  rw [infMul_eq_sum_range_of_row_bound (M := i + 1)
    (fun k hk ↦ by simp [infShiftTranspose, show i ≠ k + 1 by omega])]
  cases i with
  | zero => simp [infShiftTranspose]
  | succ i' =>
    rw [sum_eq_single_of_mem i' (mem_range.mpr (by omega))
      (fun k _ hki ↦ by simp [infShiftTranspose, hki.symm])]
    simp only [infShiftTranspose_apply, ↓reduceIte, one_mul, infShiftTransposePow_apply,
      show i' + 1 = j + (r + 1) ↔ i' = j + r by omega]

/-- If `T` simultaneously factors as `L * Λ^q * L'` (with `L, L'` lower triangular) and
`U * (Λᵀ)^p * U'` (with `U, U'` upper triangular), then `T` is `(p, q)`-banded. -/
theorem isInfBanded_of_triangular_conj [Semiring R] {p q : ℕ} {T L L' U U' : ℕ → ℕ → R}
    (hL : IsInfLowerTriangular L) (hL' : IsInfLowerTriangular L')
    (hU : IsInfUpperTriangular U) (hU' : IsInfUpperTriangular U')
    (hTL : T = infMul (infMul L (infShiftPow q)) L')
    (hTU : T = infMul (infMul U (infShiftTransposePow p)) U') : IsInfBanded p q T := by
  intro i j hij
  rcases hij with hp | hq
  · rw [hTU, infMul_eq_sum_of_upper _ hU']
    refine sum_eq_zero fun k hk ↦ ?_
    rw [mem_range] at hk; rw [infMul_infShiftTransposePow, hU i (k + p) (by omega), zero_mul]
  · rw [hTL]
    have hrow : ∀ k, i + q + 1 ≤ k → infMul L (infShiftPow q) i k = 0 := by
      intro k hk; rw [infMul_eq_sum_of_lower hL]
      refine sum_eq_zero fun m hm ↦ ?_
      rw [mem_range] at hm; simp [infShiftPow, show m + q ≠ k by omega]
    rw [infMul_eq_sum_range_of_row_bound hrow]
    refine sum_eq_zero fun k hk ↦ ?_
    rw [mem_range] at hk; rw [hL' k j (by omega), mul_zero]

/-- Diagonal conjugation `D⁻¹ * L * D` preserves unit lower bidiagonality when `∀ i, d i ≠ 0`. -/
theorem IsInfUnitLowerBidiagonal.diag_conj {K : Type*} [DivisionRing K]
    {L : ℕ → ℕ → K} (hL : IsInfUnitLowerBidiagonal L) {d : ℕ → K} (hd : ∀ i, d i ≠ 0) :
    IsInfUnitLowerBidiagonal (infMul (infDiag fun i ↦ (d i)⁻¹) (infMul L (infDiag d))) :=
  ⟨fun i j hij ↦ by simp [hL.1 i j hij], fun i ↦ by simp [hL.2 i, inv_mul_cancel₀ (hd i)]⟩

/-- Diagonal conjugation `D * U * D⁻¹` preserves unit upper bidiagonality when `∀ i, d i ≠ 0`. -/
theorem IsInfUnitUpperBidiagonal.diag_conj {K : Type*} [DivisionRing K]
    {U : ℕ → ℕ → K} (hU : IsInfUnitUpperBidiagonal U) {d : ℕ → K} (hd : ∀ i, d i ≠ 0) :
    IsInfUnitUpperBidiagonal (infMul (infDiag d) (infMul U (infDiag fun i ↦ (d i)⁻¹))) :=
  ⟨fun i j hij ↦ by simp [hU.1 i j hij], fun i ↦ by simp [hU.2 i, mul_inv_cancel₀ (hd i)]⟩

/-- Lower bidiagonal Christoffel factor `L₁ = L_L * (L_L')⁻¹` from right multiplication by `Λᵀ`. -/
noncomputable def lowerBidiagStep {K : Type*} [DivisionRing K] (L_L L_L' : ℕ → ℕ → K) :
    ℕ → ℕ → K := infMul L_L (infLowerInv L_L')

/-- Upper bidiagonal Christoffel factor `U₁ = (U_R')⁻¹ * U_R` from left multiplication by `Λ`. -/
noncomputable def upperBidiagStep {K : Type*} [DivisionRing K] (U_R U_R' : ℕ → ℕ → K) :
    ℕ → ℕ → K := infMul (infUpperInv U_R') U_R

/-- Properties of the lower bidiagonal Christoffel step `L₁ = lowerBidiagStep L_L L_L'` for
`M * Λᵀ = (L_L')⁻¹ * (U_L')⁻¹` from `M = L_L⁻¹ * U_L⁻¹`. -/
theorem lowerBidiagStep_props {K : Type*} [Field K] {M L_L L_L' U_L U_L' : ℕ → ℕ → K}
    (hLL : IsInfUnitLowerTriangular L_L) (hLL' : IsInfUnitLowerTriangular L_L')
    (hUL' : IsInfUpperTriangular U_L') (hUL'_diag : ∀ i, U_L' i i ≠ 0)
    (hM : M = infMul (infLowerInv L_L) (infUpperInv U_L))
    (hM' : infMul M infShiftTranspose = infMul (infLowerInv L_L') (infUpperInv U_L')) :
    let L₁ := lowerBidiagStep L_L L_L'
    IsInfUnitLowerBidiagonal L₁ ∧
    infMul (infUpperInv U_L) infShiftTranspose = infMul L₁ (infUpperInv U_L') ∧
    L_L' = infMul (infLowerInv L₁) L_L ∧
    (∀ n : ℕ, L₁ (n + 1) n = U_L' n n / U_L (n + 1) (n + 1)) ∧
    (∀ n : ℕ, L₁ (n + 1) n = L_L (n + 1) n - L_L' (n + 1) n) := by
  intro L₁
  have hL₁_unit : IsInfUnitLowerTriangular L₁ := hLL.infMul hLL'.infLowerInv
  have hU_step : infMul (infUpperInv U_L) infShiftTranspose = infMul L₁ (infUpperInv U_L') := by
    calc
      infMul (infUpperInv U_L) infShiftTranspose
        = infMul (infMul L_L (infLowerInv L_L)) (infMul (infUpperInv U_L) infShiftTranspose) := by
            rw [infMul_infLowerInv hLL.1 (fun i ↦ by rw [hLL.2]; exact one_ne_zero), infOne_infMul]
      _ = infMul L_L (infMul (infMul (infLowerInv L_L) (infUpperInv U_L)) infShiftTranspose) := by
            rw [infMul_assoc_of_row_bounded hLL.1.isInfRowBounded
                hLL.infLowerInv.1.isInfRowBounded _,
              ← infMul_assoc_of_row_col_bounded hLL.infLowerInv.1.isInfRowBounded (infUpperInv U_L)
                (show IsInfColBounded (infShiftTranspose : ℕ → ℕ → K) from
                  infShiftTransposePow_isInfColBounded 1)]
      _ = infMul L₁ (infUpperInv U_L') := by
            dsimp only [L₁, lowerBidiagStep]
            rw [← hM, hM', ← infMul_assoc_of_row_bounded hLL.1.isInfRowBounded
              hLL'.infLowerInv.1.isInfRowBounded _]
  have hL₁_eq_U : L₁ = infMul (infMul (infUpperInv U_L) infShiftTranspose) U_L' := by
    rw [hU_step, infMul_assoc_of_col_bounded L₁
      (infUpperInv_isInfUpperTriangular U_L').isInfColBounded hUL'.isInfColBounded,
      infUpperInv_infMul hUL' hUL'_diag, infMul_infOne]
  have hL₁_bidiag : IsInfUnitLowerBidiagonal L₁ := by
    refine ⟨fun i j hij ↦ ?_, hL₁_unit.2⟩
    rcases lt_or_gt_of_ne hij.1 with hlt | hgt
    · exact hL₁_unit.1 i j hlt
    · rw [hL₁_eq_U, infMul_eq_sum_of_upper _ hUL']
      refine sum_eq_zero fun k hk ↦ ?_
      rw [mem_range] at hk
      rw [infMul_infShiftTranspose, infUpperInv_of_gt U_L (by omega), zero_mul]
  have hL_recur : L_L' = infMul (infLowerInv L₁) L_L := by
    rw [← infOne_infMul L_L',
      ← infLowerInv_infMul hL₁_unit.1 (fun i ↦ by rw [hL₁_unit.2]; exact one_ne_zero),
      infMul_assoc_of_row_bounded hL₁_unit.infLowerInv.1.isInfRowBounded
        hL₁_unit.1.isInfRowBounded L_L']
    dsimp only [L₁, lowerBidiagStep]
    rw [infMul_assoc_of_row_bounded hLL.1.isInfRowBounded hLL'.infLowerInv.1.isInfRowBounded L_L',
      infLowerInv_infMul hLL'.1 (fun i ↦ by rw [hLL'.2]; exact one_ne_zero), infMul_infOne]
  have hsub_U : ∀ n : ℕ, L₁ (n + 1) n = U_L' n n / U_L (n + 1) (n + 1) := by
    intro n
    rw [hL₁_eq_U, infMul_eq_sum_of_upper _ hUL',
      sum_eq_single_of_mem n (mem_range.mpr (by omega)) (fun k hk _ ↦ by
        rw [mem_range] at hk
        rw [infMul_infShiftTranspose, infUpperInv_of_gt U_L (by omega), zero_mul]),
      infMul_infShiftTranspose, infUpperInv_diag, inv_mul_eq_div]
  have hsub_L : ∀ n : ℕ, L₁ (n + 1) n = L_L (n + 1) n - L_L' (n + 1) n := by
    intro n; change infMul L_L (infLowerInv L_L') (n + 1) n = _
    rw [infMul_eq_sum_of_lower hLL.1, sum_range_succ, sum_range_succ,
      sum_eq_zero (fun k hk ↦ by rw [mem_range] at hk; rw [infLowerInv_of_lt L_L' hk, mul_zero]),
      zero_add, infLowerInv_diag, hLL'.2 n, inv_one, mul_one, hLL.2 (n + 1), one_mul,
      hLL'.infLowerInv_subdiag n, sub_eq_add_neg]
  exact ⟨hL₁_bidiag, hU_step, hL_recur, hsub_U, hsub_L⟩

/-- Properties of the upper bidiagonal Christoffel step `U₁ = upperBidiagStep U_R U_R'` for
`Λ * M = (L_R')⁻¹ * (U_R')⁻¹` from `M = L_R⁻¹ * U_R⁻¹`. -/
theorem upperBidiagStep_props {K : Type*} [Field K] {M L_R L_R' U_R U_R' : ℕ → ℕ → K}
    (hLR' : IsInfLowerTriangular L_R') (hLR'_diag : ∀ i, L_R' i i ≠ 0)
    (hUR : IsInfUnitUpperTriangular U_R) (hUR' : IsInfUnitUpperTriangular U_R')
    (hM : M = infMul (infLowerInv L_R) (infUpperInv U_R))
    (hM' : infMul infShift M = infMul (infLowerInv L_R') (infUpperInv U_R')) :
    let U₁ := upperBidiagStep U_R U_R'
    IsInfUnitUpperBidiagonal U₁ ∧
    infMul infShift (infLowerInv L_R) = infMul (infLowerInv L_R') U₁ ∧
    U_R' = infMul U_R (infUpperInv U₁) ∧
    (∀ n : ℕ, U₁ n (n + 1) = L_R' n n / L_R (n + 1) (n + 1)) ∧
    (∀ n : ℕ, U₁ n (n + 1) = U_R n (n + 1) - U_R' n (n + 1)) := by
  intro U₁
  have hU₁_unit : IsInfUnitUpperTriangular U₁ := hUR'.infUpperInv.infMul hUR
  have hL_step : infMul infShift (infLowerInv L_R) = infMul (infLowerInv L_R') U₁ := by
    calc
      infMul infShift (infLowerInv L_R)
        = infMul (infMul infShift (infLowerInv L_R)) (infMul (infUpperInv U_R) U_R) := by
            rw [infUpperInv_infMul hUR.1 (fun i ↦ by rw [hUR.2]; exact one_ne_zero), infMul_infOne]
      _ = infMul (infMul infShift (infMul (infLowerInv L_R) (infUpperInv U_R))) U_R := by
            rw [← infMul_assoc_of_col_bounded _ hUR.infUpperInv.1.isInfColBounded
              hUR.1.isInfColBounded, infMul_assoc_of_row_col_bounded
              (show IsInfRowBounded (infShift : ℕ → ℕ → K) from infShiftPow_isInfRowBounded 1)
              (infLowerInv L_R) hUR.infUpperInv.1.isInfColBounded]
      _ = infMul (infLowerInv L_R') U₁ := by
            dsimp only [U₁, upperBidiagStep]
            rw [← hM, hM', infMul_assoc_of_col_bounded _
              hUR'.infUpperInv.1.isInfColBounded hUR.1.isInfColBounded]
  have hU₁_eq_L : U₁ = infMul L_R' (infMul infShift (infLowerInv L_R)) := by
    rw [hL_step, ← infMul_assoc_of_row_bounded hLR'.isInfRowBounded
      (infLowerInv_isInfLowerTriangular L_R').isInfRowBounded U₁,
      infMul_infLowerInv hLR' hLR'_diag, infOne_infMul]
  have hU₁_bidiag : IsInfUnitUpperBidiagonal U₁ := by
    refine ⟨fun i j hij ↦ ?_, hU₁_unit.2⟩
    rcases lt_or_gt_of_ne hij.1 with hlt | hgt
    · exact hU₁_unit.1 i j hlt
    · rw [hU₁_eq_L, infMul_eq_sum_of_lower hLR']
      refine sum_eq_zero fun k hk ↦ ?_
      rw [mem_range] at hk; rw [infShift_infMul, infLowerInv_of_lt L_R (by omega), mul_zero]
  have hU_recur : U_R' = infMul U_R (infUpperInv U₁) := by
    rw [← infMul_infOne U_R',
      ← infMul_infUpperInv hU₁_unit.1 (fun i ↦ by rw [hU₁_unit.2]; exact one_ne_zero),
      ← infMul_assoc_of_col_bounded U_R' hU₁_unit.1.isInfColBounded
        hU₁_unit.infUpperInv.1.isInfColBounded]
    dsimp only [U₁, upperBidiagStep]
    rw [← infMul_assoc_of_col_bounded U_R' hUR'.infUpperInv.1.isInfColBounded
      hUR.1.isInfColBounded,
      infMul_infUpperInv hUR'.1 (fun i ↦ by rw [hUR'.2]; exact one_ne_zero), infOne_infMul]
  have hsup_L : ∀ n : ℕ, U₁ n (n + 1) = L_R' n n / L_R (n + 1) (n + 1) := by
    intro n
    rw [hU₁_eq_L, infMul_eq_sum_of_lower hLR',
      sum_eq_single_of_mem n (mem_range.mpr (by omega)) (fun k hk _ ↦ by
        rw [mem_range] at hk; rw [infShift_infMul, infLowerInv_of_lt L_R (by omega), mul_zero]),
      infShift_infMul, infLowerInv_diag, div_eq_mul_inv]
  have hsup_U : ∀ n : ℕ, U₁ n (n + 1) = U_R n (n + 1) - U_R' n (n + 1) := by
    intro n; change infMul (infUpperInv U_R') U_R n (n + 1) = _
    rw [infMul_eq_sum_of_upper _ hUR.1, sum_range_succ, sum_range_succ,
      sum_eq_zero (fun k hk ↦ by rw [mem_range] at hk; rw [infUpperInv_of_gt U_R' hk, zero_mul]),
      zero_add, infUpperInv_diag, hUR'.2 n, inv_one, one_mul, hUR.2 (n + 1), mul_one,
      hUR'.infUpperInv_superdiag n, sub_eq_add_neg]
  exact ⟨hU₁_bidiag, hL_step, hU_recur, hsup_L, hsup_U⟩

end ShiftAndBidiagonal

end Matrix
