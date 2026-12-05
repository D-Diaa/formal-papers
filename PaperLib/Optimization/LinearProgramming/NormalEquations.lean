module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Subspaces
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Linear Programming Normal Equations, Dense-Column Fill-In, and Solver Portfolios

This module develops two reusable foundations for linear programming algorithms and empirical
benchmark analysis:

1. **Row/column support counts and interior-point normal-equations fill-in (`namespace Matrix`)**:
   built directly on `Matrix.supportPattern`, `Matrix.nnz`, and `Matrix.colSparsity` from
   `PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Subspaces`, providing row/column supports
   and nonzero counts (`Matrix.colSupport`, `Matrix.rowSupport`, `Matrix.colNnz`, `Matrix.rowNnz`),
   double-counting identities and heavy-tail density bounds, the interior-point normal-equations
   matrix `Matrix.normalMatrix A d = A * Matrix.diagonal d * Aᵀ`, and the dense-column clique
   fill-in theorem `(A.colNnz j₀) ^ 2 ≤ (A.normalMatrix d).nnz` when `d > 0` and `A ≥ 0`.
2. **Solver portfolios, virtual best runtime, and speedup metrics (`namespace Optimization`)**:
   solver termination outcomes (`Optimization.SolverOutcome`, `Optimization.IsOptimalOutcome`),
   portfolio solvability (`Optimization.IsSolvedByPortfolio`), the guarded virtual-best (oracle
   portfolio) runtime operator `Optimization.virtualBestTime`, strict virtual-best dominance
   under non-dominance, geometric mean constraint dimension (`Optimization.geomMeanDim`),
   relative speedup (`Optimization.relativeSpeedup`), and relative deviation
   (`Optimization.relDeviation`).

## Main declarations

- **Row/column supports and double counting (`Matrix`)**: `Matrix.colSupport`,
  `Matrix.rowSupport`, `Matrix.colNnz`, `Matrix.rowNnz`, `Matrix.sum_rowNnz_eq_nnz`,
  `Matrix.sum_colNnz_eq_nnz`, `Matrix.sum_rowNnz_eq_sum_colNnz`,
  `Matrix.card_mul_le_nnz_of_rowNnz`, `Matrix.card_mul_le_nnz_of_colNnz`.
- **Normal-equations matrix and dense-column fill-in (`Matrix`)**: `Matrix.normalMatrix`,
  `Matrix.isSymm_normalMatrix`, `Matrix.normalMatrix_pos_of_mem_colSupport`,
  `Matrix.colSupport_prod_subset_supportPattern_normalMatrix`,
  `Matrix.supportPattern_normalMatrix_eq_iUnion`, `Matrix.colNnz_sq_le_nnz_normalMatrix`,
  `Matrix.nnz_normalMatrix_eq_card_sq_of_forall_ne_zero`,
  `Matrix.exists_normalMatrix_full_clique_fill_in_fin_two`,
  `Matrix.exists_normalMatrix_cancellation_lt_colNnz_sq_fin_two`.
- **Solver portfolios and benchmark metrics (`Optimization`)**: `Optimization.SolverOutcome`,
  `Optimization.IsOptimalOutcome`, `Optimization.IsSolvedByPortfolio`,
  `Optimization.virtualBestTime`, `Optimization.exists_virtualBestTime_lt_of_no_dominant`,
  `Optimization.sum_virtualBestTime_lt_sum_of_no_dominant`, `Optimization.geomMeanDim`,
  `Optimization.relativeSpeedup`, `Optimization.relDeviation`,
  `Optimization.exists_isOptimalOutcome_fin_two`,
  `Optimization.exists_not_isOptimalOutcome_fin_two`,
  `Optimization.exists_isSolvedByPortfolio_fin_two`,
  `Optimization.exists_not_isSolvedByPortfolio_fin_two`,
  `Optimization.exists_virtualBestTime_strictly_better_fin_two`.
-/

@[expose] public section

namespace Matrix

/-! ### 1. Row and column supports, nonzero counts, and double counting -/

section RowColSupport
variable {m n R : Type*}

section Zero
variable [Zero R]

/-- The `j`-th column support `{i | A i j ≠ 0}` of `A : Matrix m n R`, defined via
`Matrix.colSparsity` applied to `A.supportPattern`. -/
def colSupport (A : Matrix m n R) (j : n) : Set m :=
  Matrix.colSparsity A.supportPattern j

theorem colSupport_def (A : Matrix m n R) (j : n) :
    A.colSupport j = Matrix.colSparsity A.supportPattern j := rfl

@[simp, grind =] theorem mem_colSupport_iff {A : Matrix m n R} {j : n} {i : m} :
    i ∈ A.colSupport j ↔ A i j ≠ 0 := Iff.rfl

@[simp, grind =] theorem colSupport_zero (j : n) :
    (0 : Matrix m n R).colSupport j = ∅ := by ext i; simp

/-- The `i`-th row support `{j | A i j ≠ 0}` of a matrix `A : Matrix m n R`. -/
def rowSupport (A : Matrix m n R) (i : m) : Set n :=
  {j | A i j ≠ 0}

theorem rowSupport_def (A : Matrix m n R) (i : m) :
    A.rowSupport i = {j : n | A i j ≠ 0} := rfl

@[simp, grind =] theorem mem_rowSupport_iff {A : Matrix m n R} {i : m} {j : n} :
    j ∈ A.rowSupport i ↔ A i j ≠ 0 := Iff.rfl

@[simp, grind =] theorem rowSupport_zero (i : m) :
    (0 : Matrix m n R).rowSupport i = ∅ := by ext j; simp

@[simp, grind =] theorem colSupport_transpose (A : Matrix m n R) (i : m) :
    Aᵀ.colSupport i = A.rowSupport i := rfl

@[simp, grind =] theorem rowSupport_transpose (A : Matrix m n R) (j : n) :
    Aᵀ.rowSupport j = A.colSupport j := rfl

/-- The number of nonzero entries in column `j` of `A` (equal to `0` if infinite). -/
noncomputable def colNnz (A : Matrix m n R) (j : n) : ℕ :=
  (A.colSupport j).ncard

theorem colNnz_def (A : Matrix m n R) (j : n) :
    A.colNnz j = (A.colSupport j).ncard := rfl

@[simp, grind =] theorem colNnz_zero (j : n) :
    (0 : Matrix m n R).colNnz j = 0 := by simp [colNnz_def]

/-- The number of nonzero entries in column `j` of `A` is at most `Fintype.card m`. -/
theorem colNnz_le_card [Fintype m] (A : Matrix m n R) (j : n) :
    A.colNnz j ≤ Fintype.card m := by
  rw [colNnz_def, ← Nat.card_eq_fintype_card]
  exact Set.ncard_le_card (A.colSupport j)

@[simp, grind =] theorem colNnz_eq_zero_iff [Finite m] {A : Matrix m n R} {j : n} :
    A.colNnz j = 0 ↔ ∀ i, A i j = 0 := by
  rw [colNnz_def, Set.ncard_eq_zero (Set.toFinite _)]
  exact ⟨fun h i ↦ by_contra fun hij ↦ (h ▸ hij : i ∈ (∅ : Set m)),
    fun h ↦ by ext i; simp [h i]⟩

/-- If every entry in column `j` of `A` is nonzero, then `A.colNnz j = Fintype.card m`. -/
theorem colNnz_eq_card_of_forall_ne_zero [Fintype m] {A : Matrix m n R} {j : n}
    (hcol : ∀ i, A i j ≠ 0) : A.colNnz j = Fintype.card m := by
  have hEq : A.colSupport j = Set.univ := by ext i; simp [hcol i]
  rw [colNnz_def, hEq, Set.ncard_univ, Nat.card_eq_fintype_card]

/-- The number of nonzero entries in row `i` of `A` (equal to `0` if infinite). -/
noncomputable def rowNnz (A : Matrix m n R) (i : m) : ℕ :=
  (A.rowSupport i).ncard

theorem rowNnz_def (A : Matrix m n R) (i : m) :
    A.rowNnz i = (A.rowSupport i).ncard := rfl

@[simp, grind =] theorem rowNnz_zero (i : m) :
    (0 : Matrix m n R).rowNnz i = 0 := by simp [rowNnz_def]

/-- The number of nonzero entries in row `i` of `A` is at most `Fintype.card n`. -/
theorem rowNnz_le_card [Fintype n] (A : Matrix m n R) (i : m) :
    A.rowNnz i ≤ Fintype.card n := by
  rw [rowNnz_def, ← Nat.card_eq_fintype_card]
  exact Set.ncard_le_card (A.rowSupport i)

@[simp, grind =] theorem rowNnz_eq_zero_iff [Finite n] {A : Matrix m n R} {i : m} :
    A.rowNnz i = 0 ↔ ∀ j, A i j = 0 := by
  rw [rowNnz_def, Set.ncard_eq_zero (Set.toFinite _)]
  exact ⟨fun h j ↦ by_contra fun hij ↦ (h ▸ hij : j ∈ (∅ : Set n)),
    fun h ↦ by ext j; simp [h j]⟩

@[simp, grind =] theorem colNnz_transpose (A : Matrix m n R) (i : m) :
    Aᵀ.colNnz i = A.rowNnz i := rfl

@[simp, grind =] theorem rowNnz_transpose (A : Matrix m n R) (j : n) :
    Aᵀ.rowNnz j = A.colNnz j := rfl

private theorem ncard_eq_sum_ite {α : Type*} [Fintype α] (s : Set α) [DecidablePred (· ∈ s)] :
    s.ncard = ∑ x : α, if x ∈ s then 1 else 0 := by
  rw [Set.ncard_eq_toFinset_card' s, Finset.sum_boole, Nat.cast_id]
  congr 1; ext x; simp

/-- Double counting by rows: the sum of all row nonzero counts equals `A.nnz`. -/
theorem sum_rowNnz_eq_nnz [Fintype m] [Finite n] (A : Matrix m n R) :
    ∑ i, A.rowNnz i = A.nnz := by
  classical
  let _ := Fintype.ofFinite n
  simp_rw [rowNnz_def, nnz_def, ncard_eq_sum_ite, mem_rowSupport_iff, mem_supportPattern_iff]
  rw [Fintype.sum_prod_type]

/-- Double counting by columns: the sum of all column nonzero counts equals `A.nnz`. -/
theorem sum_colNnz_eq_nnz [Finite m] [Fintype n] (A : Matrix m n R) :
    ∑ j, A.colNnz j = A.nnz := by
  simpa only [rowNnz_transpose, nnz_transpose] using sum_rowNnz_eq_nnz Aᵀ

/-- Row-column double counting identity: `∑ i, A.rowNnz i = ∑ j, A.colNnz j`. -/
theorem sum_rowNnz_eq_sum_colNnz [Fintype m] [Fintype n] (A : Matrix m n R) :
    ∑ i, A.rowNnz i = ∑ j, A.colNnz j :=
  (sum_rowNnz_eq_nnz A).trans (sum_colNnz_eq_nnz A).symm

/-- Heavy-tail row density bound: if every row in `S` has at least `d` nonzero entries, then
`S.card * d ≤ A.nnz`. -/
theorem card_mul_le_nnz_of_rowNnz [Finite m] [Finite n] (A : Matrix m n R)
    {S : Finset m} {d : ℕ} (hS : ∀ i ∈ S, d ≤ A.rowNnz i) :
    S.card * d ≤ A.nnz := by
  let _ := Fintype.ofFinite m
  calc
    S.card * d = ∑ _i ∈ S, d := by simp
    _ ≤ ∑ i ∈ S, A.rowNnz i := Finset.sum_le_sum hS
    _ ≤ ∑ i, A.rowNnz i := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    _ = A.nnz := sum_rowNnz_eq_nnz A

/-- Heavy-tail column density bound: if every column in `T` has at least `d` nonzero entries,
then `T.card * d ≤ A.nnz`. -/
theorem card_mul_le_nnz_of_colNnz [Finite m] [Finite n] (A : Matrix m n R)
    {T : Finset n} {d : ℕ} (hT : ∀ j ∈ T, d ≤ A.colNnz j) :
    T.card * d ≤ A.nnz := by
  simpa only [rowNnz_transpose, nnz_transpose] using
    card_mul_le_nnz_of_rowNnz Aᵀ (S := T) (d := d) (by simpa only [rowNnz_transpose] using hT)

end Zero

section AddGroup
variable [AddGroup R]

@[simp, grind =] theorem colSupport_neg (A : Matrix m n R) (j : n) :
    (-A).colSupport j = A.colSupport j := by ext i; simp

@[simp, grind =] theorem rowSupport_neg (A : Matrix m n R) (i : m) :
    (-A).rowSupport i = A.rowSupport i := by ext j; simp

@[simp, grind =] theorem colNnz_neg (A : Matrix m n R) (j : n) :
    (-A).colNnz j = A.colNnz j := by simp [colNnz_def]

@[simp, grind =] theorem rowNnz_neg (A : Matrix m n R) (i : m) :
    (-A).rowNnz i = A.rowNnz i := by simp [rowNnz_def]

end AddGroup

end RowColSupport

/-! ### 2. Interior-point normal-equations matrix and dense-column clique fill-in -/

section NormalMatrix
variable {m n R : Type*}

section CommSemiring
variable [Fintype n] [DecidableEq n] [CommSemiring R]

/-- The interior-point normal-equations matrix `A * diagonal d * Aᵀ` associated to a constraint
matrix `A : Matrix m n R` and diagonal scaling weights `d : n → R`. -/
def normalMatrix (A : Matrix m n R) (d : n → R) : Matrix m m R :=
  A * Matrix.diagonal d * Aᵀ

theorem normalMatrix_def (A : Matrix m n R) (d : n → R) :
    A.normalMatrix d = A * Matrix.diagonal d * Aᵀ := rfl

@[simp, grind =] theorem normalMatrix_apply (A : Matrix m n R) (d : n → R) (i i' : m) :
    A.normalMatrix d i i' = ∑ j, A i j * d j * A i' j := by
  rw [normalMatrix_def, Matrix.mul_apply]; simp [Matrix.mul_diagonal]

@[simp, grind =] theorem normalMatrix_zero_left (d : n → R) :
    (0 : Matrix m n R).normalMatrix d = 0 := by simp [normalMatrix_def]

@[simp, grind =] theorem normalMatrix_zero_right (A : Matrix m n R) :
    A.normalMatrix 0 = 0 := by ext i i'; simp

/-- The normal-equations matrix `A.normalMatrix d` is symmetric. -/
theorem isSymm_normalMatrix (A : Matrix m n R) (d : n → R) : (A.normalMatrix d).IsSymm := by
  ext i i'
  simp only [transpose_apply, normalMatrix_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Additivity of `normalMatrix` in the diagonal weight vector `d`. -/
theorem normalMatrix_add_right (A : Matrix m n R) (d₁ d₂ : n → R) :
    A.normalMatrix (d₁ + d₂) = A.normalMatrix d₁ + A.normalMatrix d₂ := by
  ext i i'
  simp only [normalMatrix_apply, Pi.add_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Homogeneity of `normalMatrix` in the diagonal weight vector `d`. -/
theorem normalMatrix_smul_right (A : Matrix m n R) (c : R) (d : n → R) :
    A.normalMatrix (c • d) = c • A.normalMatrix d := by
  ext i i'
  simp only [normalMatrix_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

end CommSemiring

section StrictOrderedRing
variable [Fintype n] [DecidableEq n] [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Over a strictly ordered commutative ring, every diagonal entry of `A.normalMatrix d` is
nonnegative whenever `d ≥ 0`. -/
theorem normalMatrix_diag_nonneg {A : Matrix m n R} {d : n → R} (hd : ∀ j, 0 ≤ d j) (i : m) :
    0 ≤ A.normalMatrix d i i := by
  rw [normalMatrix_apply]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  calc
    0 ≤ d j * (A i j * A i j) := mul_nonneg (hd j) (mul_self_nonneg (A i j))
    _ = A i j * d j * A i j := by ring

/-- Dense-column entry positivity: if `d > 0`, `A ≥ 0`, and both rows `i, i'` lie in the support
of column `j₀`, then `(A.normalMatrix d) i i' > 0`. -/
theorem normalMatrix_pos_of_mem_colSupport {A : Matrix m n R} {d : n → R} {j₀ : n} {i i' : m}
    (hd : ∀ j, 0 < d j) (hA : ∀ r c, 0 ≤ A r c)
    (hi : i ∈ A.colSupport j₀) (hi' : i' ∈ A.colSupport j₀) :
    0 < A.normalMatrix d i i' := by
  rw [normalMatrix_apply]
  refine Finset.sum_pos' (fun j _ ↦ mul_nonneg (mul_nonneg (hA i j) (hd j).le) (hA i' j))
    ⟨j₀, Finset.mem_univ j₀, ?_⟩
  exact mul_pos (mul_pos (lt_of_le_of_ne (hA i j₀) (Ne.symm hi)) (hd j₀))
    (lt_of_le_of_ne (hA i' j₀) (Ne.symm hi'))

/-- Dense-column clique inclusion: under `d > 0` and `A ≥ 0`, column `j₀` generates a complete
clique `A.colSupport j₀ ×ˢ A.colSupport j₀` inside `(A.normalMatrix d).supportPattern`. -/
theorem colSupport_prod_subset_supportPattern_normalMatrix {A : Matrix m n R} {d : n → R}
    {j₀ : n} (hd : ∀ j, 0 < d j) (hA : ∀ r c, 0 ≤ A r c) :
    A.colSupport j₀ ×ˢ A.colSupport j₀ ⊆ (A.normalMatrix d).supportPattern :=
  fun _ ⟨hi, hi'⟩ ↦ ne_of_gt (normalMatrix_pos_of_mem_colSupport hd hA hi hi')

/-- Exact support characterization of `A.normalMatrix d` under `d > 0` and `A ≥ 0`: the support
of `A * diagonal d * Aᵀ` is the union of column cliques `A.colSupport j ×ˢ A.colSupport j`. -/
theorem supportPattern_normalMatrix_eq_iUnion {A : Matrix m n R} {d : n → R}
    (hd : ∀ j, 0 < d j) (hA : ∀ r c, 0 ≤ A r c) :
    (A.normalMatrix d).supportPattern = ⋃ j, A.colSupport j ×ˢ A.colSupport j := by
  refine Set.Subset.antisymm ?_
    (Set.iUnion_subset fun j ↦ colSupport_prod_subset_supportPattern_normalMatrix hd hA)
  rintro ⟨i, i'⟩ hne
  rw [mem_supportPattern_iff, normalMatrix_apply] at hne
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact Set.mem_iUnion.mpr ⟨j, fun h0 ↦ hj (by simp [h0]), fun h0 ↦ hj (by simp [h0])⟩

/-- Dense-column quadratic fill-in lower bound: under `d > 0` and `A ≥ 0`, any column `j₀`
contributes at least `(A.colNnz j₀) ^ 2` nonzero entries to `A.normalMatrix d`. -/
theorem colNnz_sq_le_nnz_normalMatrix [Finite m] {A : Matrix m n R} {d : n → R} {j₀ : n}
    (hd : ∀ j, 0 < d j) (hA : ∀ r c, 0 ≤ A r c) :
    (A.colNnz j₀) ^ 2 ≤ (A.normalMatrix d).nnz := by
  rw [sq, colNnz_def, ← Set.ncard_prod, nnz_def]
  exact Set.ncard_le_ncard
    (colSupport_prod_subset_supportPattern_normalMatrix hd hA) (Set.toFinite _)

/-- Full fill-in corollary: under `d > 0` and `A ≥ 0`, a single completely dense column `j₀`
forces `A.normalMatrix d` to have all `Fintype.card m ^ 2` entries nonzero. -/
theorem nnz_normalMatrix_eq_card_sq_of_forall_ne_zero [Fintype m] {A : Matrix m n R} {d : n → R}
    {j₀ : n} (hd : ∀ j, 0 < d j) (hA : ∀ r c, 0 ≤ A r c) (hcol : ∀ i, A i j₀ ≠ 0) :
    (A.normalMatrix d).nnz = Fintype.card m ^ 2 := by
  refine le_antisymm (by rw [sq]; exact (A.normalMatrix d).nnz_le_card_mul) ?_
  rw [← colNnz_eq_card_of_forall_ne_zero hcol]
  exact colNnz_sq_le_nnz_normalMatrix hd hA

end StrictOrderedRing

/-- Non-vacuity witness on `Fin 2`: a single dense column in a `2 × 2` nonnegative matrix has
`colNnz 0 = 2` while its normal-equations matrix is completely dense with `nnz = 4`. -/
theorem exists_normalMatrix_full_clique_fill_in_fin_two (R : Type*) [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] :
    ∃ (A : Matrix (Fin 2) (Fin 2) R) (d : Fin 2 → R),
      (∀ j, 0 < d j) ∧ (∀ i j, 0 ≤ A i j) ∧
      A.colNnz 0 = 2 ∧ (A.normalMatrix d).nnz = 4 := by
  let A : Matrix (Fin 2) (Fin 2) R := Matrix.of fun _ j ↦ if j = 0 then (1 : R) else 0
  let d : Fin 2 → R := fun _ ↦ (1 : R)
  have hA : ∀ i j, 0 ≤ A i j := fun _ j ↦ by by_cases hj : j = 0 <;> simp [A, hj]
  have hcol : ∀ i, A i 0 ≠ 0 := fun _ ↦ by simp [A]
  refine ⟨A, d, fun _ ↦ zero_lt_one, hA, ?_, ?_⟩
  · simpa using colNnz_eq_card_of_forall_ne_zero hcol
  · simpa using nnz_normalMatrix_eq_card_sq_of_forall_ne_zero (d := d)
      (fun _ ↦ zero_lt_one) hA hcol

/-- Sharpness witness on `Fin 2`: dropping `∀ i j, 0 ≤ A i j` allows exact off-diagonal
cancellation in `A.normalMatrix d`, yielding `(A.normalMatrix d).nnz < (A.colNnz 0) ^ 2` even
when `d > 0` and column `0` is completely nonzero. -/
theorem exists_normalMatrix_cancellation_lt_colNnz_sq_fin_two (R : Type*) [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] :
    ∃ (A : Matrix (Fin 2) (Fin 2) R) (d : Fin 2 → R),
      (∀ j, 0 < d j) ∧ A.colNnz 0 = 2 ∧ (A.normalMatrix d).nnz < (A.colNnz 0) ^ 2 := by
  let A : Matrix (Fin 2) (Fin 2) R :=
    Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then (-1 : R) else 1
  let d : Fin 2 → R := fun _ ↦ 1
  have hcol : A.colNnz 0 = 2 := by
    simpa using colNnz_eq_card_of_forall_ne_zero (A := A) (j := 0) (fun _ ↦ by simp [A])
  have h01 : A.normalMatrix d 0 1 = 0 := by simp [A, d, normalMatrix_apply, Fin.sum_univ_two]
  have h10 : A.normalMatrix d 1 0 = 0 := by simp [A, d, normalMatrix_apply, Fin.sum_univ_two]
  have hsub : (A.normalMatrix d).supportPattern ⊆ {(0, 0), (1, 1)} := by
    rintro ⟨i, i'⟩ hne
    fin_cases i <;> fin_cases i' <;> simp_all
  have hnnz : (A.normalMatrix d).nnz ≤ 2 := by
    rw [nnz_def]
    calc
      (A.normalMatrix d).supportPattern.ncard
          ≤ ({(0, 0), (1, 1)} : Set (Fin 2 × Fin 2)).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ ({(1, 1)} : Set (Fin 2 × Fin 2)).ncard + 1 := Set.ncard_insert_le _ _
      _ = 2 := by simp
  refine ⟨A, d, fun _ ↦ zero_lt_one, hcol, ?_⟩
  rw [hcol]; omega

end NormalMatrix

end Matrix

namespace Optimization

/-! ### 3. Solver outcomes and portfolio solvability -/

section SolverPortfolio

/-- Terminal status of a solver run on an optimization instance: optimal with reported runtime
`time`, time limit exceeded (`timeout`), solver error (`error`), or not executed (`notRun`). -/
inductive SolverOutcome : Type where
  | optimal (time : ℝ)
  | timeout
  | error
  | notRun

/-- `SolverOutcome` is nontrivial (`timeout ≠ error`). -/
instance : Nontrivial SolverOutcome :=
  ⟨⟨.timeout, .error, SolverOutcome.noConfusion⟩⟩

/-- Predicate asserting that a solver run terminated with an optimal status at some runtime. -/
def IsOptimalOutcome (o : SolverOutcome) : Prop :=
  ∃ t : ℝ, o = .optimal t

theorem isOptimalOutcome_def (o : SolverOutcome) :
    IsOptimalOutcome o ↔ ∃ t : ℝ, o = .optimal t := Iff.rfl

@[simp, grind =] theorem isOptimalOutcome_iff {o : SolverOutcome} :
    IsOptimalOutcome o ↔ ∃ t : ℝ, o = .optimal t := Iff.rfl

theorem isOptimalOutcome_optimal (t : ℝ) : IsOptimalOutcome (.optimal t) := ⟨t, rfl⟩

theorem not_isOptimalOutcome_timeout : ¬ IsOptimalOutcome .timeout := by simp

theorem not_isOptimalOutcome_error : ¬ IsOptimalOutcome .error := by simp

theorem not_isOptimalOutcome_notRun : ¬ IsOptimalOutcome .notRun := by simp

/-- Non-vacuity witness on `Fin 2`: a two-entry solver outcome family whose entries are all
optimal. -/
theorem exists_isOptimalOutcome_fin_two :
    ∃ f : Fin 2 → SolverOutcome, ∀ i, IsOptimalOutcome (f i) :=
  ⟨fun i ↦ .optimal (i : ℝ), fun i ↦ isOptimalOutcome_optimal (i : ℝ)⟩

/-- Non-tautology witness on `Fin 2`: a two-entry solver outcome family with no optimal entries. -/
theorem exists_not_isOptimalOutcome_fin_two :
    ∃ f : Fin 2 → SolverOutcome, ∀ i, ¬ IsOptimalOutcome (f i) :=
  ⟨fun i ↦ if i = 0 then .timeout else .error, fun i ↦ by
    fin_cases i
    · exact not_isOptimalOutcome_timeout
    · exact not_isOptimalOutcome_error⟩

variable {σ ι : Type*}

/-- Predicate asserting that instance `I` is solved by at least one solver in the finite
portfolio `S` with respect to the per-solver solvability relation `solved`. -/
def IsSolvedByPortfolio (S : Finset σ) (solved : σ → ι → Prop) (I : ι) : Prop :=
  ∃ s ∈ S, solved s I

theorem isSolvedByPortfolio_def (S : Finset σ) (solved : σ → ι → Prop) (I : ι) :
    IsSolvedByPortfolio S solved I ↔ ∃ s ∈ S, solved s I := Iff.rfl

@[simp, grind =] theorem isSolvedByPortfolio_iff {S : Finset σ} {solved : σ → ι → Prop}
    {I : ι} : IsSolvedByPortfolio S solved I ↔ ∃ s ∈ S, solved s I := Iff.rfl

/-- Portfolio solvability is monotone under enlarging the solver portfolio `S ⊆ T`. -/
theorem IsSolvedByPortfolio.mono {S T : Finset σ} {solved : σ → ι → Prop} {I : ι}
    (hST : S ⊆ T) (h : IsSolvedByPortfolio S solved I) : IsSolvedByPortfolio T solved I := by
  obtain ⟨s, hs, hsol⟩ := h
  exact ⟨s, hST hs, hsol⟩

theorem isSolvedByPortfolio_of_mem {S : Finset σ} {solved : σ → ι → Prop} {s : σ} {I : ι}
    (hs : s ∈ S) (hsol : solved s I) : IsSolvedByPortfolio S solved I := ⟨s, hs, hsol⟩

theorem not_isSolvedByPortfolio_empty (solved : σ → ι → Prop) (I : ι) :
    ¬ IsSolvedByPortfolio (∅ : Finset σ) solved I := by simp

theorem isSolvedByPortfolio_singleton_iff (s : σ) (solved : σ → ι → Prop) (I : ι) :
    IsSolvedByPortfolio {s} solved I ↔ solved s I := by simp

theorem isSolvedByPortfolio_union_iff [DecidableEq σ] (S T : Finset σ)
    (solved : σ → ι → Prop) (I : ι) :
    IsSolvedByPortfolio (S ∪ T) solved I ↔
      IsSolvedByPortfolio S solved I ∨ IsSolvedByPortfolio T solved I := by
  simp only [isSolvedByPortfolio_iff, Finset.mem_union]
  refine ⟨?_, ?_⟩
  · rintro ⟨s, hS | hT, hsol⟩
    · exact Or.inl ⟨s, hS, hsol⟩
    · exact Or.inr ⟨s, hT, hsol⟩
  · rintro (⟨s, hS, hsol⟩ | ⟨s, hT, hsol⟩)
    · exact ⟨s, Or.inl hS, hsol⟩
    · exact ⟨s, Or.inr hT, hsol⟩

/-- Non-vacuity witness on `Fin 2`: a two-solver portfolio on `Fin 2` solves instance `0`. -/
theorem exists_isSolvedByPortfolio_fin_two :
    ∃ (S : Finset (Fin 2)) (solved : Fin 2 → Fin 2 → Prop) (I : Fin 2),
      IsSolvedByPortfolio S solved I :=
  ⟨Finset.univ, fun s I ↦ s = I, 0, ⟨0, Finset.mem_univ 0, rfl⟩⟩

/-- Non-tautology witness on `Fin 2`: a nonempty single-solver portfolio `{0} ⊆ Fin 2` fails to
solve instance `1` when solver `s` solves only instance `s`. -/
theorem exists_not_isSolvedByPortfolio_fin_two :
    ∃ (S : Finset (Fin 2)) (solved : Fin 2 → Fin 2 → Prop) (I : Fin 2),
      S.Nonempty ∧ ¬ IsSolvedByPortfolio S solved I :=
  ⟨{0}, fun s I ↦ s = I, 1, Finset.singleton_nonempty 0, by simp⟩

end SolverPortfolio

/-! ### 4. Virtual best (oracle portfolio) runtime operator -/

section VirtualBest
variable {σ ι : Type*}

/-- The virtual best (oracle portfolio) runtime of a nonempty finite solver portfolio `S` with
runtime function `t : σ → ℝ`, defined as the guarded minimum `S.inf' hS t`. -/
def virtualBestTime (S : Finset σ) (hS : S.Nonempty) (t : σ → ℝ) : ℝ :=
  S.inf' hS t

theorem virtualBestTime_def (S : Finset σ) (hS : S.Nonempty) (t : σ → ℝ) :
    virtualBestTime S hS t = S.inf' hS t := rfl

@[simp, grind =] theorem virtualBestTime_singleton (s : σ) (h : ({s} : Finset σ).Nonempty)
    (t : σ → ℝ) : virtualBestTime {s} h t = t s := by
  simp [virtualBestTime_def]

/-- The virtual best runtime is at most the runtime of every solver in the portfolio. -/
theorem virtualBestTime_le {S : Finset σ} (hS : S.Nonempty) (t : σ → ℝ)
    {s : σ} (hs : s ∈ S) : virtualBestTime S hS t ≤ t s :=
  Finset.inf'_le t hs

theorem le_virtualBestTime_iff {S : Finset σ} (hS : S.Nonempty) {t : σ → ℝ} {c : ℝ} :
    c ≤ virtualBestTime S hS t ↔ ∀ s ∈ S, c ≤ t s :=
  Finset.le_inf'_iff hS t

/-- Some solver in the nonempty portfolio `S` attains `virtualBestTime S hS t`. -/
theorem exists_mem_eq_virtualBestTime (S : Finset σ) (hS : S.Nonempty) (t : σ → ℝ) :
    ∃ s ∈ S, t s = virtualBestTime S hS t := by
  obtain ⟨s, hs, hEq⟩ := Finset.exists_mem_eq_inf' hS t
  exact ⟨s, hs, hEq.symm⟩

/-- Enlarging a solver portfolio cannot increase its virtual best runtime. -/
theorem virtualBestTime_le_of_subset {S T : Finset σ} (hS : S.Nonempty) (hT : T.Nonempty)
    (hST : S ⊆ T) (t : σ → ℝ) :
    virtualBestTime T hT t ≤ virtualBestTime S hS t := by
  obtain ⟨s, hs, hEq⟩ := exists_mem_eq_virtualBestTime S hS t
  rw [← hEq]; exact virtualBestTime_le hT t (hST hs)

/-- Monotonicity of `virtualBestTime` under pointwise runtime comparison on `S`. -/
theorem virtualBestTime_mono {S : Finset σ} (hS : S.Nonempty) {t₁ t₂ : σ → ℝ}
    (h : ∀ s ∈ S, t₁ s ≤ t₂ s) :
    virtualBestTime S hS t₁ ≤ virtualBestTime S hS t₂ := by
  obtain ⟨s, hs, hEq⟩ := exists_mem_eq_virtualBestTime S hS t₂
  rw [← hEq]; exact (virtualBestTime_le hS t₁ hs).trans (h s hs)

/-- If every solver in `S` has strictly positive runtime, then `0 < virtualBestTime S hS t`. -/
theorem virtualBestTime_pos {S : Finset σ} (hS : S.Nonempty) {t : σ → ℝ}
    (ht : ∀ s ∈ S, 0 < t s) : 0 < virtualBestTime S hS t := by
  obtain ⟨s, hs, hEq⟩ := exists_mem_eq_virtualBestTime S hS t
  rw [← hEq]; exact ht s hs

/-- Pointwise non-dominance implies that for every solver `s ∈ S`, there is a benchmark instance
`I ∈ B` where the virtual best portfolio is strictly faster than `s`. -/
theorem exists_virtualBestTime_lt_of_no_dominant {S : Finset σ} (hS : S.Nonempty)
    {B : Finset ι} {t : σ → ι → ℝ}
    (hnd : ∀ s ∈ S, ∃ I ∈ B, ∃ s' ∈ S, t s' I < t s I) {s : σ} (hs : s ∈ S) :
    ∃ I ∈ B, virtualBestTime S hS (fun r ↦ t r I) < t s I := by
  obtain ⟨I, hI, s', hs', hlt⟩ := hnd s hs
  exact ⟨I, hI, lt_of_le_of_lt (virtualBestTime_le hS (fun r ↦ t r I) hs') hlt⟩

/-- Total virtual best runtime across `B` is at most the total runtime of any `s ∈ S`. -/
theorem sum_virtualBestTime_le_sum {S : Finset σ} (hS : S.Nonempty)
    (B : Finset ι) (t : σ → ι → ℝ) {s : σ} (hs : s ∈ S) :
    ∑ I ∈ B, virtualBestTime S hS (fun r ↦ t r I) ≤ ∑ I ∈ B, t s I :=
  Finset.sum_le_sum fun I _ ↦ virtualBestTime_le hS (fun r ↦ t r I) hs

/-- Aggregate strict dominance of the virtual best portfolio: if no single solver in `S`
dominates across `B`, then the total virtual best runtime on `B` is strictly smaller than the
total runtime of every individual solver `s ∈ S`. -/
theorem sum_virtualBestTime_lt_sum_of_no_dominant {S : Finset σ} (hS : S.Nonempty)
    {B : Finset ι} {t : σ → ι → ℝ}
    (hnd : ∀ s ∈ S, ∃ I ∈ B, ∃ s' ∈ S, t s' I < t s I) {s : σ} (hs : s ∈ S) :
    ∑ I ∈ B, virtualBestTime S hS (fun r ↦ t r I) < ∑ I ∈ B, t s I := by
  obtain ⟨I₀, hI₀, hlt⟩ := exists_virtualBestTime_lt_of_no_dominant hS hnd hs
  exact Finset.sum_lt_sum (fun I _ ↦ virtualBestTime_le hS (fun r ↦ t r I) hs)
    ⟨I₀, hI₀, hlt⟩

/-- Virtual best vs. single best solver: under non-dominance across `B`, total virtual best
runtime is strictly smaller than the minimum total runtime of any single solver in `S`. -/
theorem sum_virtualBestTime_lt_virtualBest_sum_of_no_dominant {S : Finset σ} (hS : S.Nonempty)
    {B : Finset ι} {t : σ → ι → ℝ}
    (hnd : ∀ s ∈ S, ∃ I ∈ B, ∃ s' ∈ S, t s' I < t s I) :
    ∑ I ∈ B, virtualBestTime S hS (fun r ↦ t r I) <
      virtualBestTime S hS (fun s ↦ ∑ I ∈ B, t s I) := by
  obtain ⟨s, hs, hEq⟩ := exists_mem_eq_virtualBestTime S hS (fun s ↦ ∑ I ∈ B, t s I)
  rw [← hEq]; exact sum_virtualBestTime_lt_sum_of_no_dominant hS hnd hs

/-- Non-vacuity witness on `Fin 2`: two complementary solvers on two instances have strictly
smaller total virtual best runtime than every individual solver. -/
theorem exists_virtualBestTime_strictly_better_fin_two :
    ∃ (t : Fin 2 → Fin 2 → ℝ),
      ∀ s : Fin 2,
        ∑ I : Fin 2, virtualBestTime Finset.univ Finset.univ_nonempty (fun r ↦ t r I) <
          ∑ I : Fin 2, t s I := by
  let t : Fin 2 → Fin 2 → ℝ := fun s I ↦ if s = I then 1 else 2
  refine ⟨t, fun s ↦ sum_virtualBestTime_lt_sum_of_no_dominant
    Finset.univ_nonempty (B := Finset.univ) (t := t) ?_ (Finset.mem_univ s)⟩
  intro r _
  fin_cases r
  · exact ⟨1, Finset.mem_univ 1, 1, Finset.mem_univ 1, by simp [t]⟩
  · exact ⟨0, Finset.mem_univ 0, 0, Finset.mem_univ 0, by simp [t]⟩

end VirtualBest

/-! ### 5. Geometric mean dimension, relative speedup, and relative deviation -/

section BenchmarkMetrics

/-- Geometric mean constraint dimension `√(m · n)` of an `m × n` linear program. -/
noncomputable def geomMeanDim (m n : ℕ) : ℝ :=
  Real.sqrt ((m : ℝ) * (n : ℝ))

theorem geomMeanDim_def (m n : ℕ) : geomMeanDim m n = Real.sqrt ((m : ℝ) * (n : ℝ)) := rfl

/-- The geometric mean dimension `geomMeanDim m n` is always nonnegative. -/
theorem geomMeanDim_nonneg (m n : ℕ) : 0 ≤ geomMeanDim m n := Real.sqrt_nonneg _

/-- Symmetry of the geometric mean dimension: `geomMeanDim m n = geomMeanDim n m`. -/
theorem geomMeanDim_comm (m n : ℕ) : geomMeanDim m n = geomMeanDim n m := by
  rw [geomMeanDim_def, geomMeanDim_def, mul_comm]

@[simp, grind =] theorem geomMeanDim_sq (m n : ℕ) :
    geomMeanDim m n ^ 2 = (m : ℝ) * (n : ℝ) :=
  Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n))

@[simp, grind =] theorem geomMeanDim_zero_left (n : ℕ) : geomMeanDim 0 n = 0 := by
  simp [geomMeanDim_def]

@[simp, grind =] theorem geomMeanDim_zero_right (m : ℕ) : geomMeanDim m 0 = 0 := by
  simp [geomMeanDim_def]

@[simp, grind =] theorem geomMeanDim_self (n : ℕ) : geomMeanDim n n = (n : ℝ) := by
  rw [geomMeanDim_def, Real.sqrt_mul_self (Nat.cast_nonneg n)]

theorem geomMeanDim_pos_iff {m n : ℕ} : 0 < geomMeanDim m n ↔ 0 < m ∧ 0 < n := by
  rw [geomMeanDim_def, Real.sqrt_pos, ← Nat.cast_mul, Nat.cast_pos,
    Nat.pos_iff_ne_zero, mul_ne_zero_iff, ← Nat.pos_iff_ne_zero, ← Nat.pos_iff_ne_zero]

/-- AM–GM bound: `geomMeanDim m n ≤ (m + n) / 2`. -/
theorem geomMeanDim_le_arith_mean (m n : ℕ) :
    geomMeanDim m n ≤ ((m : ℝ) + (n : ℝ)) / 2 := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hsq : 0 ≤ (Real.sqrt m - Real.sqrt n) ^ 2 := sq_nonneg _
  rw [geomMeanDim_def, Real.sqrt_mul hm]
  nlinarith [Real.sq_sqrt hm, Real.sq_sqrt hn]

/-- Relative speedup `tBase / tMethod` of a candidate method with runtime `tMethod` against a
baseline runtime `tBase`. Meaningful for strictly positive runtimes `tBase, tMethod > 0`. -/
noncomputable def relativeSpeedup (tBase tMethod : ℝ) : ℝ :=
  tBase / tMethod

theorem relativeSpeedup_def (tBase tMethod : ℝ) :
    relativeSpeedup tBase tMethod = tBase / tMethod := rfl

theorem relativeSpeedup_pos {tBase tMethod : ℝ} (hBase : 0 < tBase) (hMethod : 0 < tMethod) :
    0 < relativeSpeedup tBase tMethod := div_pos hBase hMethod

theorem relativeSpeedup_self {t : ℝ} (ht : 0 < t) : relativeSpeedup t t = 1 :=
  div_self (ne_of_gt ht)

theorem relativeSpeedup_eq_one_iff {tBase tMethod : ℝ} (hMethod : 0 < tMethod) :
    relativeSpeedup tBase tMethod = 1 ↔ tBase = tMethod := by
  rw [relativeSpeedup_def, div_eq_one_iff_eq (ne_of_gt hMethod)]

/-- For `tMethod > 0`, `1 < relativeSpeedup tBase tMethod ↔ tMethod < tBase`. -/
theorem one_lt_relativeSpeedup_iff {tBase tMethod : ℝ} (hMethod : 0 < tMethod) :
    1 < relativeSpeedup tBase tMethod ↔ tMethod < tBase := by
  rw [relativeSpeedup_def, one_lt_div hMethod]

theorem relativeSpeedup_lt_one_iff {tBase tMethod : ℝ} (hMethod : 0 < tMethod) :
    relativeSpeedup tBase tMethod < 1 ↔ tBase < tMethod := by
  rw [relativeSpeedup_def, div_lt_one hMethod]

theorem one_le_relativeSpeedup_iff {tBase tMethod : ℝ} (hMethod : 0 < tMethod) :
    1 ≤ relativeSpeedup tBase tMethod ↔ tMethod ≤ tBase := by
  rw [relativeSpeedup_def, one_le_div hMethod]

theorem relativeSpeedup_le_one_iff {tBase tMethod : ℝ} (hMethod : 0 < tMethod) :
    relativeSpeedup tBase tMethod ≤ 1 ↔ tBase ≤ tMethod := by
  rw [relativeSpeedup_def, div_le_one hMethod]

/-- Inversion exchanges baseline and candidate method in `relativeSpeedup`. -/
theorem relativeSpeedup_inv (tBase tMethod : ℝ) :
    (relativeSpeedup tBase tMethod)⁻¹ = relativeSpeedup tMethod tBase :=
  inv_div tBase tMethod

/-- Multiplicative transitivity of `relativeSpeedup` across an intermediate positive runtime. -/
theorem relativeSpeedup_mul_trans {t₁ t₂ t₃ : ℝ} (h₂ : 0 < t₂) :
    relativeSpeedup t₁ t₂ * relativeSpeedup t₂ t₃ = relativeSpeedup t₁ t₃ := by
  rw [relativeSpeedup_def, relativeSpeedup_def, relativeSpeedup_def]
  field_simp [ne_of_gt h₂]

/-- Logarithmic speedup decomposes as `log tBase - log tMethod` for positive runtimes. -/
theorem log_relativeSpeedup {tBase tMethod : ℝ} (hBase : 0 < tBase) (hMethod : 0 < tMethod) :
    Real.log (relativeSpeedup tBase tMethod) = Real.log tBase - Real.log tMethod :=
  Real.log_div (ne_of_gt hBase) (ne_of_gt hMethod)

theorem log_relativeSpeedup_eq_zero_iff {tBase tMethod : ℝ} (hBase : 0 < tBase)
    (hMethod : 0 < tMethod) :
    Real.log (relativeSpeedup tBase tMethod) = 0 ↔ tBase = tMethod := by
  rw [log_relativeSpeedup hBase hMethod, sub_eq_zero,
    Real.log_injOn_pos.eq_iff (Set.mem_Ioi.mpr hBase) (Set.mem_Ioi.mpr hMethod)]

theorem log_relativeSpeedup_pos_iff {tBase tMethod : ℝ} (hBase : 0 < tBase)
    (hMethod : 0 < tMethod) :
    0 < Real.log (relativeSpeedup tBase tMethod) ↔ tMethod < tBase := by
  rw [log_relativeSpeedup hBase hMethod, sub_pos, Real.log_lt_log_iff hMethod hBase]

theorem log_relativeSpeedup_neg_iff {tBase tMethod : ℝ} (hBase : 0 < tBase)
    (hMethod : 0 < tMethod) :
    Real.log (relativeSpeedup tBase tMethod) < 0 ↔ tBase < tMethod := by
  rw [log_relativeSpeedup hBase hMethod, sub_neg, Real.log_lt_log_iff hBase hMethod]

/-- Relative deviation `|t - tAvg| / tAvg` of a measurement `t` from a positive reference value
`tAvg`. -/
noncomputable def relDeviation (t tAvg : ℝ) : ℝ :=
  |t - tAvg| / tAvg

theorem relDeviation_def (t tAvg : ℝ) : relDeviation t tAvg = |t - tAvg| / tAvg := rfl

@[simp, grind =] theorem relDeviation_self (tAvg : ℝ) : relDeviation tAvg tAvg = 0 := by
  simp [relDeviation_def]

/-- Relative deviation is nonnegative whenever `0 ≤ tAvg`. -/
theorem relDeviation_nonneg {t tAvg : ℝ} (hAvg : 0 ≤ tAvg) :
    0 ≤ relDeviation t tAvg := div_nonneg (abs_nonneg _) hAvg

theorem relDeviation_eq_zero_iff {t tAvg : ℝ} (hAvg : 0 < tAvg) :
    relDeviation t tAvg = 0 ↔ t = tAvg := by
  rw [relDeviation_def, div_eq_zero_iff]
  simp [ne_of_gt hAvg, sub_eq_zero]

/-- For `tAvg > 0`, `relDeviation t tAvg ≤ ε ↔ |t - tAvg| ≤ ε * tAvg`. -/
theorem relDeviation_le_iff {t tAvg ε : ℝ} (hAvg : 0 < tAvg) :
    relDeviation t tAvg ≤ ε ↔ |t - tAvg| ≤ ε * tAvg := by
  rw [relDeviation_def, div_le_iff₀ hAvg]

theorem relDeviation_lt_iff {t tAvg ε : ℝ} (hAvg : 0 < tAvg) :
    relDeviation t tAvg < ε ↔ |t - tAvg| < ε * tAvg := by
  rw [relDeviation_def, div_lt_iff₀ hAvg]

/-- Two-sided interval characterization of `relDeviation t tAvg ≤ ε` for `tAvg > 0`. -/
theorem relDeviation_le_iff_bounds {t tAvg ε : ℝ} (hAvg : 0 < tAvg) :
    relDeviation t tAvg ≤ ε ↔ (1 - ε) * tAvg ≤ t ∧ t ≤ (1 + ε) * tAvg := by
  rw [relDeviation_le_iff hAvg, abs_sub_le_iff]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

end BenchmarkMetrics

end Optimization
