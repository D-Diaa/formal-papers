module

public import PaperLib.Combinatorics.Design.Sudoku.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Unit-Sum Linear Systems, Exact Ranks, and Pivot Recovery for Latin Squares and Sudokus

Linear-algebraic theory of 1-based unit-sum systems for Latin squares of order `n` and `l × m`
rectangular Sudoku grids of order `n = l * m`: row-major vectorization (`PaperLib.gridFlattenEquiv`,
`PaperLib.gridFlattenLinearEquiv`), `{0, 1}`-valued incidence matrices (`PaperLib.latinUnitMatrix`,
`PaperLib.sudokuUnitMatrix`), unknown-column submatrices (`PaperLib.unknownColumnSubmatrix`), and
augmented partial-grid matrices (`PaperLib.augmentedSystemMatrix`), exact rank formulas `2 * n - 1`
and `2 * (l * m) - 1 + (l - 1) * (m - 1)` over integral domains, full-rank necessary cardinality
bounds, and unique solvability on canonical pivot-unknown sets (`PaperLib.latinPivotUnknowns`,
`PaperLib.sudokuPivotUnknowns`) over commutative rings.

## Main definitions

- `PaperLib.gridFlattenEquiv`, `PaperLib.gridFlattenLinearEquiv`: row-major bijection and
  `R`-linear equivalence vectorizing `n × n` grids.
- `PaperLib.latinUnitMatrix`, `PaperLib.latinUnitRhs`: `2n × n²` unit-sum incidence matrix and
  constant right-hand side vector `(PaperLib.unitSymbolSum n : R)`.
- `PaperLib.sudokuUnitMatrix`, `PaperLib.sudokuUnitRhs`: `3(lm) × (lm)²` unit-sum incidence
  matrix and constant right-hand side vector `(PaperLib.unitSymbolSum (l * m) : R)`.
- `PaperLib.unknownColumnSubmatrix`, `PaperLib.augmentedSystemMatrix`: column submatrices on
  unknown cells `U` and augmented partial-grid system matrices.
- `PaperLib.latinPivotUnknowns`, `PaperLib.sudokuPivotUnknowns`: canonical pivot-unknown cell sets
  for Latin squares and `l × m` Sudokus.

## Main results

- `PaperLib.mul_add_lt_mul_of_lt`, `PaperLib.gridFlattenEquiv_def`,
  `PaperLib.gridFlattenEquiv_apply`, `PaperLib.gridFlattenEquiv_symm_apply`,
  `PaperLib.gridFlattenLinearEquiv_def`, `PaperLib.gridFlattenLinearEquiv_apply`,
  `PaperLib.gridFlattenLinearEquiv_symm_apply`: vectorization bounds and evaluation laws.
- `PaperLib.latinUnitMatrix_def`, `PaperLib.latinUnitMatrix_apply`,
  `PaperLib.latinUnitMatrix_col_apply`, `PaperLib.latinUnitMatrix_row_apply`,
  `PaperLib.latinUnitRhs_def`, `PaperLib.latinUnitRhs_apply`,
  `PaperLib.latinUnitMatrix_mulVec_iff`, `PaperLib.LatinSquare.latinUnitMatrix_mulVec`:
  Latin square incidence system characterization and solution theorem.
- `PaperLib.sudokuUnitMatrix_def`, `PaperLib.sudokuUnitMatrix_apply`,
  `PaperLib.sudokuUnitMatrix_col_apply`, `PaperLib.sudokuUnitMatrix_row_apply`,
  `PaperLib.sudokuUnitMatrix_block_apply`, `PaperLib.sudokuUnitRhs_def`,
  `PaperLib.sudokuUnitRhs_apply`, `PaperLib.sudokuUnitMatrix_mulVec_iff`,
  `PaperLib.Sudoku.sudokuUnitMatrix_mulVec`: Sudoku incidence system characterization and solution
  theorem.
- `PaperLib.unknownColumnSubmatrix_def`, `PaperLib.unknownColumnSubmatrix_apply`,
  `PaperLib.augmentedSystemMatrix_def`, `PaperLib.augmentedSystemMatrix_inl_apply`,
  `PaperLib.augmentedSystemMatrix_inr_apply`, `PaperLib.rank_augmentedSystemMatrix`,
  `PaperLib.card_le_rank_of_fullColRank`, `PaperLib.card_le_rank_of_fullColRank_augmented`:
  augmented rank decomposition and necessary full-column-rank cardinality bounds.
- `PaperLib.latinPivotUnknowns_def`, `PaperLib.mem_latinPivotUnknowns`,
  `PaperLib.card_latinPivotUnknowns`, `PaperLib.rank_latinUnitMatrix`,
  `PaperLib.rank_unknownColumnSubmatrix_latinPivotUnknowns`,
  `PaperLib.existsUnique_solution_latinPivotUnknowns`, `PaperLib.sudokuPivotUnknowns_def`,
  `PaperLib.mem_sudokuPivotUnknowns`, `PaperLib.card_sudokuPivotUnknowns`,
  `PaperLib.rank_sudokuUnitMatrix`, `PaperLib.rank_unknownColumnSubmatrix_sudokuPivotUnknowns`,
  `PaperLib.existsUnique_solution_sudokuPivotUnknowns`,
  `PaperLib.card_le_of_fullColRank_latinUnitMatrix`,
  `PaperLib.card_le_of_fullColRank_augmentedLatin`,
  `PaperLib.card_le_of_fullColRank_sudokuUnitMatrix`,
  `PaperLib.card_le_of_fullColRank_augmentedSudoku`: canonical pivot counts, exact incidence ranks,
  unique solvability, and cardinality bounds.

## References

- R. A. Bailey, P. J. Cameron, and R. Connelly,
  *Sudoku, Gerechte Designs, Resolutions, Affine Space, Spreads, Reguli, and Hamming Codes*,
  The American Mathematical Monthly, 2008, `doi:10.1080/00029890.2008.11920542`.
- R. M. Pedersen and T. L. Vis, *Sets of Mutually Orthogonal Sudoku Latin Squares*,
  The College Mathematics Journal, 2009, `doi:10.1080/07468342.2009.11922356`.
- G. McGuire, B. Tugemann, and G. Civario,
  *There Is No 16-Clue Sudoku: Solving the Sudoku Minimum Number of Clues Problem via Hitting Set
  Enumeration*, Experimental Mathematics, 2014, `doi:10.1080/10586458.2013.870056`.
- R. A. Brualdi and H. J. Ryser, *Combinatorial Matrix Theory*,
  Cambridge University Press, 1991, `doi:10.1017/cbo9781107325708`.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed.,
  Cambridge University Press, 2012, `doi:10.1017/cbo9781139020411`.
-/

public section

namespace PaperLib

/-! ### Row-major grid flattening -/

section GridFlattening

/-- Arithmetic bound `i * n + j < l * n` whenever `i < l` and `j < n`. -/
lemma mul_add_lt_mul_of_lt {i j l n : ℕ} (hi : i < l) (hj : j < n) : i * n + j < l * n :=
  (Nat.add_lt_add_left hj _).trans_le ((Nat.add_one_mul i n).symm ▸ Nat.mul_le_mul_right n hi)

private lemma div_mul_add_self_of_lt {i j n : ℕ} (hj : j < n) : (i * n + j) / n = i := by
  rw [mul_comm i n, Nat.mul_add_div (Nat.zero_lt_of_lt hj), Nat.div_eq_of_lt hj, add_zero]

private lemma mod_mul_add_self_of_lt {i j n : ℕ} (hj : j < n) : (i * n + j) % n = j := by
  rw [mul_comm i n, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]

private lemma block_coord_inj {q₁ s₁ q₂ s₂ l : ℕ} (hs₁ : s₁ < l) (hs₂ : s₂ < l)
    (h : q₁ * l + s₁ = q₂ * l + s₂) : q₁ = q₂ ∧ s₁ = s₂ := by
  have hl : 0 < l := Nat.zero_lt_of_lt hs₁
  have hd := congrArg (· / l) h; have hrm := congrArg (· % l) h
  rw [mul_comm q₁ l, Nat.mul_add_div hl, Nat.div_eq_of_lt hs₁, add_zero,
    mul_comm q₂ l, Nat.mul_add_div hl, Nat.div_eq_of_lt hs₂, add_zero] at hd
  rw [mul_comm q₁ l, Nat.mul_add_mod, Nat.mod_eq_of_lt hs₁,
    mul_comm q₂ l, Nat.mul_add_mod, Nat.mod_eq_of_lt hs₂] at hrm
  exact ⟨hd, hrm⟩

/-- Row-major bijection `Fin n × Fin n ≃ Fin (n * n)` sending `(i, j)` to `i * n + j`. -/
def gridFlattenEquiv (n : ℕ) : Fin n × Fin n ≃ Fin (n * n) where
  toFun p := ⟨p.1.1 * n + p.2.1, mul_add_lt_mul_of_lt p.1.2 p.2.2⟩
  invFun k :=
    (⟨k.1 / n, Nat.div_lt_of_lt_mul k.2⟩, ⟨k.1 % n, Nat.mod_lt k.1 (pos_left_of_fin_mul k)⟩)
  left_inv p := by
    rcases p with ⟨i, j⟩
    ext <;> [exact div_mul_add_self_of_lt j.2; exact mod_mul_add_self_of_lt j.2]
  right_inv k := by ext; dsimp only; rw [mul_comm (k.1 / n) n]; exact Nat.div_add_mod k.1 n

/-- Definitional unfolding of `gridFlattenEquiv`. -/
theorem gridFlattenEquiv_def (n : ℕ) : gridFlattenEquiv n =
    { toFun := fun p ↦ ⟨p.1.1 * n + p.2.1, mul_add_lt_mul_of_lt p.1.2 p.2.2⟩
      invFun := fun k ↦
        (⟨k.1 / n, Nat.div_lt_of_lt_mul k.2⟩, ⟨k.1 % n, Nat.mod_lt k.1 (pos_left_of_fin_mul k)⟩)
      left_inv := fun p ↦ by
        rcases p with ⟨i, j⟩
        ext
        · dsimp only
          rw [mul_comm i.1 n, Nat.mul_add_div (Nat.zero_lt_of_lt j.2),
            Nat.div_eq_of_lt j.2, add_zero]
        · dsimp only
          rw [mul_comm i.1 n, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
      right_inv := fun k ↦ by
        ext; dsimp only; rw [mul_comm (k.1 / n) n]; exact Nat.div_add_mod k.1 n } := by rfl

/-- Evaluating `gridFlattenEquiv n` at `p : Fin n × Fin n`. -/
@[simp, grind =] theorem gridFlattenEquiv_apply (n : ℕ) (p : Fin n × Fin n) :
    gridFlattenEquiv n p = ⟨p.1.1 * n + p.2.1, mul_add_lt_mul_of_lt p.1.2 p.2.2⟩ := by rfl

/-- Evaluating `(gridFlattenEquiv n).symm` at `k : Fin (n * n)`. -/
@[simp, grind =] theorem gridFlattenEquiv_symm_apply (n : ℕ) (k : Fin (n * n)) :
    (gridFlattenEquiv n).symm k = (⟨k.1 / n, Nat.div_lt_of_lt_mul k.2⟩,
      ⟨k.1 % n, Nat.mod_lt k.1 (pos_left_of_fin_mul k)⟩) := by rfl

/-- Row-major `R`-linear equivalence `(Fin n → Fin n → R) ≃ₗ[R] (Fin (n * n) → R)`. -/
def gridFlattenLinearEquiv (n : ℕ) (R : Type*) [Semiring R] :
    (Fin n → Fin n → R) ≃ₗ[R] (Fin (n * n) → R) where
  toFun A k := A ((gridFlattenEquiv n).symm k).1 ((gridFlattenEquiv n).symm k).2
  invFun x i j := x (gridFlattenEquiv n (i, j))
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  left_inv A := by
    ext i j; exact congrArg (fun p : Fin n × Fin n ↦ A p.1 p.2)
      ((gridFlattenEquiv n).left_inv (i, j))
  right_inv x := by ext k; exact congrArg x ((gridFlattenEquiv n).right_inv k)

/-- Definitional unfolding of `gridFlattenLinearEquiv`. -/
theorem gridFlattenLinearEquiv_def (n : ℕ) (R : Type*) [Semiring R] :
    gridFlattenLinearEquiv n R =
      { toFun := fun A k ↦ A ((gridFlattenEquiv n).symm k).1 ((gridFlattenEquiv n).symm k).2
        invFun := fun x i j ↦ x (gridFlattenEquiv n (i, j))
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        left_inv := fun A ↦ by
          ext i j; exact congrArg (fun p : Fin n × Fin n ↦ A p.1 p.2)
            ((gridFlattenEquiv n).left_inv (i, j))
        right_inv := fun x ↦ by ext k; exact congrArg x ((gridFlattenEquiv n).right_inv k) } := by
  rfl

/-- Evaluating `gridFlattenLinearEquiv n R A` at `k : Fin (n * n)`. -/
@[simp, grind =] theorem gridFlattenLinearEquiv_apply (n : ℕ) (R : Type*) [Semiring R]
    (A : Fin n → Fin n → R) (k : Fin (n * n)) : gridFlattenLinearEquiv n R A k =
      A ((gridFlattenEquiv n).symm k).1 ((gridFlattenEquiv n).symm k).2 := by rfl

/-- Evaluating `(gridFlattenLinearEquiv n R).symm x` at `(i, j)`. -/
@[simp, grind =] theorem gridFlattenLinearEquiv_symm_apply (n : ℕ) (R : Type*) [Semiring R]
    (x : Fin (n * n) → R) (i j : Fin n) :
    (gridFlattenLinearEquiv n R).symm x i j = x (gridFlattenEquiv n (i, j)) := by rfl

private lemma sum_gridFlatten {n : ℕ} {R : Type*} [AddCommMonoid R] (f : Fin (n * n) → R) :
    (∑ k : Fin (n * n), f k) = ∑ i : Fin n, ∑ j : Fin n, f (gridFlattenEquiv n (i, j)) := by
  rw [← (gridFlattenEquiv n).sum_comp, Fintype.sum_prod_type]

private lemma gridFlattenLinearEquiv_apply_flatten (n : ℕ) (R : Type*) [Semiring R]
    (A : Fin n → Fin n → R) (p : Fin n × Fin n) :
    gridFlattenLinearEquiv n R A (gridFlattenEquiv n p) = A p.1 p.2 :=
  congrArg (fun q : Fin n × Fin n ↦ A q.1 q.2) ((gridFlattenEquiv n).left_inv p)

private lemma sum_gridFlatten_col {n : ℕ} {R : Type*} [CommRing R] (f : Fin (n * n) → R)
    (j : Fin n) (hf : ∀ i' j' : Fin n, f (gridFlattenEquiv n (i', j')) = if j' = j then 1 else 0)
    (A : Fin n → Fin n → R) :
    (∑ k : Fin (n * n), f k * gridFlattenLinearEquiv n R A k) = ∑ i : Fin n, A i j := by
  rw [sum_gridFlatten]
  refine Finset.sum_congr rfl fun i _ ↦ (Fintype.sum_eq_single j fun j' hj' ↦ ?_).trans ?_
  · simp only [hf, hj', ↓reduceIte, zero_mul]
  · simp only [hf, ↓reduceIte, one_mul, gridFlattenLinearEquiv_apply_flatten]

private lemma sum_gridFlatten_row {n : ℕ} {R : Type*} [CommRing R] (f : Fin (n * n) → R)
    (i : Fin n) (hf : ∀ i' j' : Fin n, f (gridFlattenEquiv n (i', j')) = if i' = i then 1 else 0)
    (A : Fin n → Fin n → R) :
    (∑ k : Fin (n * n), f k * gridFlattenLinearEquiv n R A k) = ∑ j : Fin n, A i j := by
  rw [sum_gridFlatten]
  refine (Fintype.sum_eq_single i fun i' hi' ↦ Finset.sum_eq_zero fun j _ ↦ ?_).trans
    (Finset.sum_congr rfl fun j _ ↦ ?_)
  · simp only [hf, hi', ↓reduceIte, zero_mul]
  · simp only [hf, ↓reduceIte, one_mul, gridFlattenLinearEquiv_apply_flatten]

end GridFlattening

/-! ### Latin square and Sudoku unit-sum incidence matrices -/

section UnitMatrices

/-- The `2n × n²` unit-sum incidence matrix of order `n` over `R`. -/
def latinUnitMatrix (n : ℕ) (R : Type*) [Zero R] [One R] :
    Matrix (Fin (2 * n)) (Fin (n * n)) R :=
  Matrix.of fun r k ↦ if r.1 < n then (if k.1 % n = r.1 then 1 else 0)
    else if k.1 / n = r.1 - n then 1 else 0

/-- Definitional unfolding of `latinUnitMatrix`. -/
theorem latinUnitMatrix_def (n : ℕ) (R : Type*) [Zero R] [One R] : latinUnitMatrix n R =
    Matrix.of fun r k ↦ if r.1 < n then (if k.1 % n = r.1 then 1 else 0)
      else if k.1 / n = r.1 - n then 1 else 0 := by rfl

/-- Entrywise evaluation of `latinUnitMatrix n R`. -/
theorem latinUnitMatrix_apply (n : ℕ) (R : Type*) [Zero R] [One R]
    (r : Fin (2 * n)) (k : Fin (n * n)) : latinUnitMatrix n R r k =
      if r.1 < n then (if k.1 % n = r.1 then 1 else 0)
      else if k.1 / n = r.1 - n then 1 else 0 := by rfl

/-- Column-equation row entry of `latinUnitMatrix n R` for column index `j : Fin n`. -/
@[simp, grind =] theorem latinUnitMatrix_col_apply (n : ℕ) (R : Type*) [Zero R] [One R]
    (j : Fin n) (k : Fin (n * n)) :
    latinUnitMatrix n R ⟨j.1, by omega⟩ k = if k.1 % n = j.1 then 1 else 0 := by
  rw [latinUnitMatrix_apply]; dsimp only; simp [j.2]

/-- Row-equation row entry of `latinUnitMatrix n R` for row index `i : Fin n`. -/
@[simp, grind =] theorem latinUnitMatrix_row_apply (n : ℕ) (R : Type*) [Zero R] [One R]
    (i : Fin n) (k : Fin (n * n)) :
    latinUnitMatrix n R ⟨n + i.1, by omega⟩ k = if k.1 / n = i.1 then 1 else 0 := by
  rw [latinUnitMatrix_apply]; dsimp only
  rw [ite_eq_right (show ¬ (n + i.1 < n) by omega), Nat.add_sub_cancel_left]

/-- Constant right-hand side vector `(unitSymbolSum n : R)` of length `2 * n`. -/
def latinUnitRhs (n : ℕ) (R : Type*) [CommRing R] : Fin (2 * n) → R :=
  fun _ ↦ (unitSymbolSum n : R)

/-- Definitional unfolding of `latinUnitRhs`. -/
theorem latinUnitRhs_def (n : ℕ) (R : Type*) [CommRing R] :
    latinUnitRhs n R = fun _ ↦ (unitSymbolSum n : R) := by rfl

/-- Evaluating `latinUnitRhs n R` at `r : Fin (2 * n)`. -/
@[simp, grind =] theorem latinUnitRhs_apply (n : ℕ) (R : Type*) [CommRing R] (r : Fin (2 * n)) :
    latinUnitRhs n R r = (unitSymbolSum n : R) := by rfl

/-- Characterization of
`(latinUnitMatrix n R).mulVec (gridFlattenLinearEquiv n R A) = latinUnitRhs n R`
by constant column sums and constant row sums equal to `(unitSymbolSum n : R)`. -/
theorem latinUnitMatrix_mulVec_iff (n : ℕ) (R : Type*) [CommRing R] (A : Fin n → Fin n → R) :
    (latinUnitMatrix n R).mulVec (gridFlattenLinearEquiv n R A) = latinUnitRhs n R ↔
      (∀ j : Fin n, ∑ i : Fin n, A i j = (unitSymbolSum n : R)) ∧
        (∀ i : Fin n, ∑ j : Fin n, A i j = (unitSymbolSum n : R)) := by
  have hcol : ∀ j : Fin n,
      (latinUnitMatrix n R).mulVec (gridFlattenLinearEquiv n R A) ⟨j.1, by omega⟩ =
        ∑ i : Fin n, A i j := fun j ↦
    sum_gridFlatten_col _ j (fun i' j' ↦ by simp [mod_mul_add_self_of_lt j'.2, Fin.ext_iff]) A
  have hrow : ∀ i : Fin n,
      (latinUnitMatrix n R).mulVec (gridFlattenLinearEquiv n R A) ⟨n + i.1, by omega⟩ =
        ∑ j : Fin n, A i j := fun i ↦
    sum_gridFlatten_row _ i (fun i' j' ↦ by simp [div_mul_add_self_of_lt j'.2, Fin.ext_iff]) A
  rw [funext_iff]; refine ⟨fun h ↦ ⟨fun j ↦ ?_, fun i ↦ ?_⟩, fun ⟨hc, hr⟩ r ↦ ?_⟩
  · simpa [hcol j] using h ⟨j.1, by omega⟩
  · simpa [hrow i] using h ⟨n + i.1, by omega⟩
  · have hr_lt := r.isLt; by_cases hr1 : r.1 < n
    · rw [show r = ⟨r.1, by omega⟩ from Fin.ext rfl, hcol ⟨r.1, hr1⟩]; exact hc ⟨r.1, hr1⟩
    · rw [show r = ⟨n + (r.1 - n), by omega⟩ from Fin.ext (by dsimp; omega),
        hrow ⟨r.1 - n, by omega⟩]; exact hr ⟨r.1 - n, by omega⟩

/-- The 1-based entry vectorization of any `LatinSquare (Fin n)` solves `latinUnitMatrix`. -/
theorem LatinSquare.latinUnitMatrix_mulVec {n : ℕ} (L : LatinSquare (Fin n)) (R : Type*)
    [CommRing R] :
    (latinUnitMatrix n R).mulVec (gridFlattenLinearEquiv n R fun i j ↦ ((L i j).1 + 1 : R)) =
      latinUnitRhs n R :=
  (latinUnitMatrix_mulVec_iff n R _).2
    ⟨IsLatinSquare.col_sum_eq_ring L.isLatinSquare R,
      IsLatinSquare.row_sum_eq_ring L.isLatinSquare R⟩

/-- The `3(lm) × (lm)²` unit-sum incidence matrix of an `l × m` Sudoku grid over `R`. -/
def sudokuUnitMatrix (l m : ℕ) (R : Type*) [Zero R] [One R] :
    Matrix (Fin (3 * (l * m))) (Fin ((l * m) * (l * m))) R :=
  Matrix.of fun r k ↦ let n := l * m
    if r.1 < n then (if k.1 % n = r.1 then 1 else 0)
    else if r.1 < 2 * n then (if k.1 / n = r.1 - n then 1 else 0)
    else if ((k.1 / n) / l) * l + (k.1 % n) / m = r.1 - 2 * n then 1 else 0

/-- Definitional unfolding of `sudokuUnitMatrix`. -/
theorem sudokuUnitMatrix_def (l m : ℕ) (R : Type*) [Zero R] [One R] : sudokuUnitMatrix l m R =
    Matrix.of fun r k ↦ let n := l * m
      if r.1 < n then (if k.1 % n = r.1 then 1 else 0)
      else if r.1 < 2 * n then (if k.1 / n = r.1 - n then 1 else 0)
      else if ((k.1 / n) / l) * l + (k.1 % n) / m = r.1 - 2 * n then 1 else 0 := by rfl

/-- Entrywise evaluation of `sudokuUnitMatrix l m R`. -/
theorem sudokuUnitMatrix_apply (l m : ℕ) (R : Type*) [Zero R] [One R]
    (r : Fin (3 * (l * m))) (k : Fin ((l * m) * (l * m))) : sudokuUnitMatrix l m R r k =
      let n := l * m
      if r.1 < n then (if k.1 % n = r.1 then 1 else 0)
      else if r.1 < 2 * n then (if k.1 / n = r.1 - n then 1 else 0)
      else if ((k.1 / n) / l) * l + (k.1 % n) / m = r.1 - 2 * n then 1 else 0 := by rfl

/-- Column-equation row entry of `sudokuUnitMatrix l m R` for column index `j : Fin (l * m)`. -/
@[simp, grind =] theorem sudokuUnitMatrix_col_apply (l m : ℕ) (R : Type*) [Zero R] [One R]
    (j : Fin (l * m)) (k : Fin ((l * m) * (l * m))) :
    sudokuUnitMatrix l m R ⟨j.1, by omega⟩ k = if k.1 % (l * m) = j.1 then 1 else 0 := by
  rw [sudokuUnitMatrix_apply]; dsimp only; simp [j.2]

/-- Row-equation row entry of `sudokuUnitMatrix l m R` for row index `i : Fin (l * m)`. -/
@[simp, grind =] theorem sudokuUnitMatrix_row_apply (l m : ℕ) (R : Type*) [Zero R] [One R]
    (i : Fin (l * m)) (k : Fin ((l * m) * (l * m))) :
    sudokuUnitMatrix l m R ⟨l * m + i.1, by omega⟩ k =
      if k.1 / (l * m) = i.1 then 1 else 0 := by
  rw [sudokuUnitMatrix_apply]; dsimp only
  rw [ite_eq_right (show ¬ (l * m + i.1 < l * m) by omega),
    ite_eq_left (show l * m + i.1 < 2 * (l * m) by omega), Nat.add_sub_cancel_left]

/-- Block-equation row entry of `sudokuUnitMatrix l m R` for block index `b : Fin (l * m)`. -/
@[simp, grind =] theorem sudokuUnitMatrix_block_apply (l m : ℕ) (R : Type*) [Zero R] [One R]
    (b : Fin (l * m)) (k : Fin ((l * m) * (l * m))) :
    sudokuUnitMatrix l m R ⟨2 * (l * m) + b.1, by omega⟩ k =
      if ((k.1 / (l * m)) / l) * l + (k.1 % (l * m)) / m = b.1 then 1 else 0 := by
  rw [sudokuUnitMatrix_apply]; dsimp only
  rw [ite_eq_right (show ¬ (2 * (l * m) + b.1 < l * m) by omega),
    ite_eq_right (show ¬ (2 * (l * m) + b.1 < 2 * (l * m)) by omega), Nat.add_sub_cancel_left]

/-- Constant right-hand side vector `(unitSymbolSum (l * m) : R)` of length `3 * (l * m)`. -/
def sudokuUnitRhs (l m : ℕ) (R : Type*) [CommRing R] : Fin (3 * (l * m)) → R :=
  fun _ ↦ (unitSymbolSum (l * m) : R)

/-- Definitional unfolding of `sudokuUnitRhs`. -/
theorem sudokuUnitRhs_def (l m : ℕ) (R : Type*) [CommRing R] :
    sudokuUnitRhs l m R = fun _ ↦ (unitSymbolSum (l * m) : R) := by rfl

/-- Evaluating `sudokuUnitRhs l m R` at `r : Fin (3 * (l * m))`. -/
@[simp, grind =] theorem sudokuUnitRhs_apply (l m : ℕ) (R : Type*) [CommRing R]
    (r : Fin (3 * (l * m))) : sudokuUnitRhs l m R r = (unitSymbolSum (l * m) : R) := by rfl

private lemma blockCoord_eq_iff {l m : ℕ} (b b' : Fin (l * m)) (p : Fin l × Fin m) :
    (((sudokuBlockCell l m b' p).1.1 / l) * l + (sudokuBlockCell l m b' p).2.1 / m = b.1) ↔
      b' = b := by
  have hsymm := congrArg (fun x ↦ x.1.1) ((sudokuBlockEquiv l m).symm_apply_apply (b', p))
  rw [sudokuBlockEquiv_apply, sudokuBlockEquiv_symm_apply] at hsymm
  dsimp only at hsymm; rw [hsymm, Fin.ext_iff]

/-- Characterization of
`(sudokuUnitMatrix l m R).mulVec (gridFlattenLinearEquiv (l * m) R A) = sudokuUnitRhs l m R` by
constant column, row, and `l × m` block sums equal to `(unitSymbolSum (l * m) : R)`. -/
theorem sudokuUnitMatrix_mulVec_iff (l m : ℕ) (R : Type*) [CommRing R]
    (A : Fin (l * m) → Fin (l * m) → R) :
    (sudokuUnitMatrix l m R).mulVec (gridFlattenLinearEquiv (l * m) R A) =
        sudokuUnitRhs l m R ↔
      (∀ j : Fin (l * m), ∑ i : Fin (l * m), A i j = (unitSymbolSum (l * m) : R)) ∧
        (∀ i : Fin (l * m), ∑ j : Fin (l * m), A i j = (unitSymbolSum (l * m) : R)) ∧
        (∀ k : Fin (l * m),
          ∑ p : Fin l × Fin m, A (sudokuBlockCell l m k p).1 (sudokuBlockCell l m k p).2 =
            (unitSymbolSum (l * m) : R)) := by
  have hcol : ∀ j : Fin (l * m),
      (sudokuUnitMatrix l m R).mulVec (gridFlattenLinearEquiv (l * m) R A) ⟨j.1, by omega⟩ =
        ∑ i : Fin (l * m), A i j := fun j ↦
    sum_gridFlatten_col _ j (fun i' j' ↦ by simp [mod_mul_add_self_of_lt j'.2, Fin.ext_iff]) A
  have hrow : ∀ i : Fin (l * m),
      (sudokuUnitMatrix l m R).mulVec (gridFlattenLinearEquiv (l * m) R A)
          ⟨l * m + i.1, by omega⟩ =
        ∑ j : Fin (l * m), A i j := fun i ↦
    sum_gridFlatten_row _ i (fun i' j' ↦ by simp [div_mul_add_self_of_lt j'.2, Fin.ext_iff]) A
  have hblk : ∀ b : Fin (l * m),
      (sudokuUnitMatrix l m R).mulVec (gridFlattenLinearEquiv (l * m) R A)
          ⟨2 * (l * m) + b.1, by omega⟩ =
        ∑ p : Fin l × Fin m, A (sudokuBlockCell l m b p).1 (sudokuBlockCell l m b p).2 := fun b ↦ by
    simp only [Matrix.mulVec, dotProduct]
    rw [← ((sudokuBlockEquiv l m).trans (gridFlattenEquiv (l * m))).sum_comp,
      Fintype.sum_prod_type]
    refine (Fintype.sum_eq_single b fun b' hb' ↦ Finset.sum_eq_zero fun p _ ↦ ?_).trans
      (Finset.sum_congr rfl fun p _ ↦ ?_)
    · simp only [Equiv.trans_apply, sudokuBlockEquiv_apply, sudokuUnitMatrix_block_apply,
        gridFlattenEquiv_apply, div_mul_add_self_of_lt (sudokuBlockCell l m b' p).2.2,
        mod_mul_add_self_of_lt (sudokuBlockCell l m b' p).2.2,
        mt (blockCoord_eq_iff b b' p).1 hb', ↓reduceIte, zero_mul]
    · simp only [Equiv.trans_apply, sudokuBlockEquiv_apply, sudokuUnitMatrix_block_apply,
        gridFlattenEquiv_apply, div_mul_add_self_of_lt (sudokuBlockCell l m b p).2.2,
        mod_mul_add_self_of_lt (sudokuBlockCell l m b p).2.2,
        (blockCoord_eq_iff b b p).2 rfl, ↓reduceIte, one_mul]
      exact gridFlattenLinearEquiv_apply_flatten (l * m) R A (sudokuBlockCell l m b p)
  rw [funext_iff]; refine ⟨fun h ↦ ⟨fun j ↦ ?_, fun i ↦ ?_, fun b ↦ ?_⟩, fun ⟨hc, hr, hb⟩ r ↦ ?_⟩
  · simpa [hcol j] using h ⟨j.1, by omega⟩
  · simpa [hrow i] using h ⟨l * m + i.1, by omega⟩
  · simpa [hblk b] using h ⟨2 * (l * m) + b.1, by omega⟩
  · have hr_lt := r.isLt; by_cases hr1 : r.1 < l * m
    · rw [show r = ⟨r.1, by omega⟩ from Fin.ext rfl, hcol ⟨r.1, hr1⟩]; exact hc ⟨r.1, hr1⟩
    · by_cases hr2 : r.1 < 2 * (l * m)
      · rw [show r = ⟨l * m + (r.1 - l * m), by omega⟩ from Fin.ext (by dsimp; omega),
          hrow ⟨r.1 - l * m, by omega⟩]; exact hr ⟨r.1 - l * m, by omega⟩
      · rw [show r = ⟨2 * (l * m) + (r.1 - 2 * (l * m)), by omega⟩ from Fin.ext (by dsimp; omega),
          hblk ⟨r.1 - 2 * (l * m), by omega⟩]; exact hb ⟨r.1 - 2 * (l * m), by omega⟩

/-- The 1-based entry vectorization of any bundled `Sudoku l m` solves `sudokuUnitMatrix`. -/
theorem Sudoku.sudokuUnitMatrix_mulVec {l m : ℕ} (S : Sudoku l m) (R : Type*) [CommRing R] :
    (sudokuUnitMatrix l m R).mulVec
        (gridFlattenLinearEquiv (l * m) R fun i j ↦ ((S i j).1 + 1 : R)) =
      sudokuUnitRhs l m R :=
  (sudokuUnitMatrix_mulVec_iff l m R _).2
    ⟨S.isSudoku.col_sum_eq_ring R, S.isSudoku.row_sum_eq_ring R, S.isSudoku.block_sum_eq_ring R⟩

end UnitMatrices

/-! ### Unknown-column submatrices and augmented partial-grid systems -/

section SubmatricesAndAugmented

/-- Submatrix of an `M × n²` system matrix `A` selecting columns in `U`. -/
def unknownColumnSubmatrix {M n : ℕ} {R : Type*} (A : Matrix (Fin M) (Fin (n * n)) R)
    (U : Finset (Fin n × Fin n)) : Matrix (Fin M) U R :=
  A.submatrix id (fun u ↦ gridFlattenEquiv n u.1)

/-- Definitional unfolding of `unknownColumnSubmatrix`. -/
theorem unknownColumnSubmatrix_def {M n : ℕ} {R : Type*} (A : Matrix (Fin M) (Fin (n * n)) R)
    (U : Finset (Fin n × Fin n)) :
    unknownColumnSubmatrix A U = A.submatrix id (fun u ↦ gridFlattenEquiv n u.1) := by rfl

/-- Entrywise evaluation of `unknownColumnSubmatrix A U`. -/
@[simp, grind =] theorem unknownColumnSubmatrix_apply {M n : ℕ} {R : Type*}
    (A : Matrix (Fin M) (Fin (n * n)) R) (U : Finset (Fin n × Fin n)) (r : Fin M) (u : U) :
    unknownColumnSubmatrix A U r u = A r (gridFlattenEquiv n u.1) := by rfl

/-- Augmented partial-grid matrix stacking `A` on coordinate indicators for `q ∉ U`. -/
def augmentedSystemMatrix {M n : ℕ} {R : Type*} [Zero R] [One R]
    (A : Matrix (Fin M) (Fin (n * n)) R) (U : Finset (Fin n × Fin n)) :
    Matrix (Fin M ⊕ {q : Fin n × Fin n // q ∉ U}) (Fin (n * n)) R :=
  Matrix.of (Sum.elim A fun (q : {q : Fin n × Fin n // q ∉ U}) (k : Fin (n * n)) ↦
    if k = gridFlattenEquiv n q.1 then 1 else 0)

/-- Definitional unfolding of `augmentedSystemMatrix`. -/
theorem augmentedSystemMatrix_def {M n : ℕ} {R : Type*} [Zero R] [One R]
    (A : Matrix (Fin M) (Fin (n * n)) R) (U : Finset (Fin n × Fin n)) :
    augmentedSystemMatrix A U =
      Matrix.of (Sum.elim A fun (q : {q : Fin n × Fin n // q ∉ U}) (k : Fin (n * n)) ↦
        if k = gridFlattenEquiv n q.1 then 1 else 0) := by rfl

/-- Top-block entry of `augmentedSystemMatrix A U`. -/
@[simp, grind =] theorem augmentedSystemMatrix_inl_apply {M n : ℕ} {R : Type*} [Zero R] [One R]
    (A : Matrix (Fin M) (Fin (n * n)) R) (U : Finset (Fin n × Fin n))
    (r : Fin M) (k : Fin (n * n)) : augmentedSystemMatrix A U (Sum.inl r) k = A r k := by rfl

/-- Bottom-block entry of `augmentedSystemMatrix A U` for `q ∉ U`. -/
@[simp, grind =] theorem augmentedSystemMatrix_inr_apply {M n : ℕ} {R : Type*} [Zero R] [One R]
    (A : Matrix (Fin M) (Fin (n * n)) R) (U : Finset (Fin n × Fin n))
    (q : {q : Fin n × Fin n // q ∉ U}) (k : Fin (n * n)) :
    augmentedSystemMatrix A U (Sum.inr q) k =
      if k = gridFlattenEquiv n q.1 then 1 else 0 := by rfl

private lemma rank_map_algebraMap {m n R : Type*} [Finite m] [Fintype n]
    [CommRing R] [IsDomain R] (A : Matrix m n R) :
    (A.map (algebraMap R (FractionRing R))).rank = A.rank := by
  let K := FractionRing R
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  refine le_antisymm ?_ ?_
  · classical
    obtain ⟨r, c, hdet⟩ :=
      (Matrix.le_rank_iff_exists_det_submatrix_ne_zero (A := A.map (algebraMap R K))).1 (le_refl _)
    rw [Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
      map_ne_zero_iff _ hinj] at hdet
    calc (A.map (algebraMap R K)).rank = Fintype.card (Fin (A.map (algebraMap R K)).rank) :=
          (Fintype.card_fin _).symm
      _ = (A.submatrix r c).rank := (Matrix.rank_of_det_ne_zero hdet).symm
      _ ≤ A.rank := Matrix.rank_submatrix_le A r c
  · obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank (R := R) (le_refl A.rank)
    let w : Fin A.rank → m → K := fun i ↦ algebraMap R K ∘ (v i).1
    have hw_li : LinearIndependent K w := linearIndependent_algebraMap_comp_iff.2
      (hv.map' (Submodule.subtype _) (Submodule.ker_subtype _))
    have hw_mem : ∀ i, w i ∈ LinearMap.range (A.map (algebraMap R K)).mulVecLin := fun i ↦ by
      obtain ⟨x, hx⟩ := (v i).2; refine ⟨fun j ↦ algebraMap R K (x j), ?_⟩
      ext r; simp [Matrix.mulVec, dotProduct, w, ← hx]
    have hw_sub : LinearIndependent K
        (fun i : Fin A.rank ↦
          (⟨w i, hw_mem i⟩ : LinearMap.range (A.map (algebraMap R K)).mulVecLin)) :=
      hw_li.of_comp (Submodule.subtype _)
    have hcard : Fintype.card (Fin A.rank) ≤
        Module.finrank K (LinearMap.range (A.map (algebraMap R K)).mulVecLin) :=
      (linearIndependent_iff_card_le_finrank_span.1 hw_sub).trans
        ((Submodule.finrank_mono le_top).trans_eq (finrank_top K _))
    rw [Fintype.card_fin] at hcard
    exact hcard

private lemma rank_fromBlocks_zero_one_field {M : ℕ} {K U F : Type*}
    [Fintype K] [Fintype U] [DecidableEq K] [Field F] (B : Matrix (Fin M) U F) :
    (Matrix.fromBlocks B (0 : Matrix (Fin M) K F) 0 (1 : Matrix K K F)).rank =
      B.rank + Fintype.card K := by
  let MBlk := Matrix.fromBlocks B (0 : Matrix (Fin M) K F) 0 (1 : Matrix K K F)
  have hmem : ∀ z : Fin M ⊕ K → F,
      z ∈ LinearMap.range MBlk.mulVecLin ↔ z ∘ Sum.inl ∈ LinearMap.range B.mulVecLin := fun z ↦
    ⟨fun ⟨x, hx⟩ ↦ ⟨x ∘ Sum.inl, by ext r; simp [← hx, MBlk, Matrix.mulVec, dotProduct]⟩,
     fun ⟨x₁, hx₁⟩ ↦ ⟨Sum.elim x₁ (z ∘ Sum.inr), by
       ext (r | q)
       · simpa [MBlk, Matrix.mulVec, dotProduct] using congrFun hx₁ r
       · simp [MBlk, Matrix.mulVec, dotProduct, Matrix.one_apply]⟩⟩
  let ψ : LinearMap.range MBlk.mulVecLin ≃ₗ[F] (LinearMap.range B.mulVecLin) × (K → F) :=
    { toFun := fun z ↦ (⟨z.1 ∘ Sum.inl, (hmem z.1).1 z.2⟩, z.1 ∘ Sum.inr)
      invFun := fun y ↦ ⟨Sum.elim y.1.1 y.2, (hmem _).2 y.1.2⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun z ↦ by ext (r | q) <;> rfl, right_inv := fun y ↦ by ext <;> rfl }
  rw [Matrix.rank, Matrix.rank, LinearEquiv.finrank_eq ψ, Module.finrank_prod,
    Module.finrank_fintype_fun_eq_card]

private lemma rank_fromBlocks_zero_one {M : ℕ} {K U R : Type*}
    [Fintype K] [Fintype U] [DecidableEq K] [CommRing R] [IsDomain R]
    (B : Matrix (Fin M) U R) :
    (Matrix.fromBlocks B (0 : Matrix (Fin M) K R) 0 (1 : Matrix K K R)).rank =
      B.rank + Fintype.card K := by
  let F := FractionRing R
  have hmap : (Matrix.fromBlocks B (0 : Matrix (Fin M) K R) 0 (1 : Matrix K K R)).map
      (algebraMap R F) =
      Matrix.fromBlocks (B.map (algebraMap R F)) (0 : Matrix (Fin M) K F) 0
        (1 : Matrix K K F) := by ext (r | q₁) (u | q₂) <;> simp [Matrix.one_apply]
  rw [← rank_map_algebraMap, hmap, rank_fromBlocks_zero_one_field, rank_map_algebraMap]

/-- Exact rank decomposition of the augmented partial-grid matrix:
`rank (augmentedSystemMatrix A U) = rank (unknownColumnSubmatrix A U) + (n * n - U.card)`. -/
theorem rank_augmentedSystemMatrix {M n : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    (A : Matrix (Fin M) (Fin (n * n)) R) (U : Finset (Fin n × Fin n)) :
    (augmentedSystemMatrix A U).rank = (unknownColumnSubmatrix A U).rank + (n * n - U.card) := by
  let K := {q : Fin n × Fin n // q ∉ U}
  let e : U ⊕ K ≃ Fin (n * n) := (Equiv.sumCompl (· ∈ U)).trans (gridFlattenEquiv n)
  let A_K : Matrix (Fin M) K R := Matrix.of fun r q ↦ A r (gridFlattenEquiv n q.1)
  have hsub : (augmentedSystemMatrix A U).submatrix id e =
      Matrix.fromBlocks (unknownColumnSubmatrix A U) A_K 0 (1 : Matrix K K R) := by
    ext (r | q₁) (u | q₂) <;> dsimp only [e]
    · rfl
    · rfl
    · simp only [Matrix.submatrix_apply, id_eq, Equiv.trans_apply,
        augmentedSystemMatrix_inr_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      refine ite_eq_right_iff.mpr fun h ↦ ?_
      have huq : u.1 = q₁.1 := (gridFlattenEquiv n).injective h
      exact False.elim (q₁.2 (huq ▸ u.2))
    · simp only [Matrix.submatrix_apply, id_eq, Equiv.trans_apply,
        augmentedSystemMatrix_inr_apply, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
      rw [Equiv.sumCompl_apply_inr]
      by_cases hq : q₁ = q₂
      · subst hq; simp
      · have hne : gridFlattenEquiv n q₂.1 ≠ gridFlattenEquiv n q₁.1 :=
          fun h ↦ hq (Subtype.ext ((gridFlattenEquiv n).injective h).symm)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne,
          ite_eq_right_iff.mpr fun h ↦ absurd h hq]
  let L : Matrix (Fin M ⊕ K) (Fin M ⊕ K) R :=
    Matrix.fromBlocks (1 : Matrix (Fin M) (Fin M) R) (-A_K) 0 (1 : Matrix K K R)
  have hLdet : IsUnit L.det := by
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, one_mul]; exact isUnit_one
  have hLmul : L * Matrix.fromBlocks (unknownColumnSubmatrix A U) A_K 0 (1 : Matrix K K R) =
      Matrix.fromBlocks (unknownColumnSubmatrix A U) 0 0 (1 : Matrix K K R) := by
    dsimp only [L]; rw [Matrix.fromBlocks_multiply]; simp
  have hcardK : Fintype.card K = n * n - U.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
  rw [← Matrix.rank_submatrix (augmentedSystemMatrix A U) (Equiv.refl _) e, Equiv.coe_refl, hsub,
    ← Matrix.rank_mul_eq_right_of_isUnit_det L _ hLdet, hLmul, rank_fromBlocks_zero_one, hcardK]

private lemma rank_unknownColumnSubmatrix_le {M n : ℕ} {R : Type*}
    [CommSemiring R] [StrongRankCondition R]
    (A : Matrix (Fin M) (Fin (n * n)) R) (U : Finset (Fin n × Fin n)) :
    (unknownColumnSubmatrix A U).rank ≤ A.rank :=
  unknownColumnSubmatrix_def A U ▸
    Matrix.rank_submatrix_le A id (fun u : U ↦ gridFlattenEquiv n u.1)

/-- If `unknownColumnSubmatrix A U` has full column rank `U.card`, then `U.card ≤ A.rank`. -/
theorem card_le_rank_of_fullColRank {M n : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    {A : Matrix (Fin M) (Fin (n * n)) R} {U : Finset (Fin n × Fin n)}
    (hU : (unknownColumnSubmatrix A U).rank = U.card) : U.card ≤ A.rank :=
  hU ▸ rank_unknownColumnSubmatrix_le A U

/-- If `augmentedSystemMatrix A U` has full column rank `n * n`, then `U.card ≤ A.rank`. -/
theorem card_le_rank_of_fullColRank_augmented {M n : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    {A : Matrix (Fin M) (Fin (n * n)) R} {U : Finset (Fin n × Fin n)}
    (hU : (augmentedSystemMatrix A U).rank = n * n) : U.card ≤ A.rank := by
  have hrank := rank_augmentedSystemMatrix A U
  have hle : U.card ≤ n * n :=
    (Finset.card_le_univ U).trans_eq (by rw [Fintype.card_prod, Fintype.card_fin])
  exact card_le_rank_of_fullColRank (by omega)

end SubmatricesAndAugmented

/-! ### Canonical pivot-unknown sets, exact matrix ranks, and unique recovery -/

section PivotsAndRanks

/-- Canonical pivot-unknown set `U_Latin(n)` of cells `(i, j)` with `i = 0` or `j = 0`. -/
def latinPivotUnknowns (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p : Fin n × Fin n ↦ p.1.1 = 0 ∨ p.2.1 = 0

/-- Definitional unfolding of `latinPivotUnknowns`. -/
theorem latinPivotUnknowns_def (n : ℕ) : latinPivotUnknowns n =
    Finset.univ.filter fun p : Fin n × Fin n ↦ p.1.1 = 0 ∨ p.2.1 = 0 := by rfl

/-- Membership characterization for `latinPivotUnknowns n`. -/
@[simp, grind =] theorem mem_latinPivotUnknowns (n : ℕ) (p : Fin n × Fin n) :
    p ∈ latinPivotUnknowns n ↔ p.1.1 = 0 ∨ p.2.1 = 0 := by simp [latinPivotUnknowns_def]

private def latinColPivot {n : ℕ} (hn : 0 < n) (j : Fin n) : latinPivotUnknowns n :=
  ⟨(⟨0, hn⟩, j), (mem_latinPivotUnknowns n _).2 (Or.inl rfl)⟩

private def latinRowPivot {n : ℕ} (hn : 0 < n) (i : Fin (n - 1)) : latinPivotUnknowns n :=
  ⟨(⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩, ⟨0, hn⟩),
    (mem_latinPivotUnknowns n _).2 (Or.inr rfl)⟩

private def latinPivotEquiv {n : ℕ} (hn : 0 < n) :
    Fin n ⊕ Fin (n - 1) ≃ latinPivotUnknowns n where
  toFun := Sum.elim (latinColPivot hn) (latinRowPivot hn)
  invFun u := if hu : u.1.1.1 = 0 then Sum.inl u.1.2
    else Sum.inr ⟨u.1.1.1 - 1, Nat.sub_lt_sub_right (Nat.pos_of_ne_zero hu) u.1.1.2⟩
  left_inv := by rintro (j | i) <;> simp [latinColPivot, latinRowPivot]
  right_inv u := by
    rcases u with ⟨⟨i, j⟩, hu⟩; apply Subtype.ext; apply Prod.ext
    · by_cases hi : i.1 = 0
      · simp [hi, latinColPivot, Fin.ext_iff]
      · simp [hi, latinRowPivot, Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)]
    · by_cases hi : i.1 = 0
      · simp [hi, latinColPivot]
      · have hj : j.1 = 0 := ((mem_latinPivotUnknowns n (i, j)).1 hu).resolve_left hi
        exact Fin.ext (by simp [hi, latinRowPivot, hj])

/-- Cardinality of `latinPivotUnknowns n`: `2 * n - 1` for `0 < n`. -/
theorem card_latinPivotUnknowns (n : ℕ) (hn : 0 < n) :
    (latinPivotUnknowns n).card = 2 * n - 1 := by
  rw [← Fintype.card_coe, ← Fintype.card_congr (latinPivotEquiv hn), Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin]; omega

/-- Canonical pivot-unknown set `U_Sudoku(l, m)` of cells `(i, j)` with `i = 0`, `j = 0`, or
`i % l = 0 ∧ j % m = 0`. -/
def sudokuPivotUnknowns (l m : ℕ) : Finset (Fin (l * m) × Fin (l * m)) :=
  Finset.univ.filter fun p : Fin (l * m) × Fin (l * m) ↦
    p.1.1 = 0 ∨ p.2.1 = 0 ∨ (p.1.1 % l = 0 ∧ p.2.1 % m = 0)

/-- Definitional unfolding of `sudokuPivotUnknowns`. -/
theorem sudokuPivotUnknowns_def (l m : ℕ) : sudokuPivotUnknowns l m =
    Finset.univ.filter fun p : Fin (l * m) × Fin (l * m) ↦
      p.1.1 = 0 ∨ p.2.1 = 0 ∨ (p.1.1 % l = 0 ∧ p.2.1 % m = 0) := by rfl

/-- Membership characterization for `sudokuPivotUnknowns l m`. -/
@[simp, grind =] theorem mem_sudokuPivotUnknowns (l m : ℕ) (p : Fin (l * m) × Fin (l * m)) :
    p ∈ sudokuPivotUnknowns l m ↔
      p.1.1 = 0 ∨ p.2.1 = 0 ∨ (p.1.1 % l = 0 ∧ p.2.1 % m = 0) := by
  simp [sudokuPivotUnknowns_def]

private def sudokuColPivot {l m : ℕ} (hl : 0 < l) (hm : 0 < m)
    (j : Fin (l * m)) : sudokuPivotUnknowns l m :=
  ⟨(⟨0, Nat.mul_pos hl hm⟩, j), (mem_sudokuPivotUnknowns l m _).2 (Or.inl rfl)⟩

private def sudokuRowPivot {l m : ℕ} (hl : 0 < l) (hm : 0 < m)
    (i : Fin (l * m - 1)) : sudokuPivotUnknowns l m :=
  ⟨(⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩, ⟨0, Nat.mul_pos hl hm⟩),
    (mem_sudokuPivotUnknowns l m _).2 (Or.inr (Or.inl rfl))⟩

private def sudokuBlkPivot {l m : ℕ} (hl : 0 < l) (hm : 0 < m)
    (q : Fin (m - 1)) (s : Fin (l - 1)) : sudokuPivotUnknowns l m :=
  ⟨(⟨(q.1 + 1) * l, Nat.mul_comm m l ▸ Nat.mul_lt_mul_of_pos_right (Nat.add_lt_of_lt_sub q.2) hl⟩,
    ⟨(s.1 + 1) * m, Nat.mul_lt_mul_of_pos_right (Nat.add_lt_of_lt_sub s.2) hm⟩),
    (mem_sudokuPivotUnknowns l m _).2
      (Or.inr (Or.inr ⟨Nat.mul_mod_left _ _, Nat.mul_mod_left _ _⟩))⟩

private lemma one_lt_of_mem_sudokuPivotUnknowns {l m : ℕ} (hl : 0 < l) (hm : 0 < m)
    {i j : Fin (l * m)} (hu : (i, j) ∈ sudokuPivotUnknowns l m) (hi : i.1 ≠ 0) (hj : j.1 ≠ 0) :
    1 < m ∧ 1 < l := by
  rcases (mem_sudokuPivotUnknowns l m (i, j)).1 hu with h0 | h0 | ⟨hm1, hm2⟩
  · exact absurd h0 hi
  · exact absurd h0 hj
  · refine ⟨?_, ?_⟩
    · by_contra hle; have hm_eq : m = 1 := by omega
      subst hm_eq; rw [Nat.mod_eq_of_lt (by simpa using i.isLt)] at hm1; exact hi hm1
    · by_contra hle; have hl_eq : l = 1 := by omega
      subst hl_eq; rw [Nat.mod_eq_of_lt (by simpa using j.isLt)] at hm2; exact hj hm2

private def sudokuPivotEquiv {l m : ℕ} (hl : 0 < l) (hm : 0 < m) :
    Fin (l * m) ⊕ Fin (l * m - 1) ⊕ (Fin (m - 1) × Fin (l - 1)) ≃
      sudokuPivotUnknowns l m where
  toFun := Sum.elim (sudokuColPivot hl hm)
    (Sum.elim (sudokuRowPivot hl hm) (fun p ↦ sudokuBlkPivot hl hm p.1 p.2))
  invFun u :=
    if hu1 : u.1.1.1 = 0 then Sum.inl u.1.2
    else if hu2 : u.1.2.1 = 0 then
      Sum.inr (Sum.inl ⟨u.1.1.1 - 1, Nat.sub_lt_sub_right (Nat.pos_of_ne_zero hu1) u.1.1.2⟩)
    else Sum.inr (Sum.inr
      (⟨u.1.1.1 / l - 1, by
          have hm1 := (one_lt_of_mem_sudokuPivotUnknowns hl hm u.2 hu1 hu2).1
          have hlt := Nat.div_lt_of_lt_mul u.1.1.2; omega⟩,
       ⟨u.1.2.1 / m - 1, by
          have hl1 := (one_lt_of_mem_sudokuPivotUnknowns hl hm u.2 hu1 hu2).2
          have hj_lt : u.1.2.1 < m * l := Nat.mul_comm l m ▸ u.1.2.2
          have hlt := Nat.div_lt_of_lt_mul hj_lt; omega⟩))
  left_inv := by
    rintro (j | i | ⟨q, s⟩)
    · simp [sudokuColPivot]
    · simp [sudokuRowPivot]
    · simp [sudokuBlkPivot, Nat.mul_ne_zero (Nat.succ_ne_zero _) hl.ne',
        Nat.mul_ne_zero (Nat.succ_ne_zero _) hm.ne', Nat.mul_div_cancel _ hl,
        Nat.mul_div_cancel _ hm]
  right_inv u := by
    rcases u with ⟨⟨i, j⟩, hu⟩; by_cases hi : i.1 = 0
    · apply Subtype.ext; apply Prod.ext <;> simp [hi, sudokuColPivot, Fin.ext_iff]
    · by_cases hj : j.1 = 0
      · apply Subtype.ext; apply Prod.ext
        · simp [hi, hj, sudokuRowPivot, Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)]
        · exact Fin.ext (by simp [hi, hj, sudokuRowPivot])
      · rcases (mem_sudokuPivotUnknowns l m (i, j)).1 hu with h0 | h0 | ⟨hm1, hm2⟩
        · exact absurd h0 hi
        · exact absurd h0 hj
        · have hd1 : (i.1 / l) * l = i.1 := by
            have hdm := Nat.div_add_mod i.1 l; rw [hm1, add_zero, mul_comm] at hdm; exact hdm
          have hd2 : (j.1 / m) * m = j.1 := by
            have hdm := Nat.div_add_mod j.1 m; rw [hm2, add_zero, mul_comm] at hdm; exact hdm
          apply Subtype.ext; apply Prod.ext
          · simp only [hi, hj, ↓reduceDIte, sudokuBlkPivot]
            exact Fin.ext (by dsimp; rw [Nat.sub_add_cancel
              (Nat.pos_of_ne_zero fun h ↦ hi (by rw [← hd1, h, zero_mul])), hd1])
          · simp only [hi, hj, ↓reduceDIte, sudokuBlkPivot]
            exact Fin.ext (by dsimp; rw [Nat.sub_add_cancel
              (Nat.pos_of_ne_zero fun h ↦ hj (by rw [← hd2, h, zero_mul])), hd2])

/-- Cardinality of `sudokuPivotUnknowns l m`: `2 * (l * m) - 1 + (l - 1) * (m - 1)`. -/
theorem card_sudokuPivotUnknowns (l m : ℕ) (hl : 0 < l) (hm : 0 < m) :
    (sudokuPivotUnknowns l m).card = 2 * (l * m) - 1 + (l - 1) * (m - 1) := by
  rw [← Fintype.card_coe, ← Fintype.card_congr (sudokuPivotEquiv hl hm), Fintype.card_sum,
    Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin]
  have hpos : 0 < l * m := Nat.mul_pos hl hm; rw [Nat.mul_comm (m - 1) (l - 1)]; omega

/-! #### Shared pivot-submatrix determinant, rank, and unique-solution machinery -/

private lemma det_pivotSubmatrix_eq_one {M n : ℕ} {R : Type*} [CommRing R]
    (B : Matrix (Fin M) (Fin (n * n)) R) (U : Finset (Fin n × Fin n)) (pivRow : U → Fin M)
    (hdiag : ∀ u : U, B (pivRow u) (gridFlattenEquiv n u.1) = 1)
    (hbelow : ∀ u v : U, (gridFlattenEquiv n v.1).1 < (gridFlattenEquiv n u.1).1 →
      B (pivRow u) (gridFlattenEquiv n v.1) = 0) :
    (B.submatrix pivRow (fun u ↦ gridFlattenEquiv n u.1)).det = 1 := by
  let P : Matrix U U R := B.submatrix pivRow (fun u ↦ gridFlattenEquiv n u.1)
  have hb : Function.Injective (fun u : U ↦ (gridFlattenEquiv n u.1).1) := fun _ _ h ↦
    Subtype.ext ((gridFlattenEquiv n).injective (Fin.ext h))
  rw [Matrix.BlockTriangular.det_eq_prod_diag (show P.BlockTriangular _ from hbelow) hb]
  exact Finset.prod_eq_one fun u _ ↦ hdiag u

private lemma rank_unknownColumnSubmatrix_of_pivot {M n : ℕ} {R : Type*}
    [CommRing R] [IsDomain R] (B : Matrix (Fin M) (Fin (n * n)) R)
    (U : Finset (Fin n × Fin n)) (pivRow : U → Fin M)
    (hdet : (B.submatrix pivRow (fun u ↦ gridFlattenEquiv n u.1)).det = 1) :
    (unknownColumnSubmatrix B U).rank = U.card := by
  let P : Matrix U U R := B.submatrix pivRow (fun u ↦ gridFlattenEquiv n u.1)
  have hPrank : P.rank = U.card := by
    rw [Matrix.rank_of_det_ne_zero (by rw [hdet]; exact one_ne_zero), Fintype.card_coe]
  refine le_antisymm
    ((Matrix.rank_le_card_width (unknownColumnSubmatrix B U)).trans_eq (Fintype.card_coe U)) ?_
  calc U.card = P.rank := hPrank.symm
    _ = ((unknownColumnSubmatrix B U).submatrix pivRow id).rank := rfl
    _ ≤ (unknownColumnSubmatrix B U).rank :=
      Matrix.rank_submatrix_le (unknownColumnSubmatrix B U) pivRow id

private lemma rank_of_pivot {M n : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    (B : Matrix (Fin M) (Fin (n * n)) R) (U : Finset (Fin n × Fin n))
    (pivRow : U → Fin M) (E : Matrix (Fin M) U R)
    (hdet : (B.submatrix pivRow (fun u ↦ gridFlattenEquiv n u.1)).det = 1)
    (hfac : B = E * B.submatrix pivRow id) : B.rank = U.card := by
  refine le_antisymm ?_
    ((rank_unknownColumnSubmatrix_of_pivot B U pivRow hdet).symm.trans_le
      (rank_unknownColumnSubmatrix_le B U))
  calc B.rank = (E * B.submatrix pivRow id).rank := by conv_lhs => rw [hfac]
    _ ≤ (B.submatrix pivRow id).rank := Matrix.rank_mul_le_right E _
    _ ≤ Fintype.card U := Matrix.rank_le_card_height (B.submatrix pivRow id)
    _ = U.card := Fintype.card_coe U

private lemma existsUnique_solution_of_pivot {M n : ℕ} {R : Type*} [CommRing R]
    (B : Matrix (Fin M) (Fin (n * n)) R) (U : Finset (Fin n × Fin n))
    (pivRow : U → Fin M) (E : Matrix (Fin M) U R)
    (hdet : (B.submatrix pivRow (fun u ↦ gridFlattenEquiv n u.1)).det = 1)
    (hfac : B = E * B.submatrix pivRow id) (hrowsum : ∀ r : Fin M, ∑ u : U, E r u = 1)
    (s : R) (g : Fin n → Fin n → R) :
    ∃! A : Fin n → Fin n → R,
      (∀ p ∉ U, A p.1 p.2 = g p.1 p.2) ∧
        B.mulVec (gridFlattenLinearEquiv n R A) = fun _ ↦ s := by
  let P : Matrix U U R := B.submatrix pivRow (fun u ↦ gridFlattenEquiv n u.1)
  have hPM : P * P.adjugate = 1 := by rw [Matrix.mul_adjugate, hdet, one_smul]
  have hMP : P.adjugate * P = 1 := by rw [Matrix.adjugate_mul, hdet, one_smul]
  let bU : U → R := fun u₀ ↦
    s - ∑ q : {q : Fin n × Fin n // q ∉ U}, B (pivRow u₀) (gridFlattenEquiv n q.1) * g q.1.1 q.1.2
  let xU : U → R := P.adjugate.mulVec bU
  have hpivot_eq : ∀ (A : Fin n → Fin n → R), (∀ p ∉ U, A p.1 p.2 = g p.1 p.2) →
      ∀ u₀ : U, (B.mulVec (gridFlattenLinearEquiv n R A)) (pivRow u₀) =
          (P.mulVec fun u : U ↦ A u.1.1 u.1.2) u₀ + (s - bU u₀) := by
    intro A hAg u₀
    simp only [Matrix.mulVec, dotProduct, ← (gridFlattenEquiv n).sum_comp,
      Equiv.symm_apply_apply, gridFlattenLinearEquiv_apply]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun p : Fin n × Fin n ↦ p ∈ U)]
    have h2 : (∑ q : {q : Fin n × Fin n // q ∉ U},
          B (pivRow u₀) (gridFlattenEquiv n q.1) * A q.1.1 q.1.2) = s - bU u₀ := by
      simp only [bU, sub_sub_cancel]; exact Finset.sum_congr rfl fun q _ ↦ by rw [hAg q.1 q.2]
    rw [h2, Subsingleton.elim (Finset.Subtype.fintype U) (Subtype.fintype _)]; rfl
  have hall_rows : ∀ (A : Fin n → Fin n → R),
      (∀ u₀ : U, (B.mulVec (gridFlattenLinearEquiv n R A)) (pivRow u₀) = s) →
      B.mulVec (gridFlattenLinearEquiv n R A) = fun _ ↦ s := by
    intro A hpiv; ext r; rw [hfac, ← Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
    rw [Finset.sum_congr rfl fun u _ ↦ by
      have hu := hpiv u; simp only [Matrix.mulVec, dotProduct] at hu; rw [hu],
      ← Finset.sum_mul, hrowsum r, one_mul]
  let A₀ : Fin n → Fin n → R := fun i j ↦ if h : (i, j) ∈ U then xU ⟨(i, j), h⟩ else g i j
  refine ⟨A₀, ⟨fun _ hp ↦ by simp [A₀, hp], hall_rows A₀ fun u₀ ↦ ?_⟩, ?_⟩
  · rw [hpivot_eq A₀ (fun _ hp ↦ by simp [A₀, hp]) u₀]
    rw [show (fun u : U ↦ A₀ u.1.1 u.1.2) = xU from by ext u; simp [A₀, u.2],
      Matrix.mulVec_mulVec, hPM, Matrix.one_mulVec]; ring
  · rintro A ⟨hAg, hB⟩
    have hPx : P.mulVec (fun u : U ↦ A u.1.1 u.1.2) = bU := by
      ext u₀; have h0 := congrFun hB (pivRow u₀); rw [hpivot_eq A hAg u₀] at h0
      exact (eq_sub_of_add_eq h0).trans (sub_sub_cancel s (bU u₀))
    have hx : (fun u : U ↦ A u.1.1 u.1.2) = xU := by
      simpa [xU, Matrix.mulVec_mulVec, hMP] using congrArg P.adjugate.mulVec hPx
    ext i j; by_cases hij : (i, j) ∈ U
    · have h1 := congrFun hx ⟨(i, j), hij⟩; dsimp only at h1; simp [A₀, hij, h1]
    · simp [A₀, hij, hAg (i, j) hij]

private def ind (P : Prop) [Decidable P] (R : Type*) [Zero R] [One R] : R :=
  if P then 1 else 0

@[simp] private lemma ind_def (P : Prop) [Decidable P] (R : Type*) [Zero R] [One R] :
    ind P R = if P then 1 else 0 := rfl

private lemma sum_fin_ite_eq {n a : ℕ} (ha : a < n) (R : Type*) [Semiring R] :
    (∑ j : Fin n, if j.1 = a then (1 : R) else 0) = 1 :=
  (Fintype.sum_eq_single ⟨a, ha⟩ fun j hj ↦ by simp [Fin.val_ne_of_ne hj]).trans (by simp)

private lemma sum_fin_ite_eq' {n a : ℕ} (ha : a < n) (R : Type*) [Semiring R] :
    (∑ j : Fin n, if a = j.1 then (1 : R) else 0) = 1 := by
  simpa [eq_comm] using sum_fin_ite_eq ha R

private lemma sum_fin_pred_ite_eq {n a : ℕ} (ha : a < n) (R : Type*) [Ring R] :
    (∑ i : Fin (n - 1), if i.1 + 1 = a then (1 : R) else 0) = 1 - ind (a = 0) R := by
  by_cases ha0 : a = 0
  · simp [ha0]
  · have h1 : (∑ i : Fin (n - 1), if i.1 + 1 = a then (1 : R) else 0) = 1 := by
      refine (Fintype.sum_eq_single ⟨a - 1, by omega⟩ fun i hi ↦ ?_).trans ?_
      · simp [show i.1 + 1 ≠ a from fun h ↦ Fin.val_ne_of_ne hi (by dsimp; omega)]
      · simp [Nat.sub_add_cancel (Nat.pos_of_ne_zero ha0)]
    rw [h1]; simp [ha0]

private lemma sum_fin_pred_ite_eq' {n a : ℕ} (ha : a < n) (R : Type*) [Ring R] :
    (∑ i : Fin (n - 1), if a = i.1 + 1 then (1 : R) else 0) = 1 - ind (a = 0) R := by
  simpa [eq_comm] using sum_fin_pred_ite_eq ha R

/-! #### Latin square rank and unique recovery -/

private def latinPivotRow (n : ℕ) (u : latinPivotUnknowns n) : Fin (2 * n) :=
  if u.1.1.1 = 0 then ⟨u.1.2.1, by have := u.1.2.2; omega⟩
  else ⟨n + u.1.1.1, by have := u.1.1.2; omega⟩

private def latinDepMatrix (n : ℕ) (R : Type*) [CommRing R] :
    Matrix (Fin (2 * n)) (latinPivotUnknowns n) R :=
  Matrix.of fun r u ↦
    if u.1.1.1 = 0 then (if r.1 < n then ind (u.1.2.1 = r.1) R else ind (r.1 - n = 0) R)
    else if r.1 < n then 0 else if r.1 - n = 0 then -1 else ind (u.1.1.1 = r.1 - n) R

private lemma sum_latinPivotUnknowns_coe {n : ℕ} (hn : 0 < n) {R : Type*} [AddCommMonoid R]
    (g : latinPivotUnknowns n → R) : (∑ u : latinPivotUnknowns n, g u) =
      (∑ j : Fin n, g (latinColPivot hn j)) + ∑ i : Fin (n - 1), g (latinRowPivot hn i) := by
  rw [← (latinPivotEquiv hn).sum_comp, Fintype.sum_sum_type]; rfl

private lemma det_latinPivotSubmatrix (n : ℕ) (R : Type*) [CommRing R] :
    ((latinUnitMatrix n R).submatrix (latinPivotRow n)
      (fun u ↦ gridFlattenEquiv n u.1)).det = 1 := by
  refine det_pivotSubmatrix_eq_one (latinUnitMatrix n R) (latinPivotUnknowns n)
    (latinPivotRow n) (fun u ↦ ?_) (fun u v hlt ↦ ?_)
  · dsimp only [latinPivotRow]; split_ifs with hu0
    · rw [latinUnitMatrix_col_apply, gridFlattenEquiv_apply, mod_mul_add_self_of_lt u.1.2.2]; simp
    · rw [latinUnitMatrix_row_apply, gridFlattenEquiv_apply, div_mul_add_self_of_lt u.1.2.2]; simp
  · have hlt' : v.1.1.1 * n + v.1.2.1 < u.1.1.1 * n + u.1.2.1 := hlt
    dsimp only [latinPivotRow]; split_ifs with hu0
    · rw [latinUnitMatrix_col_apply, gridFlattenEquiv_apply, mod_mul_add_self_of_lt v.1.2.2]
      simp [show v.1.2.1 ≠ u.1.2.1 by rw [hu0, zero_mul, zero_add] at hlt'; omega]
    · have hu2 : u.1.2.1 = 0 := ((mem_latinPivotUnknowns n u.1).1 u.2).resolve_left hu0
      rw [latinUnitMatrix_row_apply, gridFlattenEquiv_apply, div_mul_add_self_of_lt v.1.2.2]
      simp [show v.1.1.1 ≠ u.1.1.1 from
        fun heq ↦ by rw [hu2, add_zero] at hlt'; rw [heq] at hlt'; omega]

private lemma latinUnitMatrix_pivotRow_col {n : ℕ} (hn : 0 < n) (R : Type*) [Zero R] [One R]
    (j : Fin n) (k : Fin (n * n)) :
    latinUnitMatrix n R (latinPivotRow n (latinColPivot hn j)) k =
      if k.1 % n = j.1 then 1 else 0 := latinUnitMatrix_col_apply n R j k

private lemma latinUnitMatrix_pivotRow_row {n : ℕ} (hn : 0 < n) (R : Type*) [Zero R] [One R]
    (i : Fin (n - 1)) (k : Fin (n * n)) :
    latinUnitMatrix n R (latinPivotRow n (latinRowPivot hn i)) k =
      if k.1 / n = i.1 + 1 then 1 else 0 :=
  latinUnitMatrix_row_apply n R ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ k

@[simp] private lemma latinDepMatrix_col {n : ℕ} (hn : 0 < n) (R : Type*) [CommRing R]
    (r : Fin (2 * n)) (j : Fin n) : latinDepMatrix n R r (latinColPivot hn j) =
      if r.1 < n then ind (j.1 = r.1) R else ind (r.1 - n = 0) R := rfl

@[simp] private lemma latinDepMatrix_row {n : ℕ} (hn : 0 < n) (R : Type*) [CommRing R]
    (r : Fin (2 * n)) (i : Fin (n - 1)) : latinDepMatrix n R r (latinRowPivot hn i) =
      if r.1 < n then 0 else if r.1 - n = 0 then -1 else ind (i.1 + 1 = r.1 - n) R := by
  dsimp only [latinDepMatrix, latinRowPivot, Matrix.of_apply]; simp

private lemma latinUnitMatrix_eq_dep_mul (n : ℕ) (hn : 0 < n) (R : Type*) [CommRing R] :
    latinUnitMatrix n R =
      latinDepMatrix n R * (latinUnitMatrix n R).submatrix (latinPivotRow n) id := by
  ext r k; rw [Matrix.mul_apply, sum_latinPivotUnknowns_coe hn]
  simp only [Matrix.submatrix_apply, id_eq, latinUnitMatrix_pivotRow_col,
    latinUnitMatrix_pivotRow_row, latinDepMatrix_col, latinDepMatrix_row]
  have hk_div : k.1 / n < n := Nat.div_lt_of_lt_mul k.2
  have hk_mod : k.1 % n < n := Nat.mod_lt k.1 hn; have hr_lt := r.isLt
  by_cases hr : r.1 < n
  · simp only [hr, ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero]
    rw [Fintype.sum_eq_single ⟨r.1, hr⟩]
    · simp [latinUnitMatrix_apply, hr, eq_comm]
    · intro j hj; simp [Fin.val_ne_of_ne hj]
  · by_cases hr0 : r.1 - n = 0
    · have hr_eq : r = ⟨n + (⟨0, hn⟩ : Fin n).1, by dsimp; omega⟩ := Fin.ext (by dsimp; omega)
      simp only [hr, hr0, ↓reduceIte, ind_def, one_mul, neg_one_mul, Finset.sum_neg_distrib]
      rw [sum_fin_ite_eq' hk_mod R, sum_fin_pred_ite_eq' hk_div R, hr_eq, latinUnitMatrix_row_apply]
      dsimp only; by_cases hk0 : k.1 / n = 0 <;> simp [hk0]
    · simp only [hr, hr0, ↓reduceIte, ind_def, zero_mul, Finset.sum_const_zero, zero_add]
      rw [Fintype.sum_eq_single ⟨r.1 - n - 1, by omega⟩]
      · have heq : r.1 - n - 1 + 1 = r.1 - n := by omega
        dsimp only; simp [heq, latinUnitMatrix_apply, hr]
      · intro i hi
        simp [show i.1 + 1 ≠ r.1 - n from fun h ↦ Fin.val_ne_of_ne hi (by dsimp; omega)]

private lemma sum_latinDepMatrix_row (n : ℕ) (hn : 0 < n) (R : Type*) [CommRing R]
    (r : Fin (2 * n)) : (∑ u : latinPivotUnknowns n, latinDepMatrix n R r u) = 1 := by
  rw [sum_latinPivotUnknowns_coe hn]; simp only [latinDepMatrix_col, latinDepMatrix_row]
  have hr_lt := r.isLt; by_cases hr : r.1 < n
  · simp only [hr, ↓reduceIte, Finset.sum_const_zero, add_zero, ind_def]; exact sum_fin_ite_eq hr R
  · by_cases hr0 : r.1 - n = 0
    · simp only [hr, hr0, ↓reduceIte, ind_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, mul_neg]; rw [Nat.cast_pred hn]; ring
    · simp only [hr, hr0, ↓reduceIte, Finset.sum_const_zero, zero_add, ind_def]
      rw [sum_fin_pred_ite_eq (by omega) R]; simp [hr0]

/-- Exact rank of `latinUnitMatrix n R` over any integral domain `R`: `2 * n - 1`. -/
theorem rank_latinUnitMatrix (n : ℕ) (hn : 0 < n) (R : Type*) [CommRing R] [IsDomain R] :
    (latinUnitMatrix n R).rank = 2 * n - 1 := by
  rw [rank_of_pivot (latinUnitMatrix n R) (latinPivotUnknowns n) (latinPivotRow n)
    (latinDepMatrix n R) (det_latinPivotSubmatrix n R) (latinUnitMatrix_eq_dep_mul n hn R),
    card_latinPivotUnknowns n hn]

/-- Full column rank of `unknownColumnSubmatrix (latinUnitMatrix n R) (latinPivotUnknowns n)`. -/
theorem rank_unknownColumnSubmatrix_latinPivotUnknowns (n : ℕ) (hn : 0 < n) (R : Type*)
    [CommRing R] [IsDomain R] :
    (unknownColumnSubmatrix (latinUnitMatrix n R) (latinPivotUnknowns n)).rank = 2 * n - 1 := by
  rw [rank_unknownColumnSubmatrix_of_pivot (latinUnitMatrix n R) (latinPivotUnknowns n)
    (latinPivotRow n) (det_latinPivotSubmatrix n R), card_latinPivotUnknowns n hn]

/-- Unique solvability of the Latin square unit-sum system when entries outside
`latinPivotUnknowns n` are prescribed by `g`, over any commutative ring `R`. -/
theorem existsUnique_solution_latinPivotUnknowns {n : ℕ} (hn : 0 < n)
    {R : Type*} [CommRing R] (g : Fin n → Fin n → R) :
    ∃! A : Fin n → Fin n → R,
      (∀ p ∉ latinPivotUnknowns n, A p.1 p.2 = g p.1 p.2) ∧
        (latinUnitMatrix n R).mulVec (gridFlattenLinearEquiv n R A) = latinUnitRhs n R := by
  simpa [latinUnitRhs_def] using
    existsUnique_solution_of_pivot (latinUnitMatrix n R) (latinPivotUnknowns n)
      (latinPivotRow n) (latinDepMatrix n R) (det_latinPivotSubmatrix n R)
      (latinUnitMatrix_eq_dep_mul n hn R) (sum_latinDepMatrix_row n hn R)
      (unitSymbolSum n : R) g

/-! #### Sudoku rank and unique recovery -/

private lemma div_mul_add_div_lt {i j l m : ℕ} (hi : i < l * m) (hj : j < l * m) :
    (i / l) * l + j / m < l * m :=
  Nat.mul_comm m l ▸
    mul_add_lt_mul_of_lt (Nat.div_lt_of_lt_mul hi) (Nat.div_lt_of_lt_mul (Nat.mul_comm l m ▸ hj))

private def sudokuPivotRow (l m : ℕ) (u : sudokuPivotUnknowns l m) : Fin (3 * (l * m)) :=
  if u.1.1.1 = 0 then ⟨u.1.2.1, by have := u.1.2.2; omega⟩
  else if u.1.2.1 = 0 then ⟨l * m + u.1.1.1, by have := u.1.1.2; omega⟩
  else ⟨2 * (l * m) + ((u.1.1.1 / l) * l + u.1.2.1 / m), by
    have := div_mul_add_div_lt u.1.1.2 u.1.2.2; omega⟩

private def sudokuDepMatrix (l m : ℕ) (R : Type*) [CommRing R] :
    Matrix (Fin (3 * (l * m))) (sudokuPivotUnknowns l m) R :=
  Matrix.of fun r u ↦
    let n := l * m; let b := r.1 - 2 * n; let q := b / l; let s := b % l
    if u.1.1.1 = 0 then
      if r.1 < n then ind (u.1.2.1 = r.1) R
      else if r.1 < 2 * n then ind (r.1 - n = 0) R else ind (q = 0) R * ind (u.1.2.1 / m = s) R
    else if u.1.2.1 = 0 then
      if r.1 < n then 0
      else if r.1 < 2 * n then (if r.1 - n = 0 then -1 else ind (u.1.1.1 = r.1 - n) R)
      else ind (s = 0) R * ind (u.1.1.1 / l = q) R - ind (q = 0) R * ind (s = 0) R
    else if r.1 < 2 * n then 0
      else (ind (u.1.1.1 / l = q) R - ind (q = 0) R) * (ind (u.1.2.1 / m = s) R - ind (s = 0) R)

private lemma sum_sudokuPivotUnknowns_coe {l m : ℕ} (hl : 0 < l) (hm : 0 < m)
    {R : Type*} [AddCommMonoid R] (g : sudokuPivotUnknowns l m → R) :
    (∑ u : sudokuPivotUnknowns l m, g u) =
      (∑ j : Fin (l * m), g (sudokuColPivot hl hm j)) +
        (∑ i : Fin (l * m - 1), g (sudokuRowPivot hl hm i)) +
        ∑ q : Fin (m - 1), ∑ s : Fin (l - 1), g (sudokuBlkPivot hl hm q s) := by
  rw [← (sudokuPivotEquiv hl hm).sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_prod_type, add_assoc]; rfl

private lemma det_sudokuPivotSubmatrix (l m : ℕ) (R : Type*) [CommRing R] :
    ((sudokuUnitMatrix l m R).submatrix (sudokuPivotRow l m)
      (fun u ↦ gridFlattenEquiv (l * m) u.1)).det = 1 := by
  refine det_pivotSubmatrix_eq_one (sudokuUnitMatrix l m R) (sudokuPivotUnknowns l m)
    (sudokuPivotRow l m) (fun u ↦ ?_) (fun u v hlt ↦ ?_)
  · dsimp only [sudokuPivotRow]; split_ifs with hu1 hu2
    · rw [sudokuUnitMatrix_col_apply, gridFlattenEquiv_apply, mod_mul_add_self_of_lt u.1.2.2]; simp
    · rw [sudokuUnitMatrix_row_apply, gridFlattenEquiv_apply, div_mul_add_self_of_lt u.1.2.2]; simp
    · have hb := div_mul_add_div_lt u.1.1.2 u.1.2.2
      rw [sudokuUnitMatrix_block_apply l m R ⟨(u.1.1.1 / l) * l + u.1.2.1 / m, hb⟩,
        gridFlattenEquiv_apply, div_mul_add_self_of_lt u.1.2.2, mod_mul_add_self_of_lt u.1.2.2]
      simp
  · have hlt' : v.1.1.1 * (l * m) + v.1.2.1 < u.1.1.1 * (l * m) + u.1.2.1 := hlt
    dsimp only [sudokuPivotRow]; split_ifs with hu1 hu2
    · rw [sudokuUnitMatrix_col_apply, gridFlattenEquiv_apply, mod_mul_add_self_of_lt v.1.2.2]
      simp [show v.1.2.1 ≠ u.1.2.1 by rw [hu1, zero_mul, zero_add] at hlt'; omega]
    · rw [sudokuUnitMatrix_row_apply, gridFlattenEquiv_apply, div_mul_add_self_of_lt v.1.2.2]
      simp [show v.1.1.1 ≠ u.1.1.1 from
        fun heq ↦ by rw [hu2, add_zero] at hlt'; rw [heq] at hlt'; omega]
    · rcases (mem_sudokuPivotUnknowns l m u.1).1 u.2 with h0 | h0 | ⟨hmod1, hmod2⟩
      · exact absurd h0 hu1
      · exact absurd h0 hu2
      · have hb := div_mul_add_div_lt u.1.1.2 u.1.2.2
        rw [sudokuUnitMatrix_block_apply l m R ⟨(u.1.1.1 / l) * l + u.1.2.1 / m, hb⟩,
          gridFlattenEquiv_apply, div_mul_add_self_of_lt v.1.2.2, mod_mul_add_self_of_lt v.1.2.2]
        have hne : (v.1.1.1 / l) * l + v.1.2.1 / m ≠ (u.1.1.1 / l) * l + u.1.2.1 / m := by
          intro heq
          have hv2 : v.1.2.1 < m * l := Nat.mul_comm l m ▸ v.1.2.2
          have hu2 : u.1.2.1 < m * l := Nat.mul_comm l m ▸ u.1.2.2
          rcases block_coord_inj (Nat.div_lt_of_lt_mul hv2)
            (Nat.div_lt_of_lt_mul hu2) heq with ⟨hdiv1, hdiv2⟩
          have hu1_eq : (u.1.1.1 / l) * l = u.1.1.1 := by
            have hdm := Nat.div_add_mod u.1.1.1 l; rw [hmod1, add_zero, mul_comm] at hdm; exact hdm
          have hu2_eq : (u.1.2.1 / m) * m = u.1.2.1 := by
            have hdm := Nat.div_add_mod u.1.2.1 m; rw [hmod2, add_zero, mul_comm] at hdm; exact hdm
          have hle1 : u.1.1.1 ≤ v.1.1.1 :=
            (Nat.div_mul_le_self v.1.1.1 l).trans_eq' (by rw [← hu1_eq, ← hdiv1, mul_comm])
          have hle2 : u.1.2.1 ≤ v.1.2.1 :=
            (Nat.div_mul_le_self v.1.2.1 m).trans_eq' (by rw [← hu2_eq, ← hdiv2, mul_comm])
          have hle_prod := Nat.add_le_add (Nat.mul_le_mul_right (l * m) hle1) hle2; omega
        simp [hne]

private lemma sum_fin_mul_div_eq {l m s : ℕ} (hs : s < l) (hm : 0 < m) (R : Type*) [Semiring R] :
    (∑ j : Fin (l * m), if j.1 / m = s then (1 : R) else 0) = (m : R) := by
  let e : Fin l × Fin m ≃ Fin (l * m) :=
    { toFun := fun p ↦ ⟨p.1.1 * m + p.2.1, mul_add_lt_mul_of_lt p.1.2 p.2.2⟩
      invFun := fun j ↦ (⟨j.1 / m, Nat.div_lt_of_lt_mul (Nat.mul_comm l m ▸ j.2)⟩,
        ⟨j.1 % m, Nat.mod_lt j.1 hm⟩)
      left_inv := fun ⟨_, b⟩ ↦ by
        ext <;> [exact div_mul_add_self_of_lt b.2; exact mod_mul_add_self_of_lt b.2]
      right_inv := fun j ↦ by
        ext; dsimp only; rw [mul_comm (j.1 / m) m]; exact Nat.div_add_mod j.1 m }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  have hinner : ∀ a : Fin l, (∑ b : Fin m, if (e (a, b)).1 / m = s then (1 : R) else 0) =
      if a.1 = s then (m : R) else 0 := fun a ↦ by
    simp [show ∀ b : Fin m, (e (a, b)).1 / m = a.1 from fun b ↦ div_mul_add_self_of_lt b.2]
  rw [Finset.sum_congr rfl fun a _ ↦ hinner a, Fintype.sum_eq_single ⟨s, hs⟩]
  · simp
  · intro a ha; simp [Fin.val_ne_of_ne ha]

private lemma sum_fin_mul_pred_div_eq {l m q : ℕ} (hl : 0 < l) (hm : 0 < m)
    (hq : q < m) (R : Type*) [CommRing R] :
    (∑ i : Fin (l * m - 1), if (i.1 + 1) / l = q then (1 : R) else 0) =
      (l : R) - ind (q = 0) R := by
  have hfull : (∑ i : Fin (l * m), if i.1 / l = q then (1 : R) else 0) = (l : R) := by
    let e : Fin (m * l) ≃ Fin (l * m) := finCongr (Nat.mul_comm m l)
    rw [← e.sum_comp]; simpa [e] using sum_fin_mul_div_eq (l := m) (m := l) hq hl R
  let e2 : Fin ((l * m - 1) + 1) ≃ Fin (l * m) := finCongr (Nat.sub_add_cancel (Nat.mul_pos hl hm))
  rw [← e2.sum_comp, Fin.sum_univ_succ] at hfull
  have h0 : (if (e2 0).1 / l = q then (1 : R) else 0) = ind (q = 0) R := by
    rw [show (e2 0).1 = 0 from rfl, Nat.zero_div]; simp [eq_comm]
  rw [h0] at hfull; exact eq_sub_of_add_eq' (by simpa [e2] using hfull)

private lemma sudokuUnitMatrix_pivotRow_col {l m : ℕ} (hl : 0 < l) (hm : 0 < m)
    (R : Type*) [Zero R] [One R] (j : Fin (l * m)) (k : Fin ((l * m) * (l * m))) :
    sudokuUnitMatrix l m R (sudokuPivotRow l m (sudokuColPivot hl hm j)) k =
      if k.1 % (l * m) = j.1 then 1 else 0 := sudokuUnitMatrix_col_apply l m R j k

private lemma sudokuUnitMatrix_pivotRow_row {l m : ℕ} (hl : 0 < l) (hm : 0 < m)
    (R : Type*) [Zero R] [One R] (i : Fin (l * m - 1)) (k : Fin ((l * m) * (l * m))) :
    sudokuUnitMatrix l m R (sudokuPivotRow l m (sudokuRowPivot hl hm i)) k =
      if k.1 / (l * m) = i.1 + 1 then 1 else 0 :=
  sudokuUnitMatrix_row_apply l m R ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ k

private lemma sudokuUnitMatrix_pivotRow_blk {l m : ℕ} (hl : 0 < l) (hm : 0 < m)
    (R : Type*) [Zero R] [One R] (q : Fin (m - 1)) (s : Fin (l - 1))
    (k : Fin ((l * m) * (l * m))) :
    sudokuUnitMatrix l m R (sudokuPivotRow l m (sudokuBlkPivot hl hm q s)) k =
      if ((k.1 / (l * m)) / l) * l + (k.1 % (l * m)) / m =
          (q.1 + 1) * l + (s.1 + 1) then 1 else 0 := by
  have hb_lt : (q.1 + 1) * l + (s.1 + 1) < l * m := by
    have hq' := q.2; have hs' := s.2
    have h1 : (q.1 + 1) * l + (s.1 + 1) < (q.1 + 1) * l + l := Nat.add_lt_add_left (by omega) _
    have h2 : (q.1 + 1) * l + l = (q.1 + 2) * l := by ring
    have h3 : (q.1 + 2) * l ≤ m * l := Nat.mul_le_mul_right l (by omega)
    have h4 : m * l = l * m := Nat.mul_comm m l; omega
  have hr_eq : sudokuPivotRow l m (sudokuBlkPivot hl hm q s) =
      ⟨2 * (l * m) + ((q.1 + 1) * l + (s.1 + 1)), by omega⟩ := by
    ext; simp [sudokuPivotRow, sudokuBlkPivot, Nat.mul_ne_zero (Nat.succ_ne_zero _) hl.ne',
      Nat.mul_ne_zero (Nat.succ_ne_zero _) hm.ne', Nat.mul_div_cancel _ hl,
      Nat.mul_div_cancel _ hm]
  rw [hr_eq, sudokuUnitMatrix_block_apply l m R ⟨(q.1 + 1) * l + (s.1 + 1), hb_lt⟩]

@[simp] private lemma sudokuDepMatrix_col {l m : ℕ} (hl : 0 < l) (hm : 0 < m) (R : Type*)
    [CommRing R] (r : Fin (3 * (l * m))) (j : Fin (l * m)) :
    sudokuDepMatrix l m R r (sudokuColPivot hl hm j) =
      if r.1 < l * m then ind (j.1 = r.1) R
      else if r.1 < 2 * (l * m) then ind (r.1 - l * m = 0) R
      else ind ((r.1 - 2 * (l * m)) / l = 0) R *
        ind (j.1 / m = (r.1 - 2 * (l * m)) % l) R := rfl

@[simp] private lemma sudokuDepMatrix_row {l m : ℕ} (hl : 0 < l) (hm : 0 < m) (R : Type*)
    [CommRing R] (r : Fin (3 * (l * m))) (i : Fin (l * m - 1)) :
    sudokuDepMatrix l m R r (sudokuRowPivot hl hm i) =
      if r.1 < l * m then 0
      else if r.1 < 2 * (l * m) then (if r.1 - l * m = 0 then -1 else ind (i.1 + 1 = r.1 - l * m) R)
      else ind ((r.1 - 2 * (l * m)) % l = 0) R *
          ind ((i.1 + 1) / l = (r.1 - 2 * (l * m)) / l) R -
        ind ((r.1 - 2 * (l * m)) / l = 0) R * ind ((r.1 - 2 * (l * m)) % l = 0) R := by
  dsimp only [sudokuDepMatrix, sudokuRowPivot, Matrix.of_apply]; simp

@[simp] private lemma sudokuDepMatrix_blk {l m : ℕ} (hl : 0 < l) (hm : 0 < m) (R : Type*)
    [CommRing R] (r : Fin (3 * (l * m))) (q : Fin (m - 1)) (s : Fin (l - 1)) :
    sudokuDepMatrix l m R r (sudokuBlkPivot hl hm q s) =
      if r.1 < 2 * (l * m) then 0
      else (ind (q.1 + 1 = (r.1 - 2 * (l * m)) / l) R - ind ((r.1 - 2 * (l * m)) / l = 0) R) *
        (ind (s.1 + 1 = (r.1 - 2 * (l * m)) % l) R - ind ((r.1 - 2 * (l * m)) % l = 0) R) := by
  simp [sudokuDepMatrix, sudokuBlkPivot, Nat.mul_ne_zero (Nat.succ_ne_zero _) hl.ne',
    Nat.mul_ne_zero (Nat.succ_ne_zero _) hm.ne', Nat.mul_div_cancel _ hl,
    Nat.mul_div_cancel _ hm]

private lemma sum_blk_pivot_match {l m q s q₀ s₀ : ℕ} (hq₀ : q₀ < m) (hs₀ : s₀ < l)
    (R : Type*) [CommRing R] :
    (∑ q' : Fin (m - 1), ∑ s' : Fin (l - 1),
      (ind (q'.1 + 1 = q) R - ind (q = 0) R) * (ind (s'.1 + 1 = s) R - ind (s = 0) R) *
        if q₀ * l + s₀ = (q'.1 + 1) * l + (s'.1 + 1) then (1 : R) else 0) =
      (1 - ind (q₀ = 0) R) * (1 - ind (s₀ = 0) R) *
        (ind (q₀ = q) R - ind (q = 0) R) * (ind (s₀ = s) R - ind (s = 0) R) := by
  have hp_eq : ∀ (q' : Fin (m - 1)) (s' : Fin (l - 1)),
      (q₀ * l + s₀ = (q'.1 + 1) * l + (s'.1 + 1)) ↔ (q'.1 + 1 = q₀ ∧ s'.1 + 1 = s₀) := fun q' s' ↦
    ⟨fun h ↦ by
      rcases block_coord_inj hs₀ (by omega : s'.1 + 1 < l) h with ⟨h1, h2⟩
      exact ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
  by_cases h0 : q₀ = 0 ∨ s₀ = 0
  · have hzero : ∀ (q' : Fin (m - 1)) (s' : Fin (l - 1)),
        ¬ (q₀ * l + s₀ = (q'.1 + 1) * l + (s'.1 + 1)) := fun q' s' h ↦ by
      rcases (hp_eq q' s').1 h with ⟨h1, h2⟩; omega
    have hzero_rhs : (1 - ind (q₀ = 0) R) * (1 - ind (s₀ = 0) R) = 0 := by
      rcases h0 with h0 | h0 <;> simp [h0]
    rw [hzero_rhs, zero_mul, zero_mul]
    exact Finset.sum_eq_zero fun q' _ ↦ Finset.sum_eq_zero fun s' _ ↦ by simp [hzero q' s']
  · push Not at h0; rcases h0 with ⟨hq0, hs0⟩
    have hq_sub : q₀ - 1 < m - 1 := Nat.sub_lt_sub_right (Nat.pos_of_ne_zero hq0) hq₀
    have hs_sub : s₀ - 1 < l - 1 := Nat.sub_lt_sub_right (Nat.pos_of_ne_zero hs0) hs₀
    simp only [ind_def, hq0, hs0, ↓reduceIte, sub_zero, one_mul]
    rw [Fintype.sum_eq_single ⟨q₀ - 1, hq_sub⟩]
    · rw [Fintype.sum_eq_single ⟨s₀ - 1, hs_sub⟩]
      · have h1 : q₀ - 1 + 1 = q₀ := Nat.sub_add_cancel (Nat.pos_of_ne_zero hq0)
        have h2 : s₀ - 1 + 1 = s₀ := Nat.sub_add_cancel (Nat.pos_of_ne_zero hs0)
        dsimp only; simp [h1, h2]
      · intro s' hs'
        have hne : ¬ (q₀ * l + s₀ =
            (⟨q₀ - 1, hq_sub⟩ : Fin (m - 1)).1.succ * l + (s'.1 + 1)) := by
          rw [hp_eq ⟨q₀ - 1, hq_sub⟩ s']; rintro ⟨_, h2⟩
          exact Fin.val_ne_of_ne hs' (by dsimp; omega)
        simp [hne]
    · intro q' hq'; refine Finset.sum_eq_zero fun s' _ ↦ ?_
      have hne : ¬ (q₀ * l + s₀ = (q'.1 + 1) * l + (s'.1 + 1)) := by
        rw [hp_eq]; rintro ⟨h1, _⟩; exact Fin.val_ne_of_ne hq' (by dsimp; omega)
      simp [hne]

private lemma sudoku_block_ring_id {R : Type*} [CommRing R] (q s q₀ s₀ : ℕ) :
    (if q₀ = q ∧ s₀ = s then (1 : R) else 0) =
      ind (q = 0) R * ind (s₀ = s) R +
        (1 - ind (q₀ = 0) R) *
          (ind (s = 0) R * ind (q₀ = q) R - ind (q = 0) R * ind (s = 0) R) +
        (1 - ind (q₀ = 0) R) * (1 - ind (s₀ = 0) R) *
          (ind (q₀ = q) R - ind (q = 0) R) * (ind (s₀ = s) R - ind (s = 0) R) := by
  by_cases hq : q = 0 <;> by_cases hs : s = 0 <;> by_cases hq₀ : q₀ = 0 <;>
    by_cases hs₀ : s₀ = 0 <;> by_cases h1 : q₀ = q <;> by_cases h2 : s₀ = s <;>
    simp_all [eq_comm]

private lemma sum_sudoku_rowPivot_match {l m q s : ℕ} (hl : 0 < l) (hm : 0 < m)
    (k : Fin ((l * m) * (l * m))) (R : Type*) [CommRing R] :
    (∑ i : Fin (l * m - 1),
      (ind (s = 0) R * ind ((i.1 + 1) / l = q) R - ind (q = 0) R * ind (s = 0) R) *
        if k.1 / (l * m) = i.1 + 1 then 1 else 0) =
      (1 - ind ((k.1 / (l * m)) / l = 0) R) *
        (ind (s = 0) R * ind ((k.1 / (l * m)) / l = q) R - ind (q = 0) R * ind (s = 0) R) := by
  have hk_div : k.1 / (l * m) < l * m := Nat.div_lt_of_lt_mul k.2
  by_cases hkn0 : k.1 / (l * m) = 0
  · simp [hkn0]
  · have hk_sub : k.1 / (l * m) - 1 < l * m - 1 :=
      Nat.sub_lt_sub_right (Nat.pos_of_ne_zero hkn0) hk_div
    rw [Fintype.sum_eq_single ⟨k.1 / (l * m) - 1, hk_sub⟩]
    · have heq : k.1 / (l * m) - 1 + 1 = k.1 / (l * m) :=
        Nat.sub_add_cancel (Nat.pos_of_ne_zero hkn0)
      dsimp only; rw [heq]
      by_cases hq₀0 : (k.1 / (l * m)) / l = 0 <;> by_cases hq0 : q = 0 <;>
        by_cases hs0 : s = 0 <;> simp [hq₀0, hq0, hs0, eq_comm]
    · intro i hi
      simp [show k.1 / (l * m) ≠ i.1 + 1 from
        fun h ↦ Fin.val_ne_of_ne hi (by have := Nat.mul_pos hl hm; dsimp; omega)]

private lemma sudokuUnitMatrix_eq_dep_mul (l m : ℕ) (hl : 0 < l) (hm : 0 < m)
    (R : Type*) [CommRing R] :
    sudokuUnitMatrix l m R =
      sudokuDepMatrix l m R * (sudokuUnitMatrix l m R).submatrix (sudokuPivotRow l m) id := by
  have hn : 0 < l * m := Nat.mul_pos hl hm
  ext r k; rw [Matrix.mul_apply, sum_sudokuPivotUnknowns_coe hl hm]
  simp only [Matrix.submatrix_apply, id_eq, sudokuUnitMatrix_pivotRow_col,
    sudokuUnitMatrix_pivotRow_row, sudokuUnitMatrix_pivotRow_blk,
    sudokuDepMatrix_col, sudokuDepMatrix_row, sudokuDepMatrix_blk]
  have hk_div : k.1 / (l * m) < l * m := Nat.div_lt_of_lt_mul k.2
  have hk_mod : k.1 % (l * m) < l * m := Nat.mod_lt k.1 hn; have hr_lt := r.isLt
  by_cases hr1 : r.1 < l * m
  · have hr2 : r.1 < 2 * (l * m) := by omega
    simp only [hr1, hr2, ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero]
    rw [Fintype.sum_eq_single ⟨r.1, hr1⟩]
    · simp [sudokuUnitMatrix_apply, hr1, eq_comm]
    · intro j hj; simp [Fin.val_ne_of_ne hj]
  · by_cases hr2 : r.1 < 2 * (l * m)
    · simp only [hr1, hr2, ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero]
      by_cases hr0 : r.1 - l * m = 0
      · have hr_eq : r = ⟨l * m + (⟨0, hn⟩ : Fin (l * m)).1, by dsimp; omega⟩ :=
          Fin.ext (by dsimp; omega)
        simp only [hr0, ↓reduceIte, ind_def, one_mul, neg_one_mul, Finset.sum_neg_distrib]
        rw [sum_fin_ite_eq' hk_mod R, sum_fin_pred_ite_eq' hk_div R, hr_eq,
          sudokuUnitMatrix_row_apply]; dsimp only; by_cases hk0 : k.1 / (l * m) = 0 <;> simp [hk0]
      · simp only [hr0, ↓reduceIte, ind_def, zero_mul, Finset.sum_const_zero, zero_add]
        rw [Fintype.sum_eq_single ⟨r.1 - l * m - 1, by omega⟩]
        · have heq : r.1 - l * m - 1 + 1 = r.1 - l * m := by omega
          dsimp only; simp [heq, sudokuUnitMatrix_apply, hr1, hr2]
        · intro i hi
          simp [show i.1 + 1 ≠ r.1 - l * m from fun h ↦ Fin.val_ne_of_ne hi (by dsimp; omega)]
    · simp only [hr1, hr2, ↓reduceIte]
      let b := r.1 - 2 * (l * m); let q := b / l; let s := b % l
      let q₀ := (k.1 / (l * m)) / l; let s₀ := (k.1 % (l * m)) / m
      have hs_lt : s < l := Nat.mod_lt b hl
      have hq₀_lt : q₀ < m := Nat.div_lt_of_lt_mul hk_div
      have hs₀_lt : s₀ < l := Nat.div_lt_of_lt_mul (Nat.mul_comm l m ▸ hk_mod)
      have hb_eq : q * l + s = b := by simpa [q, s, mul_comm] using Nat.div_add_mod b l
      have hblk_eq : (q₀ * l + s₀ = b) ↔ (q₀ = q ∧ s₀ = s) :=
        ⟨fun h ↦ block_coord_inj hs₀_lt hs_lt (h.trans hb_eq.symm),
          fun ⟨h1, h2⟩ ↦ by rw [h1, h2, hb_eq]⟩
      have hcol_sum : (∑ j : Fin (l * m), (ind (q = 0) R * ind (j.1 / m = s) R) *
            if k.1 % (l * m) = j.1 then 1 else 0) = ind (q = 0) R * ind (s₀ = s) R := by
        rw [Fintype.sum_eq_single ⟨k.1 % (l * m), hk_mod⟩]
        · simp [s₀]
        · intro j hj; simp [(Fin.val_ne_of_ne hj).symm]
      rw [sudokuUnitMatrix_apply]; dsimp only; simp only [hr1, hr2, ↓reduceIte]
      dsimp only [q, s, q₀, s₀, b] at hcol_sum hblk_eq ⊢
      rw [hcol_sum, sum_sudoku_rowPivot_match hl hm k R, sum_blk_pivot_match hq₀_lt hs₀_lt R]
      simp_rw [hblk_eq]; exact sudoku_block_ring_id q s q₀ s₀

private lemma sum_fin_pred_sub_ind {m q : ℕ} (hq : q < m) (R : Type*) [CommRing R] :
    (∑ q' : Fin (m - 1), (ind (q'.1 + 1 = q) R - ind (q = 0) R)) =
      1 - (m : R) * ind (q = 0) R := by
  rw [Finset.sum_sub_distrib, show (∑ q' : Fin (m - 1), ind (q'.1 + 1 = q) R) = 1 - ind (q = 0) R
      from by simp only [ind_def]; exact sum_fin_pred_ite_eq hq R,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pred (Nat.zero_lt_of_lt hq)]; ring

private lemma sum_sudokuDepMatrix_row (l m : ℕ) (hl : 0 < l) (hm : 0 < m)
    (R : Type*) [CommRing R] (r : Fin (3 * (l * m))) :
    (∑ u : sudokuPivotUnknowns l m, sudokuDepMatrix l m R r u) = 1 := by
  have hn : 0 < l * m := Nat.mul_pos hl hm
  rw [sum_sudokuPivotUnknowns_coe hl hm]
  simp only [sudokuDepMatrix_col, sudokuDepMatrix_row, sudokuDepMatrix_blk]
  have hr_lt := r.isLt; by_cases hr1 : r.1 < l * m
  · have hr2 : r.1 < 2 * (l * m) := by omega
    simp only [hr1, hr2, ↓reduceIte, ind_def, Finset.sum_const_zero, add_zero]
    exact sum_fin_ite_eq hr1 R
  · by_cases hr2 : r.1 < 2 * (l * m)
    · simp only [hr1, hr2, ↓reduceIte, Finset.sum_const_zero, add_zero]
      by_cases hr0 : r.1 - l * m = 0
      · simp only [hr0, ↓reduceIte, ind_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, mul_neg]; rw [Nat.cast_pred hn]; ring
      · simp only [hr0, ↓reduceIte, ind_def, Finset.sum_const_zero, zero_add]
        rw [sum_fin_pred_ite_eq (by omega) R]; simp [hr0]
    · simp only [hr1, hr2, ↓reduceIte]
      let b := r.1 - 2 * (l * m); let q := b / l; let s := b % l
      have hb_lt : b < l * m := by omega
      have hq_lt : q < m := Nat.div_lt_of_lt_mul hb_lt; have hs_lt : s < l := Nat.mod_lt b hl
      have hcol_sum : (∑ j : Fin (l * m), ind (q = 0) R * ind (j.1 / m = s) R) =
          ind (q = 0) R * (m : R) := by
        rw [← Finset.mul_sum]; congr 1; simp only [ind_def]; exact sum_fin_mul_div_eq hs_lt hm R
      have hrow_sum : (∑ i : Fin (l * m - 1),
            (ind (s = 0) R * ind ((i.1 + 1) / l = q) R - ind (q = 0) R * ind (s = 0) R)) =
          ind (s = 0) R * ((l : R) - ind (q = 0) R) -
            ind (q = 0) R * ind (s = 0) R * ((l : R) * (m : R) - 1) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
          show (∑ i : Fin (l * m - 1), ind ((i.1 + 1) / l = q) R) = (l : R) - ind (q = 0) R
            from by simp only [ind_def]; exact sum_fin_mul_pred_div_eq hl hm hq_lt R,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_pred hn, Nat.cast_mul, mul_comm ((l : R) * (m : R) - 1)]
      have hblk_sum : (∑ q' : Fin (m - 1), ∑ s' : Fin (l - 1),
            (ind (q'.1 + 1 = q) R - ind (q = 0) R) * (ind (s'.1 + 1 = s) R - ind (s = 0) R)) =
          (1 - (m : R) * ind (q = 0) R) * (1 - (l : R) * ind (s = 0) R) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sum_fin_pred_sub_ind hq_lt R,
          sum_fin_pred_sub_ind hs_lt R]
      dsimp only [q, s, b] at hcol_sum hrow_sum hblk_sum; rw [hcol_sum, hrow_sum, hblk_sum]; ring

/-- Exact rank of `sudokuUnitMatrix l m R` over any integral domain `R`:
`2 * (l * m) - 1 + (l - 1) * (m - 1)` for `0 < l, 0 < m`. -/
theorem rank_sudokuUnitMatrix (l m : ℕ) (hl : 0 < l) (hm : 0 < m) (R : Type*)
    [CommRing R] [IsDomain R] :
    (sudokuUnitMatrix l m R).rank = 2 * (l * m) - 1 + (l - 1) * (m - 1) := by
  rw [rank_of_pivot (sudokuUnitMatrix l m R) (sudokuPivotUnknowns l m) (sudokuPivotRow l m)
    (sudokuDepMatrix l m R) (det_sudokuPivotSubmatrix l m R)
    (sudokuUnitMatrix_eq_dep_mul l m hl hm R), card_sudokuPivotUnknowns l m hl hm]

/-- Full column rank of `unknownColumnSubmatrix` on `sudokuPivotUnknowns l m`. -/
theorem rank_unknownColumnSubmatrix_sudokuPivotUnknowns (l m : ℕ) (hl : 0 < l) (hm : 0 < m)
    (R : Type*) [CommRing R] [IsDomain R] :
    (unknownColumnSubmatrix (sudokuUnitMatrix l m R) (sudokuPivotUnknowns l m)).rank =
      2 * (l * m) - 1 + (l - 1) * (m - 1) := by
  rw [rank_unknownColumnSubmatrix_of_pivot (sudokuUnitMatrix l m R) (sudokuPivotUnknowns l m)
    (sudokuPivotRow l m) (det_sudokuPivotSubmatrix l m R), card_sudokuPivotUnknowns l m hl hm]

/-- Unique solvability of the `l × m` Sudoku unit-sum system when entries outside
`sudokuPivotUnknowns l m` are prescribed by `g`, over any commutative ring `R`. -/
theorem existsUnique_solution_sudokuPivotUnknowns {l m : ℕ} (hl : 0 < l) (hm : 0 < m)
    {R : Type*} [CommRing R] (g : Fin (l * m) → Fin (l * m) → R) :
    ∃! A : Fin (l * m) → Fin (l * m) → R,
      (∀ p ∉ sudokuPivotUnknowns l m, A p.1 p.2 = g p.1 p.2) ∧
        (sudokuUnitMatrix l m R).mulVec (gridFlattenLinearEquiv (l * m) R A) =
          sudokuUnitRhs l m R := by
  simpa [sudokuUnitRhs_def] using
    existsUnique_solution_of_pivot (sudokuUnitMatrix l m R) (sudokuPivotUnknowns l m)
      (sudokuPivotRow l m) (sudokuDepMatrix l m R) (det_sudokuPivotSubmatrix l m R)
      (sudokuUnitMatrix_eq_dep_mul l m hl hm R) (sum_sudokuDepMatrix_row l m hl hm R)
      (unitSymbolSum (l * m) : R) g

/-! #### Necessary cardinality bounds for full column rank -/

/-- If `unknownColumnSubmatrix (latinUnitMatrix n R) U` has full column rank `U.card`, then
`U.card ≤ 2 * n - 1`. -/
theorem card_le_of_fullColRank_latinUnitMatrix {n : ℕ} (hn : 0 < n) {R : Type*}
    [CommRing R] [IsDomain R] {U : Finset (Fin n × Fin n)}
    (hU : (unknownColumnSubmatrix (latinUnitMatrix n R) U).rank = U.card) :
    U.card ≤ 2 * n - 1 :=
  (card_le_rank_of_fullColRank hU).trans_eq (rank_latinUnitMatrix n hn R)

/-- If `augmentedSystemMatrix (latinUnitMatrix n R) U` has full column rank `n * n`, then
`U.card ≤ 2 * n - 1`. -/
theorem card_le_of_fullColRank_augmentedLatin {n : ℕ} (hn : 0 < n) {R : Type*}
    [CommRing R] [IsDomain R] {U : Finset (Fin n × Fin n)}
    (hU : (augmentedSystemMatrix (latinUnitMatrix n R) U).rank = n * n) :
    U.card ≤ 2 * n - 1 :=
  (card_le_rank_of_fullColRank_augmented hU).trans_eq (rank_latinUnitMatrix n hn R)

/-- If `unknownColumnSubmatrix (sudokuUnitMatrix l m R) U` has full column rank `U.card`, then
`U.card ≤ 2 * (l * m) - 1 + (l - 1) * (m - 1)`. -/
theorem card_le_of_fullColRank_sudokuUnitMatrix {l m : ℕ} (hl : 0 < l) (hm : 0 < m)
    {R : Type*} [CommRing R] [IsDomain R] {U : Finset (Fin (l * m) × Fin (l * m))}
    (hU : (unknownColumnSubmatrix (sudokuUnitMatrix l m R) U).rank = U.card) :
    U.card ≤ 2 * (l * m) - 1 + (l - 1) * (m - 1) :=
  (card_le_rank_of_fullColRank hU).trans_eq (rank_sudokuUnitMatrix l m hl hm R)

/-- If `augmentedSystemMatrix (sudokuUnitMatrix l m R) U` has full column rank `(l * m) * (l * m)`,
then `U.card ≤ 2 * (l * m) - 1 + (l - 1) * (m - 1)`. -/
theorem card_le_of_fullColRank_augmentedSudoku {l m : ℕ} (hl : 0 < l) (hm : 0 < m)
    {R : Type*} [CommRing R] [IsDomain R] {U : Finset (Fin (l * m) × Fin (l * m))}
    (hU : (augmentedSystemMatrix (sudokuUnitMatrix l m R) U).rank = (l * m) * (l * m)) :
    U.card ≤ 2 * (l * m) - 1 + (l - 1) * (m - 1) :=
  (card_le_rank_of_fullColRank_augmented hU).trans_eq (rank_sudokuUnitMatrix l m hl hm R)

end PivotsAndRanks

end PaperLib
