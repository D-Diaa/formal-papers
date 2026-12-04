module

public import PaperLib.LinearAlgebra.Matrix.PZeroMatrix
public import PaperLib.Optimization.Complementarity.ColumnAdequate
public import PaperLib.Optimization.Complementarity.MonotoneLCP

/-!
# Sufficient Matrices, Matrix Hierarchy, and Convexity of LCP Solution Sets

Building on `Matrix.IsColSufficient` (`PaperLib.Optimization.Complementarity.ColumnAdequate`),
`Matrix.IsP0Matrix` (`PaperLib.LinearAlgebra.Matrix.PZeroMatrix`), and
`Complementarity.IsMonotoneMatrix` (`PaperLib.Optimization.Complementarity.MonotoneLCP`), this
module develops row-sufficient and two-sided sufficient matrices (`Matrix.IsRowSufficient`,
`Matrix.IsSufficient`), the Cottle–Pang–Venkateswaran matrix hierarchy, saddle-point KKT
monotonicity, and convexity of the LCP solution set for column-sufficient matrices:

1. **Row-sufficient and sufficient matrices (`Matrix.IsRowSufficient`, `Matrix.IsSufficient`)**:
   definitions, `vecMul` characterization, transposition invariance, closure under injective
   principal submatrices, permutations, positive left/right diagonal scaling, and nonnegative
   diagonal additions.
2. **Matrix hierarchy and KKT matrices**: `P`-matrix sufficiency
   (`Matrix.IsPMatrix.isRowSufficient`, `Matrix.IsPMatrix.isSufficient`), positive-diagonal
   `P`-matrix perturbation `Matrix.IsColSufficient.add_pos_diagonal`, `P₀`-matrix inclusions
   (`Matrix.IsColSufficient.isP0Matrix`, `Matrix.IsRowSufficient.isP0Matrix`,
   `Matrix.IsSufficient.isP0Matrix`), monotone matrix inclusions
   (`Complementarity.IsMonotoneMatrix.isColSufficient`,
   `Complementarity.IsMonotoneMatrix.isRowSufficient`,
   `Complementarity.IsMonotoneMatrix.isSufficient`), and monotonicity/sufficiency of convex
   quadratic KKT block matrices `Matrix.fromBlocks Q Aᵀ (-A) 0` for `Q.PosSemidef`.
3. **Convexity of LCP solution sets and separating `Fin 2` witnesses**: convexity of
   `{x : ι → ℝ | IsLCPSolution M q x}` for column-sufficient matrices `M`, together with explicit
   `Fin 2` separating witnesses between monotone, `P`-, column-sufficient, row-sufficient, and
   `P₀`-matrices and a non-convex `P₀` LCP solution set witness.

## Main declarations

- `Matrix.IsRowSufficient`, `Matrix.isRowSufficient_def`, `Matrix.isRowSufficient_iff`,
  `Matrix.isRowSufficient_iff_vecMul`, `Matrix.IsSufficient`, `Matrix.isSufficient_def`,
  `Matrix.isSufficient_iff`, `Matrix.IsSufficient.colSufficient`,
  `Matrix.IsSufficient.rowSufficient`, `Matrix.IsSufficient.transpose`,
  `Matrix.isSufficient_transpose_iff`.
- Submatrix, scaling, and diagonal-shift closure: `Matrix.IsRowSufficient.submatrix_injective`,
  `Matrix.isRowSufficient_submatrix_equiv_iff`, `Matrix.IsSufficient.submatrix_injective`,
  `Matrix.IsSufficient.submatrix_equiv`, `Matrix.isSufficient_submatrix_equiv_iff`,
  `Matrix.IsRowSufficient.diagonal_mul`, `Matrix.IsRowSufficient.mul_diagonal`,
  `Matrix.IsSufficient.diagonal_mul`, `Matrix.IsSufficient.mul_diagonal`,
  `Matrix.IsColSufficient.add_diagonal`, `Matrix.IsRowSufficient.add_diagonal`,
  `Matrix.IsSufficient.add_diagonal`.
- Hierarchy and KKT: `Matrix.IsPMatrix.isRowSufficient`, `Matrix.IsPMatrix.isSufficient`,
  `Matrix.IsColSufficient.add_pos_diagonal`, `Matrix.IsColSufficient.isP0Matrix`,
  `Matrix.IsRowSufficient.isP0Matrix`, `Matrix.IsSufficient.isP0Matrix`,
  `Complementarity.IsMonotoneMatrix.isColSufficient`,
  `Complementarity.IsMonotoneMatrix.isRowSufficient`,
  `Complementarity.IsMonotoneMatrix.isSufficient`,
  `Complementarity.isMonotoneMatrix_fromBlocks_kkt`,
  `Complementarity.isSufficient_fromBlocks_kkt`.
- Convexity and witnesses: `Complementarity.isLCPSolution_convex_combo_of_isColSufficient`,
  `Complementarity.convex_lcpSolutionSet_of_isColSufficient`,
  `Complementarity.exists_isPMatrix_isSufficient_not_isMonotoneMatrix_fin_two`,
  `Complementarity.exists_isMonotoneMatrix_isSufficient_not_isPMatrix_fin_two`,
  `Complementarity.exists_isColSufficient_not_isRowSufficient_fin_two`,
  `Complementarity.exists_isP0Matrix_not_isColSufficient_fin_two`.
-/

@[expose] public section

open Matrix

namespace Matrix

/-! ### Row-sufficient and sufficient matrices -/

section SufficientDefs

variable {ι : Type*} [Fintype ι]

/-- A real square matrix `M : Matrix ι ι ℝ` is **row sufficient** if `Mᵀ` is column sufficient. -/
def IsRowSufficient (M : Matrix ι ι ℝ) : Prop :=
  Mᵀ.IsColSufficient

/-- Definitional expansion of `Matrix.IsRowSufficient`. -/
theorem isRowSufficient_def (M : Matrix ι ι ℝ) :
    M.IsRowSufficient ↔ Mᵀ.IsColSufficient :=
  Iff.rfl

/-- Logical equivalence unfolding `Matrix.IsRowSufficient`. -/
@[simp, grind =]
theorem isRowSufficient_iff {M : Matrix ι ι ℝ} :
    M.IsRowSufficient ↔ Mᵀ.IsColSufficient :=
  Iff.rfl

/-- Left-multiplication characterization of `Matrix.IsRowSufficient`. -/
theorem isRowSufficient_iff_vecMul {M : Matrix ι ι ℝ} :
    M.IsRowSufficient ↔
      ∀ x : ι → ℝ, (∀ i, x i * (x ᵥ* M) i ≤ 0) → ∀ i, x i * (x ᵥ* M) i = 0 := by
  simp only [isRowSufficient_def, isColSufficient_def, mulVec_transpose]

/-- A real square matrix `M : Matrix ι ι ℝ` is **sufficient** if it is both column sufficient and
row sufficient. -/
def IsSufficient (M : Matrix ι ι ℝ) : Prop :=
  M.IsColSufficient ∧ M.IsRowSufficient

/-- Definitional expansion of `Matrix.IsSufficient`. -/
theorem isSufficient_def (M : Matrix ι ι ℝ) :
    M.IsSufficient ↔ M.IsColSufficient ∧ M.IsRowSufficient :=
  Iff.rfl

/-- Logical equivalence unfolding `Matrix.IsSufficient`. -/
@[simp, grind =]
theorem isSufficient_iff {M : Matrix ι ι ℝ} :
    M.IsSufficient ↔ M.IsColSufficient ∧ M.IsRowSufficient :=
  Iff.rfl

/-- A sufficient matrix is column sufficient. -/
theorem IsSufficient.colSufficient {M : Matrix ι ι ℝ} (hM : M.IsSufficient) :
    M.IsColSufficient :=
  hM.1

/-- A sufficient matrix is row sufficient. -/
theorem IsSufficient.rowSufficient {M : Matrix ι ι ℝ} (hM : M.IsSufficient) :
    M.IsRowSufficient :=
  hM.2

/-- The transpose of a sufficient matrix is sufficient. -/
theorem IsSufficient.transpose {M : Matrix ι ι ℝ} (hM : M.IsSufficient) : Mᵀ.IsSufficient :=
  ⟨hM.2, by simpa [isRowSufficient_def] using hM.1⟩

/-- A square matrix is sufficient if and only if its transpose is sufficient. -/
@[grind =]
theorem isSufficient_transpose_iff {M : Matrix ι ι ℝ} : Mᵀ.IsSufficient ↔ M.IsSufficient :=
  ⟨fun h ↦ by simpa using h.transpose, IsSufficient.transpose⟩

end SufficientDefs

/-! ### Closure under principal submatrices, positive diagonal scaling, and diagonal shifts -/

section SufficientClosure

variable {ι κ : Type*} [Fintype ι]

/-- Any principal submatrix of a row-sufficient matrix along an injective index map is row
sufficient. -/
theorem IsRowSufficient.submatrix_injective [Fintype κ] {M : Matrix ι ι ℝ}
    (hM : M.IsRowSufficient) {e : κ → ι} (he : Function.Injective e) :
    (M.submatrix e e).IsRowSufficient := by
  rw [isRowSufficient_def, transpose_submatrix]
  exact IsColSufficient.submatrix_injective hM he

/-- Simultaneous permutation of rows and columns preserves and reflects
`Matrix.IsRowSufficient`. -/
@[grind =]
theorem isRowSufficient_submatrix_equiv_iff [Fintype κ] {M : Matrix ι ι ℝ} (e : κ ≃ ι) :
    (M.submatrix e e).IsRowSufficient ↔ M.IsRowSufficient :=
  ⟨fun h ↦ by simpa using h.submatrix_injective e.symm.injective,
    fun h ↦ h.submatrix_injective e.injective⟩

/-- Any principal submatrix of a sufficient matrix along an injective index map is sufficient. -/
theorem IsSufficient.submatrix_injective [Fintype κ] {M : Matrix ι ι ℝ} (hM : M.IsSufficient)
    {e : κ → ι} (he : Function.Injective e) : (M.submatrix e e).IsSufficient :=
  ⟨hM.1.submatrix_injective he, hM.2.submatrix_injective he⟩

/-- Simultaneous permutation of rows and columns preserves `Matrix.IsSufficient`. -/
theorem IsSufficient.submatrix_equiv [Fintype κ] {M : Matrix ι ι ℝ} (hM : M.IsSufficient)
    (e : κ ≃ ι) : (M.submatrix e e).IsSufficient :=
  hM.submatrix_injective e.injective

/-- Simultaneous permutation of rows and columns preserves and reflects `Matrix.IsSufficient`. -/
@[grind =]
theorem isSufficient_submatrix_equiv_iff [Fintype κ] {M : Matrix ι ι ℝ} (e : κ ≃ ι) :
    (M.submatrix e e).IsSufficient ↔ M.IsSufficient :=
  ⟨fun h ↦ by simpa using h.submatrix_equiv e.symm, fun h ↦ h.submatrix_equiv e⟩

/-- Left multiplication by a positive diagonal matrix preserves `Matrix.IsRowSufficient`. -/
theorem IsRowSufficient.diagonal_mul [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : M.IsRowSufficient) {d : ι → ℝ} (hd : ∀ i, 0 < d i) :
    (diagonal d * M).IsRowSufficient := by
  rw [isRowSufficient_def, transpose_mul, diagonal_transpose]
  have hiff := isColSufficient_diagonal_mul_diagonal_iff (M := Mᵀ) (p := fun _ ↦ 1) (q := d)
    fun i ↦ by simpa using hd i
  simpa using hiff.mpr hM

/-- Right multiplication by a positive diagonal matrix preserves `Matrix.IsRowSufficient`. -/
theorem IsRowSufficient.mul_diagonal [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : M.IsRowSufficient) {d : ι → ℝ} (hd : ∀ i, 0 < d i) :
    (M * diagonal d).IsRowSufficient := by
  rw [isRowSufficient_def, transpose_mul, diagonal_transpose]
  have hiff := isColSufficient_diagonal_mul_diagonal_iff (M := Mᵀ) (p := d) (q := fun _ ↦ 1)
    fun i ↦ by simpa using hd i
  simpa using hiff.mpr hM

/-- Left multiplication by a positive diagonal matrix preserves `Matrix.IsSufficient`. -/
theorem IsSufficient.diagonal_mul [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.IsSufficient)
    {d : ι → ℝ} (hd : ∀ i, 0 < d i) : (diagonal d * M).IsSufficient := by
  refine ⟨?_, hM.2.diagonal_mul hd⟩
  have hiff := isColSufficient_diagonal_mul_diagonal_iff (M := M) (p := d) (q := fun _ ↦ 1)
    fun i ↦ by simpa using hd i
  simpa using hiff.mpr hM.1

/-- Right multiplication by a positive diagonal matrix preserves `Matrix.IsSufficient`. -/
theorem IsSufficient.mul_diagonal [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.IsSufficient)
    {d : ι → ℝ} (hd : ∀ i, 0 < d i) : (M * diagonal d).IsSufficient := by
  refine ⟨?_, hM.2.mul_diagonal hd⟩
  have hiff := isColSufficient_diagonal_mul_diagonal_iff (M := M) (p := fun _ ↦ 1) (q := d)
    fun i ↦ by simpa using hd i
  simpa using hiff.mpr hM.1

/-- Adding a nonnegative diagonal matrix preserves `Matrix.IsColSufficient`. -/
theorem IsColSufficient.add_diagonal [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : M.IsColSufficient) {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (M + diagonal d).IsColSufficient := by
  intro x hx i
  have hsplit : ∀ j, x j * ((M + diagonal d) *ᵥ x) j =
      x j * (M *ᵥ x) j + d j * (x j * x j) := fun j ↦ by
    simp only [add_mulVec, mulVec_diagonal, Pi.add_apply]; ring
  have hle : ∀ j, x j * (M *ᵥ x) j ≤ 0 := fun j ↦ by
    have hj := hx j
    rw [hsplit j] at hj
    have hd_nn : 0 ≤ d j * (x j * x j) := mul_nonneg (hd j) (mul_self_nonneg (x j))
    linarith
  have hzero := hM x hle i
  have hi := hx i
  rw [hsplit i, hzero, zero_add] at hi
  have hd_nn : 0 ≤ d i * (x i * x i) := mul_nonneg (hd i) (mul_self_nonneg (x i))
  rw [hsplit i, hzero, zero_add]
  exact le_antisymm hi hd_nn

/-- Adding a nonnegative diagonal matrix preserves `Matrix.IsRowSufficient`. -/
theorem IsRowSufficient.add_diagonal [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : M.IsRowSufficient) {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (M + diagonal d).IsRowSufficient := by
  rw [isRowSufficient_def, transpose_add, diagonal_transpose]
  exact IsColSufficient.add_diagonal hM hd

/-- Adding a nonnegative diagonal matrix preserves `Matrix.IsSufficient`. -/
theorem IsSufficient.add_diagonal [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.IsSufficient)
    {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) : (M + diagonal d).IsSufficient :=
  ⟨hM.1.add_diagonal hd, hM.2.add_diagonal hd⟩

end SufficientClosure

/-! ### Hierarchy connecting P-matrices, sufficient matrices, and P₀-matrices -/

section SufficientHierarchy

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every real P-matrix is row sufficient. -/
theorem IsPMatrix.isRowSufficient {M : Matrix ι ι ℝ} (hM : M.IsPMatrix) : M.IsRowSufficient :=
  hM.transpose.isColSufficient

/-- Every real P-matrix is sufficient. -/
theorem IsPMatrix.isSufficient {M : Matrix ι ι ℝ} (hM : M.IsPMatrix) : M.IsSufficient :=
  ⟨hM.isColSufficient, hM.isRowSufficient⟩

/-- Perturbing a column-sufficient matrix by any strictly positive diagonal matrix yields a
P-matrix. -/
theorem IsColSufficient.add_pos_diagonal {M : Matrix ι ι ℝ} (hM : M.IsColSufficient)
    {d : ι → ℝ} (hd : ∀ i, 0 < d i) : (M + diagonal d).IsPMatrix := by
  refine isPMatrix_of_forall_exists_mul_mulVec_pos fun x hx ↦ ?_
  by_contra hno
  push Not at hno
  have hsplit : ∀ i, x i * ((M + diagonal d) *ᵥ x) i =
      x i * (M *ᵥ x) i + d i * (x i * x i) := fun i ↦ by
    simp only [add_mulVec, mulVec_diagonal, Pi.add_apply]; ring
  have hle : ∀ i, x i * (M *ᵥ x) i ≤ 0 := fun i ↦ by
    have hi := hno i
    rw [hsplit i] at hi
    linarith [mul_nonneg (hd i).le (mul_self_nonneg (x i))]
  have hzero := hM x hle
  refine hx (funext fun i ↦ ?_)
  have hi := hno i
  rw [hsplit i, hzero i, zero_add] at hi
  have hsq : x i * x i ≤ 0 := nonpos_of_mul_nonpos_right hi (hd i)
  exact mul_self_eq_zero.mp (le_antisymm hsq (mul_self_nonneg (x i)))

/-- Every column-sufficient matrix is a `P₀`-matrix (by positive-diagonal P-matrix
approximation). -/
theorem IsColSufficient.isP0Matrix {M : Matrix ι ι ℝ} (hM : M.IsColSufficient) :
    M.IsP0Matrix := by
  rw [isP0Matrix_iff_forall_add_smul_one_isPMatrix]
  intro ε hε
  have hdiag : ε • (1 : Matrix ι ι ℝ) = diagonal (fun _ : ι ↦ ε) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hdiag]
  exact hM.add_pos_diagonal fun _ ↦ hε

/-- Every row-sufficient matrix is a `P₀`-matrix. -/
theorem IsRowSufficient.isP0Matrix {M : Matrix ι ι ℝ} (hM : M.IsRowSufficient) : M.IsP0Matrix :=
  isP0Matrix_transpose_iff.mp (IsColSufficient.isP0Matrix hM)

/-- Every sufficient matrix is a `P₀`-matrix. -/
theorem IsSufficient.isP0Matrix {M : Matrix ι ι ℝ} (hM : M.IsSufficient) : M.IsP0Matrix :=
  hM.1.isP0Matrix

end SufficientHierarchy

end Matrix

/-! ### Monotone matrices, KKT matrices, convex LCP solution sets, and `Fin 2` witnesses -/

namespace Complementarity

section MonotoneAndKKT

/-- Every monotone (positive semidefinite) matrix is column sufficient. -/
theorem IsMonotoneMatrix.isColSufficient {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : IsMonotoneMatrix M) : M.IsColSufficient := by
  intro x hx i
  have hneg : ∀ j : ι, 0 ≤ -(x j * (M *ᵥ x) j) := fun j ↦ neg_nonneg.mpr (hx j)
  have hsum : ∑ j : ι, -(x j * (M *ᵥ x) j) = 0 := by
    have hdot : 0 ≤ x ⬝ᵥ (M *ᵥ x) := hM x
    rw [Finset.sum_neg_distrib, neg_eq_zero]
    exact le_antisymm (Finset.sum_nonpos fun j _ ↦ hx j) hdot
  exact neg_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hneg j).mp hsum i
    (Finset.mem_univ i))

/-- Every monotone (positive semidefinite) matrix is row sufficient. -/
theorem IsMonotoneMatrix.isRowSufficient {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : IsMonotoneMatrix M) : M.IsRowSufficient :=
  hM.transpose.isColSufficient

/-- Every monotone (positive semidefinite) matrix is sufficient. -/
theorem IsMonotoneMatrix.isSufficient {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : IsMonotoneMatrix M) : M.IsSufficient :=
  ⟨hM.isColSufficient, hM.isRowSufficient⟩

/-- For any positive semidefinite quadratic cost matrix `Q` and constraint matrix `A`, the convex
quadratic-programming KKT block matrix `Matrix.fromBlocks Q Aᵀ (-A) 0` is monotone. -/
theorem isMonotoneMatrix_fromBlocks_kkt {n m : Type*} [Fintype n] [Fintype m]
    {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) (A : Matrix m n ℝ) :
    IsMonotoneMatrix (Matrix.fromBlocks Q Aᵀ (-A) 0) := by
  intro z
  let x : n → ℝ := z ∘ Sum.inl
  let y : m → ℝ := z ∘ Sum.inr
  have hmv : Matrix.fromBlocks Q Aᵀ (-A) 0 *ᵥ z =
      Sum.elim (Q *ᵥ x + Aᵀ *ᵥ y) (-(A *ᵥ x)) := by
    ext (i | j)
    · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Pi.add_apply]
      rfl
    · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inr,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.neg_apply,
        Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, neg_mul,
        Finset.sum_neg_distrib, Pi.neg_apply]
      rfl
  have hcross : x ⬝ᵥ (Aᵀ *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := by
    rw [Matrix.mulVec_transpose, dotProduct_comm, Matrix.dotProduct_mulVec]
  have hquad : z ⬝ᵥ (Matrix.fromBlocks Q Aᵀ (-A) 0 *ᵥ z) = x ⬝ᵥ (Q *ᵥ x) := by
    rw [hmv, dotProduct, Fintype.sum_sum_type]
    change x ⬝ᵥ (Q *ᵥ x + Aᵀ *ᵥ y) + y ⬝ᵥ (-(A *ᵥ x)) = x ⬝ᵥ (Q *ᵥ x)
    rw [dotProduct_add, dotProduct_neg, hcross]
    ring
  rw [hquad]
  simpa using hQ.dotProduct_mulVec_nonneg x

/-- For any positive semidefinite matrix `Q`, the KKT block matrix
`Matrix.fromBlocks Q Aᵀ (-A) 0` is sufficient. -/
theorem isSufficient_fromBlocks_kkt {n m : Type*} [Fintype n] [Fintype m]
    {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) (A : Matrix m n ℝ) :
    (Matrix.fromBlocks Q Aᵀ (-A) 0).IsSufficient :=
  (isMonotoneMatrix_fromBlocks_kkt hQ A).isSufficient

end MonotoneAndKKT

/-! ### Convexity of the LCP solution set for column-sufficient matrices -/

section Convexity

/-- If `M` is column sufficient, any convex combination of two solutions of `LCP(M, q)` is
again a solution of `LCP(M, q)`. -/
theorem isLCPSolution_convex_combo_of_isColSufficient {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : M.IsColSufficient) {q x y : ι → ℝ}
    (hx : IsLCPSolution M q x) (hy : IsLCPSolution M q y) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsLCPSolution M q (a • x + b • y) := by
  have hdiff_le : ∀ i, (x i - y i) * (M *ᵥ (x - y)) i ≤ 0 := fun i ↦ by
    have hMv : (M *ᵥ (x - y)) i = (M *ᵥ x + q) i - (M *ᵥ y + q) i := by
      rw [Matrix.mulVec_sub]; simp only [Pi.sub_apply, Pi.add_apply]; ring
    rw [hMv]
    have hprod : (x i - y i) * ((M *ᵥ x + q) i - (M *ᵥ y + q) i) =
        -(x i * (M *ᵥ y + q) i + y i * (M *ᵥ x + q) i) := by
      have h1 := hx.mul_eq_zero i
      have h2 := hy.mul_eq_zero i
      simp only [Pi.add_apply] at h1 h2 ⊢
      linear_combination h1 + h2
    rw [hprod, neg_nonpos]
    exact add_nonneg (mul_nonneg (hx.nonneg i) (hy.map_nonneg i))
      (mul_nonneg (hy.nonneg i) (hx.map_nonneg i))
  have hcross_zero : ∀ i, x i * (M *ᵥ y + q) i + y i * (M *ᵥ x + q) i = 0 := fun i ↦ by
    have h0 := hM (x - y) hdiff_le i
    have hMv : (M *ᵥ (x - y)) i = (M *ᵥ x + q) i - (M *ᵥ y + q) i := by
      rw [Matrix.mulVec_sub]; simp only [Pi.sub_apply, Pi.add_apply]; ring
    rw [Pi.sub_apply, hMv] at h0
    have h1 := hx.mul_eq_zero i
    have h2 := hy.mul_eq_zero i
    simp only [Pi.add_apply] at h0 h1 h2 ⊢
    linear_combination h1 + h2 - h0
  have hMz : ∀ i, (M *ᵥ (a • x + b • y) + q) i =
      a * (M *ᵥ x + q) i + b * (M *ᵥ y + q) i := fun i ↦ by
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -q i * hab
  refine isLCPSolution_iff.mpr ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · exact add_nonneg (mul_nonneg ha (hx.nonneg i)) (mul_nonneg hb (hy.nonneg i))
  · rw [hMz i]
    exact add_nonneg (mul_nonneg ha (hx.map_nonneg i)) (mul_nonneg hb (hy.map_nonneg i))
  · rw [hMz i]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := hx.mul_eq_zero i
    have h2 := hy.mul_eq_zero i
    have hc := hcross_zero i
    simp only [Pi.add_apply] at h1 h2 hc
    linear_combination a ^ 2 * h1 + b ^ 2 * h2 + a * b * hc

/-- For any column-sufficient matrix `M` and vector `q`, the LCP solution set
`{x : ι → ℝ | IsLCPSolution M q x}` is convex. -/
theorem convex_lcpSolutionSet_of_isColSufficient {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : M.IsColSufficient) (q : ι → ℝ) :
    Convex ℝ {x : ι → ℝ | IsLCPSolution M q x} :=
  fun _ hx _ hy _ _ ha hb hab ↦
    isLCPSolution_convex_combo_of_isColSufficient hM hx hy ha hb hab

end Convexity

/-! ### Concrete `Fin 2` separating witnesses -/

section Witnesses

private lemma fin_two_nonempty_subsets (s : Finset (Fin 2)) (hs : s.Nonempty) :
    s = {0} ∨ s = {1} ∨ s = Finset.univ := by
  by_cases h0 : (0 : Fin 2) ∈ s <;> by_cases h1 : (1 : Fin 2) ∈ s
  · right; right; ext i; fin_cases i <;> simp [h0, h1]
  · left; ext i; fin_cases i <;> simp [h0, h1]
  · right; left; ext i; fin_cases i <;> simp [h0, h1]
  · exfalso; obtain ⟨i, hi⟩ := hs; fin_cases i <;> contradiction

/-- Witness 1: `![![1, 4], ![0, 1]]` is a P-matrix (hence sufficient), yet not monotone. -/
theorem exists_isPMatrix_isSufficient_not_isMonotoneMatrix_fin_two :
    ∃ M : Matrix (Fin 2) (Fin 2) ℝ,
      M.IsPMatrix ∧ M.IsSufficient ∧ ¬ IsMonotoneMatrix M := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 4], ![0, 1]]
  have hP : M.IsPMatrix := by
    intro s hs
    rcases fin_two_nonempty_subsets s hs with rfl | rfl | rfl
    · simp [M]
    · simp [M]
    · rw [Matrix.principalMinor_univ, Matrix.det_fin_two]
      norm_num [M]
  refine ⟨M, hP, hP.isSufficient, fun hmon ↦ ?_⟩
  have hle := hmon ![1, -1]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, M, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hle
  norm_num at hle

/-- Witness 2: `![![0, 1], ![-1, 0]]` is monotone (hence sufficient), yet not a P-matrix. -/
theorem exists_isMonotoneMatrix_isSufficient_not_isPMatrix_fin_two :
    ∃ M : Matrix (Fin 2) (Fin 2) ℝ,
      IsMonotoneMatrix M ∧ M.IsSufficient ∧ ¬ M.IsPMatrix := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![-1, 0]]
  have hmon : IsMonotoneMatrix M := fun x ↦ by
    rw [show x ⬝ᵥ (M *ᵥ x) = 0 by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, M, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring]
  refine ⟨M, hmon, hmon.isSufficient, fun hP ↦ ?_⟩
  have h0 := hP.diag_pos 0
  norm_num [M] at h0

/-- Witness 3: `![![1, 0], ![1, 0]]` is column sufficient, yet neither row sufficient nor
sufficient. -/
theorem exists_isColSufficient_not_isRowSufficient_fin_two :
    ∃ M : Matrix (Fin 2) (Fin 2) ℝ,
      M.IsColSufficient ∧ ¬ M.IsRowSufficient ∧ ¬ M.IsSufficient := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![1, 0]]
  have hcol : M.IsColSufficient := by
    intro x hx i
    have h0 := hx 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, M, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      zero_mul, add_zero, one_mul] at h0
    have hx0 : x 0 = 0 := mul_self_eq_zero.mp (le_antisymm h0 (mul_self_nonneg (x 0)))
    fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hx0]
  have hnotrow : ¬ M.IsRowSufficient := by
    rw [Matrix.isRowSufficient_iff, Matrix.isColSufficient_iff]
    intro h
    have h0 := h ![1, -2] (fun i ↦ by
      fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]) 0
    simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
    norm_num at h0
  exact ⟨M, hcol, hnotrow, fun hsuf ↦ hnotrow hsuf.rowSufficient⟩

/-- Witness 4: `![![0, 0], ![1, 0]]` is a `P₀`-matrix that fails both column and row sufficiency
and has a non-convex LCP solution set for `q = 0`. -/
theorem exists_isP0Matrix_not_isColSufficient_fin_two :
    ∃ M : Matrix (Fin 2) (Fin 2) ℝ,
      M.IsP0Matrix ∧ ¬ M.IsColSufficient ∧ ¬ M.IsRowSufficient ∧
        ¬ Convex ℝ {x : Fin 2 → ℝ | IsLCPSolution M 0 x} := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 0], ![1, 0]]
  have hP0 : M.IsP0Matrix := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    · rcases fin_two_nonempty_subsets s hs with rfl | rfl | rfl
      · simp [M]
      · simp [M]
      · rw [Matrix.principalMinor_univ, Matrix.det_fin_two]
        norm_num [M]
  have hnotcol : ¬ M.IsColSufficient := fun hcol ↦ by
    have h1 := hcol ![-1, 1] (fun i ↦ by
      fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]) 1
    simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue] at h1
    norm_num at h1
  have hnotrow : ¬ M.IsRowSufficient := by
    rw [Matrix.isRowSufficient_iff, Matrix.isColSufficient_iff]
    intro h
    have h0 := h ![1, -1] (fun i ↦ by
      fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]) 0
    simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.isValue] at h0
    norm_num at h0
  have hnotconv : ¬ Convex ℝ {x : Fin 2 → ℝ | IsLCPSolution M 0 x} := by
    intro hconv
    have h1 : IsLCPSolution M 0 ![1, 0] := isLCPSolution_iff.mpr
      ⟨fun i ↦ by fin_cases i <;> norm_num,
       fun i ↦ by fin_cases i <;> simp [M],
       fun i ↦ by fin_cases i <;> simp [M]⟩
    have h2 : IsLCPSolution M 0 ![0, 1] := isLCPSolution_iff.mpr
      ⟨fun i ↦ by fin_cases i <;> norm_num,
       fun i ↦ by fin_cases i <;> simp [M],
       fun i ↦ by fin_cases i <;> simp [M]⟩
    have hmid := hconv h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have hcomp := ((isLCPSolution_iff.mp hmid).2.2 1)
    simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply, add_zero, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue] at hcomp
    norm_num at hcomp
  exact ⟨M, hP0, hnotcol, hnotrow, hnotconv⟩

end Witnesses

end Complementarity
