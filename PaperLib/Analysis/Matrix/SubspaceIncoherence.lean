module

public import PaperLib.Analysis.Matrix.SparsityNorm
public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
public import Mathlib.Analysis.CStarAlgebra.Matrix

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Row-Wise Submultiplicativity, Entrywise Bilinear Bounds, and Subspace Incoherence

For finite real matrices $A \in \mathbb{R}^{m \times n}$, $B \in \mathbb{R}^{n \times p}$, and
orthonormal-column frames $U \in \mathbb{R}^{m \times r}$ (`U.IsOrthonormalCols`), this module
develops the $(2, \infty)$-to-spectral norm calculus (`Matrix.Norms.L2Operator`) and the
orthogonal-invariant theory of subspace incoherence:

1. **Row-wise and $(2, \infty)$ submultiplicativity**:
   `Matrix.rowL2Norm_mul_le_mul_l2_opNorm` ($\|(AB)_{i,\cdot}\|_2 \le \|A_{i,\cdot}\|_2 \|B\|_2$)
   and `Matrix.maxRowEuclideanNorm_mul_le_mul_l2_opNorm`
   ($\|AB\|_{2,\infty} \le \|A\|_{2,\infty} \|B\|_2$), together with right-orthogonal invariance
   `Matrix.maxRowEuclideanNorm_mul_orthogonal`.
2. **Entrywise Cauchy–Schwarz and factored bilinear bounds**:
   `Matrix.abs_mul_transpose_apply_le_rowL2Norm_mul`
   ($|(AB^\top)_{ij}| \le \|A_{i,\cdot}\|_2 \|B_{j,\cdot}\|_2$),
   `Matrix.abs_mul_transpose_apply_le_maxRowEuclideanNorm_mul`
   ($|(AB^\top)_{ij}| \le \|A\|_{2,\infty} \|B\|_{2,\infty}$), and
   `Matrix.abs_mul_mul_transpose_apply_le_l2_opNorm_mul`
   ($|(U D V^\top)_{ij}| \le \|D\|_2 \|U_{i,\cdot}\|_2 \|V_{j,\cdot}\|_2$).
3. **Orthonormal-column leverage identities and subspace incoherence**:
   for $U^{\mathsf{T}} U = I_r$, operator contraction `Matrix.IsOrthonormalCols.l2_opNorm_le_one`,
   the leverage identity `Matrix.IsOrthonormalCols.rowL2Norm_sq_eq_mul_transpose_diag`
   ($\|U_{i,\cdot}\|_2^2 = (U U^{\mathsf{T}})_{ii}$), total leverage conservation
   `Matrix.IsOrthonormalCols.sum_rowL2Norm_sq` ($\sum_i \|U_{i,\cdot}\|_2^2 = |r|$), the
   incoherence parameter `Matrix.subspaceIncoherence`
   ($\mu(U) = \frac{|m|}{|r|} \|U\|_{2,\infty}^2$), orthogonal right-invariance
   `Matrix.subspaceIncoherence_mul_orthogonal`, the sharp sandwich $1 \le \mu(U) \le |m| / |r|$
   (with the lower bound requiring `Nonempty r`), and extremal attainment at both endpoints
   (`coordBasisMatrix` for $1 \le r \le n$ and `constUnitColMatrix` for $r = 1$, $n > 0$).

## Main declarations

* `Matrix.rowL2Norm_mul_le_mul_l2_opNorm`,
  `Matrix.maxRowEuclideanNorm_mul_le_mul_l2_opNorm`,
  `Matrix.maxRowEuclideanNorm_mul_orthogonal`.
* `Matrix.abs_mul_transpose_apply_le_rowL2Norm_mul`,
  `Matrix.abs_mul_transpose_apply_le_maxRowEuclideanNorm_mul`,
  `Matrix.abs_mul_mul_transpose_apply_le_l2_opNorm_mul`.
* `Matrix.IsOrthonormalCols.l2_opNorm_le_one`,
  `Matrix.rowL2Norm_sq_eq_mul_transpose_diag`,
  `Matrix.IsOrthonormalCols.rowL2Norm_sq_eq_mul_transpose_diag`,
  `Matrix.IsOrthonormalCols.sum_rowL2Norm_sq`,
  `Matrix.IsOrthonormalCols.rowL2Norm_le_one`.
* `Matrix.subspaceIncoherence`, `Matrix.subspaceIncoherence_mul_orthogonal`,
  `Matrix.IsOrthonormalCols.one_le_subspaceIncoherence`,
  `Matrix.IsOrthonormalCols.subspaceIncoherence_le_div`,
  `Matrix.IsOrthonormalCols.subspaceIncoherence_mem_Icc`,
  `Matrix.coordBasisMatrix`, `Matrix.subspaceIncoherence_coordBasisMatrix`,
  `Matrix.constUnitColMatrix`, `Matrix.subspaceIncoherence_constUnitColMatrix`.
-/

public section

noncomputable section

open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace Matrix

/-! ### 1. Row-Wise and `(2, ∞)` Submultiplicativity and Entrywise Bilinear Bounds -/

section Submultiplicativity

private lemma abs_dotProduct_le_norm_toLp_two {κ : Type*} [Fintype κ] (u v : κ → ℝ) :
    |u ⬝ᵥ v| ≤ ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := by
  simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm] using
    abs_real_inner_le_norm (WithLp.toLp 2 u) (WithLp.toLp 2 v)

/-- For every row index `i`, the Euclidean norm of row `i` of `A * B` is bounded by
`A.rowL2Norm i * ‖B‖` under the Euclidean spectral operator norm. -/
theorem rowL2Norm_mul_le_mul_l2_opNorm {m n p : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    (A : Matrix m n ℝ) (B : Matrix n p ℝ) (i : m) :
    (A * B).rowL2Norm i ≤ A.rowL2Norm i * ‖B‖ := by
  classical
  have hrow : (A * B) i = Bᵀ *ᵥ A i := by
    ext k
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  rw [rowL2Norm_eq_norm_toLp, rowL2Norm_eq_norm_toLp, hrow]
  let T := (toEuclideanLin (𝕜 := ℝ) (m := p) (n := n)).trans LinearMap.toContinuousLinearMap Bᵀ
  have hlin : WithLp.toLp 2 (Bᵀ *ᵥ A i) = T (WithLp.toLp 2 (A i)) := rfl
  have hT : ‖T‖ = ‖Bᵀ‖ := (Matrix.l2_opNorm_def Bᵀ).symm
  have hBh : Bᴴ = Bᵀ := by ext r c; simp
  have hBt : ‖Bᵀ‖ = ‖B‖ := by rw [← hBh, Matrix.l2_opNorm_conjTranspose]
  rw [hlin]
  calc
    ‖T (WithLp.toLp 2 (A i))‖ ≤ ‖T‖ * ‖WithLp.toLp 2 (A i)‖ := T.le_opNorm _
    _ = ‖Bᵀ‖ * ‖WithLp.toLp 2 (A i)‖ := by rw [hT]
    _ = ‖WithLp.toLp 2 (A i)‖ * ‖B‖ := by rw [hBt, mul_comm]

/-- Submultiplicativity of the $(2, \infty)$ norm against the Euclidean spectral operator norm:
$\|A B\|_{2,\infty} \le \|A\|_{2,\infty} \|B\|_2$. -/
theorem maxRowEuclideanNorm_mul_le_mul_l2_opNorm {m n p : Type*} [Fintype m] [Fintype n]
    [Fintype p] [DecidableEq p] (A : Matrix m n ℝ) (B : Matrix n p ℝ) :
    (A * B).maxRowEuclideanNorm ≤ A.maxRowEuclideanNorm * ‖B‖ := by
  rw [maxRowEuclideanNorm_le_iff_rowL2Norm _
    (mul_nonneg (maxRowEuclideanNorm_nonneg A) (norm_nonneg B))]
  intro i
  exact (rowL2Norm_mul_le_mul_l2_opNorm A B i).trans
    (mul_le_mul_of_nonneg_right (A.rowL2Norm_le_maxRowEuclideanNorm i) (norm_nonneg B))

/-- Right multiplication by an orthogonal matrix preserves `Matrix.maxRowEuclideanNorm`. -/
@[simp] theorem maxRowEuclideanNorm_mul_orthogonal {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {Q : Matrix n n ℝ} (hQ : Q ∈ Matrix.orthogonalGroup n ℝ) (A : Matrix m n ℝ) :
    (A * Q).maxRowEuclideanNorm = A.maxRowEuclideanNorm := by
  refine le_antisymm ?_ ?_
  · rw [maxRowEuclideanNorm_le_iff_rowL2Norm _ (maxRowEuclideanNorm_nonneg A)]
    intro i
    rw [rowL2Norm_mul_orthogonal hQ]
    exact A.rowL2Norm_le_maxRowEuclideanNorm i
  · rw [maxRowEuclideanNorm_le_iff_rowL2Norm _ (maxRowEuclideanNorm_nonneg (A * Q))]
    intro i
    rw [← rowL2Norm_mul_orthogonal hQ A i]
    exact (A * Q).rowL2Norm_le_maxRowEuclideanNorm i

/-- Entrywise Cauchy–Schwarz bound
$|(A B^{\mathsf{T}})_{ij}| \le \|A_{i,\cdot}\|_2 \|B_{j,\cdot}\|_2$. -/
theorem abs_mul_transpose_apply_le_rowL2Norm_mul {m n p : Type*} [Fintype n]
    (A : Matrix m n ℝ) (B : Matrix p n ℝ) (i : m) (j : p) :
    |(A * Bᵀ) i j| ≤ A.rowL2Norm i * B.rowL2Norm j := by
  rw [rowL2Norm_eq_norm_toLp, rowL2Norm_eq_norm_toLp]
  have hentry : (A * Bᵀ) i j = A i ⬝ᵥ B j := by
    simp [Matrix.mul_apply, dotProduct]
  rw [hentry]
  exact abs_dotProduct_le_norm_toLp_two (A i) (B j)

/-- Uniform entrywise bound $|(A B^{\mathsf{T}})_{ij}| \le \|A\|_{2,\infty} \|B\|_{2,\infty}$. -/
theorem abs_mul_transpose_apply_le_maxRowEuclideanNorm_mul {m n p : Type*}
    [Fintype m] [Fintype n] [Fintype p] (A : Matrix m n ℝ) (B : Matrix p n ℝ) (i : m) (j : p) :
    |(A * Bᵀ) i j| ≤ A.maxRowEuclideanNorm * B.maxRowEuclideanNorm :=
  (abs_mul_transpose_apply_le_rowL2Norm_mul A B i j).trans
    (mul_le_mul (A.rowL2Norm_le_maxRowEuclideanNorm i) (B.rowL2Norm_le_maxRowEuclideanNorm j)
      (B.rowL2Norm_nonneg j) (maxRowEuclideanNorm_nonneg A))

/-- Entrywise factored spectral bound
$|(U D V^{\mathsf{T}})_{ij}| \le \|D\|_2 \|U_{i,\cdot}\|_2 \|V_{j,\cdot}\|_2$. -/
theorem abs_mul_mul_transpose_apply_le_l2_opNorm_mul {m n p q : Type*} [Fintype n] [Fintype q]
    [DecidableEq q] (U : Matrix m n ℝ) (D : Matrix n q ℝ) (V : Matrix p q ℝ) (i : m) (j : p) :
    |(U * D * Vᵀ) i j| ≤ ‖D‖ * U.rowL2Norm i * V.rowL2Norm j := by
  calc
    |(U * D * Vᵀ) i j| ≤ (U * D).rowL2Norm i * V.rowL2Norm j :=
      abs_mul_transpose_apply_le_rowL2Norm_mul (U * D) V i j
    _ ≤ (U.rowL2Norm i * ‖D‖) * V.rowL2Norm j :=
      mul_le_mul_of_nonneg_right (rowL2Norm_mul_le_mul_l2_opNorm U D i) (V.rowL2Norm_nonneg j)
    _ = ‖D‖ * U.rowL2Norm i * V.rowL2Norm j := by ring

end Submultiplicativity

/-! ### 2. Subspace Incoherence and Orthonormal Leverage Identities -/

section SubspaceIncoherence

/-- The subspace incoherence parameter
$\mu(U) = \frac{|m|}{|r|} \|U\|_{2,\infty}^2$ of a matrix `U : Matrix m r ℝ`, equal to `0` when
either index type is empty. -/
def subspaceIncoherence {m r : Type*} [Fintype m] [Fintype r] (U : Matrix m r ℝ) : ℝ :=
  ((Fintype.card m : ℝ) / (Fintype.card r : ℝ)) * U.maxRowEuclideanNorm ^ 2

/-- Definitional expansion of `Matrix.subspaceIncoherence`. -/
theorem subspaceIncoherence_def {m r : Type*} [Fintype m] [Fintype r] (U : Matrix m r ℝ) :
    U.subspaceIncoherence =
      ((Fintype.card m : ℝ) / (Fintype.card r : ℝ)) * U.maxRowEuclideanNorm ^ 2 := by
  rfl

/-- Subspace incoherence is always nonnegative. -/
theorem subspaceIncoherence_nonneg {m r : Type*} [Fintype m] [Fintype r] (U : Matrix m r ℝ) :
    0 ≤ U.subspaceIncoherence := by
  rw [subspaceIncoherence_def]
  positivity

/-- Subspace incoherence is invariant under right multiplication by an orthogonal matrix, so it
depends only on the column space $\mathrm{range}(U)$. -/
@[simp] theorem subspaceIncoherence_mul_orthogonal {m r : Type*} [Fintype m] [Fintype r]
    [DecidableEq r] {Q : Matrix r r ℝ} (hQ : Q ∈ Matrix.orthogonalGroup r ℝ) (U : Matrix m r ℝ) :
    (U * Q).subspaceIncoherence = U.subspaceIncoherence := by
  simp [subspaceIncoherence_def, maxRowEuclideanNorm_mul_orthogonal hQ]

/-- Expresses `U.maxRowEuclideanNorm` in terms of `U.subspaceIncoherence` when both index sets are
nonempty. -/
theorem maxRowEuclideanNorm_eq_sqrt_subspaceIncoherence {m r : Type*} [Fintype m] [Fintype r]
    [Nonempty m] [Nonempty r] (U : Matrix m r ℝ) :
    U.maxRowEuclideanNorm =
      Real.sqrt (U.subspaceIncoherence * (Fintype.card r : ℝ) / (Fintype.card m : ℝ)) := by
  have hm : (0 : ℝ) < Fintype.card m := Nat.cast_pos.mpr Fintype.card_pos
  have hr : (0 : ℝ) < Fintype.card r := Nat.cast_pos.mpr Fintype.card_pos
  have hident :
      U.subspaceIncoherence * (Fintype.card r : ℝ) / (Fintype.card m : ℝ) =
        U.maxRowEuclideanNorm ^ 2 := by
    rw [subspaceIncoherence_def]
    field_simp [hm.ne', hr.ne']
  rw [hident, Real.sqrt_sq (maxRowEuclideanNorm_nonneg U)]

/-- Any real matrix `U : Matrix m r ℝ` with orthonormal columns has Euclidean spectral operator
norm at most `1`. -/
theorem IsOrthonormalCols.l2_opNorm_le_one {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    {U : Matrix m r ℝ} (hU : U.IsOrthonormalCols) : ‖U‖ ≤ 1 := by
  have hUtU : Uᵀ * U = 1 := isOrthonormalCols_iff.mp hU
  have hUh : Uᴴ = Uᵀ := by ext i k; simp
  have hsq : ‖U‖ * ‖U‖ ≤ 1 := by
    calc
      ‖U‖ * ‖U‖ = ‖Uᴴ * U‖ := (Matrix.l2_opNorm_conjTranspose_mul_self U).symm
      _ = ‖Uᵀ * U‖ := by rw [hUh]
      _ = ‖(1 : Matrix r r ℝ)‖ := by rw [hUtU]
      _ ≤ 1 := Matrix.l2_opNorm_one_le
  nlinarith [norm_nonneg U]

/-- For any matrix `U`, the squared Euclidean row norm of row `i` equals the `i`-th diagonal entry
of `U * Uᵀ`. -/
theorem rowL2Norm_sq_eq_mul_transpose_diag {m r : Type*} [Fintype r] (U : Matrix m r ℝ) (i : m) :
    U.rowL2Norm i ^ 2 = (U * Uᵀ) i i := by
  rw [rowL2Norm_sq, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [sq]

/-- For a matrix `U` with orthonormal columns (`Uᵀ * U = 1`), the squared Euclidean row norm of
row `i` equals the `i`-th diagonal leverage score `(U * Uᵀ) i i`. -/
theorem IsOrthonormalCols.rowL2Norm_sq_eq_mul_transpose_diag {m r : Type*} [Fintype m] [Fintype r]
    [DecidableEq r] {U : Matrix m r ℝ} (_hU : U.IsOrthonormalCols) (i : m) :
    U.rowL2Norm i ^ 2 = (U * Uᵀ) i i :=
  Matrix.rowL2Norm_sq_eq_mul_transpose_diag U i

/-- For a matrix `U : Matrix m r ℝ` with orthonormal columns, the sum of squared Euclidean row
norms equals the column dimension `|r|`. -/
theorem IsOrthonormalCols.sum_rowL2Norm_sq {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    {U : Matrix m r ℝ} (hU : U.IsOrthonormalCols) :
    ∑ i : m, U.rowL2Norm i ^ 2 = (Fintype.card r : ℝ) := by
  have hUtU : Uᵀ * U = 1 := isOrthonormalCols_iff.mp hU
  calc
    ∑ i : m, U.rowL2Norm i ^ 2 = ∑ i : m, ∑ k : r, U i k ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ U.rowL2Norm_sq i
    _ = ∑ k : r, ∑ i : m, U i k ^ 2 := Finset.sum_comm
    _ = ∑ k : r, (Uᵀ * U) k k :=
      Finset.sum_congr rfl fun k _ ↦ by simp [Matrix.mul_apply, sq]
    _ = ∑ _k : r, (1 : ℝ) := by simp [hUtU]
    _ = (Fintype.card r : ℝ) := by simp

/-- Every row of an orthonormal-column matrix has Euclidean norm at most `1`. -/
theorem IsOrthonormalCols.rowL2Norm_le_one {m r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    {U : Matrix m r ℝ} (hU : U.IsOrthonormalCols) (i : m) :
    U.rowL2Norm i ≤ 1 := by
  calc
    U.rowL2Norm i ≤ U.maxRowEuclideanNorm := U.rowL2Norm_le_maxRowEuclideanNorm i
    _ ≤ ‖U‖ := U.maxRowEuclideanNorm_le_l2_opNorm
    _ ≤ 1 := hU.l2_opNorm_le_one

/-- Lower bound $\mu(U) \ge 1$ for every matrix `U : Matrix m r ℝ` with orthonormal columns on a
nonempty column index set `r`. -/
theorem IsOrthonormalCols.one_le_subspaceIncoherence {m r : Type*} [Fintype m] [Fintype r]
    [DecidableEq r] [Nonempty r] {U : Matrix m r ℝ} (hU : U.IsOrthonormalCols) :
    1 ≤ U.subspaceIncoherence := by
  have hr_pos : (0 : ℝ) < Fintype.card r := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : (Fintype.card r : ℝ) ≤ (Fintype.card m : ℝ) * U.maxRowEuclideanNorm ^ 2 := by
    rw [← hU.sum_rowL2Norm_sq]
    calc
      ∑ i : m, U.rowL2Norm i ^ 2 ≤ ∑ _i : m, U.maxRowEuclideanNorm ^ 2 :=
        Finset.sum_le_sum fun i _ ↦
          pow_le_pow_left₀ (U.rowL2Norm_nonneg i) (U.rowL2Norm_le_maxRowEuclideanNorm i) 2
      _ = (Fintype.card m : ℝ) * U.maxRowEuclideanNorm ^ 2 := by simp
  rw [subspaceIncoherence_def]
  calc
    1 = (Fintype.card r : ℝ) / (Fintype.card r : ℝ) := (div_self hr_pos.ne').symm
    _ ≤ ((Fintype.card m : ℝ) * U.maxRowEuclideanNorm ^ 2) / (Fintype.card r : ℝ) :=
      div_le_div_of_nonneg_right hsum hr_pos.le
    _ = ((Fintype.card m : ℝ) / (Fintype.card r : ℝ)) * U.maxRowEuclideanNorm ^ 2 :=
      mul_div_right_comm _ _ _

/-- Upper bound $\mu(U) \le |m| / |r|$ for every matrix `U : Matrix m r ℝ` with orthonormal
columns. -/
theorem IsOrthonormalCols.subspaceIncoherence_le_div {m r : Type*} [Fintype m] [Fintype r]
    [DecidableEq r] {U : Matrix m r ℝ} (hU : U.IsOrthonormalCols) :
    U.subspaceIncoherence ≤ (Fintype.card m : ℝ) / (Fintype.card r : ℝ) := by
  have hmax : U.maxRowEuclideanNorm ≤ 1 :=
    (U.maxRowEuclideanNorm_le_iff_rowL2Norm zero_le_one).mpr hU.rowL2Norm_le_one
  have hsq : U.maxRowEuclideanNorm ^ 2 ≤ 1 := by
    nlinarith [maxRowEuclideanNorm_nonneg U, hmax]
  rw [subspaceIncoherence_def]
  exact mul_le_of_le_one_right (by positivity) hsq

/-- Sharp incoherence range $\mu(U) \in [1, |m| / |r|]$ for any matrix `U : Matrix m r ℝ` with
orthonormal columns on a nonempty column index set `r`. -/
theorem IsOrthonormalCols.subspaceIncoherence_mem_Icc {m r : Type*} [Fintype m] [Fintype r]
    [DecidableEq r] [Nonempty r] {U : Matrix m r ℝ} (hU : U.IsOrthonormalCols) :
    U.subspaceIncoherence ∈ Set.Icc 1 ((Fintype.card m : ℝ) / (Fintype.card r : ℝ)) :=
  ⟨hU.one_le_subspaceIncoherence, hU.subspaceIncoherence_le_div⟩

end SubspaceIncoherence

/-! ### 3. Extremal Attainment Witnesses for Both Endpoints of $[1, n / r]$ -/

section ExtremalWitnesses

/-- The coordinate-aligned $n \times r$ frame (`r ≤ n`) whose columns are the first $r$ standard
basis vectors of $\mathbb{R}^n$, attaining maximal coherence $\mu = n / r$. -/
def coordBasisMatrix {n r : ℕ} (_hr : r ≤ n) : Matrix (Fin n) (Fin r) ℝ :=
  Matrix.of fun i k ↦ if i.1 = k.1 then 1 else 0

/-- Entrywise evaluation of `Matrix.coordBasisMatrix`. -/
@[simp, grind =] theorem coordBasisMatrix_apply {n r : ℕ} (hr : r ≤ n) (i : Fin n) (k : Fin r) :
    coordBasisMatrix hr i k = if i.1 = k.1 then 1 else 0 := by
  rfl

/-- `Matrix.coordBasisMatrix hr` has orthonormal columns whenever `r ≤ n`. -/
theorem isOrthonormalCols_coordBasisMatrix {n r : ℕ} (hr : r ≤ n) :
    (coordBasisMatrix hr).IsOrthonormalCols := by
  rw [isOrthonormalCols_iff]
  ext k₁ k₂
  rw [Matrix.mul_apply]
  by_cases hk : k₁ = k₂
  · subst hk
    rw [Matrix.one_apply_eq, Finset.sum_eq_single ⟨k₁.1, lt_of_lt_of_le k₁.2 hr⟩]
    · simp
    · intro i _ hne
      have hval : i.1 ≠ k₁.1 := fun h ↦ hne (Fin.ext h)
      simp [hval]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · rw [Matrix.one_apply_ne hk]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp only [transpose_apply, coordBasisMatrix_apply]
    split_ifs with h1 h2
    · exact absurd (Fin.ext (h1.symm.trans h2)) hk
    · simp
    · simp
    · simp

/-- `Matrix.coordBasisMatrix hr` attains the upper endpoint $\mu(U) = n / r$ for `1 ≤ r ≤ n`. -/
theorem subspaceIncoherence_coordBasisMatrix {n r : ℕ} (hr_pos : 0 < r) (hr : r ≤ n) :
    (coordBasisMatrix hr).subspaceIncoherence = (n : ℝ) / (r : ℝ) := by
  have : Nonempty (Fin r) := ⟨⟨0, hr_pos⟩⟩
  have horth := isOrthonormalCols_coordBasisMatrix hr
  refine le_antisymm (by simpa using horth.subspaceIncoherence_le_div) ?_
  have hrow0 : (coordBasisMatrix hr).rowL2Norm ⟨0, lt_of_lt_of_le hr_pos hr⟩ = 1 := by
    rw [rowL2Norm_def, Finset.sum_eq_single ⟨0, hr_pos⟩]
    · simp
    · intro k _ hk
      have hne : (0 : ℕ) ≠ k.1 := fun h ↦ hk (Fin.ext h.symm)
      simp [hne]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have hmax : 1 ≤ (coordBasisMatrix hr).maxRowEuclideanNorm :=
    hrow0 ▸ (coordBasisMatrix hr).rowL2Norm_le_maxRowEuclideanNorm ⟨0, lt_of_lt_of_le hr_pos hr⟩
  have hsq : 1 ≤ (coordBasisMatrix hr).maxRowEuclideanNorm ^ 2 := by nlinarith
  rw [subspaceIncoherence_def]
  simp only [Fintype.card_fin]
  exact le_mul_of_one_le_right (by positivity) hsq

/-- The flat $n \times 1$ unit-column matrix with all entries equal to $1 / \sqrt{n}$, attaining
minimal coherence $\mu = 1$. -/
def constUnitColMatrix (n : ℕ) : Matrix (Fin n) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ 1 / Real.sqrt (n : ℝ)

/-- Entrywise evaluation of `Matrix.constUnitColMatrix`. -/
@[simp, grind =] theorem constUnitColMatrix_apply (n : ℕ) (i : Fin n) (k : Fin 1) :
    constUnitColMatrix n i k = 1 / Real.sqrt (n : ℝ) := by
  rfl

/-- For `0 < n`, `Matrix.constUnitColMatrix n` has orthonormal columns. -/
theorem isOrthonormalCols_constUnitColMatrix {n : ℕ} (hn : 0 < n) :
    (constUnitColMatrix n).IsOrthonormalCols := by
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [isOrthonormalCols_iff]
  ext k₁ k₂
  fin_cases k₁
  fin_cases k₂
  rw [Matrix.mul_apply, Matrix.one_apply_eq]
  simp only [transpose_apply, constUnitColMatrix_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [div_mul_div_comm, one_mul, ← sq, Real.sq_sqrt hn_real.le, mul_div_cancel₀ _ hn_real.ne']

/-- For `0 < n`, `Matrix.constUnitColMatrix n` attains the lower endpoint $\mu(U) = 1$. -/
theorem subspaceIncoherence_constUnitColMatrix {n : ℕ} (hn : 0 < n) :
    (constUnitColMatrix n).subspaceIncoherence = 1 := by
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have horth := isOrthonormalCols_constUnitColMatrix hn
  refine le_antisymm ?_ horth.one_le_subspaceIncoherence
  have hrow : ∀ i : Fin n, (constUnitColMatrix n).rowL2Norm i ≤ 1 / Real.sqrt (n : ℝ) := by
    intro i
    rw [rowL2Norm_def, Fin.sum_univ_one, constUnitColMatrix_apply,
      Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt (n : ℝ))]
  have hmax : (constUnitColMatrix n).maxRowEuclideanNorm ≤ 1 / Real.sqrt (n : ℝ) :=
    ((constUnitColMatrix n).maxRowEuclideanNorm_le_iff_rowL2Norm (by positivity)).mpr hrow
  have hsq : (constUnitColMatrix n).maxRowEuclideanNorm ^ 2 ≤ 1 / (n : ℝ) := by
    calc
      (constUnitColMatrix n).maxRowEuclideanNorm ^ 2 ≤ (1 / Real.sqrt (n : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (maxRowEuclideanNorm_nonneg _) hmax 2
      _ = 1 / (n : ℝ) := by rw [div_pow, one_pow, Real.sq_sqrt hn_real.le]
  rw [subspaceIncoherence_def]
  simp only [Fintype.card_fin, Nat.cast_one, div_one]
  calc
    (n : ℝ) * (constUnitColMatrix n).maxRowEuclideanNorm ^ 2 ≤ (n : ℝ) * (1 / (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hsq hn_real.le
    _ = 1 := mul_one_div_cancel hn_real.ne'

end ExtremalWitnesses

end Matrix

end
