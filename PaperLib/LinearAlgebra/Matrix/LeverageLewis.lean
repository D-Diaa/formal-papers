/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse

import PaperLib.Analysis.Matrix.HadamardProduct

/-!
# Orthogonal Projection Matrices, Leverage Scores, $\ell_p$-Lewis Weights, and Vectorization

For a real matrix $A \in M_{m \times n}(\mathbb{R})$ of full column rank (`(Aᵀ * A).PosDef`), this
module develops the algebraic, Loewner-order, and Hadamard-square theory of the orthogonal
projection matrix $P(A) = A (A^\top A)^{-1} A^\top$, its leverage scores
$\sigma(A) = \mathrm{diag}(P(A))$, the leverage diagonal matrix
$\Sigma(A) = \mathrm{Diag}(\sigma(A))$, the Hadamard-squared projection
$P^{(2)}(A) = P(A) \odot P(A)$, and $\ell_p$-Lewis weights. It also provides unscaled
lower-triangular vectorization (`Matrix.LowerTriIdx`, `Matrix.lowerTriVec`,
`Matrix.lowerTriVecInv`) identifying $d \times d$ symmetric matrices with
$\binom{d + 1}{2}$-dimensional vectors. All results are proved under standard Lean axioms.

## Main definitions

- `Matrix.projMatrix`: orthogonal projection matrix $P(A) = A (A^\top A)^{-1} A^\top$.
- `Matrix.projLeverageScore`: leverage score vector $\sigma(A) = \mathrm{diag}(P(A))$.
- `Matrix.projLeverageDiag`: leverage score diagonal matrix $\Sigma(A) = \mathrm{Diag}(\sigma(A))$.
- `Matrix.projSqHadamard`: Hadamard-squared projection matrix $P^{(2)}(A) = P(A) \odot P(A)$.
- `Matrix.IsLpLewisWeight`: $\ell_p$-Lewis weight fixed-point predicate.
- `Matrix.LowerTriIdx`, `Matrix.lowerTriVec`, `Matrix.lowerTriVecInv`: unscaled lower-triangular
  index set, symmetric vectorization, and symmetric reconstruction.

## Main results

- `Matrix.isSymm_projMatrix`, `Matrix.projMatrix_mul_self`, `Matrix.projMatrix_mul`,
  `Matrix.transpose_mul_projMatrix`: symmetry, idempotence, and column-space invariance of $P(A)$.
- `Matrix.isMoorePenroseInverse_inv_mul_transpose`, `Matrix.pinv_eq_inv_mul_transpose`,
  `Matrix.projMatrix_eq_mul_pinv`: Moore–Penrose pseudoinverse identifications when $A^\top A > 0$.
- `Matrix.projMatrix_posSemidef`, `Matrix.projMatrix_le_one`, `Matrix.trace_projMatrix`,
  `Matrix.projLeverageScore_nonneg`, `Matrix.projLeverageScore_le_one`,
  `Matrix.sum_projLeverageScore_eq_card`: spectral, Loewner, trace, and leverage-score bounds.
- `Matrix.projSqHadamard_posSemidef`, `Matrix.projSqHadamard_le_projLeverageDiag`: Schur PSD
  bound $P^{(2)}(A) \preceq \Sigma(A)$.
- `Matrix.isLpLewisWeight_two_iff`, `Matrix.projMatrix_eq_mul_transpose_of_orthonormal`,
  `Matrix.projLeverageScore_of_orthonormal`: $\ell_2$-Lewis and orthonormal specializations.
- `Matrix.card_lowerTriIdx`, `Matrix.isSymm_lowerTriVecInv`,
  `Matrix.lowerTriVec_lowerTriVecInv`, `Matrix.lowerTriVecInv_lowerTriVec`: cardinality and
  inversion laws for lower-triangular symmetric vectorization.
- `Matrix.leverageLewisWitnessMatrix`, `Matrix.leverageLewisWitness_spec`: concrete $3 \times 2$
  full-column-rank non-vacuity witness.

## References

- M. B. Cohen and R. Peng, *$\ell_p$ row sampling by Lewis weights*, Proceedings of the 47th
  Annual ACM Symposium on Theory of Computing (STOC '15), pp. 183–192, ACM, 2015,
  doi:10.1145/2746539.2746567.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  doi:10.1017/cbo9781139020411, ISBN 978-0-521-83940-2.
- G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University Press,
  2012, doi:10.56021/9781421407944, ISBN 978-1-4214-0794-4.
-/

public section

open scoped Matrix MatrixOrder

namespace Matrix

noncomputable section

/-! ### Orthogonal Projection Matrix, Leverage Scores, and $\ell_p$-Lewis Weights -/

section ProjLewisDefs

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- The orthogonal projection matrix $P(A) = A (A^\top A)^{-1} A^\top$ associated with a real
matrix $A \in M_{m \times n}(\mathbb{R})$. -/
def projMatrix (A : Matrix m n ℝ) : Matrix m m ℝ :=
  A * (Aᵀ * A)⁻¹ * Aᵀ

/-- Definitional unfolding of `Matrix.projMatrix`. -/
theorem projMatrix_def (A : Matrix m n ℝ) :
    projMatrix A = A * (Aᵀ * A)⁻¹ * Aᵀ := by rfl

/-- Entrywise evaluation of `Matrix.projMatrix`. -/
@[simp]
theorem projMatrix_apply (A : Matrix m n ℝ) (i j : m) :
    projMatrix A i j = (A * (Aᵀ * A)⁻¹ * Aᵀ) i j := by rfl

/-- The leverage score vector $\sigma(A) = \mathrm{diag}(P(A)) \in \mathbb{R}^m$ of a real matrix
$A \in M_{m \times n}(\mathbb{R})$. -/
def projLeverageScore (A : Matrix m n ℝ) : m → ℝ :=
  (projMatrix A).diag

/-- Definitional unfolding of `Matrix.projLeverageScore`. -/
theorem projLeverageScore_def (A : Matrix m n ℝ) :
    projLeverageScore A = (projMatrix A).diag := by rfl

/-- Entrywise evaluation of `Matrix.projLeverageScore`. -/
@[simp]
theorem projLeverageScore_apply (A : Matrix m n ℝ) (i : m) :
    projLeverageScore A i = projMatrix A i i := by rfl

/-- The leverage score diagonal matrix $\Sigma(A) = \mathrm{Diag}(\sigma(A))$ of a real matrix
$A \in M_{m \times n}(\mathbb{R})$. -/
def projLeverageDiag [DecidableEq m] (A : Matrix m n ℝ) : Matrix m m ℝ :=
  Matrix.diagonal (projLeverageScore A)

/-- Definitional unfolding of `Matrix.projLeverageDiag`. -/
theorem projLeverageDiag_def [DecidableEq m] (A : Matrix m n ℝ) :
    projLeverageDiag A = Matrix.diagonal (projLeverageScore A) := by rfl

/-- Entrywise evaluation of `Matrix.projLeverageDiag`. -/
@[simp]
theorem projLeverageDiag_apply [DecidableEq m] (A : Matrix m n ℝ) (i j : m) :
    projLeverageDiag A i j = if i = j then projLeverageScore A i else 0 := by
  simp [projLeverageDiag_def, Matrix.diagonal_apply]

/-- Diagonal entry of `Matrix.projLeverageDiag`. -/
theorem projLeverageDiag_apply_diag [DecidableEq m] (A : Matrix m n ℝ) (i : m) :
    projLeverageDiag A i i = projLeverageScore A i := by
  simp

/-- The Hadamard-squared orthogonal projection matrix $P^{(2)}(A) = P(A) \odot P(A)$. -/
def projSqHadamard (A : Matrix m n ℝ) : Matrix m m ℝ :=
  projMatrix A ⊙ projMatrix A

/-- Definitional unfolding of `Matrix.projSqHadamard`. -/
theorem projSqHadamard_def (A : Matrix m n ℝ) :
    projSqHadamard A = projMatrix A ⊙ projMatrix A := by rfl

/-- Entrywise evaluation of `Matrix.projSqHadamard`. -/
@[simp]
theorem projSqHadamard_apply (A : Matrix m n ℝ) (i j : m) :
    projSqHadamard A i j = projMatrix A i j * projMatrix A i j := by rfl

/-- A strictly positive vector $w \in \mathbb{R}_{>0}^m$ is an $\ell_p$-Lewis weight vector for
$A \in M_{m \times n}(\mathbb{R})$ if $w = \sigma(\mathrm{Diag}(w^{1/2 - 1/p}) A)$. -/
def IsLpLewisWeight [DecidableEq m] (A : Matrix m n ℝ) (p : ℝ) (w : m → ℝ) : Prop :=
  (∀ i, 0 < w i) ∧
    w = projLeverageScore (Matrix.diagonal (fun i ↦ (w i) ^ ((1 : ℝ) / 2 - 1 / p)) * A)

/-- Definitional unfolding of `Matrix.IsLpLewisWeight`. -/
theorem isLpLewisWeight_def [DecidableEq m] (A : Matrix m n ℝ) (p : ℝ) (w : m → ℝ) :
    IsLpLewisWeight A p w =
      ((∀ i, 0 < w i) ∧
        w = projLeverageScore (Matrix.diagonal (fun i ↦ (w i) ^ ((1 : ℝ) / 2 - 1 / p)) * A)) := by
  rfl

/-- Characterization of `Matrix.IsLpLewisWeight`. -/
@[simp]
theorem isLpLewisWeight_iff [DecidableEq m] (A : Matrix m n ℝ) (p : ℝ) (w : m → ℝ) :
    IsLpLewisWeight A p w ↔
      (∀ i, 0 < w i) ∧
        w = projLeverageScore (Matrix.diagonal (fun i ↦ (w i) ^ ((2 : ℝ)⁻¹ - p⁻¹)) * A) := by
  simp only [isLpLewisWeight_def, one_div]

end ProjLewisDefs

/-! ### Algebraic, Spectral, and Hadamard Properties -/

section ProjLewisProps

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

private theorem isUnit_det_of_posDef {B : Matrix n n ℝ} (hB : B.PosDef) : IsUnit B.det :=
  Ne.isUnit hB.det_pos.ne'

private theorem mul_inv_of_posDef {B : Matrix n n ℝ} (hB : B.PosDef) : B * B⁻¹ = 1 :=
  Matrix.mul_nonsing_inv B (isUnit_det_of_posDef hB)

private theorem inv_mul_of_posDef {B : Matrix n n ℝ} (hB : B.PosDef) : B⁻¹ * B = 1 :=
  Matrix.nonsing_inv_mul B (isUnit_det_of_posDef hB)

/-- The projection matrix $P(A) = A (A^\top A)^{-1} A^\top$ is symmetric. -/
theorem isSymm_projMatrix (A : Matrix m n ℝ) : (projMatrix A).IsSymm := by
  rw [Matrix.IsSymm, projMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.mul_assoc]

/-- The projection matrix $P(A)$ is Hermitian. -/
theorem isHermitian_projMatrix (A : Matrix m n ℝ) : (projMatrix A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_projMatrix A

/-- When $A^\top A$ is positive definite, $P(A)$ is idempotent: $P(A)^2 = P(A)$. -/
theorem projMatrix_mul_self {A : Matrix m n ℝ} (hA : (Aᵀ * A).PosDef) :
    projMatrix A * projMatrix A = projMatrix A := by
  rw [projMatrix_def]
  calc
    (A * (Aᵀ * A)⁻¹ * Aᵀ) * (A * (Aᵀ * A)⁻¹ * Aᵀ)
      = A * ((Aᵀ * A)⁻¹ * (Aᵀ * A)) * (Aᵀ * A)⁻¹ * Aᵀ := by
          simp only [Matrix.mul_assoc]
    _ = A * (1 : Matrix n n ℝ) * (Aᵀ * A)⁻¹ * Aᵀ := by rw [inv_mul_of_posDef hA]
    _ = A * (Aᵀ * A)⁻¹ * Aᵀ := by simp only [Matrix.mul_one]

/-- When $A^\top A$ is positive definite, $P(A)$ fixes the column space of $A$: $P(A) A = A$. -/
theorem projMatrix_mul {A : Matrix m n ℝ} (hA : (Aᵀ * A).PosDef) :
    projMatrix A * A = A := by
  rw [projMatrix_def]
  calc
    A * (Aᵀ * A)⁻¹ * Aᵀ * A = A * ((Aᵀ * A)⁻¹ * (Aᵀ * A)) := by
      simp only [Matrix.mul_assoc]
    _ = A * (1 : Matrix n n ℝ) := by rw [inv_mul_of_posDef hA]
    _ = A := Matrix.mul_one A

/-- When $A^\top A$ is positive definite, $A^\top P(A) = A^\top$. -/
theorem transpose_mul_projMatrix {A : Matrix m n ℝ} (hA : (Aᵀ * A).PosDef) :
    Aᵀ * projMatrix A = Aᵀ := by
  have h := congrArg Matrix.transpose (projMatrix_mul hA)
  simpa only [Matrix.transpose_mul, (isSymm_projMatrix A).eq] using h

/-- When $A^\top A$ is positive definite, $(A^\top A)^{-1} A^\top$ is a Moore–Penrose
pseudoinverse of $A$. -/
theorem isMoorePenroseInverse_inv_mul_transpose {A : Matrix m n ℝ} (hA : (Aᵀ * A).PosDef) :
    IsMoorePenroseInverse A ((Aᵀ * A)⁻¹ * Aᵀ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [projMatrix_def, Matrix.mul_assoc] using projMatrix_mul hA
  · calc
      ((Aᵀ * A)⁻¹ * Aᵀ) * A * ((Aᵀ * A)⁻¹ * Aᵀ)
        = ((Aᵀ * A)⁻¹ * (Aᵀ * A)) * ((Aᵀ * A)⁻¹ * Aᵀ) := by
            simp only [Matrix.mul_assoc]
      _ = (1 : Matrix n n ℝ) * ((Aᵀ * A)⁻¹ * Aᵀ) := by rw [inv_mul_of_posDef hA]
      _ = (Aᵀ * A)⁻¹ * Aᵀ := Matrix.one_mul _
  · simpa only [projMatrix_def, Matrix.mul_assoc] using isHermitian_projMatrix A
  · have hmul : ((Aᵀ * A)⁻¹ * Aᵀ) * A = 1 := by
      rw [Matrix.mul_assoc, inv_mul_of_posDef hA]
    rw [hmul]
    exact Matrix.isHermitian_one

/-- When $A^\top A$ is positive definite, the Moore–Penrose pseudoinverse of $A$ equals
$(A^\top A)^{-1} A^\top$. -/
theorem pinv_eq_inv_mul_transpose {A : Matrix m n ℝ} (hA : (Aᵀ * A).PosDef) :
    A.pinv = (Aᵀ * A)⁻¹ * Aᵀ :=
  pinv_eq_iff_isMoorePenroseInverse.mpr (isMoorePenroseInverse_inv_mul_transpose hA)

/-- When $A^\top A$ is positive definite, $P(A) = A A^+$. -/
theorem projMatrix_eq_mul_pinv {A : Matrix m n ℝ} (hA : (Aᵀ * A).PosDef) :
    projMatrix A = A * A.pinv := by
  rw [pinv_eq_inv_mul_transpose hA, projMatrix_def, Matrix.mul_assoc]

/-- When $A^\top A$ is positive definite, $P(A)$ is positive semidefinite. -/
theorem projMatrix_posSemidef {A : Matrix m n ℝ} (hA : (Aᵀ * A).PosDef) :
    (projMatrix A).PosSemidef := by
  have hsq : (projMatrix A)ᴴ * projMatrix A = projMatrix A := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, (isSymm_projMatrix A).eq,
      projMatrix_mul_self hA]
  rw [← hsq]
  exact Matrix.posSemidef_conjTranspose_mul_self (projMatrix A)

/-- When $A^\top A$ is positive definite, $P(A) \preceq I$ in the Loewner order. -/
theorem projMatrix_le_one [DecidableEq m] {A : Matrix m n ℝ} (hA : (Aᵀ * A).PosDef) :
    projMatrix A ≤ (1 : Matrix m m ℝ) := by
  rw [Matrix.le_iff]
  have hsym : (1 - projMatrix A)ᴴ = 1 - projMatrix A := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, (isHermitian_projMatrix A).eq]
  have hsq : (1 - projMatrix A)ᴴ * (1 - projMatrix A) = 1 - projMatrix A := by
    rw [hsym]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      projMatrix_mul_self hA]
    abel
  rw [← hsq]
  exact Matrix.posSemidef_conjTranspose_mul_self (1 - projMatrix A)

/-- When $A^\top A$ is positive definite, $\mathrm{tr}(P(A)) = |n|$. -/
theorem trace_projMatrix {A : Matrix m n ℝ} (hA : (Aᵀ * A).PosDef) :
    (projMatrix A).trace = (Fintype.card n : ℝ) := by
  rw [projMatrix_def, Matrix.trace_mul_comm, ← Matrix.mul_assoc, mul_inv_of_posDef hA,
    Matrix.trace_one]

/-- When $A^\top A$ is positive definite, every leverage score is nonnegative. -/
theorem projLeverageScore_nonneg {A : Matrix m n ℝ} (hA : (Aᵀ * A).PosDef) (i : m) :
    0 ≤ projLeverageScore A i :=
  (projMatrix_posSemidef hA).diag_nonneg

/-- When $A^\top A$ is positive definite, every leverage score is at most $1$. -/
theorem projLeverageScore_le_one {A : Matrix m n ℝ} (hA : (Aᵀ * A).PosDef) (i : m) :
    projLeverageScore A i ≤ 1 := by
  classical
  have hsub : (1 - projMatrix A).PosSemidef := Matrix.le_iff.mp (projMatrix_le_one hA)
  have hdiag : 0 ≤ (1 - projMatrix A).diag i := hsub.diag_nonneg
  simp only [Matrix.diag_apply, Matrix.sub_apply, Matrix.one_apply_eq] at hdiag
  linarith [projLeverageScore_apply A i]

/-- When $A^\top A$ is positive definite, the leverage scores sum to $|n|$. -/
theorem sum_projLeverageScore_eq_card {A : Matrix m n ℝ} (hA : (Aᵀ * A).PosDef) :
    ∑ i : m, projLeverageScore A i = (Fintype.card n : ℝ) := by
  simpa only [Matrix.trace, projLeverageScore_def] using trace_projMatrix hA

/-- When $A^\top A$ is positive definite, the Hadamard-squared projection $P^{(2)}(A)$ is
positive semidefinite. -/
theorem projSqHadamard_posSemidef {A : Matrix m n ℝ} (hA : (Aᵀ * A).PosDef) :
    (projSqHadamard A).PosSemidef := by
  have hP : (0 : Matrix m m ℝ) ≤ projMatrix A :=
    Matrix.nonneg_iff_posSemidef.mpr (projMatrix_posSemidef hA)
  exact Matrix.nonneg_iff_posSemidef.mp (Matrix.hadamard_nonneg hP hP)

/-- When $A^\top A$ is positive definite, $P^{(2)}(A) \preceq \Sigma(A)$ in the Loewner order. -/
theorem projSqHadamard_le_projLeverageDiag [DecidableEq m] {A : Matrix m n ℝ}
    (hA : (Aᵀ * A).PosDef) :
    projSqHadamard A ≤ projLeverageDiag A := by
  have hle : projMatrix A ≤ (1 : ℝ) • (1 : Matrix m m ℝ) := by
    simpa only [one_smul] using projMatrix_le_one hA
  have hhad := (projMatrix_posSemidef hA).hadamard_le_smul_diagonal_diag hle
  simpa only [one_smul, projSqHadamard_def, projLeverageDiag_def, projLeverageScore_def] using hhad

/-- For $p = 2$, the $\ell_2$-Lewis weight condition reduces to positivity together with
$w = \sigma(A)$. -/
theorem isLpLewisWeight_two_iff [DecidableEq m] (A : Matrix m n ℝ) (w : m → ℝ) :
    IsLpLewisWeight A 2 w ↔ (∀ i, 0 < w i) ∧ w = projLeverageScore A := by
  rw [isLpLewisWeight_iff]
  have hdiag : Matrix.diagonal (fun i ↦ (w i) ^ ((2 : ℝ)⁻¹ - (2 : ℝ)⁻¹)) = 1 := by
    simp only [sub_self, Real.rpow_zero]
    exact Matrix.diagonal_one
  rw [hdiag, Matrix.one_mul]

/-- For a matrix $Q$ with orthonormal columns ($Q^\top Q = I$), $P(Q) = Q Q^\top$. -/
theorem projMatrix_eq_mul_transpose_of_orthonormal {Q : Matrix m n ℝ} (hQ : Qᵀ * Q = 1) :
    projMatrix Q = Q * Qᵀ := by
  rw [projMatrix_def, hQ, inv_one, Matrix.mul_one]

/-- For a matrix $Q$ with orthonormal columns ($Q^\top Q = I$), the $i$-th leverage score equals
the squared Euclidean norm of the $i$-th row of $Q$. -/
theorem projLeverageScore_of_orthonormal {Q : Matrix m n ℝ} (hQ : Qᵀ * Q = 1) (i : m) :
    projLeverageScore Q i = ∑ j : n, (Q i j) ^ 2 := by
  rw [projLeverageScore_apply, projMatrix_eq_mul_transpose_of_orthonormal hQ, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.transpose_apply, sq]

end ProjLewisProps

end

/-! ### Unscaled Lower-Triangular Symmetric Vectorization -/

section LowerTriVec

/-- Index set of lower-triangular entries $\{(i, j) \in \mathrm{Fin}\, d \times \mathrm{Fin}\, d
\mid j \le i\}$. -/
public abbrev LowerTriIdx (d : ℕ) : Type :=
  {p : Fin d × Fin d // p.2 ≤ p.1}

/-- Unscaled lower-triangular vectorization extracting entries $(i, j)$ with $j \le i$. -/
def lowerTriVec {d : ℕ} {R : Type*} (A : Matrix (Fin d) (Fin d) R) : LowerTriIdx d → R :=
  fun p ↦ A p.1.1 p.1.2

/-- Definitional unfolding of `Matrix.lowerTriVec`. -/
theorem lowerTriVec_def {d : ℕ} {R : Type*} (A : Matrix (Fin d) (Fin d) R) :
    lowerTriVec A = fun p ↦ A p.1.1 p.1.2 := by rfl

/-- Entrywise evaluation of `Matrix.lowerTriVec`. -/
@[simp]
theorem lowerTriVec_apply {d : ℕ} {R : Type*} (A : Matrix (Fin d) (Fin d) R) (p : LowerTriIdx d) :
    lowerTriVec A p = A p.1.1 p.1.2 := by rfl

/-- Inverse of `Matrix.lowerTriVec`, reconstructing a symmetric $d \times d$ matrix from its
lower-triangular entries without off-diagonal scaling. -/
def lowerTriVecInv {d : ℕ} {R : Type*} (v : LowerTriIdx d → R) : Matrix (Fin d) (Fin d) R :=
  Matrix.of fun i j ↦ if h : j ≤ i then v ⟨(i, j), h⟩ else v ⟨(j, i), le_of_not_ge h⟩

/-- Definitional unfolding of `Matrix.lowerTriVecInv`. -/
theorem lowerTriVecInv_def {d : ℕ} {R : Type*} (v : LowerTriIdx d → R) :
    lowerTriVecInv v =
      Matrix.of fun i j ↦ if h : j ≤ i then v ⟨(i, j), h⟩ else v ⟨(j, i), le_of_not_ge h⟩ := by
  rfl

/-- Entrywise evaluation of `Matrix.lowerTriVecInv`. -/
theorem lowerTriVecInv_apply {d : ℕ} {R : Type*} (v : LowerTriIdx d → R) (i j : Fin d) :
    lowerTriVecInv v i j =
      if h : j ≤ i then v ⟨(i, j), h⟩ else v ⟨(j, i), le_of_not_ge h⟩ := by rfl

/-- Evaluation of `Matrix.lowerTriVecInv` on the lower triangle ($j \le i$). -/
@[simp]
theorem lowerTriVecInv_apply_of_le {d : ℕ} {R : Type*} (v : LowerTriIdx d → R) {i j : Fin d}
    (h : j ≤ i) : lowerTriVecInv v i j = v ⟨(i, j), h⟩ := by
  rw [lowerTriVecInv_apply, dite_eq_left h]

/-- Evaluation of `Matrix.lowerTriVecInv` on the strict upper triangle ($i < j$). -/
@[simp]
theorem lowerTriVecInv_apply_of_lt {d : ℕ} {R : Type*} (v : LowerTriIdx d → R) {i j : Fin d}
    (h : i < j) : lowerTriVecInv v i j = v ⟨(j, i), le_of_lt h⟩ := by
  rw [lowerTriVecInv_apply, dite_eq_right (not_le_of_gt h)]

private def lowerTriIdxEquivSigma (d : ℕ) : LowerTriIdx d ≃ Σ i : Fin d, Fin (i.val + 1) where
  toFun p := ⟨p.1.1, ⟨p.1.2.val, Nat.lt_succ_of_le p.2⟩⟩
  invFun q :=
    ⟨(q.1, ⟨q.2.val, lt_of_lt_of_le q.2.isLt (Nat.succ_le_of_lt q.1.isLt)⟩),
      Nat.le_of_lt_succ q.2.isLt⟩
  left_inv p := by
    rcases p with ⟨⟨i, j⟩, h⟩
    rfl
  right_inv q := by
    rcases q with ⟨i, k⟩
    rfl

private theorem sum_fin_succ_eq (d : ℕ) :
    (∑ i : Fin d, (i.val + 1)) = d * (d + 1) / 2 := by
  induction d with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have h1 : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
    rw [h1, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

/-- There are $d(d + 1)/2$ lower-triangular index pairs in
$\mathrm{Fin}\, d \times \mathrm{Fin}\, d$. -/
theorem card_lowerTriIdx (d : ℕ) : Fintype.card (LowerTriIdx d) = d * (d + 1) / 2 := by
  rw [Fintype.card_congr (lowerTriIdxEquivSigma d), Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact sum_fin_succ_eq d

/-- The matrix reconstructed by `Matrix.lowerTriVecInv` is always symmetric. -/
theorem isSymm_lowerTriVecInv {d : ℕ} {R : Type*} (v : LowerTriIdx d → R) :
    (lowerTriVecInv v).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [lowerTriVecInv_apply_of_le v (le_of_lt hij), lowerTriVecInv_apply_of_lt v hij]
  · rfl
  · rw [lowerTriVecInv_apply_of_lt v hji, lowerTriVecInv_apply_of_le v (le_of_lt hji)]

/-- `Matrix.lowerTriVec` is a left inverse to `Matrix.lowerTriVecInv`. -/
@[simp]
theorem lowerTriVec_lowerTriVecInv {d : ℕ} {R : Type*} (v : LowerTriIdx d → R) :
    lowerTriVec (lowerTriVecInv v) = v := by
  funext p
  rw [lowerTriVec_apply, lowerTriVecInv_apply_of_le v p.2]

private theorem lowerTriVecInv_ext_eq {d : ℕ} {R : Type*} {v : LowerTriIdx d → R}
    {A : Matrix (Fin d) (Fin d) R}
    (hle : ∀ {i j : Fin d} (h : j ≤ i), v ⟨(i, j), h⟩ = A i j)
    (hlt : ∀ {i j : Fin d} (h : i < j), v ⟨(j, i), le_of_lt h⟩ = A i j) :
    lowerTriVecInv v = A := by
  ext i j
  rcases le_or_gt j i with hji | hij
  · rw [lowerTriVecInv_apply_of_le _ hji, hle hji]
  · rw [lowerTriVecInv_apply_of_lt _ hij, hlt hij]

/-- On symmetric matrices, `Matrix.lowerTriVecInv` is a left inverse to `Matrix.lowerTriVec`. -/
theorem lowerTriVecInv_lowerTriVec {d : ℕ} {R : Type*} {A : Matrix (Fin d) (Fin d) R}
    (hA : A.IsSymm) : lowerTriVecInv (lowerTriVec A) = A :=
  lowerTriVecInv_ext_eq (fun _ ↦ rfl) (fun _ ↦ hA.apply _ _)

/-- `Matrix.lowerTriVec` maps the zero matrix to zero. -/
@[simp]
theorem lowerTriVec_zero {d : ℕ} {R : Type*} [Zero R] :
    lowerTriVec (0 : Matrix (Fin d) (Fin d) R) = 0 := by rfl

/-- `Matrix.lowerTriVec` preserves addition. -/
@[simp]
theorem lowerTriVec_add {d : ℕ} {R : Type*} [Add R] (A B : Matrix (Fin d) (Fin d) R) :
    lowerTriVec (A + B) = lowerTriVec A + lowerTriVec B := by rfl

/-- `Matrix.lowerTriVec` preserves scalar multiplication. -/
@[simp]
theorem lowerTriVec_smul {d : ℕ} {S R : Type*} [SMul S R] (c : S)
    (A : Matrix (Fin d) (Fin d) R) :
    lowerTriVec (c • A) = c • lowerTriVec A := by rfl

/-- `Matrix.lowerTriVecInv` maps the zero vector to the zero matrix. -/
@[simp]
theorem lowerTriVecInv_zero {d : ℕ} {R : Type*} [Zero R] :
    lowerTriVecInv (0 : LowerTriIdx d → R) = 0 :=
  lowerTriVecInv_ext_eq (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- `Matrix.lowerTriVecInv` preserves addition. -/
@[simp]
theorem lowerTriVecInv_add {d : ℕ} {R : Type*} [Add R] (u v : LowerTriIdx d → R) :
    lowerTriVecInv (u + v) = lowerTriVecInv u + lowerTriVecInv v :=
  lowerTriVecInv_ext_eq
    (fun h ↦ by simp [lowerTriVecInv_apply_of_le _ h])
    (fun h ↦ by simp [lowerTriVecInv_apply_of_lt _ h])

/-- `Matrix.lowerTriVecInv` preserves scalar multiplication. -/
@[simp]
theorem lowerTriVecInv_smul {d : ℕ} {S R : Type*} [SMul S R] (c : S) (v : LowerTriIdx d → R) :
    lowerTriVecInv (c • v) = c • lowerTriVecInv v :=
  lowerTriVecInv_ext_eq
    (fun h ↦ by simp [lowerTriVecInv_apply_of_le _ h])
    (fun h ↦ by simp [lowerTriVecInv_apply_of_lt _ h])

end LowerTriVec

/-! ### Concrete Non-Vacuity Witness -/

section Witness

/-- Concrete full-column-rank $3 \times 2$ witness matrix
$A = \begin{pmatrix} 1 & 0 \\ 0 & 1 \\ 1 & 1 \end{pmatrix}$ with Gram matrix
$A^\top A = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$ and constant leverage scores
$\sigma(A) = (2/3, 2/3, 2/3)$. -/
def leverageLewisWitnessMatrix : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of ![![(1 : ℝ), 0], ![0, 1], ![1, 1]]

/-- Definitional unfolding of `Matrix.leverageLewisWitnessMatrix`. -/
theorem leverageLewisWitnessMatrix_def :
    leverageLewisWitnessMatrix = Matrix.of ![![(1 : ℝ), 0], ![0, 1], ![1, 1]] := by rfl

/-- Entrywise evaluation of `Matrix.leverageLewisWitnessMatrix`. -/
@[simp]
theorem leverageLewisWitnessMatrix_apply (i : Fin 3) (j : Fin 2) :
    leverageLewisWitnessMatrix i j = ![![(1 : ℝ), 0], ![0, 1], ![1, 1]] i j := by rfl

private theorem transpose_mul_witness_eq :
    leverageLewisWitnessMatrixᵀ * leverageLewisWitnessMatrix =
      Matrix.of ![![(2 : ℝ), 1], ![1, 2]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, transpose_apply, leverageLewisWitnessMatrix_apply,
      Fin.sum_univ_three, of_apply, cons_val_zero, cons_val_one, cons_val_two,
      Fin.isValue]; norm_num)

/-- The Gram matrix $A^\top A$ of `Matrix.leverageLewisWitnessMatrix` is positive definite. -/
theorem posDef_transpose_mul_leverageLewisWitnessMatrix :
    (leverageLewisWitnessMatrixᵀ * leverageLewisWitnessMatrix).PosDef := by
  rw [transpose_mul_witness_eq]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · have hq :
        star x ⬝ᵥ (Matrix.of ![![(2 : ℝ), 1], ![1, 2]]) *ᵥ x =
          (x 0 + x 1) ^ 2 + (x 0) ^ 2 + (x 1) ^ 2 := by
      simp only [dotProduct, Pi.star_apply, star_trivial, mulVec, of_apply, Fin.sum_univ_two,
        Fin.isValue, cons_val_zero, cons_val_one]
      ring
    rw [hq]
    by_contra hle
    push Not at hle
    have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
    have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0)]
    apply hx
    ext k
    fin_cases k
    · exact h0
    · exact h1

private theorem inv_transpose_mul_witness_eq :
    (leverageLewisWitnessMatrixᵀ * leverageLewisWitnessMatrix)⁻¹ =
      Matrix.of ![![(2 / 3 : ℝ), -(1 / 3)], ![-(1 / 3), 2 / 3]] := by
  have hmul :
      (leverageLewisWitnessMatrixᵀ * leverageLewisWitnessMatrix) *
        Matrix.of ![![(2 / 3 : ℝ), -(1 / 3)], ![-(1 / 3), 2 / 3]] = 1 := by
    rw [transpose_mul_witness_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.mul_apply, of_apply, Fin.sum_univ_two, Fin.isValue, cons_val_zero,
        cons_val_one, one_apply_eq]; norm_num)
  exact Matrix.inv_eq_right_inv hmul

/-- Every leverage score of `Matrix.leverageLewisWitnessMatrix` equals $2/3$. -/
theorem projLeverageScore_leverageLewisWitnessMatrix (i : Fin 3) :
    projLeverageScore leverageLewisWitnessMatrix i = 2 / 3 := by
  rw [projLeverageScore_apply, projMatrix_apply, inv_transpose_mul_witness_eq]
  fin_cases i <;>
    (simp only [Matrix.mul_apply, leverageLewisWitnessMatrix_apply, transpose_apply, of_apply,
      Fin.sum_univ_two, Fin.isValue, cons_val_zero, cons_val_one]; norm_num)

/-- Non-vacuity witness showing that a concrete $3 \times 2$ full-column-rank matrix satisfies
`(Aᵀ * A).PosDef`, strictly positive leverage scores (`2 / 3`), the $\ell_2$-Lewis weight equation,
and the Loewner bound `projSqHadamard A ≤ projLeverageDiag A`. -/
theorem leverageLewisWitness_spec :
    (leverageLewisWitnessMatrixᵀ * leverageLewisWitnessMatrix).PosDef ∧
      (∀ i : Fin 3, 0 < projLeverageScore leverageLewisWitnessMatrix i) ∧
      IsLpLewisWeight leverageLewisWitnessMatrix 2
        (projLeverageScore leverageLewisWitnessMatrix) ∧
      projSqHadamard leverageLewisWitnessMatrix ≤
        projLeverageDiag leverageLewisWitnessMatrix := by
  have hpos := posDef_transpose_mul_leverageLewisWitnessMatrix
  have hstrict : ∀ i : Fin 3, 0 < projLeverageScore leverageLewisWitnessMatrix i := by
    intro i
    rw [projLeverageScore_leverageLewisWitnessMatrix i]
    norm_num
  refine ⟨hpos, hstrict, ?_, projSqHadamard_le_projLeverageDiag hpos⟩
  exact (isLpLewisWeight_two_iff _ _).mpr ⟨hstrict, rfl⟩

end Witness

end Matrix
