module

public import PaperLib.Optimization.PrimalDual.MetricSeminorm
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

/-!
# Kokotović Triangular Coordinate Transformation and Differential Decoupling Algebra

Block-matrix and differential-algebraic foundations for two-timescale (singularly perturbed)
linear time-varying systems
$\dot x(t) = A(t) x(t) + B(t) z(t)$, $\varepsilon \dot z(t) = C(t) x(t) + D(t) z(t)$ on
$\mathbb{R}^{n_r} \times \mathbb{R}^{n_f}$ (Kokotović, Khalil, and O'Reilly, *Singular Perturbation
Methods in Control: Analysis and Design*, SIAM, 1999, Chapter 5):

1. **Two-timescale block matrices and Kokotović triangular transformation
   (`ODE.blockDiagMatrix`, `ODE.block2x2Matrix`, `ODE.singularlyPerturbedMatrix`,
   `ODE.kokotovicTransform`, `ODE.kokotovicTransformInv`, `ODE.kokotovicDecoupledMatrix`)**:
   $$T_\varepsilon = \begin{bmatrix} I_{n_r} & \varepsilon H \\ -L & I_{n_f} - \varepsilon L H
   \end{bmatrix}, \qquad T_\varepsilon^{-1} = \begin{bmatrix} I_{n_r} - \varepsilon H L &
   -\varepsilon H \\ L & I_{n_f} \end{bmatrix},$$
   satisfying $T_\varepsilon T_\varepsilon^{-1} = I = T_\varepsilon^{-1} T_\varepsilon$ and
   $\det(T_\varepsilon) = \det(T_\varepsilon^{-1}) = 1$ for all $\varepsilon \in \mathbb{R}$.
2. **Differential Sylvester similarity and exact ODE decoupling
   (`ODE.kokotovic_differential_similarity_identity`,
   `ODE.kokotovicDecoupled_hasDerivWithinAt_iff`)**:
   when $(L_\varepsilon, H_\varepsilon)$ satisfies the coupled differential Sylvester equations on
   $[t_0, +\infty)$, the time-varying coordinate change $y(t) = T_\varepsilon(t) \eta(t)$ transforms
   $\dot y(t) = \mathcal{M}_\varepsilon(t) y(t)$ equivalently into the block-decoupled ODE
   $\dot\eta(t) = \mathcal{A}_\varepsilon(t) \eta(t)$.

## Main declarations

- `ODE.blockDiagMatrix`, `ODE.block2x2Matrix`, `ODE.singularlyPerturbedMatrix`,
  `ODE.kokotovicTransform`, `ODE.kokotovicTransformInv`, `ODE.kokotovicDecoupledMatrix`
- `ODE.kokotovicTransform_mul_inv`, `ODE.kokotovicTransformInv_mul`, `ODE.inv_kokotovicTransform`,
  `ODE.det_kokotovicTransformInv`, `ODE.det_kokotovicTransform`
- `ODE.kokotovic_differential_similarity_identity`, `ODE.hasDerivWithinAt_block2x2Matrix`,
  `ODE.hasDerivWithinAt_kokotovicTransformInv`, `ODE.kokotovicDecoupled_hasDerivWithinAt_iff`
-/

@[expose] public section

open Filter Function Matrix Metric Set
open scoped Matrix Matrix.Norms.L2Operator Topology

namespace ODE

/-! ### 1. Block-Matrix Carriers and Kokotović Triangular Coordinate Matrices -/

section KokotovicAlgebra

/-- Block-diagonal state matrix
$\mathrm{diag}(A_r, A_f) \in \mathbb{R}^{(n_r + n_f) \times (n_r + n_f)}$ indexed by
`Fin (n_r + n_f)` via `finSumFinEquiv`. -/
def blockDiagMatrix {n_r n_f : ℕ}
    (A_r : Matrix (Fin n_r) (Fin n_r) ℝ) (A_f : Matrix (Fin n_f) (Fin n_f) ℝ) :
    Matrix (Fin (n_r + n_f)) (Fin (n_r + n_f)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A_r 0 0 A_f)

theorem blockDiagMatrix_def {n_r n_f : ℕ}
    (A_r : Matrix (Fin n_r) (Fin n_r) ℝ) (A_f : Matrix (Fin n_f) (Fin n_f) ℝ) :
    blockDiagMatrix A_r A_f =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A_r 0 0 A_f) :=
  rfl

/-- Full $2 \times 2$ block matrix
$\begin{bmatrix} A & B \\ C & D \end{bmatrix} \in \mathbb{R}^{(n_r + n_f) \times (n_r + n_f)}$
indexed by `Fin (n_r + n_f)` via `finSumFinEquiv`. -/
def block2x2Matrix {n_r n_f : ℕ}
    (A : Matrix (Fin n_r) (Fin n_r) ℝ) (B : Matrix (Fin n_r) (Fin n_f) ℝ)
    (C : Matrix (Fin n_f) (Fin n_r) ℝ) (D : Matrix (Fin n_f) (Fin n_f) ℝ) :
    Matrix (Fin (n_r + n_f)) (Fin (n_r + n_f)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A B C D)

theorem block2x2Matrix_def {n_r n_f : ℕ}
    (A : Matrix (Fin n_r) (Fin n_r) ℝ) (B : Matrix (Fin n_r) (Fin n_f) ℝ)
    (C : Matrix (Fin n_f) (Fin n_r) ℝ) (D : Matrix (Fin n_f) (Fin n_f) ℝ) :
    block2x2Matrix A B C D =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A B C D) :=
  rfl

/-- Singularly perturbed $2 \times 2$ system matrix
$\mathcal{M}_\varepsilon = \begin{bmatrix} A & B \\ \varepsilon^{-1} C & \varepsilon^{-1} D
\end{bmatrix}$. -/
noncomputable def singularlyPerturbedMatrix {n_r n_f : ℕ} (ε : ℝ)
    (A : Matrix (Fin n_r) (Fin n_r) ℝ) (B : Matrix (Fin n_r) (Fin n_f) ℝ)
    (C : Matrix (Fin n_f) (Fin n_r) ℝ) (D : Matrix (Fin n_f) (Fin n_f) ℝ) :
    Matrix (Fin (n_r + n_f)) (Fin (n_r + n_f)) ℝ :=
  block2x2Matrix A B (ε⁻¹ • C) (ε⁻¹ • D)

theorem singularlyPerturbedMatrix_def {n_r n_f : ℕ} (ε : ℝ)
    (A : Matrix (Fin n_r) (Fin n_r) ℝ) (B : Matrix (Fin n_r) (Fin n_f) ℝ)
    (C : Matrix (Fin n_f) (Fin n_r) ℝ) (D : Matrix (Fin n_f) (Fin n_f) ℝ) :
    singularlyPerturbedMatrix ε A B C D = block2x2Matrix A B (ε⁻¹ • C) (ε⁻¹ • D) :=
  rfl

/-- Kokotović triangular coordinate matrix
$$T_\varepsilon = \begin{bmatrix} I_{n_r} & \varepsilon H \\ -L & I_{n_f} - \varepsilon L H
\end{bmatrix}.$$ -/
def kokotovicTransform {n_r n_f : ℕ} (ε : ℝ)
    (L : Matrix (Fin n_f) (Fin n_r) ℝ) (H : Matrix (Fin n_r) (Fin n_f) ℝ) :
    Matrix (Fin (n_r + n_f)) (Fin (n_r + n_f)) ℝ :=
  block2x2Matrix 1 (ε • H) (-L) (1 - ε • (L * H))

theorem kokotovicTransform_def {n_r n_f : ℕ} (ε : ℝ)
    (L : Matrix (Fin n_f) (Fin n_r) ℝ) (H : Matrix (Fin n_r) (Fin n_f) ℝ) :
    kokotovicTransform ε L H = block2x2Matrix 1 (ε • H) (-L) (1 - ε • (L * H)) :=
  rfl

/-- Exact polynomial inverse of Kokotović's coordinate matrix:
$$T_\varepsilon^{-1} = \begin{bmatrix} I_{n_r} - \varepsilon H L & -\varepsilon H \\ L & I_{n_f}
\end{bmatrix}.$$ -/
def kokotovicTransformInv {n_r n_f : ℕ} (ε : ℝ)
    (L : Matrix (Fin n_f) (Fin n_r) ℝ) (H : Matrix (Fin n_r) (Fin n_f) ℝ) :
    Matrix (Fin (n_r + n_f)) (Fin (n_r + n_f)) ℝ :=
  block2x2Matrix (1 - ε • (H * L)) (-ε • H) L 1

theorem kokotovicTransformInv_def {n_r n_f : ℕ} (ε : ℝ)
    (L : Matrix (Fin n_f) (Fin n_r) ℝ) (H : Matrix (Fin n_r) (Fin n_f) ℝ) :
    kokotovicTransformInv ε L H = block2x2Matrix (1 - ε • (H * L)) (-ε • H) L 1 :=
  rfl

/-- Exact block-decoupled matrix
$$\mathcal{A}_\varepsilon = \begin{bmatrix} A - B L & 0 \\ 0 & \varepsilon^{-1} D + L B
\end{bmatrix}.$$ -/
noncomputable def kokotovicDecoupledMatrix {n_r n_f : ℕ} (ε : ℝ)
    (A : Matrix (Fin n_r) (Fin n_r) ℝ) (B : Matrix (Fin n_r) (Fin n_f) ℝ)
    (D : Matrix (Fin n_f) (Fin n_f) ℝ) (L : Matrix (Fin n_f) (Fin n_r) ℝ) :
    Matrix (Fin (n_r + n_f)) (Fin (n_r + n_f)) ℝ :=
  blockDiagMatrix (A - B * L) (ε⁻¹ • D + L * B)

theorem kokotovicDecoupledMatrix_def {n_r n_f : ℕ} (ε : ℝ)
    (A : Matrix (Fin n_r) (Fin n_r) ℝ) (B : Matrix (Fin n_r) (Fin n_f) ℝ)
    (D : Matrix (Fin n_f) (Fin n_f) ℝ) (L : Matrix (Fin n_f) (Fin n_r) ℝ) :
    kokotovicDecoupledMatrix ε A B D L = blockDiagMatrix (A - B * L) (ε⁻¹ • D + L * B) :=
  rfl

@[simp]
lemma block2x2Matrix_mul {n_r n_f : ℕ}
    (A₁ A₂ : Matrix (Fin n_r) (Fin n_r) ℝ) (B₁ B₂ : Matrix (Fin n_r) (Fin n_f) ℝ)
    (C₁ C₂ : Matrix (Fin n_f) (Fin n_r) ℝ) (D₁ D₂ : Matrix (Fin n_f) (Fin n_f) ℝ) :
    block2x2Matrix A₁ B₁ C₁ D₁ * block2x2Matrix A₂ B₂ C₂ D₂ =
      block2x2Matrix (A₁ * A₂ + B₁ * C₂) (A₁ * B₂ + B₁ * D₂)
        (C₁ * A₂ + D₁ * C₂) (C₁ * B₂ + D₁ * D₂) := by
  simp only [block2x2Matrix, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
    Matrix.fromBlocks_multiply]

@[simp]
lemma block2x2Matrix_add {n_r n_f : ℕ}
    (A₁ A₂ : Matrix (Fin n_r) (Fin n_r) ℝ) (B₁ B₂ : Matrix (Fin n_r) (Fin n_f) ℝ)
    (C₁ C₂ : Matrix (Fin n_f) (Fin n_r) ℝ) (D₁ D₂ : Matrix (Fin n_f) (Fin n_f) ℝ) :
    block2x2Matrix A₁ B₁ C₁ D₁ + block2x2Matrix A₂ B₂ C₂ D₂ =
      block2x2Matrix (A₁ + A₂) (B₁ + B₂) (C₁ + C₂) (D₁ + D₂) := by
  ext i j
  simp only [block2x2Matrix, Matrix.add_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  rcases finSumFinEquiv.symm i with a | a <;> rcases finSumFinEquiv.symm j with b | b <;> simp

@[simp]
lemma block2x2Matrix_transpose {n_r n_f : ℕ}
    (A : Matrix (Fin n_r) (Fin n_r) ℝ) (B : Matrix (Fin n_r) (Fin n_f) ℝ)
    (C : Matrix (Fin n_f) (Fin n_r) ℝ) (D : Matrix (Fin n_f) (Fin n_f) ℝ) :
    (block2x2Matrix A B C D)ᵀ = block2x2Matrix Aᵀ Cᵀ Bᵀ Dᵀ := by
  ext i j
  simp only [block2x2Matrix, Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  rcases finSumFinEquiv.symm i with a | a <;> rcases finSumFinEquiv.symm j with b | b <;> simp

lemma blockDiagMatrix_eq_block2x2 {n_r n_f : ℕ}
    (A_r : Matrix (Fin n_r) (Fin n_r) ℝ) (A_f : Matrix (Fin n_f) (Fin n_f) ℝ) :
    blockDiagMatrix A_r A_f = block2x2Matrix A_r 0 0 A_f :=
  rfl

@[simp]
lemma blockDiagMatrix_transpose {n_r n_f : ℕ}
    (A_r : Matrix (Fin n_r) (Fin n_r) ℝ) (A_f : Matrix (Fin n_f) (Fin n_f) ℝ) :
    (blockDiagMatrix A_r A_f)ᵀ = blockDiagMatrix A_rᵀ A_fᵀ :=
  block2x2Matrix_transpose A_r 0 0 A_f

@[simp]
lemma blockDiagMatrix_mul {n_r n_f : ℕ}
    (A₁ A₂ : Matrix (Fin n_r) (Fin n_r) ℝ) (B₁ B₂ : Matrix (Fin n_f) (Fin n_f) ℝ) :
    blockDiagMatrix A₁ B₁ * blockDiagMatrix A₂ B₂ = blockDiagMatrix (A₁ * A₂) (B₁ * B₂) := by
  simp only [blockDiagMatrix_eq_block2x2, block2x2Matrix_mul, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add]

@[simp]
lemma blockDiagMatrix_add {n_r n_f : ℕ}
    (A₁ A₂ : Matrix (Fin n_r) (Fin n_r) ℝ) (B₁ B₂ : Matrix (Fin n_f) (Fin n_f) ℝ) :
    blockDiagMatrix A₁ B₁ + blockDiagMatrix A₂ B₂ = blockDiagMatrix (A₁ + A₂) (B₁ + B₂) := by
  simp only [blockDiagMatrix_eq_block2x2, block2x2Matrix_add, add_zero]

@[simp]
lemma block2x2Matrix_one {n_r n_f : ℕ} :
    block2x2Matrix (1 : Matrix (Fin n_r) (Fin n_r) ℝ) 0 0
      (1 : Matrix (Fin n_f) (Fin n_f) ℝ) = 1 := by
  ext i j
  simp only [block2x2Matrix, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
  rcases h1 : finSumFinEquiv.symm i with a | a <;>
    rcases h2 : finSumFinEquiv.symm j with b | b <;>
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
  · have hij : i = j ↔ a = b := by
      have hi : i = finSumFinEquiv (Sum.inl a) := finSumFinEquiv.symm_apply_eq.mp h1
      have hj : j = finSumFinEquiv (Sum.inl b) := finSumFinEquiv.symm_apply_eq.mp h2
      rw [hi, hj, finSumFinEquiv.apply_eq_iff_eq, Sum.inl.inj_iff]
    simp [hij, Matrix.one_apply]
  · have hij : i ≠ j := by
      intro h; subst h; rw [h1] at h2; cases h2
    simp [hij]
  · have hij : i ≠ j := by
      intro h; subst h; rw [h1] at h2; cases h2
    simp [hij]
  · have hij : i = j ↔ a = b := by
      have hi : i = finSumFinEquiv (Sum.inr a) := finSumFinEquiv.symm_apply_eq.mp h1
      have hj : j = finSumFinEquiv (Sum.inr b) := finSumFinEquiv.symm_apply_eq.mp h2
      rw [hi, hj, finSumFinEquiv.apply_eq_iff_eq, Sum.inr.inj_iff]
    simp [hij, Matrix.one_apply]

/-- Right-inverse identity $T_\varepsilon T_\varepsilon^{-1} = I_{n_r + n_f}$ for all
$\varepsilon \in \mathbb{R}$. -/
theorem kokotovicTransform_mul_inv {n_r n_f : ℕ} (ε : ℝ)
    (L : Matrix (Fin n_f) (Fin n_r) ℝ) (H : Matrix (Fin n_r) (Fin n_f) ℝ) :
    kokotovicTransform ε L H * kokotovicTransformInv ε L H = 1 := by
  rw [kokotovicTransform, kokotovicTransformInv, block2x2Matrix_mul, ← block2x2Matrix_one]
  congr 1
  · simp only [Matrix.one_mul, Matrix.smul_mul, sub_add_cancel]
  · simp only [Matrix.one_mul, Matrix.mul_one, neg_smul, neg_add_cancel]
  · simp only [Matrix.neg_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.sub_mul,
      Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      Matrix.zero_apply, smul_eq_mul]
    ring
  · simp only [Matrix.neg_mul, Matrix.mul_smul, Matrix.mul_one]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring

/-- Left-inverse identity $T_\varepsilon^{-1} T_\varepsilon = I_{n_r + n_f}$ for all
$\varepsilon \in \mathbb{R}$. -/
theorem kokotovicTransformInv_mul {n_r n_f : ℕ} (ε : ℝ)
    (L : Matrix (Fin n_f) (Fin n_r) ℝ) (H : Matrix (Fin n_r) (Fin n_f) ℝ) :
    kokotovicTransformInv ε L H * kokotovicTransform ε L H = 1 := by
  rw [kokotovicTransform, kokotovicTransformInv, block2x2Matrix_mul, ← block2x2Matrix_one]
  congr 1
  · simp only [Matrix.mul_one, Matrix.mul_neg, neg_smul, Matrix.neg_mul, Matrix.smul_mul, neg_neg,
      sub_add_cancel]
  · simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_one,
      Matrix.mul_smul, Matrix.mul_assoc]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul]
    ring
  · simp only [Matrix.mul_one, Matrix.one_mul, add_neg_cancel]
  · simp only [Matrix.mul_smul, Matrix.one_mul, add_sub_cancel]

/-- Exact inverse equality $(T_\varepsilon)^{-1} = T_\varepsilon^{-1}$ for all
$\varepsilon \in \mathbb{R}$. -/
theorem inv_kokotovicTransform {n_r n_f : ℕ} (ε : ℝ)
    (L : Matrix (Fin n_f) (Fin n_r) ℝ) (H : Matrix (Fin n_r) (Fin n_f) ℝ) :
    (kokotovicTransform ε L H)⁻¹ = kokotovicTransformInv ε L H :=
  Matrix.inv_eq_right_inv (kokotovicTransform_mul_inv ε L H)

/-- Exact unimodularity $\det(T_\varepsilon^{-1}) = 1$ for all $\varepsilon \in \mathbb{R}$. -/
theorem det_kokotovicTransformInv {n_r n_f : ℕ} (ε : ℝ)
    (L : Matrix (Fin n_f) (Fin n_r) ℝ) (H : Matrix (Fin n_r) (Fin n_f) ℝ) :
    (kokotovicTransformInv ε L H).det = 1 := by
  have hfac : kokotovicTransformInv ε L H =
      block2x2Matrix 1 (-ε • H) 0 1 * block2x2Matrix 1 0 L 1 := by
    rw [kokotovicTransformInv, block2x2Matrix_mul]
    congr 1 <;> simp [Matrix.smul_mul, neg_smul, sub_eq_add_neg]
  rw [hfac, Matrix.det_mul]
  have hd1 : (block2x2Matrix (1 : Matrix (Fin n_r) (Fin n_r) ℝ) (-ε • H) 0 1).det = 1 := by
    rw [block2x2Matrix, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_one, Matrix.det_one, mul_one]
  have hd2 : (block2x2Matrix (1 : Matrix (Fin n_r) (Fin n_r) ℝ) 0 L 1).det = 1 := by
    rw [block2x2Matrix, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_one, Matrix.det_one, mul_one]
  rw [hd1, hd2, mul_one]

/-- Exact unimodularity $\det(T_\varepsilon) = 1$ for all $\varepsilon \in \mathbb{R}$. -/
theorem det_kokotovicTransform {n_r n_f : ℕ} (ε : ℝ)
    (L : Matrix (Fin n_f) (Fin n_r) ℝ) (H : Matrix (Fin n_r) (Fin n_f) ℝ) :
    (kokotovicTransform ε L H).det = 1 := by
  have h1 := congrArg Matrix.det (kokotovicTransform_mul_inv ε L H)
  rw [Matrix.det_mul, Matrix.det_one, det_kokotovicTransformInv, mul_one] at h1
  exact h1

/-- Invertibility of $\det(T_\varepsilon)$ for all $\varepsilon \in \mathbb{R}$. -/
theorem isUnit_det_kokotovicTransform {n_r n_f : ℕ} (ε : ℝ)
    (L : Matrix (Fin n_f) (Fin n_r) ℝ) (H : Matrix (Fin n_r) (Fin n_f) ℝ) :
    IsUnit (kokotovicTransform ε L H).det := by
  rw [det_kokotovicTransform]
  exact isUnit_one

/-- Invertibility of $\det(T_\varepsilon^{-1})$ for all $\varepsilon \in \mathbb{R}$. -/
theorem isUnit_det_kokotovicTransformInv {n_r n_f : ℕ} (ε : ℝ)
    (L : Matrix (Fin n_f) (Fin n_r) ℝ) (H : Matrix (Fin n_r) (Fin n_f) ℝ) :
    IsUnit (kokotovicTransformInv ε L H).det := by
  rw [det_kokotovicTransformInv]
  exact isUnit_one

/-- Algebraic differential similarity identity for the time-varying Kokotović transformation:
when $(L, H)$ solves the differential Sylvester equations
$\varepsilon L' = D L - C - \varepsilon L (A - B L)$ and
$-\varepsilon H' = H D - B + \varepsilon H L B - \varepsilon (A - B L) H$,
we have
$$\dot{T}_\varepsilon^{-1} T_\varepsilon + T_\varepsilon^{-1} \mathcal{M}_\varepsilon T_\varepsilon
= \begin{bmatrix} A - B L & 0 \\ 0 & \varepsilon^{-1} D + L B \end{bmatrix}$$
for all $\varepsilon \neq 0$. -/
theorem kokotovic_differential_similarity_identity {n_r n_f : ℕ} {ε : ℝ} (hε : ε ≠ 0)
    (A : Matrix (Fin n_r) (Fin n_r) ℝ) (B : Matrix (Fin n_r) (Fin n_f) ℝ)
    (C : Matrix (Fin n_f) (Fin n_r) ℝ) (D : Matrix (Fin n_f) (Fin n_f) ℝ)
    (L L' : Matrix (Fin n_f) (Fin n_r) ℝ) (H H' : Matrix (Fin n_r) (Fin n_f) ℝ)
    (hL : ε • L' = D * L - C - ε • (L * (A - B * L)))
    (hH : -ε • H' = H * D - B + ε • (H * L * B) - ε • ((A - B * L) * H)) :
    block2x2Matrix (-ε • (H' * L + H * L')) (-ε • H') L' 0 * kokotovicTransform ε L H +
      kokotovicTransformInv ε L H * singularlyPerturbedMatrix ε A B C D *
        kokotovicTransform ε L H =
      kokotovicDecoupledMatrix ε A B D L := by
  have hεinv : ε⁻¹ * ε = 1 := inv_mul_cancel₀ hε
  have hL_eq : L' = ε⁻¹ • (D * L - C) - L * (A - B * L) := by
    have h1 := congrArg (ε⁻¹ • ·) hL
    rw [smul_smul, hεinv, one_smul, smul_sub, smul_smul, hεinv, one_smul] at h1
    exact h1
  have hH_eq : H' = ε⁻¹ • (B - H * D) - H * L * B + (A - B * L) * H := by
    have h1 := congrArg (fun M ↦ -(ε⁻¹ • M)) hH
    rw [← neg_smul, smul_smul, neg_mul_neg, hεinv, one_smul] at h1
    rw [h1]
    simp only [smul_sub, smul_add, smul_smul, hεinv, one_smul]
    abel
  simp only [kokotovicTransform, kokotovicTransformInv, singularlyPerturbedMatrix,
    kokotovicDecoupledMatrix, blockDiagMatrix_eq_block2x2, block2x2Matrix_mul, block2x2Matrix_add]
  congr 1
  · rw [hL_eq]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul, Matrix.mul_assoc]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul]
    field_simp
    ring
  · rw [hL_eq, hH_eq]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub, smul_smul, Matrix.mul_assoc]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul]
    field_simp
    ring
  · rw [hL_eq]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_neg,
      Matrix.zero_mul, Matrix.smul_mul, Matrix.mul_smul, smul_sub, Matrix.mul_assoc]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      Matrix.zero_apply, smul_eq_mul]
    field_simp
    ring
  · rw [hL_eq]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.zero_mul, Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul, Matrix.mul_assoc]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul]
    field_simp
    ring

private noncomputable def matrixMulBL {l m n : ℕ} :
    Matrix (Fin l) (Fin m) ℝ →L[ℝ] Matrix (Fin m) (Fin n) ℝ →L[ℝ] Matrix (Fin l) (Fin n) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ LinearMap.toContinuousLinearMap
        { toFun := fun B ↦ A * B
          map_add' := Matrix.mul_add A
          map_smul' := Matrix.mul_smul A }
      map_add' := fun A₁ A₂ ↦ ContinuousLinearMap.ext fun B ↦ Matrix.add_mul A₁ A₂ B
      map_smul' := fun c A ↦ ContinuousLinearMap.ext fun B ↦ Matrix.smul_mul c A B }

private noncomputable def block2x2CLM (n_r n_f : ℕ) :
    (Matrix (Fin n_r) (Fin n_r) ℝ × Matrix (Fin n_r) (Fin n_f) ℝ ×
      Matrix (Fin n_f) (Fin n_r) ℝ × Matrix (Fin n_f) (Fin n_f) ℝ) →L[ℝ]
    Matrix (Fin (n_r + n_f)) (Fin (n_r + n_f)) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q : Matrix (Fin n_r) (Fin n_r) ℝ × Matrix (Fin n_r) (Fin n_f) ℝ ×
          Matrix (Fin n_f) (Fin n_r) ℝ × Matrix (Fin n_f) (Fin n_f) ℝ ↦
        block2x2Matrix q.1 q.2.1 q.2.2.1 q.2.2.2
      map_add' := fun q₁ q₂ ↦ (block2x2Matrix_add q₁.1 q₂.1 q₁.2.1 q₂.2.1
        q₁.2.2.1 q₂.2.2.1 q₁.2.2.2 q₂.2.2.2).symm
      map_smul' := fun c q ↦ by
        ext i j
        simp only [block2x2Matrix, Matrix.smul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
          Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
        rcases finSumFinEquiv.symm i with a | a <;> rcases finSumFinEquiv.symm j with b | b <;>
          simp }

/-- Within-derivative of `ODE.block2x2Matrix` assembled from block within-derivatives on a set
`s`. -/
lemma hasDerivWithinAt_block2x2Matrix {n_r n_f : ℕ}
    {A : ℝ → Matrix (Fin n_r) (Fin n_r) ℝ} {A' : Matrix (Fin n_r) (Fin n_r) ℝ}
    {B : ℝ → Matrix (Fin n_r) (Fin n_f) ℝ} {B' : Matrix (Fin n_r) (Fin n_f) ℝ}
    {C : ℝ → Matrix (Fin n_f) (Fin n_r) ℝ} {C' : Matrix (Fin n_f) (Fin n_r) ℝ}
    {D : ℝ → Matrix (Fin n_f) (Fin n_f) ℝ} {D' : Matrix (Fin n_f) (Fin n_f) ℝ}
    {s : Set ℝ} {t : ℝ}
    (hA : HasDerivWithinAt A A' s t) (hB : HasDerivWithinAt B B' s t)
    (hC : HasDerivWithinAt C C' s t) (hD : HasDerivWithinAt D D' s t) :
    HasDerivWithinAt (fun r ↦ block2x2Matrix (A r) (B r) (C r) (D r))
      (block2x2Matrix A' B' C' D') s t := by
  have hprod : HasDerivWithinAt (fun r ↦ (A r, B r, C r, D r)) (A', B', C', D') s t :=
    hA.prodMk (hB.prodMk (hC.prodMk hD))
  exact (block2x2CLM n_r n_f).hasFDerivAt.comp_hasDerivWithinAt t hprod

/-- Within-derivative of `ODE.kokotovicTransformInv ε L H` on a set `s` from `L'` and `H'`. -/
theorem hasDerivWithinAt_kokotovicTransformInv {n_r n_f : ℕ} {ε : ℝ}
    {L L' : ℝ → Matrix (Fin n_f) (Fin n_r) ℝ}
    {H H' : ℝ → Matrix (Fin n_r) (Fin n_f) ℝ}
    {s : Set ℝ} {t : ℝ}
    (hL : HasDerivWithinAt L (L' t) s t) (hH : HasDerivWithinAt H (H' t) s t) :
    HasDerivWithinAt (fun r ↦ kokotovicTransformInv ε (L r) (H r))
      (block2x2Matrix (-ε • (H' t * L t + H t * L' t)) (-ε • H' t) (L' t) 0) s t := by
  have hHL : HasDerivWithinAt (fun r ↦ H r * L r) (H' t * L t + H t * L' t) s t := by
    have h0 := (matrixMulBL (l := n_r) (m := n_f) (n := n_r)).hasDerivWithinAt_of_bilinear hH hL
    rw [add_comm] at h0
    exact h0
  have h11 : HasDerivWithinAt (fun r ↦ 1 - ε • (H r * L r))
      (-ε • (H' t * L t + H t * L' t)) s t := by
    refine ((hasDerivWithinAt_const t s (1 : Matrix (Fin n_r) (Fin n_r) ℝ)).sub
      (hHL.const_smul ε)).congr_deriv ?_
    rw [zero_sub, neg_smul]
  have h12 : HasDerivWithinAt (fun r ↦ -ε • H r) (-ε • H' t) s t := by
    refine ((hH.const_smul ε).neg.congr (fun r _ ↦ ?_) ?_).congr_deriv ?_
    · exact neg_smul ε (H r)
    · exact neg_smul ε (H t)
    · exact (neg_smul ε (H' t)).symm
  have h22 : HasDerivWithinAt (fun _ : ℝ ↦ (1 : Matrix (Fin n_f) (Fin n_f) ℝ)) 0 s t :=
    hasDerivWithinAt_const t s 1
  exact hasDerivWithinAt_block2x2Matrix h11 h12 hL h22

/-- **Exact ODE Equivalence under Kokotović Triangular Decoupling on $[t_0, +\infty)$**:
when $L_\varepsilon(t), H_\varepsilon(t)$ satisfy the differential Sylvester equations on
$[t_0, +\infty)$ and $\varepsilon \neq 0$, a curve $\eta(t)$ solves the block-decoupled linear ODE
$\dot\eta(t) = \mathcal{A}_\varepsilon(t) \eta(t)$ on $[t_0, +\infty)$ if and only if
$y(t) = T_\varepsilon(t) \eta(t)$ solves the singularly perturbed system
$\dot y(t) = \mathcal{M}_\varepsilon(t) y(t)$ on $[t_0, +\infty)$. -/
theorem kokotovicDecoupled_hasDerivWithinAt_iff {n_r n_f : ℕ} {ε : ℝ} (hε : ε ≠ 0)
    {A : ℝ → Matrix (Fin n_r) (Fin n_r) ℝ}
    {B : ℝ → Matrix (Fin n_r) (Fin n_f) ℝ}
    {C : ℝ → Matrix (Fin n_f) (Fin n_r) ℝ}
    {D : ℝ → Matrix (Fin n_f) (Fin n_f) ℝ}
    {L L' : ℝ → Matrix (Fin n_f) (Fin n_r) ℝ}
    {H H' : ℝ → Matrix (Fin n_r) (Fin n_f) ℝ} {t₀ : ℝ}
    (hL_deriv : ∀ t ∈ Ici t₀, HasDerivWithinAt L (L' t) (Ici t₀) t)
    (hH_deriv : ∀ t ∈ Ici t₀, HasDerivWithinAt H (H' t) (Ici t₀) t)
    (hL_eq : ∀ t ∈ Ici t₀, ε • L' t = D t * L t - C t - ε • (L t * (A t - B t * L t)))
    (hH_eq : ∀ t ∈ Ici t₀, -ε • H' t =
      H t * D t - B t + ε • (H t * L t * B t) - ε • ((A t - B t * L t) * H t))
    (η : ℝ → EuclideanSpace ℝ (Fin (n_r + n_f))) :
    (∀ t ∈ Ici t₀, HasDerivWithinAt η
      (Matrix.toEuclideanLin
        (kokotovicDecoupledMatrix ε (A t) (B t) (D t) (L t)) (η t)) (Ici t₀) t) ↔
    (∀ t ∈ Ici t₀, HasDerivWithinAt
      (fun r ↦ Matrix.toEuclideanLin (kokotovicTransform ε (L r) (H r)) (η r))
      (Matrix.toEuclideanLin (singularlyPerturbedMatrix ε (A t) (B t) (C t) (D t))
        (Matrix.toEuclideanLin (kokotovicTransform ε (L t) (H t)) (η t))) (Ici t₀) t) := by
  let T : ℝ → Matrix (Fin (n_r + n_f)) (Fin (n_r + n_f)) ℝ :=
    fun r ↦ kokotovicTransform ε (L r) (H r)
  let Tinv : ℝ → Matrix (Fin (n_r + n_f)) (Fin (n_r + n_f)) ℝ :=
    fun r ↦ kokotovicTransformInv ε (L r) (H r)
  let T' : ℝ → Matrix (Fin (n_r + n_f)) (Fin (n_r + n_f)) ℝ :=
    fun r ↦ block2x2Matrix 0 (ε • H' r) (-L' r) (-ε • (L' r * H r + L r * H' r))
  let Tinv' : ℝ → Matrix (Fin (n_r + n_f)) (Fin (n_r + n_f)) ℝ :=
    fun r ↦ block2x2Matrix (-ε • (H' r * L r + H r * L' r)) (-ε • H' r) (L' r) 0
  let applyBL : Matrix (Fin (n_r + n_f)) (Fin (n_r + n_f)) ℝ →L[ℝ]
      EuclideanSpace ℝ (Fin (n_r + n_f)) →L[ℝ] EuclideanSpace ℝ (Fin (n_r + n_f)) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M : Matrix (Fin (n_r + n_f)) (Fin (n_r + n_f)) ℝ ↦
          LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)
        map_add' := fun M₁ M₂ ↦ ContinuousLinearMap.ext fun x ↦ by
          simp [map_add]
        map_smul' := fun c M ↦ ContinuousLinearMap.ext fun x ↦ by
          simp [map_smul] }
  have happly : ∀ M x, applyBL M x = Matrix.toEuclideanLin M x := fun _ _ ↦ rfl
  have hT_deriv : ∀ t ∈ Ici t₀, HasDerivWithinAt T (T' t) (Ici t₀) t := fun t ht ↦ by
    have hLH : HasDerivWithinAt (fun r ↦ L r * H r) (L' t * H t + L t * H' t) (Ici t₀) t := by
      have h0 := (matrixMulBL (l := n_f) (m := n_r) (n := n_f)).hasDerivWithinAt_of_bilinear
        (hL_deriv t ht) (hH_deriv t ht)
      rw [add_comm] at h0
      exact h0
    have h22 : HasDerivWithinAt (fun r ↦ 1 - ε • (L r * H r))
        (-ε • (L' t * H t + L t * H' t)) (Ici t₀) t := by
      refine ((hasDerivWithinAt_const t (Ici t₀) (1 : Matrix (Fin n_f) (Fin n_f) ℝ)).sub
        (hLH.const_smul ε)).congr_deriv ?_
      rw [zero_sub, neg_smul]
    exact hasDerivWithinAt_block2x2Matrix
      (hasDerivWithinAt_const t (Ici t₀) 1)
      ((hH_deriv t ht).const_smul ε)
      (hL_deriv t ht).neg
      h22
  have hTinv_deriv : ∀ t ∈ Ici t₀, HasDerivWithinAt Tinv (Tinv' t) (Ici t₀) t := fun t ht ↦
    hasDerivWithinAt_kokotovicTransformInv (hL_deriv t ht) (hH_deriv t ht)
  have hmulVec : ∀ (P Q : Matrix (Fin (n_r + n_f)) (Fin (n_r + n_f)) ℝ)
      (x : EuclideanSpace ℝ (Fin (n_r + n_f))),
      Matrix.toEuclideanLin (P * Q) x =
        Matrix.toEuclideanLin P (Matrix.toEuclideanLin Q x) := fun P Q x ↦ by
    ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  refine ⟨fun hη t ht ↦ ?_, fun hy t ht ↦ ?_⟩
  · have hstep := applyBL.hasDerivWithinAt_of_bilinear (hT_deriv t ht) (hη t ht)
    refine hstep.congr_deriv ?_
    rw [happly, happly, add_comm ((Matrix.toEuclideanLin (T t)) _)]
    have hsim := kokotovic_differential_similarity_identity hε (A t) (B t) (C t) (D t)
      (L t) (L' t) (H t) (H' t) (hL_eq t ht) (hH_eq t ht)
    have hprod_deriv : Tinv' t * T t + Tinv t * T' t = 0 := by
      have hd : HasDerivWithinAt (fun r ↦ Tinv r * T r) (Tinv' t * T t + Tinv t * T' t)
          (Ici t₀) t := by
        have h0 := (matrixMulBL (l := n_r + n_f) (m := n_r + n_f)
          (n := n_r + n_f)).hasDerivWithinAt_of_bilinear (hTinv_deriv t ht) (hT_deriv t ht)
        have hBL : ∀ P Q : Matrix (Fin (n_r + n_f)) (Fin (n_r + n_f)) ℝ,
            matrixMulBL P Q = P * Q := fun _ _ ↦ rfl
        rw [hBL, hBL, add_comm ((Tinv t) * _)] at h0
        exact h0
      have hconst : (fun r ↦ Tinv r * T r) = fun _ ↦ 1 :=
        funext fun r ↦ kokotovicTransformInv_mul ε (L r) (H r)
      rw [hconst] at hd
      exact ContinuousLinearMap.toSpanSingleton_inj.mp
        ((uniqueDiffOn_Ici t₀).eq ht hd
          (hasDerivWithinAt_const t (Ici t₀) (1 : Matrix (Fin (n_r + n_f)) (Fin (n_r + n_f)) ℝ)))
    have hmat_eq : T' t + T t * kokotovicDecoupledMatrix ε (A t) (B t) (D t) (L t) =
        singularlyPerturbedMatrix ε (A t) (B t) (C t) (D t) * T t := by
      have hsub : Tinv' t * T t = -(Tinv t * T' t) := eq_neg_of_add_eq_zero_left hprod_deriv
      have hmul := congrArg (T t * ·) hsim
      have hTT : kokotovicTransform ε (L t) (H t) * kokotovicTransformInv ε (L t) (H t) = 1 :=
        kokotovicTransform_mul_inv ε (L t) (H t)
      change T t * (Tinv' t * T t + Tinv t * singularlyPerturbedMatrix ε (A t) (B t) (C t) (D t) *
        T t) = T t * kokotovicDecoupledMatrix ε (A t) (B t) (D t) (L t) at hmul
      rw [← hmul, hsub]
      simp only [Matrix.mul_add, Matrix.mul_neg, ← Matrix.mul_assoc]
      change T' t + (-(T t * Tinv t * T' t) +
        T t * Tinv t * singularlyPerturbedMatrix ε (A t) (B t) (C t) (D t) * T t) =
        singularlyPerturbedMatrix ε (A t) (B t) (C t) (D t) * T t
      have hTT' : T t * Tinv t = 1 := hTT
      rw [hTT', Matrix.one_mul, Matrix.one_mul]
      abel
    rw [← hmulVec, ← hmulVec, ← LinearMap.add_apply, ← map_add, hmat_eq, hmulVec]
  · have hη_eq : η = fun r ↦ Matrix.toEuclideanLin (Tinv r)
        (Matrix.toEuclideanLin (T r) (η r)) := by
      funext r
      rw [← hmulVec, kokotovicTransformInv_mul ε (L r) (H r)]
      ext i; simp
    have hd : HasDerivWithinAt (fun r ↦ Matrix.toEuclideanLin (Tinv r)
          (Matrix.toEuclideanLin (T r) (η r)))
        (Matrix.toEuclideanLin (kokotovicDecoupledMatrix ε (A t) (B t) (D t) (L t)) (η t))
        (Ici t₀) t := by
      refine (applyBL.hasDerivWithinAt_of_bilinear (hTinv_deriv t ht) (hy t ht)).congr_deriv ?_
      rw [happly, happly, add_comm ((Matrix.toEuclideanLin (Tinv t)) _)]
      have hsim := kokotovic_differential_similarity_identity hε (A t) (B t) (C t) (D t)
        (L t) (L' t) (H t) (H' t) (hL_eq t ht) (hH_eq t ht)
      rw [← hmulVec, ← hmulVec, ← hmulVec, ← LinearMap.add_apply, ← map_add, hsim]
    rw [← hη_eq] at hd
    exact hd

end KokotovicAlgebra

end ODE
