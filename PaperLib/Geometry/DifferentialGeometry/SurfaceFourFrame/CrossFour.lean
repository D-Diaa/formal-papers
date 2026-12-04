module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FinCases

/-!
# Four-Dimensional Determinant and Ternary Cross Product

This module develops the determinant `det4` and ternary cross product `cross4` on
`EuclideanSpace ℝ (Fin 4)` (`ℝ⁴`):

1. **`det4`**: the `4 × 4` row determinant, with multilinearity (`det4_add_*`, `det4_smul_*`,
   `det4_zero_*`), alternation (`det4_self_*`, `det4_swap_*`), normalization on the standard
   basis `EuclideanSpace.basisFun (Fin 4) ℝ` (`det4_basisFun`), and `Matrix` scaling
   (`det4_mulVec`).
2. **`cross4`**: the `3 × 3` cofactor ternary cross product characterized by the duality
   `⟪cross4 v₀ v₁ v₂, w⟫ = det4 v₀ v₁ v₂ w` (`inner_cross4_right`), orthogonality to each
   argument, multilinearity and antisymmetry, unit norm and unit determinant on orthonormal triples
   (`norm_cross4_eq_one`, `det4_cross4_eq_one`, `orthonormal_cross4`), and `ContDiffOn`
   regularity (`contDiffOn_cross4`).

## Main declarations

- `DifferentialGeometry.SurfaceFour.det4`, `DifferentialGeometry.SurfaceFour.det4_def`,
  `DifferentialGeometry.SurfaceFour.det4_basisFun`, `DifferentialGeometry.SurfaceFour.det4_mulVec`.
- `DifferentialGeometry.SurfaceFour.cross4`, `DifferentialGeometry.SurfaceFour.cross4_def`,
  `DifferentialGeometry.SurfaceFour.inner_cross4_right`,
  `DifferentialGeometry.SurfaceFour.norm_cross4_eq_one`,
  `DifferentialGeometry.SurfaceFour.det4_cross4_eq_one`,
  `DifferentialGeometry.SurfaceFour.orthonormal_cross4`,
  `DifferentialGeometry.SurfaceFour.contDiffOn_cross4`.
-/

@[expose] public section

open Matrix WithLp
open scoped RealInnerProductSpace

noncomputable section

namespace DifferentialGeometry.SurfaceFour

local notation "ℝ⁴" => EuclideanSpace ℝ (Fin 4)

private def rowMat4 (v₀ v₁ v₂ v₃ : ℝ⁴) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j : Fin 4 ↦ match i with | 0 => v₀ j | 1 => v₁ j | 2 => v₂ j | 3 => v₃ j

/-- Determinant of the `4 × 4` matrix with rows `v₀, v₁, v₂, v₃ : EuclideanSpace ℝ (Fin 4)`. -/
def det4 (v₀ v₁ v₂ v₃ : ℝ⁴) : ℝ :=
  Matrix.det (Matrix.of fun i j : Fin 4 ↦ match i with
    | 0 => v₀ j | 1 => v₁ j | 2 => v₂ j | 3 => v₃ j)

/-- Definitional unfolding of `det4`. -/
theorem det4_def (v₀ v₁ v₂ v₃ : ℝ⁴) :
    det4 v₀ v₁ v₂ v₃ = Matrix.det (Matrix.of fun i j : Fin 4 ↦ match i with
      | 0 => v₀ j | 1 => v₁ j | 2 => v₂ j | 3 => v₃ j) := rfl

private lemma det4_add_aux {M M₁₂ M₁ M₂ : Matrix (Fin 4) (Fin 4) ℝ} {k : Fin 4}
    {u v : Fin 4 → ℝ} (h12 : M₁₂ = M.updateRow k (u + v))
    (h1 : M₁ = M.updateRow k u) (h2 : M₂ = M.updateRow k v) :
    M₁₂.det = M₁.det + M₂.det := by
  rw [h12, h1, h2, Matrix.det_updateRow_add]

private lemma det4_smul_aux {M M₁ : Matrix (Fin 4) (Fin 4) ℝ} {k : Fin 4}
    {c : ℝ} {u : Fin 4 → ℝ} (h1 : M₁ = M.updateRow k (c • u)) (h0 : M = M.updateRow k u) :
    M₁.det = c * M.det := by
  rw [h1, Matrix.det_updateRow_smul]; conv_rhs => rw [h0]

private lemma det4_swap_aux {M₁ M₂ : Matrix (Fin 4) (Fin 4) ℝ} {i j : Fin 4} (hij : i ≠ j)
    (h : M₁ = M₂.submatrix (Equiv.swap i j) id) : M₁.det = -M₂.det := by
  rw [h, Matrix.det_permute, Equiv.Perm.sign_swap hij]; simp

/-- Additivity of `det4` in the 0-th slot. -/
theorem det4_add_zero (u v v₁ v₂ v₃ : ℝ⁴) :
    det4 (u + v) v₁ v₂ v₃ = det4 u v₁ v₂ v₃ + det4 v v₁ v₂ v₃ :=
  det4_add_aux (M := rowMat4 0 v₁ v₂ v₃) (k := 0) (u := ofLp u) (v := ofLp v)
    (by ext i j; fin_cases i <;> rfl) (by ext i j; fin_cases i <;> rfl)
    (by ext i j; fin_cases i <;> rfl)

/-- Additivity of `det4` in the 1-st slot. -/
theorem det4_add_one (v₀ u v v₂ v₃ : ℝ⁴) :
    det4 v₀ (u + v) v₂ v₃ = det4 v₀ u v₂ v₃ + det4 v₀ v v₂ v₃ :=
  det4_add_aux (M := rowMat4 v₀ 0 v₂ v₃) (k := 1) (u := ofLp u) (v := ofLp v)
    (by ext i j; fin_cases i <;> rfl) (by ext i j; fin_cases i <;> rfl)
    (by ext i j; fin_cases i <;> rfl)

/-- Additivity of `det4` in the 2-nd slot. -/
theorem det4_add_two (v₀ v₁ u v v₃ : ℝ⁴) :
    det4 v₀ v₁ (u + v) v₃ = det4 v₀ v₁ u v₃ + det4 v₀ v₁ v v₃ :=
  det4_add_aux (M := rowMat4 v₀ v₁ 0 v₃) (k := 2) (u := ofLp u) (v := ofLp v)
    (by ext i j; fin_cases i <;> rfl) (by ext i j; fin_cases i <;> rfl)
    (by ext i j; fin_cases i <;> rfl)

/-- Additivity of `det4` in the 3-rd slot. -/
theorem det4_add_three (v₀ v₁ v₂ u v : ℝ⁴) :
    det4 v₀ v₁ v₂ (u + v) = det4 v₀ v₁ v₂ u + det4 v₀ v₁ v₂ v :=
  det4_add_aux (M := rowMat4 v₀ v₁ v₂ 0) (k := 3) (u := ofLp u) (v := ofLp v)
    (by ext i j; fin_cases i <;> rfl) (by ext i j; fin_cases i <;> rfl)
    (by ext i j; fin_cases i <;> rfl)

@[simp] theorem det4_smul_zero (c : ℝ) (v₀ v₁ v₂ v₃ : ℝ⁴) :
    det4 (c • v₀) v₁ v₂ v₃ = c * det4 v₀ v₁ v₂ v₃ :=
  det4_smul_aux (M := rowMat4 v₀ v₁ v₂ v₃) (k := 0) (c := c) (u := ofLp v₀)
    (by ext i j; fin_cases i <;> rfl) (by ext i j; fin_cases i <;> rfl)

@[simp] theorem det4_smul_one (c : ℝ) (v₀ v₁ v₂ v₃ : ℝ⁴) :
    det4 v₀ (c • v₁) v₂ v₃ = c * det4 v₀ v₁ v₂ v₃ :=
  det4_smul_aux (M := rowMat4 v₀ v₁ v₂ v₃) (k := 1) (c := c) (u := ofLp v₁)
    (by ext i j; fin_cases i <;> rfl) (by ext i j; fin_cases i <;> rfl)

@[simp] theorem det4_smul_two (c : ℝ) (v₀ v₁ v₂ v₃ : ℝ⁴) :
    det4 v₀ v₁ (c • v₂) v₃ = c * det4 v₀ v₁ v₂ v₃ :=
  det4_smul_aux (M := rowMat4 v₀ v₁ v₂ v₃) (k := 2) (c := c) (u := ofLp v₂)
    (by ext i j; fin_cases i <;> rfl) (by ext i j; fin_cases i <;> rfl)

@[simp] theorem det4_smul_three (c : ℝ) (v₀ v₁ v₂ v₃ : ℝ⁴) :
    det4 v₀ v₁ v₂ (c • v₃) = c * det4 v₀ v₁ v₂ v₃ :=
  det4_smul_aux (M := rowMat4 v₀ v₁ v₂ v₃) (k := 3) (c := c) (u := ofLp v₃)
    (by ext i j; fin_cases i <;> rfl) (by ext i j; fin_cases i <;> rfl)

@[simp] theorem det4_zero_zero (v₁ v₂ v₃ : ℝ⁴) : det4 0 v₁ v₂ v₃ = 0 := by
  simpa using det4_smul_zero 0 0 v₁ v₂ v₃

@[simp] theorem det4_zero_one (v₀ v₂ v₃ : ℝ⁴) : det4 v₀ 0 v₂ v₃ = 0 := by
  simpa using det4_smul_one 0 v₀ 0 v₂ v₃

@[simp] theorem det4_zero_two (v₀ v₁ v₃ : ℝ⁴) : det4 v₀ v₁ 0 v₃ = 0 := by
  simpa using det4_smul_two 0 v₀ v₁ 0 v₃

@[simp] theorem det4_zero_three (v₀ v₁ v₂ : ℝ⁴) : det4 v₀ v₁ v₂ 0 = 0 := by
  simpa using det4_smul_three 0 v₀ v₁ v₂ 0

@[simp] theorem det4_self_zero_one (v v₂ v₃ : ℝ⁴) : det4 v v v₂ v₃ = 0 :=
  Matrix.det_zero_of_row_eq (i := 0) (j := 1) (by decide) rfl

@[simp] theorem det4_self_zero_two (v v₁ v₃ : ℝ⁴) : det4 v v₁ v v₃ = 0 :=
  Matrix.det_zero_of_row_eq (i := 0) (j := 2) (by decide) rfl

@[simp] theorem det4_self_zero_three (v v₁ v₂ : ℝ⁴) : det4 v v₁ v₂ v = 0 :=
  Matrix.det_zero_of_row_eq (i := 0) (j := 3) (by decide) rfl

@[simp] theorem det4_self_one_two (v₀ v v₃ : ℝ⁴) : det4 v₀ v v v₃ = 0 :=
  Matrix.det_zero_of_row_eq (i := 1) (j := 2) (by decide) rfl

@[simp] theorem det4_self_one_three (v₀ v v₂ : ℝ⁴) : det4 v₀ v v₂ v = 0 :=
  Matrix.det_zero_of_row_eq (i := 1) (j := 3) (by decide) rfl

@[simp] theorem det4_self_two_three (v₀ v₁ v : ℝ⁴) : det4 v₀ v₁ v v = 0 :=
  Matrix.det_zero_of_row_eq (i := 2) (j := 3) (by decide) rfl

theorem det4_swap_zero_one (v₀ v₁ v₂ v₃ : ℝ⁴) : det4 v₁ v₀ v₂ v₃ = -det4 v₀ v₁ v₂ v₃ :=
  det4_swap_aux (i := 0) (j := 1) (by decide) (by ext i j; fin_cases i <;> rfl)

theorem det4_swap_zero_two (v₀ v₁ v₂ v₃ : ℝ⁴) : det4 v₂ v₁ v₀ v₃ = -det4 v₀ v₁ v₂ v₃ :=
  det4_swap_aux (i := 0) (j := 2) (by decide) (by ext i j; fin_cases i <;> rfl)

theorem det4_swap_zero_three (v₀ v₁ v₂ v₃ : ℝ⁴) : det4 v₃ v₁ v₂ v₀ = -det4 v₀ v₁ v₂ v₃ :=
  det4_swap_aux (i := 0) (j := 3) (by decide) (by ext i j; fin_cases i <;> rfl)

theorem det4_swap_one_two (v₀ v₁ v₂ v₃ : ℝ⁴) : det4 v₀ v₂ v₁ v₃ = -det4 v₀ v₁ v₂ v₃ :=
  det4_swap_aux (i := 1) (j := 2) (by decide) (by ext i j; fin_cases i <;> rfl)

theorem det4_swap_one_three (v₀ v₁ v₂ v₃ : ℝ⁴) : det4 v₀ v₃ v₂ v₁ = -det4 v₀ v₁ v₂ v₃ :=
  det4_swap_aux (i := 1) (j := 3) (by decide) (by ext i j; fin_cases i <;> rfl)

theorem det4_swap_two_three (v₀ v₁ v₂ v₃ : ℝ⁴) : det4 v₀ v₁ v₃ v₂ = -det4 v₀ v₁ v₂ v₃ :=
  det4_swap_aux (i := 2) (j := 3) (by decide) (by ext i j; fin_cases i <;> rfl)

/-- `det4` evaluates to `1` on `EuclideanSpace.single i 1`. -/
@[simp]
theorem det4_single :
    det4 (EuclideanSpace.single (0 : Fin 4) (1 : ℝ))
      (EuclideanSpace.single (1 : Fin 4) (1 : ℝ))
      (EuclideanSpace.single (2 : Fin 4) (1 : ℝ))
      (EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) = 1 := by
  have h : rowMat4 (EuclideanSpace.single (0 : Fin 4) (1 : ℝ))
      (EuclideanSpace.single (1 : Fin 4) (1 : ℝ))
      (EuclideanSpace.single (2 : Fin 4) (1 : ℝ))
      (EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [rowMat4]
  change (rowMat4 _ _ _ _).det = 1; rw [h, Matrix.det_one]

/-- `det4` evaluates to `1` on `EuclideanSpace.basisFun (Fin 4) ℝ`. -/
theorem det4_basisFun :
    det4 (EuclideanSpace.basisFun (Fin 4) ℝ 0) (EuclideanSpace.basisFun (Fin 4) ℝ 1)
      (EuclideanSpace.basisFun (Fin 4) ℝ 2) (EuclideanSpace.basisFun (Fin 4) ℝ 3) = 1 := by
  simpa only [EuclideanSpace.basisFun_apply] using det4_single

/-- `det4` scales by `A.det` under `A : Matrix (Fin 4) (Fin 4) ℝ`. -/
theorem det4_mulVec (A : Matrix (Fin 4) (Fin 4) ℝ) (v₀ v₁ v₂ v₃ : ℝ⁴) :
    det4 (toLp 2 (A *ᵥ ofLp v₀)) (toLp 2 (A *ᵥ ofLp v₁))
      (toLp 2 (A *ᵥ ofLp v₂)) (toLp 2 (A *ᵥ ofLp v₃)) = A.det * det4 v₀ v₁ v₂ v₃ := by
  have h : rowMat4 (toLp 2 (A *ᵥ ofLp v₀)) (toLp 2 (A *ᵥ ofLp v₁))
      (toLp 2 (A *ᵥ ofLp v₂)) (toLp 2 (A *ᵥ ofLp v₃)) = rowMat4 v₀ v₁ v₂ v₃ * Aᵀ := by
    ext i j; fin_cases i <;> simp [rowMat4, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  change (rowMat4 _ _ _ _).det = _; rw [h, Matrix.det_mul, Matrix.det_transpose, mul_comm]; rfl

/-- Ternary cross product on `EuclideanSpace ℝ (Fin 4)` via `3 × 3` cofactors so that
`⟪cross4 v₀ v₁ v₂, w⟫ = det4 v₀ v₁ v₂ w`. -/
def cross4 (v₀ v₁ v₂ : ℝ⁴) : ℝ⁴ :=
  toLp 2 fun j : Fin 4 ↦
    (-1 : ℝ) ^ (3 + (j : ℕ)) *
      Matrix.det (Matrix.of fun k l : Fin 3 ↦
        (match k with | 0 => v₀ | 1 => v₁ | 2 => v₂) (j.succAbove l))

theorem cross4_def (v₀ v₁ v₂ : ℝ⁴) :
    cross4 v₀ v₁ v₂ = toLp 2 fun j : Fin 4 ↦ (-1 : ℝ) ^ (3 + (j : ℕ)) *
      Matrix.det (Matrix.of fun k l : Fin 3 ↦
        (match k with | 0 => v₀ | 1 => v₁ | 2 => v₂) (j.succAbove l)) := rfl

@[simp] theorem cross4_apply (v₀ v₁ v₂ : ℝ⁴) (j : Fin 4) :
    cross4 v₀ v₁ v₂ j = (-1 : ℝ) ^ (3 + (j : ℕ)) *
      Matrix.det (Matrix.of fun k l : Fin 3 ↦
        (match k with | 0 => v₀ | 1 => v₁ | 2 => v₂) (j.succAbove l)) := rfl

/-- **Defining duality of `cross4`**: `⟪cross4 v₀ v₁ v₂, w⟫ = det4 v₀ v₁ v₂ w`. -/
theorem inner_cross4_right (v₀ v₁ v₂ w : ℝ⁴) :
    ⟪cross4 v₀ v₁ v₂, w⟫ = det4 v₀ v₁ v₂ w := by
  change _ = (rowMat4 v₀ v₁ v₂ w).det
  rw [Matrix.det_succ_row (rowMat4 v₀ v₁ v₂ w) 3, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsub : (rowMat4 v₀ v₁ v₂ w).submatrix (3 : Fin 4).succAbove j.succAbove =
      Matrix.of fun k l : Fin 3 ↦
        (match k with | 0 => v₀ | 1 => v₁ | 2 => v₂) (j.succAbove l) := by
    ext k l; fin_cases k <;> rfl
  have hrow3 : rowMat4 v₀ v₁ v₂ w 3 j = w j := rfl
  have h3val : ((3 : Fin 4) : ℕ) = 3 := rfl
  simp only [hsub, hrow3, cross4_apply, h3val, pow_add]; ring

theorem inner_right_cross4 (w v₀ v₁ v₂ : ℝ⁴) :
    ⟪w, cross4 v₀ v₁ v₂⟫ = det4 v₀ v₁ v₂ w := by
  rw [real_inner_comm, inner_cross4_right]

@[simp] theorem inner_cross4_zero (v₀ v₁ v₂ : ℝ⁴) : ⟪cross4 v₀ v₁ v₂, v₀⟫ = 0 := by
  rw [inner_cross4_right, det4_self_zero_three]

@[simp] theorem inner_cross4_one (v₀ v₁ v₂ : ℝ⁴) : ⟪cross4 v₀ v₁ v₂, v₁⟫ = 0 := by
  rw [inner_cross4_right, det4_self_one_three]

@[simp] theorem inner_cross4_two (v₀ v₁ v₂ : ℝ⁴) : ⟪cross4 v₀ v₁ v₂, v₂⟫ = 0 := by
  rw [inner_cross4_right, det4_self_two_three]

@[simp] theorem inner_zero_cross4 (v₀ v₁ v₂ : ℝ⁴) : ⟪v₀, cross4 v₀ v₁ v₂⟫ = 0 := by
  rw [real_inner_comm, inner_cross4_zero]

@[simp] theorem inner_one_cross4 (v₀ v₁ v₂ : ℝ⁴) : ⟪v₁, cross4 v₀ v₁ v₂⟫ = 0 := by
  rw [real_inner_comm, inner_cross4_one]

@[simp] theorem inner_two_cross4 (v₀ v₁ v₂ : ℝ⁴) : ⟪v₂, cross4 v₀ v₁ v₂⟫ = 0 := by
  rw [real_inner_comm, inner_cross4_two]

@[simp] theorem cross4_smul_zero (c : ℝ) (v₀ v₁ v₂ : ℝ⁴) :
    cross4 (c • v₀) v₁ v₂ = c • cross4 v₀ v₁ v₂ := by
  refine ext_inner_right ℝ fun w ↦ ?_
  simp [inner_cross4_right, real_inner_smul_left]

@[simp] theorem cross4_smul_one (c : ℝ) (v₀ v₁ v₂ : ℝ⁴) :
    cross4 v₀ (c • v₁) v₂ = c • cross4 v₀ v₁ v₂ := by
  refine ext_inner_right ℝ fun w ↦ ?_
  simp [inner_cross4_right, real_inner_smul_left]

@[simp] theorem cross4_smul_two (c : ℝ) (v₀ v₁ v₂ : ℝ⁴) :
    cross4 v₀ v₁ (c • v₂) = c • cross4 v₀ v₁ v₂ := by
  refine ext_inner_right ℝ fun w ↦ ?_
  simp [inner_cross4_right, real_inner_smul_left]

@[simp] theorem cross4_self_zero_one (v v₂ : ℝ⁴) : cross4 v v v₂ = 0 :=
  ext_inner_right ℝ fun w ↦ by simp [inner_cross4_right]

@[simp] theorem cross4_self_zero_two (v v₁ : ℝ⁴) : cross4 v v₁ v = 0 :=
  ext_inner_right ℝ fun w ↦ by simp [inner_cross4_right]

@[simp] theorem cross4_self_one_two (v₀ v : ℝ⁴) : cross4 v₀ v v = 0 :=
  ext_inner_right ℝ fun w ↦ by simp [inner_cross4_right]

/-- `cross4` sends `(e₀, e₁, e₂)` to `e₃` on `EuclideanSpace.single`. -/
@[simp]
theorem cross4_single :
    cross4 (EuclideanSpace.single (0 : Fin 4) (1 : ℝ))
      (EuclideanSpace.single (1 : Fin 4) (1 : ℝ))
      (EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) =
        EuclideanSpace.single (3 : Fin 4) (1 : ℝ) := by
  ext j; fin_cases j <;>
    simp [cross4_apply, Matrix.det_fin_three, Fin.succAbove]
  norm_num

/-- `cross4` sends `(e₀, e₁, e₂)` to `e₃` on `EuclideanSpace.basisFun`. -/
theorem cross4_basisFun :
    cross4 (EuclideanSpace.basisFun (Fin 4) ℝ 0) (EuclideanSpace.basisFun (Fin 4) ℝ 1)
      (EuclideanSpace.basisFun (Fin 4) ℝ 2) = EuclideanSpace.basisFun (Fin 4) ℝ 3 := by
  simpa only [EuclideanSpace.basisFun_apply] using cross4_single

theorem det4_cross4_self (v₀ v₁ v₂ : ℝ⁴) :
    det4 v₀ v₁ v₂ (cross4 v₀ v₁ v₂) = ‖cross4 v₀ v₁ v₂‖ ^ 2 := by
  rw [← inner_cross4_right, real_inner_self_eq_norm_sq]

private lemma orthonormal_fin4_of_triple {v₀ v₁ v₂ w : ℝ⁴} (hv : Orthonormal ℝ ![v₀, v₁, v₂])
    (hw : ‖w‖ = 1) (h0 : ⟪v₀, w⟫ = 0) (h1 : ⟪v₁, w⟫ = 0) (h2 : ⟪v₂, w⟫ = 0) :
    Orthonormal ℝ ![v₀, v₁, v₂, w] := by
  have h01 : ⟪v₀, v₁⟫ = 0 := hv.2 (by decide : (0 : Fin 3) ≠ 1)
  have h02 : ⟪v₀, v₂⟫ = 0 := hv.2 (by decide : (0 : Fin 3) ≠ 2)
  have h12 : ⟪v₁, v₂⟫ = 0 := hv.2 (by decide : (1 : Fin 3) ≠ 2)
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i
    · exact hv.1 0
    · exact hv.1 1
    · exact hv.1 2
    · exact hw
  · fin_cases i <;> fin_cases j <;> dsimp
    all_goals first
      | exact absurd rfl hij
      | exact h01
      | exact h02
      | exact h12
      | exact h0
      | exact h1
      | exact h2
      | (rw [real_inner_comm]; exact h01)
      | (rw [real_inner_comm]; exact h02)
      | (rw [real_inner_comm]; exact h12)
      | (rw [real_inner_comm]; exact h0)
      | (rw [real_inner_comm]; exact h1)
      | (rw [real_inner_comm]; exact h2)

/-- For an orthonormal triple `v₀, v₁, v₂` in `ℝ⁴`, `cross4 v₀ v₁ v₂` has unit norm. -/
theorem norm_cross4_eq_one {v₀ v₁ v₂ : ℝ⁴} (hv : Orthonormal ℝ ![v₀, v₁, v₂]) :
    ‖cross4 v₀ v₁ v₂‖ = 1 := by
  classical
  let S : Submodule ℝ ℝ⁴ := Submodule.span ℝ (Set.range (![v₀, v₁, v₂] : Fin 3 → ℝ⁴))
  have hS_dim : Module.finrank ℝ S = 3 := by
    simpa [S] using finrank_span_eq_card hv.linearIndependent
  have h4 : Module.finrank ℝ ℝ⁴ = 4 := finrank_euclideanSpace_fin
  have horth_dim : Module.finrank ℝ Sᗮ = 1 := by
    have hsum := S.finrank_add_finrank_orthogonal; omega
  have hnt : Nontrivial Sᗮ := Module.nontrivial_of_finrank_pos (horth_dim ▸ Nat.one_pos)
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : Sᗮ)
  let u : ℝ⁴ := ‖(u₀ : ℝ⁴)‖⁻¹ • (u₀ : ℝ⁴)
  have hu_norm : ‖u‖ = 1 := norm_smul_inv_norm fun h ↦ hu₀ (Subtype.ext h)
  have huv : ∀ i : Fin 3, ⟪![v₀, v₁, v₂] i, u⟫ = 0 := fun i ↦
    (Submodule.mem_orthogonal S u).mp (Submodule.smul_mem _ _ u₀.2) _
      (Submodule.subset_span ⟨i, rfl⟩)
  have hu_on : Orthonormal ℝ ![v₀, v₁, v₂, u] :=
    orthonormal_fin4_of_triple hv hu_norm (huv 0) (huv 1) (huv 2)
  let B : OrthonormalBasis (Fin 4) ℝ ℝ⁴ :=
    (basisOfOrthonormalOfCardEqFinrank hu_on (by simp)).toOrthonormalBasis
      (by rwa [coe_basisOfOrthonormalOfCardEqFinrank])
  have hM : rowMat4 v₀ v₁ v₂ u * (rowMat4 v₀ v₁ v₂ u)ᵀ = 1 := by
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
    have hdot : (∑ k : Fin 4, rowMat4 v₀ v₁ v₂ u i k * (rowMat4 v₀ v₁ v₂ u)ᵀ k j) =
        ⟪![v₀, v₁, v₂, u] i, ![v₀, v₁, v₂, u] j⟫ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      fin_cases i <;> fin_cases j <;> exact mul_comm _ _
    rw [hdot, (orthonormal_iff_ite.mp hu_on) i j]
  have hdet_sq : det4 v₀ v₁ v₂ u ^ 2 = 1 := by
    have hdet := congrArg Matrix.det hM
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at hdet
    exact hdet
  have hc_repr : cross4 v₀ v₁ v₂ = (det4 v₀ v₁ v₂ u) • u := by
    have hB := (B.sum_repr' (cross4 v₀ v₁ v₂)).symm
    have hBk : ∀ k : Fin 4, B k = ![v₀, v₁, v₂, u] k := fun k ↦ by
      dsimp [B]; rw [Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]
    rw [Fin.sum_univ_four, hBk 0, hBk 1, hBk 2, hBk 3] at hB
    simpa [inner_zero_cross4, inner_one_cross4, inner_two_cross4, inner_right_cross4] using hB
  have hnorm_sq : ‖cross4 v₀ v₁ v₂‖ ^ 2 = 1 := by
    rw [hc_repr, norm_smul, Real.norm_eq_abs, hu_norm, mul_one, sq_abs, hdet_sq]
  nlinarith [norm_nonneg (cross4 v₀ v₁ v₂)]

/-- For an orthonormal triple `v₀, v₁, v₂` in `ℝ⁴`, `det4 v₀ v₁ v₂ (cross4 v₀ v₁ v₂) = 1`. -/
theorem det4_cross4_eq_one {v₀ v₁ v₂ : ℝ⁴} (hv : Orthonormal ℝ ![v₀, v₁, v₂]) :
    det4 v₀ v₁ v₂ (cross4 v₀ v₁ v₂) = 1 := by
  rw [det4_cross4_self, norm_cross4_eq_one hv, one_pow]

/-- Completing an orthonormal triple `v₀, v₁, v₂` by `cross4 v₀ v₁ v₂` gives an orthonormal
4-frame. -/
theorem orthonormal_cross4 {v₀ v₁ v₂ : ℝ⁴} (hv : Orthonormal ℝ ![v₀, v₁, v₂]) :
    Orthonormal ℝ ![v₀, v₁, v₂, cross4 v₀ v₁ v₂] :=
  orthonormal_fin4_of_triple hv (norm_cross4_eq_one hv)
    (inner_zero_cross4 v₀ v₁ v₂) (inner_one_cross4 v₀ v₁ v₂) (inner_two_cross4 v₀ v₁ v₂)

/-- `cross4` preserves `ContDiffOn ℝ n` regularity. -/
theorem contDiffOn_cross4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {s : Set E} {v₀ v₁ v₂ : E → ℝ⁴}
    (h₀ : ContDiffOn ℝ n v₀ s) (h₁ : ContDiffOn ℝ n v₁ s) (h₂ : ContDiffOn ℝ n v₂ s) :
    ContDiffOn ℝ n (fun x ↦ cross4 (v₀ x) (v₁ x) (v₂ x)) s := by
  have hcoord : ∀ (f : E → ℝ⁴), ContDiffOn ℝ n f s → ∀ c : Fin 4,
      ContDiffOn ℝ n (fun x ↦ f x c) s := fun f hf c ↦
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 4 ↦ ℝ) c).contDiff.comp_contDiffOn hf
  have hpi : ContDiffOn ℝ n (fun x j ↦ cross4 (v₀ x) (v₁ x) (v₂ x) j) s := by
    rw [contDiffOn_pi]; intro j
    have heq : (fun x ↦ cross4 (v₀ x) (v₁ x) (v₂ x) j) = fun x ↦ (-1 : ℝ) ^ (3 + (j : ℕ)) *
        (v₀ x (j.succAbove 0) * v₁ x (j.succAbove 1) * v₂ x (j.succAbove 2) -
          v₀ x (j.succAbove 0) * v₁ x (j.succAbove 2) * v₂ x (j.succAbove 1) -
          v₀ x (j.succAbove 1) * v₁ x (j.succAbove 0) * v₂ x (j.succAbove 2) +
          v₀ x (j.succAbove 1) * v₁ x (j.succAbove 2) * v₂ x (j.succAbove 0) +
          v₀ x (j.succAbove 2) * v₁ x (j.succAbove 0) * v₂ x (j.succAbove 1) -
          v₀ x (j.succAbove 2) * v₁ x (j.succAbove 1) * v₂ x (j.succAbove 0)) := by
      funext x; simp [cross4_apply, Matrix.det_fin_three]
    rw [heq]
    have h0 := fun c ↦ hcoord v₀ h₀ (j.succAbove c)
    have h1 := fun c ↦ hcoord v₁ h₁ (j.succAbove c)
    have h2 := fun c ↦ hcoord v₂ h₂ (j.succAbove c)
    exact contDiffOn_const.mul ((((((h0 0).mul (h1 1)).mul (h2 2)).sub
      (((h0 0).mul (h1 2)).mul (h2 1))).sub (((h0 1).mul (h1 0)).mul (h2 2))).add
      (((h0 1).mul (h1 2)).mul (h2 0)) |>.add (((h0 2).mul (h1 0)).mul (h2 1)) |>.sub
      (((h0 2).mul (h1 1)).mul (h2 0)))
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 ↦ ℝ)).symm.contDiff.comp_contDiffOn hpi

end DifferentialGeometry.SurfaceFour

end
