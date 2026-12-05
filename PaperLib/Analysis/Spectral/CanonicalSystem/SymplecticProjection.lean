module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Symplectic Matrices and Rank-One Orthogonal Projections for Canonical Systems

This module establishes the finite-dimensional real and complex $2 \times 2$ symplectic matrix
algebra and rank-one orthogonal projection calculus underlying two-dimensional canonical
differential systems $J u'(x) = -z H(x) u(x)$:

1. **Symplectic, reflection, and real-lift matrices**:
   The canonical symplectic matrices `CanonicalSystem.symplecticJReal` and
   `CanonicalSystem.symplecticJ`, the reflection matrices `CanonicalSystem.signMatrixReal` and
   `CanonicalSystem.signMatrix`, entrywise lifting `CanonicalSystem.liftRealMatrix`, and
   $\mathrm{SL}(2)$ conjugation identities ($S^{-1} J = J S^{\mathsf{T}}$).
2. **Rank-one orthogonal projections**:
   The characterization `CanonicalSystem.IsRankOneProj`, angle parametrization
   `CanonicalSystem.angleProj`, vector parametrization `CanonicalSystem.orthProjVec`, nilpotent
   identities ($P J P = 0$, $(J P)^2 = 0$, $\det(I + c J P) = 1$), and $\mathrm{SL}(2, \mathbb{R})$
   conjugation (`CanonicalSystem.inv_mul_symplecticJReal_mul_orthProjVec_mul`).

## Main declarations

* `CanonicalSystem.symplecticJReal`, `CanonicalSystem.symplecticJ`,
  `CanonicalSystem.signMatrixReal`, `CanonicalSystem.signMatrix`,
  `CanonicalSystem.liftRealMatrix`
* `CanonicalSystem.inv_eq_symplecticJ_conj_of_det_eq_one`,
  `CanonicalSystem.inv_mul_symplecticJ_of_det_eq_one`,
  `CanonicalSystem.inv_mul_symplecticJReal_of_det_eq_one`
* `CanonicalSystem.IsRankOneProj`, `CanonicalSystem.angleProj`, `CanonicalSystem.orthProjVec`,
  `CanonicalSystem.isRankOneProj_iff_exists_angleProj`,
  `CanonicalSystem.isRankOneProj_iff_exists_orthProjVec`,
  `CanonicalSystem.orthProjVec_symplecticJReal_mulVec_add`,
  `CanonicalSystem.mul_symplecticJReal_mul_self_of_isRankOneProj`,
  `CanonicalSystem.det_one_add_smul_symplecticJ_mul_liftRealMatrix`,
  `CanonicalSystem.inv_mul_symplecticJReal_mul_orthProjVec_mul`
-/

public section

open Matrix

namespace CanonicalSystem

/-! ### Symplectic matrices, reflection matrices, and real-to-complex lifting -/

/-- The canonical real $2 \times 2$ symplectic matrix $\begin{pmatrix} 0 & -1 \\ 1 & 0
\end{pmatrix}$. -/
def symplecticJReal : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -1], ![1, 0]]

/-- The canonical complex $2 \times 2$ symplectic matrix $\begin{pmatrix} 0 & -1 \\ 1 & 0
\end{pmatrix}$. -/
def symplecticJ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, -1], ![1, 0]]

/-- The real $2 \times 2$ reflection matrix $\begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$. -/
def signMatrixReal : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, -1]]

/-- The complex $2 \times 2$ reflection matrix $\begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$. -/
def signMatrix : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, -1]]

theorem symplecticJReal_def : symplecticJReal = Matrix.of ![![0, -1], ![1, 0]] := by rfl

theorem symplecticJ_def : symplecticJ = Matrix.of ![![0, -1], ![1, 0]] := by rfl

theorem signMatrixReal_def : signMatrixReal = Matrix.of ![![1, 0], ![0, -1]] := by rfl

theorem signMatrix_def : signMatrix = Matrix.of ![![1, 0], ![0, -1]] := by rfl

@[simp, grind =] theorem symplecticJReal_zero_zero : symplecticJReal 0 0 = 0 := by rfl

@[simp, grind =] theorem symplecticJReal_zero_one : symplecticJReal 0 1 = -1 := by rfl

@[simp, grind =] theorem symplecticJReal_one_zero : symplecticJReal 1 0 = 1 := by rfl

@[simp, grind =] theorem symplecticJReal_one_one : symplecticJReal 1 1 = 0 := by rfl

@[simp, grind =] theorem symplecticJ_zero_zero : symplecticJ 0 0 = 0 := by rfl

@[simp, grind =] theorem symplecticJ_zero_one : symplecticJ 0 1 = -1 := by rfl

@[simp, grind =] theorem symplecticJ_one_zero : symplecticJ 1 0 = 1 := by rfl

@[simp, grind =] theorem symplecticJ_one_one : symplecticJ 1 1 = 0 := by rfl

@[simp, grind =] theorem signMatrixReal_zero_zero : signMatrixReal 0 0 = 1 := by rfl

@[simp, grind =] theorem signMatrixReal_zero_one : signMatrixReal 0 1 = 0 := by rfl

@[simp, grind =] theorem signMatrixReal_one_zero : signMatrixReal 1 0 = 0 := by rfl

@[simp, grind =] theorem signMatrixReal_one_one : signMatrixReal 1 1 = -1 := by rfl

@[simp, grind =] theorem signMatrix_zero_zero : signMatrix 0 0 = 1 := by rfl

@[simp, grind =] theorem signMatrix_zero_one : signMatrix 0 1 = 0 := by rfl

@[simp, grind =] theorem signMatrix_one_zero : signMatrix 1 0 = 0 := by rfl

@[simp, grind =] theorem signMatrix_one_one : signMatrix 1 1 = -1 := by rfl

@[simp, grind =] theorem coe_symplecticJReal_apply (i j : Fin 2) :
    (symplecticJReal i j : ℂ) = symplecticJ i j := by fin_cases i <;> fin_cases j <;> simp

@[simp, grind =] theorem coe_signMatrixReal_apply (i j : Fin 2) :
    (signMatrixReal i j : ℂ) = signMatrix i j := by fin_cases i <;> fin_cases j <;> simp

/-- Entrywise lift of a real $2 \times 2$ matrix to a complex $2 \times 2$ matrix. -/
def liftRealMatrix (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  M.map Complex.ofReal

theorem liftRealMatrix_def (M : Matrix (Fin 2) (Fin 2) ℝ) :
    liftRealMatrix M = M.map Complex.ofReal := by rfl

@[simp, grind =] theorem liftRealMatrix_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    liftRealMatrix M i j = (M i j : ℂ) := by rfl

/-- Real-to-complex matrix lifting is injective. -/
theorem liftRealMatrix_injective : Function.Injective liftRealMatrix := fun _ _ h ↦
  Matrix.ext fun i j ↦ Complex.ofReal_injective (congrFun₂ h i j)

@[simp, grind =] theorem liftRealMatrix_inj {A B : Matrix (Fin 2) (Fin 2) ℝ} :
    liftRealMatrix A = liftRealMatrix B ↔ A = B := liftRealMatrix_injective.eq_iff

@[simp, grind =] theorem liftRealMatrix_zero : liftRealMatrix 0 = 0 := by ext i j; simp

@[simp, grind =] theorem liftRealMatrix_one : liftRealMatrix 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp, grind =] theorem liftRealMatrix_add (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    liftRealMatrix (A + B) = liftRealMatrix A + liftRealMatrix B := by ext i j; simp

@[simp, grind =] theorem liftRealMatrix_neg (A : Matrix (Fin 2) (Fin 2) ℝ) :
    liftRealMatrix (-A) = -liftRealMatrix A := by ext i j; simp

@[simp, grind =] theorem liftRealMatrix_sub (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    liftRealMatrix (A - B) = liftRealMatrix A - liftRealMatrix B := by ext i j; simp

@[simp, grind =] theorem liftRealMatrix_smul (r : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    liftRealMatrix (r • A) = (r : ℂ) • liftRealMatrix A := by ext i j; simp

@[simp, grind =] theorem liftRealMatrix_mul (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    liftRealMatrix (A * B) = liftRealMatrix A * liftRealMatrix B := by
  ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp, grind =] theorem liftRealMatrix_transpose (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (liftRealMatrix A)ᵀ = liftRealMatrix Aᵀ := by ext i j; simp

@[simp, grind =] theorem liftRealMatrix_conjTranspose (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (liftRealMatrix A)ᴴ = liftRealMatrix Aᵀ := by ext i j; simp

@[simp, grind =] theorem liftRealMatrix_det (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (liftRealMatrix A).det = (A.det : ℂ) := by simp [Matrix.det_fin_two]

@[simp, grind =] theorem liftRealMatrix_trace (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (liftRealMatrix A).trace = (A.trace : ℂ) := by simp [Matrix.trace_fin_two]

@[simp, grind =] theorem liftRealMatrix_map_conj (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (liftRealMatrix A).map (starRingEnd ℂ) = liftRealMatrix A := by ext i j; simp

@[simp, grind =]
theorem liftRealMatrix_inv (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (liftRealMatrix A)⁻¹ = liftRealMatrix A⁻¹ := by
  by_cases hA : IsUnit A.det
  · have hAc : IsUnit (liftRealMatrix A).det := by simpa using hA.map Complex.ofRealHom
    refine Matrix.inv_eq_right_inv ?_
    rw [← liftRealMatrix_mul, Matrix.mul_nonsing_inv _ hA, liftRealMatrix_one]
  · have hAc : ¬ IsUnit (liftRealMatrix A).det := by simpa [isUnit_iff_ne_zero] using hA
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hA, Matrix.nonsing_inv_apply_not_isUnit _ hAc,
      liftRealMatrix_zero]

@[simp, grind =] theorem liftRealMatrix_symplecticJReal :
    liftRealMatrix symplecticJReal = symplecticJ := by ext i j; simp

@[simp, grind =] theorem liftRealMatrix_signMatrixReal :
    liftRealMatrix signMatrixReal = signMatrix := by ext i j; simp

@[simp, grind =] theorem symplecticJReal_sq : symplecticJReal * symplecticJReal = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp, grind =] theorem symplecticJ_sq : symplecticJ * symplecticJ = -1 := by
  rw [← liftRealMatrix_symplecticJReal, ← liftRealMatrix_mul, symplecticJReal_sq,
    liftRealMatrix_neg, liftRealMatrix_one]

@[simp, grind =] theorem symplecticJReal_transpose : symplecticJRealᵀ = -symplecticJReal := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp, grind =] theorem symplecticJ_transpose : symplecticJᵀ = -symplecticJ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp, grind =] theorem symplecticJ_conjTranspose : symplecticJᴴ = -symplecticJ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp, grind =] theorem symplecticJReal_det : symplecticJReal.det = 1 := by
  simp [Matrix.det_fin_two]

@[simp, grind =] theorem symplecticJ_det : symplecticJ.det = 1 := by simp [Matrix.det_fin_two]

@[simp, grind =] theorem symplecticJReal_inv : symplecticJReal⁻¹ = -symplecticJReal :=
  Matrix.inv_eq_right_inv (by simp)

@[simp, grind =] theorem symplecticJ_inv : symplecticJ⁻¹ = -symplecticJ :=
  Matrix.inv_eq_right_inv (by simp)

@[simp, grind =] theorem signMatrixReal_sq : signMatrixReal * signMatrixReal = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp, grind =] theorem signMatrix_sq : signMatrix * signMatrix = 1 := by
  rw [← liftRealMatrix_signMatrixReal, ← liftRealMatrix_mul, signMatrixReal_sq,
    liftRealMatrix_one]

@[simp, grind =] theorem signMatrixReal_transpose : signMatrixRealᵀ = signMatrixReal := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp, grind =] theorem signMatrix_transpose : signMatrixᵀ = signMatrix := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp, grind =] theorem signMatrix_conjTranspose : signMatrixᴴ = signMatrix := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp, grind =] theorem signMatrixReal_det : signMatrixReal.det = -1 := by
  simp [Matrix.det_fin_two]

@[simp, grind =] theorem signMatrix_det : signMatrix.det = -1 := by simp [Matrix.det_fin_two]

@[simp, grind =] theorem signMatrixReal_inv : signMatrixReal⁻¹ = signMatrixReal :=
  Matrix.inv_eq_right_inv (by simp)

@[simp, grind =] theorem signMatrix_inv : signMatrix⁻¹ = signMatrix :=
  Matrix.inv_eq_right_inv (by simp)

@[simp, grind =] theorem signMatrixReal_mul_symplecticJReal_mul_signMatrixReal :
    signMatrixReal * symplecticJReal * signMatrixReal = -symplecticJReal := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp, grind =] theorem signMatrix_mul_symplecticJ_mul_signMatrix :
    signMatrix * symplecticJ * signMatrix = -symplecticJ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp, grind =] theorem symplecticJReal_mulVec_zero (v : Fin 2 → ℝ) :
    (symplecticJReal *ᵥ v) 0 = -v 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp, grind =] theorem symplecticJReal_mulVec_one (v : Fin 2 → ℝ) :
    (symplecticJReal *ᵥ v) 1 = v 0 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma mat2_ext {α : Type*} {A B : Matrix (Fin 2) (Fin 2) α}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  rw [← Matrix.ext_iff]; simp only [Fin.forall_fin_two]; exact ⟨⟨h00, h01⟩, ⟨h10, h11⟩⟩

/-- For $S \in \mathrm{SL}(2, \mathbb{C})$, $S^{-1} = -J S^{\mathsf{T}} J$. -/
theorem inv_eq_symplecticJ_conj_of_det_eq_one {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.det = 1) :
    S⁻¹ = -symplecticJ * Sᵀ * symplecticJ := by
  rw [Matrix.det_fin_two] at hS
  refine Matrix.inv_eq_right_inv ?_
  apply mat2_ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination hS
  · ring
  · ring
  · linear_combination hS

/-- For $S \in \mathrm{SL}(2, \mathbb{C})$, $S^{-1} J = J S^{\mathsf{T}}$. -/
theorem inv_mul_symplecticJ_of_det_eq_one {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S.det = 1) :
    S⁻¹ * symplecticJ = symplecticJ * Sᵀ := by
  rw [inv_eq_symplecticJ_conj_of_det_eq_one hS, mul_assoc (-symplecticJ * Sᵀ),
    symplecticJ_sq, mul_neg_one, neg_mul, neg_neg]

/-- For $S \in \mathrm{SL}(2, \mathbb{C})$, $S^{\mathsf{T}} J S = J$. -/
theorem transpose_mul_symplecticJ_mul_of_det_eq_one {S : Matrix (Fin 2) (Fin 2) ℂ}
    (hS : S.det = 1) : Sᵀ * symplecticJ * S = symplecticJ := by
  rw [Matrix.det_fin_two] at hS
  apply mat2_ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ring
  · linear_combination -hS
  · linear_combination hS
  · ring

/-- For $S \in \mathrm{SL}(2, \mathbb{C})$, $S J S^{\mathsf{T}} = J$. -/
theorem mul_symplecticJ_mul_transpose_of_det_eq_one {S : Matrix (Fin 2) (Fin 2) ℂ}
    (hS : S.det = 1) : S * symplecticJ * Sᵀ = symplecticJ := by
  simpa using transpose_mul_symplecticJ_mul_of_det_eq_one (S := Sᵀ) (by simpa using hS)

/-- For $S \in \mathrm{SL}(2, \mathbb{R})$, $S^{-1} = -J S^{\mathsf{T}} J$. -/
theorem inv_eq_symplecticJReal_conj_of_det_eq_one {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.det = 1) : S⁻¹ = -symplecticJReal * Sᵀ * symplecticJReal := by
  apply liftRealMatrix_injective
  simpa using inv_eq_symplecticJ_conj_of_det_eq_one (S := liftRealMatrix S) (by simp [hS])

/-- For $S \in \mathrm{SL}(2, \mathbb{R})$, $S^{-1} J = J S^{\mathsf{T}}$. -/
theorem inv_mul_symplecticJReal_of_det_eq_one {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.det = 1) :
    S⁻¹ * symplecticJReal = symplecticJReal * Sᵀ := by
  apply liftRealMatrix_injective
  simpa using inv_mul_symplecticJ_of_det_eq_one (S := liftRealMatrix S) (by simp [hS])

/-- For $S \in \mathrm{SL}(2, \mathbb{R})$, $S^{\mathsf{T}} J S = J$. -/
theorem transpose_mul_symplecticJReal_mul_of_det_eq_one {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.det = 1) : Sᵀ * symplecticJReal * S = symplecticJReal := by
  apply liftRealMatrix_injective
  simpa using transpose_mul_symplecticJ_mul_of_det_eq_one (S := liftRealMatrix S) (by simp [hS])

/-! ### Rank-one real orthogonal projections and symplectic nilpotent algebra -/

/-- A real $2 \times 2$ matrix is a rank-one orthogonal projection if it is symmetric, idempotent,
and has trace $1$. -/
def IsRankOneProj (P : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  Pᵀ = P ∧ P * P = P ∧ P.trace = 1

@[simp, grind =] theorem isRankOneProj_iff (P : Matrix (Fin 2) (Fin 2) ℝ) :
    IsRankOneProj P ↔ Pᵀ = P ∧ P * P = P ∧ P.trace = 1 := Iff.rfl

/-- The rank-one orthogonal projection onto the line spanned by $(\cos\alpha, \sin\alpha)$. -/
noncomputable def angleProj (α : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of
    ![![Real.cos α ^ 2, Real.sin α * Real.cos α], ![Real.sin α * Real.cos α, Real.sin α ^ 2]]

theorem angleProj_def (α : ℝ) :
    angleProj α = Matrix.of
      ![![Real.cos α ^ 2, Real.sin α * Real.cos α],
        ![Real.sin α * Real.cos α, Real.sin α ^ 2]] := by rfl

@[simp, grind =] theorem angleProj_zero_zero (α : ℝ) :
    angleProj α 0 0 = Real.cos α ^ 2 := by rfl

@[simp, grind =] theorem angleProj_zero_one (α : ℝ) :
    angleProj α 0 1 = Real.sin α * Real.cos α := by rfl

@[simp, grind =] theorem angleProj_one_zero (α : ℝ) :
    angleProj α 1 0 = Real.sin α * Real.cos α := by rfl

@[simp, grind =] theorem angleProj_one_one (α : ℝ) :
    angleProj α 1 1 = Real.sin α ^ 2 := by rfl

/-- The rank-one orthogonal projection onto the line spanned by a nonzero vector
$v \in \mathbb{R}^2$. At $v = 0$ this returns the zero matrix by totalization of inversion. -/
noncomputable def orthProjVec (v : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (v 0 ^ 2 + v 1 ^ 2)⁻¹ • Matrix.vecMulVec v v

theorem orthProjVec_def (v : Fin 2 → ℝ) :
    orthProjVec v = (v 0 ^ 2 + v 1 ^ 2)⁻¹ • Matrix.vecMulVec v v := by rfl

@[simp, grind =] theorem orthProjVec_apply (v : Fin 2 → ℝ) (i j : Fin 2) :
    orthProjVec v i j = (v 0 ^ 2 + v 1 ^ 2)⁻¹ * (v i * v j) := by
  simp [orthProjVec_def, Matrix.vecMulVec_apply]

/-- For a nonzero vector $v \in \mathbb{R}^2$, the squared Euclidean norm $v_0^2 + v_1^2$ is
strictly positive. -/
theorem sum_sq_pos_of_ne_zero {v : Fin 2 → ℝ} (hv : v ≠ 0) : 0 < v 0 ^ 2 + v 1 ^ 2 := by
  by_contra! h
  have h0 : v 0 ^ 2 + v 1 ^ 2 = 0 := le_antisymm h (by positivity)
  have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 1)]
  have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0)]
  exact hv (funext fun i ↦ by fin_cases i <;> assumption)

/-- For a nonzero vector $v \in \mathbb{R}^2$, the squared Euclidean norm $v_0^2 + v_1^2$ is
nonzero. -/
theorem sum_sq_ne_zero_of_ne_zero {v : Fin 2 → ℝ} (hv : v ≠ 0) : v 0 ^ 2 + v 1 ^ 2 ≠ 0 :=
  (sum_sq_pos_of_ne_zero hv).ne'

/-- Every angle projection matrix `angleProj α` is a rank-one orthogonal projection. -/
theorem isRankOneProj_angleProj (α : ℝ) : IsRankOneProj (angleProj α) := by
  have htrig : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
  refine ⟨by apply mat2_ext <;> simp, ?_, by simp [Matrix.trace_fin_two, Real.cos_sq_add_sin_sq]⟩
  apply mat2_ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination (Real.cos α ^ 2) * htrig
  · linear_combination (Real.sin α * Real.cos α) * htrig
  · linear_combination (Real.sin α * Real.cos α) * htrig
  · linear_combination (Real.sin α ^ 2) * htrig

/-- For any nonzero vector $v \in \mathbb{R}^2$, `orthProjVec v` is a rank-one orthogonal
projection. -/
theorem isRankOneProj_orthProjVec {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    IsRankOneProj (orthProjVec v) := by
  have hden : v 0 ^ 2 + v 1 ^ 2 ≠ 0 := sum_sq_ne_zero_of_ne_zero hv
  refine ⟨by apply mat2_ext <;> simp [mul_comm], ?_, by simp [Matrix.trace_fin_two]; field_simp⟩
  apply mat2_ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp

/-- The angle projection `angleProj α` equals `orthProjVec ![cos α, sin α]`. -/
theorem angleProj_eq_orthProjVec (α : ℝ) :
    angleProj α = orthProjVec ![Real.cos α, Real.sin α] := by
  have htrig : Real.cos α * Real.cos α + Real.sin α * Real.sin α = 1 := by
    simpa [sq] using Real.cos_sq_add_sin_sq α
  apply mat2_ext <;> simp [sq, htrig, mul_comm]

/-- Rescaling a vector by a nonzero scalar preserves `orthProjVec`. -/
theorem orthProjVec_smul {c : ℝ} (hc : c ≠ 0) (v : Fin 2 → ℝ) :
    orthProjVec (c • v) = orthProjVec v := by
  ext i j; simp only [orthProjVec_apply, Pi.smul_apply, smul_eq_mul]; field_simp

/-- Every vector $v \in \mathbb{R}^2$ is fixed by `orthProjVec v`. -/
theorem orthProjVec_mulVec_self (v : Fin 2 → ℝ) : orthProjVec v *ᵥ v = v := by
  by_cases hv : v = 0
  · subst hv; simp
  · have hden : v 0 ^ 2 + v 1 ^ 2 ≠ 0 := sum_sq_ne_zero_of_ne_zero hv
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> field_simp

/-- A vector $w \in \mathbb{R}^2$ lies in the kernel of `orthProjVec v` (for $v \neq 0$) if and
only if $v$ and $w$ are orthogonal. -/
theorem orthProjVec_mulVec_eq_zero_iff {v : Fin 2 → ℝ} (hv : v ≠ 0) (w : Fin 2 → ℝ) :
    orthProjVec v *ᵥ w = 0 ↔ v 0 * w 0 + v 1 * w 1 = 0 := by
  have hden : v 0 ^ 2 + v 1 ^ 2 ≠ 0 := sum_sq_ne_zero_of_ne_zero hv
  have hmul : orthProjVec v *ᵥ w = ((v 0 * w 0 + v 1 * w 1) / (v 0 ^ 2 + v 1 ^ 2)) • v := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  rw [hmul, smul_eq_zero]; simp [hv, hden]

/-- Two rank-one projections `orthProjVec u` and `orthProjVec v` (with $v \neq 0$) coincide if
and only if $u$ is a nonzero scalar multiple of $v$. -/
theorem orthProjVec_eq_orthProjVec_iff {u v : Fin 2 → ℝ} (hv : v ≠ 0) :
    orthProjVec u = orthProjVec v ↔ ∃ c : ℝ, c ≠ 0 ∧ u = c • v := by
  refine ⟨fun h ↦ ?_, fun ⟨c, hc, hc_eq⟩ ↦ by rw [hc_eq, orthProjVec_smul hc]⟩
  have hmul : orthProjVec u *ᵥ v = v := by rw [h, orthProjVec_mulVec_self]
  have hdir : orthProjVec u *ᵥ v = ((u 0 * v 0 + u 1 * v 1) / (u 0 ^ 2 + u 1 ^ 2)) • u := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  rw [hdir] at hmul
  set d := (u 0 * v 0 + u 1 * v 1) / (u 0 ^ 2 + u 1 ^ 2)
  have hd : d ≠ 0 := fun h0 ↦ hv (by simpa [h0] using hmul.symm)
  exact ⟨d⁻¹, inv_ne_zero hd, by rw [← hmul, inv_smul_smul₀ hd]⟩

/-- Complementary orthogonal projections along $J v$ and $v$ sum to the identity matrix. -/
theorem orthProjVec_symplecticJReal_mulVec_add {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    orthProjVec (symplecticJReal *ᵥ v) + orthProjVec v = 1 := by
  have hden : v 0 ^ 2 + v 1 ^ 2 ≠ 0 := sum_sq_ne_zero_of_ne_zero hv
  have hden' : v 1 ^ 2 + v 0 ^ 2 ≠ 0 := by rw [add_comm]; exact hden
  apply mat2_ext <;>
    simp only [Matrix.add_apply, orthProjVec_apply, symplecticJReal_mulVec_zero,
      symplecticJReal_mulVec_one, Matrix.one_apply_eq, Matrix.one_apply_ne, Fin.reduceEq,
      not_false_eq_true, ne_eq, zero_ne_one]
  · field_simp; ring
  · field_simp; ring
  · field_simp; ring
  · field_simp; ring

/-- A real $2 \times 2$ matrix is a rank-one orthogonal projection if and only if it equals
`orthProjVec v` for some nonzero $v \in \mathbb{R}^2$. -/
theorem isRankOneProj_iff_exists_orthProjVec {P : Matrix (Fin 2) (Fin 2) ℝ} :
    IsRankOneProj P ↔ ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ P = orthProjVec v := by
  refine ⟨fun ⟨hT, hsq, htr⟩ ↦ ?_, by rintro ⟨v, hv, rfl⟩; exact isRankOneProj_orthProjVec hv⟩
  have h10 : P 1 0 = P 0 1 := congrFun₂ hT 0 1
  have htr' : P 0 0 + P 1 1 = 1 := by simpa [Matrix.trace_fin_two] using htr
  have h00 : P 0 0 ^ 2 + P 0 1 ^ 2 = P 0 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, h10, sq] using congrFun₂ hsq 0 0
  have h11 : P 0 1 ^ 2 + P 1 1 ^ 2 = P 1 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, h10, sq] using congrFun₂ hsq 1 1
  by_cases ha : P 0 0 = 0
  · have hb : P 0 1 = 0 := by nlinarith
    have hd : P 1 1 = 1 := by linarith
    refine ⟨![0, 1], fun h ↦ one_ne_zero (congrFun h 1), ?_⟩
    apply mat2_ext <;> simp [ha, hb, h10, hd]
  · refine ⟨![P 0 0, P 0 1], fun h ↦ ha (congrFun h 0), ?_⟩
    apply mat2_ext <;>
      simp only [orthProjVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one, h00]
    · field_simp [ha]
    · field_simp [ha]
    · rw [h10]; field_simp [ha]
    · rw [eq_comm, inv_mul_eq_iff_eq_mul₀ ha]; nlinarith

/-- A real $2 \times 2$ matrix is a rank-one orthogonal projection if and only if it equals
`angleProj α` for some $\alpha \in \mathbb{R}$. -/
theorem isRankOneProj_iff_exists_angleProj {P : Matrix (Fin 2) (Fin 2) ℝ} :
    IsRankOneProj P ↔ ∃ α : ℝ, P = angleProj α := by
  refine ⟨fun hP ↦ ?_, by rintro ⟨α, rfl⟩; exact isRankOneProj_angleProj α⟩
  obtain ⟨v, hv, rfl⟩ := isRankOneProj_iff_exists_orthProjVec.mp hP
  let r := Real.sqrt (v 0 ^ 2 + v 1 ^ 2)
  have hrpos : 0 < r := Real.sqrt_pos.mpr (sum_sq_pos_of_ne_zero hv)
  have hrsq : r ^ 2 = v 0 ^ 2 + v 1 ^ 2 := Real.sq_sqrt (sum_sq_pos_of_ne_zero hv).le
  let x := v 0 / r; let y := v 1 / r
  have hxy : x ^ 2 + y ^ 2 = 1 := by dsimp [x, y]; field_simp; rw [← hrsq]
  have hx1 : -1 ≤ x := by nlinarith [sq_nonneg y]
  have hx2 : x ≤ 1 := by nlinarith [sq_nonneg y]
  let α := if 0 ≤ y then Real.arccos x else -Real.arccos x
  have hcos : Real.cos α = x := by dsimp [α]; split_ifs <;> simp [Real.cos_arccos hx1 hx2]
  have hsin_sq : Real.sin (Real.arccos x) ^ 2 = y ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq (Real.arccos x); rw [Real.cos_arccos hx1 hx2] at h1; linarith
  have hsin_nonneg : 0 ≤ Real.sin (Real.arccos x) := by
    rw [Real.sin_arccos]; exact Real.sqrt_nonneg _
  have hsin : Real.sin α = y := by
    dsimp [α]; split_ifs with hy
    · nlinarith
    · have hy' : y ≤ 0 := le_of_not_ge hy; simp only [Real.sin_neg]; nlinarith
  refine ⟨α, ?_⟩
  rw [angleProj_eq_orthProjVec, hcos, hsin]
  have hvec : ![x, y] = r⁻¹ • v := by
    ext i; fin_cases i <;> simp [x, y, div_eq_inv_mul, mul_comm]
  rw [hvec, orthProjVec_smul (inv_ne_zero hrpos.ne')]

/-- Every rank-one orthogonal projection has determinant $0$. -/
theorem IsRankOneProj.det_eq_zero {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : IsRankOneProj P) :
    P.det = 0 := by
  obtain ⟨v, _, rfl⟩ := isRankOneProj_iff_exists_orthProjVec.mp hP
  simp [Matrix.det_fin_two]; ring

/-- For any rank-one orthogonal projection $P$, $P J P = 0$. -/
theorem mul_symplecticJReal_mul_self_of_isRankOneProj {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : IsRankOneProj P) : P * symplecticJReal * P = 0 := by
  have hT : P 1 0 = P 0 1 := congrFun₂ hP.1 0 1
  have hdet : P 0 0 * P 1 1 - P 0 1 ^ 2 = 0 := by
    have h := hP.det_eq_zero; rw [Matrix.det_fin_two, hT, ← sq] at h; exact h
  apply mat2_ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hT]
  · ring
  · linear_combination -hdet
  · linear_combination hdet
  · ring

/-- For any rank-one orthogonal projection $P$, $(J P)^2 = 0$. -/
theorem symplecticJReal_mul_sq_of_isRankOneProj {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : IsRankOneProj P) : (symplecticJReal * P) * (symplecticJReal * P) = 0 := by
  calc (symplecticJReal * P) * (symplecticJReal * P)
      = symplecticJReal * (P * symplecticJReal * P) := by simp [mul_assoc]
    _ = 0 := by rw [mul_symplecticJReal_mul_self_of_isRankOneProj hP, mul_zero]

/-- For any rank-one orthogonal projection $P$, $\mathrm{tr}(J P) = 0$. -/
theorem trace_symplecticJReal_mul_of_isRankOneProj {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : IsRankOneProj P) : (symplecticJReal * P).trace = 0 := by
  have hT : P 1 0 = P 0 1 := congrFun₂ hP.1 0 1
  simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, hT]

/-- Complexified form of $P J P = 0$. -/
theorem liftRealMatrix_mul_symplecticJ_mul_self_of_isRankOneProj {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : IsRankOneProj P) : liftRealMatrix P * symplecticJ * liftRealMatrix P = 0 := by
  rw [← liftRealMatrix_symplecticJReal, ← liftRealMatrix_mul, ← liftRealMatrix_mul,
    mul_symplecticJReal_mul_self_of_isRankOneProj hP, liftRealMatrix_zero]

/-- Complexified form of $(J P)^2 = 0$. -/
theorem symplecticJ_mul_liftRealMatrix_sq_of_isRankOneProj {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : IsRankOneProj P) :
    (symplecticJ * liftRealMatrix P) * (symplecticJ * liftRealMatrix P) = 0 := by
  rw [← liftRealMatrix_symplecticJReal, ← liftRealMatrix_mul, ← liftRealMatrix_mul,
    symplecticJReal_mul_sq_of_isRankOneProj hP, liftRealMatrix_zero]

/-- Complexified form of $\mathrm{tr}(J P) = 0$. -/
theorem trace_symplecticJ_mul_liftRealMatrix_of_isRankOneProj {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : IsRankOneProj P) : (symplecticJ * liftRealMatrix P).trace = 0 := by
  rw [← liftRealMatrix_symplecticJReal, ← liftRealMatrix_mul, liftRealMatrix_trace,
    trace_symplecticJReal_mul_of_isRankOneProj hP, Complex.ofReal_zero]

/-- Real determinant identity $\det(I + c J P) = 1$. -/
theorem det_one_add_smul_symplecticJReal_mul {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : IsRankOneProj P) (c : ℝ) : (1 + c • (symplecticJReal * P)).det = 1 := by
  have hT : P 1 0 = P 0 1 := congrFun₂ hP.1 0 1
  have hdet : P 0 0 * P 1 1 - P 0 1 ^ 2 = 0 := by
    have h := hP.det_eq_zero; rw [Matrix.det_fin_two, hT, ← sq] at h; exact h
  rw [Matrix.det_fin_two]
  simp only [Matrix.add_apply, Matrix.one_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq,
    Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two,
    symplecticJReal_zero_zero, symplecticJReal_zero_one, symplecticJReal_one_zero,
    symplecticJReal_one_one, zero_mul, neg_one_mul, zero_add, one_mul, add_zero, hT]
  linear_combination c ^ 2 * hdet

/-- Complex determinant identity $\det(I + c J P) = 1$. -/
theorem det_one_add_smul_symplecticJ_mul_liftRealMatrix {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : IsRankOneProj P) (c : ℂ) : (1 + c • (symplecticJ * liftRealMatrix P)).det = 1 := by
  have hT : P 1 0 = P 0 1 := congrFun₂ hP.1 0 1
  have hdet : (P 0 0 : ℂ) * P 1 1 - (P 0 1 : ℂ) ^ 2 = 0 := by
    have h := hP.det_eq_zero; rw [Matrix.det_fin_two, hT, ← sq] at h; exact_mod_cast h
  rw [Matrix.det_fin_two]
  simp only [Matrix.add_apply, Matrix.one_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq,
    Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two,
    symplecticJ_zero_zero, symplecticJ_zero_one, symplecticJ_one_zero, symplecticJ_one_one,
    liftRealMatrix_apply, zero_mul, neg_one_mul, zero_add, one_mul, add_zero, hT]
  linear_combination c ^ 2 * hdet

/-- Multiplicative identity $(I + c J P)(I + d J P) = I + (c + d) J P$ over $\mathbb{R}$. -/
theorem one_add_smul_symplecticJReal_mul_mul {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : IsRankOneProj P) (c d : ℝ) :
    (1 + c • (symplecticJReal * P)) * (1 + d • (symplecticJReal * P)) =
      1 + (c + d) • (symplecticJReal * P) := by
  simp only [mul_add, add_mul, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
    symplecticJReal_mul_sq_of_isRankOneProj hP, smul_zero, add_zero, add_smul, add_assoc]

/-- Multiplicative identity $(I + c J P)(I + d J P) = I + (c + d) J P$ over $\mathbb{C}$. -/
theorem one_add_smul_symplecticJ_mul_liftRealMatrix_mul {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : IsRankOneProj P) (c d : ℂ) :
    (1 + c • (symplecticJ * liftRealMatrix P)) * (1 + d • (symplecticJ * liftRealMatrix P)) =
      1 + (c + d) • (symplecticJ * liftRealMatrix P) := by
  simp only [mul_add, add_mul, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
    symplecticJ_mul_liftRealMatrix_sq_of_isRankOneProj hP, smul_zero, add_zero, add_smul,
    add_assoc]

/-- Inversion formula $(I + c J P)^{-1} = I - c J P$ over $\mathbb{R}$. -/
theorem one_add_smul_symplecticJReal_mul_inv {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : IsRankOneProj P) (c : ℝ) :
    (1 + c • (symplecticJReal * P))⁻¹ = 1 - c • (symplecticJReal * P) :=
  Matrix.inv_eq_right_inv (by
    rw [sub_eq_add_neg, ← neg_smul, one_add_smul_symplecticJReal_mul_mul hP c (-c)]; simp)

/-- Inversion formula $(I + c J P)^{-1} = I - c J P$ over $\mathbb{C}$. -/
theorem one_add_smul_symplecticJ_mul_liftRealMatrix_inv {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : IsRankOneProj P) (c : ℂ) :
    (1 + c • (symplecticJ * liftRealMatrix P))⁻¹ = 1 - c • (symplecticJ * liftRealMatrix P) :=
  Matrix.inv_eq_right_inv (by
    rw [sub_eq_add_neg, ← neg_smul, one_add_smul_symplecticJ_mul_liftRealMatrix_mul hP c (-c)]
    simp)

private theorem transpose_mulVec_ne_zero {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.det = 1)
    {v : Fin 2 → ℝ} (hv : v ≠ 0) : Sᵀ *ᵥ v ≠ 0 := fun h0 ↦ hv <| by
  have hmul := congrArg (Sᵀ⁻¹ *ᵥ ·) h0
  rwa [Matrix.mulVec_zero, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (by simp [hS]),
    Matrix.one_mulVec] at hmul

/-- Conjugating $J P_v$ by $S \in \mathrm{SL}(2, \mathbb{R})$ yields a positive multiple of
$J P_{S^{\mathsf{T}} v}$. -/
theorem inv_mul_symplecticJReal_mul_orthProjVec_mul {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.det = 1) {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    S⁻¹ * symplecticJReal * orthProjVec v * S =
      (((Sᵀ *ᵥ v) 0 ^ 2 + (Sᵀ *ᵥ v) 1 ^ 2) / (v 0 ^ 2 + v 1 ^ 2)) •
        (symplecticJReal * orthProjVec (Sᵀ *ᵥ v)) := by
  have hSv : Sᵀ *ᵥ v ≠ 0 := transpose_mulVec_ne_zero hS hv
  have hden1 : v 0 ^ 2 + v 1 ^ 2 ≠ 0 := sum_sq_ne_zero_of_ne_zero hv
  have hden2 : (Sᵀ *ᵥ v) 0 ^ 2 + (Sᵀ *ᵥ v) 1 ^ 2 ≠ 0 := sum_sq_ne_zero_of_ne_zero hSv
  have hconj : S⁻¹ * symplecticJReal * orthProjVec v * S =
      (v 0 ^ 2 + v 1 ^ 2)⁻¹ • (symplecticJReal * (Sᵀ * Matrix.vecMulVec v v * S)) := by
    rw [inv_mul_symplecticJReal_of_det_eq_one hS, orthProjVec_def]
    simp only [mul_assoc, Matrix.mul_smul, Matrix.smul_mul]
  have hvec : Sᵀ * Matrix.vecMulVec v v * S = Matrix.vecMulVec (Sᵀ *ᵥ v) (Sᵀ *ᵥ v) := by
    apply mat2_ext <;>
      simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two] <;>
      ring
  rw [hconj, hvec, orthProjVec_def, Matrix.mul_smul, smul_smul]; congr 1; field_simp

/-- The scaling factor in `inv_mul_symplecticJReal_mul_orthProjVec_mul` is strictly positive. -/
theorem inv_mul_symplecticJReal_mul_orthProjVec_mul_pos {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.det = 1) {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    0 < ((Sᵀ *ᵥ v) 0 ^ 2 + (Sᵀ *ᵥ v) 1 ^ 2) / (v 0 ^ 2 + v 1 ^ 2) :=
  div_pos (sum_sq_pos_of_ne_zero (transpose_mulVec_ne_zero hS hv)) (sum_sq_pos_of_ne_zero hv)

/-- Complexified form of $\mathrm{SL}(2, \mathbb{R})$ conjugation of $J P_v$. -/
theorem inv_mul_symplecticJ_mul_liftRealMatrix_orthProjVec_mul {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.det = 1) {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    (liftRealMatrix S)⁻¹ * symplecticJ * liftRealMatrix (orthProjVec v) *
        liftRealMatrix S =
      ((((Sᵀ *ᵥ v) 0 ^ 2 + (Sᵀ *ᵥ v) 1 ^ 2) / (v 0 ^ 2 + v 1 ^ 2) : ℝ) : ℂ) •
        (symplecticJ * liftRealMatrix (orthProjVec (Sᵀ *ᵥ v))) := by
  rw [liftRealMatrix_inv, ← liftRealMatrix_symplecticJReal, ← liftRealMatrix_mul,
    ← liftRealMatrix_mul, ← liftRealMatrix_mul,
    inv_mul_symplecticJReal_mul_orthProjVec_mul hS hv, liftRealMatrix_smul, liftRealMatrix_mul,
    liftRealMatrix_symplecticJReal]

end CanonicalSystem
