module

public import PaperLib.Analysis.Elasticity.Orthotropic

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Dimensional Voigt Isomorphism and Orthotropic Plane-Stress Elasticity

Two-dimensional Voigt representation of symmetric `2 × 2` tensors and fourth-order elasticity
tensors, together with two-dimensional orthotropic plane-stress compliance and stiffness inversion,
Maxwell–Betti reciprocity, and the exact Sylvester positive-definiteness domain.

## Main declarations

- `Elasticity.PlaneSymmMatrix2`, `Elasticity.mem_planeSymmMatrix2_iff`, `Elasticity.voigtIdx2`,
  `Elasticity.voigtMult2`, `Elasticity.voigtVec2`, `Elasticity.voigtEngStrainVec2`,
  `Elasticity.voigtToMatrix2`, `Elasticity.isSymm_voigtToMatrix2`, `Elasticity.voigtEngToMatrix2`,
  `Elasticity.isSymm_voigtEngToMatrix2`, `Elasticity.voigtLinearEquiv2`,
  `Elasticity.voigtEngLinearEquiv2`, `Elasticity.frobenius_inner_eq_voigt2_sum`,
  `Elasticity.frobenius_inner_eq_voigt2_dot_eng`, `Elasticity.voigtMatrixOfTensor2`,
  `Elasticity.voigtMatrixOfTensor2_isSymm`, `Elasticity.voigtVec2_applyMatrix`,
  `Elasticity.voigtVec2_applyMatrix_eq_mulVec`, `Elasticity.hookeStoredEnergy_eq_voigt2_quad`,
  `Elasticity.hookeStoredEnergy_eq_voigt2_eng_quad`,
  `Elasticity.hookeStoredEnergy_pos_of_posDef_voigtMatrixOfTensor2`.
- `Elasticity.Orthotropic2DModuli`, `Elasticity.Orthotropic2DModuli.ofPlaneParam`,
  `Elasticity.Orthotropic2DModuli.SatisfiesReciprocity`,
  `Elasticity.Orthotropic2DModuli.satisfiesReciprocity_ofPlaneParam`,
  `Elasticity.Orthotropic2DModuli.planeStressCompliance`,
  `Elasticity.Orthotropic2DModuli.planeStressStiffness`,
  `Elasticity.Orthotropic2DModuli.planeStressCompliance_isSymm_iff`,
  `Elasticity.Orthotropic2DModuli.planeStressStiffness_isSymm_iff`,
  `Elasticity.Orthotropic2DModuli.planeStressStiffness_isSymm_iff_reciprocity`,
  `Elasticity.Orthotropic2DModuli.planeStressCompliance_mulVec_uniaxial1`,
  `Elasticity.Orthotropic2DModuli.planeStressCompliance_mulVec_pureShear`,
  `Elasticity.Orthotropic2DModuli.planeStressCompliance_mul_planeStressStiffness`,
  `Elasticity.Orthotropic2DModuli.planeStressStiffness_mul_planeStressCompliance`,
  `Elasticity.Orthotropic2DModuli.posDef_planeStressCompliance_iff_full`,
  `Elasticity.Orthotropic2DModuli.posDef_planeStressCompliance_iff`,
  `Elasticity.Orthotropic2DModuli.posDef_planeStressStiffness_iff_full`,
  `Elasticity.Orthotropic2DModuli.posDef_planeStressStiffness_iff`,
  `Elasticity.Orthotropic2DModuli.posDef_planeStressCompliance_iff_posDef_planeStressStiffness`.
- `Elasticity.exists_orthotropic2DModuli_compatible_posDef`,
  `Elasticity.exists_orthotropic2DModuli_not_reciprocity`,
  `Elasticity.exists_orthotropic2DModuli_not_posDef_of_poisson_bound`.
-/

public section

namespace Elasticity

open Matrix
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-! ### Two-Dimensional Symmetric Matrices and Voigt Isomorphism -/

section VoigtIsomorphism2D

/-- The submodule of symmetric `2 × 2` real matrices. -/
def PlaneSymmMatrix2 : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) where
  carrier := {A | A.IsSymm}
  zero_mem' := isSymm_zero
  add_mem' hA hB := hA.add hB
  smul_mem' c _ hA := hA.smul c

@[simp, grind =]
theorem mem_planeSymmMatrix2_iff {A : Matrix (Fin 2) (Fin 2) ℝ} :
    A ∈ PlaneSymmMatrix2 ↔ A.IsSymm := Iff.rfl

/-- Canonical 3-component 2D Voigt index table `(0, 0), (1, 1), (0, 1)`. -/
def voigtIdx2 : Fin 3 → Fin 2 × Fin 2 := ![(0, 0), (1, 1), (0, 1)]

theorem voigtIdx2_def : voigtIdx2 = ![(0, 0), (1, 1), (0, 1)] := by rfl

@[simp, grind =] theorem voigtIdx2_zero : voigtIdx2 0 = (0, 0) := by rfl

@[simp, grind =] theorem voigtIdx2_one : voigtIdx2 1 = (1, 1) := by rfl

@[simp, grind =] theorem voigtIdx2_two : voigtIdx2 2 = (0, 1) := by rfl

/-- 2D Voigt multiplicity weights `![1, 1, 2]` accounting for the off-diagonal shear pair. -/
def voigtMult2 : Fin 3 → ℝ := ![1, 1, 2]

theorem voigtMult2_def : voigtMult2 = ![1, 1, 2] := by rfl

@[simp, grind =] theorem voigtMult2_zero : voigtMult2 0 = 1 := by rfl

@[simp, grind =] theorem voigtMult2_one : voigtMult2 1 = 1 := by rfl

@[simp, grind =] theorem voigtMult2_two : voigtMult2 2 = 2 := by rfl

/-- Extracts the 3-component Voigt vector `(A₀₀, A₁₁, A₀₁)` of a `2 × 2` matrix. -/
def voigtVec2 (A : Matrix (Fin 2) (Fin 2) ℝ) : Fin 3 → ℝ := ![A 0 0, A 1 1, A 0 1]

theorem voigtVec2_def (A : Matrix (Fin 2) (Fin 2) ℝ) :
    voigtVec2 A = ![A 0 0, A 1 1, A 0 1] := by rfl

@[simp, grind =] theorem voigtVec2_apply (A : Matrix (Fin 2) (Fin 2) ℝ) (k : Fin 3) :
    voigtVec2 A k = A (voigtIdx2 k).1 (voigtIdx2 k).2 := by fin_cases k <;> rfl

@[simp, grind =] theorem voigtVec2_zero :
    voigtVec2 (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by ext k; simp

@[simp, grind =] theorem voigtVec2_add (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    voigtVec2 (A + B) = voigtVec2 A + voigtVec2 B := by ext k; simp

@[simp, grind =] theorem voigtVec2_smul (c : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    voigtVec2 (c • A) = c • voigtVec2 A := by ext k; simp

/-- Extracts the 3-component engineering strain Voigt vector `(A₀₀, A₁₁, 2 A₀₁)` of a `2 × 2`
matrix. -/
def voigtEngStrainVec2 (A : Matrix (Fin 2) (Fin 2) ℝ) : Fin 3 → ℝ := ![A 0 0, A 1 1, 2 * A 0 1]

theorem voigtEngStrainVec2_def (A : Matrix (Fin 2) (Fin 2) ℝ) :
    voigtEngStrainVec2 A = ![A 0 0, A 1 1, 2 * A 0 1] := by rfl

@[simp, grind =] theorem voigtEngStrainVec2_apply (A : Matrix (Fin 2) (Fin 2) ℝ) (k : Fin 3) :
    voigtEngStrainVec2 A k = voigtMult2 k * A (voigtIdx2 k).1 (voigtIdx2 k).2 := by
  fin_cases k <;> simp [voigtEngStrainVec2_def]

/-- Engineering strain Voigt components equal `voigtMult2` times tensorial Voigt components. -/
theorem voigtEngStrainVec2_eq_voigtMult2_mul_voigtVec2 (A : Matrix (Fin 2) (Fin 2) ℝ)
    (k : Fin 3) : voigtEngStrainVec2 A k = voigtMult2 k * voigtVec2 A k := by simp

@[simp, grind =] theorem voigtEngStrainVec2_zero :
    voigtEngStrainVec2 (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by ext k; simp

@[simp, grind =] theorem voigtEngStrainVec2_add (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    voigtEngStrainVec2 (A + B) = voigtEngStrainVec2 A + voigtEngStrainVec2 B := by
  ext k; simp [mul_add]

@[simp, grind =] theorem voigtEngStrainVec2_smul (c : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    voigtEngStrainVec2 (c • A) = c • voigtEngStrainVec2 A := by
  ext k; simp; ring

/-- Reconstructs a symmetric `2 × 2` matrix from its 3-component Voigt vector. -/
def voigtToMatrix2 (v : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => v 0 | 0, 1 => v 2
    | 1, 0 => v 2 | 1, 1 => v 1

theorem voigtToMatrix2_def (v : Fin 3 → ℝ) :
    voigtToMatrix2 v = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => v 0 | 0, 1 => v 2
      | 1, 0 => v 2 | 1, 1 => v 1 := by rfl

@[simp, grind =] theorem voigtToMatrix2_apply (v : Fin 3 → ℝ) (i j : Fin 2) :
    voigtToMatrix2 v i j =
      match i, j with
      | 0, 0 => v 0 | 0, 1 => v 2
      | 1, 0 => v 2 | 1, 1 => v 1 := by rfl

@[simp, grind =] theorem voigtToMatrix2_zero : voigtToMatrix2 (0 : Fin 3 → ℝ) = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

@[simp, grind =] theorem voigtToMatrix2_add (u v : Fin 3 → ℝ) :
    voigtToMatrix2 (u + v) = voigtToMatrix2 u + voigtToMatrix2 v := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

@[simp, grind =] theorem voigtToMatrix2_smul (c : ℝ) (v : Fin 3 → ℝ) :
    voigtToMatrix2 (c • v) = c • voigtToMatrix2 v := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Every matrix reconstructed by `voigtToMatrix2` is symmetric. -/
theorem isSymm_voigtToMatrix2 (v : Fin 3 → ℝ) : (voigtToMatrix2 v).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- `voigtVec2` left-inverts `voigtToMatrix2` on `Fin 3 → ℝ`. -/
@[simp, grind =] theorem voigtVec2_voigtToMatrix2 (v : Fin 3 → ℝ) :
    voigtVec2 (voigtToMatrix2 v) = v := by ext k; fin_cases k <;> rfl

/-- `voigtToMatrix2` left-inverts `voigtVec2` on symmetric `2 × 2` matrices. -/
@[simp, grind =] theorem voigtToMatrix2_voigtVec2 {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm) :
    voigtToMatrix2 (voigtVec2 A) = A := by
  ext i j; fin_cases i <;> fin_cases j <;> first | rfl | exact (hA.apply _ _).symm

/-- Reconstructs a symmetric `2 × 2` strain matrix from its 3-component engineering strain
Voigt vector `(ε₀₀, ε₁₁, 2 ε₀₁)`. -/
noncomputable def voigtEngToMatrix2 (v : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => v 0 | 0, 1 => v 2 / 2
    | 1, 0 => v 2 / 2 | 1, 1 => v 1

theorem voigtEngToMatrix2_def (v : Fin 3 → ℝ) :
    voigtEngToMatrix2 v = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => v 0 | 0, 1 => v 2 / 2
      | 1, 0 => v 2 / 2 | 1, 1 => v 1 := by rfl

@[simp, grind =] theorem voigtEngToMatrix2_apply (v : Fin 3 → ℝ) (i j : Fin 2) :
    voigtEngToMatrix2 v i j =
      match i, j with
      | 0, 0 => v 0 | 0, 1 => v 2 / 2
      | 1, 0 => v 2 / 2 | 1, 1 => v 1 := by rfl

@[simp, grind =] theorem voigtEngToMatrix2_zero : voigtEngToMatrix2 (0 : Fin 3 → ℝ) = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp, grind =] theorem voigtEngToMatrix2_add (u v : Fin 3 → ℝ) :
    voigtEngToMatrix2 (u + v) = voigtEngToMatrix2 u + voigtEngToMatrix2 v := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [add_div]

@[simp, grind =] theorem voigtEngToMatrix2_smul (c : ℝ) (v : Fin 3 → ℝ) :
    voigtEngToMatrix2 (c • v) = c • voigtEngToMatrix2 v := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mul_div_assoc]

/-- Every matrix reconstructed by `voigtEngToMatrix2` is symmetric. -/
theorem isSymm_voigtEngToMatrix2 (v : Fin 3 → ℝ) : (voigtEngToMatrix2 v).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- `voigtEngStrainVec2` left-inverts `voigtEngToMatrix2` on `Fin 3 → ℝ`. -/
@[simp, grind =] theorem voigtEngStrainVec2_voigtEngToMatrix2 (v : Fin 3 → ℝ) :
    voigtEngStrainVec2 (voigtEngToMatrix2 v) = v := by
  ext k; fin_cases k <;> simp
  ring

/-- `voigtEngToMatrix2` left-inverts `voigtEngStrainVec2` on symmetric `2 × 2` matrices. -/
@[simp, grind =] theorem voigtEngToMatrix2_voigtEngStrainVec2 {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.IsSymm) : voigtEngToMatrix2 (voigtEngStrainVec2 A) = A := by
  ext i j; fin_cases i <;> fin_cases j
  · rfl
  · simp
  · simp [hA.apply 0 1]
  · rfl

/-- Linear isomorphism between symmetric `2 × 2` real matrices and `Fin 3 → ℝ` via `voigtVec2`. -/
def voigtLinearEquiv2 : PlaneSymmMatrix2 ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun A := voigtVec2 A.1
  map_add' A B := voigtVec2_add A.1 B.1
  map_smul' c A := voigtVec2_smul c A.1
  invFun v := ⟨voigtToMatrix2 v, isSymm_voigtToMatrix2 v⟩
  left_inv A := Subtype.ext (voigtToMatrix2_voigtVec2 A.2)
  right_inv v := voigtVec2_voigtToMatrix2 v

@[simp, grind =] theorem voigtLinearEquiv2_apply (A : PlaneSymmMatrix2) :
    voigtLinearEquiv2 A = voigtVec2 A.1 := by rfl

@[simp, grind =] theorem voigtLinearEquiv2_symm_apply (v : Fin 3 → ℝ) :
    (voigtLinearEquiv2.symm v : Matrix (Fin 2) (Fin 2) ℝ) = voigtToMatrix2 v := by rfl

/-- Linear isomorphism between symmetric `2 × 2` real matrices and `Fin 3 → ℝ` via engineering
strain Voigt coordinates `voigtEngStrainVec2`. -/
noncomputable def voigtEngLinearEquiv2 : PlaneSymmMatrix2 ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun A := voigtEngStrainVec2 A.1
  map_add' A B := voigtEngStrainVec2_add A.1 B.1
  map_smul' c A := voigtEngStrainVec2_smul c A.1
  invFun v := ⟨voigtEngToMatrix2 v, isSymm_voigtEngToMatrix2 v⟩
  left_inv A := Subtype.ext (voigtEngToMatrix2_voigtEngStrainVec2 A.2)
  right_inv v := voigtEngStrainVec2_voigtEngToMatrix2 v

@[simp, grind =] theorem voigtEngLinearEquiv2_apply (A : PlaneSymmMatrix2) :
    voigtEngLinearEquiv2 A = voigtEngStrainVec2 A.1 := by rfl

@[simp, grind =] theorem voigtEngLinearEquiv2_symm_apply (v : Fin 3 → ℝ) :
    (voigtEngLinearEquiv2.symm v : Matrix (Fin 2) (Fin 2) ℝ) = voigtEngToMatrix2 v := by rfl

/-- Frobenius inner product of symmetric `2 × 2` matrices in Voigt coordinates. -/
theorem frobenius_inner_eq_voigt2_sum {A B : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm)
    (hB : B.IsSymm) :
    ⟪A, B⟫_ℝ = ∑ k : Fin 3, voigtMult2 k * voigtVec2 A k * voigtVec2 B k := by
  rw [frobenius_real_inner_eq_sum_mul]
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, voigtMult2_zero, voigtMult2_one, voigtMult2_two,
    voigtVec2_apply, voigtIdx2_zero, voigtIdx2_one, voigtIdx2_two]
  rw [hA.apply 0 1, hB.apply 0 1]; ring

/-- Frobenius inner product of symmetric `2 × 2` matrices as the dot product of `voigtVec2` and
`voigtEngStrainVec2`. -/
theorem frobenius_inner_eq_voigt2_dot_eng {A B : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm)
    (hB : B.IsSymm) :
    ⟪A, B⟫_ℝ = voigtVec2 A ⬝ᵥ voigtEngStrainVec2 B := by
  rw [frobenius_inner_eq_voigt2_sum hA hB, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [voigtEngStrainVec2_eq_voigtMult2_mul_voigtVec2]; ring

/-- The `3 × 3` Voigt matrix representation of a 2D fourth-order tensor. -/
def voigtMatrixOfTensor2 (W : FourthOrderTensor (Fin 2)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b ↦ W (voigtIdx2 a).1 (voigtIdx2 a).2 (voigtIdx2 b).1 (voigtIdx2 b).2

theorem voigtMatrixOfTensor2_def (W : FourthOrderTensor (Fin 2)) :
    voigtMatrixOfTensor2 W =
      Matrix.of fun a b ↦ W (voigtIdx2 a).1 (voigtIdx2 a).2 (voigtIdx2 b).1 (voigtIdx2 b).2 := by
  rfl

@[simp, grind =] theorem voigtMatrixOfTensor2_apply (W : FourthOrderTensor (Fin 2))
    (a b : Fin 3) :
    voigtMatrixOfTensor2 W a b =
      W (voigtIdx2 a).1 (voigtIdx2 a).2 (voigtIdx2 b).1 (voigtIdx2 b).2 := by rfl

@[simp, grind =] theorem voigtMatrixOfTensor2_zero :
    voigtMatrixOfTensor2 (0 : FourthOrderTensor (Fin 2)) = 0 := by ext a b; rfl

@[simp, grind =] theorem voigtMatrixOfTensor2_add (W₁ W₂ : FourthOrderTensor (Fin 2)) :
    voigtMatrixOfTensor2 (W₁ + W₂) = voigtMatrixOfTensor2 W₁ + voigtMatrixOfTensor2 W₂ := by
  ext a b; rfl

@[simp, grind =] theorem voigtMatrixOfTensor2_smul (c : ℝ) (W : FourthOrderTensor (Fin 2)) :
    voigtMatrixOfTensor2 (c • W) = c • voigtMatrixOfTensor2 W := by ext a b; rfl

/-- Major symmetry of a 2D fourth-order tensor implies symmetry of its `3 × 3` Voigt matrix. -/
theorem voigtMatrixOfTensor2_isSymm {W : FourthOrderTensor (Fin 2)} (hW : HasMajorSymm W) :
    (voigtMatrixOfTensor2 W).IsSymm := by
  ext a b; simp only [transpose_apply, voigtMatrixOfTensor2_apply]
  exact hasMajorSymm_iff.mp hW _ _ _ _

/-- Action of a minor-symmetric 2D fourth-order tensor on a symmetric matrix in Voigt form. -/
theorem voigtVec2_applyMatrix {W : FourthOrderTensor (Fin 2)} (hW : HasMinorSymm W)
    {e : Matrix (Fin 2) (Fin 2) ℝ} (he : e.IsSymm) (a : Fin 3) :
    voigtVec2 (applyMatrix W e) a =
      ∑ b : Fin 3, voigtMatrixOfTensor2 W a b * (voigtMult2 b * voigtVec2 e b) := by
  rw [voigtVec2_apply, applyMatrix_apply]
  set i := (voigtIdx2 a).1; set j := (voigtIdx2 a).2
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, voigtMatrixOfTensor2_apply, voigtMult2_zero,
    voigtMult2_one, voigtMult2_two, voigtVec2_apply, voigtIdx2_zero, voigtIdx2_one, voigtIdx2_two]
  rw [(hasMinorSymm_iff.mp hW i j 0 1).2, he.apply 0 1]; ring

/-- Matrix-vector form of the 2D Hooke constitutive law `voigtVec2 (W : e) = C *ᵥ γ(e)`. -/
theorem voigtVec2_applyMatrix_eq_mulVec {W : FourthOrderTensor (Fin 2)} (hW : HasMinorSymm W)
    {e : Matrix (Fin 2) (Fin 2) ℝ} (he : e.IsSymm) :
    voigtVec2 (applyMatrix W e) = voigtMatrixOfTensor2 W *ᵥ voigtEngStrainVec2 e := by
  ext a; rw [voigtVec2_applyMatrix hW he a, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [voigtEngStrainVec2_eq_voigtMult2_mul_voigtVec2]

/-- Voigt quadratic-form expression for the Hooke stored energy on symmetric `2 × 2` strains. -/
theorem hookeStoredEnergy_eq_voigt2_quad {W : FourthOrderTensor (Fin 2)} (hW : HasMinorSymm W)
    {e : Matrix (Fin 2) (Fin 2) ℝ} (he : e.IsSymm) :
    hookeStoredEnergy W e =
      (1 / 2 : ℝ) * ∑ a : Fin 3, ∑ b : Fin 3,
        (voigtMult2 a * voigtVec2 e a) * voigtMatrixOfTensor2 W a b *
          (voigtMult2 b * voigtVec2 e b) := by
  rw [hookeStoredEnergy_def, frobenius_inner_eq_voigt2_sum (applyMatrix_isSymm hW e) he]
  congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [voigtVec2_applyMatrix hW he a, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ ↦ by ring

/-- Engineering-strain Voigt quadratic form for the 2D Hooke stored energy. -/
theorem hookeStoredEnergy_eq_voigt2_eng_quad {W : FourthOrderTensor (Fin 2)} (hW : HasMinorSymm W)
    {e : Matrix (Fin 2) (Fin 2) ℝ} (he : e.IsSymm) :
    hookeStoredEnergy W e =
      (1 / 2 : ℝ) * (voigtEngStrainVec2 e ⬝ᵥ
        (voigtMatrixOfTensor2 W *ᵥ voigtEngStrainVec2 e)) := by
  rw [hookeStoredEnergy_def, frobenius_inner_eq_voigt2_dot_eng (applyMatrix_isSymm hW e) he,
    voigtVec2_applyMatrix_eq_mulVec hW he, dotProduct_comm]

/-- Positive definiteness of the `3 × 3` Voigt matrix implies strict positivity of the 2D Hooke
stored energy on nonzero symmetric strains. -/
theorem hookeStoredEnergy_pos_of_posDef_voigtMatrixOfTensor2 {W : FourthOrderTensor (Fin 2)}
    (hW : HasMinorSymm W) (hPos : (voigtMatrixOfTensor2 W).PosDef)
    {e : Matrix (Fin 2) (Fin 2) ℝ} (he : e.IsSymm) (hne : e ≠ 0) :
    0 < hookeStoredEnergy W e := by
  rw [hookeStoredEnergy_eq_voigt2_eng_quad hW he]
  have hvne : voigtEngStrainVec2 e ≠ 0 := fun h0 ↦ hne <| by
    simpa [voigtEngToMatrix2_voigtEngStrainVec2 he] using congrArg voigtEngToMatrix2 h0
  simpa only [star_trivial] using
    mul_pos (by norm_num : (0 : ℝ) < 1 / 2) (hPos.dotProduct_mulVec_pos hvne)

end VoigtIsomorphism2D

/-! ### Two-Dimensional Orthotropic Plane-Stress Elasticity -/

section OrthotropicPlaneStress

/-- Engineering moduli of a 2D orthotropic plane-stress elastic material: two principal Young's
moduli `e1, e2`, two in-plane directional Poisson's ratios `nu12, nu21`, and shear modulus
`g12`. -/
@[ext]
structure Orthotropic2DModuli where
  /-- Young's modulus $E_1$ along principal axis $1$. -/
  e1 : ℝ
  /-- Young's modulus $E_2$ along principal axis $2$. -/
  e2 : ℝ
  /-- Poisson's ratio $\nu_{12}$ ($2$-contraction per $1$-extension). -/
  nu12 : ℝ
  /-- Poisson's ratio $\nu_{21}$ ($1$-contraction per $2$-extension). -/
  nu21 : ℝ
  /-- In-plane shear modulus $G_{12}$. -/
  g12 : ℝ

namespace Orthotropic2DModuli

/-- Constructs an `Orthotropic2DModuli` from `(e1, e2, nu21, g12)`, setting
`nu12 := nu21 * (e1 / e2)` so Maxwell–Betti reciprocity holds automatically when `e1 ≠ 0`. -/
noncomputable def ofPlaneParam (e1 e2 nu21 g12 : ℝ) : Orthotropic2DModuli where
  e1 := e1
  e2 := e2
  nu12 := nu21 * (e1 / e2)
  nu21 := nu21
  g12 := g12

theorem ofPlaneParam_def (e1 e2 nu21 g12 : ℝ) :
    ofPlaneParam e1 e2 nu21 g12 = ⟨e1, e2, nu21 * (e1 / e2), nu21, g12⟩ := by rfl

@[simp, grind =] theorem ofPlaneParam_e1 (e1 e2 nu21 g12 : ℝ) :
    (ofPlaneParam e1 e2 nu21 g12).e1 = e1 := by rfl

@[simp, grind =] theorem ofPlaneParam_e2 (e1 e2 nu21 g12 : ℝ) :
    (ofPlaneParam e1 e2 nu21 g12).e2 = e2 := by rfl

@[simp, grind =] theorem ofPlaneParam_nu12 (e1 e2 nu21 g12 : ℝ) :
    (ofPlaneParam e1 e2 nu21 g12).nu12 = nu21 * (e1 / e2) := by rfl

@[simp, grind =] theorem ofPlaneParam_nu21 (e1 e2 nu21 g12 : ℝ) :
    (ofPlaneParam e1 e2 nu21 g12).nu21 = nu21 := by rfl

@[simp, grind =] theorem ofPlaneParam_g12 (e1 e2 nu21 g12 : ℝ) :
    (ofPlaneParam e1 e2 nu21 g12).g12 = g12 := by rfl

/-- Maxwell–Betti reciprocity equation `nu12 / e1 = nu21 / e2` for 2D orthotropic moduli. -/
def SatisfiesReciprocity (m : Orthotropic2DModuli) : Prop := m.nu12 / m.e1 = m.nu21 / m.e2

theorem satisfiesReciprocity_def (m : Orthotropic2DModuli) :
    m.SatisfiesReciprocity = (m.nu12 / m.e1 = m.nu21 / m.e2) := by rfl

@[simp, grind =] theorem satisfiesReciprocity_iff (m : Orthotropic2DModuli) :
    m.SatisfiesReciprocity ↔ m.nu12 / m.e1 = m.nu21 / m.e2 := Iff.rfl

/-- `ofPlaneParam` satisfies Maxwell–Betti reciprocity whenever `e1 ≠ 0`. -/
theorem satisfiesReciprocity_ofPlaneParam {e1 : ℝ} (he1 : e1 ≠ 0) (e2 nu21 g12 : ℝ) :
    (ofPlaneParam e1 e2 nu21 g12).SatisfiesReciprocity := by
  simp only [satisfiesReciprocity_iff, ofPlaneParam_nu12, ofPlaneParam_e1, ofPlaneParam_nu21,
    ofPlaneParam_e2]
  field_simp [he1]

/-- The `3 × 3` orthotropic plane-stress Voigt compliance matrix mapping `(σ₁₁, σ₂₂, σ₁₂)` to
engineering strains `(ε₁₁, ε₂₂, γ₁₂)`. -/
noncomputable def planeStressCompliance (m : Orthotropic2DModuli) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 / m.e1 | 0, 1 => -m.nu21 / m.e2 | 0, 2 => 0
    | 1, 0 => -m.nu12 / m.e1 | 1, 1 => 1 / m.e2 | 1, 2 => 0
    | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 / m.g12

theorem planeStressCompliance_def (m : Orthotropic2DModuli) :
    m.planeStressCompliance = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 1 / m.e1 | 0, 1 => -m.nu21 / m.e2 | 0, 2 => 0
      | 1, 0 => -m.nu12 / m.e1 | 1, 1 => 1 / m.e2 | 1, 2 => 0
      | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 / m.g12 := by rfl

@[simp, grind =] theorem planeStressCompliance_apply (m : Orthotropic2DModuli) (i j : Fin 3) :
    m.planeStressCompliance i j =
      match i, j with
      | 0, 0 => 1 / m.e1 | 0, 1 => -m.nu21 / m.e2 | 0, 2 => 0
      | 1, 0 => -m.nu12 / m.e1 | 1, 1 => 1 / m.e2 | 1, 2 => 0
      | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 / m.g12 := by rfl

/-- The `3 × 3` orthotropic plane-stress Voigt stiffness matrix mapping engineering strains
`(ε₁₁, ε₂₂, γ₁₂)` to stresses `(σ₁₁, σ₂₂, σ₁₂)`. -/
noncomputable def planeStressStiffness (m : Orthotropic2DModuli) : Matrix (Fin 3) (Fin 3) ℝ :=
  let d := 1 - m.nu12 * m.nu21
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => m.e1 / d | 0, 1 => m.nu21 * m.e1 / d | 0, 2 => 0
    | 1, 0 => m.nu12 * m.e2 / d | 1, 1 => m.e2 / d | 1, 2 => 0
    | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => m.g12

theorem planeStressStiffness_def (m : Orthotropic2DModuli) :
    m.planeStressStiffness =
      let d := 1 - m.nu12 * m.nu21
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => m.e1 / d | 0, 1 => m.nu21 * m.e1 / d | 0, 2 => 0
        | 1, 0 => m.nu12 * m.e2 / d | 1, 1 => m.e2 / d | 1, 2 => 0
        | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => m.g12 := by rfl

@[simp, grind =] theorem planeStressStiffness_apply (m : Orthotropic2DModuli) (i j : Fin 3) :
    m.planeStressStiffness i j =
      match i, j with
      | 0, 0 => m.e1 / (1 - m.nu12 * m.nu21)
      | 0, 1 => m.nu21 * m.e1 / (1 - m.nu12 * m.nu21) | 0, 2 => 0
      | 1, 0 => m.nu12 * m.e2 / (1 - m.nu12 * m.nu21)
      | 1, 1 => m.e2 / (1 - m.nu12 * m.nu21) | 1, 2 => 0
      | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => m.g12 := by rfl

/-- The plane-stress compliance matrix is symmetric iff Maxwell–Betti reciprocity holds. -/
theorem planeStressCompliance_isSymm_iff (m : Orthotropic2DModuli) :
    m.planeStressCompliance.IsSymm ↔ m.SatisfiesReciprocity := by
  constructor
  · intro h
    have h01 : -m.nu12 / m.e1 = -m.nu21 / m.e2 := h.apply 0 1
    rw [satisfiesReciprocity_iff]
    linarith [neg_div m.e1 m.nu12, neg_div m.e2 m.nu21]
  · intro h; ext i j; fin_cases i <;> fin_cases j
    · rfl
    · change -m.nu12 / m.e1 = -m.nu21 / m.e2
      rw [neg_div, neg_div, (satisfiesReciprocity_iff m).mp h]
    · rfl
    · change -m.nu21 / m.e2 = -m.nu12 / m.e1
      rw [neg_div, neg_div, (satisfiesReciprocity_iff m).mp h]
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl

/-- When `1 - nu12 * nu21 ≠ 0`, the plane-stress stiffness matrix is symmetric iff
`nu21 * e1 = nu12 * e2`. -/
theorem planeStressStiffness_isSymm_iff (m : Orthotropic2DModuli)
    (hΔ : 1 - m.nu12 * m.nu21 ≠ 0) :
    m.planeStressStiffness.IsSymm ↔ m.nu21 * m.e1 = m.nu12 * m.e2 := by
  constructor
  · intro h
    have h01 : m.nu12 * m.e2 / (1 - m.nu12 * m.nu21) =
        m.nu21 * m.e1 / (1 - m.nu12 * m.nu21) := h.apply 0 1
    exact (mul_right_cancel₀ hΔ ((div_eq_div_iff hΔ hΔ).mp h01)).symm
  · intro h; ext i j; fin_cases i <;> fin_cases j
    · rfl
    · change m.nu12 * m.e2 / (1 - m.nu12 * m.nu21) = m.nu21 * m.e1 / (1 - m.nu12 * m.nu21)
      rw [h]
    · rfl
    · change m.nu21 * m.e1 / (1 - m.nu12 * m.nu21) = m.nu12 * m.e2 / (1 - m.nu12 * m.nu21)
      rw [h]
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl

/-- When `e1 ≠ 0`, `e2 ≠ 0`, and `1 - nu12 * nu21 ≠ 0`, the plane-stress stiffness matrix is
symmetric iff Maxwell–Betti reciprocity holds. -/
theorem planeStressStiffness_isSymm_iff_reciprocity (m : Orthotropic2DModuli)
    (he1 : m.e1 ≠ 0) (he2 : m.e2 ≠ 0) (hΔ : 1 - m.nu12 * m.nu21 ≠ 0) :
    m.planeStressStiffness.IsSymm ↔ m.SatisfiesReciprocity := by
  rw [planeStressStiffness_isSymm_iff m hΔ, satisfiesReciprocity_iff]
  constructor
  · intro h; field_simp [he1, he2]; linarith
  · intro h; have h' := (div_eq_div_iff he1 he2).mp h; linarith

/-- Uniaxial response along principal axis `1` for plane-stress compliance. -/
theorem planeStressCompliance_mulVec_uniaxial1 (m : Orthotropic2DModuli) (σ1 : ℝ) :
    m.planeStressCompliance *ᵥ ![σ1, 0, 0] = ![σ1 / m.e1, -m.nu12 * (σ1 / m.e1), 0] := by
  ext i; fin_cases i <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, planeStressCompliance_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] <;>
    norm_num <;> ring

/-- Pure shear response for plane-stress compliance. -/
theorem planeStressCompliance_mulVec_pureShear (m : Orthotropic2DModuli) (τ12 : ℝ) :
    m.planeStressCompliance *ᵥ ![0, 0, τ12] = ![0, 0, τ12 / m.g12] := by
  ext i; fin_cases i <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, planeStressCompliance_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] <;>
    norm_num
  ring

/-- Right inverse identity `S * C = 1` for 2D orthotropic plane-stress compliance and stiffness. -/
theorem planeStressCompliance_mul_planeStressStiffness (m : Orthotropic2DModuli)
    (he1 : m.e1 ≠ 0) (he2 : m.e2 ≠ 0) (hg12 : m.g12 ≠ 0) (hΔ : 1 - m.nu12 * m.nu21 ≠ 0) :
    m.planeStressCompliance * m.planeStressStiffness = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    first
    | (rw [Matrix.one_apply_eq]; simp only [Matrix.mul_apply, Fin.sum_univ_three,
        planeStressCompliance_apply, planeStressStiffness_apply];
        field_simp [he1, he2, hg12, hΔ]; ring)
    | (rw [Matrix.one_apply_ne (by decide)]; simp only [Matrix.mul_apply, Fin.sum_univ_three,
        planeStressCompliance_apply, planeStressStiffness_apply];
        field_simp [he1, he2, hg12, hΔ]; ring)

/-- Left inverse identity `C * S = 1` for 2D orthotropic plane-stress stiffness and compliance. -/
theorem planeStressStiffness_mul_planeStressCompliance (m : Orthotropic2DModuli)
    (he1 : m.e1 ≠ 0) (he2 : m.e2 ≠ 0) (hg12 : m.g12 ≠ 0) (hΔ : 1 - m.nu12 * m.nu21 ≠ 0) :
    m.planeStressStiffness * m.planeStressCompliance = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    first
    | (rw [Matrix.one_apply_eq]; simp only [Matrix.mul_apply, Fin.sum_univ_three,
        planeStressStiffness_apply, planeStressCompliance_apply];
        field_simp [he1, he2, hg12, hΔ]; ring)
    | (rw [Matrix.one_apply_ne (by decide)]; simp only [Matrix.mul_apply, Fin.sum_univ_three,
        planeStressStiffness_apply, planeStressCompliance_apply];
        field_simp [he1, he2, hg12, hΔ]; ring)

/-- Full characterization of positive definiteness for `planeStressCompliance`. -/
theorem posDef_planeStressCompliance_iff_full (m : Orthotropic2DModuli) :
    m.planeStressCompliance.PosDef ↔
      m.SatisfiesReciprocity ∧ 0 < m.e1 ∧ 0 < m.e2 ∧ 0 < m.g12 ∧ 0 < 1 - m.nu12 * m.nu21 := by
  constructor
  · intro hpos
    have hSyl := isSylvesterPosDef3_iff.mp (posDef_iff_isSylvesterPosDef3.mp hpos)
    have hrec : m.SatisfiesReciprocity := (planeStressCompliance_isSymm_iff m).mp hSyl.1
    have he1 : 0 < m.e1 := one_div_pos.mp (by simpa using hpos.diag_pos (i := 0))
    have he2 : 0 < m.e2 := one_div_pos.mp (by simpa using hpos.diag_pos (i := 1))
    have hg12 : 0 < m.g12 := one_div_pos.mp (by simpa using hpos.diag_pos (i := 2))
    have hmin_eq : m.planeStressCompliance 0 0 * m.planeStressCompliance 1 1 -
        m.planeStressCompliance 0 1 * m.planeStressCompliance 1 0 =
        (1 - m.nu12 * m.nu21) / (m.e1 * m.e2) := by
      simp [planeStressCompliance_apply]; field_simp [he1.ne', he2.ne']
    have hΔ : 0 < 1 - m.nu12 * m.nu21 := by
      have hd : 0 < (1 - m.nu12 * m.nu21) / (m.e1 * m.e2) := hmin_eq ▸ hSyl.2.2.1
      exact (div_pos_iff_of_pos_right (mul_pos he1 he2)).mp hd
    exact ⟨hrec, he1, he2, hg12, hΔ⟩
  · rintro ⟨hrec, he1, he2, hg12, hΔ⟩
    refine posDef_iff_isSylvesterPosDef3.mpr (isSylvesterPosDef3_iff.mpr ⟨?_, ?_, ?_, ?_⟩)
    · exact (planeStressCompliance_isSymm_iff m).mpr hrec
    · simp [planeStressCompliance_apply, he1]
    · have hmin_eq : m.planeStressCompliance 0 0 * m.planeStressCompliance 1 1 -
          m.planeStressCompliance 0 1 * m.planeStressCompliance 1 0 =
          (1 - m.nu12 * m.nu21) / (m.e1 * m.e2) := by
        simp [planeStressCompliance_apply]; field_simp [he1.ne', he2.ne']
      rw [hmin_eq]; positivity
    · have hdet_eq : m.planeStressCompliance.det =
          (1 - m.nu12 * m.nu21) / (m.e1 * m.e2 * m.g12) := by
        rw [Matrix.det_fin_three]; simp [planeStressCompliance_apply]
        field_simp [he1.ne', he2.ne', hg12.ne']
      rw [hdet_eq]; positivity

/-- Positive definiteness of `planeStressCompliance` under Maxwell–Betti reciprocity. -/
theorem posDef_planeStressCompliance_iff (m : Orthotropic2DModuli)
    (hrec : m.SatisfiesReciprocity) :
    m.planeStressCompliance.PosDef ↔
      0 < m.e1 ∧ 0 < m.e2 ∧ 0 < m.g12 ∧ 0 < 1 - m.nu12 * m.nu21 := by
  rw [posDef_planeStressCompliance_iff_full]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hrec, h⟩⟩

/-- Full characterization of positive definiteness for `planeStressStiffness`. -/
theorem posDef_planeStressStiffness_iff_full (m : Orthotropic2DModuli) :
    m.planeStressStiffness.PosDef ↔
      m.SatisfiesReciprocity ∧ 0 < m.e1 ∧ 0 < m.e2 ∧ 0 < m.g12 ∧ 0 < 1 - m.nu12 * m.nu21 := by
  constructor
  · intro hC
    have hg12 : 0 < m.g12 := by simpa using hC.diag_pos (i := 2)
    have he1d : 0 < m.e1 / (1 - m.nu12 * m.nu21) := by simpa using hC.diag_pos (i := 0)
    have he2d : 0 < m.e2 / (1 - m.nu12 * m.nu21) := by simpa using hC.diag_pos (i := 1)
    have hΔne : 1 - m.nu12 * m.nu21 ≠ 0 := fun h0 ↦ by simp [h0] at he1d
    have hSyl := isSylvesterPosDef3_iff.mp (posDef_iff_isSylvesterPosDef3.mp hC)
    have hmin_eq : m.planeStressStiffness 0 0 * m.planeStressStiffness 1 1 -
        m.planeStressStiffness 0 1 * m.planeStressStiffness 1 0 =
        m.e1 * m.e2 / (1 - m.nu12 * m.nu21) := by
      simp [planeStressStiffness_apply]; field_simp [hΔne]
    have he12d : 0 < m.e1 * m.e2 / (1 - m.nu12 * m.nu21) := hmin_eq ▸ hSyl.2.2.1
    have he12d' : 0 < (m.e1 / (1 - m.nu12 * m.nu21)) * m.e2 := by
      simpa only [div_mul_eq_mul_div] using he12d
    have he2 : 0 < m.e2 := (mul_pos_iff_of_pos_left he1d).mp he12d'
    have hΔ : 0 < 1 - m.nu12 * m.nu21 := (div_pos_iff_of_pos_left he2).mp he2d
    have he1 : 0 < m.e1 := (div_pos_iff_of_pos_right hΔ).mp he1d
    have hrec : m.SatisfiesReciprocity :=
      (planeStressStiffness_isSymm_iff_reciprocity m he1.ne' he2.ne' hΔ.ne').mp
        (Matrix.isHermitian_iff_isSymm.mp hC.isHermitian)
    exact ⟨hrec, he1, he2, hg12, hΔ⟩
  · rintro ⟨hrec, he1, he2, hg12, hΔ⟩
    refine posDef_iff_isSylvesterPosDef3.mpr (isSylvesterPosDef3_iff.mpr ⟨?_, ?_, ?_, ?_⟩)
    · exact (planeStressStiffness_isSymm_iff_reciprocity m he1.ne' he2.ne' hΔ.ne').mpr hrec
    · simp only [planeStressStiffness_apply]; positivity
    · have hmin_eq : m.planeStressStiffness 0 0 * m.planeStressStiffness 1 1 -
          m.planeStressStiffness 0 1 * m.planeStressStiffness 1 0 =
          m.e1 * m.e2 / (1 - m.nu12 * m.nu21) := by
        simp [planeStressStiffness_apply]; field_simp [hΔ.ne']
      rw [hmin_eq]; positivity
    · have hdet_eq : m.planeStressStiffness.det =
          m.e1 * m.e2 * m.g12 / (1 - m.nu12 * m.nu21) := by
        rw [Matrix.det_fin_three]; simp [planeStressStiffness_apply]
        field_simp [hΔ.ne']
      rw [hdet_eq]; positivity

/-- Positive definiteness of `planeStressStiffness` under Maxwell–Betti reciprocity. -/
theorem posDef_planeStressStiffness_iff (m : Orthotropic2DModuli)
    (hrec : m.SatisfiesReciprocity) :
    m.planeStressStiffness.PosDef ↔
      0 < m.e1 ∧ 0 < m.e2 ∧ 0 < m.g12 ∧ 0 < 1 - m.nu12 * m.nu21 := by
  rw [posDef_planeStressStiffness_iff_full]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hrec, h⟩⟩

/-- Plane-stress compliance is positive definite iff plane-stress stiffness is positive definite. -/
theorem posDef_planeStressCompliance_iff_posDef_planeStressStiffness (m : Orthotropic2DModuli) :
    m.planeStressCompliance.PosDef ↔ m.planeStressStiffness.PosDef :=
  (posDef_planeStressCompliance_iff_full m).trans (posDef_planeStressStiffness_iff_full m).symm

end Orthotropic2DModuli

end OrthotropicPlaneStress

/-! ### Examples and Counterexamples -/

section Examples

/-- Example of an anisotropic 2D orthotropic plane-stress material constructed via
`Orthotropic2DModuli.ofPlaneParam` satisfying reciprocity, positive-definite compliance and
stiffness, and two-sided matrix inversion. -/
theorem exists_orthotropic2DModuli_compatible_posDef :
    ∃ m : Orthotropic2DModuli,
      m.SatisfiesReciprocity ∧ m.planeStressCompliance.PosDef ∧
        m.planeStressStiffness.PosDef ∧
        m.planeStressCompliance * m.planeStressStiffness = 1 ∧
        m.planeStressStiffness * m.planeStressCompliance = 1 := by
  let m : Orthotropic2DModuli := Orthotropic2DModuli.ofPlaneParam 10 20 (1 / 4) 5
  have hrec : m.SatisfiesReciprocity :=
    Orthotropic2DModuli.satisfiesReciprocity_ofPlaneParam (by norm_num) 20 (1 / 4) 5
  have he1 : m.e1 ≠ 0 := by simp [m]
  have he2 : m.e2 ≠ 0 := by simp [m]
  have hg12 : m.g12 ≠ 0 := by simp [m]
  have hΔ : 1 - m.nu12 * m.nu21 ≠ 0 := by simp [m]; norm_num
  have hposC : m.planeStressCompliance.PosDef := by
    rw [Orthotropic2DModuli.posDef_planeStressCompliance_iff m hrec]
    simp [m]; norm_num
  have hposK : m.planeStressStiffness.PosDef :=
    (Orthotropic2DModuli.posDef_planeStressCompliance_iff_posDef_planeStressStiffness m).mp hposC
  exact ⟨m, hrec, hposC, hposK,
    Orthotropic2DModuli.planeStressCompliance_mul_planeStressStiffness m he1 he2 hg12 hΔ,
    Orthotropic2DModuli.planeStressStiffness_mul_planeStressCompliance m he1 he2 hg12 hΔ⟩

/-- Counterexample showing that violating Maxwell–Betti reciprocity breaks symmetry of both
plane-stress compliance and stiffness and positive definiteness of compliance, even when
`e1`, `e2`, `g12`, and `1 - nu12 * nu21` are positive. -/
theorem exists_orthotropic2DModuli_not_reciprocity :
    ∃ m : Orthotropic2DModuli,
      0 < m.e1 ∧ 0 < m.e2 ∧ 0 < m.g12 ∧ 0 < 1 - m.nu12 * m.nu21 ∧
        ¬ m.SatisfiesReciprocity ∧ ¬ m.planeStressCompliance.IsSymm ∧
        ¬ m.planeStressStiffness.IsSymm ∧ ¬ m.planeStressCompliance.PosDef := by
  let m : Orthotropic2DModuli :=
    { e1 := 1, e2 := 2, nu12 := 1 / 4, nu21 := 1 / 4, g12 := 1 }
  have hnot : ¬ m.SatisfiesReciprocity := by
    simp [Orthotropic2DModuli.satisfiesReciprocity_iff, m]; norm_num
  have hnotC : ¬ m.planeStressCompliance.IsSymm := fun h ↦
    hnot ((Orthotropic2DModuli.planeStressCompliance_isSymm_iff m).mp h)
  have hnotK : ¬ m.planeStressStiffness.IsSymm := fun h ↦
    hnot ((Orthotropic2DModuli.planeStressStiffness_isSymm_iff_reciprocity m
      (by norm_num [m]) (by norm_num [m]) (by norm_num [m])).mp h)
  have hnotPos : ¬ m.planeStressCompliance.PosDef := fun h ↦
    hnot ((Orthotropic2DModuli.posDef_planeStressCompliance_iff_full m).mp h).1
  exact ⟨m, by norm_num [m], by norm_num [m], by norm_num [m], by norm_num [m],
    hnot, hnotC, hnotK, hnotPos⟩

/-- Counterexample showing that violating `0 < 1 - nu12 * nu21` while satisfying reciprocity and
`0 < e1, e2, g12` breaks positive definiteness of both compliance and stiffness. -/
theorem exists_orthotropic2DModuli_not_posDef_of_poisson_bound :
    ∃ m : Orthotropic2DModuli,
      m.SatisfiesReciprocity ∧ 0 < m.e1 ∧ 0 < m.e2 ∧ 0 < m.g12 ∧
        ¬ (0 < 1 - m.nu12 * m.nu21) ∧
        ¬ m.planeStressCompliance.PosDef ∧ ¬ m.planeStressStiffness.PosDef := by
  let m : Orthotropic2DModuli :=
    { e1 := 1, e2 := 1, nu12 := 2, nu21 := 2, g12 := 1 }
  have hrec : m.SatisfiesReciprocity := by
    simp [Orthotropic2DModuli.satisfiesReciprocity_iff, m]
  have hbad : ¬ (0 < 1 - m.nu12 * m.nu21) := by norm_num [m]
  exact ⟨m, hrec, by norm_num [m], by norm_num [m], by norm_num [m], hbad,
    fun h ↦ hbad ((Orthotropic2DModuli.posDef_planeStressCompliance_iff m hrec).mp h).2.2.2,
    fun h ↦ hbad ((Orthotropic2DModuli.posDef_planeStressStiffness_iff m hrec).mp h).2.2.2⟩

end Examples

end Elasticity
