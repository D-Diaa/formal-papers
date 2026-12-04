module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.MetricSpace.Basic
public import TauCeti.LinearAlgebra.Matrix.CrossProduct

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.RepresentationTheory.SU2.Adjoint

/-!
# Rodrigues's Rotation Formula, Angle-Vector Parameterization, and Spherical SAS Trigonometry

Three-dimensional rotation matrices on `Fin 3 → ℝ` and `Matrix.specialOrthogonalGroup (Fin 3) ℝ`
via Rodrigues's exponential formula, orthonormal frame conjugation, the angle-vector ball map, and
spherical triangle side-angle-side identities:

* **Rodrigues formula (`Matrix.rodrigues`)**: built on `TauCeti.crossProductMatrix ℝ n`, giving
  `rodrigues n θ = I₃ + sin θ • crossProductMatrix ℝ n + (1 - cos θ) • (crossProductMatrix ℝ n)^2`,
  vector action, periodicity, antipodal invariance `rodrigues (-n) (-θ) = rodrigues n θ`, group
  closure in `Matrix.specialOrthogonalGroup (Fin 3) ℝ`, and conjugation equivariance.
* **Coordinate rotations and orthonormal frame formula (`Matrix.rotX`, `Matrix.rotY`,
  `Matrix.rotZ`, `Matrix.rodrigues_eq_frame_mul_rotZ`)**: explicit matrices for coordinate-axis
  rotations and similarity reduction of `rodrigues n θ` to `rotZ θ` in any positively oriented
  orthonormal frame `[n₁, n₂, n]`.
* **Trace, fixed-axis characterization, and axis–angle uniqueness**: `trace (rodrigues n θ) =
  1 + 2 * cos θ`, identity criterion `cos θ = 1`, eigenvector line characterization, and exact
  uniqueness of `(n, θ)` modulo `(±n, ±θ + 2πk)`.
* **Angle-vector map (`Matrix.angleVectorRot`)**: continuous surjection from the closed Euclidean
  ball `v ⬝ᵥ v ≤ π ^ 2` onto `Matrix.specialOrthogonalGroup (Fin 3) ℝ` which is injective on the
  open ball `v ⬝ᵥ v < π ^ 2` and identifies antipodal boundary points `±(π • n)`.
* **Spherical triangle side-angle-side laws (`EuclideanGeometry.sphericalCosRule`,
  `EuclideanGeometry.sphericalSASThirdSide`, `EuclideanGeometry.sphericalSASAngle`)**: spherical
  laws of cosines and sines for side lengths `a, b ∈ (0, π)` and included angle `C ∈ (0, π)`,
  unique branch existence in `(0, π)`, and strict monotonicity of `A` in `a`.

## Main declarations

* `Matrix.rodrigues`, `Matrix.rodrigues_def`, `Matrix.rodrigues_mulVec`,
  `Matrix.rodrigues_mulVec_of_unit`, `Matrix.rodrigues_zero`, `Matrix.rodrigues_zero_axis`,
  `Matrix.rodrigues_neg_neg`, `Matrix.rodrigues_mulVec_self`, `Matrix.rodrigues_transpose`,
  `Matrix.rodrigues_add`, `Matrix.rodrigues_two_pi`, `Matrix.rodrigues_add_two_pi`,
  `Matrix.rodrigues_sub_two_pi`, `Matrix.rodrigues_neg_two_pi_sub`,
  `Matrix.rodrigues_mem_specialOrthogonalGroup`, `Matrix.rodrigues_conj`.
* `Matrix.rotX`, `Matrix.rotY`, `Matrix.rotZ`, `Matrix.rotX_eq`, `Matrix.rotY_eq`, `Matrix.rotZ_eq`,
  `Matrix.rotZ_conj_rotY`, `Matrix.rodrigues_eq_frame_mul_rotZ`,
  `Matrix.rotX_mem_specialOrthogonalGroup`, `Matrix.rotY_mem_specialOrthogonalGroup`,
  `Matrix.rotZ_mem_specialOrthogonalGroup`.
* `Matrix.trace_rodrigues`, `Matrix.rodrigues_eq_one_iff`,
  `Matrix.rodrigues_mulVec_eq_self_iff`, `Matrix.rodrigues_eq_rodrigues_iff`.
* `Matrix.angleVectorRot`, `Matrix.angleVectorRot_zero`, `Matrix.angleVectorRot_smul`,
  `Matrix.angleVectorRot_neg_pi`, `Matrix.angleVectorRot_mem_specialOrthogonalGroup`,
  `Matrix.continuous_angleVectorRot`, `Matrix.angleVectorRot_injOn_openBall`,
  `Matrix.exists_angleVectorRot_eq`.
* `EuclideanGeometry.sphericalCosRule`, `EuclideanGeometry.sphericalCosRule_def`,
  `EuclideanGeometry.sphericalCosRule_lt_one`, `EuclideanGeometry.neg_one_lt_sphericalCosRule`,
  `EuclideanGeometry.sphericalSASThirdSide`, `EuclideanGeometry.cos_sphericalSASThirdSide`,
  `EuclideanGeometry.sphericalSASThirdSide_mem_Ioo`, `EuclideanGeometry.spherical_trig_pythagorean`,
  `EuclideanGeometry.sphericalSASAngle`, `EuclideanGeometry.cos_sphericalSASAngle`,
  `EuclideanGeometry.sin_sphericalSASAngle`, `EuclideanGeometry.sphericalSASAngle_mem_Ioo`,
  `EuclideanGeometry.spherical_law_of_sines`, `EuclideanGeometry.strictMonoOn_sphericalSASAngle`.
-/

public section

open scoped Matrix

namespace Matrix

/-! ### 1. Rodrigues's rotation formula via `TauCeti.crossProductMatrix` -/

private lemma crossProductMatrix_sq_mulVec (n v : Fin 3 → ℝ) :
    (TauCeti.crossProductMatrix ℝ n * TauCeti.crossProductMatrix ℝ n) *ᵥ v =
      (n ⬝ᵥ v) • n - (n ⬝ᵥ n) • v := by
  rw [← mulVec_mulVec, TauCeti.crossProductMatrix_mulVec, TauCeti.crossProductMatrix_mulVec,
    cross_cross_eq_smul_sub_smul']

/-- Rodrigues's rotation matrix
`R(n, θ) = I₃ + sin θ • crossProductMatrix ℝ n + (1 - cos θ) • (crossProductMatrix ℝ n)^2`
representing rotation by angle `θ` about axis `n` when `n` is a unit vector. -/
noncomputable def rodrigues (n : Fin 3 → ℝ) (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  1 + Real.sin θ • TauCeti.crossProductMatrix ℝ n +
    (1 - Real.cos θ) • (TauCeti.crossProductMatrix ℝ n * TauCeti.crossProductMatrix ℝ n)

/-- Unfolding lemma for `Matrix.rodrigues`. -/
theorem rodrigues_def (n : Fin 3 → ℝ) (θ : ℝ) :
    rodrigues n θ =
      1 + Real.sin θ • TauCeti.crossProductMatrix ℝ n +
        (1 - Real.cos θ) • (TauCeti.crossProductMatrix ℝ n * TauCeti.crossProductMatrix ℝ n) := by
  rfl

/-- Vector action of `rodrigues n θ` on `v : Fin 3 → ℝ`. -/
theorem rodrigues_mulVec (n : Fin 3 → ℝ) (θ : ℝ) (v : Fin 3 → ℝ) :
    rodrigues n θ *ᵥ v =
      v + Real.sin θ • (n ⨯₃ v) + (1 - Real.cos θ) • ((n ⬝ᵥ v) • n - (n ⬝ᵥ n) • v) := by
  simp [rodrigues, add_mulVec, smul_mulVec, crossProductMatrix_sq_mulVec]

/-- Simplified vector action of `rodrigues n θ` when `n` is a unit vector (`n ⬝ᵥ n = 1`). -/
theorem rodrigues_mulVec_of_unit {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (θ : ℝ) (v : Fin 3 → ℝ) :
    rodrigues n θ *ᵥ v =
      Real.cos θ • v + Real.sin θ • (n ⨯₃ v) + ((1 - Real.cos θ) * (n ⬝ᵥ v)) • n := by
  rw [rodrigues_mulVec, hn]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, one_mul]
  ring

/-- Rotation by angle `0` is the identity matrix. -/
@[simp]
theorem rodrigues_zero (n : Fin 3 → ℝ) : rodrigues n 0 = 1 := by
  simp [rodrigues]

/-- Rotation about the zero vector is the identity matrix. -/
@[simp]
theorem rodrigues_zero_axis (θ : ℝ) : rodrigues 0 θ = 1 := by
  simp [rodrigues]

/-- Negating both axis and angle preserves the rotation matrix: `R(-n, -θ) = R(n, θ)`. -/
@[simp]
theorem rodrigues_neg_neg (n : Fin 3 → ℝ) (θ : ℝ) : rodrigues (-n) (-θ) = rodrigues n θ := by
  simp [rodrigues, Real.sin_neg, Real.cos_neg]

/-- A unit rotation axis `n` is fixed by `rodrigues n θ`. -/
theorem rodrigues_mulVec_self {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (θ : ℝ) :
    rodrigues n θ *ᵥ n = n := by
  rw [rodrigues_mulVec_of_unit hn, hn, cross_self]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_zero, add_zero, mul_one]
  ring

/-- Transpose of `rodrigues n θ`: `(rodrigues n θ)ᵀ = rodrigues n (-θ)`. -/
theorem rodrigues_transpose (n : Fin 3 → ℝ) (θ : ℝ) :
    (rodrigues n θ)ᵀ = rodrigues n (-θ) := by
  rw [rodrigues, rodrigues, transpose_add, transpose_add, transpose_one, transpose_smul,
    transpose_smul, transpose_mul, TauCeti.transpose_crossProductMatrix, neg_mul_neg,
    Real.sin_neg, Real.cos_neg, smul_neg, neg_smul]

/-- Angle addition law for rotations about the same unit axis `n`. -/
theorem rodrigues_add {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (θ₁ θ₂ : ℝ) :
    rodrigues n (θ₁ + θ₂) = rodrigues n θ₁ * rodrigues n θ₂ := by
  refine ext_iff_mulVec.mpr fun v => ?_
  rw [← mulVec_mulVec, rodrigues_mulVec_of_unit hn, rodrigues_mulVec_of_unit hn,
    rodrigues_mulVec_of_unit hn]
  have h1 : n ⬝ᵥ (Real.cos θ₂ • v + Real.sin θ₂ • (n ⨯₃ v) +
      ((1 - Real.cos θ₂) * (n ⬝ᵥ v)) • n) = n ⬝ᵥ v := by
    simp only [dotProduct_add, dotProduct_smul, dot_self_cross, hn, smul_eq_mul, mul_zero,
      mul_one, add_zero]
    ring
  have h2 : n ⨯₃ (Real.cos θ₂ • v + Real.sin θ₂ • (n ⨯₃ v) +
      ((1 - Real.cos θ₂) * (n ⬝ᵥ v)) • n) =
      Real.cos θ₂ • (n ⨯₃ v) + Real.sin θ₂ • ((n ⬝ᵥ v) • n - v) := by
    rw [map_add, map_add, map_smul, map_smul, map_smul, cross_self, smul_zero, add_zero,
      cross_cross_eq_smul_sub_smul', hn, one_smul]
  rw [h1, h2, Real.cos_add, Real.sin_add]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- `rodrigues n (2 * π) = 1`. -/
@[simp]
theorem rodrigues_two_pi (n : Fin 3 → ℝ) : rodrigues n (2 * Real.pi) = 1 := by
  simp [rodrigues, Real.sin_two_pi, Real.cos_two_pi]

/-- Adding `2 * π` to the rotation angle does not change `rodrigues n θ`. -/
theorem rodrigues_add_two_pi (n : Fin 3 → ℝ) (θ : ℝ) :
    rodrigues n (θ + 2 * Real.pi) = rodrigues n θ := by
  simp [rodrigues, Real.sin_add_two_pi, Real.cos_add_two_pi]

/-- Subtracting `2 * π` from the rotation angle does not change `rodrigues n θ`. -/
theorem rodrigues_sub_two_pi (n : Fin 3 → ℝ) (θ : ℝ) :
    rodrigues n (θ - 2 * Real.pi) = rodrigues n θ := by
  have h := rodrigues_add_two_pi n (θ - 2 * Real.pi)
  rw [sub_add_cancel] at h
  exact h.symm

/-- Identity `R(-n, 2 * π - θ) = R(n, θ)`. -/
theorem rodrigues_neg_two_pi_sub (n : Fin 3 → ℝ) (θ : ℝ) :
    rodrigues (-n) (2 * Real.pi - θ) = rodrigues n θ := by
  have h : 2 * Real.pi - θ = (-θ) + 2 * Real.pi := by ring
  rw [h, rodrigues_add_two_pi, rodrigues_neg_neg]

private lemma rodrigues_apply (n : Fin 3 → ℝ) (θ : ℝ) :
    rodrigues n θ 0 0 = 1 + (1 - Real.cos θ) * (-n 2 * n 2 - n 1 * n 1) ∧
    rodrigues n θ 0 1 = Real.sin θ * (-n 2) + (1 - Real.cos θ) * (n 1 * n 0) ∧
    rodrigues n θ 0 2 = Real.sin θ * n 1 + (1 - Real.cos θ) * (n 2 * n 0) ∧
    rodrigues n θ 1 0 = Real.sin θ * n 2 + (1 - Real.cos θ) * (n 0 * n 1) ∧
    rodrigues n θ 1 1 = 1 + (1 - Real.cos θ) * (-n 2 * n 2 - n 0 * n 0) ∧
    rodrigues n θ 1 2 = Real.sin θ * (-n 0) + (1 - Real.cos θ) * (n 2 * n 1) ∧
    rodrigues n θ 2 0 = Real.sin θ * (-n 1) + (1 - Real.cos θ) * (n 0 * n 2) ∧
    rodrigues n θ 2 1 = Real.sin θ * n 0 + (1 - Real.cos θ) * (n 1 * n 2) ∧
    rodrigues n θ 2 2 = 1 + (1 - Real.cos θ) * (-n 1 * n 1 - n 0 * n 0) := by
  have h01 : (if (0 : Fin 3) = 1 then (1 : ℝ) else 0) = 0 := by norm_num
  have h02 : (if (0 : Fin 3) = 2 then (1 : ℝ) else 0) = 0 := by norm_num
  have h10 : (if (1 : Fin 3) = 0 then (1 : ℝ) else 0) = 0 := by norm_num
  have h12 : (if (1 : Fin 3) = 2 then (1 : ℝ) else 0) = 0 := by norm_num
  have h20 : (if (2 : Fin 3) = 0 then (1 : ℝ) else 0) = 0 := by norm_num
  have h21 : (if (2 : Fin 3) = 1 then (1 : ℝ) else 0) = 0 := by norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [rodrigues, TauCeti.crossProductMatrix_apply, Matrix.of_apply, Matrix.add_apply,
      Matrix.one_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Fin.sum_univ_three, Fin.isValue, smul_eq_mul,
      reduceIte, h01, h02, h10, h12, h20, h21] <;> ring

/-- Conjugation equivariance: for `Q ∈ SO(3)`, `Q * rodrigues n θ * Qᵀ = rodrigues (Q *ᵥ n) θ`. -/
theorem rodrigues_conj {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ specialOrthogonalGroup (Fin 3) ℝ) (n : Fin 3 → ℝ) (θ : ℝ) :
    Q * rodrigues n θ * Qᵀ = rodrigues (Q *ᵥ n) θ := by
  have hQ_so3 := hQ
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff] at hQ
  obtain ⟨hQT, _⟩ := hQ
  have hQ'T : Qᵀ * Q = 1 := mul_eq_one_comm.mp hQT
  have hdot : ∀ u v : Fin 3 → ℝ, (Q *ᵥ u) ⬝ᵥ (Q *ᵥ v) = u ⬝ᵥ v := fun u v => by
    rw [dotProduct_mulVec, ← transpose_transpose Q, vecMul_transpose, transpose_transpose,
      mulVec_mulVec, hQ'T, one_mulVec]
  have hcross : ∀ u v : Fin 3 → ℝ, Q *ᵥ (u ⨯₃ v) = (Q *ᵥ u) ⨯₃ (Q *ᵥ v) := fun u v =>
    (Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup hQ_so3 u v).symm
  refine ext_iff_mulVec.mpr fun v => ?_
  have hw : Q *ᵥ (Qᵀ *ᵥ v) = v := by rw [mulVec_mulVec, hQT, one_mulVec]
  have h1 : n ⬝ᵥ (Qᵀ *ᵥ v) = (Q *ᵥ n) ⬝ᵥ v := by
    rw [← hdot n (Qᵀ *ᵥ v), hw]
  rw [← mulVec_mulVec, ← mulVec_mulVec, rodrigues_mulVec, rodrigues_mulVec, mulVec_add, mulVec_add,
    mulVec_smul, mulVec_smul, mulVec_sub, mulVec_smul, mulVec_smul, mulVec_mulVec, hQT, one_mulVec,
    hcross, hw, h1, hdot]

/-! ### 2. Coordinate axis rotations and orthonormal frame reduction -/

/-- Rotation by angle `θ` about the `x`-axis `![1, 0, 0]`. -/
noncomputable def rotX (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  rodrigues ![1, 0, 0] θ

/-- Rotation by angle `θ` about the `y`-axis `![0, 1, 0]`. -/
noncomputable def rotY (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  rodrigues ![0, 1, 0] θ

/-- Rotation by angle `θ` about the `z`-axis `![0, 0, 1]`. -/
noncomputable def rotZ (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  rodrigues ![0, 0, 1] θ

/-- Explicit `3 × 3` matrix form of `Matrix.rotX`. -/
theorem rotX_eq (θ : ℝ) :
    rotX θ =
      Matrix.of ![![1, 0, 0], ![0, Real.cos θ, -Real.sin θ], ![0, Real.sin θ, Real.cos θ]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotX, rodrigues, TauCeti.crossProductMatrix_apply]

/-- Explicit `3 × 3` matrix form of `Matrix.rotY`. -/
theorem rotY_eq (θ : ℝ) :
    rotY θ =
      Matrix.of ![![Real.cos θ, 0, Real.sin θ], ![0, 1, 0], ![-Real.sin θ, 0, Real.cos θ]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotY, rodrigues, TauCeti.crossProductMatrix_apply]

/-- Explicit `3 × 3` matrix form of `Matrix.rotZ`. -/
theorem rotZ_eq (θ : ℝ) :
    rotZ θ =
      Matrix.of ![![Real.cos θ, -Real.sin θ, 0], ![Real.sin θ, Real.cos θ, 0], ![0, 0, 1]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotZ, rodrigues, TauCeti.crossProductMatrix_apply]

/-- Conjugation identity `(rotZ (π / 2))ᵀ * rotY β * rotZ (π / 2) = rotX β`. -/
theorem rotZ_conj_rotY (β : ℝ) :
    (rotZ (Real.pi / 2))ᵀ * rotY β * rotZ (Real.pi / 2) = rotX β := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotX_eq, rotY_eq, rotZ_eq, Real.sin_pi_div_two, Real.cos_pi_div_two,
      Matrix.mul_apply, Fin.sum_univ_three]

/-- Orthonormal frame similarity formula: for any positively oriented orthonormal basis
`(n₁, n₂, n)` of `ℝ³`,
`rodrigues n θ = (Matrix.of ![n₁, n₂, n])ᵀ * rotZ θ * Matrix.of ![n₁, n₂, n]`. -/
theorem rodrigues_eq_frame_mul_rotZ {n₁ n₂ n : Fin 3 → ℝ}
    (hn₁ : n₁ ⬝ᵥ n₁ = 1) (hn₂ : n₂ ⬝ᵥ n₂ = 1) (hn : n ⬝ᵥ n = 1)
    (h12 : n₁ ⬝ᵥ n₂ = 0) (h13 : n₁ ⬝ᵥ n = 0) (h23 : n₂ ⬝ᵥ n = 0)
    (hcross : n₁ ⨯₃ n₂ = n) (θ : ℝ) :
    rodrigues n θ = (Matrix.of ![n₁, n₂, n])ᵀ * rotZ θ * Matrix.of ![n₁, n₂, n] := by
  set Q : Matrix (Fin 3) (Fin 3) ℝ := (Matrix.of ![n₁, n₂, n])ᵀ
  have hQT_mul : Qᵀ * Q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Q, transpose_transpose, Matrix.mul_apply, transpose_apply, of_apply,
        Fin.sum_univ_three] <;>
      first
      | simpa [dotProduct, Fin.sum_univ_three] using hn₁
      | simpa [dotProduct, Fin.sum_univ_three] using hn₂
      | simpa [dotProduct, Fin.sum_univ_three] using hn
      | simpa [dotProduct, Fin.sum_univ_three] using h12
      | simpa [dotProduct, Fin.sum_univ_three] using h13
      | simpa [dotProduct, Fin.sum_univ_three] using h23
      | simpa [dotProduct, Fin.sum_univ_three, mul_comm] using h12
      | simpa [dotProduct, Fin.sum_univ_three, mul_comm] using h13
      | simpa [dotProduct, Fin.sum_univ_three, mul_comm] using h23
  have hQ_det : Q.det = 1 := by
    rw [det_transpose, det_fin_three]
    have hc0 : (n₁ ⨯₃ n₂) 0 = n 0 := congrFun hcross 0
    have hc1 : (n₁ ⨯₃ n₂) 1 = n 1 := congrFun hcross 1
    have hc2 : (n₁ ⨯₃ n₂) 2 = n 2 := congrFun hcross 2
    simp only [cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Function.comp_apply] at hc0 hc1 hc2
    simp only [of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      dotProduct, Fin.sum_univ_three] at hn ⊢
    linear_combination n 0 * hc0 + n 1 * hc1 + n 2 * hc2 + hn
  have hQ_so3 : Q ∈ specialOrthogonalGroup (Fin 3) ℝ := by
    rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff']
    exact ⟨hQT_mul, hQ_det⟩
  have hQe3 : Q *ᵥ ![0, 0, 1] = n := by
    ext i
    fin_cases i <;> simp [Q, mulVec, dotProduct, Fin.sum_univ_three]
  calc rodrigues n θ
      = rodrigues (Q *ᵥ ![0, 0, 1]) θ := by rw [hQe3]
    _ = Q * rotZ θ * Qᵀ := (rodrigues_conj hQ_so3 ![0, 0, 1] θ).symm
    _ = (Matrix.of ![n₁, n₂, n])ᵀ * rotZ θ * Matrix.of ![n₁, n₂, n] := by simp [Q]

private lemma det_rodrigues_of_unit {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (θ : ℝ) :
    (rodrigues n θ).det = 1 := by
  have hn' : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hn
  have hex : ∃ e : Fin 3 → ℝ, e ⬝ᵥ e = 1 ∧ (n ⬝ᵥ e) ^ 2 ≤ 1 / 2 := by
    by_cases h0 : n 0 ^ 2 ≤ 1 / 2
    · refine ⟨![1, 0, 0], by simp [dotProduct, Fin.sum_univ_three], ?_⟩
      simpa [dotProduct, Fin.sum_univ_three] using h0
    · refine ⟨![0, 1, 0], by simp [dotProduct, Fin.sum_univ_three], ?_⟩
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail,
        Function.comp_apply, mul_zero, mul_one, zero_add]
      nlinarith [sq_nonneg (n 2)]
  obtain ⟨e, he_unit, hne_sq⟩ := hex
  set w : Fin 3 → ℝ := e - (n ⬝ᵥ e) • n
  have hnw : n ⬝ᵥ w = 0 := by
    simp only [w, dotProduct_sub, dotProduct_smul, hn, smul_eq_mul, mul_one, sub_self]
  have hw_dot : w ⬝ᵥ w = 1 - (n ⬝ᵥ e) ^ 2 := by
    simp only [w, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, he_unit, hn,
      smul_eq_mul, mul_one, dotProduct_comm e n]
    ring
  have hw_pos : 0 < w ⬝ᵥ w := by linarith
  set r := Real.sqrt (w ⬝ᵥ w)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hw_pos
  set n₁ : Fin 3 → ℝ := r⁻¹ • w
  have hn₁ : n₁ ⬝ᵥ n₁ = 1 := by
    simp only [n₁, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    have hsq : r ^ 2 = w ⬝ᵥ w := Real.sq_sqrt hw_pos.le
    calc r⁻¹ * (r⁻¹ * (w ⬝ᵥ w)) = (r⁻¹) ^ 2 * r ^ 2 := by rw [hsq]; ring
      _ = 1 := by field_simp [hr_pos.ne']
  have h13 : n₁ ⬝ᵥ n = 0 := by
    simp only [n₁, smul_dotProduct, dotProduct_comm w n, hnw, smul_eq_mul, mul_zero]
  set n₂ : Fin 3 → ℝ := n ⨯₃ n₁
  have hn₂ : n₂ ⬝ᵥ n₂ = 1 := by
    have h := cross_dot_cross n n₁ n n₁
    rw [hn, hn₁, h13] at h
    linarith
  have h12 : n₁ ⬝ᵥ n₂ = 0 := by
    simp [n₂]
  have h23 : n₂ ⬝ᵥ n = 0 := by
    rw [dotProduct_comm]
    exact dot_self_cross n n₁
  have hcross : n₁ ⨯₃ n₂ = n := by
    dsimp [n₂]
    rw [cross_cross_eq_smul_sub_smul', hn₁, dotProduct_comm n n₁, h13,
      one_smul, zero_smul, sub_zero]
  set Q : Matrix (Fin 3) (Fin 3) ℝ := (Matrix.of ![n₁, n₂, n])ᵀ
  have hQ_det : Q.det = 1 := by
    rw [det_transpose, det_fin_three]
    have hc0 : (n₁ ⨯₃ n₂) 0 = n 0 := congrFun hcross 0
    have hc1 : (n₁ ⨯₃ n₂) 1 = n 1 := congrFun hcross 1
    have hc2 : (n₁ ⨯₃ n₂) 2 = n 2 := congrFun hcross 2
    simp only [cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Function.comp_apply] at hc0 hc1 hc2
    simp only [of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      dotProduct, Fin.sum_univ_three] at hn ⊢
    linear_combination n 0 * hc0 + n 1 * hc1 + n 2 * hc2 + hn
  have hrotZ_det : (rotZ θ).det = 1 := by
    rw [rotZ_eq, det_fin_three]
    simp only [of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
    have hsc := Real.sin_sq_add_cos_sq θ
    linear_combination hsc
  rw [rodrigues_eq_frame_mul_rotZ hn₁ hn₂ hn h12 h13 h23 hcross θ, det_mul, det_mul,
    det_transpose]
  have hQT_det : (Matrix.of ![n₁, n₂, n]).det = 1 := by rwa [det_transpose] at hQ_det
  rw [hQT_det, hrotZ_det, mul_one, mul_one]

/-- For every unit vector `n` and angle `θ`, `rodrigues n θ ∈ specialOrthogonalGroup (Fin 3) ℝ`. -/
theorem rodrigues_mem_specialOrthogonalGroup {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (θ : ℝ) :
    rodrigues n θ ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
  refine ⟨?_, det_rodrigues_of_unit hn θ⟩
  rw [rodrigues_transpose, ← rodrigues_add hn, add_neg_cancel, rodrigues_zero]

/-- `rotX θ` belongs to `specialOrthogonalGroup (Fin 3) ℝ`. -/
theorem rotX_mem_specialOrthogonalGroup (θ : ℝ) :
    rotX θ ∈ specialOrthogonalGroup (Fin 3) ℝ :=
  rodrigues_mem_specialOrthogonalGroup (by simp [dotProduct, Fin.sum_univ_three]) θ

/-- `rotY θ` belongs to `specialOrthogonalGroup (Fin 3) ℝ`. -/
theorem rotY_mem_specialOrthogonalGroup (θ : ℝ) :
    rotY θ ∈ specialOrthogonalGroup (Fin 3) ℝ :=
  rodrigues_mem_specialOrthogonalGroup (by simp [dotProduct, Fin.sum_univ_three]) θ

/-- `rotZ θ` belongs to `specialOrthogonalGroup (Fin 3) ℝ`. -/
theorem rotZ_mem_specialOrthogonalGroup (θ : ℝ) :
    rotZ θ ∈ specialOrthogonalGroup (Fin 3) ℝ :=
  rodrigues_mem_specialOrthogonalGroup (by simp [dotProduct, Fin.sum_univ_three]) θ

/-! ### 3. Trace, fixed-axis characterization, and axis–angle uniqueness -/

/-- Trace of `rodrigues n θ` for a unit vector `n`: `trace (rodrigues n θ) = 1 + 2 * cos θ`. -/
theorem trace_rodrigues {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (θ : ℝ) :
    (rodrigues n θ).trace = 1 + 2 * Real.cos θ := by
  have hn' : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hn
  obtain ⟨h00, _, _, _, h11, _, _, _, h22⟩ := rodrigues_apply n θ
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, h00, h11, h22]
  linear_combination (2 * Real.cos θ - 2) * hn'

/-- For a unit vector `n`, `rodrigues n θ = 1` if and only if `cos θ = 1`. -/
theorem rodrigues_eq_one_iff {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (θ : ℝ) :
    rodrigues n θ = 1 ↔ Real.cos θ = 1 := by
  constructor
  · intro h
    have ht := congrArg Matrix.trace h
    rw [trace_rodrigues hn] at ht
    have h1 : (1 : Matrix (Fin 3) (Fin 3) ℝ).trace = 3 := by
      simp [Matrix.trace]
    linarith
  · intro hcos
    have hsin : Real.sin θ = 0 := by
      have hsc := Real.sin_sq_add_cos_sq θ
      rw [hcos] at hsc
      nlinarith
    simp [rodrigues, hcos, hsin]

/-- For a unit vector `n` and `cos θ ≠ 1`, the `1`-eigenspace of `rodrigues n θ` is spanned by
`n`. -/
theorem rodrigues_mulVec_eq_self_iff {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1)
    {θ : ℝ} (hθ : Real.cos θ ≠ 1) (v : Fin 3 → ℝ) :
    rodrigues n θ *ᵥ v = v ↔ ∃ c : ℝ, v = c • n := by
  constructor
  · intro hv
    refine ⟨n ⬝ᵥ v, ?_⟩
    set w : Fin 3 → ℝ := v - (n ⬝ᵥ v) • n
    have hnw : n ⬝ᵥ w = 0 := by
      simp only [w, dotProduct_sub, dotProduct_smul, hn, smul_eq_mul, mul_one, sub_self]
    have hRw : rodrigues n θ *ᵥ w = w := by
      simp only [w, mulVec_sub, mulVec_smul, hv, rodrigues_mulVec_self hn]
    have hw_eq : Real.sin θ • (n ⨯₃ w) + (1 - Real.cos θ) • ((n ⬝ᵥ w) • n - (n ⬝ᵥ n) • w) = 0 := by
      have h1 := rodrigues_mulVec n θ w
      rw [hRw] at h1
      ext i
      have hi := congrFun h1 i
      simp only [Pi.add_apply, Pi.zero_apply] at hi ⊢
      linarith
    rw [hnw, hn] at hw_eq
    have hw_norm : w ⬝ᵥ w = 0 := by
      have hdot := congrArg (fun u => w ⬝ᵥ u) hw_eq
      simp only [dotProduct_add, dotProduct_smul, dot_cross_self, dotProduct_zero,
        zero_smul, one_smul, zero_sub, dotProduct_neg, smul_eq_mul,
        mul_zero, zero_add, mul_neg] at hdot
      have h1c : 1 - Real.cos θ ≠ 0 := sub_ne_zero.mpr (Ne.symm hθ)
      have hmul : (1 - Real.cos θ) * (w ⬝ᵥ w) = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left h1c
    have hw0 : w = 0 := by
      have hsum : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 0 := by
        simpa [dotProduct, Fin.sum_univ_three, sq] using hw_norm
      ext i
      fin_cases i <;> simp <;> nlinarith
    exact sub_eq_zero.mp hw0
  · rintro ⟨c, rfl⟩
    rw [mulVec_smul, rodrigues_mulVec_self hn]

/-- Exact characterization of equality between two nontrivial Rodrigues rotations:
for unit axes `n₁, n₂` and `cos θ₁ ≠ 1`, `rodrigues n₁ θ₁ = rodrigues n₂ θ₂` holds if and only
if either `(n₂ = n₁ ∧ cos θ₂ = cos θ₁ ∧ sin θ₂ = sin θ₁)` or
`(n₂ = -n₁ ∧ cos θ₂ = cos θ₁ ∧ sin θ₂ = -sin θ₁)`. -/
theorem rodrigues_eq_rodrigues_iff {n₁ n₂ : Fin 3 → ℝ} (hn₁ : n₁ ⬝ᵥ n₁ = 1) (hn₂ : n₂ ⬝ᵥ n₂ = 1)
    {θ₁ θ₂ : ℝ} (hθ₁ : Real.cos θ₁ ≠ 1) :
    rodrigues n₁ θ₁ = rodrigues n₂ θ₂ ↔
      (n₂ = n₁ ∧ Real.cos θ₂ = Real.cos θ₁ ∧ Real.sin θ₂ = Real.sin θ₁) ∨
      (n₂ = -n₁ ∧ Real.cos θ₂ = Real.cos θ₁ ∧ Real.sin θ₂ = -Real.sin θ₁) := by
  have hhat_ne : TauCeti.crossProductMatrix ℝ n₁ ≠ 0 := by
    intro h0
    have hn0 : n₁ = 0 := by
      ext i
      fin_cases i
      · have := congrFun (congrFun h0 2) 1
        simpa [TauCeti.crossProductMatrix_apply] using this
      · have := congrFun (congrFun h0 0) 2
        simpa [TauCeti.crossProductMatrix_apply] using this
      · have := congrFun (congrFun h0 1) 0
        simpa [TauCeti.crossProductMatrix_apply] using this
    rw [hn0, zero_dotProduct] at hn₁
    norm_num at hn₁
  constructor
  · intro heq
    have hcos : Real.cos θ₂ = Real.cos θ₁ := by
      have ht := congrArg Matrix.trace heq
      rw [trace_rodrigues hn₁, trace_rodrigues hn₂] at ht
      linarith
    have hfix : rodrigues n₁ θ₁ *ᵥ n₂ = n₂ := by
      rw [heq, rodrigues_mulVec_self hn₂]
    obtain ⟨c, hc⟩ := (rodrigues_mulVec_eq_self_iff hn₁ hθ₁ n₂).mp hfix
    have hc_sq : c ^ 2 = 1 := by
      have h2 := hn₂
      rw [hc, dotProduct_smul, smul_dotProduct, hn₁, smul_eq_mul, smul_eq_mul, mul_one] at h2
      nlinarith
    rcases sq_eq_one_iff.mp hc_sq with rfl | rfl
    · left
      rw [one_smul] at hc
      rw [hc] at heq
      refine ⟨hc, hcos, ?_⟩
      have hsub : (Real.sin θ₁ - Real.sin θ₂) • TauCeti.crossProductMatrix ℝ n₁ = 0 := by
        let H := TauCeti.crossProductMatrix ℝ n₁
        have hdiff := congrArg (fun M => M - 1 - (1 - Real.cos θ₁) • (H * H)) heq
        simp only [rodrigues, hcos, H] at hdiff
        ext i j
        have hij := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j) hdiff
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij
        change (Real.sin θ₁ - Real.sin θ₂) * TauCeti.crossProductMatrix ℝ n₁ i j = 0
        linarith
      rcases smul_eq_zero.mp hsub with hs | hh
      · linarith
      · exact False.elim (hhat_ne hh)
    · right
      rw [neg_one_smul] at hc
      have heq' : rodrigues n₁ θ₁ = rodrigues n₁ (-θ₂) := by
        rw [heq, hc, ← rodrigues_neg_neg (-n₁) θ₂, neg_neg]
      refine ⟨hc, hcos, ?_⟩
      have hsub : (Real.sin θ₁ - Real.sin (-θ₂)) • TauCeti.crossProductMatrix ℝ n₁ = 0 := by
        let H := TauCeti.crossProductMatrix ℝ n₁
        have hdiff := congrArg (fun M => M - 1 - (1 - Real.cos θ₁) • (H * H)) heq'
        simp only [rodrigues, Real.cos_neg, hcos, H] at hdiff
        ext i j
        have hij := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j) hdiff
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij
        change (Real.sin θ₁ - Real.sin (-θ₂)) * TauCeti.crossProductMatrix ℝ n₁ i j = 0
        linarith
      rcases smul_eq_zero.mp hsub with hs | hh
      · rw [Real.sin_neg] at hs
        linarith
      · exact False.elim (hhat_ne hh)
  · rintro (⟨rfl, hcos, hsin⟩ | ⟨rfl, hcos, hsin⟩)
    · simp [rodrigues, hcos, hsin]
    · rw [← rodrigues_neg_neg (-n₁) θ₂, neg_neg]
      simp [rodrigues, Real.cos_neg, Real.sin_neg, hcos, hsin]

/-! ### 4. Angle-vector parameterization on the 3-ball of radius `π` -/

/-- The angle-vector rotation map `v ↦ R(v / ‖v‖, ‖v‖)` on `Fin 3 → ℝ` (sending `0` to `1`). -/
noncomputable def angleVectorRot (v : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  if v = 0 then 1
  else rodrigues ((Real.sqrt (v ⬝ᵥ v))⁻¹ • v) (Real.sqrt (v ⬝ᵥ v))

/-- `angleVectorRot 0 = 1`. -/
@[simp]
theorem angleVectorRot_zero : angleVectorRot 0 = 1 := by
  simp [angleVectorRot]

private lemma dotProduct_self_nonneg (v : Fin 3 → ℝ) : 0 ≤ v ⬝ᵥ v := by
  simp only [dotProduct, Fin.sum_univ_three]
  nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

private lemma dotProduct_self_eq_zero_iff (v : Fin 3 → ℝ) : v ⬝ᵥ v = 0 ↔ v = 0 := by
  simp only [dotProduct, Fin.sum_univ_three]
  constructor
  · intro h
    ext i
    fin_cases i <;> simp <;> nlinarith
  · rintro rfl
    simp

private lemma unit_of_ne_zero {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    ((Real.sqrt (v ⬝ᵥ v))⁻¹ • v) ⬝ᵥ ((Real.sqrt (v ⬝ᵥ v))⁻¹ • v) = 1 := by
  have hpos : 0 < v ⬝ᵥ v :=
    lt_of_le_of_ne (dotProduct_self_nonneg v) (Ne.symm ((dotProduct_self_eq_zero_iff v).not.mpr hv))
  simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]
  have hsq : Real.sqrt (v ⬝ᵥ v) * Real.sqrt (v ⬝ᵥ v) = v ⬝ᵥ v := Real.mul_self_sqrt hpos.le
  field_simp [hpos.ne', (Real.sqrt_pos.mpr hpos).ne']
  linarith

private lemma cos_lt_one_of_pos_lt_pi {x : ℝ} (hx0 : 0 < x) (hxpi : x < Real.pi) :
    Real.cos x < 1 := by
  have h := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hxpi.le hx0
  simpa [Real.cos_zero] using h

/-- Evaluation of `angleVectorRot` on `t • n` for a unit vector `n` and `0 ≤ t`. -/
theorem angleVectorRot_smul {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) {t : ℝ} (ht : 0 ≤ t) :
    angleVectorRot (t • n) = rodrigues n t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · have hne : t • n ≠ 0 := by
      intro h0
      have hdot := congrArg (fun u => u ⬝ᵥ u) h0
      simp only [dotProduct_smul, smul_dotProduct, hn, zero_dotProduct,
        smul_eq_mul, mul_one] at hdot
      nlinarith
    have hsqrt : Real.sqrt ((t • n) ⬝ᵥ (t • n)) = t := by
      simp only [dotProduct_smul, smul_dotProduct, hn, smul_eq_mul, mul_one]
      rw [← sq, Real.sqrt_sq ht]
    simp only [angleVectorRot, hne, reduceIte, hsqrt, smul_smul,
      inv_mul_cancel₀ ht_pos.ne', one_smul]

/-- Antipodal points `±(π • n)` on the boundary sphere of radius `π` map to the same rotation
matrix. -/
theorem angleVectorRot_neg_pi {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) :
    angleVectorRot (-(Real.pi • n)) = angleVectorRot (Real.pi • n) := by
  have hn_neg : (-n) ⬝ᵥ (-n) = 1 := by simp [hn]
  rw [← smul_neg, angleVectorRot_smul hn_neg Real.pi_pos.le,
    angleVectorRot_smul hn Real.pi_pos.le]
  have h : Real.pi = 2 * Real.pi - Real.pi := by ring
  conv_lhs => rw [h]
  exact rodrigues_neg_two_pi_sub n Real.pi

/-- Every angle vector `v : Fin 3 → ℝ` maps into `specialOrthogonalGroup (Fin 3) ℝ`. -/
theorem angleVectorRot_mem_specialOrthogonalGroup (v : Fin 3 → ℝ) :
    angleVectorRot v ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  by_cases hv : v = 0
  · simp [hv]
  · simp only [angleVectorRot, hv, reduceIte]
    exact rodrigues_mem_specialOrthogonalGroup (unit_of_ne_zero hv) _

/-- `angleVectorRot` is injective on the open ball `{v | v ⬝ᵥ v < π ^ 2}`. -/
theorem angleVectorRot_injOn_openBall :
    Set.InjOn angleVectorRot {v : Fin 3 → ℝ | v ⬝ᵥ v < Real.pi ^ 2} := by
  intro v₁ hv₁ v₂ hv₂ heq
  set r₁ := Real.sqrt (v₁ ⬝ᵥ v₁)
  set r₂ := Real.sqrt (v₂ ⬝ᵥ v₂)
  have hr₁_nonneg : 0 ≤ r₁ := Real.sqrt_nonneg _
  have hr₂_nonneg : 0 ≤ r₂ := Real.sqrt_nonneg _
  have hr₁_lt : r₁ < Real.pi := by
    rw [← Real.sqrt_sq Real.pi_pos.le]
    exact Real.sqrt_lt_sqrt (dotProduct_self_nonneg v₁) hv₁
  have hr₂_lt : r₂ < Real.pi := by
    rw [← Real.sqrt_sq Real.pi_pos.le]
    exact Real.sqrt_lt_sqrt (dotProduct_self_nonneg v₂) hv₂
  by_cases hv₁0 : v₁ = 0
  · rw [hv₁0, angleVectorRot_zero] at heq
    by_contra hv₂_ne
    have hv₂0 : v₂ ≠ 0 := fun h => hv₂_ne (hv₁0.trans h.symm)
    have hpos₂ : 0 < v₂ ⬝ᵥ v₂ := lt_of_le_of_ne (dotProduct_self_nonneg v₂)
      (Ne.symm ((dotProduct_self_eq_zero_iff v₂).not.mpr hv₂0))
    have hr₂_pos : 0 < r₂ := Real.sqrt_pos.mpr hpos₂
    have hu₂ : (r₂⁻¹ • v₂) ⬝ᵥ (r₂⁻¹ • v₂) = 1 := unit_of_ne_zero hv₂0
    simp only [angleVectorRot, hv₂0, reduceIte] at heq
    have hcos := (rodrigues_eq_one_iff hu₂ r₂).mp heq.symm
    have hlt1 : Real.cos r₂ < 1 := cos_lt_one_of_pos_lt_pi hr₂_pos hr₂_lt
    linarith
  · by_cases hv₂0 : v₂ = 0
    · rw [hv₂0, angleVectorRot_zero] at heq
      have hpos₁ : 0 < v₁ ⬝ᵥ v₁ := lt_of_le_of_ne (dotProduct_self_nonneg v₁)
        (Ne.symm ((dotProduct_self_eq_zero_iff v₁).not.mpr hv₁0))
      have hr₁_pos : 0 < r₁ := Real.sqrt_pos.mpr hpos₁
      have hu₁ : (r₁⁻¹ • v₁) ⬝ᵥ (r₁⁻¹ • v₁) = 1 := unit_of_ne_zero hv₁0
      simp only [angleVectorRot, hv₁0, reduceIte] at heq
      have hcos := (rodrigues_eq_one_iff hu₁ r₁).mp heq
      have hlt1 : Real.cos r₁ < 1 := cos_lt_one_of_pos_lt_pi hr₁_pos hr₁_lt
      linarith
    · have hpos₁ : 0 < v₁ ⬝ᵥ v₁ := lt_of_le_of_ne (dotProduct_self_nonneg v₁)
        (Ne.symm ((dotProduct_self_eq_zero_iff v₁).not.mpr hv₁0))
      have hpos₂ : 0 < v₂ ⬝ᵥ v₂ := lt_of_le_of_ne (dotProduct_self_nonneg v₂)
        (Ne.symm ((dotProduct_self_eq_zero_iff v₂).not.mpr hv₂0))
      have hr₁_pos : 0 < r₁ := Real.sqrt_pos.mpr hpos₁
      have hr₂_pos : 0 < r₂ := Real.sqrt_pos.mpr hpos₂
      have hu₁ : (r₁⁻¹ • v₁) ⬝ᵥ (r₁⁻¹ • v₁) = 1 := unit_of_ne_zero hv₁0
      have hu₂ : (r₂⁻¹ • v₂) ⬝ᵥ (r₂⁻¹ • v₂) = 1 := unit_of_ne_zero hv₂0
      have hcos₁_ne : Real.cos r₁ ≠ 1 := (cos_lt_one_of_pos_lt_pi hr₁_pos hr₁_lt).ne
      simp only [angleVectorRot, hv₁0, hv₂0, reduceIte] at heq
      rcases (rodrigues_eq_rodrigues_iff hu₁ hu₂ hcos₁_ne).mp heq with
        ⟨hu_eq, hcos, _⟩ | ⟨_, _, hsin⟩
      · have hr_eq : r₂ = r₁ :=
          Real.injOn_cos ⟨hr₂_nonneg, hr₂_lt.le⟩ ⟨hr₁_nonneg, hr₁_lt.le⟩ hcos
        calc v₁ = r₁ • (r₁⁻¹ • v₁) := by
              rw [smul_smul, mul_inv_cancel₀ hr₁_pos.ne', one_smul]
          _ = r₁ • (r₂⁻¹ • v₂) := by rw [hu_eq]
          _ = r₂ • (r₂⁻¹ • v₂) := by rw [hr_eq]
          _ = v₂ := by
              rw [smul_smul, mul_inv_cancel₀ hr₂_pos.ne', one_smul]
      · have hsin₁ : 0 < Real.sin r₁ := Real.sin_pos_of_pos_of_lt_pi hr₁_pos hr₁_lt
        have hsin₂ : 0 < Real.sin r₂ := Real.sin_pos_of_pos_of_lt_pi hr₂_pos hr₂_lt
        linarith

/-- Continuity of `angleVectorRot` everywhere on `Fin 3 → ℝ`, including at the origin. -/
theorem continuous_angleVectorRot : Continuous angleVectorRot := by
  refine continuous_matrix fun i j => continuous_iff_continuousAt.mpr fun v₀ => ?_
  by_cases hv₀ : v₀ = 0
  · subst hv₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min 1 (ε / 24), lt_min zero_lt_one (by positivity), fun v hv => ?_⟩
    rw [dist_zero_right] at hv
    have hv_lt1 : ‖v‖ < 1 := lt_of_lt_of_le hv (min_le_left _ _)
    have hv_lt_eps : ‖v‖ < ε / 24 := lt_of_lt_of_le hv (min_le_right _ _)
    by_cases hv0 : v = 0
    · simp [hv0, hε]
    · have hpos : 0 < v ⬝ᵥ v := lt_of_le_of_ne (dotProduct_self_nonneg v)
        (Ne.symm ((dotProduct_self_eq_zero_iff v).not.mpr hv0))
      set r := Real.sqrt (v ⬝ᵥ v)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
      have hcoord : ∀ k : Fin 3, |v k| ≤ ‖v‖ := fun k => norm_le_pi_norm v k
      have hr_le : r ≤ 2 * ‖v‖ := by
        have hsum : v ⬝ᵥ v ≤ 3 * ‖v‖ ^ 2 := by
          simp only [dotProduct, Fin.sum_univ_three]
          have h0 : v 0 ^ 2 ≤ ‖v‖ ^ 2 := by
            nlinarith [hcoord 0, abs_nonneg (v 0), sq_abs (v 0), norm_nonneg v]
          have h1 : v 1 ^ 2 ≤ ‖v‖ ^ 2 := by
            nlinarith [hcoord 1, abs_nonneg (v 1), sq_abs (v 1), norm_nonneg v]
          have h2 : v 2 ^ 2 ≤ ‖v‖ ^ 2 := by
            nlinarith [hcoord 2, abs_nonneg (v 2), sq_abs (v 2), norm_nonneg v]
          nlinarith
        calc r ≤ Real.sqrt ((2 * ‖v‖) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
          _ = 2 * ‖v‖ := Real.sqrt_sq (by positivity)
      have hsin_bound : |Real.sin r| ≤ r := by
        have hpi : r ≤ Real.pi := by linarith [Real.two_le_pi]
        rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hr_pos.le hpi)]
        exact Real.sin_le hr_pos.le
      have hcos_bound : |1 - Real.cos r| ≤ r ^ 2 / 2 := by
        have h1 : 0 ≤ 1 - Real.cos r := sub_nonneg.mpr (Real.cos_le_one r)
        have h2 : 1 - Real.cos r ≤ r ^ 2 / 2 := by
          linarith [Real.one_sub_sq_div_two_le_cos (x := r)]
        rw [abs_of_nonneg h1]
        exact h2
      simp only [Real.dist_eq, angleVectorRot, hv0, reduceIte]
      set u : Fin 3 → ℝ := r⁻¹ • v
      have hu_coord : ∀ k : Fin 3, |u k| ≤ 1 := by
        intro k
        have hsq : u k ^ 2 ≤ 1 := by
          have hu_dot : u ⬝ᵥ u = 1 := unit_of_ne_zero hv0
          simp only [dotProduct, Fin.sum_univ_three] at hu_dot
          fin_cases k
          · change u 0 ^ 2 ≤ 1; nlinarith [sq_nonneg (u 1), sq_nonneg (u 2)]
          · change u 1 ^ 2 ≤ 1; nlinarith [sq_nonneg (u 0), sq_nonneg (u 2)]
          · change u 2 ^ 2 ≤ 1; nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
        nlinarith [abs_nonneg (u k), sq_abs (u k)]
      have hhat_bound : ∀ a b : Fin 3, |TauCeti.crossProductMatrix ℝ u a b| ≤ 1 := by
        intro a b
        fin_cases a <;> fin_cases b <;> dsimp <;>
          simp only [TauCeti.crossProductMatrix_apply, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.vecHead,
            Matrix.vecTail, Function.comp_apply, abs_zero, zero_le_one, abs_neg] <;>
          exact hu_coord _
      have hhat2_bound :
          |(TauCeti.crossProductMatrix ℝ u * TauCeti.crossProductMatrix ℝ u) i j| ≤ 3 := by
        let H := TauCeti.crossProductMatrix ℝ u
        change |(H * H) i j| ≤ 3
        simp only [Matrix.mul_apply, Fin.sum_univ_three]
        have ht1 := abs_add_le (H i 0 * H 0 j + H i 1 * H 1 j) (H i 2 * H 2 j)
        have ht2 := abs_add_le (H i 0 * H 0 j) (H i 1 * H 1 j)
        have hm0 : |H i 0 * H 0 j| ≤ 1 := by
          rw [abs_mul]
          nlinarith [hhat_bound i 0, hhat_bound 0 j, abs_nonneg (H i 0), abs_nonneg (H 0 j)]
        have hm1 : |H i 1 * H 1 j| ≤ 1 := by
          rw [abs_mul]
          nlinarith [hhat_bound i 1, hhat_bound 1 j, abs_nonneg (H i 1), abs_nonneg (H 1 j)]
        have hm2 : |H i 2 * H 2 j| ≤ 1 := by
          rw [abs_mul]
          nlinarith [hhat_bound i 2, hhat_bound 2 j, abs_nonneg (H i 2), abs_nonneg (H 2 j)]
        linarith
      let H := TauCeti.crossProductMatrix ℝ u
      have hdiff_ij : rodrigues u r i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j =
          Real.sin r * H i j + (1 - Real.cos r) * (H * H) i j := by
        simp only [rodrigues, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, H]
        ring
      rw [hdiff_ij]
      calc |Real.sin r * H i j + (1 - Real.cos r) * (H * H) i j|
          ≤ |Real.sin r| * |H i j| + |1 - Real.cos r| * |(H * H) i j| := by
            simpa [abs_mul] using abs_add_le (Real.sin r * H i j) ((1 - Real.cos r) * (H * H) i j)
        _ ≤ r * 1 + (r ^ 2 / 2) * 3 := by
            gcongr
            exact hhat_bound i j
        _ ≤ (2 * ‖v‖) * 1 + ((2 * ‖v‖) ^ 2 / 2) * 3 := by gcongr
        _ = 2 * ‖v‖ + 6 * ‖v‖ ^ 2 := by ring
        _ ≤ 2 * ‖v‖ + 6 * ‖v‖ := by nlinarith [norm_nonneg v]
        _ = 8 * ‖v‖ := by ring
        _ < ε := by linarith
  · have hpos : 0 < v₀ ⬝ᵥ v₀ := lt_of_le_of_ne (dotProduct_self_nonneg v₀)
      (Ne.symm ((dotProduct_self_eq_zero_iff v₀).not.mpr hv₀))
    have hcont_dot : Continuous (fun v : Fin 3 → ℝ => v ⬝ᵥ v) := by
      simp only [dotProduct, Fin.sum_univ_three]
      fun_prop
    have hcont_r : Continuous (fun v : Fin 3 → ℝ => Real.sqrt (v ⬝ᵥ v)) :=
      Real.continuous_sqrt.comp hcont_dot
    have hcont_u : ContinuousAt (fun v : Fin 3 → ℝ => (Real.sqrt (v ⬝ᵥ v))⁻¹ • v) v₀ := by
      refine ContinuousAt.smul (ContinuousAt.inv₀ hcont_r.continuousAt ?_)
        continuous_id.continuousAt
      exact (Real.sqrt_pos.mpr hpos).ne'
    have hci : ∀ k : Fin 3,
        ContinuousAt (fun v : Fin 3 → ℝ => ((Real.sqrt (v ⬝ᵥ v))⁻¹ • v) k) v₀ :=
      fun k => (continuous_apply k).continuousAt.comp hcont_u
    have hcr : ContinuousAt (fun v : Fin 3 → ℝ => Real.sqrt (v ⬝ᵥ v)) v₀ := hcont_r.continuousAt
    let H : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ :=
      fun v => TauCeti.crossProductMatrix ℝ ((Real.sqrt (v ⬝ᵥ v))⁻¹ • v)
    have hchat : ∀ a b : Fin 3, ContinuousAt (fun v : Fin 3 → ℝ => H v a b) v₀ := by
      intro a b
      fin_cases a <;> fin_cases b <;> dsimp <;>
        simp only [H, TauCeti.crossProductMatrix_apply, of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.vecHead,
          Matrix.vecTail, Function.comp_apply]
      all_goals
        first
        | exact continuousAt_const
        | exact (hci _).neg
        | exact hci _
    have hcont_ij : ContinuousAt (fun v : Fin 3 → ℝ =>
        (1 : Matrix (Fin 3) (Fin 3) ℝ) i j +
          Real.sin (Real.sqrt (v ⬝ᵥ v)) * H v i j +
          (1 - Real.cos (Real.sqrt (v ⬝ᵥ v))) *
            ((H v i 0 * H v 0 j + H v i 1 * H v 1 j) + H v i 2 * H v 2 j)) v₀ :=
      (continuousAt_const.add ((Real.continuous_sin.continuousAt.comp hcr).mul (hchat i j))).add
        ((continuousAt_const.sub (Real.continuous_cos.continuousAt.comp hcr)).mul
          ((((hchat i 0).mul (hchat 0 j)).add ((hchat i 1).mul (hchat 1 j))).add
            ((hchat i 2).mul (hchat 2 j))))
    have hev : ∀ᶠ v in nhds v₀, angleVectorRot v i j =
        (1 : Matrix (Fin 3) (Fin 3) ℝ) i j +
          Real.sin (Real.sqrt (v ⬝ᵥ v)) * H v i j +
          (1 - Real.cos (Real.sqrt (v ⬝ᵥ v))) *
            ((H v i 0 * H v 0 j + H v i 1 * H v 1 j) + H v i 2 * H v 2 j) := by
      filter_upwards [(isOpen_ne.mem_nhds hv₀)] with v hv
      simp only [H, angleVectorRot, hv, reduceIte, rodrigues, Matrix.add_apply, Matrix.smul_apply,
        Matrix.mul_apply, Fin.sum_univ_three, smul_eq_mul]
    exact hcont_ij.congr_of_eventuallyEq hev

/-- Surjectivity of `angleVectorRot` from the closed ball `{v | v ⬝ᵥ v ≤ π ^ 2}` onto
`specialOrthogonalGroup (Fin 3) ℝ`. -/
theorem exists_angleVectorRot_eq (R : specialOrthogonalGroup (Fin 3) ℝ) :
    ∃ v : Fin 3 → ℝ, v ⬝ᵥ v ≤ Real.pi ^ 2 ∧ angleVectorRot v = (R : Matrix (Fin 3) (Fin 3) ℝ) := by
  obtain ⟨g, hg⟩ := TauCeti.SU2.toSO3_surjective R
  have hgu : (g : Matrix (Fin 2) (Fin 2) ℂ) ∈ unitaryGroup (Fin 2) ℂ :=
    specialUnitaryGroup_le_unitaryGroup g.2
  have hdet : (g : Matrix (Fin 2) (Fin 2) ℂ).det = 1 :=
    (mem_specialUnitaryGroup_iff.mp g.2).2
  have hunit : (g : Matrix (Fin 2) (Fin 2) ℂ) * star (g : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
    mem_unitaryGroup_iff.mp hgu
  set A : Matrix (Fin 2) (Fin 2) ℂ := (g : Matrix (Fin 2) (Fin 2) ℂ)
  set a00 : ℂ := A 0 0
  set a01 : ℂ := A 0 1
  set a10 : ℂ := A 1 0
  set a11 : ℂ := A 1 1
  have h00 : a00 * star a00 + a01 * star a01 = 1 := by
    simpa [a00, a01, A, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hunit 0) 0
  have h01 : a00 * star a10 + a01 * star a11 = 0 := by
    simpa [a00, a01, a10, a11, A, Matrix.mul_apply, Fin.sum_univ_two] using
      congrFun (congrFun hunit 0) 1
  have hdet' : a00 * a11 - a01 * a10 = 1 := by
    simpa [a00, a01, a10, a11, A, Matrix.det_fin_two] using hdet
  have ha11 : a11 = star a00 := by
    calc a11 = (a00 * star a00 + a01 * star a01) * a11 := by rw [h00, one_mul]
      _ = star a00 * (a00 * a11 - a01 * a10) + a01 * (star a00 * a10 + star a01 * a11) := by
          ring
      _ = star a00 := by
          have h01_conj : star a00 * a10 + star a01 * a11 = 0 := by
            have hc := congrArg star h01
            simpa [mul_comm] using hc
          rw [hdet', h01_conj, mul_one, mul_zero, add_zero]
  have ha10 : a10 = -star a01 := by
    calc a10 = (a00 * star a00 + a01 * star a01) * a10 := by rw [h00, one_mul]
      _ = a00 * (star a00 * a10 + star a01 * a11) - star a01 * (a00 * a11 - a01 * a10) := by
          ring
      _ = -star a01 := by
          have h01_conj : star a00 * a10 + star a01 * a11 = 0 := by
            have hc := congrArg star h01
            simpa [mul_comm] using hc
          rw [h01_conj, hdet', mul_zero, mul_one, zero_sub]
  set w : ℝ := a00.re
  set x : ℝ := -a10.im
  set y : ℝ := a10.re
  set z : ℝ := -a00.im
  have ha01_re : (A 0 1).re = -y := by
    have := congrArg Complex.re ha10
    simp only [a10, a01, Complex.neg_re, Complex.star_def, Complex.conj_re] at this
    dsimp [y]
    linarith
  have ha01_im : (A 0 1).im = -x := by
    have := congrArg Complex.im ha10
    simp only [a10, a01, Complex.neg_im, Complex.star_def, Complex.conj_im, neg_neg] at this
    dsimp [x]
    linarith
  have ha11_re : (A 1 1).re = w := by simp [a11, a00, w, ha11]
  have ha11_im : (A 1 1).im = z := by simp [a11, a00, z, ha11]
  have ha00_re : (A 0 0).re = w := rfl
  have ha00_im : (A 0 0).im = -z := by simp [a00, z]
  have ha10_re : (A 1 0).re = y := rfl
  have ha10_im : (A 1 0).im = -x := by simp [a10, x]
  have hnorm_sq : w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 1 := by
    have hre := congrArg Complex.re h00
    simp only [a00, a01, Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
      Complex.conj_im, Complex.one_re, mul_neg, sub_neg_eq_add,
      ha00_re, ha00_im, ha01_re, ha01_im] at hre
    linarith
  have hw_bounds : w ∈ Set.Icc (-1 : ℝ) 1 := by
    refine ⟨?_, ?_⟩ <;> nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
  set φ : ℝ := Real.arccos w
  have hφ_mem : φ ∈ Set.Icc 0 Real.pi := ⟨Real.arccos_nonneg w, Real.arccos_le_pi w⟩
  have hcosφ : Real.cos φ = w := Real.cos_arccos hw_bounds.1 hw_bounds.2
  have hsinφ_sq : Real.sin φ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
    have hsc := Real.sin_sq_add_cos_sq φ
    rw [hcosφ] at hsc
    linarith
  have hsinφ_nonneg : 0 ≤ Real.sin φ := Real.sin_nonneg_of_mem_Icc hφ_mem
  have hR_eq_poly : (R : Matrix (Fin 3) (Fin 3) ℝ) =
      1 + (2 * w) • TauCeti.crossProductMatrix ℝ ![x, y, z] +
        (2 : ℝ) •
          (TauCeti.crossProductMatrix ℝ ![x, y, z] * TauCeti.crossProductMatrix ℝ ![x, y, z]) := by
    rw [← hg, TauCeti.SU2.coe_toSO3]
    refine ext_iff_mulVec.mpr fun v => ?_
    apply TauCeti.pauli_injective
    rw [TauCeti.pauli_pauliRotation_mulVec]
    have hg_coe : ((Submonoid.inclusion specialUnitaryGroup_le_unitaryGroup g :
        unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = A := rfl
    rw [hg_coe]
    have hnorm_a : a00.re ^ 2 + a10.im ^ 2 + a10.re ^ 2 + a00.im ^ 2 = 1 := by
      linear_combination hnorm_sq
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp only [TauCeti.pauli_apply, TauCeti.crossProductMatrix_apply, Matrix.of_apply,
        Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.star_apply,
        RCLike.star_def, Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
        Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        Fin.sum_univ_two, Fin.sum_univ_three, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        Fin.reduceEq, mulVec, dotProduct, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail,
        Function.comp_apply, smul_eq_mul, ha00_re, ha00_im, ha01_re, ha01_im,
        ha10_re, ha10_im, ha11_re, ha11_im, w, x, y, z, reduceIte] <;>
      set v1 : ℝ := v 1 <;>
      first
      | linear_combination (v 2) * hnorm_a
      | linear_combination (-v 2) * hnorm_a
      | linear_combination (v 0) * hnorm_a
      | linear_combination v1 * hnorm_a
      | linear_combination (-v1) * hnorm_a
      | ring
  by_cases hsin0 : Real.sin φ = 0
  · have hxyz0 : x = 0 ∧ y = 0 ∧ z = 0 := by
      rw [hsin0] at hsinφ_sq
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    refine ⟨0, by simp [Real.pi_pos.le], ?_⟩
    rw [angleVectorRot_zero, hR_eq_poly, hxyz0.1, hxyz0.2.1, hxyz0.2.2]
    have hzero : (![0, 0, 0] : Fin 3 → ℝ) = 0 := by ext i; fin_cases i <;> rfl
    simp [hzero]
  · have hsin_pos : 0 < Real.sin φ := lt_of_le_of_ne hsinφ_nonneg (Ne.symm hsin0)
    have h2φ_nonneg : 0 ≤ 2 * φ := by linarith [hφ_mem.1]
    have h2φ_le : 2 * φ ≤ 2 * Real.pi := by linarith [hφ_mem.2]
    set u : Fin 3 → ℝ := (Real.sin φ)⁻¹ • ![x, y, z]
    have hu_unit : u ⬝ᵥ u = 1 := by
      simp only [u, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ,
        Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
      have hsum : x * x + (y * y + z * z) = Real.sin φ ^ 2 := by linarith [hsinφ_sq]
      calc (Real.sin φ)⁻¹ * x * ((Real.sin φ)⁻¹ * x) +
            (Real.sin φ)⁻¹ * y * ((Real.sin φ)⁻¹ * y) +
            (Real.sin φ)⁻¹ * z * ((Real.sin φ)⁻¹ * z)
          = ((Real.sin φ)⁻¹) ^ 2 * (x * x + (y * y + z * z)) := by ring
        _ = ((Real.sin φ)⁻¹) ^ 2 * Real.sin φ ^ 2 := by rw [hsum]
        _ = 1 := by field_simp [hsin_pos.ne']
    have hR_eq_rod : (R : Matrix (Fin 3) (Fin 3) ℝ) = rodrigues u (2 * φ) := by
      rw [hR_eq_poly, rodrigues]
      have hsin2 : Real.sin (2 * φ) = 2 * w * Real.sin φ := by
        rw [Real.sin_two_mul, hcosφ]; ring
      have h1cos2 : 1 - Real.cos (2 * φ) = 2 * Real.sin φ ^ 2 := by
        rw [Real.cos_two_mul']
        have := Real.sin_sq_add_cos_sq φ
        linarith
      have hhat_u : TauCeti.crossProductMatrix ℝ u =
          (Real.sin φ)⁻¹ • TauCeti.crossProductMatrix ℝ ![x, y, z] :=
        map_smul (TauCeti.crossProductMatrix ℝ) (Real.sin φ)⁻¹ ![x, y, z]
      rw [hsin2, h1cos2, hhat_u, smul_mul_smul_comm, smul_smul, smul_smul]
      have h1 : 2 * w * Real.sin φ * (Real.sin φ)⁻¹ = 2 * w := by
        rw [mul_assoc, mul_inv_cancel₀ hsin_pos.ne', mul_one]
      have h2 : 2 * Real.sin φ ^ 2 * ((Real.sin φ)⁻¹ * (Real.sin φ)⁻¹) = 2 := by
        field_simp [hsin_pos.ne']
      rw [h1, h2]
    by_cases hφ_half : 2 * φ ≤ Real.pi
    · refine ⟨(2 * φ) • u, ?_, ?_⟩
      · simp only [dotProduct_smul, smul_dotProduct, hu_unit, smul_eq_mul, mul_one, ← sq]
        exact sq_le_sq.mpr (by rw [abs_of_nonneg h2φ_nonneg, abs_of_pos Real.pi_pos]; exact hφ_half)
      · rw [angleVectorRot_smul hu_unit h2φ_nonneg, hR_eq_rod]
    · push Not at hφ_half
      set ψ : ℝ := 2 * Real.pi - 2 * φ
      have hψ_nonneg : 0 ≤ ψ := by linarith
      have hψ_le : ψ ≤ Real.pi := by linarith
      have hu_neg_unit : (-u) ⬝ᵥ (-u) = 1 := by simp [hu_unit]
      refine ⟨ψ • (-u), ?_, ?_⟩
      · simp only [dotProduct_smul, smul_dotProduct, hu_neg_unit, smul_eq_mul, mul_one, ← sq]
        exact sq_le_sq.mpr (by rw [abs_of_nonneg hψ_nonneg, abs_of_pos Real.pi_pos]; exact hψ_le)
      · rw [angleVectorRot_smul hu_neg_unit hψ_nonneg, hR_eq_rod]
        exact rodrigues_neg_two_pi_sub u (2 * φ)

end Matrix

namespace EuclideanGeometry

/-! ### 5. Spherical triangle side-angle-side laws -/

/-- Spherical law of cosines expression `cos a * cos b + sin a * sin b * cos C` for a spherical
triangle with two sides `a, b` and included angle `C`. -/
noncomputable def sphericalCosRule (a b C : ℝ) : ℝ :=
  Real.cos a * Real.cos b + Real.sin a * Real.sin b * Real.cos C

/-- Unfolding lemma for `EuclideanGeometry.sphericalCosRule`. -/
theorem sphericalCosRule_def (a b C : ℝ) :
    sphericalCosRule a b C = Real.cos a * Real.cos b + Real.sin a * Real.sin b * Real.cos C := by
  rfl

/-- When `a, b, C ∈ (0, π)`, `sphericalCosRule a b C < 1`. -/
theorem sphericalCosRule_lt_one {a b C : ℝ}
    (ha : 0 < a) (ha' : a < Real.pi) (hb : 0 < b) (hb' : b < Real.pi)
    (hC : 0 < C) (hC' : C < Real.pi) :
    sphericalCosRule a b C < 1 := by
  have hsa : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha ha'
  have hsb : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi hb hb'
  have hcosC : Real.cos C < 1 := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hC'.le hC
    simpa [Real.cos_zero] using h
  have hcos_sub : Real.cos (a - b) ≤ 1 := Real.cos_le_one (a - b)
  rw [Real.cos_sub] at hcos_sub
  dsimp [sphericalCosRule]
  nlinarith [mul_pos hsa hsb]

/-- When `a, b, C ∈ (0, π)`, `-1 < sphericalCosRule a b C`. -/
theorem neg_one_lt_sphericalCosRule {a b C : ℝ}
    (ha : 0 < a) (ha' : a < Real.pi) (hb : 0 < b) (hb' : b < Real.pi)
    (hC : 0 < C) (hC' : C < Real.pi) :
    -1 < sphericalCosRule a b C := by
  have hsa : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha ha'
  have hsb : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi hb hb'
  have hcosC : -1 < Real.cos C := by
    have h1 := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (sub_lt_self Real.pi hC).le
      (sub_pos.mpr hC')
    rw [Real.cos_pi_sub, Real.cos_zero] at h1
    linarith
  have hcos_add : -1 ≤ Real.cos (a + b) := Real.neg_one_le_cos (a + b)
  rw [Real.cos_add] at hcos_add
  dsimp [sphericalCosRule]
  nlinarith [mul_pos hsa hsb]

/-- Third side `c ∈ (0, π)` opposite angle `C` in a spherical triangle with sides `a, b` and
included angle `C`, defined by `c = arccos (sphericalCosRule a b C)`. -/
noncomputable def sphericalSASThirdSide (a b C : ℝ) : ℝ :=
  Real.arccos (sphericalCosRule a b C)

/-- Cosine of `sphericalSASThirdSide a b C` for `a, b, C ∈ (0, π)`. -/
theorem cos_sphericalSASThirdSide {a b C : ℝ}
    (ha : 0 < a) (ha' : a < Real.pi) (hb : 0 < b) (hb' : b < Real.pi)
    (hC : 0 < C) (hC' : C < Real.pi) :
    Real.cos (sphericalSASThirdSide a b C) = sphericalCosRule a b C :=
  Real.cos_arccos (neg_one_lt_sphericalCosRule ha ha' hb hb' hC hC').le
    (sphericalCosRule_lt_one ha ha' hb hb' hC hC').le

/-- For `a, b, C ∈ (0, π)`, `sphericalSASThirdSide a b C ∈ (0, π)`. -/
theorem sphericalSASThirdSide_mem_Ioo {a b C : ℝ}
    (ha : 0 < a) (ha' : a < Real.pi) (hb : 0 < b) (hb' : b < Real.pi)
    (hC : 0 < C) (hC' : C < Real.pi) :
    sphericalSASThirdSide a b C ∈ Set.Ioo 0 Real.pi := by
  refine ⟨Real.arccos_pos.mpr (sphericalCosRule_lt_one ha ha' hb hb' hC hC'),
    Real.arccos_lt_pi.mpr (neg_one_lt_sphericalCosRule ha ha' hb hb' hC hC')⟩

/-- Spherical law of sines / cosines Pythagorean identity:
`(sin c)^2 = (cos a * sin b - sin a * cos b * cos C)^2 + (sin a * sin C)^2`
whenever `cos c = sphericalCosRule a b C`. -/
theorem spherical_trig_pythagorean {a b c C : ℝ} (hc : Real.cos c = sphericalCosRule a b C) :
    Real.sin c ^ 2 =
      (Real.cos a * Real.sin b - Real.sin a * Real.cos b * Real.cos C) ^ 2 +
      (Real.sin a * Real.sin C) ^ 2 := by
  have hsc_c : Real.sin c ^ 2 = 1 - Real.cos c ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq c]
  have hca : Real.cos a ^ 2 = 1 - Real.sin a ^ 2 := by linarith [Real.sin_sq_add_cos_sq a]
  have hcb : Real.cos b ^ 2 = 1 - Real.sin b ^ 2 := by linarith [Real.sin_sq_add_cos_sq b]
  have hcC : Real.cos C ^ 2 = 1 - Real.sin C ^ 2 := by linarith [Real.sin_sq_add_cos_sq C]
  rw [hsc_c, hc, sphericalCosRule]
  calc 1 - (Real.cos a * Real.cos b + Real.sin a * Real.sin b * Real.cos C) ^ 2
      = 1 - (Real.cos a ^ 2 * Real.cos b ^ 2 +
          2 * Real.cos a * Real.sin a * Real.cos b * Real.sin b * Real.cos C +
          Real.sin a ^ 2 * Real.sin b ^ 2 * Real.cos C ^ 2) := by ring
    _ = 1 - ((1 - Real.sin a ^ 2) * (1 - Real.sin b ^ 2) +
          2 * Real.cos a * Real.sin a * Real.cos b * Real.sin b * Real.cos C +
          Real.sin a ^ 2 * Real.sin b ^ 2 * (1 - Real.sin C ^ 2)) := by rw [hca, hcb, hcC]
    _ = (1 - Real.sin a ^ 2) * Real.sin b ^ 2 -
          2 * Real.cos a * Real.sin a * Real.cos b * Real.sin b * Real.cos C +
          Real.sin a ^ 2 * (1 - Real.sin b ^ 2) * (1 - Real.sin C ^ 2) +
          Real.sin a ^ 2 * Real.sin C ^ 2 := by ring
    _ = (Real.cos a * Real.sin b - Real.sin a * Real.cos b * Real.cos C) ^ 2 +
          (Real.sin a * Real.sin C) ^ 2 := by rw [← hca, ← hcb, ← hcC]; ring

/-- Angle `A ∈ (0, π)` opposite side `a` in a spherical triangle with sides `a, b` and included
angle `C`, defined by `A = arccos ((cos a * sin b - sin a * cos b * cos C) / sin c)`. -/
noncomputable def sphericalSASAngle (a b C : ℝ) : ℝ :=
  Real.arccos
    ((Real.cos a * Real.sin b - Real.sin a * Real.cos b * Real.cos C) /
      Real.sin (sphericalSASThirdSide a b C))

/-- Cosine of `sphericalSASAngle a b C` for `a, b, C ∈ (0, π)`. -/
theorem cos_sphericalSASAngle {a b C : ℝ}
    (ha : 0 < a) (ha' : a < Real.pi) (hb : 0 < b) (hb' : b < Real.pi)
    (hC : 0 < C) (hC' : C < Real.pi) :
    Real.cos (sphericalSASAngle a b C) =
      (Real.cos a * Real.sin b - Real.sin a * Real.cos b * Real.cos C) /
        Real.sin (sphericalSASThirdSide a b C) := by
  set c := sphericalSASThirdSide a b C
  have hc_mem := sphericalSASThirdSide_mem_Ioo ha ha' hb hb' hC hC'
  have hsin_c : 0 < Real.sin c := Real.sin_pos_of_pos_of_lt_pi hc_mem.1 hc_mem.2
  have hpyth := spherical_trig_pythagorean (cos_sphericalSASThirdSide ha ha' hb hb' hC hC')
  set num := Real.cos a * Real.sin b - Real.sin a * Real.cos b * Real.cos C
  have hsq_le : (num / Real.sin c) ^ 2 ≤ 1 := by
    rw [div_pow, div_le_one (pow_pos hsin_c 2)]
    linarith [sq_nonneg (Real.sin a * Real.sin C)]
  have hbounds : num / Real.sin c ∈ Set.Icc (-1 : ℝ) 1 := by
    refine ⟨?_, ?_⟩ <;> nlinarith
  exact Real.cos_arccos hbounds.1 hbounds.2

/-- Sine of `sphericalSASAngle a b C` for `a, b, C ∈ (0, π)`. -/
theorem sin_sphericalSASAngle {a b C : ℝ}
    (ha : 0 < a) (ha' : a < Real.pi) (hb : 0 < b) (hb' : b < Real.pi)
    (hC : 0 < C) (hC' : C < Real.pi) :
    Real.sin (sphericalSASAngle a b C) =
      Real.sin a * Real.sin C / Real.sin (sphericalSASThirdSide a b C) := by
  set c := sphericalSASThirdSide a b C
  have hc_mem := sphericalSASThirdSide_mem_Ioo ha ha' hb hb' hC hC'
  have hsin_c : 0 < Real.sin c := Real.sin_pos_of_pos_of_lt_pi hc_mem.1 hc_mem.2
  have hsin_a : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha ha'
  have hsin_C : 0 < Real.sin C := Real.sin_pos_of_pos_of_lt_pi hC hC'
  have hA_mem : sphericalSASAngle a b C ∈ Set.Icc 0 Real.pi :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hsin_A_nonneg : 0 ≤ Real.sin (sphericalSASAngle a b C) :=
    Real.sin_nonneg_of_mem_Icc hA_mem
  have hcos_A := cos_sphericalSASAngle ha ha' hb hb' hC hC'
  have hpyth := spherical_trig_pythagorean (cos_sphericalSASThirdSide ha ha' hb hb' hC hC')
  have hsq : Real.sin (sphericalSASAngle a b C) ^ 2 =
      (Real.sin a * Real.sin C / Real.sin c) ^ 2 := by
    have hsc := Real.sin_sq_add_cos_sq (sphericalSASAngle a b C)
    rw [hcos_A, div_pow] at hsc
    rw [div_pow]
    have hne : Real.sin c ^ 2 ≠ 0 := (pow_pos hsin_c 2).ne'
    have hmul : Real.sin (sphericalSASAngle a b C) ^ 2 * Real.sin c ^ 2 =
        (Real.sin a * Real.sin C) ^ 2 := by
      have hsc' : Real.sin (sphericalSASAngle a b C) ^ 2 * Real.sin c ^ 2 +
          (Real.cos a * Real.sin b - Real.sin a * Real.cos b * Real.cos C) ^ 2 =
          Real.sin c ^ 2 := by
        have hmul_c := congrArg (fun t => t * Real.sin c ^ 2) hsc
        have hdiv_cancel :
            (Real.cos a * Real.sin b - Real.sin a * Real.cos b * Real.cos C) ^ 2 /
              Real.sin (sphericalSASThirdSide a b C) ^ 2 * Real.sin c ^ 2 =
            (Real.cos a * Real.sin b - Real.sin a * Real.cos b * Real.cos C) ^ 2 :=
          div_mul_cancel₀ _ hne
        linarith
      dsimp [c] at hsc' ⊢
      linarith
    exact (eq_div_iff hne).mpr hmul
  have hrhs_nonneg : 0 ≤ Real.sin a * Real.sin C / Real.sin c := by positivity
  nlinarith

/-- For `a, b, C ∈ (0, π)`, `sphericalSASAngle a b C ∈ (0, π)`. -/
theorem sphericalSASAngle_mem_Ioo {a b C : ℝ}
    (ha : 0 < a) (ha' : a < Real.pi) (hb : 0 < b) (hb' : b < Real.pi)
    (hC : 0 < C) (hC' : C < Real.pi) :
    sphericalSASAngle a b C ∈ Set.Ioo 0 Real.pi := by
  have hsinA := sin_sphericalSASAngle ha ha' hb hb' hC hC'
  have hc_mem := sphericalSASThirdSide_mem_Ioo ha ha' hb hb' hC hC'
  have hsin_c : 0 < Real.sin (sphericalSASThirdSide a b C) :=
    Real.sin_pos_of_pos_of_lt_pi hc_mem.1 hc_mem.2
  have hsin_a : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha ha'
  have hsin_C : 0 < Real.sin C := Real.sin_pos_of_pos_of_lt_pi hC hC'
  have hsin_pos : 0 < Real.sin (sphericalSASAngle a b C) := by
    rw [hsinA]
    positivity
  refine ⟨?_, ?_⟩
  · by_contra hle
    push Not at hle
    have heq0 : sphericalSASAngle a b C = 0 := le_antisymm hle (Real.arccos_nonneg _)
    rw [heq0, Real.sin_zero] at hsin_pos
    exact lt_irrefl 0 hsin_pos
  · by_contra hge
    push Not at hge
    have heqpi : sphericalSASAngle a b C = Real.pi := le_antisymm (Real.arccos_le_pi _) hge
    rw [heqpi, Real.sin_pi] at hsin_pos
    exact lt_irrefl 0 hsin_pos

/-- Spherical law of sines for `sphericalSASAngle` and `sphericalSASThirdSide`:
`sin (sphericalSASAngle a b C) / sin a = sin C / sin (sphericalSASThirdSide a b C)`. -/
theorem spherical_law_of_sines {a b C : ℝ}
    (ha : 0 < a) (ha' : a < Real.pi) (hb : 0 < b) (hb' : b < Real.pi)
    (hC : 0 < C) (hC' : C < Real.pi) :
    Real.sin (sphericalSASAngle a b C) / Real.sin a =
      Real.sin C / Real.sin (sphericalSASThirdSide a b C) := by
  rw [sin_sphericalSASAngle ha ha' hb hb' hC hC']
  have hsin_a : Real.sin a ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi ha ha').ne'
  field_simp

/-- Strict monotonicity of `a ↦ sphericalSASAngle a b C` on `(0, π)` for fixed `b, C ∈ (0, π)`. -/
theorem strictMonoOn_sphericalSASAngle {b C : ℝ}
    (hb : 0 < b) (hb' : b < Real.pi) (hC : 0 < C) (hC' : C < Real.pi) :
    StrictMonoOn (fun a => sphericalSASAngle a b C) (Set.Ioo 0 Real.pi) := by
  intro a₁ ha₁ a₂ ha₂ hlt
  have hsin_a₁ : 0 < Real.sin a₁ := Real.sin_pos_of_pos_of_lt_pi ha₁.1 ha₁.2
  have hsin_a₂ : 0 < Real.sin a₂ := Real.sin_pos_of_pos_of_lt_pi ha₂.1 ha₂.2
  have hsin_b : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi hb hb'
  have hsin_C : 0 < Real.sin C := Real.sin_pos_of_pos_of_lt_pi hC hC'
  have hcot_anti : Real.cos a₂ / Real.sin a₂ < Real.cos a₁ / Real.sin a₁ := by
    rw [div_lt_div_iff₀ hsin_a₂ hsin_a₁]
    have hsub : 0 < Real.sin (a₂ - a₁) :=
      Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hlt) (by linarith [ha₁.1, ha₂.2])
    rw [Real.sin_sub] at hsub
    linarith
  set cotA : ℝ → ℝ := fun a =>
    (Real.cos a / Real.sin a * Real.sin b - Real.cos b * Real.cos C) / Real.sin C
  have hcotA_lt : cotA a₂ < cotA a₁ := by
    dsimp [cotA]
    exact div_lt_div_of_pos_right (sub_lt_sub_right (mul_lt_mul_of_pos_right hcot_anti hsin_b) _)
      hsin_C
  have hcot_eq : ∀ a (ha : a ∈ Set.Ioo (0 : ℝ) Real.pi),
      Real.cos (sphericalSASAngle a b C) / Real.sin (sphericalSASAngle a b C) = cotA a := by
    intro a ha
    have hcos := cos_sphericalSASAngle ha.1 ha.2 hb hb' hC hC'
    have hsin := sin_sphericalSASAngle ha.1 ha.2 hb hb' hC hC'
    have hsa : Real.sin a ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi ha.1 ha.2).ne'
    have hsc : Real.sin (sphericalSASThirdSide a b C) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi
        (sphericalSASThirdSide_mem_Ioo ha.1 ha.2 hb hb' hC hC').1
        (sphericalSASThirdSide_mem_Ioo ha.1 ha.2 hb hb' hC hC').2).ne'
    rw [hcos, hsin]
    dsimp [cotA]
    field_simp [hsa, hsc, hsin_C.ne']
  rw [← hcot_eq a₁ ha₁, ← hcot_eq a₂ ha₂] at hcotA_lt
  set A₁ := sphericalSASAngle a₁ b C
  set A₂ := sphericalSASAngle a₂ b C
  have hA₁ := sphericalSASAngle_mem_Ioo ha₁.1 ha₁.2 hb hb' hC hC'
  have hA₂ := sphericalSASAngle_mem_Ioo ha₂.1 ha₂.2 hb hb' hC hC'
  have hsA₁ : 0 < Real.sin A₁ := Real.sin_pos_of_pos_of_lt_pi hA₁.1 hA₁.2
  have hsA₂ : 0 < Real.sin A₂ := Real.sin_pos_of_pos_of_lt_pi hA₂.1 hA₂.2
  rw [div_lt_div_iff₀ hsA₂ hsA₁] at hcotA_lt
  have hsin_sub : 0 < Real.sin (A₂ - A₁) := by
    rw [Real.sin_sub]
    linarith
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with heq | hgt
  · have heq' : A₂ = A₁ := heq
    rw [heq', sub_self, Real.sin_zero] at hsin_sub
    exact lt_irrefl 0 hsin_sub
  · have hpos_sub : 0 < A₁ - A₂ := sub_pos.mpr hgt
    have hlt_pi : A₁ - A₂ < Real.pi := by linarith [hA₁.2, hA₂.1]
    have hsin_pos' : 0 < Real.sin (A₁ - A₂) := Real.sin_pos_of_pos_of_lt_pi hpos_sub hlt_pi
    have hneg : A₂ - A₁ = -(A₁ - A₂) := by ring
    rw [hneg, Real.sin_neg] at hsin_sub
    linarith

end EuclideanGeometry
