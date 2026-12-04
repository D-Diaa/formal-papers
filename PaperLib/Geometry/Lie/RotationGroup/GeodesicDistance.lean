/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lie.RotationGroup.Rodrigues
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Geometry.Lie.SpecialOrthogonalThree
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral

/-!
# Bi-Invariant Riemannian Metric and Geodesic Distance on $\mathrm{SO}(3)$

This module formalizes the tangent space $T_R\mathrm{SO}(3) = R\,\mathfrak{so}(3)$, the
normalized Frobenius bi-invariant Riemannian metric on $\mathrm{SO}(3)$, the closed-form geodesic
distance $d(R, Q) = \arccos((\mathrm{tr}(R^\top Q) - 1)/2)$, its quaternion half-angle lift and
metric axioms, the chordal Frobenius identity, exponential distance evaluation, Riemannian curve
length minimization, and global Lipschitz equivalence with the ambient Frobenius metric.

## Main declarations

* **Tangent spaces and bi-invariant Riemannian metric**:
  `Matrix.so3TangentSubmodule`, `Matrix.so3TangentSubmodule_def`,
  `Matrix.mem_so3TangentSubmodule_iff`, `Matrix.mul_mem_so3TangentSubmodule`,
  `Matrix.mem_so3TangentSubmodule_iff_transpose_mul_mem`,
  `Matrix.mem_so3TangentSubmodule_iff_transpose_mul_add_eq_zero`,
  `Matrix.so3TangentSubmodule_one`, `Matrix.mul_left_mem_so3TangentSubmodule`,
  `Matrix.mul_right_mem_so3TangentSubmodule`, `Matrix.transpose_mem_so3TangentSubmodule`,
  `Matrix.so3MetricInner`, `Matrix.so3MetricNorm`, `Matrix.so3MetricInner_def`,
  `Matrix.so3MetricNorm_def`, `Matrix.so3MetricInner_comm`, `Matrix.so3MetricInner_self_nonneg`,
  `Matrix.so3MetricNorm_nonneg`, `Matrix.so3MetricNorm_sq`,
  `Matrix.so3MetricInner_mul_left_of_mem_orthogonalGroup`,
  `Matrix.so3MetricInner_mul_right_of_mem_orthogonalGroup`, `Matrix.so3MetricInner_transpose`,
  `Matrix.so3MetricInner_crossProductMatrix`, `Matrix.so3MetricNorm_mul_crossProductMatrix`,
  `Matrix.so3MetricInner_eq_half_frobenius_inner`,
  `Matrix.so3MetricNorm_eq_inv_sqrt_two_mul_frobenius_norm`, `Matrix.continuous_so3MetricNorm`.
* **Geodesic distance, quaternion half-angle lift, and metric axioms**:
  `Matrix.rotDist`, `Matrix.rotDist_def`, `Matrix.rotDist_nonneg`, `Matrix.rotDist_le_pi`,
  `Matrix.rotDist_self`, `Matrix.rotDist_comm`, `Matrix.rotDist_eq_zero_iff`,
  `Matrix.rotDist_mul_left`, `Matrix.rotDist_mul_right`, `Matrix.rotDist_transpose`,
  `Matrix.continuous_rotDist`, `Quaternion.trace_rotMatrix_transpose_mul_rotMatrix`,
  `Quaternion.rotDist_rotMatrix`, `Quaternion.attitudeAngle_triangle`, `Matrix.rotDist_triangle`.
* **Chordal identity, exponential distance, Riemannian length, and Lipschitz bounds**:
  `Matrix.cos_rotDist`, `Matrix.frobenius_norm_sq_sub_eq_four_mul_one_sub_cos_rotDist`,
  `Matrix.frobenius_norm_sq_sub_eq_eight_mul_sin_sq_rotDist`,
  `Matrix.frobenius_norm_sub_eq_two_sqrt_two_mul_sin_rotDist`,
  `Matrix.rotDist_one_exp_crossProductMatrix`, `Matrix.rotDist_le_integral_so3MetricNorm`,
  `Matrix.so3MetricNorm_deriv_geodesic`, `Matrix.exists_geodesic_eq_rotDist`,
  `Matrix.inv_sqrt_two_mul_norm_le_rotDist`, `Matrix.rotDist_le_pi_div_two_sqrt_two_mul_norm`,
  `Matrix.lipschitzOnWith_rotDist`.
* **Positive and negative witnesses**:
  `Matrix.rotDist_one_diag_neg_witness`, `Matrix.rotDist_one_quarterTurn_witness`,
  `Matrix.not_rotDist_self_zero_outside_so3_witness`, `Matrix.so3MetricNorm_so3Basis_witness`,
  `Matrix.not_mem_so3TangentSubmodule_one_witness`.
-/

@[expose] public section

open scoped Matrix

namespace Matrix

/-! ### 1. Tangent space and bi-invariant Riemannian metric -/

section TangentSpace

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The tangent space $T_R\mathrm{SO}(3) = \{ R A : A \in \mathfrak{so}(3) \}$ at `R`,
realized as the image of `LieAlgebra.Orthogonal.so (Fin 3) ℝ` under `LinearMap.mulLeft ℝ R`. -/
def so3TangentSubmodule (R : Matrix (Fin 3) (Fin 3) ℝ) :
    Submodule ℝ (Matrix (Fin 3) (Fin 3) ℝ) :=
  (LieAlgebra.Orthogonal.so (Fin 3) ℝ).toSubmodule.map (LinearMap.mulLeft ℝ R)

theorem so3TangentSubmodule_def (R : Matrix (Fin 3) (Fin 3) ℝ) :
    so3TangentSubmodule R =
      (LieAlgebra.Orthogonal.so (Fin 3) ℝ).toSubmodule.map (LinearMap.mulLeft ℝ R) := rfl

theorem mem_so3TangentSubmodule_iff {R V : Matrix (Fin 3) (Fin 3) ℝ} :
    V ∈ so3TangentSubmodule R ↔ ∃ A ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ, R * A = V := by
  simp [so3TangentSubmodule_def]

/-- Left multiplication of `A ∈ so(3)` by `R` lies in `Matrix.so3TangentSubmodule R`. -/
theorem mul_mem_so3TangentSubmodule (R : Matrix (Fin 3) (Fin 3) ℝ)
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ) :
    R * A ∈ so3TangentSubmodule R := mem_so3TangentSubmodule_iff.mpr ⟨A, hA, rfl⟩


/-- Tangent-space membership at an orthogonal matrix `R ∈ O(3)`:
`V ∈ so3TangentSubmodule R` iff `Rᵀ * V ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ`. -/
theorem mem_so3TangentSubmodule_iff_transpose_mul_mem {R V : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ orthogonalGroup (Fin 3) ℝ) :
    V ∈ so3TangentSubmodule R ↔ Rᵀ * V ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ := by
  have hRRt : R * Rᵀ = 1 := (mem_orthogonalGroup_iff (Fin 3) ℝ).mp hR
  have hRtR : Rᵀ * R = 1 := (mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hR
  refine ⟨fun hV ↦ ?_, fun hmem ↦ ?_⟩
  · obtain ⟨A, hA, rfl⟩ := mem_so3TangentSubmodule_iff.mp hV
    rwa [← Matrix.mul_assoc, hRtR, Matrix.one_mul]
  · refine mem_so3TangentSubmodule_iff.mpr ⟨Rᵀ * V, hmem, ?_⟩
    rw [← Matrix.mul_assoc, hRRt, Matrix.one_mul]

/-- Differentiated orthogonality condition characterizing `Matrix.so3TangentSubmodule R` for
`R ∈ O(3)`: `V ∈ so3TangentSubmodule R ↔ Rᵀ * V + Vᵀ * R = 0`. -/
theorem mem_so3TangentSubmodule_iff_transpose_mul_add_eq_zero {R V : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ orthogonalGroup (Fin 3) ℝ) :
    V ∈ so3TangentSubmodule R ↔ Rᵀ * V + Vᵀ * R = 0 := by
  rw [mem_so3TangentSubmodule_iff_transpose_mul_mem hR, LieAlgebra.Orthogonal.mem_so,
    Matrix.transpose_mul, Matrix.transpose_transpose, eq_neg_iff_add_eq_zero, add_comm]

/-- At the identity `1`, `Matrix.so3TangentSubmodule 1` equals the Lie algebra
`LieAlgebra.Orthogonal.so (Fin 3) ℝ`. -/
@[simp, grind =] theorem so3TangentSubmodule_one :
    so3TangentSubmodule (1 : Matrix (Fin 3) (Fin 3) ℝ) =
      (LieAlgebra.Orthogonal.so (Fin 3) ℝ).toSubmodule := by
  rw [so3TangentSubmodule_def]
  have hid : LinearMap.mulLeft ℝ (1 : Matrix (Fin 3) (Fin 3) ℝ) = LinearMap.id := by
    ext A i j
    simp
  rw [hid, Submodule.map_id]

/-- Left translation maps tangent vectors at `R` to tangent vectors at `P * R`. -/
theorem mul_left_mem_so3TangentSubmodule (P : Matrix (Fin 3) (Fin 3) ℝ)
    {R V : Matrix (Fin 3) (Fin 3) ℝ} (hV : V ∈ so3TangentSubmodule R) :
    P * V ∈ so3TangentSubmodule (P * R) := by
  obtain ⟨A, hA, rfl⟩ := mem_so3TangentSubmodule_iff.mp hV
  exact mem_so3TangentSubmodule_iff.mpr ⟨A, hA, Matrix.mul_assoc P R A⟩

/-- Right translation by an orthogonal matrix `P ∈ O(3)` maps tangent vectors at `R` to tangent
vectors at `R * P`. -/
theorem mul_right_mem_so3TangentSubmodule {R P V : Matrix (Fin 3) (Fin 3) ℝ}
    (hP : P ∈ orthogonalGroup (Fin 3) ℝ) (hV : V ∈ so3TangentSubmodule R) :
    V * P ∈ so3TangentSubmodule (R * P) := by
  obtain ⟨A, hA, rfl⟩ := mem_so3TangentSubmodule_iff.mp hV
  have hPPt : P * Pᵀ = 1 := (mem_orthogonalGroup_iff (Fin 3) ℝ).mp hP
  have hskew : Pᵀ * A * P ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ := by
    rw [LieAlgebra.Orthogonal.mem_so] at hA ⊢
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hA,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  refine mem_so3TangentSubmodule_iff.mpr ⟨Pᵀ * A * P, hskew, ?_⟩
  calc
    R * P * (Pᵀ * A * P) = R * ((P * Pᵀ) * A) * P := by simp only [Matrix.mul_assoc]
    _ = R * A * P := by rw [hPPt, Matrix.one_mul]

/-- Group inversion (`R ↦ Rᵀ`) maps tangent vectors at `R ∈ O(3)` to tangent vectors at `Rᵀ`. -/
theorem transpose_mem_so3TangentSubmodule {R V : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ orthogonalGroup (Fin 3) ℝ) (hV : V ∈ so3TangentSubmodule R) :
    Vᵀ ∈ so3TangentSubmodule Rᵀ := by
  obtain ⟨A, hA, rfl⟩ := mem_so3TangentSubmodule_iff.mp hV
  have hRtR : Rᵀ * R = 1 := (mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hR
  have hAskew : Aᵀ = -A := (LieAlgebra.Orthogonal.mem_so _ _ _).mp hA
  have hskew : -(R * A * Rᵀ) ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ := by
    rw [LieAlgebra.Orthogonal.mem_so, Matrix.transpose_neg, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, hAskew, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.mul_assoc]
  refine mem_so3TangentSubmodule_iff.mpr ⟨-(R * A * Rᵀ), hskew, ?_⟩
  calc
    Rᵀ * -(R * A * Rᵀ) = -(Rᵀ * R * A * Rᵀ) := by simp only [Matrix.mul_neg, Matrix.mul_assoc]
    _ = -(A * Rᵀ) := by rw [hRtR, Matrix.one_mul]
    _ = (R * A)ᵀ := by rw [Matrix.transpose_mul, hAskew, Matrix.neg_mul]

end TangentSpace

section BiInvariantMetric

/-- The bi-invariant Riemannian inner product $\frac{1}{2}\mathrm{tr}(V_1^\top V_2)$ on
`Matrix (Fin 3) (Fin 3) ℝ`. -/
noncomputable def so3MetricInner (V₁ V₂ : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (1 / 2 : ℝ) * (V₁ᵀ * V₂).trace

/-- The bi-invariant Riemannian norm $\|V\|_R = \sqrt{\langle V, V \rangle_R}$ on
`Matrix (Fin 3) (Fin 3) ℝ`. -/
noncomputable def so3MetricNorm (V : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  Real.sqrt (so3MetricInner V V)

theorem so3MetricInner_def (V₁ V₂ : Matrix (Fin 3) (Fin 3) ℝ) :
    so3MetricInner V₁ V₂ = (1 / 2 : ℝ) * (V₁ᵀ * V₂).trace := rfl

theorem so3MetricNorm_def (V : Matrix (Fin 3) (Fin 3) ℝ) :
    so3MetricNorm V = Real.sqrt (so3MetricInner V V) := rfl

@[simp] theorem so3MetricInner_zero_left (V : Matrix (Fin 3) (Fin 3) ℝ) :
    so3MetricInner 0 V = 0 := by simp [so3MetricInner_def]

@[simp] theorem so3MetricInner_zero_right (V : Matrix (Fin 3) (Fin 3) ℝ) :
    so3MetricInner V 0 = 0 := by simp [so3MetricInner_def]

@[simp] theorem so3MetricNorm_zero :
    so3MetricNorm (0 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by simp [so3MetricNorm_def]

/-- Symmetry of `Matrix.so3MetricInner`. -/
theorem so3MetricInner_comm (V₁ V₂ : Matrix (Fin 3) (Fin 3) ℝ) :
    so3MetricInner V₁ V₂ = so3MetricInner V₂ V₁ := by
  rw [so3MetricInner_def, so3MetricInner_def, ← Matrix.trace_transpose (V₁ᵀ * V₂),
    Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Nonnegativity of `Matrix.so3MetricInner V V`. -/
theorem so3MetricInner_self_nonneg (V : Matrix (Fin 3) (Fin 3) ℝ) :
    0 ≤ so3MetricInner V V := by
  rw [so3MetricInner_def]
  refine mul_nonneg (by norm_num) ?_
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (V j i)

/-- Nonnegativity of `Matrix.so3MetricNorm`. -/
theorem so3MetricNorm_nonneg (V : Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ so3MetricNorm V :=
  Real.sqrt_nonneg _

/-- Squared bi-invariant norm equals the self inner product. -/
theorem so3MetricNorm_sq (V : Matrix (Fin 3) (Fin 3) ℝ) :
    so3MetricNorm V ^ 2 = so3MetricInner V V := Real.sq_sqrt (so3MetricInner_self_nonneg V)

/-- Left $\mathrm{O}(3)$-invariance of `Matrix.so3MetricInner`. -/
theorem so3MetricInner_mul_left_of_mem_orthogonalGroup {P : Matrix (Fin 3) (Fin 3) ℝ}
    (hP : P ∈ orthogonalGroup (Fin 3) ℝ) (V₁ V₂ : Matrix (Fin 3) (Fin 3) ℝ) :
    so3MetricInner (P * V₁) (P * V₂) = so3MetricInner V₁ V₂ := by
  rw [so3MetricInner_def, so3MetricInner_def, Matrix.transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Pᵀ P V₂, (mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hP, Matrix.one_mul]

/-- Right $\mathrm{O}(3)$-invariance of `Matrix.so3MetricInner`. -/
theorem so3MetricInner_mul_right_of_mem_orthogonalGroup {P : Matrix (Fin 3) (Fin 3) ℝ}
    (hP : P ∈ orthogonalGroup (Fin 3) ℝ) (V₁ V₂ : Matrix (Fin 3) (Fin 3) ℝ) :
    so3MetricInner (V₁ * P) (V₂ * P) = so3MetricInner V₁ V₂ := by
  rw [so3MetricInner_def, so3MetricInner_def, Matrix.transpose_mul, Matrix.trace_mul_comm,
    Matrix.mul_assoc, ← Matrix.mul_assoc P Pᵀ, (mem_orthogonalGroup_iff (Fin 3) ℝ).mp hP,
    Matrix.one_mul, Matrix.trace_mul_comm]

/-- Transpose invariance of `Matrix.so3MetricInner`. -/
@[simp, grind =] theorem so3MetricInner_transpose (V₁ V₂ : Matrix (Fin 3) (Fin 3) ℝ) :
    so3MetricInner V₁ᵀ V₂ᵀ = so3MetricInner V₁ V₂ := by
  rw [so3MetricInner_def, Matrix.transpose_transpose, Matrix.trace_mul_comm,
    ← so3MetricInner_def, so3MetricInner_comm]

/-- Left $\mathrm{O}(3)$-invariance of `Matrix.so3MetricNorm`. -/
theorem so3MetricNorm_mul_left_of_mem_orthogonalGroup {P : Matrix (Fin 3) (Fin 3) ℝ}
    (hP : P ∈ orthogonalGroup (Fin 3) ℝ) (V : Matrix (Fin 3) (Fin 3) ℝ) :
    so3MetricNorm (P * V) = so3MetricNorm V := by
  rw [so3MetricNorm_def, so3MetricInner_mul_left_of_mem_orthogonalGroup hP, ← so3MetricNorm_def]

/-- Isometric identification of $\mathbb{R}^3$ with
$(\mathfrak{so}(3), \langle\cdot,\cdot\rangle_I)$:
`so3MetricInner (crossProductMatrix ℝ x) (crossProductMatrix ℝ y) = x ⬝ᵥ y`. -/
@[simp, grind =] theorem so3MetricInner_crossProductMatrix (x y : Fin 3 → ℝ) :
    so3MetricInner (TauCeti.crossProductMatrix ℝ x) (TauCeti.crossProductMatrix ℝ y) = x ⬝ᵥ y := by
  rw [so3MetricInner_def, TauCeti.transpose_crossProductMatrix, Matrix.neg_mul, Matrix.trace_neg,
    trace_crossProductMatrix_mul_crossProductMatrix]
  ring

/-- Bi-invariant norm of a hat matrix equals the Euclidean norm $\sqrt{x \cdot x}$. -/
@[simp, grind =] theorem so3MetricNorm_crossProductMatrix (x : Fin 3 → ℝ) :
    so3MetricNorm (TauCeti.crossProductMatrix ℝ x) = √(x ⬝ᵥ x) := by
  rw [so3MetricNorm_def, so3MetricInner_crossProductMatrix]

/-- For any orthogonal matrix `R ∈ O(3)` and `x : Fin 3 → ℝ`,
`so3MetricNorm (R * TauCeti.crossProductMatrix ℝ x) = √(x ⬝ᵥ x)`. -/
theorem so3MetricNorm_mul_crossProductMatrix {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ orthogonalGroup (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    so3MetricNorm (R * TauCeti.crossProductMatrix ℝ x) = √(x ⬝ᵥ x) := by
  rw [so3MetricNorm_mul_left_of_mem_orthogonalGroup hR, so3MetricNorm_crossProductMatrix]

end BiInvariantMetric

section FrobeniusNorm

open scoped Matrix.Norms.Frobenius InnerProductSpace

/-- Relation between `Matrix.so3MetricInner` and the Frobenius inner product:
`so3MetricInner V₁ V₂ = (1 / 2) * ⟪V₁, V₂⟫_ℝ`. -/
theorem so3MetricInner_eq_half_frobenius_inner (V₁ V₂ : Matrix (Fin 3) (Fin 3) ℝ) :
    so3MetricInner V₁ V₂ = (1 / 2 : ℝ) * ⟪V₁, V₂⟫_ℝ := by
  rw [so3MetricInner_def, frobenius_inner_eq_trace_conjTranspose_mul,
    conjTranspose_eq_transpose_of_trivial]

/-- Relation between `Matrix.so3MetricNorm` and the Frobenius norm:
`so3MetricNorm V = (1 / Real.sqrt 2) * ‖V‖`. -/
theorem so3MetricNorm_eq_inv_sqrt_two_mul_frobenius_norm (V : Matrix (Fin 3) (Fin 3) ℝ) :
    so3MetricNorm V = (1 / Real.sqrt 2) * ‖V‖ := by
  rw [so3MetricNorm_def, so3MetricInner_eq_half_frobenius_inner, real_inner_self_eq_norm_sq,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (norm_nonneg _), Real.sqrt_div zero_le_one,
    Real.sqrt_one]

/-- Continuity of `Matrix.so3MetricNorm` on `Matrix (Fin 3) (Fin 3) ℝ`. -/
@[continuity, fun_prop] theorem continuous_so3MetricNorm :
    Continuous (so3MetricNorm : Matrix (Fin 3) (Fin 3) ℝ → ℝ) := by
  have hfun : (so3MetricNorm : Matrix (Fin 3) (Fin 3) ℝ → ℝ) =
      fun V ↦ (1 / Real.sqrt 2) * ‖V‖ :=
    funext so3MetricNorm_eq_inv_sqrt_two_mul_frobenius_norm
  rw [hfun]
  exact continuous_const.mul continuous_norm

end FrobeniusNorm

/-! ### 2. Geodesic distance, quaternion lift, and metric axioms -/

section GeodesicDistance

/-- The geodesic distance on $\mathrm{SO}(3)$:
$d(R, Q) = \arccos((\mathrm{tr}(R^\top Q) - 1) / 2)$. -/
noncomputable def rotDist (R Q : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  Real.arccos (((Rᵀ * Q).trace - 1) / 2)

theorem rotDist_def (R Q : Matrix (Fin 3) (Fin 3) ℝ) :
    rotDist R Q = Real.arccos (((Rᵀ * Q).trace - 1) / 2) := rfl

/-- Nonnegativity of `Matrix.rotDist`. -/
theorem rotDist_nonneg (R Q : Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ rotDist R Q :=
  Real.arccos_nonneg _

/-- Upper bound `rotDist R Q ≤ π`. -/
theorem rotDist_le_pi (R Q : Matrix (Fin 3) (Fin 3) ℝ) : rotDist R Q ≤ Real.pi :=
  Real.arccos_le_pi _

/-- Self-distance vanishes for every `R ∈ SO(3)`. -/
theorem rotDist_self {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ specialOrthogonalGroup (Fin 3) ℝ) : rotDist R R = 0 := by
  rw [rotDist_def, (mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hR.1, Matrix.trace_one,
    Fintype.card_fin]
  norm_num

@[simp] theorem rotDist_one_one : rotDist (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 = 0 :=
  rotDist_self (one_mem (specialOrthogonalGroup (Fin 3) ℝ))

/-- Symmetry of `Matrix.rotDist` for all `3 × 3` real matrices. -/
theorem rotDist_comm (R Q : Matrix (Fin 3) (Fin 3) ℝ) : rotDist R Q = rotDist Q R := by
  rw [rotDist_def, rotDist_def, ← Matrix.trace_transpose (Rᵀ * Q), Matrix.transpose_mul,
    Matrix.transpose_transpose]

private lemma mem_specialOrthogonalGroup_transpose {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ specialOrthogonalGroup (Fin 3) ℝ) :
    Rᵀ ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff', Matrix.transpose_transpose,
    Matrix.det_transpose]
  exact ⟨(mem_orthogonalGroup_iff (Fin 3) ℝ).mp hR.1, (mem_specialOrthogonalGroup_iff.mp hR).2⟩

/-- Zero-distance characterization on $\mathrm{SO}(3)$:
for `R, Q ∈ SO(3)`, `rotDist R Q = 0 ↔ R = Q`. -/
theorem rotDist_eq_zero_iff {R Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ specialOrthogonalGroup (Fin 3) ℝ)
    (hQ : Q ∈ specialOrthogonalGroup (Fin 3) ℝ) :
    rotDist R Q = 0 ↔ R = Q := by
  have hRQ : Rᵀ * Q ∈ specialOrthogonalGroup (Fin 3) ℝ :=
    Submonoid.mul_mem _ (mem_specialOrthogonalGroup_transpose hR) hQ
  have htr_le := trace_le_three_of_mem_specialOrthogonalGroup hRQ
  have hge_iff : 1 ≤ ((Rᵀ * Q).trace - 1) / 2 ↔ (Rᵀ * Q).trace = 3 :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [rotDist_def, Real.arccos_eq_zero, hge_iff,
    ← eq_one_iff_trace_eq_three_of_mem_specialOrthogonalGroup hRQ]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [← h, (mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hR.1]⟩
  calc
    R = R * (Rᵀ * Q) := by rw [h, Matrix.mul_one]
    _ = (R * Rᵀ) * Q := (Matrix.mul_assoc R Rᵀ Q).symm
    _ = Q := by rw [(mem_orthogonalGroup_iff (Fin 3) ℝ).mp hR.1, Matrix.one_mul]

/-- Left $\mathrm{O}(3)$-invariance of `Matrix.rotDist`. -/
theorem rotDist_mul_left {P : Matrix (Fin 3) (Fin 3) ℝ}
    (hP : P ∈ orthogonalGroup (Fin 3) ℝ) (R Q : Matrix (Fin 3) (Fin 3) ℝ) :
    rotDist (P * R) (P * Q) = rotDist R Q := by
  rw [rotDist_def, rotDist_def, Matrix.transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Pᵀ P Q, (mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hP, Matrix.one_mul]

/-- Right $\mathrm{O}(3)$-invariance of `Matrix.rotDist`. -/
theorem rotDist_mul_right {P : Matrix (Fin 3) (Fin 3) ℝ}
    (hP : P ∈ orthogonalGroup (Fin 3) ℝ) (R Q : Matrix (Fin 3) (Fin 3) ℝ) :
    rotDist (R * P) (Q * P) = rotDist R Q := by
  rw [rotDist_def, rotDist_def, Matrix.transpose_mul, Matrix.trace_mul_comm, Matrix.mul_assoc,
    ← Matrix.mul_assoc P Pᵀ, (mem_orthogonalGroup_iff (Fin 3) ℝ).mp hP, Matrix.one_mul,
    Matrix.trace_mul_comm]

/-- Transpose invariance of `Matrix.rotDist`. -/
@[simp, grind =] theorem rotDist_transpose (R Q : Matrix (Fin 3) (Fin 3) ℝ) :
    rotDist Rᵀ Qᵀ = rotDist R Q := by
  rw [rotDist_def, rotDist_def, Matrix.transpose_transpose, Matrix.trace_mul_comm,
    ← Matrix.trace_transpose (Qᵀ * R), Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Continuity of `Matrix.rotDist` on `Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ`. -/
@[continuity, fun_prop] theorem continuous_rotDist :
    Continuous (fun p : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦ rotDist p.1 p.2) := by
  have hmat : Continuous (fun p : Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦
      p.1ᵀ * p.2) :=
    continuous_fst.matrix_transpose.mul continuous_snd
  exact (((hmat.matrix_trace.sub continuous_const).div_const 2).arccos)

end GeodesicDistance

end Matrix

namespace Quaternion

/-- Quaternion half-angle trace formula: for unit quaternions `q₁, q₂`,
$\mathrm{tr}(R(q_1)^\top R(q_2)) = 4 (q_1 \cdot q_2)^2 - 1$. -/
theorem trace_rotMatrix_transpose_mul_rotMatrix {q₁ q₂ : ℍ[ℝ]}
    (h₁ : Quaternion.normSq q₁ = 1) (h₂ : Quaternion.normSq q₂ = 1) :
    Matrix.trace ((rotMatrix q₁)ᵀ * rotMatrix q₂) =
      4 * (dotProduct (finFourLinearEquiv.symm q₁) (finFourLinearEquiv.symm q₂)) ^ 2 - 1 := by
  have hre : (star q₁ * q₂).re =
      dotProduct (finFourLinearEquiv.symm q₁) (finFourLinearEquiv.symm q₂) := by
    simp [dotProduct, Fin.sum_univ_four]
  rw [← rotMatrix_star, ← rotMatrix_mul, trace_rotMatrix, map_mul, normSq_star, h₁, h₂, mul_one,
    hre]

/-- Quaternion lift of `Matrix.rotDist`: for unit quaternions `q₁, q₂`,
`Matrix.rotDist (rotMatrix q₁) (rotMatrix q₂) = attitudeAngle q₁ q₂`. -/
theorem rotDist_rotMatrix {q₁ q₂ : ℍ[ℝ]}
    (h₁ : Quaternion.normSq q₁ = 1) (h₂ : Quaternion.normSq q₂ = 1) :
    Matrix.rotDist (rotMatrix q₁) (rotMatrix q₂) = attitudeAngle q₁ q₂ := by
  rw [Matrix.rotDist_def, ← one_add_two_mul_cos_attitudeAngle h₁ h₂]
  have hdiv : (1 + 2 * Real.cos (attitudeAngle q₁ q₂) - 1) / 2 =
      Real.cos (attitudeAngle q₁ q₂) := by
    ring
  rw [hdiv, Real.arccos_cos (attitudeAngle_nonneg q₁ q₂) (attitudeAngle_le_pi q₁ q₂)]

private lemma sq_dotProduct_le_fin_four (a b : Fin 4 → ℝ) :
    (dotProduct a b) ^ 2 ≤ dotProduct a a * dotProduct b b := by
  simp only [dotProduct, Fin.sum_univ_four]
  nlinarith [sq_nonneg (a 0 * b 1 - a 1 * b 0), sq_nonneg (a 0 * b 2 - a 2 * b 0),
    sq_nonneg (a 0 * b 3 - a 3 * b 0), sq_nonneg (a 1 * b 2 - a 2 * b 1),
    sq_nonneg (a 1 * b 3 - a 3 * b 1), sq_nonneg (a 2 * b 3 - a 3 * b 2)]

private lemma dotProduct_finFour_unit {q : ℍ[ℝ]} (hq : Quaternion.normSq q = 1) :
    dotProduct (finFourLinearEquiv.symm q) (finFourLinearEquiv.symm q) = 1 := by
  rw [dotProduct_self_eq_normSq, LinearEquiv.apply_symm_apply, hq]

private lemma dotProduct_finFour_le_one {v₁ v₂ : Fin 4 → ℝ}
    (h₁ : dotProduct v₁ v₁ = 1) (h₂ : dotProduct v₂ v₂ = 1) : dotProduct v₁ v₂ ≤ 1 := by
  have hsq := sq_dotProduct_le_fin_four v₁ v₂
  rw [h₁, h₂, mul_one] at hsq
  nlinarith

/-- Triangle inequality for the geodesic attitude angle on unit quaternions. -/
theorem attitudeAngle_triangle {q₁ q₂ q₃ : ℍ[ℝ]}
    (h₁ : Quaternion.normSq q₁ = 1) (h₂ : Quaternion.normSq q₂ = 1)
    (h₃ : Quaternion.normSq q₃ = 1) :
    attitudeAngle q₁ q₃ ≤ attitudeAngle q₁ q₂ + attitudeAngle q₂ q₃ := by
  wlog h12 : 0 ≤ dotProduct (finFourLinearEquiv.symm q₁) (finFourLinearEquiv.symm q₂)
    generalizing q₁
  · have h12' : 0 ≤ dotProduct (finFourLinearEquiv.symm (-q₁)) (finFourLinearEquiv.symm q₂) := by
      rw [map_neg, neg_dotProduct]; linarith
    simpa [attitudeAngle_neg_left] using this (by simpa using h₁) h12'
  wlog h23 : 0 ≤ dotProduct (finFourLinearEquiv.symm q₂) (finFourLinearEquiv.symm q₃)
    generalizing q₃
  · have h23' : 0 ≤ dotProduct (finFourLinearEquiv.symm q₂) (finFourLinearEquiv.symm (-q₃)) := by
      rw [map_neg, dotProduct_neg]; linarith
    simpa [attitudeAngle_neg_right] using this (by simpa using h₃) h23'
  set v₁ := finFourLinearEquiv.symm q₁
  set v₂ := finFourLinearEquiv.symm q₂
  set v₃ := finFourLinearEquiv.symm q₃
  have hv₁ : dotProduct v₁ v₁ = 1 := dotProduct_finFour_unit h₁
  have hv₂ : dotProduct v₂ v₂ = 1 := dotProduct_finFour_unit h₂
  have hv₃ : dotProduct v₃ v₃ = 1 := dotProduct_finFour_unit h₃
  set α := Real.arccos (dotProduct v₁ v₂)
  set β := Real.arccos (dotProduct v₂ v₃)
  have hα0 : 0 ≤ α := Real.arccos_nonneg _
  have hβ0 : 0 ≤ β := Real.arccos_nonneg _
  have hcosα : Real.cos α = dotProduct v₁ v₂ :=
    Real.cos_arccos (by linarith) (dotProduct_finFour_le_one hv₁ hv₂)
  have hcosβ : Real.cos β = dotProduct v₂ v₃ :=
    Real.cos_arccos (by linarith) (dotProduct_finFour_le_one hv₂ hv₃)
  have hsinα_nn : 0 ≤ Real.sin α :=
    Real.sin_nonneg_of_nonneg_of_le_pi hα0 (Real.arccos_le_pi _)
  have hsinβ_nn : 0 ≤ Real.sin β :=
    Real.sin_nonneg_of_nonneg_of_le_pi hβ0 (Real.arccos_le_pi _)
  rw [attitudeAngle_def, attitudeAngle_def, attitudeAngle_def,
    abs_of_nonneg h12, abs_of_nonneg h23]
  suffices h : Real.arccos |dotProduct v₁ v₃| ≤ α + β by linarith
  rcases le_or_gt (Real.pi / 2) (α + β) with hpi | hlt
  · exact (Real.arccos_le_pi_div_two.mpr (abs_nonneg _)).trans hpi
  · set w₁ := v₁ - dotProduct v₁ v₂ • v₂
    set w₃ := v₃ - dotProduct v₂ v₃ • v₂
    have hw₁_sq : dotProduct w₁ w₁ = Real.sin α ^ 2 := by
      dsimp [w₁]
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        hv₁, hv₂, ← hcosα, dotProduct_comm v₂ v₁]
      linarith [Real.sin_sq_add_cos_sq α]
    have hw₃_sq : dotProduct w₃ w₃ = Real.sin β ^ 2 := by
      dsimp [w₃]
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        hv₃, hv₂, ← hcosβ, dotProduct_comm v₃ v₂]
      linarith [Real.sin_sq_add_cos_sq β]
    have hw_abs : |dotProduct w₁ w₃| ≤ Real.sin α * Real.sin β := by
      rw [← abs_of_nonneg (mul_nonneg hsinα_nn hsinβ_nn), ← sq_le_sq]
      simpa [hw₁_sq, hw₃_sq, mul_pow] using sq_dotProduct_le_fin_four w₁ w₃
    have hdecomp : dotProduct v₁ v₃ = dotProduct v₁ v₂ * dotProduct v₂ v₃ + dotProduct w₁ w₃ := by
      dsimp [w₁, w₃]
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        hv₂]
      ring
    have hcos_le : Real.cos (α + β) ≤ |dotProduct v₁ v₃| := by
      rw [Real.cos_add, hcosα, hcosβ]
      have hlow := (abs_le.mp hw_abs).1
      exact (show dotProduct v₁ v₂ * dotProduct v₂ v₃ - Real.sin α * Real.sin β ≤
        dotProduct v₁ v₃ by linarith).trans (le_abs_self _)
    exact (Real.arccos_le_arccos hcos_le).trans_eq
      (Real.arccos_cos (add_nonneg hα0 hβ0) (by linarith [Real.pi_pos]))

end Quaternion

namespace Matrix

section TriangleInequality

/-- Triangle inequality for `Matrix.rotDist` on $\mathrm{SO}(3)$:
for `R, P, Q ∈ SO(3)`, `rotDist R Q ≤ rotDist R P + rotDist P Q`. -/
theorem rotDist_triangle {R P Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ specialOrthogonalGroup (Fin 3) ℝ)
    (hP : P ∈ specialOrthogonalGroup (Fin 3) ℝ)
    (hQ : Q ∈ specialOrthogonalGroup (Fin 3) ℝ) :
    rotDist R Q ≤ rotDist R P + rotDist P Q := by
  obtain ⟨u₁, hu₁⟩ := Quaternion.toSO3Hom_surjective ⟨R, hR⟩
  obtain ⟨u₂, hu₂⟩ := Quaternion.toSO3Hom_surjective ⟨P, hP⟩
  obtain ⟨u₃, hu₃⟩ := Quaternion.toSO3Hom_surjective ⟨Q, hQ⟩
  have h1 : Quaternion.rotMatrix u₁.1 = R := by
    simpa [Quaternion.toSO3Hom_val] using congrArg Subtype.val hu₁
  have h2 : Quaternion.rotMatrix u₂.1 = P := by
    simpa [Quaternion.toSO3Hom_val] using congrArg Subtype.val hu₂
  have h3 : Quaternion.rotMatrix u₃.1 = Q := by
    simpa [Quaternion.toSO3Hom_val] using congrArg Subtype.val hu₃
  have hn₁ := (Quaternion.mem_unitary_iff_normSq_eq_one u₁.1).mp u₁.2
  have hn₂ := (Quaternion.mem_unitary_iff_normSq_eq_one u₂.1).mp u₂.2
  have hn₃ := (Quaternion.mem_unitary_iff_normSq_eq_one u₃.1).mp u₃.2
  rw [← h1, ← h2, ← h3, Quaternion.rotDist_rotMatrix hn₁ hn₃,
    Quaternion.rotDist_rotMatrix hn₁ hn₂, Quaternion.rotDist_rotMatrix hn₂ hn₃]
  exact Quaternion.attitudeAngle_triangle hn₁ hn₂ hn₃

end TriangleInequality

/-! ### 3. Chordal Frobenius identity, exponential distance, curve length, and Lipschitz bounds -/

section ChordalAndCos

/-- Cosine of the geodesic distance on $\mathrm{SO}(3)$:
for `R, Q ∈ SO(3)`, `cos (rotDist R Q) = ((Rᵀ * Q).trace - 1) / 2`. -/
theorem cos_rotDist {R Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ specialOrthogonalGroup (Fin 3) ℝ)
    (hQ : Q ∈ specialOrthogonalGroup (Fin 3) ℝ) :
    Real.cos (rotDist R Q) = ((Rᵀ * Q).trace - 1) / 2 := by
  have hRQ : Rᵀ * Q ∈ specialOrthogonalGroup (Fin 3) ℝ :=
    Submonoid.mul_mem _ (mem_specialOrthogonalGroup_transpose hR) hQ
  have hlo := neg_one_le_trace_of_mem_specialOrthogonalGroup hRQ
  have hhi := trace_le_three_of_mem_specialOrthogonalGroup hRQ
  rw [rotDist_def]; exact Real.cos_arccos (by linarith) (by linarith)

/-- Trace of `Rᵀ * Q` in terms of `Matrix.rotDist R Q`:
`(Rᵀ * Q).trace = 1 + 2 * cos (rotDist R Q)` for `R, Q ∈ SO(3)`. -/
theorem trace_transpose_mul_of_mem_specialOrthogonalGroup {R Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ specialOrthogonalGroup (Fin 3) ℝ) (hQ : Q ∈ specialOrthogonalGroup (Fin 3) ℝ) :
    (Rᵀ * Q).trace = 1 + 2 * Real.cos (rotDist R Q) := by linarith [cos_rotDist hR hQ]

end ChordalAndCos

section FrobeniusMetricBounds

open scoped Matrix.Norms.Frobenius InnerProductSpace

/-- Chordal squared Frobenius identity in cosine form:
$\|R - Q\|_{\mathrm{F}}^2 = 4(1 - \cos d(R, Q))$ for `R, Q ∈ SO(3)`. -/
theorem frobenius_norm_sq_sub_eq_four_mul_one_sub_cos_rotDist {R Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ specialOrthogonalGroup (Fin 3) ℝ) (hQ : Q ∈ specialOrthogonalGroup (Fin 3) ℝ) :
    ‖R - Q‖ ^ 2 = 4 * (1 - Real.cos (rotDist R Q)) := by
  have htr_sym : (Qᵀ * R).trace = (Rᵀ * Q).trace := by
    rw [← Matrix.trace_transpose (Qᵀ * R), Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [← real_inner_self_eq_norm_sq, frobenius_inner_eq_trace_conjTranspose_mul,
    conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_sub, (mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hR.1,
    (mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hQ.1, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, htr_sym,
    trace_transpose_mul_of_mem_specialOrthogonalGroup hR hQ]
  norm_num; ring

/-- Chordal squared Frobenius identity in half-angle sine form:
$\|R - Q\|_{\mathrm{F}}^2 = 8 \sin^2(d(R, Q) / 2)$ for `R, Q ∈ SO(3)`. -/
theorem frobenius_norm_sq_sub_eq_eight_mul_sin_sq_rotDist {R Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ specialOrthogonalGroup (Fin 3) ℝ) (hQ : Q ∈ specialOrthogonalGroup (Fin 3) ℝ) :
    ‖R - Q‖ ^ 2 = 8 * Real.sin (rotDist R Q / 2) ^ 2 := by
  rw [frobenius_norm_sq_sub_eq_four_mul_one_sub_cos_rotDist hR hQ, Real.sin_sq_eq_half_sub,
    two_mul, add_halves]
  ring

/-- Chordal Frobenius norm identity:
$\|R - Q\|_{\mathrm{F}} = 2\sqrt{2} \sin(d(R, Q) / 2)$ for `R, Q ∈ SO(3)`. -/
theorem frobenius_norm_sub_eq_two_sqrt_two_mul_sin_rotDist {R Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ specialOrthogonalGroup (Fin 3) ℝ) (hQ : Q ∈ specialOrthogonalGroup (Fin 3) ℝ) :
    ‖R - Q‖ = 2 * Real.sqrt 2 * Real.sin (rotDist R Q / 2) := by
  have hsin_nn : 0 ≤ Real.sin (rotDist R Q / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg (rotDist_nonneg R Q) (by norm_num))
      (by linarith [rotDist_le_pi R Q, Real.pi_pos])
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [frobenius_norm_sq_sub_eq_eight_mul_sin_sq_rotDist hR hQ, mul_pow, mul_pow,
    Real.sq_sqrt (by norm_num)]
  ring

/-- Lower bound of the global Lipschitz equivalence on $\mathrm{SO}(3)$:
$\frac{1}{\sqrt{2}} \|R - Q\|_{\mathrm{F}} \le d(R, Q)$ for `R, Q ∈ SO(3)`. -/
theorem inv_sqrt_two_mul_norm_le_rotDist {R Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ specialOrthogonalGroup (Fin 3) ℝ) (hQ : Q ∈ specialOrthogonalGroup (Fin 3) ℝ) :
    (1 / Real.sqrt 2) * ‖R - Q‖ ≤ rotDist R Q := by
  rw [frobenius_norm_sub_eq_two_sqrt_two_mul_sin_rotDist hR hQ]
  have hcancel : (1 / Real.sqrt 2) * (2 * Real.sqrt 2 * Real.sin (rotDist R Q / 2)) =
      2 * Real.sin (rotDist R Q / 2) := by field_simp [Real.sqrt_ne_zero'.mpr two_pos]
  rw [hcancel]
  have hsin : Real.sin (rotDist R Q / 2) ≤ rotDist R Q / 2 :=
    Real.sin_le (div_nonneg (rotDist_nonneg R Q) (by norm_num))
  linarith

/-- Upper bound of the global Lipschitz equivalence on $\mathrm{SO}(3)$:
$d(R, Q) \le \frac{\pi}{2\sqrt{2}} \|R - Q\|_{\mathrm{F}}$ for `R, Q ∈ SO(3)`. -/
theorem rotDist_le_pi_div_two_sqrt_two_mul_norm {R Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ specialOrthogonalGroup (Fin 3) ℝ) (hQ : Q ∈ specialOrthogonalGroup (Fin 3) ℝ) :
    rotDist R Q ≤ (Real.pi / (2 * Real.sqrt 2)) * ‖R - Q‖ := by
  rw [frobenius_norm_sub_eq_two_sqrt_two_mul_sin_rotDist hR hQ]
  have hjordan : (2 / Real.pi) * (rotDist R Q / 2) ≤ Real.sin (rotDist R Q / 2) :=
    Real.mul_le_sin (div_nonneg (rotDist_nonneg R Q) (by norm_num))
      (by linarith [rotDist_le_pi R Q])
  have hid : (Real.pi / (2 * Real.sqrt 2)) * (2 * Real.sqrt 2 *
      ((2 / Real.pi) * (rotDist R Q / 2))) = rotDist R Q := by
    field_simp [Real.pi_ne_zero, Real.sqrt_ne_zero'.mpr two_pos]
  exact hid.symm.trans_le
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hjordan (by positivity)) (by positivity))

/-- Global Lipschitz continuity of `Matrix.rotDist` on $\mathrm{SO}(3) \times \mathrm{SO}(3)$ with
constant $\frac{\pi}{2\sqrt{2}}$ in the sum of Frobenius displacements:
$|d(R_1, Q_1) - d(R_2, Q_2)| \le \frac{\pi}{2\sqrt{2}}(\|R_1 - R_2\|_{\mathrm{F}} +
\|Q_1 - Q_2\|_{\mathrm{F}})$. -/
theorem lipschitzOnWith_rotDist {R₁ Q₁ R₂ Q₂ : Matrix (Fin 3) (Fin 3) ℝ}
    (hR₁ : R₁ ∈ specialOrthogonalGroup (Fin 3) ℝ) (hQ₁ : Q₁ ∈ specialOrthogonalGroup (Fin 3) ℝ)
    (hR₂ : R₂ ∈ specialOrthogonalGroup (Fin 3) ℝ) (hQ₂ : Q₂ ∈ specialOrthogonalGroup (Fin 3) ℝ) :
    |rotDist R₁ Q₁ - rotDist R₂ Q₂| ≤
      (Real.pi / (2 * Real.sqrt 2)) * (‖R₁ - R₂‖ + ‖Q₁ - Q₂‖) := by
  have h1 := rotDist_triangle hR₁ hR₂ hQ₁
  have h2 := rotDist_triangle hR₂ hQ₂ hQ₁; rw [rotDist_comm Q₂ Q₁] at h2
  have h3 := rotDist_triangle hR₂ hR₁ hQ₂; rw [rotDist_comm R₂ R₁] at h3
  have h4 := rotDist_triangle hR₁ hQ₁ hQ₂
  have htri₁ : rotDist R₁ Q₁ - rotDist R₂ Q₂ ≤ rotDist R₁ R₂ + rotDist Q₁ Q₂ := by linarith
  have htri₂ : rotDist R₂ Q₂ - rotDist R₁ Q₁ ≤ rotDist R₁ R₂ + rotDist Q₁ Q₂ := by linarith
  have hR := rotDist_le_pi_div_two_sqrt_two_mul_norm hR₁ hR₂
  have hQ := rotDist_le_pi_div_two_sqrt_two_mul_norm hQ₁ hQ₂
  linarith [abs_le.mpr ⟨by linarith, htri₁⟩]

end FrobeniusMetricBounds

/-- Geodesic distance from the identity to an exponential rotation: if `u ⬝ᵥ u ≤ π ^ 2`, then
`Matrix.rotDist 1 (NormedSpace.exp (TauCeti.crossProductMatrix ℝ u)) = √(u ⬝ᵥ u)`. -/
theorem rotDist_one_exp_crossProductMatrix {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u ≤ Real.pi ^ 2) :
    Matrix.rotDist 1 (NormedSpace.exp (TauCeti.crossProductMatrix ℝ u)) = √(u ⬝ᵥ u) := by
  by_cases hu0 : u = 0
  · subst hu0; simp
  · have hpos : 0 < u ⬝ᵥ u := by
      have hnn : 0 ≤ u ⬝ᵥ u := by
        rw [dotProduct, Fin.sum_univ_three]; simp only [← sq]; positivity
      exact lt_of_le_of_ne hnn fun h ↦ hu0 (dotProduct_self_eq_zero.mp h.symm)
    set θ := √(u ⬝ᵥ u)
    have hθ_pos : 0 < θ := Real.sqrt_pos.mpr hpos
    have hθ_le : θ ≤ Real.pi := Real.sqrt_le_iff.mpr ⟨Real.pi_pos.le, hu⟩
    set v := θ⁻¹ • u
    have hv : v ⬝ᵥ v = 1 := by
      rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, inv_pow,
        Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
    have hu_eq : u = θ • v := by dsimp [v]; rw [smul_inv_smul₀ hθ_pos.ne']
    have hexp_eq : NormedSpace.exp (TauCeti.crossProductMatrix ℝ u) =
        NormedSpace.exp (θ • TauCeti.crossProductMatrix ℝ v) := by
      conv_lhs => rw [hu_eq, map_smul]
    rw [Matrix.rotDist_def, Matrix.transpose_one, Matrix.one_mul, hexp_eq,
      trace_exp_smul_crossProductMatrix hv θ]
    have hdiv : (1 + 2 * Real.cos θ - 1) / 2 = Real.cos θ := by ring
    rw [hdiv, Real.arccos_cos hθ_pos.le hθ_le]

section RiemannianLength

open scoped Matrix.Norms.Frobenius Topology

private lemma rotDist_le_scaled_norm_of_lt_delta {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {R Q : Matrix (Fin 3) (Fin 3) ℝ},
      R ∈ specialOrthogonalGroup (Fin 3) ℝ → Q ∈ specialOrthogonalGroup (Fin 3) ℝ →
      rotDist R Q < δ →
      rotDist R Q ≤ (1 + ε) * ((1 / Real.sqrt 2) * ‖R - Q‖) := by
  have hcont : Continuous (fun x : ℝ ↦ Real.sinc (x / 2)) :=
    Real.continuous_sinc.comp (continuous_id.div_const 2)
  have htend : Filter.Tendsto (fun x : ℝ ↦ Real.sinc (x / 2)) (𝓝 0) (𝓝 1) := by
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto
  have hlt1 : (1 / (1 + ε) : ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.eventually_nhds_iff.mp (htend.eventually (eventually_gt_nhds hlt1))
  refine ⟨δ, hδ_pos, fun {R Q} hR hQ hRQ ↦ ?_⟩
  rw [frobenius_norm_sub_eq_two_sqrt_two_mul_sin_rotDist hR hQ]
  have hcancel : (1 / Real.sqrt 2) * (2 * Real.sqrt 2 * Real.sin (rotDist R Q / 2)) =
      2 * Real.sin (rotDist R Q / 2) := by
    field_simp [Real.sqrt_ne_zero'.mpr two_pos]
  rw [hcancel]
  rcases eq_or_lt_of_le (rotDist_nonneg R Q) with h0 | hpos
  · rw [← h0]; simp
  · have hdist0 : dist (rotDist R Q) 0 < δ := by
      simpa [Real.dist_eq, abs_of_pos hpos] using hRQ
    have hsinc := hδ hdist0
    rw [Real.sinc_of_ne_zero (div_ne_zero hpos.ne' two_ne_zero)] at hsinc
    have h1 := (lt_div_iff₀ (div_pos hpos zero_lt_two)).mp hsinc
    have h2 : rotDist R Q / 2 ≤ (1 + ε) * Real.sin (rotDist R Q / 2) := by
      calc
        rotDist R Q / 2 = (1 + ε) * ((1 / (1 + ε)) * (rotDist R Q / 2)) := by
          field_simp [show 1 + ε ≠ 0 by linarith]
        _ ≤ (1 + ε) * Real.sin (rotDist R Q / 2) := mul_le_mul_of_nonneg_left h1.le (by linarith)
    linarith

private lemma norm_sub_le_integral_of_hasDerivWithinAt {γ γ' : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hγ' : ContinuousOn γ' (Set.Icc 0 1))
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt γ (γ' t) (Set.Icc 0 1) t)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ‖γ b - γ a‖ ≤ ∫ t in a..b, ‖γ' t‖ := by
  have hsub : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc ha hb
  have hpt : ∀ t ∈ Set.Ioo a b, HasDerivAt γ (γ' t) t := fun t ht ↦
    (hderiv t (hsub (Set.Ioo_subset_Icc_self ht))).hasDerivAt
      (mem_nhds_iff.mpr ⟨Set.Ioo a b, Set.Ioo_subset_Icc_self.trans hsub, isOpen_Ioo, ht⟩)
  have hderiv_ae : ∀ᵐ t, t ∈ Set.Ioo a b → ‖deriv γ t‖ ≤ ‖γ' t‖ :=
    Filter.Eventually.of_forall fun t ht ↦ by
      have hd : deriv γ t = γ' t := (hpt t ht).deriv
      rw [hd]
  exact norm_sub_le_integral_of_norm_deriv_le_of_le hab
    ((show ContinuousOn γ (Set.Icc 0 1) from fun t ht ↦ (hderiv t ht).continuousWithinAt).mono hsub)
    (fun t ht ↦ (hpt t ht).differentiableAt.differentiableWithinAt) hderiv_ae
    ((hγ'.norm.mono hsub).intervalIntegrable_of_Icc hab)

private lemma rotDist_endpoint_le_sum_subdiv {γ : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hSO : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ specialOrthogonalGroup (Fin 3) ℝ)
    {m : ℕ} (hm : 0 < m) :
    ∀ k ≤ m,
      rotDist (γ 0) (γ ((k : ℝ) / (m : ℝ))) ≤
        ∑ i ∈ Finset.range k,
          rotDist (γ ((i : ℝ) / (m : ℝ))) (γ (((i + 1 : ℕ) : ℝ) / (m : ℝ))) := by
  intro k hk
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_div, Finset.range_zero, Finset.sum_empty]
    exact (rotDist_self (hSO 0 ⟨le_rfl, zero_le_one⟩)).le
  | succ k ih =>
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hk_mem : (k : ℝ) / (m : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg k) hm_pos.le,
        (div_le_one hm_pos).mpr (by exact_mod_cast (Nat.le_of_succ_le hk))⟩
    have hk1_mem : ((k + 1 : ℕ) : ℝ) / (m : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg (k + 1)) hm_pos.le,
        (div_le_one hm_pos).mpr (by exact_mod_cast hk)⟩
    have htri := rotDist_triangle (hSO 0 ⟨le_rfl, zero_le_one⟩) (hSO _ hk_mem) (hSO _ hk1_mem)
    rw [Finset.sum_range_succ]
    exact htri.trans (add_le_add (ih (Nat.le_of_succ_le hk)) le_rfl)

/-- **Riemannian length lower bound on $\mathrm{SO}(3)$**: for any $C^1$ curve
$\gamma \colon [0, 1] \to \mathrm{SO}(3)$ with continuous derivative $\gamma'$, the geodesic
distance $d(\gamma(0), \gamma(1))$ is bounded above by the Riemannian curve length
$\int_0^1 \|\gamma'(t)\|_{\gamma(t)}\,dt$. -/
theorem rotDist_le_integral_so3MetricNorm {γ γ' : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hγ' : ContinuousOn γ' (Set.Icc 0 1))
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt γ (γ' t) (Set.Icc 0 1) t)
    (hSO : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ specialOrthogonalGroup (Fin 3) ℝ) :
    rotDist (γ 0) (γ 1) ≤ ∫ t in (0 : ℝ)..1, so3MetricNorm (γ' t) := by
  have hbound : ∀ ε > 0,
      rotDist (γ 0) (γ 1) ≤ (1 + ε) * ∫ t in (0 : ℝ)..1, so3MetricNorm (γ' t) := by
    intro ε hε
    obtain ⟨δ, _, hδ⟩ := rotDist_le_scaled_norm_of_lt_delta hε
    have huc := isCompact_Icc.uniformContinuousOn_of_continuous
      (fun t ht ↦ (hderiv t ht).continuousWithinAt)
    obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuousOn_iff.mp huc
      ((2 * Real.sqrt 2 / Real.pi) * δ) (by positivity)
    obtain ⟨m, hm_lt⟩ := exists_nat_one_div_lt hη_pos
    set N : ℕ := m + 1
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    let t : ℕ → ℝ := fun k ↦ (k : ℝ) / (N : ℝ)
    have ht0 : t 0 = 0 := by simp [t]
    have htN : t N = 1 := div_self hN_pos.ne'
    have ht_mem : ∀ k ≤ N, t k ∈ Set.Icc (0 : ℝ) 1 := fun k hk ↦
      ⟨div_nonneg (Nat.cast_nonneg k) hN_pos.le, (div_le_one hN_pos).mpr (by exact_mod_cast hk)⟩
    have ht_le : ∀ k : ℕ, t k ≤ t (k + 1) := fun k ↦ by dsimp [t]; gcongr; exact Nat.le_succ k
    have hstep_dist : ∀ k < N, rotDist (γ (t k)) (γ (t (k + 1))) < δ := fun k hk ↦ by
      have hdiff : t (k + 1) - t k = 1 / (N : ℝ) := by dsimp [t]; push_cast; ring
      have hdist_t : dist (t k) (t (k + 1)) < η := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (ht_le k)), neg_sub, hdiff]
        simpa [N] using hm_lt
      have hdist_γ := hη (t k) (ht_mem k hk.le) (t (k + 1)) (ht_mem (k + 1) hk) hdist_t
      rw [dist_eq_norm] at hdist_γ
      have hid : (Real.pi / (2 * Real.sqrt 2)) * ((2 * Real.sqrt 2 / Real.pi) * δ) = δ := by
        field_simp [Real.pi_ne_zero, Real.sqrt_ne_zero'.mpr two_pos]
      exact (rotDist_le_pi_div_two_sqrt_two_mul_norm
        (hSO _ (ht_mem k hk.le)) (hSO _ (ht_mem (k + 1) hk))).trans_lt
        ((mul_lt_mul_of_pos_left hdist_γ (by positivity)).trans_eq hid)
    have hstep_int : ∀ k < N,
        rotDist (γ (t k)) (γ (t (k + 1))) ≤
          (1 + ε) * ∫ s in t k..t (k + 1), so3MetricNorm (γ' s) := fun k hk ↦ by
      have hk_mem := ht_mem k hk.le
      have hk1_mem := ht_mem (k + 1) hk
      have h1 := hδ (hSO _ hk_mem) (hSO _ hk1_mem) (hstep_dist k hk)
      have h2 := norm_sub_le_integral_of_hasDerivWithinAt hγ' hderiv
        hk_mem.1 (ht_le k) hk1_mem.2
      rw [norm_sub_rev] at h1
      have h3 : (1 / Real.sqrt 2) * ‖γ (t (k + 1)) - γ (t k)‖ ≤
          ∫ s in t k..t (k + 1), so3MetricNorm (γ' s) :=
        (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq <|
          (intervalIntegral.integral_const_mul _ _).symm.trans <|
            intervalIntegral.integral_congr fun s _ ↦
              (so3MetricNorm_eq_inv_sqrt_two_mul_frobenius_norm (γ' s)).symm
      exact h1.trans (mul_le_mul_of_nonneg_left h3 (by linarith))
    have hsum_dist :
        rotDist (γ 0) (γ (t N)) ≤ ∑ k ∈ Finset.range N, rotDist (γ (t k)) (γ (t (k + 1))) :=
      rotDist_endpoint_le_sum_subdiv hSO (Nat.succ_pos m) N le_rfl
    rw [htN] at hsum_dist
    have hsum_int :
        ∑ k ∈ Finset.range N, ∫ s in t k..t (k + 1), so3MetricNorm (γ' s) =
          ∫ s in (0 : ℝ)..1, so3MetricNorm (γ' s) := by
      have h := intervalIntegral.sum_integral_adjacent_intervals (a := t) (n := N)
        (μ := MeasureTheory.volume) (f := fun s ↦ so3MetricNorm (γ' s)) fun k hk ↦ by
        have hsub := Set.Icc_subset_Icc (ht_mem k hk.le).1 (ht_mem (k + 1) hk).2
        exact (continuous_so3MetricNorm.comp_continuousOn (hγ'.mono hsub)).intervalIntegrable_of_Icc
          (ht_le k)
      simpa [ht0, htN] using h
    calc
      rotDist (γ 0) (γ 1)
          ≤ ∑ k ∈ Finset.range N, rotDist (γ (t k)) (γ (t (k + 1))) := hsum_dist
      _ ≤ ∑ k ∈ Finset.range N, (1 + ε) * ∫ s in t k..t (k + 1), so3MetricNorm (γ' s) :=
          Finset.sum_le_sum fun k hk ↦ hstep_int k (Finset.mem_range.mp hk)
      _ = (1 + ε) * ∫ s in (0 : ℝ)..1, so3MetricNorm (γ' s) := by rw [← Finset.mul_sum, hsum_int]
  set L := ∫ t in (0 : ℝ)..1, so3MetricNorm (γ' t)
  have hL_nn : 0 ≤ L :=
    intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ so3MetricNorm_nonneg (γ' t)
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  rcases eq_or_lt_of_le hL_nn with hL0 | hL_pos
  · have h1 := hbound 1 zero_lt_one; rw [← hL0, mul_zero] at h1; linarith
  · have h1 := hbound (δ / L) (div_pos hδ hL_pos)
    have hEq : (1 + δ / L) * L = L + δ := by field_simp [hL_pos.ne']
    linarith

/-- Derivative of the curve `t ↦ R * NormedSpace.exp (t • TauCeti.crossProductMatrix ℝ u)`. -/
theorem hasDerivAt_mul_exp_smul_crossProductMatrix (R : Matrix (Fin 3) (Fin 3) ℝ)
    (u : Fin 3 → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ R * NormedSpace.exp (s • TauCeti.crossProductMatrix ℝ u))
      (R * (NormedSpace.exp (t • TauCeti.crossProductMatrix ℝ u) *
        TauCeti.crossProductMatrix ℝ u)) t := by
  refine ((hasDerivAt_const t R).fun_mul
    (hasDerivAt_exp_smul_const (TauCeti.crossProductMatrix ℝ u) t)).congr_deriv ?_
  simp only [zero_mul, zero_add]; rfl

/-- Pointwise speed along a left-translated one-parameter subgroup `t ↦ R * exp(t û)` for
`R ∈ O(3)`. -/
theorem so3MetricNorm_deriv_mul_exp_smul_crossProductMatrix {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ orthogonalGroup (Fin 3) ℝ) (u : Fin 3 → ℝ) (t : ℝ) :
    so3MetricNorm
        (deriv (fun s : ℝ ↦ R * NormedSpace.exp (s • TauCeti.crossProductMatrix ℝ u)) t) =
      √(u ⬝ᵥ u) := by
  have hd :
      deriv (fun s : ℝ ↦ R * NormedSpace.exp (s • TauCeti.crossProductMatrix ℝ u)) t =
        R * (NormedSpace.exp (t • TauCeti.crossProductMatrix ℝ u) *
          TauCeti.crossProductMatrix ℝ u) :=
    (hasDerivAt_mul_exp_smul_crossProductMatrix R u t).deriv
  rw [hd, ← Matrix.mul_assoc]
  exact so3MetricNorm_mul_crossProductMatrix
    (Submonoid.mul_mem _ hR (exp_smul_crossProductMatrix_mem_specialOrthogonalGroup t u).1)
    u

/-- **Geodesic length minimizer on $\mathrm{SO}(3)$**: for `R ∈ SO(3)`, `u` with
`u ⬝ᵥ u ≤ π ^ 2`, and `Q = R * exp(û)`, the geodesic curve
`γ(t) = R * exp(t û)` attains Riemannian length `rotDist R Q`. -/
theorem so3MetricNorm_deriv_geodesic {R Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ specialOrthogonalGroup (Fin 3) ℝ) {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u ≤ Real.pi ^ 2)
    (hQ : R * NormedSpace.exp (TauCeti.crossProductMatrix ℝ u) = Q) :
    ∫ t in (0 : ℝ)..1,
      so3MetricNorm
        (deriv (fun s : ℝ ↦ R * NormedSpace.exp (s • TauCeti.crossProductMatrix ℝ u)) t) =
      rotDist R Q := by
  have hcongr : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      so3MetricNorm
          (deriv (fun s : ℝ ↦ R * NormedSpace.exp (s • TauCeti.crossProductMatrix ℝ u)) t) =
        √(u ⬝ᵥ u) := fun t _ ↦ so3MetricNorm_deriv_mul_exp_smul_crossProductMatrix hR.1 u t
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, sub_zero, one_smul,
    ← hQ, ← rotDist_one_exp_crossProductMatrix hu, ← rotDist_mul_left hR.1 1,
    Matrix.mul_one]

/-- Existence of a minimizing smooth geodesic in $\mathrm{SO}(3)$ between any two rotations
`R, Q ∈ SO(3)`, attaining `∫ t in (0 : ℝ)..1, so3MetricNorm (deriv γ t) = rotDist R Q`. -/
theorem exists_geodesic_eq_rotDist {R Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ specialOrthogonalGroup (Fin 3) ℝ) (hQ : Q ∈ specialOrthogonalGroup (Fin 3) ℝ) :
    ∃ γ : ℝ → Matrix (Fin 3) (Fin 3) ℝ,
      γ 0 = R ∧ γ 1 = Q ∧ (∀ t : ℝ, γ t ∈ specialOrthogonalGroup (Fin 3) ℝ) ∧
      (∀ t : ℝ, HasDerivAt γ (deriv γ t) t) ∧ Continuous (deriv γ) ∧
      (∫ t in (0 : ℝ)..1, so3MetricNorm (deriv γ t)) = rotDist R Q := by
  obtain ⟨u, hu, hexp⟩ :=
    exists_crossProductMatrix_le_pi_exp_eq_of_mem_specialOrthogonalGroup
      (Submonoid.mul_mem _ (mem_specialOrthogonalGroup_transpose hR) hQ)
  have hRQ : R * NormedSpace.exp (TauCeti.crossProductMatrix ℝ u) = Q := by
    rw [hexp, ← Matrix.mul_assoc, (mem_orthogonalGroup_iff (Fin 3) ℝ).mp hR.1, Matrix.one_mul]
  refine ⟨fun t ↦ R * NormedSpace.exp (t • TauCeti.crossProductMatrix ℝ u),
    by simp, by simpa using hRQ, fun t ↦ Submonoid.mul_mem _ hR
      (exp_smul_crossProductMatrix_mem_specialOrthogonalGroup t u), fun t ↦ ?_, ?_,
    so3MetricNorm_deriv_geodesic hR hu hRQ⟩
  · have hd :
        deriv (fun s : ℝ ↦ R * NormedSpace.exp (s • TauCeti.crossProductMatrix ℝ u)) t =
          R * (NormedSpace.exp (t • TauCeti.crossProductMatrix ℝ u) *
            TauCeti.crossProductMatrix ℝ u) :=
      (hasDerivAt_mul_exp_smul_crossProductMatrix R u t).deriv
    rw [hd]; exact hasDerivAt_mul_exp_smul_crossProductMatrix R u t
  · have hfun :
        deriv (fun t : ℝ ↦ R * NormedSpace.exp (t • TauCeti.crossProductMatrix ℝ u)) =
          fun t : ℝ ↦ R * (NormedSpace.exp (t • TauCeti.crossProductMatrix ℝ u) *
            TauCeti.crossProductMatrix ℝ u) :=
      funext fun t ↦ (hasDerivAt_mul_exp_smul_crossProductMatrix R u t).deriv
    rw [hfun]
    exact continuous_const.mul
      ((NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)).mul continuous_const)

end RiemannianLength

/-! ### 4. Positive and negative witnesses -/

section Witnesses

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Positive cut-locus witness: the half-turn `Matrix.diagonal ![-1, -1, 1]` has geodesic distance
`π` from `1`. -/
theorem rotDist_one_diag_neg_witness :
    rotDist (1 : Matrix (Fin 3) (Fin 3) ℝ) (Matrix.diagonal ![-1, -1, 1]) = Real.pi := by
  rw [rotDist_def, Matrix.transpose_one, Matrix.one_mul, Matrix.trace_diagonal,
    Fin.sum_univ_three]
  norm_num

/-- Positive quarter-turn witness: `exp ((π / 2) • so3Basis ℝ 2)` has geodesic distance `π / 2`
from `1`. -/
theorem rotDist_one_quarterTurn_witness :
    rotDist (1 : Matrix (Fin 3) (Fin 3) ℝ)
      (NormedSpace.exp ((Real.pi / 2) • so3Basis ℝ (2 : Fin 3))) = Real.pi / 2 := by
  have hv : (Pi.single (2 : Fin 3) (1 : ℝ)) ⬝ᵥ Pi.single 2 1 = 1 := by simp
  have hdot : ((Real.pi / 2) • Pi.single (2 : Fin 3) (1 : ℝ)) ⬝ᵥ
      ((Real.pi / 2) • Pi.single (2 : Fin 3) (1 : ℝ)) = (Real.pi / 2) ^ 2 := by
    rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, hv, mul_one, ← sq]
  have hle : ((Real.pi / 2) • Pi.single (2 : Fin 3) (1 : ℝ)) ⬝ᵥ
      ((Real.pi / 2) • Pi.single (2 : Fin 3) (1 : ℝ)) ≤ Real.pi ^ 2 := by
    rw [hdot]; nlinarith [Real.pi_pos]
  rw [so3Basis_def, ← map_smul, rotDist_one_exp_crossProductMatrix hle, hdot,
    Real.sqrt_sq (by positivity)]

/-- Negative sharpness witness: outside $\mathrm{O}(3)/\mathrm{SO}(3)$, `rotDist 0 0 ≠ 0`. -/
theorem not_rotDist_self_zero_outside_so3_witness :
    rotDist (0 : Matrix (Fin 3) (Fin 3) ℝ) 0 ≠ 0 := by
  rw [rotDist_def]
  simp only [Matrix.transpose_zero, Matrix.zero_mul, Matrix.trace_zero, zero_sub]
  exact ne_of_gt (Real.arccos_pos.mpr (by norm_num))

/-- Positive Riemannian-norm witness: the canonical basis elements `so3Basis ℝ 0` and
`so3Basis ℝ 1` are orthonormal for `Matrix.so3MetricInner`. -/
theorem so3MetricNorm_so3Basis_witness :
    so3MetricNorm (so3Basis ℝ (0 : Fin 3)) = 1 ∧
      so3MetricInner (so3Basis ℝ (0 : Fin 3)) (so3Basis ℝ (1 : Fin 3)) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [so3Basis_def, so3MetricNorm_crossProductMatrix]; simp
  · rw [so3Basis_def, so3Basis_def, so3MetricInner_crossProductMatrix]; simp

/-- Negative tangent-space witness: the identity matrix `1` does not lie in
`Matrix.so3TangentSubmodule 1`. -/
theorem not_mem_so3TangentSubmodule_one_witness :
    (1 : Matrix (Fin 3) (Fin 3) ℝ) ∉ so3TangentSubmodule 1 := by
  rw [so3TangentSubmodule_one, LieSubalgebra.mem_toSubmodule, LieAlgebra.Orthogonal.mem_so,
    Matrix.transpose_one]
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp at h00; norm_num at h00

end Witnesses

end Matrix
