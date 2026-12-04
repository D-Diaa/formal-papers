/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.Biharmonic
public import PaperLib.Analysis.PDE.IncompressibleFluid
public import Mathlib.LinearAlgebra.CrossProduct
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# 3D Euclidean Cross Products, Spatial Curl, and Convective Curl Commutator Identities

This module develops three-dimensional Euclidean vector calculus identities on
`EuclideanSpace ℝ (Fin 3)` directly over `PaperLib.Analysis.PDE.partialDeriv`,
`PaperLib.Analysis.PDE.spatialGrad`, `PaperLib.Analysis.PDE.spatialDiv`,
`PaperLib.Analysis.PDE.gradMatrix` (from `Biharmonic`), `TauCeti.PDE.directionalConvection`
(from `IncompressibleFluid`), Mathlib's `Matrix.crossProduct`, and the canonical
`Matrix.Norms.Frobenius` norm from `TauCeti.Analysis.Matrix.Frobenius`:

1. **Euclidean cross product & matrix row cross product**: `TauCeti.PDE.crossVec3` on
   `EuclideanSpace ℝ (Fin 3)` with Lagrange's identity
   `‖u × v‖² + ⟪u, v⟫² = ‖u‖² ‖v‖²`, `TauCeti.PDE.matrixRowCross` for $3 \times 3$ matrices
   with column cross-product decomposition, and the Cauchy–Schwarz Frobenius norm bound
   `‖matrixRowCross A B‖ ≤ ‖A‖ * ‖B‖` under `open scoped Matrix.Norms.Frobenius`.
2. **Spatial curl & convective commutator identity**: `TauCeti.PDE.spatialCurl` on
   `EuclideanSpace ℝ (Fin 3)`, product rule `spatialCurl_smul`, coordinate expansion
   `directionalConvection_apply_coord`, the pointwise convective curl identity
   `spatialCurl_directionalConvection`:
   $$\mathrm{curl}((\beta \cdot \nabla) v) = (\beta \cdot \nabla)(\mathrm{curl}\,v)
     + (\nabla \beta)^{\mathsf{T}} \times \nabla v,$$
   its global `ContDiff` corollary, and the pointwise Frobenius–divergence–curl identity
   `frobenius_norm_sq_gradMatrix_eq_div_sq_add_curl_sq_add`.
3. **Nontrivial witnesses**: concrete Euclidean cross-product, rigid-rotation curl, and
   nonzero convective curl commutator witnesses on `EuclideanSpace ℝ (Fin 3)`.

## Main declarations

* `TauCeti.PDE.crossVec3`, `TauCeti.PDE.norm_crossVec3_sq_add_inner_sq`,
  `TauCeti.PDE.norm_crossVec3_le`.
* `TauCeti.PDE.matrixRowCross`, `TauCeti.PDE.matrixRowCross_eq_sum_col_crossVec3`,
  `TauCeti.PDE.frobenius_norm_sq_eq_sum_sq`, `TauCeti.PDE.norm_matrixRowCross_sq_le`,
  `TauCeti.PDE.norm_matrixRowCross_le`.
* `TauCeti.PDE.spatialCurl`, `TauCeti.PDE.spatialCurl_smul`,
  `TauCeti.PDE.directionalConvection_apply_coord`,
  `TauCeti.PDE.spatialCurl_directionalConvection`,
  `TauCeti.PDE.spatialCurl_directionalConvection_of_contDiff`,
  `TauCeti.PDE.frobenius_norm_sq_gradMatrix_eq_div_sq_add_curl_sq_add`.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open PaperLib.Analysis.PDE
open scoped ContDiff InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

/-! ### Section 1: 3D Euclidean Cross Product -/

section CrossVec3

/-- The 3D Euclidean cross product `u × v` on `EuclideanSpace ℝ (Fin 3)`, built directly over
Mathlib's `Matrix.crossProduct`. -/
def crossVec3 (u v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v)

theorem crossVec3_def (u v : EuclideanSpace ℝ (Fin 3)) :
    crossVec3 u v = WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v) := rfl

@[simp, grind =]
theorem crossVec3_apply_zero (u v : EuclideanSpace ℝ (Fin 3)) :
    crossVec3 u v 0 = u 1 * v 2 - u 2 * v 1 := rfl

@[simp, grind =]
theorem crossVec3_apply_one (u v : EuclideanSpace ℝ (Fin 3)) :
    crossVec3 u v 1 = u 2 * v 0 - u 0 * v 2 := rfl

@[simp, grind =]
theorem crossVec3_apply_two (u v : EuclideanSpace ℝ (Fin 3)) :
    crossVec3 u v 2 = u 0 * v 1 - u 1 * v 0 := rfl

private theorem euclidean3_ext {u v : EuclideanSpace ℝ (Fin 3)}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i; fin_cases i <;> assumption

/-- Skew-symmetry of the 3D Euclidean cross product. -/
theorem crossVec3_comm (u v : EuclideanSpace ℝ (Fin 3)) : crossVec3 u v = -crossVec3 v u := by
  apply euclidean3_ext <;> simp <;> ring

@[simp]
theorem crossVec3_self (u : EuclideanSpace ℝ (Fin 3)) : crossVec3 u u = 0 := by
  apply euclidean3_ext <;> simp <;> ring

@[simp]
theorem crossVec3_zero_left (v : EuclideanSpace ℝ (Fin 3)) : crossVec3 0 v = 0 := by
  apply euclidean3_ext <;> simp

@[simp]
theorem crossVec3_zero_right (u : EuclideanSpace ℝ (Fin 3)) : crossVec3 u 0 = 0 := by
  apply euclidean3_ext <;> simp

theorem crossVec3_add_left (u₁ u₂ v : EuclideanSpace ℝ (Fin 3)) :
    crossVec3 (u₁ + u₂) v = crossVec3 u₁ v + crossVec3 u₂ v := by
  apply euclidean3_ext <;> simp <;> ring

theorem crossVec3_add_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    crossVec3 u (v₁ + v₂) = crossVec3 u v₁ + crossVec3 u v₂ := by
  apply euclidean3_ext <;> simp <;> ring

theorem crossVec3_sub_left (u₁ u₂ v : EuclideanSpace ℝ (Fin 3)) :
    crossVec3 (u₁ - u₂) v = crossVec3 u₁ v - crossVec3 u₂ v := by
  apply euclidean3_ext <;> simp <;> ring

theorem crossVec3_sub_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    crossVec3 u (v₁ - v₂) = crossVec3 u v₁ - crossVec3 u v₂ := by
  apply euclidean3_ext <;> simp <;> ring

theorem crossVec3_neg_left (u v : EuclideanSpace ℝ (Fin 3)) :
    crossVec3 (-u) v = -crossVec3 u v := by apply euclidean3_ext <;> simp <;> ring

theorem crossVec3_neg_right (u v : EuclideanSpace ℝ (Fin 3)) :
    crossVec3 u (-v) = -crossVec3 u v := by apply euclidean3_ext <;> simp <;> ring

theorem crossVec3_smul_left (c : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    crossVec3 (c • u) v = c • crossVec3 u v := by apply euclidean3_ext <;> simp <;> ring

theorem crossVec3_smul_right (c : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    crossVec3 u (c • v) = c • crossVec3 u v := by apply euclidean3_ext <;> simp <;> ring

/-- The cross product `u × v` is orthogonal to `u`. -/
@[simp]
theorem inner_left_crossVec3 (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, crossVec3 u v⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, crossVec3_apply_zero, crossVec3_apply_one,
    crossVec3_apply_two]
  ring

/-- The cross product `u × v` is orthogonal to `v`. -/
@[simp]
theorem inner_right_crossVec3 (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪v, crossVec3 u v⟫_ℝ = 0 := by
  rw [crossVec3_comm, inner_neg_right, inner_left_crossVec3, neg_zero]

/-- **Binet–Cauchy identity** for the 3D Euclidean cross product. -/
theorem inner_crossVec3_crossVec3 (u v w z : EuclideanSpace ℝ (Fin 3)) :
    ⟪crossVec3 u v, crossVec3 w z⟫_ℝ = ⟪u, w⟫_ℝ * ⟪v, z⟫_ℝ - ⟪u, z⟫_ℝ * ⟪v, w⟫_ℝ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
    crossVec3_apply_zero, crossVec3_apply_one, crossVec3_apply_two]
  ring

/-- **Lagrange's identity**: `‖u × v‖² + ⟪u, v⟫² = ‖u‖² * ‖v‖²`. -/
theorem norm_crossVec3_sq_add_inner_sq (u v : EuclideanSpace ℝ (Fin 3)) :
    ‖crossVec3 u v‖ ^ 2 + ⟪u, v⟫_ℝ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  have h := inner_crossVec3_crossVec3 u v u v
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_comm u v] at h
  linarith [sq ⟪u, v⟫_ℝ]

/-- Norm bound `‖u × v‖ ≤ ‖u‖ * ‖v‖` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem norm_crossVec3_le (u v : EuclideanSpace ℝ (Fin 3)) :
    ‖crossVec3 u v‖ ≤ ‖u‖ * ‖v‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg u) (norm_nonneg v))
  rw [mul_pow]
  linarith [norm_crossVec3_sq_add_inner_sq u v, sq_nonneg ⟪u, v⟫_ℝ]

end CrossVec3

/-! ### Section 2: Matrix Row Cross Product and Frobenius Norm -/

section MatrixRowCross

/-- Row-wise cross product `A × B ∈ ℝ³` of two `3 × 3` matrices with rows `A_i, B_i`:
`C_0 = A_1 · B_2 - A_2 · B_1`, `C_1 = -(A_0 · B_2 - A_2 · B_0)`, `C_2 = A_0 · B_1 - A_1 · B_0`. -/
def matrixRowCross (A B : Matrix (Fin 3) (Fin 3) ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![
    A 1 ⬝ᵥ B 2 - A 2 ⬝ᵥ B 1,
    -(A 0 ⬝ᵥ B 2 - A 2 ⬝ᵥ B 0),
    A 0 ⬝ᵥ B 1 - A 1 ⬝ᵥ B 0]

theorem matrixRowCross_def (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    matrixRowCross A B = WithLp.toLp 2 ![
      A 1 ⬝ᵥ B 2 - A 2 ⬝ᵥ B 1,
      -(A 0 ⬝ᵥ B 2 - A 2 ⬝ᵥ B 0),
      A 0 ⬝ᵥ B 1 - A 1 ⬝ᵥ B 0] := rfl

@[simp, grind =]
theorem matrixRowCross_apply_zero (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    matrixRowCross A B 0 = A 1 ⬝ᵥ B 2 - A 2 ⬝ᵥ B 1 := rfl

@[simp, grind =]
theorem matrixRowCross_apply_one (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    matrixRowCross A B 1 = -(A 0 ⬝ᵥ B 2 - A 2 ⬝ᵥ B 0) := rfl

@[simp, grind =]
theorem matrixRowCross_apply_two (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    matrixRowCross A B 2 = A 0 ⬝ᵥ B 1 - A 1 ⬝ᵥ B 0 := rfl

/-- Skew-symmetry of the matrix row cross product. -/
theorem matrixRowCross_comm (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    matrixRowCross A B = -matrixRowCross B A := by
  apply euclidean3_ext <;>
    simp only [PiLp.neg_apply, matrixRowCross_apply_zero, matrixRowCross_apply_one,
      matrixRowCross_apply_two, dotProduct_comm] <;> ring

@[simp]
theorem matrixRowCross_self (A : Matrix (Fin 3) (Fin 3) ℝ) :
    matrixRowCross A A = 0 := by
  apply euclidean3_ext <;>
    simp only [PiLp.zero_apply, matrixRowCross_apply_zero, matrixRowCross_apply_one,
      matrixRowCross_apply_two, dotProduct, Fin.sum_univ_three] <;> ring

@[simp]
theorem matrixRowCross_zero_left (B : Matrix (Fin 3) (Fin 3) ℝ) :
    matrixRowCross 0 B = 0 := by
  apply euclidean3_ext <;> simp [dotProduct]

@[simp]
theorem matrixRowCross_zero_right (A : Matrix (Fin 3) (Fin 3) ℝ) :
    matrixRowCross A 0 = 0 := by
  apply euclidean3_ext <;> simp [dotProduct]

theorem matrixRowCross_add_left (A₁ A₂ B : Matrix (Fin 3) (Fin 3) ℝ) :
    matrixRowCross (A₁ + A₂) B = matrixRowCross A₁ B + matrixRowCross A₂ B := by
  apply euclidean3_ext <;>
    simp only [PiLp.add_apply, Matrix.add_apply, matrixRowCross_apply_zero,
      matrixRowCross_apply_one, matrixRowCross_apply_two, dotProduct, Fin.sum_univ_three] <;> ring

theorem matrixRowCross_add_right (A B₁ B₂ : Matrix (Fin 3) (Fin 3) ℝ) :
    matrixRowCross A (B₁ + B₂) = matrixRowCross A B₁ + matrixRowCross A B₂ := by
  apply euclidean3_ext <;>
    simp only [PiLp.add_apply, Matrix.add_apply, matrixRowCross_apply_zero,
      matrixRowCross_apply_one, matrixRowCross_apply_two, dotProduct, Fin.sum_univ_three] <;> ring

theorem matrixRowCross_sub_left (A₁ A₂ B : Matrix (Fin 3) (Fin 3) ℝ) :
    matrixRowCross (A₁ - A₂) B = matrixRowCross A₁ B - matrixRowCross A₂ B := by
  apply euclidean3_ext <;>
    simp only [PiLp.sub_apply, Matrix.sub_apply, matrixRowCross_apply_zero,
      matrixRowCross_apply_one, matrixRowCross_apply_two, dotProduct, Fin.sum_univ_three] <;> ring

theorem matrixRowCross_sub_right (A B₁ B₂ : Matrix (Fin 3) (Fin 3) ℝ) :
    matrixRowCross A (B₁ - B₂) = matrixRowCross A B₁ - matrixRowCross A B₂ := by
  apply euclidean3_ext <;>
    simp only [PiLp.sub_apply, Matrix.sub_apply, matrixRowCross_apply_zero,
      matrixRowCross_apply_one, matrixRowCross_apply_two, dotProduct, Fin.sum_univ_three] <;> ring

theorem matrixRowCross_neg_left (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    matrixRowCross (-A) B = -matrixRowCross A B := by
  apply euclidean3_ext <;>
    simp only [PiLp.neg_apply, Matrix.neg_apply, matrixRowCross_apply_zero,
      matrixRowCross_apply_one, matrixRowCross_apply_two, dotProduct, Fin.sum_univ_three] <;> ring

theorem matrixRowCross_neg_right (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    matrixRowCross A (-B) = -matrixRowCross A B := by
  apply euclidean3_ext <;>
    simp only [PiLp.neg_apply, Matrix.neg_apply, matrixRowCross_apply_zero,
      matrixRowCross_apply_one, matrixRowCross_apply_two, dotProduct, Fin.sum_univ_three] <;> ring

theorem matrixRowCross_smul_left (c : ℝ) (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    matrixRowCross (c • A) B = c • matrixRowCross A B := by
  apply euclidean3_ext <;>
    simp only [PiLp.smul_apply, Matrix.smul_apply, smul_eq_mul, matrixRowCross_apply_zero,
      matrixRowCross_apply_one, matrixRowCross_apply_two, dotProduct, Fin.sum_univ_three] <;> ring

theorem matrixRowCross_smul_right (c : ℝ) (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    matrixRowCross A (c • B) = c • matrixRowCross A B := by
  apply euclidean3_ext <;>
    simp only [PiLp.smul_apply, Matrix.smul_apply, smul_eq_mul, matrixRowCross_apply_zero,
      matrixRowCross_apply_one, matrixRowCross_apply_two, dotProduct, Fin.sum_univ_three] <;> ring

/-- Column cross-product decomposition: `matrixRowCross A B` equals the sum of the 3D cross
products of the corresponding columns of `A` and `B`. -/
theorem matrixRowCross_eq_sum_col_crossVec3 (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    matrixRowCross A B =
      ∑ j : Fin 3, crossVec3 (WithLp.toLp 2 fun i ↦ A i j) (WithLp.toLp 2 fun i ↦ B i j) := by
  apply euclidean3_ext <;>
    simp only [matrixRowCross_apply_zero, matrixRowCross_apply_one, matrixRowCross_apply_two,
      dotProduct, Fin.sum_univ_three, PiLp.add_apply, crossVec3_apply_zero,
      crossVec3_apply_one, crossVec3_apply_two] <;> ring

/-- Squared Frobenius norm of a real matrix as the double sum of squared entries. -/
theorem frobenius_norm_sq_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, (A i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [sq]

theorem frobenius_norm_sq_eq_sum_col_norm_sq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ j : n, ‖(WithLp.toLp 2 fun i : m ↦ A i j)‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

/-- Cauchy–Schwarz / Lagrange squared-norm bound for `matrixRowCross`:
`‖A × B‖² ≤ ‖A‖² * ‖B‖²` under `Matrix.Norms.Frobenius`. -/
theorem norm_matrixRowCross_sq_le (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    ‖matrixRowCross A B‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  let aCol : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun j ↦ WithLp.toLp 2 fun i ↦ A i j
  let bCol : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun j ↦ WithLp.toLp 2 fun i ↦ B i j
  have htri : ‖matrixRowCross A B‖ ≤ ∑ j : Fin 3, ‖aCol j‖ * ‖bCol j‖ := by
    rw [matrixRowCross_eq_sum_col_crossVec3]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ norm_crossVec3_le (aCol j) (bCol j))
  have hcs : (∑ j : Fin 3, ‖aCol j‖ * ‖bCol j‖) ^ 2 ≤
      (∑ j : Fin 3, ‖aCol j‖ ^ 2) * (∑ j : Fin 3, ‖bCol j‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖aCol j‖) (fun j ↦ ‖bCol j‖)
  calc ‖matrixRowCross A B‖ ^ 2
      ≤ (∑ j : Fin 3, ‖aCol j‖ * ‖bCol j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    _ ≤ (∑ j : Fin 3, ‖aCol j‖ ^ 2) * (∑ j : Fin 3, ‖bCol j‖ ^ 2) := hcs
    _ = ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
        rw [frobenius_norm_sq_eq_sum_col_norm_sq A, frobenius_norm_sq_eq_sum_col_norm_sq B]

/-- Frobenius norm bound for `matrixRowCross`: `‖A × B‖ ≤ ‖A‖ * ‖B‖` under
`Matrix.Norms.Frobenius`. -/
theorem norm_matrixRowCross_le (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    ‖matrixRowCross A B‖ ≤ ‖A‖ * ‖B‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg A) (norm_nonneg B))
  rw [mul_pow]
  exact norm_matrixRowCross_sq_le A B

end MatrixRowCross

/-! ### Section 3: 3D Spatial Curl and the Convective Curl Commutator Identity -/

section SpatialCurl

/-- Three-dimensional spatial curl of a vector field on `EuclideanSpace ℝ (Fin 3)`, built directly
over `PaperLib.Analysis.PDE.partialDeriv`:
`(curl u)_0 = ∂_1 u_2 - ∂_2 u_1`, `(curl u)_1 = ∂_2 u_0 - ∂_0 u_2`,
`(curl u)_2 = ∂_0 u_1 - ∂_1 u_0`. -/
def spatialCurl (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![
    partialDeriv 1 (fun y ↦ u y 2) x - partialDeriv 2 (fun y ↦ u y 1) x,
    partialDeriv 2 (fun y ↦ u y 0) x - partialDeriv 0 (fun y ↦ u y 2) x,
    partialDeriv 0 (fun y ↦ u y 1) x - partialDeriv 1 (fun y ↦ u y 0) x]

theorem spatialCurl_def (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    spatialCurl u x = WithLp.toLp 2 ![
      partialDeriv 1 (fun y ↦ u y 2) x - partialDeriv 2 (fun y ↦ u y 1) x,
      partialDeriv 2 (fun y ↦ u y 0) x - partialDeriv 0 (fun y ↦ u y 2) x,
      partialDeriv 0 (fun y ↦ u y 1) x - partialDeriv 1 (fun y ↦ u y 0) x] := rfl

@[simp, grind =]
theorem spatialCurl_apply_zero (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    spatialCurl u x 0 = partialDeriv 1 (fun y ↦ u y 2) x - partialDeriv 2 (fun y ↦ u y 1) x :=
  rfl

@[simp, grind =]
theorem spatialCurl_apply_one (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    spatialCurl u x 1 = partialDeriv 2 (fun y ↦ u y 0) x - partialDeriv 0 (fun y ↦ u y 2) x :=
  rfl

@[simp, grind =]
theorem spatialCurl_apply_two (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    spatialCurl u x 2 = partialDeriv 0 (fun y ↦ u y 1) x - partialDeriv 1 (fun y ↦ u y 0) x :=
  rfl

@[simp]
theorem spatialCurl_zero (x : EuclideanSpace ℝ (Fin 3)) :
    spatialCurl (0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) x = 0 := by
  apply euclidean3_ext <;> simp

@[simp]
theorem spatialCurl_const (c x : EuclideanSpace ℝ (Fin 3)) :
    spatialCurl (fun _ ↦ c) x = 0 := by
  apply euclidean3_ext <;> simp

private theorem differentiableAt_coord {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ u x) (i : Fin d) :
    DifferentiableAt ℝ (fun y ↦ u y i) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hu

theorem spatialCurl_add {u v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    spatialCurl (fun y ↦ u y + v y) x = spatialCurl u x + spatialCurl v x := by
  apply euclidean3_ext <;>
    simp only [spatialCurl_apply_zero, spatialCurl_apply_one, spatialCurl_apply_two,
      PiLp.add_apply, partialDeriv_add _ (differentiableAt_coord hu _)
        (differentiableAt_coord hv _)] <;> ring

theorem spatialCurl_sub {u v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    spatialCurl (fun y ↦ u y - v y) x = spatialCurl u x - spatialCurl v x := by
  apply euclidean3_ext <;>
    simp only [spatialCurl_apply_zero, spatialCurl_apply_one, spatialCurl_apply_two,
      PiLp.sub_apply, partialDeriv_sub _ (differentiableAt_coord hu _)
        (differentiableAt_coord hv _)] <;> ring

theorem spatialCurl_neg (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    spatialCurl (fun y ↦ -u y) x = -spatialCurl u x := by
  apply euclidean3_ext <;>
    simp only [spatialCurl_apply_zero, spatialCurl_apply_one, spatialCurl_apply_two,
      PiLp.neg_apply, partialDeriv_neg] <;> ring

/-- Product rule for the 3D spatial curl: `curl (g • v) = ∇ g × v + g • curl v`. -/
theorem spatialCurl_smul {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin 3)}
    (hg : DifferentiableAt ℝ g x) (hv : DifferentiableAt ℝ v x) :
    spatialCurl (fun y ↦ g y • v y) x =
      crossVec3 (spatialGrad g x) (v x) + g x • spatialCurl v x := by
  apply euclidean3_ext <;>
    simp only [spatialCurl_apply_zero, spatialCurl_apply_one, spatialCurl_apply_two,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, crossVec3_apply_zero, crossVec3_apply_one,
      crossVec3_apply_two, spatialGrad_apply,
      partialDeriv_fun_mul _ hg (differentiableAt_coord hv _)] <;> ring

theorem spatialCurl_const_smul {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (c : ℝ) (hu : DifferentiableAt ℝ u x) :
    spatialCurl (fun y ↦ c • u y) x = c • spatialCurl u x := by
  rw [spatialCurl_smul (differentiableAt_const c) hu]
  have hgrad : spatialGrad (fun _ ↦ c) x = 0 := by ext i; simp [spatialGrad_apply]
  rw [hgrad, crossVec3_zero_left, zero_add]

/-- Coordinate expansion of directional convection on `EuclideanSpace ℝ (Fin d)`:
`(β · ∇) v (x)_i = ∑ j, β_j(x) * ∂_j v_i(x)`. -/
theorem directionalConvection_apply_coord {d : ℕ}
    {β v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hv : DifferentiableAt ℝ v x) (i : Fin d) :
    directionalConvection β v x i =
      ∑ j : Fin d, β x j * partialDeriv j (fun y ↦ v y i) x := by
  have hβ : β x = ∑ j : Fin d, β x j • EuclideanSpace.single j (1 : ℝ) := by
    ext k; simp [Pi.single_apply]
  conv_lhs => rw [directionalConvection_apply, hβ]
  rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, PiLp.smul_apply, smul_eq_mul, ← partialDeriv_apply, ← partialDeriv_proj j i hv]

private theorem contDiffAt_coord {d : ℕ} {n : WithTop ℕ∞}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffAt ℝ n u x) (i : Fin d) :
    ContDiffAt ℝ n (fun y ↦ u y i) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp x hu

private theorem partialDeriv_directionalConvection_coord
    {β v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hβ : DifferentiableAt ℝ β x)
    (hv : ContDiffAt ℝ 2 v x) (k i : Fin 3) :
    partialDeriv k (fun y ↦ directionalConvection β v y i) x =
      ∑ j : Fin 3, (partialDeriv k (fun y ↦ β y j) x * partialDeriv j (fun y ↦ v y i) x +
        β x j * partialDeriv j (partialDeriv k (fun y ↦ v y i)) x) := by
  have hne : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ v y := by
    filter_upwards [hv.eventually (by norm_num)] with y hy
    exact hy.differentiableAt (by norm_num)
  have heq : (fun y ↦ directionalConvection β v y i) =ᶠ[𝓝 x]
      fun y ↦ ∑ j : Fin 3, β y j * partialDeriv j (fun z ↦ v z i) y := by
    filter_upwards [hne] with y hy
    exact directionalConvection_apply_coord hy i
  have hvi : ContDiffAt ℝ 2 (fun z ↦ v z i) x := contDiffAt_coord hv i
  have hdv : ∀ j : Fin 3, DifferentiableAt ℝ (partialDeriv j (fun z ↦ v z i)) x := fun j ↦
    (ContDiffAt.partialDeriv hvi (m := 1) (by norm_num) j).differentiableAt (by norm_num)
  rw [partialDeriv_congr_nhds k heq,
    partialDeriv_sum (f := fun j y ↦ β y j * partialDeriv j (fun z ↦ v z i) y) Finset.univ k
      fun j _ ↦ (differentiableAt_coord hβ j).mul (hdv j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [partialDeriv_fun_mul k (differentiableAt_coord hβ j) (hdv j), partialDeriv_comm hvi k j]

private theorem differentiableAt_spatialCurl
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hv : ContDiffAt ℝ 2 v x) :
    DifferentiableAt ℝ (spatialCurl v) x := by
  have hd : ∀ (a b : Fin 3), DifferentiableAt ℝ (partialDeriv a (fun y ↦ v y b)) x := fun a b ↦
    (ContDiffAt.partialDeriv (contDiffAt_coord hv b) (m := 1) (by norm_num) a).differentiableAt
      (by norm_num)
  have hpi : DifferentiableAt ℝ (fun y ↦ WithLp.ofLp (spatialCurl v y)) x := by
    rw [differentiableAt_pi]
    intro i; fin_cases i
    · exact (hd 1 2).sub (hd 2 1)
    · exact (hd 2 0).sub (hd 0 2)
    · exact (hd 0 1).sub (hd 1 0)
  exact (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.differentiableAt.comp
    x hpi

/-- **Convective curl commutator identity**: for `β` differentiable at `x` and `v` of class `C²`
at `x`, `curl ((β · ∇) v)(x) = (β · ∇)(curl v)(x) + ((∇ β)ᵀ × ∇ v)(x)`. -/
theorem spatialCurl_directionalConvection
    {β v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hβ : DifferentiableAt ℝ β x)
    (hv : ContDiffAt ℝ 2 v x) :
    spatialCurl (directionalConvection β v) x =
      directionalConvection β (spatialCurl v) x +
        matrixRowCross (gradMatrix β x)ᵀ (gradMatrix v x) := by
  have hcurl_diff : DifferentiableAt ℝ (spatialCurl v) x := differentiableAt_spatialCurl hv
  have hd : ∀ (a b : Fin 3), DifferentiableAt ℝ (partialDeriv a (fun y ↦ v y b)) x := fun a b ↦
    (ContDiffAt.partialDeriv (contDiffAt_coord hv b) (m := 1) (by norm_num) a).differentiableAt
      (by norm_num)
  apply euclidean3_ext
  · rw [spatialCurl_apply_zero, PiLp.add_apply, directionalConvection_apply_coord hcurl_diff 0,
      partialDeriv_directionalConvection_coord hβ hv 1 2,
      partialDeriv_directionalConvection_coord hβ hv 2 1, matrixRowCross_apply_zero,
      dotProduct, dotProduct]
    simp only [spatialCurl_apply_zero, Matrix.transpose_apply, gradMatrix_apply,
      partialDeriv_sub _ (hd 1 2) (hd 2 1), Fin.sum_univ_three]
    ring
  · rw [spatialCurl_apply_one, PiLp.add_apply, directionalConvection_apply_coord hcurl_diff 1,
      partialDeriv_directionalConvection_coord hβ hv 2 0,
      partialDeriv_directionalConvection_coord hβ hv 0 2, matrixRowCross_apply_one,
      dotProduct, dotProduct]
    simp only [spatialCurl_apply_one, Matrix.transpose_apply, gradMatrix_apply,
      partialDeriv_sub _ (hd 2 0) (hd 0 2), Fin.sum_univ_three]
    ring
  · rw [spatialCurl_apply_two, PiLp.add_apply, directionalConvection_apply_coord hcurl_diff 2,
      partialDeriv_directionalConvection_coord hβ hv 0 1,
      partialDeriv_directionalConvection_coord hβ hv 1 0, matrixRowCross_apply_two,
      dotProduct, dotProduct]
    simp only [spatialCurl_apply_two, Matrix.transpose_apply, gradMatrix_apply,
      partialDeriv_sub _ (hd 0 1) (hd 1 0), Fin.sum_univ_three]
    ring

/-- Global `ContDiff` version of the convective curl commutator identity. -/
theorem spatialCurl_directionalConvection_of_contDiff
    {β v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hβ : ContDiff ℝ 1 β) (hv : ContDiff ℝ 2 v) (x : EuclideanSpace ℝ (Fin 3)) :
    spatialCurl (directionalConvection β v) x =
      directionalConvection β (spatialCurl v) x +
        matrixRowCross (gradMatrix β x)ᵀ (gradMatrix v x) :=
  spatialCurl_directionalConvection (hβ.contDiffAt.differentiableAt (by norm_num)) hv.contDiffAt

/-- Pointwise Frobenius–divergence–curl algebraic identity for any 3D vector field `u` at `x`:
`‖∇ u‖² = (div u)² + ‖curl u‖² + 2 * ∑_{i < j} (∂_j u_i ∂_i u_j - ∂_i u_i ∂_j u_j)` under
`Matrix.Norms.Frobenius`. -/
theorem frobenius_norm_sq_gradMatrix_eq_div_sq_add_curl_sq_add
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    ‖gradMatrix u x‖ ^ 2 =
      spatialDiv u x ^ 2 + ‖spatialCurl u x‖ ^ 2 +
        2 * ((gradMatrix u x 0 1 * gradMatrix u x 1 0 - gradMatrix u x 0 0 * gradMatrix u x 1 1) +
          (gradMatrix u x 1 2 * gradMatrix u x 2 1 - gradMatrix u x 1 1 * gradMatrix u x 2 2) +
          (gradMatrix u x 2 0 * gradMatrix u x 0 2 - gradMatrix u x 2 2 * gradMatrix u x 0 0)) := by
  rw [frobenius_norm_sq_eq_sum_sq, spatialDiv_apply, PiLp.norm_sq_eq_of_L2]
  simp only [Fin.sum_univ_three, gradMatrix_apply, Real.norm_eq_abs, sq_abs,
    spatialCurl_apply_zero, spatialCurl_apply_one, spatialCurl_apply_two]
  ring

end SpatialCurl

/-! ### Section 4: Concrete Nontrivial Witnesses -/

section Witnesses

/-- Standard basis cross-product witness: `e₀ × e₁ = e₂ ≠ 0`. -/
theorem crossVec3_single_zero_one :
    crossVec3 (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) =
      EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  apply euclidean3_ext <;> simp

/-- Rigid-rotation linear field `x ↦ (-x₁, x₀, 0)` on `EuclideanSpace ℝ (Fin 3)`. -/
def rigidRotationField3 (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-x 1, x 0, 0]

private theorem partialDeriv_rigidRotationField3 (i j : Fin 3)
    (x : EuclideanSpace ℝ (Fin 3)) :
    partialDeriv j (fun y ↦ rigidRotationField3 y i) x =
      if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0 := by
  fin_cases i <;> dsimp
  · let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := -(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))
    have hlin : (fun y : EuclideanSpace ℝ (Fin 3) ↦ rigidRotationField3 y 0) = fun y ↦ L y := rfl
    rw [hlin, partialDeriv_clm]
    fin_cases j <;> simp [L]
  · let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
    have hlin : (fun y : EuclideanSpace ℝ (Fin 3) ↦ rigidRotationField3 y 1) = fun y ↦ L y := rfl
    rw [hlin, partialDeriv_clm]
    fin_cases j <;> simp [L]
  · let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := 0
    have hlin : (fun y : EuclideanSpace ℝ (Fin 3) ↦ rigidRotationField3 y 2) = fun y ↦ L y := rfl
    rw [hlin, partialDeriv_clm]
    fin_cases j <;> simp [L]

/-- The rigid-rotation field has constant nonzero curl `(0, 0, 2)`. -/
theorem spatialCurl_rigidRotationField3 (x : EuclideanSpace ℝ (Fin 3)) :
    spatialCurl rigidRotationField3 x = EuclideanSpace.single (2 : Fin 3) (2 : ℝ) := by
  apply euclidean3_ext <;> simp [partialDeriv_rigidRotationField3]
  norm_num

/-- The rigid-rotation field is pointwise divergence-free. -/
theorem spatialDiv_rigidRotationField3 (x : EuclideanSpace ℝ (Fin 3)) :
    spatialDiv rigidRotationField3 x = 0 := by
  simp [spatialDiv_apply, Fin.sum_univ_three, partialDeriv_rigidRotationField3]

/-- Nontrivial witness for `matrixRowCross`: the commutator of `gradMatrix` for rigid rotation
and the identity field has nonzero `2`-component. -/
theorem matrixRowCross_rigidRotation_id_ne_zero (x : EuclideanSpace ℝ (Fin 3)) :
    matrixRowCross (gradMatrix rigidRotationField3 x)ᵀ
      (gradMatrix (fun y : EuclideanSpace ℝ (Fin 3) ↦ y) x) ≠ 0 := by
  intro h0
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h0
  have hid : ∀ (i j : Fin 3),
      partialDeriv j (fun y : EuclideanSpace ℝ (Fin 3) ↦ y i) x = if i = j then 1 else 0 := by
    intro i j
    have hlin : (fun y : EuclideanSpace ℝ (Fin 3) ↦ y i) =
        EuclideanSpace.proj (𝕜 := ℝ) i := rfl
    rw [hlin, partialDeriv_clm]; simp
  simp only [matrixRowCross_apply_two, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply,
    gradMatrix_apply, partialDeriv_rigidRotationField3, hid, PiLp.zero_apply] at h2
  norm_num at h2

end Witnesses

end TauCeti.PDE
