/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.FiniteDifference.NeumannLaplacian
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Algebra.Order.Star.Real

/-!
# Centered No-Flux Divergence Operators and 2D DCT-II Spectral Diagonalization

This module develops two closely related finite-difference tools built on
`PaperLib.NumericalAnalysis.FiniteDifference.NeumannLaplacian`:

1. **Two-dimensional anisotropic DCT-II diagonalization of the Neumann Laplacian**:
   tensor-product orthogonality `C_{Nx} ⊗ₖ C_{Ny} ∈ O(Fin Nx × Fin Ny)` and exact orthogonal
   diagonalization of `(dx ^ 2)⁻¹ • (L_{Nx} ⊗ₖ I) + (dy ^ 2)⁻¹ • (I ⊗ₖ L_{Ny})`, together with
   nonnegativity, strict positivity on nonzero modes, and symmetric positive semidefiniteness.
2. **One- and two-dimensional no-flux centered continuity divergence and `L_cont`**:
   the cell-centered divergence matrix `Matrix.centeredDivMatrix N` implementing
   `(D_N m)_i = (m_{i+1} - m_{i-1}) / 2` with odd no-flux ghost reflections `m_{-1} = -m_0` and
   `m_N = -m_{N-1}`, exact discrete mass conservation `∑ i, (D_N *ᵥ m) i = 0`, the symmetric
   positive semidefinite continuity Laplacian `Matrix.centeredContinuityLaplacian N = D_N * D_Nᵀ`,
   its exact DCT-II eigenvalues `sin²(k π / N) = (1 - cos(2 k π / N)) / 2` and diagonalization
   `L_{cont, N} = C_N * diagonal μ * C_Nᵀ`, 2D anisotropic Kronecker-sum diagonalization, positive
   definiteness of the shifted operator `1 + α • L_{cont}`, and concrete witnesses on `Fin 1`,
   `Fin 2`, `Fin 3`, and `Fin 2 × Fin 2`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `Matrix.centeredDivMatrix`: 1D `N × N` no-flux centered continuity divergence matrix.
* `Matrix.centeredContinuityLaplacian`: 1D continuity Laplacian `D_N * D_Nᵀ`.
* `Matrix.centeredContinuityLaplacianEig`: `k`-th eigenvalue `sin²(k π / N)` of
  `Matrix.centeredContinuityLaplacian N`.
* `Matrix.centeredDivX`, `Matrix.centeredDivY`: 2D no-flux centered divergence matrices in the
  `x` and `y` coordinates.

## Main results

* `Matrix.dctTwoMatrix_kronecker_transpose_mul_self`,
  `Matrix.dctTwoMatrix_kronecker_mul_transpose`,
  `Matrix.dctTwoMatrix_kronecker_mem_orthogonalGroup`,
  `Matrix.neumannLaplacian1D_kroneckerSum_eq_dctTwoMatrix_mul_diagonal`,
  `Matrix.neumannLaplacian1D_kroneckerSum_eig_nonneg`,
  `Matrix.neumannLaplacian1D_kroneckerSum_eig_pos_of_ne_zero`,
  `Matrix.posSemidef_neumannLaplacian1D_kroneckerSum`: 2D Kronecker-sum DCT-II diagonalization
  and positive semidefiniteness of the anisotropic discrete Neumann Laplacian.
* `Matrix.centeredDivMatrix_def`, `Matrix.centeredDivMatrix_apply`, `Matrix.centeredDivMatrix_one`,
  `Matrix.centeredDivMatrix_mulVec_of_antisymm`,
  `Matrix.centeredDivMatrix_transpose_mulVec_of_reflect`, `Matrix.sum_centeredDivMatrix_mulVec`:
  ghost-reflection actions and discrete mass conservation.
* `Matrix.centeredContinuityLaplacian_def`, `Matrix.isSymm_centeredContinuityLaplacian`,
  `Matrix.posSemidef_centeredContinuityLaplacian`,
  `Matrix.centeredContinuityLaplacian_mulVec_const_eq_zero`,
  `Matrix.centeredContinuityLaplacianEig_def`,
  `Matrix.centeredContinuityLaplacianEig_eq_half_one_sub_cos`,
  `Matrix.centeredContinuityLaplacianEig_zero`, `Matrix.centeredContinuityLaplacianEig_nonneg`,
  `Matrix.centeredContinuityLaplacianEig_le_one`,
  `Matrix.mulVec_centeredContinuityLaplacian_discreteCosineMode`,
  `Matrix.centeredContinuityLaplacian_mul_dctTwoMatrix`,
  `Matrix.centeredContinuityLaplacian_eq_dctTwoMatrix_mul_diagonal`,
  `Matrix.posDef_one_add_smul_centeredContinuityLaplacian`: `L_{cont} = D * Dᵀ`, exact DCT-II
  spectral diagonalization, and shifted positive definiteness.
* `Matrix.centeredDivX_def`, `Matrix.centeredDivY_def`, `Matrix.centeredDivX_mul_transpose`,
  `Matrix.centeredDivY_mul_transpose`,
  `Matrix.centeredContinuityLaplacian_kroneckerSum_eq_dctTwoMatrix_mul_diagonal`,
  `Matrix.posSemidef_centeredContinuityLaplacian_kroneckerSum`,
  `Matrix.posDef_one_add_smul_centeredContinuityLaplacian_kroneckerSum`: 2D Kronecker-sum
  DCT-II diagonalization and shifted SPD property.
* `Matrix.centeredContinuityLaplacian_one`, `Matrix.centeredContinuityLaplacian_two_eigenpairs`,
  `Matrix.not_posDef_centeredContinuityLaplacian_two`,
  `Matrix.centeredContinuityLaplacian_three_eigenpairs`,
  `Matrix.posDef_one_add_centeredContinuityLaplacian_kroneckerSum_two_two`: concrete witnesses.

## References

* R. J. LeVeque, *Finite Difference Methods for Ordinary and Partial Differential Equations*,
  SIAM, Philadelphia, PA, 2007, `doi:10.1137/1.9780898717839`.
* G. Plonka, D. Potts, G. Steidl, and M. Tasche, *Numerical Fourier Analysis*, Applied and
  Numerical Harmonic Analysis, Birkhäuser, Cham, 2018, `doi:10.1007/978-3-030-04306-3`.
* G. Strang, *The Discrete Cosine Transform*, SIAM Rev. **41** (1999), no. 1, 135–147,
  `doi:10.1137/s0036144598336745`.

## Tags

finite difference, centered divergence, no-flux boundary condition, DCT-II, Kronecker sum
-/

public section

open scoped Kronecker

namespace Matrix

/-! ### 1. Two-Dimensional Kronecker-Sum DCT-II Diagonalization of the Neumann Laplacian -/

section Neumann2D

/-- Column orthonormality of the 2D tensor-product DCT-II matrix
`(C_{Nx} ⊗ₖ C_{Ny})ᵀ * (C_{Nx} ⊗ₖ C_{Ny}) = 1`. -/
@[simp]
theorem dctTwoMatrix_kronecker_transpose_mul_self (Nx Ny : ℕ) :
    (dctTwoMatrix Nx ⊗ₖ dctTwoMatrix Ny)ᵀ * (dctTwoMatrix Nx ⊗ₖ dctTwoMatrix Ny) = 1 := by
  rw [← kroneckerMap_transpose, ← mul_kronecker_mul, dctTwoMatrix_transpose_mul_self,
    dctTwoMatrix_transpose_mul_self, one_kronecker_one]

/-- Row orthonormality of the 2D tensor-product DCT-II matrix
`(C_{Nx} ⊗ₖ C_{Ny}) * (C_{Nx} ⊗ₖ C_{Ny})ᵀ = 1`. -/
@[simp]
theorem dctTwoMatrix_kronecker_mul_transpose (Nx Ny : ℕ) :
    (dctTwoMatrix Nx ⊗ₖ dctTwoMatrix Ny) * (dctTwoMatrix Nx ⊗ₖ dctTwoMatrix Ny)ᵀ = 1 := by
  rw [← kroneckerMap_transpose, ← mul_kronecker_mul, dctTwoMatrix_mul_transpose,
    dctTwoMatrix_mul_transpose, one_kronecker_one]

/-- The 2D tensor-product DCT-II matrix `C_{Nx} ⊗ₖ C_{Ny}` belongs to the real orthogonal group
`O(Fin Nx × Fin Ny)`. -/
theorem dctTwoMatrix_kronecker_mem_orthogonalGroup (Nx Ny : ℕ) :
    dctTwoMatrix Nx ⊗ₖ dctTwoMatrix Ny ∈ orthogonalGroup (Fin Nx × Fin Ny) ℝ := by
  rw [mem_orthogonalGroup_iff]
  exact dctTwoMatrix_kronecker_mul_transpose Nx Ny

private lemma kroneckerSum_eq_dctTwoMatrix_mul_diagonal
    {Nx Ny : ℕ} {Ax : Matrix (Fin Nx) (Fin Nx) ℝ} {Ay : Matrix (Fin Ny) (Fin Ny) ℝ}
    {lamX : Fin Nx → ℝ} {lamY : Fin Ny → ℝ}
    (hx_diag : Ax = dctTwoMatrix Nx * diagonal lamX * (dctTwoMatrix Nx)ᵀ)
    (hy_diag : Ay = dctTwoMatrix Ny * diagonal lamY * (dctTwoMatrix Ny)ᵀ)
    (dx dy : ℝ) :
    (dx ^ 2)⁻¹ • (Ax ⊗ₖ (1 : Matrix (Fin Ny) (Fin Ny) ℝ)) +
        (dy ^ 2)⁻¹ • ((1 : Matrix (Fin Nx) (Fin Nx) ℝ) ⊗ₖ Ay) =
      (dctTwoMatrix Nx ⊗ₖ dctTwoMatrix Ny) *
        diagonal (fun k : Fin Nx × Fin Ny ↦
          (dx ^ 2)⁻¹ * lamX k.1 + (dy ^ 2)⁻¹ * lamY k.2) *
        (dctTwoMatrix Nx ⊗ₖ dctTwoMatrix Ny)ᵀ := by
  let Dx := diagonal lamX
  let Dy := diagonal lamY
  have hx : Ax ⊗ₖ (1 : Matrix (Fin Ny) (Fin Ny) ℝ) =
      (dctTwoMatrix Nx ⊗ₖ dctTwoMatrix Ny) * (Dx ⊗ₖ 1) *
        (dctTwoMatrix Nx ⊗ₖ dctTwoMatrix Ny)ᵀ := by
    rw [← kroneckerMap_transpose, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.mul_one, dctTwoMatrix_mul_transpose, ← hx_diag]
  have hy : (1 : Matrix (Fin Nx) (Fin Nx) ℝ) ⊗ₖ Ay =
      (dctTwoMatrix Nx ⊗ₖ dctTwoMatrix Ny) * (1 ⊗ₖ Dy) *
        (dctTwoMatrix Nx ⊗ₖ dctTwoMatrix Ny)ᵀ := by
    rw [← kroneckerMap_transpose, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.mul_one, dctTwoMatrix_mul_transpose, ← hy_diag]
  have hdiag : (dx ^ 2)⁻¹ • (Dx ⊗ₖ (1 : Matrix (Fin Ny) (Fin Ny) ℝ)) +
      (dy ^ 2)⁻¹ • ((1 : Matrix (Fin Nx) (Fin Nx) ℝ) ⊗ₖ Dy) =
      diagonal (fun k : Fin Nx × Fin Ny ↦
        (dx ^ 2)⁻¹ * lamX k.1 + (dy ^ 2)⁻¹ * lamY k.2) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, kronecker_apply,
      diagonal_apply, Matrix.one_apply, Prod.mk.injEq, Dx, Dy]
    split_ifs <;> simp_all
  rw [hx, hy, ← hdiag]
  simp only [Matrix.mul_add, Matrix.add_mul, smul_mul_assoc, mul_smul_comm]

/-- **Exact 2D DCT-II orthogonal diagonalization of the anisotropic discrete Neumann Laplacian**:
`dx⁻² (L_{Nx} ⊗ₖ I) + dy⁻² (I ⊗ₖ L_{Ny})` equals
`(C_{Nx} ⊗ₖ C_{Ny}) * diagonal λ_{2D} * (C_{Nx} ⊗ₖ C_{Ny})ᵀ`. -/
theorem neumannLaplacian1D_kroneckerSum_eq_dctTwoMatrix_mul_diagonal
    (Nx Ny : ℕ) (dx dy : ℝ) :
    (dx ^ 2)⁻¹ • (neumannLaplacian1D Nx ⊗ₖ (1 : Matrix (Fin Ny) (Fin Ny) ℝ)) +
        (dy ^ 2)⁻¹ • ((1 : Matrix (Fin Nx) (Fin Nx) ℝ) ⊗ₖ neumannLaplacian1D Ny) =
      (dctTwoMatrix Nx ⊗ₖ dctTwoMatrix Ny) *
        diagonal (fun k : Fin Nx × Fin Ny ↦
          (dx ^ 2)⁻¹ * neumannLaplacian1DEig Nx k.1 +
            (dy ^ 2)⁻¹ * neumannLaplacian1DEig Ny k.2) *
        (dctTwoMatrix Nx ⊗ₖ dctTwoMatrix Ny)ᵀ :=
  kroneckerSum_eq_dctTwoMatrix_mul_diagonal
    (neumannLaplacian1D_eq_dctTwoMatrix_mul_diagonal Nx)
    (neumannLaplacian1D_eq_dctTwoMatrix_mul_diagonal Ny) dx dy

/-- Every eigenvalue of the 2D anisotropic discrete Neumann Laplacian is nonnegative. -/
theorem neumannLaplacian1D_kroneckerSum_eig_nonneg {Nx Ny : ℕ} (dx dy : ℝ)
    (k : Fin Nx × Fin Ny) :
    0 ≤ (dx ^ 2)⁻¹ * neumannLaplacian1DEig Nx k.1 +
      (dy ^ 2)⁻¹ * neumannLaplacian1DEig Ny k.2 :=
  add_nonneg
    (mul_nonneg (inv_nonneg.mpr (sq_nonneg dx)) (neumannLaplacian1DEig_nonneg Nx k.1))
    (mul_nonneg (inv_nonneg.mpr (sq_nonneg dy)) (neumannLaplacian1DEig_nonneg Ny k.2))

/-- Every nonzero frequency mode `(k₁, k₂) ≠ (0, 0)` of the 2D anisotropic discrete Neumann
Laplacian has a strictly positive eigenvalue whenever `0 < dx` and `0 < dy`. -/
theorem neumannLaplacian1D_kroneckerSum_eig_pos_of_ne_zero {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    {dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy) {k : Fin Nx × Fin Ny} (hk : k ≠ (0, 0)) :
    0 < (dx ^ 2)⁻¹ * neumannLaplacian1DEig Nx k.1 +
      (dy ^ 2)⁻¹ * neumannLaplacian1DEig Ny k.2 := by
  by_cases hk1 : k.1 = 0
  · have hk2 : k.2 ≠ 0 := fun h2 ↦ hk (Prod.ext hk1 h2)
    have h1 : 0 ≤ (dx ^ 2)⁻¹ * neumannLaplacian1DEig Nx k.1 :=
      mul_nonneg (inv_nonneg.mpr (sq_nonneg dx)) (neumannLaplacian1DEig_nonneg Nx k.1)
    have h2 : 0 < (dy ^ 2)⁻¹ * neumannLaplacian1DEig Ny k.2 :=
      mul_pos (inv_pos.mpr (sq_pos_of_pos hdy)) (neumannLaplacian1DEig_pos_of_ne_zero hk2)
    linarith
  · have h1 : 0 < (dx ^ 2)⁻¹ * neumannLaplacian1DEig Nx k.1 :=
      mul_pos (inv_pos.mpr (sq_pos_of_pos hdx)) (neumannLaplacian1DEig_pos_of_ne_zero hk1)
    have h2 : 0 ≤ (dy ^ 2)⁻¹ * neumannLaplacian1DEig Ny k.2 :=
      mul_nonneg (inv_nonneg.mpr (sq_nonneg dy)) (neumannLaplacian1DEig_nonneg Ny k.2)
    linarith

private lemma posSemidef_dctTwo_kronecker_conj {Nx Ny : ℕ} {d : Fin Nx × Fin Ny → ℝ}
    (hd : ∀ k, 0 ≤ d k) :
    ((dctTwoMatrix Nx ⊗ₖ dctTwoMatrix Ny) * diagonal d *
      (dctTwoMatrix Nx ⊗ₖ dctTwoMatrix Ny)ᵀ).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (PosSemidef.diagonal hd).mul_mul_conjTranspose_same (dctTwoMatrix Nx ⊗ₖ dctTwoMatrix Ny)

/-- Symmetric positive semidefiniteness of the 2D anisotropic discrete Neumann Laplacian. -/
theorem posSemidef_neumannLaplacian1D_kroneckerSum (Nx Ny : ℕ) (dx dy : ℝ) :
    ((dx ^ 2)⁻¹ • (neumannLaplacian1D Nx ⊗ₖ (1 : Matrix (Fin Ny) (Fin Ny) ℝ)) +
      (dy ^ 2)⁻¹ • ((1 : Matrix (Fin Nx) (Fin Nx) ℝ) ⊗ₖ neumannLaplacian1D Ny)).PosSemidef := by
  rw [neumannLaplacian1D_kroneckerSum_eq_dctTwoMatrix_mul_diagonal Nx Ny dx dy]
  exact posSemidef_dctTwo_kronecker_conj
    (neumannLaplacian1D_kroneckerSum_eig_nonneg (Nx := Nx) (Ny := Ny) dx dy)

end Neumann2D

/-! ### 2. 1D No-Flux Centered Continuity Divergence and Continuity Laplacian -/

section CenteredDiv1D

/-- The `N × N` cell-centered discrete divergence matrix `D_{cont, N}` with odd no-flux ghost
reflections `m_{-1} = -m_0` and `m_N = -m_{N-1}`, representing `(D_{cont, N} m)_i =
(m_{i+1} - m_{i-1}) / 2` (and `0` for `N ≤ 1`). -/
@[expose] noncomputable def centeredDivMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if N ≤ 1 then 0
    else
      ((if j.1 = i.1 + 1 then (1 / 2 : ℝ) else 0) +
       (if i.1 + 1 = N ∧ j.1 = N - 1 then (-1 / 2 : ℝ) else 0)) -
      ((if i.1 = j.1 + 1 then (1 / 2 : ℝ) else 0) +
       (if i.1 = 0 ∧ j.1 = 0 then (-1 / 2 : ℝ) else 0))

/-- Definitional unfolding of `Matrix.centeredDivMatrix`. -/
theorem centeredDivMatrix_def (N : ℕ) :
    centeredDivMatrix N =
      Matrix.of fun i j ↦
        if N ≤ 1 then 0
        else
          ((if j.1 = i.1 + 1 then (1 / 2 : ℝ) else 0) +
           (if i.1 + 1 = N ∧ j.1 = N - 1 then (-1 / 2 : ℝ) else 0)) -
          ((if i.1 = j.1 + 1 then (1 / 2 : ℝ) else 0) +
           (if i.1 = 0 ∧ j.1 = 0 then (-1 / 2 : ℝ) else 0)) :=
  rfl

/-- Entry formula for `Matrix.centeredDivMatrix`. -/
@[simp, grind =]
theorem centeredDivMatrix_apply (N : ℕ) (i j : Fin N) :
    centeredDivMatrix N i j =
      if N ≤ 1 then 0
      else
        ((if j.1 = i.1 + 1 then (1 / 2 : ℝ) else 0) +
         (if i.1 + 1 = N ∧ j.1 = N - 1 then (-1 / 2 : ℝ) else 0)) -
        ((if i.1 = j.1 + 1 then (1 / 2 : ℝ) else 0) +
         (if i.1 = 0 ∧ j.1 = 0 then (-1 / 2 : ℝ) else 0)) :=
  rfl

/-- On a single cell (`N = 1`), the no-flux centered divergence matrix vanishes identically. -/
theorem centeredDivMatrix_one : centeredDivMatrix 1 = 0 := by
  ext i j; fin_cases i; fin_cases j; simp [centeredDivMatrix_apply]

private lemma sum_fin_ite_val_eq {N : ℕ} (k : ℕ) (φ : Fin N → ℝ) :
    (∑ j : Fin N, if j.1 = k then φ j else 0) =
      if hk : k < N then φ ⟨k, hk⟩ else 0 := by
  split_ifs with hk
  · have heq : ∀ j : Fin N, (if j.1 = k then φ j else 0) = if j = ⟨k, hk⟩ then φ j else 0 :=
      fun j ↦ by simp only [Fin.ext_iff]
    simp_rw [heq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right (fun h ↦ absurd h (by omega))

private lemma sum_fin_ite_eq_succ {N : ℕ} {k : ℕ} (hk : k ≤ N) (φ : Fin N → ℝ) :
    (∑ j : Fin N, if k = j.1 + 1 then φ j else 0) =
      if hk0 : 0 < k then φ ⟨k - 1, by omega⟩ else 0 := by
  split_ifs with hk0
  · have heq : ∀ j : Fin N,
        (if k = j.1 + 1 then φ j else 0) = if j = ⟨k - 1, by omega⟩ then φ j else 0 :=
      fun j ↦ by simp only [Fin.ext_iff]; split_ifs <;> first | rfl | omega
    simp_rw [heq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right (fun h ↦ absurd h (by omega))

/-- Action of `Matrix.centeredDivMatrix N` on an odd-reflected integer sequence `f : ℤ → ℝ`
(`f (-1) = -f 0`, `f N = -f (N - 1)`): `(D_{cont, N} *ᵥ f) i = (f(i+1) - f(i-1)) / 2`. -/
theorem centeredDivMatrix_mulVec_of_antisymm {N : ℕ} (f : ℤ → ℝ)
    (hleft : f (-1) = -f 0) (hright : 0 < N → f (N : ℤ) = -f ((N : ℤ) - 1)) (i : Fin N) :
    (centeredDivMatrix N *ᵥ fun j ↦ f (j.1 : ℤ)) i =
      (f ((i.1 : ℤ) + 1) - f ((i.1 : ℤ) - 1)) / 2 := by
  by_cases h1 : N ≤ 1
  · have hN1 : N = 1 := by have := i.isLt; omega
    subst hN1
    fin_cases i
    change (centeredDivMatrix 1 *ᵥ fun j : Fin 1 ↦ f (j.1 : ℤ)) 0 =
      (f ((0 : ℤ) + 1) - f ((0 : ℤ) - 1)) / 2
    rw [centeredDivMatrix_one, zero_mulVec, Pi.zero_apply]
    have hr := hright one_pos
    simp only [Nat.cast_one, sub_self] at hr
    rw [zero_add, zero_sub, hr, hleft]; ring
  · rw [mulVec, dotProduct]
    have hpt : ∀ j : Fin N,
        centeredDivMatrix N i j * f (j.1 : ℤ) =
          (if j.1 = i.1 + 1 then (1 / 2 : ℝ) * f (j.1 : ℤ) else 0) +
          (if i.1 + 1 = N ∧ j.1 = N - 1 then (-1 / 2 : ℝ) * f (j.1 : ℤ) else 0) -
          (if i.1 = j.1 + 1 then (1 / 2 : ℝ) * f (j.1 : ℤ) else 0) -
          (if i.1 = 0 ∧ j.1 = 0 then (-1 / 2 : ℝ) * f (j.1 : ℤ) else 0) := fun j ↦ by
      rw [centeredDivMatrix_apply, ite_eq_right (fun h ↦ absurd h h1)]
      split_ifs <;> ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hs1 : (∑ j : Fin N, if j.1 = i.1 + 1 then (1 / 2 : ℝ) * f (j.1 : ℤ) else 0) =
        if i.1 + 1 < N then (1 / 2 : ℝ) * f ((i.1 : ℤ) + 1) else 0 := by
      rw [sum_fin_ite_val_eq]; split_ifs <;> [exact congrArg _ (by push_cast; rfl); rfl]
    have hs2 : (∑ j : Fin N,
          if i.1 + 1 = N ∧ j.1 = N - 1 then (-1 / 2 : ℝ) * f (j.1 : ℤ) else 0) =
        if i.1 + 1 = N then (-1 / 2 : ℝ) * f ((N : ℤ) - 1) else 0 := by
      by_cases hiN : i.1 + 1 = N
      · simp only [hiN, true_and, ite_true]
        rw [sum_fin_ite_val_eq, dite_eq_left (by omega)]
        rw [show ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 by omega]
      · simp [hiN]
    have hs3 : (∑ j : Fin N, if i.1 = j.1 + 1 then (1 / 2 : ℝ) * f (j.1 : ℤ) else 0) =
        if 0 < i.1 then (1 / 2 : ℝ) * f ((i.1 : ℤ) - 1) else 0 := by
      rw [sum_fin_ite_eq_succ i.isLt.le]
      split_ifs with hi
      · rw [show ((i.1 - 1 : ℕ) : ℤ) = (i.1 : ℤ) - 1 by omega]
      · rfl
    have hs4 : (∑ j : Fin N,
          if i.1 = 0 ∧ j.1 = 0 then (-1 / 2 : ℝ) * f (j.1 : ℤ) else 0) =
        if i.1 = 0 then (-1 / 2 : ℝ) * f 0 else 0 := by
      by_cases hi0 : i.1 = 0
      · simp only [hi0, true_and, ite_true]
        rw [sum_fin_ite_val_eq, dite_eq_left (by omega), Nat.cast_zero]
      · simp [hi0]
    rw [hs1, hs2, hs3, hs4]
    by_cases hi0 : i.1 = 0
    · rw [ite_eq_left (by omega : i.1 + 1 < N), ite_eq_right (by omega : ¬ i.1 + 1 = N),
        ite_eq_right (by omega : ¬ 0 < i.1), ite_eq_left hi0]
      simp only [hi0, Nat.cast_zero, zero_sub, zero_add, hleft]
      ring
    · by_cases hiN : i.1 + 1 = N
      · rw [ite_eq_right (by omega : ¬ i.1 + 1 < N), ite_eq_left hiN,
          ite_eq_left (by omega : 0 < i.1), ite_eq_right hi0]
        rw [show (i.1 : ℤ) + 1 = (N : ℤ) by omega, hright (by omega)]
        ring
      · rw [ite_eq_left (by omega : i.1 + 1 < N), ite_eq_right hiN,
          ite_eq_left (by omega : 0 < i.1), ite_eq_right hi0]
        ring

/-- Adjoint action of `(Matrix.centeredDivMatrix N)ᵀ` on an evenly reflected integer sequence
`g : ℤ → ℝ` (`g (-1) = g 0`, `g N = g (N - 1)`):
`(D_{cont, N}ᵀ *ᵥ g) j = (g(j - 1) - g(j + 1)) / 2`. -/
theorem centeredDivMatrix_transpose_mulVec_of_reflect {N : ℕ} (g : ℤ → ℝ)
    (hleft : g (-1) = g 0) (hright : 0 < N → g (N : ℤ) = g ((N : ℤ) - 1)) (j : Fin N) :
    ((centeredDivMatrix N)ᵀ *ᵥ fun i ↦ g (i.1 : ℤ)) j =
      (g ((j.1 : ℤ) - 1) - g ((j.1 : ℤ) + 1)) / 2 := by
  by_cases h1 : N ≤ 1
  · have hN1 : N = 1 := by have := j.isLt; omega
    subst hN1
    fin_cases j
    change ((centeredDivMatrix 1)ᵀ *ᵥ fun i : Fin 1 ↦ g (i.1 : ℤ)) 0 =
      (g ((0 : ℤ) - 1) - g ((0 : ℤ) + 1)) / 2
    rw [centeredDivMatrix_one, transpose_zero, zero_mulVec, Pi.zero_apply]
    have hr := hright one_pos
    simp only [Nat.cast_one, sub_self] at hr
    rw [zero_sub, zero_add, hleft, hr]; ring
  · rw [mulVec, dotProduct]
    have hpt : ∀ i : Fin N,
        (centeredDivMatrix N)ᵀ j i * g (i.1 : ℤ) =
          (if j.1 = i.1 + 1 then (1 / 2 : ℝ) * g (i.1 : ℤ) else 0) +
          (if i.1 + 1 = N ∧ j.1 = N - 1 then (-1 / 2 : ℝ) * g (i.1 : ℤ) else 0) -
          (if i.1 = j.1 + 1 then (1 / 2 : ℝ) * g (i.1 : ℤ) else 0) -
          (if i.1 = 0 ∧ j.1 = 0 then (-1 / 2 : ℝ) * g (i.1 : ℤ) else 0) := fun i ↦ by
      rw [transpose_apply, centeredDivMatrix_apply, ite_eq_right (fun h ↦ absurd h h1)]
      split_ifs <;> ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hs1 : (∑ i : Fin N, if j.1 = i.1 + 1 then (1 / 2 : ℝ) * g (i.1 : ℤ) else 0) =
        if 0 < j.1 then (1 / 2 : ℝ) * g ((j.1 : ℤ) - 1) else 0 := by
      rw [sum_fin_ite_eq_succ j.isLt.le]
      split_ifs with hj
      · rw [show ((j.1 - 1 : ℕ) : ℤ) = (j.1 : ℤ) - 1 by omega]
      · rfl
    have hs2 : (∑ i : Fin N,
          if i.1 + 1 = N ∧ j.1 = N - 1 then (-1 / 2 : ℝ) * g (i.1 : ℤ) else 0) =
        if j.1 + 1 = N then (-1 / 2 : ℝ) * g ((N : ℤ) - 1) else 0 := by
      by_cases hjN : j.1 + 1 = N
      · have heq : ∀ i : Fin N,
            (if i.1 + 1 = N ∧ j.1 = N - 1 then (-1 / 2 : ℝ) * g (i.1 : ℤ) else 0) =
              if i.1 = N - 1 then (-1 / 2 : ℝ) * g (i.1 : ℤ) else 0 := fun i ↦ by
          split_ifs <;> first | rfl | omega
        simp_rw [heq]
        rw [sum_fin_ite_val_eq, dite_eq_left (by omega : N - 1 < N), ite_eq_left hjN]
        rw [show ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 by omega]
      · have hj' : j.1 ≠ N - 1 := by omega
        simp [hjN, hj']
    have hs3 : (∑ i : Fin N, if i.1 = j.1 + 1 then (1 / 2 : ℝ) * g (i.1 : ℤ) else 0) =
        if j.1 + 1 < N then (1 / 2 : ℝ) * g ((j.1 : ℤ) + 1) else 0 := by
      rw [sum_fin_ite_val_eq]; split_ifs <;> [exact congrArg _ (by push_cast; rfl); rfl]
    have hs4 : (∑ i : Fin N,
          if i.1 = 0 ∧ j.1 = 0 then (-1 / 2 : ℝ) * g (i.1 : ℤ) else 0) =
        if j.1 = 0 then (-1 / 2 : ℝ) * g 0 else 0 := by
      by_cases hj0 : j.1 = 0
      · simp only [hj0, and_true, ite_true]
        rw [sum_fin_ite_val_eq, dite_eq_left (by omega), Nat.cast_zero]
      · simp [hj0]
    rw [hs1, hs2, hs3, hs4]
    by_cases hj0 : j.1 = 0
    · rw [ite_eq_right (by omega : ¬ 0 < j.1), ite_eq_right (by omega : ¬ j.1 + 1 = N),
        ite_eq_left (by omega : j.1 + 1 < N), ite_eq_left hj0]
      simp only [hj0, Nat.cast_zero, zero_sub, zero_add, hleft]
      ring
    · by_cases hjN : j.1 + 1 = N
      · rw [ite_eq_left (by omega : 0 < j.1), ite_eq_left hjN,
          ite_eq_right (by omega : ¬ j.1 + 1 < N), ite_eq_right hj0]
        rw [show (j.1 : ℤ) + 1 = (N : ℤ) by omega, hright (by omega)]
        ring
      · rw [ite_eq_left (by omega : 0 < j.1), ite_eq_right hjN,
          ite_eq_left (by omega : j.1 + 1 < N), ite_eq_right hj0]
        ring

/-- **Discrete mass conservation of the no-flux centered divergence**:
`∑ i : Fin N, (centeredDivMatrix N *ᵥ m) i = 0` for every flux vector `m : Fin N → ℝ`. -/
theorem sum_centeredDivMatrix_mulVec (N : ℕ) (m : Fin N → ℝ) :
    ∑ i : Fin N, (centeredDivMatrix N *ᵥ m) i = 0 := by
  have hconst : (centeredDivMatrix N)ᵀ *ᵥ (fun _ : Fin N ↦ (1 : ℝ)) = 0 := by
    ext j
    have h := centeredDivMatrix_transpose_mulVec_of_reflect (N := N) (fun _ ↦ (1 : ℝ))
      rfl (fun _ ↦ rfl) j
    simpa only [Pi.zero_apply] using
      (by linarith : ((centeredDivMatrix N)ᵀ *ᵥ fun _ ↦ (1 : ℝ)) j = 0)
  calc ∑ i : Fin N, (centeredDivMatrix N *ᵥ m) i
      = dotProduct (fun _ : Fin N ↦ (1 : ℝ)) (centeredDivMatrix N *ᵥ m) := by
          simp [dotProduct]
    _ = dotProduct ((centeredDivMatrix N)ᵀ *ᵥ (fun _ : Fin N ↦ (1 : ℝ))) m := by
          rw [dotProduct_mulVec, ← mulVec_transpose]
    _ = 0 := by rw [hconst, zero_dotProduct]

/-- The `N × N` no-flux centered continuity Laplacian `L_{cont, N} = D_{cont, N} * D_{cont, N}ᵀ`. -/
@[expose] noncomputable def centeredContinuityLaplacian (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  centeredDivMatrix N * (centeredDivMatrix N)ᵀ

/-- Definitional unfolding of `Matrix.centeredContinuityLaplacian`. -/
theorem centeredContinuityLaplacian_def (N : ℕ) :
    centeredContinuityLaplacian N = centeredDivMatrix N * (centeredDivMatrix N)ᵀ :=
  rfl

/-- `Matrix.centeredContinuityLaplacian N` is symmetric. -/
theorem isSymm_centeredContinuityLaplacian (N : ℕ) : (centeredContinuityLaplacian N).IsSymm := by
  rw [centeredContinuityLaplacian_def, IsSymm, transpose_mul, transpose_transpose]

/-- `Matrix.centeredContinuityLaplacian N` is symmetric positive semidefinite for every `N : ℕ`. -/
theorem posSemidef_centeredContinuityLaplacian (N : ℕ) :
    (centeredContinuityLaplacian N).PosSemidef := by
  rw [centeredContinuityLaplacian_def]
  have h := posSemidef_conjTranspose_mul_self (centeredDivMatrix N)ᵀ
  simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using h

/-- Constant vectors lie in the kernel of `Matrix.centeredContinuityLaplacian N`. -/
theorem centeredContinuityLaplacian_mulVec_const_eq_zero (N : ℕ) (c : ℝ) :
    centeredContinuityLaplacian N *ᵥ Function.const (Fin N) c = 0 := by
  rw [centeredContinuityLaplacian_def, ← mulVec_mulVec]
  have htr : (centeredDivMatrix N)ᵀ *ᵥ Function.const (Fin N) c = 0 := by
    ext j
    change ((centeredDivMatrix N)ᵀ *ᵥ fun _ ↦ c) j = 0
    have h := centeredDivMatrix_transpose_mulVec_of_reflect (N := N) (fun _ ↦ c)
      rfl (fun _ ↦ rfl) j
    linarith
  rw [htr, mulVec_zero]

end CenteredDiv1D

/-! ### 3. Exact DCT-II Spectral Diagonalization of `centeredContinuityLaplacian` -/

section CenteredContinuitySpectral

/-- The `k`-th eigenvalue of `Matrix.centeredContinuityLaplacian N`:
`μ_k(L_{cont, N}) = sin²(k π / N) = (1 - cos(2 k π / N)) / 2`. -/
@[expose] noncomputable def centeredContinuityLaplacianEig (N : ℕ) (k : Fin N) : ℝ :=
  Real.sin ((k.1 : ℝ) * Real.pi / (N : ℝ)) ^ 2

/-- Definitional unfolding of `Matrix.centeredContinuityLaplacianEig`. -/
theorem centeredContinuityLaplacianEig_def (N : ℕ) (k : Fin N) :
    centeredContinuityLaplacianEig N k = Real.sin ((k.1 : ℝ) * Real.pi / (N : ℝ)) ^ 2 :=
  rfl

/-- Cosine form of `Matrix.centeredContinuityLaplacianEig`:
`μ_k(L_{cont, N}) = (1 - cos(2 k π / N)) / 2`. -/
theorem centeredContinuityLaplacianEig_eq_half_one_sub_cos (N : ℕ) (k : Fin N) :
    centeredContinuityLaplacianEig N k =
      (1 - Real.cos (2 * (k.1 : ℝ) * Real.pi / (N : ℝ))) / 2 := by
  rw [centeredContinuityLaplacianEig_def]
  have h2 : 2 * (k.1 : ℝ) * Real.pi / (N : ℝ) = 2 * ((k.1 : ℝ) * Real.pi / (N : ℝ)) := by ring
  rw [h2, Real.cos_two_mul, Real.cos_sq']; ring

/-- The zero-frequency eigenvalue vanishes: `μ_0(L_{cont, N}) = 0`. -/
@[simp]
theorem centeredContinuityLaplacianEig_zero (N : ℕ) [NeZero N] :
    centeredContinuityLaplacianEig N 0 = 0 := by
  rw [centeredContinuityLaplacianEig_def, Fin.val_zero]; simp

/-- Every eigenvalue `centeredContinuityLaplacianEig N k` is nonnegative. -/
theorem centeredContinuityLaplacianEig_nonneg (N : ℕ) (k : Fin N) :
    0 ≤ centeredContinuityLaplacianEig N k := by
  rw [centeredContinuityLaplacianEig_def]; positivity

/-- Sharp spectral upper bound: every eigenvalue of `Matrix.centeredContinuityLaplacian N`
satisfies `μ_k(L_{cont, N}) ≤ 1`. -/
theorem centeredContinuityLaplacianEig_le_one (N : ℕ) (k : Fin N) :
    centeredContinuityLaplacianEig N k ≤ 1 := by
  rw [centeredContinuityLaplacianEig_def]
  exact Real.sin_sq_le_one _

/-- **Exact DCT-II cosine eigenpair of `Matrix.centeredContinuityLaplacian`**:
`L_{cont, N} *ᵥ c^{(k)} = μ_k(L_{cont, N}) • c^{(k)}`. -/
theorem mulVec_centeredContinuityLaplacian_discreteCosineMode (N : ℕ) (k : Fin N) :
    centeredContinuityLaplacian N *ᵥ discreteCosineMode N k =
      centeredContinuityLaplacianEig N k • discreteCosineMode N k := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt k.isLt).ne'
  let f : ℤ → ℝ :=
    fun r ↦ Real.cos (((2 * (r : ℝ) + 1) * (k.1 : ℝ) * Real.pi) / (2 * (N : ℝ)))
  have hf_even : ∀ r : ℤ, f (-1 - r) = f r := fun r ↦ by
    dsimp [f]
    rw [show ((2 * ((-1 - r : ℤ) : ℝ) + 1) * (k.1 : ℝ) * Real.pi) / (2 * (N : ℝ)) =
        -(((2 * (r : ℝ) + 1) * (k.1 : ℝ) * Real.pi) / (2 * (N : ℝ))) by
      push_cast; ring, Real.cos_neg]
  have hf_right : ∀ r : ℤ, f (2 * (N : ℤ) - 1 - r) = f r := fun r ↦ by
    dsimp [f]
    let α : ℝ := ((2 * (r : ℝ) + 1) * (k.1 : ℝ) * Real.pi) / (2 * (N : ℝ))
    have harg : ((2 * ((2 * (N : ℤ) - 1 - r : ℤ) : ℝ) + 1) * (k.1 : ℝ) * Real.pi) /
          (2 * (N : ℝ)) = ((2 * k.1 : ℕ) : ℝ) * Real.pi - α := by
      dsimp [α]; push_cast; field_simp; ring
    rw [harg, Real.cos_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]
    have heven : (-1 : ℝ) ^ (2 * k.1) = 1 := by rw [pow_mul]; norm_num
    rw [heven]; ring
  let g : ℤ → ℝ := fun r ↦ (f (r - 1) - f (r + 1)) / 2
  have hg_left : g (-1) = -g 0 := by
    dsimp [g]
    have h1 : f (-2) = f 1 := by simpa using hf_even 1
    have h2 : f 0 = f (-1) := by simpa using (hf_even 0).symm
    change (f (-2) - f 0) / 2 = -((f (-1) - f 1) / 2)
    rw [h1, h2]; ring
  have hg_right : 0 < N → g (N : ℤ) = -g ((N : ℤ) - 1) := fun _ ↦ by
    dsimp [g]
    have h1 : f ((N : ℤ) - 1) = f (N : ℤ) := by
      have := hf_right (N : ℤ)
      rw [show 2 * (N : ℤ) - 1 - (N : ℤ) = (N : ℤ) - 1 by ring] at this
      exact this
    have h2 : f ((N : ℤ) + 1) = f ((N : ℤ) - 1 - 1) := by
      have := hf_right ((N : ℤ) - 2)
      rw [show 2 * (N : ℤ) - 1 - ((N : ℤ) - 2) = (N : ℤ) + 1 by ring,
        show (N : ℤ) - 2 = (N : ℤ) - 1 - 1 by ring] at this
      exact this
    have h3 : f ((N : ℤ) - 1 + 1) = f (N : ℤ) := by rw [sub_add_cancel]
    rw [h1, h2, h3]; ring
  have hdt : (centeredDivMatrix N)ᵀ *ᵥ discreteCosineMode N k = fun j ↦ g (j.1 : ℤ) := by
    ext j
    have hmode : discreteCosineMode N k = fun r ↦ f (r.1 : ℤ) := by
      ext r; simp [f, discreteCosineMode_apply]
    rw [hmode]
    refine centeredDivMatrix_transpose_mulVec_of_reflect f (by simpa using hf_even 0) (fun _ ↦ ?_) j
    have h := hf_right (N : ℤ)
    rw [show 2 * (N : ℤ) - 1 - (N : ℤ) = (N : ℤ) - 1 by ring] at h
    exact h.symm
  ext i
  rw [centeredContinuityLaplacian_def, ← mulVec_mulVec, hdt,
    centeredDivMatrix_mulVec_of_antisymm g hg_left hg_right i,
    Pi.smul_apply, smul_eq_mul, centeredContinuityLaplacianEig_eq_half_one_sub_cos,
    discreteCosineMode_apply]
  let θ2 : ℝ := 2 * (k.1 : ℝ) * Real.pi / (N : ℝ)
  let ψ : ℝ := ((2 * (i.1 : ℝ) + 1) * (k.1 : ℝ) * Real.pi) / (2 * (N : ℝ))
  have hm : ((2 * (((i.1 : ℤ) - 2 : ℤ) : ℝ) + 1) * (k.1 : ℝ) * Real.pi) / (2 * (N : ℝ)) =
      ψ - θ2 := by
    dsimp [ψ, θ2]; push_cast; field_simp; ring
  have hp : ((2 * (((i.1 : ℤ) + 2 : ℤ) : ℝ) + 1) * (k.1 : ℝ) * Real.pi) / (2 * (N : ℝ)) =
      ψ + θ2 := by
    dsimp [ψ, θ2]; push_cast; field_simp; ring
  have hcos_sum : f ((i.1 : ℤ) - 2) + f ((i.1 : ℤ) + 2) = 2 * Real.cos θ2 * Real.cos ψ := by
    dsimp [f]; rw [hm, hp, Real.cos_sub, Real.cos_add]; ring
  change (g ((i.1 : ℤ) + 1) - g ((i.1 : ℤ) - 1)) / 2 = (1 - Real.cos θ2) / 2 * Real.cos ψ
  have hg_diff : (g ((i.1 : ℤ) + 1) - g ((i.1 : ℤ) - 1)) / 2 =
      (2 * f (i.1 : ℤ) - (f ((i.1 : ℤ) - 2) + f ((i.1 : ℤ) + 2))) / 4 := by
    dsimp [g]; ring_nf
  have hfi : f (i.1 : ℤ) = Real.cos ψ := rfl
  rw [hg_diff, hfi, hcos_sum]
  ring

/-- Eigenvector matrix equation for `Matrix.centeredContinuityLaplacian`:
`L_{cont, N} * C_N = C_N * diagonal (centeredContinuityLaplacianEig N)`. -/
theorem centeredContinuityLaplacian_mul_dctTwoMatrix (N : ℕ) :
    centeredContinuityLaplacian N * dctTwoMatrix N =
      dctTwoMatrix N * diagonal (centeredContinuityLaplacianEig N) := by
  ext i k
  rw [Matrix.mul_apply, Matrix.mul_diagonal]
  let ck : ℝ := if k.1 = 0 then Real.sqrt (1 / (N : ℝ)) else Real.sqrt (2 / (N : ℝ))
  have hlhs : (∑ j : Fin N, centeredContinuityLaplacian N i j * dctTwoMatrix N j k) =
      ck * (centeredContinuityLaplacian N *ᵥ discreteCosineMode N k) i := by
    simp only [dctTwoMatrix_apply, mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp [ck]; ring
  rw [hlhs, mulVec_centeredContinuityLaplacian_discreteCosineMode, Pi.smul_apply, smul_eq_mul,
    dctTwoMatrix_apply]
  dsimp [ck]; ring

/-- **Exact DCT-II spectral diagonalization of `Matrix.centeredContinuityLaplacian`**:
`L_{cont, N} = C_N * diagonal (centeredContinuityLaplacianEig N) * C_Nᵀ`. -/
theorem centeredContinuityLaplacian_eq_dctTwoMatrix_mul_diagonal (N : ℕ) :
    centeredContinuityLaplacian N =
      dctTwoMatrix N * diagonal (centeredContinuityLaplacianEig N) * (dctTwoMatrix N)ᵀ := by
  calc centeredContinuityLaplacian N
      = centeredContinuityLaplacian N * (dctTwoMatrix N * (dctTwoMatrix N)ᵀ) := by
          rw [dctTwoMatrix_mul_transpose, Matrix.mul_one]
    _ = (centeredContinuityLaplacian N * dctTwoMatrix N) * (dctTwoMatrix N)ᵀ := by
          rw [Matrix.mul_assoc]
    _ = dctTwoMatrix N * diagonal (centeredContinuityLaplacianEig N) * (dctTwoMatrix N)ᵀ := by
          rw [centeredContinuityLaplacian_mul_dctTwoMatrix]

/-- For every `0 ≤ α`, the shifted continuity operator `1 + α • L_{cont, N}` is symmetric
positive definite. -/
theorem posDef_one_add_smul_centeredContinuityLaplacian (N : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    (1 + α • centeredContinuityLaplacian N).PosDef :=
  PosDef.one.add_posSemidef ((posSemidef_centeredContinuityLaplacian N).smul hα)

end CenteredContinuitySpectral

/-! ### 4. Two-Dimensional No-Flux Centered Divergence and Shifted SPD Operators -/

section CenteredDiv2D

/-- The 2D no-flux centered divergence matrix in the first (`x`) coordinate:
`centeredDivMatrix Nx ⊗ₖ 1`. -/
@[expose] noncomputable def centeredDivX (Nx Ny : ℕ) :
    Matrix (Fin Nx × Fin Ny) (Fin Nx × Fin Ny) ℝ :=
  centeredDivMatrix Nx ⊗ₖ (1 : Matrix (Fin Ny) (Fin Ny) ℝ)

/-- The 2D no-flux centered divergence matrix in the second (`y`) coordinate:
`1 ⊗ₖ centeredDivMatrix Ny`. -/
@[expose] noncomputable def centeredDivY (Nx Ny : ℕ) :
    Matrix (Fin Nx × Fin Ny) (Fin Nx × Fin Ny) ℝ :=
  (1 : Matrix (Fin Nx) (Fin Nx) ℝ) ⊗ₖ centeredDivMatrix Ny

/-- Definitional unfolding of `Matrix.centeredDivX`. -/
theorem centeredDivX_def (Nx Ny : ℕ) :
    centeredDivX Nx Ny = centeredDivMatrix Nx ⊗ₖ (1 : Matrix (Fin Ny) (Fin Ny) ℝ) :=
  rfl

/-- Definitional unfolding of `Matrix.centeredDivY`. -/
theorem centeredDivY_def (Nx Ny : ℕ) :
    centeredDivY Nx Ny = (1 : Matrix (Fin Nx) (Fin Nx) ℝ) ⊗ₖ centeredDivMatrix Ny :=
  rfl

/-- `D_x * D_xᵀ = L_{cont, Nx} ⊗ₖ 1`. -/
theorem centeredDivX_mul_transpose (Nx Ny : ℕ) :
    centeredDivX Nx Ny * (centeredDivX Nx Ny)ᵀ =
      centeredContinuityLaplacian Nx ⊗ₖ (1 : Matrix (Fin Ny) (Fin Ny) ℝ) := by
  rw [centeredDivX_def, ← kroneckerMap_transpose, ← mul_kronecker_mul, transpose_one,
    Matrix.mul_one, centeredContinuityLaplacian_def]

/-- `D_y * D_yᵀ = 1 ⊗ₖ L_{cont, Ny}`. -/
theorem centeredDivY_mul_transpose (Nx Ny : ℕ) :
    centeredDivY Nx Ny * (centeredDivY Nx Ny)ᵀ =
      (1 : Matrix (Fin Nx) (Fin Nx) ℝ) ⊗ₖ centeredContinuityLaplacian Ny := by
  rw [centeredDivY_def, ← kroneckerMap_transpose, ← mul_kronecker_mul, transpose_one,
    Matrix.mul_one, centeredContinuityLaplacian_def]

/-- **Exact 2D DCT-II orthogonal diagonalization of the anisotropic centered continuity Laplacian**:
`dx⁻² (L_{cont, Nx} ⊗ₖ I) + dy⁻² (I ⊗ₖ L_{cont, Ny})` equals
`(C_{Nx} ⊗ₖ C_{Ny}) * diagonal μ_{2D} * (C_{Nx} ⊗ₖ C_{Ny})ᵀ`. -/
theorem centeredContinuityLaplacian_kroneckerSum_eq_dctTwoMatrix_mul_diagonal
    (Nx Ny : ℕ) (dx dy : ℝ) :
    (dx ^ 2)⁻¹ • (centeredContinuityLaplacian Nx ⊗ₖ (1 : Matrix (Fin Ny) (Fin Ny) ℝ)) +
        (dy ^ 2)⁻¹ • ((1 : Matrix (Fin Nx) (Fin Nx) ℝ) ⊗ₖ centeredContinuityLaplacian Ny) =
      (dctTwoMatrix Nx ⊗ₖ dctTwoMatrix Ny) *
        diagonal (fun k : Fin Nx × Fin Ny ↦
          (dx ^ 2)⁻¹ * centeredContinuityLaplacianEig Nx k.1 +
            (dy ^ 2)⁻¹ * centeredContinuityLaplacianEig Ny k.2) *
        (dctTwoMatrix Nx ⊗ₖ dctTwoMatrix Ny)ᵀ :=
  kroneckerSum_eq_dctTwoMatrix_mul_diagonal
    (centeredContinuityLaplacian_eq_dctTwoMatrix_mul_diagonal Nx)
    (centeredContinuityLaplacian_eq_dctTwoMatrix_mul_diagonal Ny) dx dy

/-- Symmetric positive semidefiniteness of the 2D anisotropic centered continuity Laplacian. -/
theorem posSemidef_centeredContinuityLaplacian_kroneckerSum (Nx Ny : ℕ) (dx dy : ℝ) :
    ((dx ^ 2)⁻¹ • (centeredContinuityLaplacian Nx ⊗ₖ (1 : Matrix (Fin Ny) (Fin Ny) ℝ)) +
      (dy ^ 2)⁻¹ •
        ((1 : Matrix (Fin Nx) (Fin Nx) ℝ) ⊗ₖ centeredContinuityLaplacian Ny)).PosSemidef := by
  rw [centeredContinuityLaplacian_kroneckerSum_eq_dctTwoMatrix_mul_diagonal Nx Ny dx dy]
  exact posSemidef_dctTwo_kronecker_conj fun k ↦ add_nonneg
    (mul_nonneg (inv_nonneg.mpr (sq_nonneg dx)) (centeredContinuityLaplacianEig_nonneg Nx k.1))
    (mul_nonneg (inv_nonneg.mpr (sq_nonneg dy)) (centeredContinuityLaplacianEig_nonneg Ny k.2))

/-- For every `0 ≤ α`, the shifted 2D centered continuity operator
`1 + α • (dx⁻² (L_{cont, Nx} ⊗ₖ I) + dy⁻² (I ⊗ₖ L_{cont, Ny}))` is symmetric positive definite. -/
theorem posDef_one_add_smul_centeredContinuityLaplacian_kroneckerSum
    (Nx Ny : ℕ) (dx dy : ℝ) {α : ℝ} (hα : 0 ≤ α) :
    (1 + α • ((dx ^ 2)⁻¹ • (centeredContinuityLaplacian Nx ⊗ₖ (1 : Matrix (Fin Ny) (Fin Ny) ℝ)) +
      (dy ^ 2)⁻¹ •
        ((1 : Matrix (Fin Nx) (Fin Nx) ℝ) ⊗ₖ centeredContinuityLaplacian Ny))).PosDef :=
  PosDef.one.add_posSemidef
    ((posSemidef_centeredContinuityLaplacian_kroneckerSum Nx Ny dx dy).smul hα)

end CenteredDiv2D

/-! ### 5. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- On a single cell (`N = 1`), `centeredContinuityLaplacian 1 = 0`. -/
theorem centeredContinuityLaplacian_one : centeredContinuityLaplacian 1 = 0 := by
  rw [centeredContinuityLaplacian_def, centeredDivMatrix_one, Matrix.zero_mul]

/-- Exact spectral witness on `Fin 2`: eigenvalues `0` and `1` with orthogonal eigenvectors
`(1, 1)` and `(1, -1)`. -/
theorem centeredContinuityLaplacian_two_eigenpairs :
    centeredContinuityLaplacianEig 2 0 = 0 ∧
      centeredContinuityLaplacianEig 2 1 = 1 ∧
      centeredContinuityLaplacian 2 *ᵥ (![1, 1] : Fin 2 → ℝ) = 0 ∧
      centeredContinuityLaplacian 2 *ᵥ (![1, -1] : Fin 2 → ℝ) =
        (1 : ℝ) • (![1, -1] : Fin 2 → ℝ) := by
  refine ⟨centeredContinuityLaplacianEig_zero 2, ?_, ?_, ?_⟩
  · rw [centeredContinuityLaplacianEig_eq_half_one_sub_cos]
    rw [show 2 * ((1 : Fin 2).1 : ℝ) * Real.pi / ((2 : ℕ) : ℝ) = Real.pi by norm_num,
      Real.cos_pi]
    ring
  · have hconst : (![1, 1] : Fin 2 → ℝ) = Function.const (Fin 2) 1 := by
      ext i; fin_cases i <;> rfl
    rw [hconst]
    exact centeredContinuityLaplacian_mulVec_const_eq_zero 2 1
  · ext i
    fin_cases i <;>
      norm_num [centeredContinuityLaplacian_def, Matrix.mul_apply, mulVec, dotProduct,
        Fin.sum_univ_two, centeredDivMatrix_apply]

/-- Sharpness witness on `Fin 2`: `centeredContinuityLaplacian 2` is positive semidefinite
(`posSemidef_centeredContinuityLaplacian 2`) but NOT positive definite. -/
theorem not_posDef_centeredContinuityLaplacian_two :
    ¬ (centeredContinuityLaplacian 2).PosDef := by
  intro hpd
  have hne : (![1, 1] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by
    have hval := congrFun h0 0; norm_num at hval
  have hpos := hpd.dotProduct_mulVec_pos hne
  rw [centeredContinuityLaplacian_two_eigenpairs.2.2.1, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Complete explicit spectral witness on `Fin 3`: eigenvalues `(0, 3 / 4, 3 / 4)` with orthogonal
eigenvectors `(1, 1, 1)`, `(1, 0, -1)`, and `(1, -2, 1)`. -/
theorem centeredContinuityLaplacian_three_eigenpairs :
    centeredContinuityLaplacianEig 3 0 = 0 ∧
      centeredContinuityLaplacianEig 3 1 = 3 / 4 ∧
      centeredContinuityLaplacianEig 3 2 = 3 / 4 ∧
      centeredContinuityLaplacian 3 *ᵥ (![1, 0, -1] : Fin 3 → ℝ) =
        (3 / 4 : ℝ) • (![1, 0, -1] : Fin 3 → ℝ) ∧
      centeredContinuityLaplacian 3 *ᵥ (![1, -2, 1] : Fin 3 → ℝ) =
        (3 / 4 : ℝ) • (![1, -2, 1] : Fin 3 → ℝ) := by
  refine ⟨centeredContinuityLaplacianEig_zero 3, ?_, ?_, ?_, ?_⟩
  · rw [centeredContinuityLaplacianEig_eq_half_one_sub_cos]
    rw [show 2 * ((1 : Fin 3).1 : ℝ) * Real.pi / ((3 : ℕ) : ℝ) = Real.pi - Real.pi / 3 by
        norm_num; ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
    ring
  · rw [centeredContinuityLaplacianEig_eq_half_one_sub_cos]
    rw [show 2 * ((2 : Fin 3).1 : ℝ) * Real.pi / ((3 : ℕ) : ℝ) = Real.pi + Real.pi / 3 by
        norm_num; ring,
      Real.cos_add, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_three]
    ring
  · ext i
    fin_cases i <;>
      norm_num [centeredContinuityLaplacian_def, Matrix.mul_apply, mulVec, dotProduct,
        Fin.sum_univ_three, centeredDivMatrix_apply]
  · ext i
    fin_cases i <;>
      norm_num [centeredContinuityLaplacian_def, Matrix.mul_apply, mulVec, dotProduct,
        Fin.sum_univ_three, centeredDivMatrix_apply]

/-- Concrete 2D witness on `Fin 2 × Fin 2` with unit spacings `dx = dy = 1`: positive
definiteness of the shifted operator `1 + (L_{cont, 2} ⊗ₖ I + I ⊗ₖ L_{cont, 2})` and spectral
bounds `[0, 2]`. -/
theorem posDef_one_add_centeredContinuityLaplacian_kroneckerSum_two_two :
    (1 + (1 : ℝ) • (((1 : ℝ) ^ 2)⁻¹ •
        (centeredContinuityLaplacian 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) +
      ((1 : ℝ) ^ 2)⁻¹ •
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ centeredContinuityLaplacian 2))).PosDef ∧
      ((1 : ℝ) ^ 2)⁻¹ * centeredContinuityLaplacianEig 2 0 +
          ((1 : ℝ) ^ 2)⁻¹ * centeredContinuityLaplacianEig 2 0 = 0 ∧
      ((1 : ℝ) ^ 2)⁻¹ * centeredContinuityLaplacianEig 2 1 +
          ((1 : ℝ) ^ 2)⁻¹ * centeredContinuityLaplacianEig 2 1 = 2 := by
  refine ⟨posDef_one_add_smul_centeredContinuityLaplacian_kroneckerSum 2 2 1 1 zero_le_one, ?_, ?_⟩
  · rw [centeredContinuityLaplacianEig_zero]; norm_num
  · rw [centeredContinuityLaplacian_two_eigenpairs.2.1]; norm_num

end Witnesses

end Matrix
