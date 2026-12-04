/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.FiniteDifference.PeriodicLaplacian
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Algebra.Order.Star.Real

/-!
# Orthonormal DST-II Spectral Diagonalization of the 1D and 2D Finite-Volume Dirichlet Laplacian

This module develops the complete orthonormal Discrete Sine Transform Type II (DST-II) spectral
theory of the one-dimensional cell-centered finite-volume Dirichlet Laplacian
`Matrix.fvDirichletLaplacian N` (defined in
`PaperLib.NumericalAnalysis.FiniteDifference.PeriodicLaplacian`), together with its
two-dimensional anisotropic Kronecker-sum diagonalization and positive definiteness corollary,
and concrete spectral witnesses on `Fin 1`, `Fin 2`, and `Fin 3`. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Matrix.fvDirichletLaplacianEig`: exact `k`-th eigenvalue
  `4 sin²(((k + 1) π) / (2 N))` of `Matrix.fvDirichletLaplacian N`.
* `PaperLib.Matrix.discreteSineTwoMode`: unnormalized `k`-th discrete sine (DST-II) mode
  `j ↦ sin(((2 j + 1) (k + 1) π) / (2 N))`.
* `PaperLib.Matrix.dstTwoMatrix`: orthonormal `N × N` DST-II eigenvector matrix `S_N ∈ O(N)`.

## Main results

* `PaperLib.Matrix.fvDirichletLaplacianEig_eq_two_sub_two_cos`,
  `PaperLib.Matrix.fvDirichletLaplacianEig_pos`, `PaperLib.Matrix.fvDirichletLaplacianEig_le_four`,
  `PaperLib.Matrix.fvDirichletLaplacianEig_last`,
  `PaperLib.Matrix.strictMono_fvDirichletLaplacianEig`: cosine identity
  `2 - 2 cos(((k + 1) π) / N)`, strict positivity, sharp upper bound `≤ 4` attained at `k = N - 1`,
  and strict monotonicity.
* `PaperLib.Matrix.discreteSineTwoMode_last_mode`,
  `PaperLib.Matrix.mulVec_fvDirichletLaplacian_discreteSineTwoMode`,
  `PaperLib.Matrix.dotProduct_discreteSineTwoMode_self`,
  `PaperLib.Matrix.dotProduct_discreteSineTwoMode_eq_zero`: alternating Nyquist mode, exact
  eigenpair relation via ghost-cell antisymmetry, exact squared Euclidean norms (`N` at `k = N - 1`
  and `N / 2` otherwise), and mutual orthogonality.
* `PaperLib.Matrix.dstTwoMatrix_transpose_mul_self`,
  `PaperLib.Matrix.dstTwoMatrix_mul_transpose`,
  `PaperLib.Matrix.dstTwoMatrix_mem_orthogonalGroup`, `PaperLib.Matrix.isUnit_dstTwoMatrix`,
  `PaperLib.Matrix.dstTwoMatrix_inv`, `PaperLib.Matrix.fvDirichletLaplacian_mul_dstTwoMatrix`,
  `PaperLib.Matrix.fvDirichletLaplacian_eq_dstTwoMatrix_mul_diagonal`,
  `PaperLib.Matrix.dstTwoMatrix_zero_sq`, `PaperLib.Matrix.dstTwoMatrix_last_eq`:
  orthogonality `S_N ∈ O(N)`, exact spectral diagonalization `L_N = S_N * diagonal λ * S_Nᵀ`, and
  boundary-entry formulas.
* `PaperLib.Matrix.dstTwoMatrix_kronecker_transpose_mul_self`,
  `PaperLib.Matrix.dstTwoMatrix_kronecker_mul_transpose`,
  `PaperLib.Matrix.dstTwoMatrix_kronecker_mem_orthogonalGroup`,
  `PaperLib.Matrix.fvDirichletLaplacian_kroneckerSum_eq_dstTwoMatrix_mul_diagonal`,
  `PaperLib.Matrix.fvDirichletLaplacian_kroneckerSum_eig_pos`,
  `PaperLib.Matrix.posDef_fvDirichletLaplacian_kroneckerSum`: 2D anisotropic Kronecker-sum
  orthogonal diagonalization by `S_{Nx} ⊗ₖ S_{Ny}`, strict positivity of 2D eigenvalues, and
  symmetric positive definiteness.
* `PaperLib.Matrix.fvDirichletLaplacianEig_one_zero`, `PaperLib.Matrix.dstTwoMatrix_one`,
  `PaperLib.Matrix.fvDirichletLaplacianEig_two`,
  `PaperLib.Matrix.fvDirichletLaplacian_two_eigenpairs`,
  `PaperLib.Matrix.fvDirichletLaplacianEig_three`,
  `PaperLib.Matrix.fvDirichletLaplacian_three_eigenpairs`,
  `PaperLib.Matrix.posDef_fvDirichletLaplacian_kroneckerSum_two_two`: concrete non-vacuity and
  sharpness witnesses on `Fin 1`, `Fin 2`, `Fin 3`, and `Fin 2 × Fin 2`.

## References

* G. Strang, *The Discrete Cosine Transform*, SIAM Rev. **41** (1999), no. 1, 135–147,
  `doi:10.1137/s0036144598336745`.
* G. Plonka, D. Potts, G. Steidl, and M. Tasche, *Numerical Fourier Analysis*, Applied and
  Numerical Harmonic Analysis, Birkhäuser, Cham, 2018, `doi:10.1007/978-3-030-04306-3`.
* R. J. LeVeque, *Finite Difference Methods for Ordinary and Partial Differential Equations*,
  SIAM, Philadelphia, PA, 2007, `doi:10.1137/1.9780898717839`.

## Tags

discrete sine transform, DST-II, finite-volume Laplacian, spectral diagonalization, Kronecker sum
-/

public section

open Matrix
open scoped Kronecker

namespace PaperLib.Matrix

/-! ### 1. Exact Eigenvalues and Discrete Sine (DST-II) Modes -/

section EigenvaluesAndModes

/-- The `k`-th eigenvalue of the cell-centered 1D finite-volume Dirichlet Laplacian
`Matrix.fvDirichletLaplacian N`: `λ_k(L_N) = 4 sin²(((k + 1) π) / (2 N))`. -/
@[expose] noncomputable def fvDirichletLaplacianEig (N : ℕ) (k : Fin N) : ℝ :=
  4 * Real.sin (((k.1 + 1 : ℝ) * Real.pi) / (2 * (N : ℝ))) ^ 2

/-- Definitional unfolding of `PaperLib.Matrix.fvDirichletLaplacianEig`. -/
theorem fvDirichletLaplacianEig_def (N : ℕ) (k : Fin N) :
    fvDirichletLaplacianEig N k =
      4 * Real.sin (((k.1 + 1 : ℝ) * Real.pi) / (2 * (N : ℝ))) ^ 2 :=
  rfl

/-- Cosine form of `PaperLib.Matrix.fvDirichletLaplacianEig`:
`λ_k(L_N) = 2 - 2 cos(((k + 1) π) / N)`. -/
theorem fvDirichletLaplacianEig_eq_two_sub_two_cos (N : ℕ) (k : Fin N) :
    fvDirichletLaplacianEig N k =
      2 - 2 * Real.cos (((k.1 + 1 : ℝ) * Real.pi) / (N : ℝ)) := by
  rw [fvDirichletLaplacianEig_def]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt k.isLt).ne'
  have h2 : ((k.1 + 1 : ℝ) * Real.pi) / (N : ℝ) =
      2 * (((k.1 + 1 : ℝ) * Real.pi) / (2 * (N : ℝ))) := by
    field_simp
  rw [h2, Real.cos_two_mul, Real.cos_sq']; ring

/-- Every eigenvalue `fvDirichletLaplacianEig N k` is strictly positive for all `k : Fin N`. -/
theorem fvDirichletLaplacianEig_pos (N : ℕ) (k : Fin N) :
    0 < fvDirichletLaplacianEig N k := by
  rw [fvDirichletLaplacianEig_def]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt k.isLt)
  let α : ℝ := ((k.1 + 1 : ℝ) * Real.pi) / (2 * (N : ℝ))
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hα_lt_pi : α < Real.pi := by
    dsimp [α]
    rw [div_lt_iff₀ (by positivity)]
    have hk : (k.1 : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt k.isLt
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt_pi
  change 0 < 4 * Real.sin α ^ 2
  positivity

/-- Sharp spectral upper bound: every eigenvalue of `Matrix.fvDirichletLaplacian N` satisfies
`λ_k(L_N) ≤ 4`. -/
theorem fvDirichletLaplacianEig_le_four (N : ℕ) (k : Fin N) :
    fvDirichletLaplacianEig N k ≤ 4 := by
  rw [fvDirichletLaplacianEig_def]
  linarith [Real.sin_sq_le_one (((k.1 + 1 : ℝ) * Real.pi) / (2 * (N : ℝ)))]

/-- Sharpness at the highest mode: when `0 < N`, the last eigenvalue equals `4`. -/
theorem fvDirichletLaplacianEig_last {N : ℕ} (hN : 0 < N) :
    fvDirichletLaplacianEig N ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ = 4 := by
  rw [fvDirichletLaplacianEig_def]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
    rw [Nat.cast_sub hN, Nat.cast_one]; ring
  have harg : (((N - 1 : ℕ) : ℝ) + 1) * Real.pi / (2 * (N : ℝ)) = Real.pi / 2 := by
    rw [hcast]; field_simp
  change 4 * Real.sin ((((N - 1 : ℕ) : ℝ) + 1) * Real.pi / (2 * (N : ℝ))) ^ 2 = 4
  rw [harg, Real.sin_pi_div_two]
  norm_num

/-- The eigenvalues `k ↦ fvDirichletLaplacianEig N k` are strictly increasing on `Fin N`. -/
theorem strictMono_fvDirichletLaplacianEig (N : ℕ) :
    StrictMono (fvDirichletLaplacianEig N) := by
  intro k l hkl
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt l.isLt)
  let α : ℝ := ((k.1 + 1 : ℝ) * Real.pi) / (2 * (N : ℝ))
  let β : ℝ := ((l.1 + 1 : ℝ) * Real.pi) / (2 * (N : ℝ))
  have hα_nn : 0 ≤ α := by dsimp [α]; positivity
  have hα_lt_β : α < β := by
    dsimp [α, β]
    have hkl' : (k.1 : ℝ) + 1 < (l.1 : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ hkl
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hkl' Real.pi_pos) (by positivity)
  have hβ_le : β ≤ Real.pi / 2 := by
    dsimp [β]
    rw [div_le_div_iff₀ (by positivity) two_pos]
    have hl : (l.1 : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt l.isLt
    nlinarith [Real.pi_pos]
  have hsin_lt : Real.sin α < Real.sin β :=
    Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], (hα_lt_β.le.trans hβ_le)⟩
      ⟨by linarith [Real.pi_pos], hβ_le⟩ hα_lt_β
  have hsin_nn : 0 ≤ Real.sin α :=
    Real.sin_nonneg_of_nonneg_of_le_pi hα_nn (by linarith [hα_lt_β.le.trans hβ_le, Real.pi_pos])
  change 4 * Real.sin α ^ 2 < 4 * Real.sin β ^ 2
  nlinarith

/-- The `k`-th unnormalized **discrete sine (DST-II) mode** `s^{(k)} : Fin N → ℝ`, with `j`-th
component `sin(((2 j + 1) (k + 1) π) / (2 N))`. -/
@[expose] noncomputable def discreteSineTwoMode (N : ℕ) (k : Fin N) : Fin N → ℝ :=
  fun j ↦ Real.sin (((2 * (j.1 : ℝ) + 1) * (k.1 + 1 : ℝ) * Real.pi) / (2 * (N : ℝ)))

/-- Definitional unfolding of `PaperLib.Matrix.discreteSineTwoMode`. -/
theorem discreteSineTwoMode_def (N : ℕ) (k : Fin N) :
    discreteSineTwoMode N k =
      fun j ↦ Real.sin (((2 * (j.1 : ℝ) + 1) * (k.1 + 1 : ℝ) * Real.pi) / (2 * (N : ℝ))) :=
  rfl

/-- Component formula for `PaperLib.Matrix.discreteSineTwoMode`. -/
@[simp, grind =]
theorem discreteSineTwoMode_apply (N : ℕ) (k j : Fin N) :
    discreteSineTwoMode N k j =
      Real.sin (((2 * (j.1 : ℝ) + 1) * (k.1 + 1 : ℝ) * Real.pi) / (2 * (N : ℝ))) :=
  rfl

/-- At the highest frequency mode (`k.1 + 1 = N`), the DST-II mode is the alternating vector
`j ↦ (-1)^j`. -/
theorem discreteSineTwoMode_last_mode {N : ℕ} {k : Fin N} (hk : k.1 + 1 = N) (j : Fin N) :
    discreteSineTwoMode N k j = (-1 : ℝ) ^ j.1 := by
  rw [discreteSineTwoMode_apply]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt k.isLt).ne'
  have hk' : (k.1 : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hk
  have harg : ((2 * (j.1 : ℝ) + 1) * ((k.1 : ℝ) + 1) * Real.pi) / (2 * (N : ℝ)) =
      (j.1 : ℝ) * Real.pi + Real.pi / 2 := by
    rw [hk']; field_simp
  rw [harg, Real.sin_add, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, Real.sin_pi_div_two]
  ring

private lemma fvDirichletLaplacian_mulVec_of_antisymm {N : ℕ} (f : ℤ → ℝ)
    (hleft : f (-1) = -f 0) (hright : 0 < N → f (N : ℤ) = -f ((N : ℤ) - 1)) (i : Fin N) :
    (fvDirichletLaplacian N *ᵥ fun j ↦ f (j.1 : ℤ)) i =
      2 * f (i.1 : ℤ) - f ((i.1 : ℤ) - 1) - f ((i.1 : ℤ) + 1) := by
  by_cases h1 : N = 1
  · subst h1
    fin_cases i
    change (fvDirichletLaplacian 1 *ᵥ fun j : Fin 1 ↦ f (j.1 : ℤ)) 0 =
      2 * f 0 - f ((0 : ℤ) - 1) - f ((0 : ℤ) + 1)
    rw [fvDirichletLaplacian_one, mulVec, dotProduct, Fin.sum_univ_one]
    simp only [of_apply, Fin.val_zero, Nat.cast_zero, zero_sub, zero_add]
    have hr := hright one_pos
    simp only [Nat.cast_one, sub_self] at hr
    linarith
  · have hN2 : 2 ≤ N := by have := i.isLt; omega
    by_cases hi0 : i.1 = 0
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi_eq, fvDirichletLaplacian_mulVec_zero hN2]
      simp only [Nat.cast_zero, Nat.cast_one, zero_sub, zero_add]
      linarith
    · by_cases hiN : i.1 + 1 = N
      · have hi_eq : i = ⟨N - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hi_eq, fvDirichletLaplacian_mulVec_last hN2]
        have hcast1 : ((N - 1 : ℕ) : ℤ) - 1 = ((N - 2 : ℕ) : ℤ) := by omega
        have hcast2 : ((N - 1 : ℕ) : ℤ) + 1 = (N : ℤ) := by omega
        have hcast3 : (N : ℤ) - 1 = ((N - 1 : ℕ) : ℤ) := by omega
        have hr := hright (by omega)
        rw [hcast1, hcast2, hr, hcast3]
        ring
      · have hi0' : 0 < i.1 := Nat.pos_of_ne_zero hi0
        have hiN' : i.1 + 1 < N := by omega
        rw [fvDirichletLaplacian_mulVec_interior _ i hi0' hiN']
        have hcast1 : ((i.1 - 1 : ℕ) : ℤ) = (i.1 : ℤ) - 1 := by omega
        have hcast2 : ((i.1 + 1 : ℕ) : ℤ) = (i.1 : ℤ) + 1 := by omega
        rw [hcast1, hcast2]

/-- **Exact DST-II sine eigenpair of `Matrix.fvDirichletLaplacian`**:
`L_N *ᵥ s^{(k)} = λ_k(L_N) • s^{(k)}`. -/
theorem mulVec_fvDirichletLaplacian_discreteSineTwoMode (N : ℕ) (k : Fin N) :
    fvDirichletLaplacian N *ᵥ discreteSineTwoMode N k =
      fvDirichletLaplacianEig N k • discreteSineTwoMode N k := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt k.isLt).ne'
  let f : ℤ → ℝ :=
    fun r ↦ Real.sin (((2 * (r : ℝ) + 1) * (k.1 + 1 : ℝ) * Real.pi) / (2 * (N : ℝ)))
  have hleft : f (-1) = -f 0 := by
    dsimp [f]
    rw [show ((2 * ((-1 : ℤ) : ℝ) + 1) * (k.1 + 1 : ℝ) * Real.pi) / (2 * (N : ℝ)) =
        -(((2 * ((0 : ℤ) : ℝ) + 1) * (k.1 + 1 : ℝ) * Real.pi) / (2 * (N : ℝ))) by
      push_cast; ring, Real.sin_neg]
  have hright : 0 < N → f (N : ℤ) = -f ((N : ℤ) - 1) := fun _ ↦ by
    dsimp [f]
    let α : ℝ := ((k.1 + 1 : ℝ) * Real.pi) / (2 * (N : ℝ))
    have h1 : ((2 * ((N : ℤ) : ℝ) + 1) * (k.1 + 1 : ℝ) * Real.pi) / (2 * (N : ℝ)) =
        ((k.1 + 1 : ℕ) : ℝ) * Real.pi + α := by
      dsimp [α]; push_cast; field_simp
    have h2 : ((2 * (((N : ℤ) - 1 : ℤ) : ℝ) + 1) * (k.1 + 1 : ℝ) * Real.pi) / (2 * (N : ℝ)) =
        ((k.1 + 1 : ℕ) : ℝ) * Real.pi - α := by
      dsimp [α]; push_cast; field_simp; ring
    rw [h1, h2, Real.sin_add, Real.sin_sub, Real.sin_nat_mul_pi]; ring
  ext i
  have hmode : discreteSineTwoMode N k = fun j ↦ f (j.1 : ℤ) := by
    ext j; simp [f, discreteSineTwoMode_apply]
  rw [hmode, fvDirichletLaplacian_mulVec_of_antisymm f hleft hright i, Pi.smul_apply, smul_eq_mul,
    fvDirichletLaplacianEig_eq_two_sub_two_cos]
  let θ : ℝ := ((k.1 + 1 : ℝ) * Real.pi) / (N : ℝ)
  let ψ : ℝ := ((2 * (i.1 : ℝ) + 1) * (k.1 + 1 : ℝ) * Real.pi) / (2 * (N : ℝ))
  have hm : ((2 * (((i.1 : ℤ) - 1 : ℤ) : ℝ) + 1) * (k.1 + 1 : ℝ) * Real.pi) / (2 * (N : ℝ)) =
      ψ - θ := by
    dsimp [ψ, θ]; push_cast; field_simp; ring
  have hp : ((2 * (((i.1 : ℤ) + 1 : ℤ) : ℝ) + 1) * (k.1 + 1 : ℝ) * Real.pi) / (2 * (N : ℝ)) =
      ψ + θ := by
    dsimp [ψ, θ]; push_cast; field_simp; ring
  change 2 * Real.sin ψ - f ((i.1 : ℤ) - 1) - f ((i.1 : ℤ) + 1) =
    (2 - 2 * Real.cos θ) * Real.sin ψ
  dsimp [f]; rw [hm, hp, Real.sin_sub, Real.sin_add]; ring

private lemma sum_cos_odd_mul_succ_eq_zero {N : ℕ} {k : Fin N} (hk : k.1 + 1 ≠ N) :
    (∑ r ∈ Finset.range N,
      Real.cos ((2 * (r : ℝ) + 1) * (((k.1 + 1 : ℝ) * Real.pi) / (N : ℝ)))) = 0 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt k.isLt)
  let θ : ℝ := ((k.1 + 1 : ℝ) * Real.pi) / (N : ℝ)
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  have hθ_lt_pi : θ < Real.pi := by
    dsimp [θ]
    rw [div_lt_iff₀ hN_pos]
    have hk_lt : (k.1 : ℝ) + 1 < (N : ℝ) := by
      have hnat : k.1 + 1 < N := lt_of_le_of_ne (Nat.succ_le_of_lt k.isLt) hk
      exact_mod_cast hnat
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi
  let g : ℕ → ℝ := fun r ↦ Real.sin (2 * (r : ℝ) * θ)
  have hstep : ∀ r : ℕ,
      2 * Real.sin θ * Real.cos ((2 * (r : ℝ) + 1) * θ) = g (r + 1) - g r := fun r ↦ by
    dsimp [g]
    have h1 : 2 * ((r + 1 : ℕ) : ℝ) * θ = (2 * (r : ℝ) + 1) * θ + θ := by push_cast; ring
    have h2 : 2 * (r : ℝ) * θ = (2 * (r : ℝ) + 1) * θ - θ := by ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]; ring
  have htelesc : (2 * Real.sin θ) *
      (∑ r ∈ Finset.range N, Real.cos ((2 * (r : ℝ) + 1) * θ)) = g N - g 0 := by
    rw [Finset.mul_sum]
    calc ∑ r ∈ Finset.range N, 2 * Real.sin θ * Real.cos ((2 * (r : ℝ) + 1) * θ)
        = ∑ r ∈ Finset.range N, (g (r + 1) - g r) := Finset.sum_congr rfl fun r _ ↦ hstep r
      _ = g N - g 0 := Finset.sum_range_sub g N
  have hgN : g N = 0 := by
    dsimp [g, θ]
    have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
    have hmul : 2 * (N : ℝ) * (((k.1 + 1 : ℝ) * Real.pi) / (N : ℝ)) =
        ((2 * (k.1 + 1) : ℕ) : ℝ) * Real.pi := by push_cast; field_simp
    rw [hmul, Real.sin_nat_mul_pi]
  have hmul0 : (2 * Real.sin θ) *
      (∑ r ∈ Finset.range N, Real.cos ((2 * (r : ℝ) + 1) * θ)) = (2 * Real.sin θ) * 0 := by
    rw [htelesc, hgN]; simp [g]
  exact mul_left_cancel₀ (by positivity : (2 : ℝ) * Real.sin θ ≠ 0) hmul0

/-- **Exact squared Euclidean norm of every DST-II mode**:
`s^{(k)} ⬝ᵥ s^{(k)} = N` if `k + 1 = N`, and `N / 2` otherwise. -/
theorem dotProduct_discreteSineTwoMode_self (N : ℕ) (k : Fin N) :
    dotProduct (discreteSineTwoMode N k) (discreteSineTwoMode N k) =
      if k.1 + 1 = N then (N : ℝ) else (N : ℝ) / 2 := by
  split_ifs with hk
  · rw [dotProduct]
    have hterm : ∀ j : Fin N,
        discreteSineTwoMode N k j * discreteSineTwoMode N k j = 1 := fun j ↦ by
      rw [discreteSineTwoMode_last_mode hk j, ← sq, ← pow_mul, mul_comm, pow_mul]
      norm_num
    simp_rw [hterm]
    simp
  · have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt k.isLt).ne'
    let θ : ℝ := ((k.1 + 1 : ℝ) * Real.pi) / (N : ℝ)
    have hterm : ∀ j : Fin N,
        discreteSineTwoMode N k j * discreteSineTwoMode N k j =
          (1 - Real.cos ((2 * (j.1 : ℝ) + 1) * θ)) * (2 : ℝ)⁻¹ := fun j ↦ by
      have harg : (2 * (j.1 : ℝ) + 1) * θ =
          2 * (((2 * (j.1 : ℝ) + 1) * (k.1 + 1 : ℝ) * Real.pi) / (2 * (N : ℝ))) := by
        dsimp [θ]; field_simp
      simp only [discreteSineTwoMode_apply, ← sq]
      rw [harg, Real.cos_two_mul, Real.cos_sq']; ring
    rw [dotProduct]
    simp_rw [hterm, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hcos : (∑ j : Fin N, Real.cos ((2 * (j.1 : ℝ) + 1) * θ)) = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun r ↦ Real.cos ((2 * (r : ℝ) + 1) * θ))]
      exact sum_cos_odd_mul_succ_eq_zero hk
    rw [hcos, sub_zero, ← div_eq_mul_inv]

/-- **Mutual orthogonality of distinct DST-II modes**:
`s^{(k)} ⬝ᵥ s^{(l)} = 0` whenever `k ≠ l`. -/
theorem dotProduct_discreteSineTwoMode_eq_zero {N : ℕ} {k l : Fin N} (hkl : k ≠ l) :
    dotProduct (discreteSineTwoMode N k) (discreteSineTwoMode N l) = 0 := by
  have hsym := (isSymm_fvDirichletLaplacian N).dotProduct_mulVec_comm
    (x := discreteSineTwoMode N k) (y := discreteSineTwoMode N l)
  rw [mulVec_fvDirichletLaplacian_discreteSineTwoMode,
    mulVec_fvDirichletLaplacian_discreteSineTwoMode,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    dotProduct_comm (discreteSineTwoMode N l)] at hsym
  have hsub :
      (fvDirichletLaplacianEig N l - fvDirichletLaplacianEig N k) *
        dotProduct (discreteSineTwoMode N k) (discreteSineTwoMode N l) = 0 := by linarith
  have hne : fvDirichletLaplacianEig N l - fvDirichletLaplacianEig N k ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hkl ((strictMono_fvDirichletLaplacianEig N).injective h).symm
  exact (mul_eq_zero.mp hsub).resolve_left hne

end EigenvaluesAndModes

/-! ### 2. Orthonormal DST-II Matrix and Spectral Diagonalization -/

section DSTTwo

/-- The `N × N` orthonormal Discrete Sine Transform Type II (DST-II) eigenvector matrix `S_N`,
with column `k` equal to `√(1 / N) • s^{(N-1)}` when `k + 1 = N` and `√(2 / N) • s^{(k)}`
otherwise. -/
@[expose] noncomputable def dstTwoMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun j k ↦
    (if k.1 + 1 = N then Real.sqrt (1 / (N : ℝ)) else Real.sqrt (2 / (N : ℝ))) *
      discreteSineTwoMode N k j

/-- Definitional unfolding of `PaperLib.Matrix.dstTwoMatrix`. -/
theorem dstTwoMatrix_def (N : ℕ) :
    dstTwoMatrix N =
      Matrix.of fun j k ↦
        (if k.1 + 1 = N then Real.sqrt (1 / (N : ℝ)) else Real.sqrt (2 / (N : ℝ))) *
          discreteSineTwoMode N k j :=
  rfl

/-- Entry formula for `PaperLib.Matrix.dstTwoMatrix`. -/
@[simp, grind =]
theorem dstTwoMatrix_apply (N : ℕ) (j k : Fin N) :
    dstTwoMatrix N j k =
      (if k.1 + 1 = N then Real.sqrt (1 / (N : ℝ)) else Real.sqrt (2 / (N : ℝ))) *
        discreteSineTwoMode N k j :=
  rfl

/-- Column orthonormality of the DST-II matrix: `S_Nᵀ * S_N = 1`. -/
@[simp]
theorem dstTwoMatrix_transpose_mul_self (N : ℕ) : (dstTwoMatrix N)ᵀ * dstTwoMatrix N = 1 := by
  ext k l
  rw [Matrix.mul_apply, Matrix.one_apply]
  let c : Fin N → ℝ :=
    fun m ↦ if m.1 + 1 = N then Real.sqrt (1 / (N : ℝ)) else Real.sqrt (2 / (N : ℝ))
  have hsum : (∑ j : Fin N, (dstTwoMatrix N)ᵀ k j * dstTwoMatrix N j l) =
      (c k * c l) * dotProduct (discreteSineTwoMode N k) (discreteSineTwoMode N l) := by
    simp only [transpose_apply, dstTwoMatrix_apply, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp [c]; ring
  rw [hsum]
  split_ifs with hkl
  · subst hkl
    rw [dotProduct_discreteSineTwoMode_self]
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt k.isLt).ne'
    dsimp [c]
    split_ifs with hk
    · rw [Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))]; field_simp
    · rw [Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2 / (N : ℝ))]; field_simp
  · rw [dotProduct_discreteSineTwoMode_eq_zero hkl, mul_zero]

/-- Row orthonormality of the DST-II matrix: `S_N * S_Nᵀ = 1`. -/
@[simp]
theorem dstTwoMatrix_mul_transpose (N : ℕ) : dstTwoMatrix N * (dstTwoMatrix N)ᵀ = 1 := by
  rw [mul_eq_one_comm]
  exact dstTwoMatrix_transpose_mul_self N

/-- `PaperLib.Matrix.dstTwoMatrix N` belongs to the real orthogonal group `O(N)`. -/
theorem dstTwoMatrix_mem_orthogonalGroup (N : ℕ) :
    dstTwoMatrix N ∈ orthogonalGroup (Fin N) ℝ := by
  rw [mem_orthogonalGroup_iff]
  exact dstTwoMatrix_mul_transpose N

/-- `PaperLib.Matrix.dstTwoMatrix N` is invertible (`IsUnit`). -/
theorem isUnit_dstTwoMatrix (N : ℕ) : IsUnit (dstTwoMatrix N) :=
  ⟨⟨dstTwoMatrix N, (dstTwoMatrix N)ᵀ,
    dstTwoMatrix_mul_transpose N, dstTwoMatrix_transpose_mul_self N⟩, rfl⟩

/-- The inverse of `PaperLib.Matrix.dstTwoMatrix N` equals its transpose. -/
@[simp]
theorem dstTwoMatrix_inv (N : ℕ) : (dstTwoMatrix N)⁻¹ = (dstTwoMatrix N)ᵀ :=
  inv_eq_right_inv (dstTwoMatrix_mul_transpose N)

/-- Eigenvector matrix equation for the cell-centered 1D finite-volume Dirichlet Laplacian:
`L_N * S_N = S_N * diagonal (fvDirichletLaplacianEig N)`. -/
theorem fvDirichletLaplacian_mul_dstTwoMatrix (N : ℕ) :
    fvDirichletLaplacian N * dstTwoMatrix N =
      dstTwoMatrix N * diagonal (fvDirichletLaplacianEig N) := by
  ext i k
  rw [Matrix.mul_apply, Matrix.mul_diagonal]
  let ck : ℝ := if k.1 + 1 = N then Real.sqrt (1 / (N : ℝ)) else Real.sqrt (2 / (N : ℝ))
  have hlhs : (∑ j : Fin N, fvDirichletLaplacian N i j * dstTwoMatrix N j k) =
      ck * (fvDirichletLaplacian N *ᵥ discreteSineTwoMode N k) i := by
    simp only [dstTwoMatrix_apply, mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp [ck]; ring
  rw [hlhs, mulVec_fvDirichletLaplacian_discreteSineTwoMode, Pi.smul_apply, smul_eq_mul,
    dstTwoMatrix_apply]
  dsimp [ck]; ring

/-- **Exact DST-II spectral diagonalization of `Matrix.fvDirichletLaplacian`**:
`L_N = S_N * diagonal (fvDirichletLaplacianEig N) * S_Nᵀ`. -/
theorem fvDirichletLaplacian_eq_dstTwoMatrix_mul_diagonal (N : ℕ) :
    fvDirichletLaplacian N =
      dstTwoMatrix N * diagonal (fvDirichletLaplacianEig N) * (dstTwoMatrix N)ᵀ := by
  calc fvDirichletLaplacian N
      = fvDirichletLaplacian N * (dstTwoMatrix N * (dstTwoMatrix N)ᵀ) := by
          rw [dstTwoMatrix_mul_transpose, Matrix.mul_one]
    _ = (fvDirichletLaplacian N * dstTwoMatrix N) * (dstTwoMatrix N)ᵀ := by rw [Matrix.mul_assoc]
    _ = dstTwoMatrix N * diagonal (fvDirichletLaplacianEig N) * (dstTwoMatrix N)ᵀ := by
          rw [fvDirichletLaplacian_mul_dstTwoMatrix]

/-- Squared first-row (left-boundary) entry formula for `PaperLib.Matrix.dstTwoMatrix`:
`(S_N)_{0,k}² = 1 / N` when `k + 1 = N`, and `(2 / N) sin²(((k + 1) π) / (2 N))` otherwise. -/
theorem dstTwoMatrix_zero_sq (N : ℕ) [NeZero N] (k : Fin N) :
    (dstTwoMatrix N 0 k) ^ 2 =
      if k.1 + 1 = N then 1 / (N : ℝ)
      else (2 / (N : ℝ)) * Real.sin (((k.1 + 1 : ℝ) * Real.pi) / (2 * (N : ℝ))) ^ 2 := by
  split_ifs with hk
  · rw [dstTwoMatrix_apply, ite_eq_left hk, discreteSineTwoMode_last_mode hk, Fin.val_zero,
      pow_zero, mul_one, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))]
  · simp only [dstTwoMatrix_apply, hk, ↓reduceIte, discreteSineTwoMode_apply, Fin.val_zero,
      Nat.cast_zero, mul_zero, zero_add, one_mul, mul_pow,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 / (N : ℝ))]

/-- Right-boundary parity relation for `PaperLib.Matrix.dstTwoMatrix`:
`(S_N)_{N-1, k} = (-1)^k (S_N)_{0, k}`. -/
theorem dstTwoMatrix_last_eq (N : ℕ) (k : Fin N) :
    dstTwoMatrix N ⟨N - 1, Nat.sub_lt (Nat.zero_lt_of_lt k.isLt) zero_lt_one⟩ k =
      (-1 : ℝ) ^ k.1 * dstTwoMatrix N ⟨0, Nat.zero_lt_of_lt k.isLt⟩ k := by
  have hN_pos : 0 < N := Nat.zero_lt_of_lt k.isLt
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub hN_pos, Nat.cast_one]
  simp only [dstTwoMatrix_apply, discreteSineTwoMode_apply, hcast, Nat.cast_zero, mul_zero,
    zero_add, one_mul]
  have harg : ((2 * ((N : ℝ) - 1) + 1) * (k.1 + 1 : ℝ) * Real.pi) / (2 * (N : ℝ)) =
      ((k.1 + 1 : ℕ) : ℝ) * Real.pi - ((k.1 + 1 : ℝ) * Real.pi) / (2 * (N : ℝ)) := by
    push_cast; field_simp; ring
  rw [harg, Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, pow_succ]
  ring

end DSTTwo

/-! ### 3. Two-Dimensional Anisotropic Kronecker-Sum Diagonalization and Positive Definiteness -/

section Kronecker2D

/-- Column orthonormality of the 2D tensor-product DST-II matrix
`(S_{Nx} ⊗ₖ S_{Ny})ᵀ * (S_{Nx} ⊗ₖ S_{Ny}) = 1`. -/
@[simp]
theorem dstTwoMatrix_kronecker_transpose_mul_self (Nx Ny : ℕ) :
    (dstTwoMatrix Nx ⊗ₖ dstTwoMatrix Ny)ᵀ * (dstTwoMatrix Nx ⊗ₖ dstTwoMatrix Ny) = 1 := by
  rw [← kroneckerMap_transpose, ← mul_kronecker_mul, dstTwoMatrix_transpose_mul_self,
    dstTwoMatrix_transpose_mul_self, one_kronecker_one]

/-- Row orthonormality of the 2D tensor-product DST-II matrix
`(S_{Nx} ⊗ₖ S_{Ny}) * (S_{Nx} ⊗ₖ S_{Ny})ᵀ = 1`. -/
@[simp]
theorem dstTwoMatrix_kronecker_mul_transpose (Nx Ny : ℕ) :
    (dstTwoMatrix Nx ⊗ₖ dstTwoMatrix Ny) * (dstTwoMatrix Nx ⊗ₖ dstTwoMatrix Ny)ᵀ = 1 := by
  rw [← kroneckerMap_transpose, ← mul_kronecker_mul, dstTwoMatrix_mul_transpose,
    dstTwoMatrix_mul_transpose, one_kronecker_one]

/-- The 2D tensor-product DST-II matrix `S_{Nx} ⊗ₖ S_{Ny}` belongs to the real orthogonal group
`O(Fin Nx × Fin Ny)`. -/
theorem dstTwoMatrix_kronecker_mem_orthogonalGroup (Nx Ny : ℕ) :
    dstTwoMatrix Nx ⊗ₖ dstTwoMatrix Ny ∈ orthogonalGroup (Fin Nx × Fin Ny) ℝ := by
  rw [mem_orthogonalGroup_iff]
  exact dstTwoMatrix_kronecker_mul_transpose Nx Ny

/-- **Exact 2D DST-II orthogonal diagonalization of the anisotropic cell-centered finite-volume
Dirichlet Laplacian**:
`dx⁻² (L_{Nx} ⊗ₖ I) + dy⁻² (I ⊗ₖ L_{Ny})` equals
`(S_{Nx} ⊗ₖ S_{Ny}) * diagonal λ_{2D} * (S_{Nx} ⊗ₖ S_{Ny})ᵀ`. -/
theorem fvDirichletLaplacian_kroneckerSum_eq_dstTwoMatrix_mul_diagonal
    (Nx Ny : ℕ) (dx dy : ℝ) :
    (dx ^ 2)⁻¹ • (fvDirichletLaplacian Nx ⊗ₖ (1 : Matrix (Fin Ny) (Fin Ny) ℝ)) +
        (dy ^ 2)⁻¹ • ((1 : Matrix (Fin Nx) (Fin Nx) ℝ) ⊗ₖ fvDirichletLaplacian Ny) =
      (dstTwoMatrix Nx ⊗ₖ dstTwoMatrix Ny) *
        diagonal (fun k : Fin Nx × Fin Ny ↦
          (dx ^ 2)⁻¹ * fvDirichletLaplacianEig Nx k.1 +
            (dy ^ 2)⁻¹ * fvDirichletLaplacianEig Ny k.2) *
        (dstTwoMatrix Nx ⊗ₖ dstTwoMatrix Ny)ᵀ := by
  let Dx := diagonal (fvDirichletLaplacianEig Nx)
  let Dy := diagonal (fvDirichletLaplacianEig Ny)
  have hx : fvDirichletLaplacian Nx ⊗ₖ (1 : Matrix (Fin Ny) (Fin Ny) ℝ) =
      (dstTwoMatrix Nx ⊗ₖ dstTwoMatrix Ny) * (Dx ⊗ₖ 1) *
        (dstTwoMatrix Nx ⊗ₖ dstTwoMatrix Ny)ᵀ := by
    rw [← kroneckerMap_transpose, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.mul_one, dstTwoMatrix_mul_transpose,
      ← fvDirichletLaplacian_eq_dstTwoMatrix_mul_diagonal]
  have hy : (1 : Matrix (Fin Nx) (Fin Nx) ℝ) ⊗ₖ fvDirichletLaplacian Ny =
      (dstTwoMatrix Nx ⊗ₖ dstTwoMatrix Ny) * (1 ⊗ₖ Dy) *
        (dstTwoMatrix Nx ⊗ₖ dstTwoMatrix Ny)ᵀ := by
    rw [← kroneckerMap_transpose, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.mul_one, dstTwoMatrix_mul_transpose,
      ← fvDirichletLaplacian_eq_dstTwoMatrix_mul_diagonal]
  have hdiag : (dx ^ 2)⁻¹ • (Dx ⊗ₖ (1 : Matrix (Fin Ny) (Fin Ny) ℝ)) +
      (dy ^ 2)⁻¹ • ((1 : Matrix (Fin Nx) (Fin Nx) ℝ) ⊗ₖ Dy) =
      diagonal (fun k : Fin Nx × Fin Ny ↦
        (dx ^ 2)⁻¹ * fvDirichletLaplacianEig Nx k.1 +
          (dy ^ 2)⁻¹ * fvDirichletLaplacianEig Ny k.2) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, kronecker_apply,
      diagonal_apply, Matrix.one_apply, Prod.mk.injEq, Dx, Dy]
    split_ifs <;> simp_all
  rw [hx, hy, ← hdiag]
  simp only [Matrix.mul_add, Matrix.add_mul, smul_mul_assoc, mul_smul_comm]

/-- Every eigenvalue of the 2D anisotropic cell-centered finite-volume Dirichlet Laplacian is
strictly positive whenever `0 < dx` and `0 < dy`. -/
theorem fvDirichletLaplacian_kroneckerSum_eig_pos {Nx Ny : ℕ} {dx dy : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (k : Fin Nx × Fin Ny) :
    0 < (dx ^ 2)⁻¹ * fvDirichletLaplacianEig Nx k.1 +
      (dy ^ 2)⁻¹ * fvDirichletLaplacianEig Ny k.2 :=
  add_pos
    (mul_pos (inv_pos.mpr (sq_pos_of_pos hdx)) (fvDirichletLaplacianEig_pos Nx k.1))
    (mul_pos (inv_pos.mpr (sq_pos_of_pos hdy)) (fvDirichletLaplacianEig_pos Ny k.2))

/-- **Positive definiteness of the 2D anisotropic cell-centered finite-volume Dirichlet Laplacian**
via its orthonormal DST-II Kronecker diagonalization. -/
theorem posDef_fvDirichletLaplacian_kroneckerSum (Nx Ny : ℕ) {dx dy : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) :
    ((dx ^ 2)⁻¹ • (fvDirichletLaplacian Nx ⊗ₖ (1 : Matrix (Fin Ny) (Fin Ny) ℝ)) +
      (dy ^ 2)⁻¹ • ((1 : Matrix (Fin Nx) (Fin Nx) ℝ) ⊗ₖ fvDirichletLaplacian Ny)).PosDef := by
  rw [fvDirichletLaplacian_kroneckerSum_eq_dstTwoMatrix_mul_diagonal Nx Ny dx dy]
  have hinj : Function.Injective (dstTwoMatrix Nx ⊗ₖ dstTwoMatrix Ny)ᵀ.mulVec := by
    intro u v huv
    have hmul := congrArg (dstTwoMatrix Nx ⊗ₖ dstTwoMatrix Ny).mulVec huv
    rwa [mulVec_mulVec, mulVec_mulVec, dstTwoMatrix_kronecker_mul_transpose, one_mulVec,
      one_mulVec] at hmul
  have hpd := (PosDef.diagonal (fvDirichletLaplacian_kroneckerSum_eig_pos (Nx := Nx) (Ny := Ny)
    hdx hdy)).conjTranspose_mul_mul_same hinj
  simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using hpd

end Kronecker2D

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses on `Fin 1`, `Fin 2`, and `Fin 3` -/

section Witnesses

/-- Exact eigenvalue on a single cell (`N = 1`): `fvDirichletLaplacianEig 1 0 = 4`. -/
theorem fvDirichletLaplacianEig_one_zero : fvDirichletLaplacianEig 1 0 = 4 :=
  fvDirichletLaplacianEig_last one_pos

/-- On a single cell (`N = 1`), the orthonormal DST-II matrix is the `1 × 1` identity. -/
theorem dstTwoMatrix_one : dstTwoMatrix 1 = 1 := by
  ext i j
  fin_cases i
  fin_cases j
  rw [dstTwoMatrix_apply, ite_eq_left rfl, discreteSineTwoMode_last_mode rfl]
  simp

/-- Exact eigenvalues on `Fin 2`: `λ_0 = 2` and `λ_1 = 4`. -/
theorem fvDirichletLaplacianEig_two :
    fvDirichletLaplacianEig 2 0 = 2 ∧ fvDirichletLaplacianEig 2 1 = 4 := by
  refine ⟨?_, fvDirichletLaplacianEig_last (by omega)⟩
  rw [fvDirichletLaplacianEig_eq_two_sub_two_cos]
  have harg : ((((0 : Fin 2).1 : ℝ) + 1) * Real.pi) / ((2 : ℕ) : ℝ) = Real.pi / 2 := by norm_num
  rw [harg, Real.cos_pi_div_two]
  ring

/-- Complete explicit orthogonal eigenbasis witness on `Fin 2`: `(1, 1)` with eigenvalue `2` and
`(1, -1)` with eigenvalue `4`. -/
theorem fvDirichletLaplacian_two_eigenpairs :
    fvDirichletLaplacian 2 *ᵥ (![1, 1] : Fin 2 → ℝ) = (2 : ℝ) • (![1, 1] : Fin 2 → ℝ) ∧
      fvDirichletLaplacian 2 *ᵥ (![1, -1] : Fin 2 → ℝ) = (4 : ℝ) • (![1, -1] : Fin 2 → ℝ) ∧
      dotProduct (![1, 1] : Fin 2 → ℝ) (![1, -1] : Fin 2 → ℝ) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i
    fin_cases i <;>
      norm_num [mulVec, dotProduct, Fin.sum_univ_two, fvDirichletLaplacian_apply]
  · ext i
    fin_cases i <;>
      norm_num [mulVec, dotProduct, Fin.sum_univ_two, fvDirichletLaplacian_apply]
  · simp [dotProduct, Fin.sum_univ_two]

/-- Exact eigenvalues on `Fin 3`: `λ_0 = 1`, `λ_1 = 3`, and `λ_2 = 4`. -/
theorem fvDirichletLaplacianEig_three :
    fvDirichletLaplacianEig 3 0 = 1 ∧
      fvDirichletLaplacianEig 3 1 = 3 ∧
      fvDirichletLaplacianEig 3 2 = 4 := by
  refine ⟨?_, ?_, fvDirichletLaplacianEig_last (by omega)⟩
  · rw [fvDirichletLaplacianEig_eq_two_sub_two_cos]
    have harg : ((((0 : Fin 3).1 : ℝ) + 1) * Real.pi) / ((3 : ℕ) : ℝ) = Real.pi / 3 := by
      norm_num
    rw [harg, Real.cos_pi_div_three]; ring
  · rw [fvDirichletLaplacianEig_eq_two_sub_two_cos]
    have harg : ((((1 : Fin 3).1 : ℝ) + 1) * Real.pi) / ((3 : ℕ) : ℝ) =
        Real.pi - Real.pi / 3 := by
      norm_num; ring
    rw [harg, Real.cos_pi_sub, Real.cos_pi_div_three]; ring

/-- Complete explicit eigenpair witness on `Fin 3`: `(1, 2, 1)` with eigenvalue `1`, `(1, 0, -1)`
with eigenvalue `3`, and `(1, -1, 1)` with eigenvalue `4`. -/
theorem fvDirichletLaplacian_three_eigenpairs :
    fvDirichletLaplacian 3 *ᵥ (![1, 2, 1] : Fin 3 → ℝ) = (1 : ℝ) • (![1, 2, 1] : Fin 3 → ℝ) ∧
      fvDirichletLaplacian 3 *ᵥ (![1, 0, -1] : Fin 3 → ℝ) =
        (3 : ℝ) • (![1, 0, -1] : Fin 3 → ℝ) ∧
      fvDirichletLaplacian 3 *ᵥ (![1, -1, 1] : Fin 3 → ℝ) =
        (4 : ℝ) • (![1, -1, 1] : Fin 3 → ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i
    fin_cases i <;>
      norm_num [mulVec, dotProduct, Fin.sum_univ_three, fvDirichletLaplacian_apply]
  · ext i
    fin_cases i <;>
      norm_num [mulVec, dotProduct, Fin.sum_univ_three, fvDirichletLaplacian_apply]
  · ext i
    fin_cases i <;>
      norm_num [mulVec, dotProduct, Fin.sum_univ_three, fvDirichletLaplacian_apply]

/-- Concrete 2D witness on `Fin 2 × Fin 2` with unit grid spacings `dx = dy = 1`: positive
definiteness together with extremal 2D eigenvalues `4` and `8`. -/
theorem posDef_fvDirichletLaplacian_kroneckerSum_two_two :
    (((1 : ℝ) ^ 2)⁻¹ • (fvDirichletLaplacian 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) +
        ((1 : ℝ) ^ 2)⁻¹ • ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ fvDirichletLaplacian 2)).PosDef ∧
      ((1 : ℝ) ^ 2)⁻¹ * fvDirichletLaplacianEig 2 0 +
          ((1 : ℝ) ^ 2)⁻¹ * fvDirichletLaplacianEig 2 0 = 4 ∧
      ((1 : ℝ) ^ 2)⁻¹ * fvDirichletLaplacianEig 2 1 +
          ((1 : ℝ) ^ 2)⁻¹ * fvDirichletLaplacianEig 2 1 = 8 := by
  refine ⟨posDef_fvDirichletLaplacian_kroneckerSum 2 2 one_pos one_pos, ?_, ?_⟩
  · rw [fvDirichletLaplacianEig_two.1]; norm_num
  · rw [fvDirichletLaplacianEig_two.2]; norm_num

end Witnesses

end PaperLib.Matrix
