module

public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Normed.NeumannExpansion
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Lp.Reindex

/-!
# Fourth-Order Compact Finite-Difference Laplacians, Peano Remainders, and Bilateral Inverse Norms

This module develops the spectral, variational, approximation-theoretic, and operator-theoretic
theory of fourth-order compact (Numerov) finite-difference discretizations of the 1D Laplacian
under standard Lean axioms:

1. **Finite-grid 1D compact averaging and compact Dirichlet Laplacian (`namespace Matrix`)**:
   the Numerov tridiagonal stencil `Matrix.compactAvgMatrix m = 1 - (1 / 12) • T_m`, its exact
   DST-I eigenvalues `Matrix.compactAvgEig m k ∈ (2 / 3, 1)` and orthogonal diagonalization,
   Sun's spectral energy and `ℓ²` norm equivalences, and the fourth-order compact negative
   Dirichlet Laplacian `Matrix.compactNegLaplacian1D m h` together with its inverse factorization,
   sharp `h² / 6` coercivity bound, and Young interpolation inequality.
2. **Exact `C⁶` Peano-kernel remainder (`namespace NumericalAnalysis`)**:
   the nonnegative Numerov Peano kernel `NumericalAnalysis.compactSecondDiffWeight` of total mass
   `3 / 4`, the exact integral remainder identity for closed-interval `ContDiffOn` functions and
   global `ContDiff` functions, and the sharp `h⁴ / 240` truncation bound.
3. **Bilateral `ℓ²(ℤ)` compact averaging (`namespace lp`, `namespace NumericalAnalysis`)**:
   the isometric bilateral shift `lp.bilateralShift`, the bounded self-adjoint compact averaging
   operator `NumericalAnalysis.compactAvgBilateralCLM` and Banach-algebra topological linear
   equivalence `NumericalAnalysis.compactAvgBilateralEquiv`, and the exact inverse operator norm
   `‖(compactAvgBilateralEquiv.symm : ℓ²(ℤ) →L[ℝ] ℓ²(ℤ))‖ = 3 / 2`.

## Main declarations

* `Matrix.compactAvgMatrix`, `Matrix.compactAvgEig`, `Matrix.compactAvgEig_eq_five_add_cos`,
  `Matrix.two_thirds_lt_compactAvgEig`, `Matrix.compactAvgEig_lt_one`,
  `Matrix.compactAvgMatrix_eq_dstOneMatrix_mul_diagonal`, `Matrix.posDef_compactAvgMatrix`,
  `Matrix.compactAvgMatrix_inv_eq_dstOneMatrix_mul_diagonal`.
* `Matrix.two_thirds_mul_dotProduct_dirichletLaplacian1D_le`,
  `Matrix.dotProduct_compactAvgMatrix_dirichletLaplacian1D_le`,
  `Matrix.four_ninths_mul_dotProduct_le_compactAvgMatrix`,
  `Matrix.one_third_mul_dotProduct_le_compactAvgMatrix`,
  `Matrix.dotProduct_compactAvgMatrix_mulVec_le`,
  `Matrix.dotProduct_compactAvgMatrix_inv_mulVec_le`.
* `Matrix.compactNegLaplacian1D`, `Matrix.compactLaplacian1D`,
  `Matrix.compactNegLaplacian1D_eq_dstOneMatrix_mul_diagonal`,
  `Matrix.posSemidef_compactNegLaplacian1D`, `Matrix.posDef_compactNegLaplacian1D`,
  `Matrix.compactNegLaplacian1D_inv_eq`,
  `Matrix.compactNegLaplacian1D_inv_eq_dstOneMatrix_mul_diagonal`,
  `Matrix.sq_div_six_mul_dotProduct_le_compactNegLaplacian1D_inv`,
  `Matrix.dotProduct_le_compactNegLaplacian1D_add_inv`.
* `NumericalAnalysis.compactSecondDiffWeight`, `NumericalAnalysis.compactSecondDiffWeight_nonneg`,
  `NumericalAnalysis.integral_compactSecondDiffWeight`,
  `NumericalAnalysis.compact_second_diff_peano_remainder_within`,
  `NumericalAnalysis.abs_compact_second_diff_error_within_le`,
  `NumericalAnalysis.compact_second_diff_peano_remainder`,
  `NumericalAnalysis.abs_compact_second_diff_error_le`.
* `lp.bilateralShift`, `NumericalAnalysis.compactAvgBilateralCLM`,
  `NumericalAnalysis.compactAvgBilateralEquiv`,
  `NumericalAnalysis.norm_compactAvgBilateralEquiv_symm`.
-/

public section

open scoped ContDiff ENNReal InnerProductSpace

namespace Matrix

/-! ### 1. Finite-Grid 1D Compact Averaging Matrix and DST-I Spectral Theory -/

private lemma dstOneMatrix_conj_mul (m : ℕ) (d₁ d₂ : Fin m → ℝ) :
    (dstOneMatrix m * diagonal d₁ * dstOneMatrix m) *
        (dstOneMatrix m * diagonal d₂ * dstOneMatrix m) =
      dstOneMatrix m * diagonal (fun k ↦ d₁ k * d₂ k) * dstOneMatrix m := by
  calc (dstOneMatrix m * diagonal d₁ * dstOneMatrix m) *
          (dstOneMatrix m * diagonal d₂ * dstOneMatrix m)
      = dstOneMatrix m * (diagonal d₁ * (dstOneMatrix m * dstOneMatrix m) * diagonal d₂) *
          dstOneMatrix m := by simp only [Matrix.mul_assoc]
    _ = dstOneMatrix m * diagonal (fun k ↦ d₁ k * d₂ k) * dstOneMatrix m := by
          rw [dstOneMatrix_mul_self, Matrix.mul_one, diagonal_mul_diagonal]

private lemma dstOneMatrix_conj_one (m : ℕ) :
    dstOneMatrix m * diagonal (fun _ : Fin m ↦ (1 : ℝ)) * dstOneMatrix m = 1 := by
  rw [diagonal_one, Matrix.mul_one, dstOneMatrix_mul_self]

private lemma isSymm_dstOneMatrix_conj (m : ℕ) (d : Fin m → ℝ) :
    (dstOneMatrix m * diagonal d * dstOneMatrix m).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, (isSymm_dstOneMatrix m).eq, diagonal_transpose,
    Matrix.mul_assoc]

private lemma dotProduct_dstOneMatrix_mulVec (m : ℕ) (x y : Fin m → ℝ) :
    dotProduct (dstOneMatrix m *ᵥ x) (dstOneMatrix m *ᵥ y) = dotProduct x y := by
  rw [(isSymm_dstOneMatrix m).dotProduct_mulVec_comm, mulVec_mulVec, dstOneMatrix_mul_self,
    one_mulVec, dotProduct_comm]

private lemma dotProduct_dstOneMatrix_conj_mulVec_pair (m : ℕ) (d₁ d₂ : Fin m → ℝ)
    (u : Fin m → ℝ) :
    dotProduct ((dstOneMatrix m * diagonal d₁ * dstOneMatrix m) *ᵥ u)
        ((dstOneMatrix m * diagonal d₂ * dstOneMatrix m) *ᵥ u) =
      ∑ k : Fin m, d₁ k * d₂ k * (dstOneMatrix m *ᵥ u) k ^ 2 := by
  set w := dstOneMatrix m *ᵥ u
  have h1 : (dstOneMatrix m * diagonal d₁ * dstOneMatrix m) *ᵥ u =
      dstOneMatrix m *ᵥ (diagonal d₁ *ᵥ w) := by simp only [w, mulVec_mulVec, Matrix.mul_assoc]
  have h2 : (dstOneMatrix m * diagonal d₂ * dstOneMatrix m) *ᵥ u =
      dstOneMatrix m *ᵥ (diagonal d₂ *ᵥ w) := by simp only [w, mulVec_mulVec, Matrix.mul_assoc]
  rw [h1, h2, dotProduct_dstOneMatrix_mulVec, dotProduct]
  exact Finset.sum_congr rfl fun k _ ↦ by simp only [mulVec_diagonal]; ring

private lemma dotProduct_dstOneMatrix_conj_quad (m : ℕ) (d : Fin m → ℝ) (u : Fin m → ℝ) :
    dotProduct u ((dstOneMatrix m * diagonal d * dstOneMatrix m) *ᵥ u) =
      ∑ k : Fin m, d k * (dstOneMatrix m *ᵥ u) k ^ 2 := by
  set w := dstOneMatrix m *ᵥ u
  have hu : u = dstOneMatrix m *ᵥ w := by
    simp only [w, mulVec_mulVec, dstOneMatrix_mul_self, one_mulVec]
  have hM : (dstOneMatrix m * diagonal d * dstOneMatrix m) *ᵥ u =
      dstOneMatrix m *ᵥ (diagonal d *ᵥ w) := by simp only [w, mulVec_mulVec, Matrix.mul_assoc]
  calc dotProduct u ((dstOneMatrix m * diagonal d * dstOneMatrix m) *ᵥ u)
      = dotProduct (dstOneMatrix m *ᵥ w) (dstOneMatrix m *ᵥ (diagonal d *ᵥ w)) := by
          rw [← hu, ← hM]
    _ = ∑ k : Fin m, d k * w k ^ 2 := by
          rw [dotProduct_dstOneMatrix_mulVec, dotProduct]
          exact Finset.sum_congr rfl fun k _ ↦ by simp only [mulVec_diagonal]; ring

private lemma dotProduct_self_eq_sum_dstOneMatrix_sq (m : ℕ) (u : Fin m → ℝ) :
    dotProduct u u = ∑ k : Fin m, (dstOneMatrix m *ᵥ u) k ^ 2 := by
  simpa only [dstOneMatrix_conj_one, one_mulVec, one_mul] using
    dotProduct_dstOneMatrix_conj_quad m (fun _ ↦ (1 : ℝ)) u

private lemma posSemidef_dstOneMatrix_conj (m : ℕ) {d : Fin m → ℝ} (hd : ∀ k, 0 ≤ d k) :
    (dstOneMatrix m * diagonal d * dstOneMatrix m).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr (isSymm_dstOneMatrix_conj m d)) fun u ↦ ?_
  rw [star_trivial, dotProduct_dstOneMatrix_conj_quad]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hd k) (sq_nonneg _)

private lemma posDef_dstOneMatrix_conj (m : ℕ) {d : Fin m → ℝ} (hd : ∀ k, 0 < d k) :
    (dstOneMatrix m * diagonal d * dstOneMatrix m).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr (isSymm_dstOneMatrix_conj m d)) fun u hu ↦ ?_
  rw [star_trivial, dotProduct_dstOneMatrix_conj_quad]
  have hw_ne : dstOneMatrix m *ᵥ u ≠ 0 := fun h0 ↦ hu <| by
    calc u = (dstOneMatrix m * dstOneMatrix m) *ᵥ u := by rw [dstOneMatrix_mul_self, one_mulVec]
      _ = dstOneMatrix m *ᵥ (dstOneMatrix m *ᵥ u) := (mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [h0, mulVec_zero]
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hw_ne
  exact Finset.sum_pos' (fun k _ ↦ mul_nonneg (hd k).le (sq_nonneg _))
    ⟨k₀, Finset.mem_univ k₀, mul_pos (hd k₀) (sq_pos_of_ne_zero hk₀)⟩

private lemma isUnit_and_inv_dstOneMatrix_conj (m : ℕ) {d : Fin m → ℝ} (hd : ∀ k, d k ≠ 0) :
    IsUnit (dstOneMatrix m * diagonal d * dstOneMatrix m) ∧
      (dstOneMatrix m * diagonal d * dstOneMatrix m)⁻¹ =
        dstOneMatrix m * diagonal (fun k ↦ (d k)⁻¹) * dstOneMatrix m := by
  set A := dstOneMatrix m * diagonal d * dstOneMatrix m
  set B := dstOneMatrix m * diagonal (fun k ↦ (d k)⁻¹) * dstOneMatrix m
  have hAB : A * B = 1 := by
    rw [dstOneMatrix_conj_mul, ← dstOneMatrix_conj_one m]
    congr 2; exact congrArg diagonal (funext fun k ↦ mul_inv_cancel₀ (hd k))
  have hBA : B * A = 1 := by
    rw [dstOneMatrix_conj_mul, ← dstOneMatrix_conj_one m]
    congr 2; exact congrArg diagonal (funext fun k ↦ inv_mul_cancel₀ (hd k))
  exact ⟨⟨⟨A, B, hAB, hBA⟩, rfl⟩, inv_eq_right_inv hAB⟩

/-- Strict upper bound `λ_k(T_m) < 4` on every eigenvalue of the 1D Poisson tridiagonal matrix. -/
theorem poissonTridiagEig_lt_four (m : ℕ) (k : Fin m) : poissonTridiagEig m k < 4 := by
  rw [poissonTridiagEig_eq_two_sub_two_cos]
  set φ : ℝ := ((k.1 + 1 : ℝ) * Real.pi) / ((m : ℝ) + 1)
  have hφ_pos : 0 < φ := by dsimp [φ]; positivity
  have hφ_lt_pi : φ < Real.pi := by
    dsimp [φ]; rw [div_lt_iff₀ (by positivity)]
    have hk : (k.1 : ℝ) + 1 < (m : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ k.isLt
    nlinarith [Real.pi_pos]
  have hcos_gt : -1 < Real.cos φ := by
    rw [← Real.cos_pi]
    exact Real.strictAntiOn_cos ⟨hφ_pos.le, hφ_lt_pi.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hφ_lt_pi
  linarith

/-- The `m × m` fourth-order compact (Numerov) averaging matrix `A_m = I_m - (1 / 12) T_m`, with
main diagonal `5 / 6` and first off-diagonals `1 / 12`. -/
noncomputable def compactAvgMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  1 - (1 / 12 : ℝ) • poissonTridiag m

theorem compactAvgMatrix_def (m : ℕ) :
    compactAvgMatrix m = 1 - (1 / 12 : ℝ) • poissonTridiag m := by rfl

@[simp, grind =]
theorem compactAvgMatrix_apply (m : ℕ) (i j : Fin m) :
    compactAvgMatrix m i j =
      if i.1 = j.1 then 5 / 6
      else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1 / 12
      else 0 := by
  rw [compactAvgMatrix_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    poissonTridiag_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]; norm_num
  · have hval : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
    rw [ite_eq_right_iff.mpr (fun h ↦ (hij h).elim),
      ite_eq_right_iff.mpr (fun h ↦ (hval h).elim),
      ite_eq_right_iff.mpr (fun h ↦ (hval h).elim)]
    split_ifs <;> norm_num

/-- Matrix-vector action of `Matrix.compactAvgMatrix` in terms of `Matrix.poissonTridiag`. -/
theorem compactAvgMatrix_mulVec_eq_sub (m : ℕ) (u : Fin m → ℝ) :
    compactAvgMatrix m *ᵥ u = u - (1 / 12 : ℝ) • (poissonTridiag m *ᵥ u) := by
  rw [compactAvgMatrix_def, sub_mulVec, one_mulVec, smul_mulVec]

/-- On any interior grid node (`0 < i` and `i + 1 < m`), `Matrix.compactAvgMatrix m` computes the
classic Numerov three-point average `(u_{i - 1} + 10 u_i + u_{i + 1}) / 12`. -/
theorem compactAvgMatrix_mulVec_interior {m : ℕ} (u : Fin m → ℝ) (i : Fin m)
    (hi0 : 0 < i.1) (him : i.1 + 1 < m) :
    (compactAvgMatrix m *ᵥ u) i =
      (u ⟨i.1 - 1, by omega⟩ + 10 * u i + u ⟨i.1 + 1, by omega⟩) / 12 := by
  let iPrev : Fin m := ⟨i.1 - 1, by omega⟩
  let iNext : Fin m := ⟨i.1 + 1, by omega⟩
  rw [mulVec, dotProduct]
  have hterm : ∀ j : Fin m,
      compactAvgMatrix m i j * u j =
        (if j = iPrev then (1 / 12 : ℝ) * u j else 0) +
        (if j = i then (5 / 6 : ℝ) * u j else 0) +
        (if j = iNext then (1 / 12 : ℝ) * u j else 0) := fun j ↦ by
    rw [compactAvgMatrix_apply]
    simp only [Fin.ext_iff, iPrev, iNext]
    split_ifs <;> first | (exfalso; omega) | ring
  simp_rw [hterm, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, iPrev, iNext]
  ring

/-- Relation between `Matrix.compactAvgMatrix` and `Matrix.dirichletLaplacian1D m h` (`h ≠ 0`). -/
theorem compactAvgMatrix_eq_one_sub_smul_dirichletLaplacian1D (m : ℕ) {h : ℝ} (hh : h ≠ 0) :
    compactAvgMatrix m = 1 - (h ^ 2 / 12) • dirichletLaplacian1D m h := by
  rw [compactAvgMatrix_def, dirichletLaplacian1D_def, smul_smul]; congr 2; field_simp

/-- The `k`-th DST-I eigenvalue `μ_k(A_m) = 1 - (1 / 12) λ_k(T_m)` of `compactAvgMatrix m`. -/
noncomputable def compactAvgEig (m : ℕ) (k : Fin m) : ℝ :=
  1 - (1 / 12 : ℝ) * poissonTridiagEig m k

theorem compactAvgEig_def (m : ℕ) (k : Fin m) :
    compactAvgEig m k = 1 - (1 / 12 : ℝ) * poissonTridiagEig m k := by rfl

/-- Cosine formula `μ_k(A_m) = (5 + cos(((k + 1) π) / (m + 1))) / 6` for `compactAvgEig`. -/
theorem compactAvgEig_eq_five_add_cos (m : ℕ) (k : Fin m) :
    compactAvgEig m k =
      (5 + Real.cos (((k.1 + 1 : ℝ) * Real.pi) / ((m : ℝ) + 1))) / 6 := by
  rw [compactAvgEig_def, poissonTridiagEig_eq_two_sub_two_cos]; ring

/-- Sharp lower bound `2 / 3 < compactAvgEig m k` for every mode `k : Fin m`. -/
theorem two_thirds_lt_compactAvgEig (m : ℕ) (k : Fin m) : (2 / 3 : ℝ) < compactAvgEig m k := by
  rw [compactAvgEig_def]; linarith [poissonTridiagEig_lt_four m k]

/-- Sharp upper bound `compactAvgEig m k < 1` for every mode `k : Fin m`. -/
theorem compactAvgEig_lt_one (m : ℕ) (k : Fin m) : compactAvgEig m k < 1 := by
  rw [compactAvgEig_def]; linarith [poissonTridiagEig_pos m k]

/-- Non-strict upper bound `compactAvgEig m k ≤ 1` for every mode `k : Fin m`. -/
theorem compactAvgEig_le_one (m : ℕ) (k : Fin m) : compactAvgEig m k ≤ 1 :=
  (compactAvgEig_lt_one m k).le

/-- Every eigenvalue `compactAvgEig m k` is strictly positive. -/
theorem compactAvgEig_pos (m : ℕ) (k : Fin m) : 0 < compactAvgEig m k :=
  lt_trans (by norm_num) (two_thirds_lt_compactAvgEig m k)

/-- **Exact DST-I spectral diagonalization of `Matrix.compactAvgMatrix`**. -/
theorem compactAvgMatrix_eq_dstOneMatrix_mul_diagonal (m : ℕ) :
    compactAvgMatrix m = dstOneMatrix m * diagonal (compactAvgEig m) * dstOneMatrix m := by
  rw [compactAvgMatrix_def, ← dstOneMatrix_conj_one m,
    poissonTridiag_eq_dstOneMatrix_mul_diagonal, ← smul_mul_assoc, ← mul_smul_comm,
    ← diagonal_smul, ← sub_mul, ← mul_sub]
  congr 2; ext i j; by_cases hij : i = j <;> simp [hij, compactAvgEig_def]

/-- `Matrix.compactAvgMatrix m` is symmetric. -/
theorem isSymm_compactAvgMatrix (m : ℕ) : (compactAvgMatrix m).IsSymm := by
  rw [compactAvgMatrix_eq_dstOneMatrix_mul_diagonal]; exact isSymm_dstOneMatrix_conj m _

/-- `Matrix.compactAvgMatrix m` is symmetric positive definite. -/
theorem posDef_compactAvgMatrix (m : ℕ) : (compactAvgMatrix m).PosDef := by
  rw [compactAvgMatrix_eq_dstOneMatrix_mul_diagonal]
  exact posDef_dstOneMatrix_conj m (compactAvgEig_pos m)

/-- `Matrix.compactAvgMatrix m` is invertible (`IsUnit`). -/
theorem isUnit_compactAvgMatrix (m : ℕ) : IsUnit (compactAvgMatrix m) := by
  rw [compactAvgMatrix_eq_dstOneMatrix_mul_diagonal]
  exact (isUnit_and_inv_dstOneMatrix_conj m fun k ↦ (compactAvgEig_pos m k).ne').1

/-- `Matrix.compactAvgMatrix m` commutes with `Matrix.poissonTridiag m`. -/
theorem commute_compactAvgMatrix_poissonTridiag (m : ℕ) :
    Commute (compactAvgMatrix m) (poissonTridiag m) := by
  rw [Commute, SemiconjBy, compactAvgMatrix_eq_dstOneMatrix_mul_diagonal,
    poissonTridiag_eq_dstOneMatrix_mul_diagonal, dstOneMatrix_conj_mul, dstOneMatrix_conj_mul]
  congr 2; exact congrArg diagonal (funext fun _ ↦ mul_comm _ _)

/-- `Matrix.compactAvgMatrix m` commutes with `Matrix.dirichletLaplacian1D m h` for every `h`. -/
theorem commute_compactAvgMatrix_dirichletLaplacian1D (m : ℕ) (h : ℝ) :
    Commute (compactAvgMatrix m) (dirichletLaplacian1D m h) := by
  rw [dirichletLaplacian1D_def]; exact (commute_compactAvgMatrix_poissonTridiag m).smul_right _

/-- **Exact DST-I spectral diagonalization of `(compactAvgMatrix m)⁻¹`**. -/
theorem compactAvgMatrix_inv_eq_dstOneMatrix_mul_diagonal (m : ℕ) :
    (compactAvgMatrix m)⁻¹ =
      dstOneMatrix m * diagonal (fun k ↦ (compactAvgEig m k)⁻¹) * dstOneMatrix m := by
  rw [compactAvgMatrix_eq_dstOneMatrix_mul_diagonal]
  exact (isUnit_and_inv_dstOneMatrix_conj m fun k ↦ (compactAvgEig_pos m k).ne').2

/-- `(compactAvgMatrix m)⁻¹` is symmetric. -/
theorem isSymm_compactAvgMatrix_inv (m : ℕ) : (compactAvgMatrix m)⁻¹.IsSymm := by
  rw [compactAvgMatrix_inv_eq_dstOneMatrix_mul_diagonal]; exact isSymm_dstOneMatrix_conj m _

/-- `(compactAvgMatrix m)⁻¹` is symmetric positive definite. -/
theorem posDef_compactAvgMatrix_inv (m : ℕ) : (compactAvgMatrix m)⁻¹.PosDef := by
  rw [compactAvgMatrix_inv_eq_dstOneMatrix_mul_diagonal]
  exact posDef_dstOneMatrix_conj m fun k ↦ inv_pos.mpr (compactAvgEig_pos m k)

/-! ### 2. Sun's Spectral Energy and Operator Norm Equivalences -/

/-- **Sun's lower spectral energy equivalence**:
`(2 / 3) * (u ⬝ᵥ L_{m,h} u) ≤ (A_m u) ⬝ᵥ (L_{m,h} u)` for all `u` and `h`. -/
theorem two_thirds_mul_dotProduct_dirichletLaplacian1D_le (m : ℕ) (h : ℝ) (u : Fin m → ℝ) :
    (2 / 3 : ℝ) * dotProduct u (dirichletLaplacian1D m h *ᵥ u) ≤
      dotProduct (compactAvgMatrix m *ᵥ u) (dirichletLaplacian1D m h *ᵥ u) := by
  rw [compactAvgMatrix_eq_dstOneMatrix_mul_diagonal,
    dirichletLaplacian1D_eq_dstOneMatrix_mul_diagonal,
    dotProduct_dstOneMatrix_conj_quad, dotProduct_dstOneMatrix_conj_mulVec_pair, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hnn : 0 ≤ ((1 / h ^ 2) * poissonTridiagEig m k) * (dstOneMatrix m *ᵥ u) k ^ 2 :=
    mul_nonneg (mul_nonneg (by positivity) (poissonTridiagEig_pos m k).le) (sq_nonneg _)
  nlinarith [two_thirds_lt_compactAvgEig m k]

/-- **Sun's upper spectral energy equivalence**:
`(A_m u) ⬝ᵥ (L_{m,h} u) ≤ u ⬝ᵥ L_{m,h} u` for all `u` and `h`. -/
theorem dotProduct_compactAvgMatrix_dirichletLaplacian1D_le (m : ℕ) (h : ℝ) (u : Fin m → ℝ) :
    dotProduct (compactAvgMatrix m *ᵥ u) (dirichletLaplacian1D m h *ᵥ u) ≤
      dotProduct u (dirichletLaplacian1D m h *ᵥ u) := by
  rw [compactAvgMatrix_eq_dstOneMatrix_mul_diagonal,
    dirichletLaplacian1D_eq_dstOneMatrix_mul_diagonal,
    dotProduct_dstOneMatrix_conj_quad, dotProduct_dstOneMatrix_conj_mulVec_pair]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hnn : 0 ≤ ((1 / h ^ 2) * poissonTridiagEig m k) * (dstOneMatrix m *ᵥ u) k ^ 2 :=
    mul_nonneg (mul_nonneg (by positivity) (poissonTridiagEig_pos m k).le) (sq_nonneg _)
  nlinarith [compactAvgEig_le_one m k]

/-- **Sharp `(4 / 9)` lower `ℓ²` norm bound on `Matrix.compactAvgMatrix`**. -/
theorem four_ninths_mul_dotProduct_le_compactAvgMatrix (m : ℕ) (u : Fin m → ℝ) :
    (4 / 9 : ℝ) * dotProduct u u ≤
      dotProduct (compactAvgMatrix m *ᵥ u) (compactAvgMatrix m *ᵥ u) := by
  rw [compactAvgMatrix_eq_dstOneMatrix_mul_diagonal, dotProduct_dstOneMatrix_conj_mulVec_pair,
    dotProduct_self_eq_sum_dstOneMatrix_sq, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
    (by nlinarith [two_thirds_lt_compactAvgEig m k]) (sq_nonneg _)

/-- **Sun's `1 / 3` lower `ℓ²` norm bound on `Matrix.compactAvgMatrix`**. -/
theorem one_third_mul_dotProduct_le_compactAvgMatrix (m : ℕ) (u : Fin m → ℝ) :
    (1 / 3 : ℝ) * dotProduct u u ≤
      dotProduct (compactAvgMatrix m *ᵥ u) (compactAvgMatrix m *ᵥ u) := by
  have hu : 0 ≤ dotProduct u u := by
    rw [dotProduct_self_eq_sum_dstOneMatrix_sq]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith [four_ninths_mul_dotProduct_le_compactAvgMatrix m u]

/-- **Contraction upper `ℓ²` norm bound `(A_m u) ⬝ᵥ (A_m u) ≤ u ⬝ᵥ u`**. -/
theorem dotProduct_compactAvgMatrix_mulVec_le (m : ℕ) (u : Fin m → ℝ) :
    dotProduct (compactAvgMatrix m *ᵥ u) (compactAvgMatrix m *ᵥ u) ≤ dotProduct u u := by
  rw [compactAvgMatrix_eq_dstOneMatrix_mul_diagonal, dotProduct_dstOneMatrix_conj_mulVec_pair,
    dotProduct_self_eq_sum_dstOneMatrix_sq]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hsq : compactAvgEig m k * compactAvgEig m k ≤ 1 := by
    nlinarith [compactAvgEig_pos m k, compactAvgEig_le_one m k]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-- **Sharp `9 / 4` upper `ℓ²` operator-norm bound on `(compactAvgMatrix m)⁻¹`**. -/
theorem dotProduct_compactAvgMatrix_inv_mulVec_le (m : ℕ) (u : Fin m → ℝ) :
    dotProduct ((compactAvgMatrix m)⁻¹ *ᵥ u) ((compactAvgMatrix m)⁻¹ *ᵥ u) ≤
      (9 / 4 : ℝ) * dotProduct u u := by
  rw [compactAvgMatrix_inv_eq_dstOneMatrix_mul_diagonal, dotProduct_dstOneMatrix_conj_mulVec_pair,
    dotProduct_self_eq_sum_dstOneMatrix_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hpos := compactAvgEig_pos m k
  have hinv_le : (compactAvgEig m k)⁻¹ ≤ 3 / 2 :=
    (inv_le_iff_one_le_mul₀ hpos).mpr (by linarith [two_thirds_lt_compactAvgEig m k])
  exact mul_le_mul_of_nonneg_right (by nlinarith [inv_pos.mpr hpos]) (sq_nonneg _)

/-! ### 3. 1D Fourth-Order Compact Negative Dirichlet Laplacian -/

/-- The 1D fourth-order compact negative Dirichlet Laplacian
`-H_{m,h} = (compactAvgMatrix m)⁻¹ * dirichletLaplacian1D m h`. -/
noncomputable def compactNegLaplacian1D (m : ℕ) (h : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  (compactAvgMatrix m)⁻¹ * dirichletLaplacian1D m h

theorem compactNegLaplacian1D_def (m : ℕ) (h : ℝ) :
    compactNegLaplacian1D m h = (compactAvgMatrix m)⁻¹ * dirichletLaplacian1D m h := by rfl

@[simp]
theorem compactAvgMatrix_mul_compactNegLaplacian1D (m : ℕ) (h : ℝ) :
    compactAvgMatrix m * compactNegLaplacian1D m h = dirichletLaplacian1D m h := by
  have hmul : compactAvgMatrix m * (compactAvgMatrix m)⁻¹ = 1 := by
    rw [compactAvgMatrix_inv_eq_dstOneMatrix_mul_diagonal,
      compactAvgMatrix_eq_dstOneMatrix_mul_diagonal, dstOneMatrix_conj_mul,
      ← dstOneMatrix_conj_one m]
    congr 2; exact congrArg diagonal (funext fun k ↦ mul_inv_cancel₀ (compactAvgEig_pos m k).ne')
  rw [compactNegLaplacian1D_def, ← Matrix.mul_assoc, hmul, Matrix.one_mul]

@[simp]
theorem compactNegLaplacian1D_zero (m : ℕ) : compactNegLaplacian1D m 0 = 0 := by
  simp [compactNegLaplacian1D_def, dirichletLaplacian1D_def]

/-- The 1D fourth-order compact Dirichlet Laplacian `H_{m,h} = -compactNegLaplacian1D m h`. -/
noncomputable def compactLaplacian1D (m : ℕ) (h : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  -compactNegLaplacian1D m h

theorem compactLaplacian1D_def (m : ℕ) (h : ℝ) :
    compactLaplacian1D m h = -compactNegLaplacian1D m h := by rfl

@[simp, grind =]
theorem compactLaplacian1D_apply (m : ℕ) (h : ℝ) (i j : Fin m) :
    compactLaplacian1D m h i j = -compactNegLaplacian1D m h i j := by rfl

/-- **Exact DST-I spectral diagonalization of `Matrix.compactNegLaplacian1D`**. -/
theorem compactNegLaplacian1D_eq_dstOneMatrix_mul_diagonal (m : ℕ) (h : ℝ) :
    compactNegLaplacian1D m h =
      dstOneMatrix m *
        diagonal (fun k ↦ (1 / h ^ 2) * poissonTridiagEig m k / compactAvgEig m k) *
        dstOneMatrix m := by
  rw [compactNegLaplacian1D_def, compactAvgMatrix_inv_eq_dstOneMatrix_mul_diagonal,
    dirichletLaplacian1D_eq_dstOneMatrix_mul_diagonal, dstOneMatrix_conj_mul]
  congr 2; exact congrArg diagonal (funext fun _ ↦ by ring)

/-- `Matrix.compactNegLaplacian1D m h` is symmetric for every `m` and `h`. -/
theorem isSymm_compactNegLaplacian1D (m : ℕ) (h : ℝ) : (compactNegLaplacian1D m h).IsSymm := by
  rw [compactNegLaplacian1D_eq_dstOneMatrix_mul_diagonal]; exact isSymm_dstOneMatrix_conj m _

/-- `Matrix.compactLaplacian1D m h` is symmetric for every `m` and `h`. -/
theorem isSymm_compactLaplacian1D (m : ℕ) (h : ℝ) : (compactLaplacian1D m h).IsSymm := by
  rw [compactLaplacian1D_def, IsSymm, transpose_neg, (isSymm_compactNegLaplacian1D m h).eq]

/-- `Matrix.compactNegLaplacian1D m h` is positive semidefinite for every `m` and `h`. -/
theorem posSemidef_compactNegLaplacian1D (m : ℕ) (h : ℝ) :
    (compactNegLaplacian1D m h).PosSemidef := by
  rw [compactNegLaplacian1D_eq_dstOneMatrix_mul_diagonal]
  exact posSemidef_dstOneMatrix_conj m fun k ↦
    div_nonneg (mul_nonneg (by positivity) (poissonTridiagEig_pos m k).le)
      (compactAvgEig_pos m k).le

/-- `Matrix.compactLaplacian1D m h` is negative semidefinite: `(H_{m,h} u) ⬝ᵥ u ≤ 0`. -/
theorem dotProduct_compactLaplacian1D_mulVec_nonpos (m : ℕ) (h : ℝ) (u : Fin m → ℝ) :
    dotProduct (compactLaplacian1D m h *ᵥ u) u ≤ 0 := by
  rw [compactLaplacian1D_def, neg_mulVec, neg_dotProduct, dotProduct_comm, neg_nonpos]
  simpa only [star_trivial] using
    (posSemidef_compactNegLaplacian1D m h).dotProduct_mulVec_nonneg u

/-- `Matrix.compactNegLaplacian1D m h` is symmetric positive definite whenever `h ≠ 0`. -/
theorem posDef_compactNegLaplacian1D (m : ℕ) {h : ℝ} (hh : h ≠ 0) :
    (compactNegLaplacian1D m h).PosDef := by
  rw [compactNegLaplacian1D_eq_dstOneMatrix_mul_diagonal]
  exact posDef_dstOneMatrix_conj m fun k ↦
    div_pos (mul_pos (by positivity) (poissonTridiagEig_pos m k)) (compactAvgEig_pos m k)

/-- `Matrix.compactNegLaplacian1D m h` is invertible (`IsUnit`) whenever `h ≠ 0`. -/
theorem isUnit_compactNegLaplacian1D (m : ℕ) {h : ℝ} (hh : h ≠ 0) :
    IsUnit (compactNegLaplacian1D m h) := by
  rw [compactNegLaplacian1D_eq_dstOneMatrix_mul_diagonal]
  exact (isUnit_and_inv_dstOneMatrix_conj m fun k ↦
    (div_pos (mul_pos (by positivity) (poissonTridiagEig_pos m k)) (compactAvgEig_pos m k)).ne').1

/-- DST-I spectral formula for `(dirichletLaplacian1D m h)⁻¹` whenever `h ≠ 0`. -/
theorem dirichletLaplacian1D_inv_eq_dstOneMatrix_mul_diagonal (m : ℕ) {h : ℝ} (hh : h ≠ 0) :
    (dirichletLaplacian1D m h)⁻¹ =
      dstOneMatrix m * diagonal (fun k ↦ h ^ 2 / poissonTridiagEig m k) * dstOneMatrix m := by
  rw [dirichletLaplacian1D_eq_dstOneMatrix_mul_diagonal]
  have hne : ∀ k : Fin m, (1 / h ^ 2) * poissonTridiagEig m k ≠ 0 := fun k ↦
    (mul_pos (by positivity) (poissonTridiagEig_pos m k)).ne'
  rw [(isUnit_and_inv_dstOneMatrix_conj m hne).2]
  congr 2; refine congrArg diagonal (funext fun k ↦ ?_)
  have hp := (poissonTridiagEig_pos m k).ne'; field_simp

/-- **Exact DST-I spectral diagonalization of `(compactNegLaplacian1D m h)⁻¹`** for `h ≠ 0`. -/
theorem compactNegLaplacian1D_inv_eq_dstOneMatrix_mul_diagonal (m : ℕ) {h : ℝ} (hh : h ≠ 0) :
    (compactNegLaplacian1D m h)⁻¹ =
      dstOneMatrix m *
        diagonal (fun k ↦ h ^ 2 * compactAvgEig m k / poissonTridiagEig m k) *
        dstOneMatrix m := by
  rw [compactNegLaplacian1D_eq_dstOneMatrix_mul_diagonal]
  have hne : ∀ k : Fin m, (1 / h ^ 2) * poissonTridiagEig m k / compactAvgEig m k ≠ 0 := fun k ↦
    (div_pos (mul_pos (by positivity) (poissonTridiagEig_pos m k)) (compactAvgEig_pos m k)).ne'
  rw [(isUnit_and_inv_dstOneMatrix_conj m hne).2]
  congr 2; refine congrArg diagonal (funext fun k ↦ ?_)
  have hp := (poissonTridiagEig_pos m k).ne'
  have hc := (compactAvgEig_pos m k).ne'
  field_simp

/-- Inverse factorization `(compactNegLaplacian1D m h)⁻¹ = (dirichletLaplacian1D m h)⁻¹ * A_m`
for `h ≠ 0`. -/
theorem compactNegLaplacian1D_inv_eq (m : ℕ) {h : ℝ} (hh : h ≠ 0) :
    (compactNegLaplacian1D m h)⁻¹ = (dirichletLaplacian1D m h)⁻¹ * compactAvgMatrix m := by
  rw [compactNegLaplacian1D_inv_eq_dstOneMatrix_mul_diagonal m hh,
    dirichletLaplacian1D_inv_eq_dstOneMatrix_mul_diagonal m hh,
    compactAvgMatrix_eq_dstOneMatrix_mul_diagonal, dstOneMatrix_conj_mul]
  congr 2; exact congrArg diagonal (funext fun _ ↦ by ring)

/-- `(compactNegLaplacian1D m h)⁻¹` is symmetric whenever `h ≠ 0`. -/
theorem isSymm_compactNegLaplacian1D_inv (m : ℕ) {h : ℝ} (hh : h ≠ 0) :
    (compactNegLaplacian1D m h)⁻¹.IsSymm := by
  rw [compactNegLaplacian1D_inv_eq_dstOneMatrix_mul_diagonal m hh]
  exact isSymm_dstOneMatrix_conj m _

/-- `(compactNegLaplacian1D m h)⁻¹` is symmetric positive definite whenever `h ≠ 0`. -/
theorem posDef_compactNegLaplacian1D_inv (m : ℕ) {h : ℝ} (hh : h ≠ 0) :
    (compactNegLaplacian1D m h)⁻¹.PosDef := by
  rw [compactNegLaplacian1D_inv_eq_dstOneMatrix_mul_diagonal m hh]
  exact posDef_dstOneMatrix_conj m fun k ↦
    div_pos (mul_pos (sq_pos_of_ne_zero hh) (compactAvgEig_pos m k)) (poissonTridiagEig_pos m k)

/-- **Sharp `h² / 6` coercivity lower bound on `(compactNegLaplacian1D m h)⁻¹`** for `h ≠ 0`. -/
theorem sq_div_six_mul_dotProduct_le_compactNegLaplacian1D_inv (m : ℕ) {h : ℝ} (hh : h ≠ 0)
    (u : Fin m → ℝ) :
    (h ^ 2 / 6) * dotProduct u u ≤ dotProduct u ((compactNegLaplacian1D m h)⁻¹ *ᵥ u) := by
  rw [compactNegLaplacian1D_inv_eq_dstOneMatrix_mul_diagonal m hh,
    dotProduct_dstOneMatrix_conj_quad, dotProduct_self_eq_sum_dstOneMatrix_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [le_div_iff₀ (poissonTridiagEig_pos m k), compactAvgEig_def]
  nlinarith [sq_nonneg h, poissonTridiagEig_lt_four m k]

/-- **Young spectral interpolation inequality** for `Matrix.compactNegLaplacian1D`
(`h ≠ 0`, `ε ≠ 0`). -/
theorem dotProduct_le_compactNegLaplacian1D_add_inv (m : ℕ) {h ε : ℝ} (hh : h ≠ 0) (hε : ε ≠ 0)
    (u : Fin m → ℝ) :
    dotProduct u u ≤
      ε ^ 2 * dotProduct u (compactNegLaplacian1D m h *ᵥ u) +
        (1 / (4 * ε ^ 2)) * dotProduct u ((compactNegLaplacian1D m h)⁻¹ *ᵥ u) := by
  rw [compactNegLaplacian1D_inv_eq_dstOneMatrix_mul_diagonal m hh,
    compactNegLaplacian1D_eq_dstOneMatrix_mul_diagonal,
    dotProduct_dstOneMatrix_conj_quad, dotProduct_dstOneMatrix_conj_quad,
    dotProduct_self_eq_sum_dstOneMatrix_sq, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  set μ : ℝ := (1 / h ^ 2) * poissonTridiagEig m k / compactAvgEig m k
  have hμ_pos : 0 < μ := div_pos (mul_pos (by positivity) (poissonTridiagEig_pos m k))
    (compactAvgEig_pos m k)
  have hinv : h ^ 2 * compactAvgEig m k / poissonTridiagEig m k = μ⁻¹ := by
    dsimp [μ]
    have hp := (poissonTridiagEig_pos m k).ne'
    have hc := (compactAvgEig_pos m k).ne'
    field_simp
  rw [hinv]
  have hε2 : 0 < ε ^ 2 := sq_pos_of_ne_zero hε
  have h1 : 1 ≤ ε ^ 2 * μ + (1 / (4 * ε ^ 2)) * μ⁻¹ := by
    rw [← sub_nonneg]
    have hrew : ε ^ 2 * μ + (1 / (4 * ε ^ 2)) * μ⁻¹ - 1 =
        (2 * ε ^ 2 * μ - 1) ^ 2 / (4 * ε ^ 2 * μ) := by
      have hε_ne := hε2.ne'; have hμ_ne := hμ_pos.ne'; field_simp; ring
    rw [hrew]; exact div_nonneg (sq_nonneg _) (by positivity)
  calc (dstOneMatrix m *ᵥ u) k ^ 2
      ≤ (ε ^ 2 * μ + (1 / (4 * ε ^ 2)) * μ⁻¹) * (dstOneMatrix m *ᵥ u) k ^ 2 := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    _ = ε ^ 2 * (μ * (dstOneMatrix m *ᵥ u) k ^ 2) +
          1 / (4 * ε ^ 2) * (μ⁻¹ * (dstOneMatrix m *ᵥ u) k ^ 2) := by ring

end Matrix

/-! ### 4. Exact `C⁶` Numerov Peano-Kernel Remainder Formula -/

namespace NumericalAnalysis

/-- The degree-5 Peano-kernel weight `(1 - λ)³ (5 - 3 (1 - λ)²)` of the Numerov second-difference
stencil. -/
def compactSecondDiffWeight (lam : ℝ) : ℝ :=
  (1 - lam) ^ 3 * (5 - 3 * (1 - lam) ^ 2)

theorem compactSecondDiffWeight_def (lam : ℝ) :
    compactSecondDiffWeight lam = (1 - lam) ^ 3 * (5 - 3 * (1 - lam) ^ 2) := by rfl

@[simp, grind =]
theorem compactSecondDiffWeight_zero : compactSecondDiffWeight 0 = 2 := by
  norm_num [compactSecondDiffWeight_def]

@[simp, grind =]
theorem compactSecondDiffWeight_one : compactSecondDiffWeight 1 = 0 := by
  norm_num [compactSecondDiffWeight_def]

/-- `NumericalAnalysis.compactSecondDiffWeight` is nonnegative on `[0, 1]`. -/
theorem compactSecondDiffWeight_nonneg {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    0 ≤ compactSecondDiffWeight lam := by
  rw [compactSecondDiffWeight_def]
  exact mul_nonneg (pow_nonneg (by linarith) 3) (by nlinarith)

private lemma hasDerivAt_one_sub (t : ℝ) : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
  (hasDerivAt_id t).const_sub 1

private lemma hasDerivAt_poly_weight_cascade (lam : ℝ) :
    HasDerivAt (fun t ↦ 5 * (1 - t) ^ 3 - 3 * (1 - t) ^ 5)
        (-15 * (1 - lam) ^ 2 + 15 * (1 - lam) ^ 4) lam ∧
      HasDerivAt (fun t ↦ -15 * (1 - t) ^ 2 + 15 * (1 - t) ^ 4)
        (30 * (1 - lam) - 60 * (1 - lam) ^ 3) lam ∧
      HasDerivAt (fun t ↦ 30 * (1 - t) - 60 * (1 - t) ^ 3)
        (-30 + 180 * (1 - lam) ^ 2) lam ∧
      HasDerivAt (fun t ↦ -30 + 180 * (1 - t) ^ 2)
        (-360 * (1 - lam)) lam ∧
      HasDerivAt (fun t ↦ -360 * (1 - t)) 360 lam := by
  have h := hasDerivAt_one_sub lam
  exact ⟨(((h.pow 3).const_mul 5).sub ((h.pow 5).const_mul 3)).congr_deriv (by ring),
    (((h.pow 2).const_mul (-15)).add ((h.pow 4).const_mul 15)).congr_deriv (by ring),
    ((h.const_mul 30).sub ((h.pow 3).const_mul 60)).congr_deriv (by ring),
    (((h.pow 2).const_mul 180).const_add (-30)).congr_deriv (by ring),
    (h.const_mul (-360)).congr_deriv (by ring)⟩

/-- Exact total mass `∫₀¹ (1 - λ)³ (5 - 3 (1 - λ)²) dλ = 3 / 4` of the Numerov Peano kernel. -/
theorem integral_compactSecondDiffWeight :
    ∫ lam in (0 : ℝ)..1, compactSecondDiffWeight lam = 3 / 4 := by
  let F : ℝ → ℝ := fun t ↦ -(5 / 4 : ℝ) * (1 - t) ^ 4 + (1 / 2 : ℝ) * (1 - t) ^ 6
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (compactSecondDiffWeight t) t :=
    fun t _ ↦ by
      have h := hasDerivAt_one_sub t
      exact (((h.pow 4).const_mul (-(5 / 4 : ℝ))).add
        ((h.pow 6).const_mul (1 / 2 : ℝ))).congr_deriv (by rw [compactSecondDiffWeight_def]; ring)
  have hint : IntervalIntegrable compactSecondDiffWeight MeasureTheory.volume 0 1 :=
    (by unfold compactSecondDiffWeight; fun_prop : Continuous compactSecondDiffWeight)
      |>.intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; norm_num [F]

private lemma intervalIntegrable_sixth_within {u : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hu : ContDiffOn ℝ 6 u (Set.Icc a b)) (x δ : ℝ)
    (h_end : ∀ lam ∈ Set.Icc (0 : ℝ) 1, x + lam * δ ∈ Set.Icc a b) :
    IntervalIntegrable
      (fun lam ↦
        iteratedDerivWithin 6 u (Set.Icc a b) (x + lam * δ) * compactSecondDiffWeight lam)
      MeasureTheory.volume 0 1 := by
  have hcont6 := hu.continuousOn_iteratedDerivWithin (m := 6) le_rfl (uniqueDiffOn_Icc hab)
  have hw : ContinuousOn compactSecondDiffWeight (Set.Icc 0 1) := by
    unfold compactSecondDiffWeight; fun_prop
  exact ((hcont6.comp (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
    h_end).mul hw).intervalIntegrable_of_Icc zero_le_one

private lemma integral_sixth_deriv_within_mul_weight {u : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hu : ContDiffOn ℝ 6 u (Set.Icc a b)) (x δ : ℝ)
    (h_end : ∀ lam ∈ Set.Icc (0 : ℝ) 1, x + lam * δ ∈ Set.Icc a b)
    (h_int : ∀ lam ∈ Set.Ioo (0 : ℝ) 1, x + lam * δ ∈ Set.Ioo a b) :
    δ ^ 6 * (∫ lam in (0 : ℝ)..1,
        iteratedDerivWithin 6 u (Set.Icc a b) (x + lam * δ) * compactSecondDiffWeight lam) =
      (30 * δ ^ 2 * iteratedDerivWithin 2 u (Set.Icc a b) (x + δ) - 360 * u (x + δ)) -
        (2 * δ ^ 5 * iteratedDerivWithin 5 u (Set.Icc a b) x -
          30 * δ ^ 3 * iteratedDerivWithin 3 u (Set.Icc a b) x -
          150 * δ ^ 2 * iteratedDerivWithin 2 u (Set.Icc a b) x -
          360 * δ * iteratedDerivWithin 1 u (Set.Icc a b) x - 360 * u x) := by
  set s := Set.Icc a b
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_Icc hab
  let D : ℕ → ℝ → ℝ := fun k y ↦ iteratedDerivWithin k u s y
  let Φ : ℝ → ℝ := fun t ↦
    δ ^ 5 * D 5 (x + t * δ) * (5 * (1 - t) ^ 3 - 3 * (1 - t) ^ 5) -
    δ ^ 4 * D 4 (x + t * δ) * (-15 * (1 - t) ^ 2 + 15 * (1 - t) ^ 4) +
    δ ^ 3 * D 3 (x + t * δ) * (30 * (1 - t) - 60 * (1 - t) ^ 3) -
    δ ^ 2 * D 2 (x + t * δ) * (-30 + 180 * (1 - t) ^ 2) +
    δ * D 1 (x + t * δ) * (-360 * (1 - t)) - 360 * D 0 (x + t * δ)
  have hD_cont : ∀ k : ℕ, (k : ℕ∞ω) ≤ 6 → ContinuousOn (fun t ↦ D k (x + t * δ)) (Set.Icc 0 1) :=
    fun k hk ↦ (hu.continuousOn_iteratedDerivWithin hk hs).comp
      (continuousOn_const.add (continuousOn_id.mul continuousOn_const)) h_end
  have hΦ_cont : ContinuousOn Φ (Set.Icc 0 1) := by
    have hc0 := hD_cont 0 (by norm_num); have hc1 := hD_cont 1 (by norm_num)
    have hc2 := hD_cont 2 (by norm_num); have hc3 := hD_cont 3 (by norm_num)
    have hc4 := hD_cont 4 (by norm_num); have hc5 := hD_cont 5 (by norm_num)
    exact ((((((continuousOn_const.mul hc5).mul (by fun_prop)).sub
      ((continuousOn_const.mul hc4).mul (by fun_prop))).add
      ((continuousOn_const.mul hc3).mul (by fun_prop))).sub
      ((continuousOn_const.mul hc2).mul (by fun_prop))).add
      ((continuousOn_const.mul hc1).mul (by fun_prop))).sub (continuousOn_const.mul hc0)
  have hint := (intervalIntegrable_sixth_within hab hu x δ h_end).const_mul (δ ^ 6)
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt Φ (δ ^ 6 * (D 6 (x + t * δ) * compactSecondDiffWeight t)) t := fun t ht ↦ by
    have hmem : s ∈ nhds (x + t * δ) := Icc_mem_nhds (h_int t ht).1 (h_int t ht).2
    have haff : HasDerivAt (fun r : ℝ ↦ x + r * δ) δ t :=
      (((hasDerivAt_id t).mul_const δ).const_add x).congr_deriv (one_mul δ)
    have hdD : ∀ k : ℕ, (k : ℕ∞ω) < 6 →
        HasDerivAt (fun r ↦ D k (x + r * δ)) (D (k + 1) (x + t * δ) * δ) t := fun k hk ↦ by
      have hDk : HasDerivAt (D k) (D (k + 1) (x + t * δ)) (x + t * δ) := by
        dsimp only [D]
        rw [iteratedDerivWithin_succ]
        exact ((hu.differentiableOn_iteratedDerivWithin hk hs) (x + t * δ)
          ⟨(h_int t ht).1.le, (h_int t ht).2.le⟩).hasDerivWithinAt.hasDerivAt hmem
      exact HasDerivAt.comp (h₂ := D k) t hDk haff
    have hd0 := hdD 0 (by norm_num); have hd1 := hdD 1 (by norm_num)
    have hd2 := hdD 2 (by norm_num); have hd3 := hdD 3 (by norm_num)
    have hd4 := hdD 4 (by norm_num); have hd5 := hdD 5 (by norm_num)
    obtain ⟨hw0, hw1, hw2, hw3, hw4⟩ := hasDerivAt_poly_weight_cascade t
    exact (((((((hd5.const_mul (δ ^ 5)).mul hw0).sub
      ((hd4.const_mul (δ ^ 4)).mul hw1)).add
      ((hd3.const_mul (δ ^ 3)).mul hw2)).sub
      ((hd2.const_mul (δ ^ 2)).mul hw3)).add
      ((hd1.const_mul δ).mul hw4)).sub
      (hd0.const_mul 360)).congr_deriv (by rw [compactSecondDiffWeight_def]; ring)
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hΦ_cont hderiv hint]
  dsimp [Φ, D]; simp only [iteratedDerivWithin_zero, one_mul, zero_mul, add_zero]; ring

/-- **Exact `C⁶` Numerov Peano-kernel remainder on a closed interval `[a, b]`** (`h > 0`),
valid up to boundary-touching stencils `x - h = a` or `x + h = b`. -/
theorem compact_second_diff_peano_remainder_within {u : ℝ → ℝ} {a b x h : ℝ}
    (hx_left : a ≤ x - h) (hx_right : x + h ≤ b) (hh : 0 < h)
    (hu : ContDiffOn ℝ 6 u (Set.Icc a b)) :
    (1 / 12 : ℝ) * (iteratedDerivWithin 2 u (Set.Icc a b) (x - h) +
        10 * iteratedDerivWithin 2 u (Set.Icc a b) x +
        iteratedDerivWithin 2 u (Set.Icc a b) (x + h)) =
      (u (x - h) - 2 * u x + u (x + h)) / h ^ 2 +
        (h ^ 4 / 360) * ∫ lam in (0 : ℝ)..1,
          (iteratedDerivWithin 6 u (Set.Icc a b) (x - lam * h) +
            iteratedDerivWithin 6 u (Set.Icc a b) (x + lam * h)) *
          compactSecondDiffWeight lam := by
  have hab : a < b := by linarith
  have hpos_end : ∀ lam ∈ Set.Icc (0 : ℝ) 1, x + lam * h ∈ Set.Icc a b :=
    fun lam hl ↦ ⟨by nlinarith [hl.1], by nlinarith [hl.2]⟩
  have hneg_end : ∀ lam ∈ Set.Icc (0 : ℝ) 1, x + lam * (-h) ∈ Set.Icc a b :=
    fun lam hl ↦ ⟨by nlinarith [hl.2], by nlinarith [hl.1]⟩
  have hpos_branch := integral_sixth_deriv_within_mul_weight hab hu x h hpos_end
    (fun lam hl ↦ ⟨by nlinarith [hl.1], by nlinarith [hl.2]⟩)
  have hneg_branch := integral_sixth_deriv_within_mul_weight hab hu x (-h) hneg_end
    (fun lam hl ↦ ⟨by nlinarith [hl.2], by nlinarith [hl.1]⟩)
  have hsub_arg : ∀ lam : ℝ, x + lam * (-h) = x - lam * h := fun _ ↦ by ring
  have hend_arg : x + (-h) = x - h := by ring
  have hneg6 : (-h) ^ 6 = h ^ 6 := by ring
  have hint_pos := intervalIntegrable_sixth_within hab hu x h hpos_end
  have hint_neg : IntervalIntegrable
      (fun lam ↦
        iteratedDerivWithin 6 u (Set.Icc a b) (x - lam * h) * compactSecondDiffWeight lam)
      MeasureTheory.volume 0 1 := by
    simpa only [hsub_arg] using intervalIntegrable_sixth_within hab hu x (-h) hneg_end
  simp only [hsub_arg, hend_arg, hneg6] at hneg_branch
  have hadd_int :
      (∫ lam in (0 : ℝ)..1,
          (iteratedDerivWithin 6 u (Set.Icc a b) (x - lam * h) +
            iteratedDerivWithin 6 u (Set.Icc a b) (x + lam * h)) *
          compactSecondDiffWeight lam) =
        (∫ lam in (0 : ℝ)..1,
            iteratedDerivWithin 6 u (Set.Icc a b) (x - lam * h) * compactSecondDiffWeight lam) +
          (∫ lam in (0 : ℝ)..1,
            iteratedDerivWithin 6 u (Set.Icc a b) (x + lam * h) *
              compactSecondDiffWeight lam) := by
    simp_rw [add_mul]; exact intervalIntegral.integral_add hint_neg hint_pos
  rw [hadd_int]
  have hh2_ne : h ^ 2 ≠ 0 := (sq_pos_of_pos hh).ne'
  apply mul_left_cancel₀ (by positivity : (360 : ℝ) * h ^ 2 ≠ 0)
  have hlin : 30 * h ^ 2 * (iteratedDerivWithin 2 u (Set.Icc a b) (x - h) +
        10 * iteratedDerivWithin 2 u (Set.Icc a b) x +
        iteratedDerivWithin 2 u (Set.Icc a b) (x + h)) =
      360 * (u (x - h) - 2 * u x + u (x + h)) +
        h ^ 6 * ((∫ lam in (0 : ℝ)..1,
            iteratedDerivWithin 6 u (Set.Icc a b) (x - lam * h) * compactSecondDiffWeight lam) +
          (∫ lam in (0 : ℝ)..1,
            iteratedDerivWithin 6 u (Set.Icc a b) (x + lam * h) *
              compactSecondDiffWeight lam)) := by linarith [hpos_branch, hneg_branch]
  calc (360 * h ^ 2) * ((1 / 12 : ℝ) * (iteratedDerivWithin 2 u (Set.Icc a b) (x - h) +
          10 * iteratedDerivWithin 2 u (Set.Icc a b) x +
          iteratedDerivWithin 2 u (Set.Icc a b) (x + h)))
      = 30 * h ^ 2 * (iteratedDerivWithin 2 u (Set.Icc a b) (x - h) +
          10 * iteratedDerivWithin 2 u (Set.Icc a b) x +
          iteratedDerivWithin 2 u (Set.Icc a b) (x + h)) := by ring
    _ = _ := hlin
    _ = (360 * h ^ 2) * ((u (x - h) - 2 * u x + u (x + h)) / h ^ 2 +
          (h ^ 4 / 360) * ((∫ lam in (0 : ℝ)..1,
              iteratedDerivWithin 6 u (Set.Icc a b) (x - lam * h) * compactSecondDiffWeight lam) +
            (∫ lam in (0 : ℝ)..1,
              iteratedDerivWithin 6 u (Set.Icc a b) (x + lam * h) *
                compactSecondDiffWeight lam))) := by field_simp

/-- **Sharp `h⁴ / 240` fourth-order compact truncation error bound on `[a, b]`**. -/
theorem abs_compact_second_diff_error_within_le {u : ℝ → ℝ} {a b x h M : ℝ}
    (hx_left : a ≤ x - h) (hx_right : x + h ≤ b) (hh : 0 < h)
    (hu : ContDiffOn ℝ 6 u (Set.Icc a b))
    (hM : ∀ y ∈ Set.Icc (x - h) (x + h), |iteratedDerivWithin 6 u (Set.Icc a b) y| ≤ M) :
    |(1 / 12 : ℝ) * (iteratedDerivWithin 2 u (Set.Icc a b) (x - h) +
        10 * iteratedDerivWithin 2 u (Set.Icc a b) x +
        iteratedDerivWithin 2 u (Set.Icc a b) (x + h)) -
      (u (x - h) - 2 * u x + u (x + h)) / h ^ 2| ≤ (h ^ 4 / 240) * M := by
  rw [compact_second_diff_peano_remainder_within hx_left hx_right hh hu, add_sub_cancel_left,
    abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ h ^ 4 / 360)]
  have hab : a < b := by linarith
  have hint_pos := intervalIntegrable_sixth_within hab hu x h
    fun lam hl ↦ ⟨by nlinarith [hl.1], by nlinarith [hl.2]⟩
  have hint_neg : IntervalIntegrable
      (fun lam ↦
        iteratedDerivWithin 6 u (Set.Icc a b) (x - lam * h) * compactSecondDiffWeight lam)
      MeasureTheory.volume 0 1 := by
    have hsub_arg : ∀ lam : ℝ, x + lam * (-h) = x - lam * h := fun _ ↦ by ring
    simpa only [hsub_arg] using intervalIntegrable_sixth_within hab hu x (-h)
      fun lam hl ↦ ⟨by nlinarith [hl.2], by nlinarith [hl.1]⟩
  have hint_sum : IntervalIntegrable
      (fun lam ↦ (iteratedDerivWithin 6 u (Set.Icc a b) (x - lam * h) +
          iteratedDerivWithin 6 u (Set.Icc a b) (x + lam * h)) * compactSecondDiffWeight lam)
      MeasureTheory.volume 0 1 := by simpa only [add_mul] using hint_neg.add hint_pos
  have hint_bound : IntervalIntegrable
      (fun lam ↦ (2 * M) * compactSecondDiffWeight lam) MeasureTheory.volume 0 1 :=
    ((by unfold compactSecondDiffWeight; fun_prop : Continuous compactSecondDiffWeight)
      |>.intervalIntegrable 0 1).const_mul (2 * M)
  have hpt : ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      |(iteratedDerivWithin 6 u (Set.Icc a b) (x - lam * h) +
          iteratedDerivWithin 6 u (Set.Icc a b) (x + lam * h)) * compactSecondDiffWeight lam| ≤
        (2 * M) * compactSecondDiffWeight lam := fun lam hlam ↦ by
    have hw_nn := compactSecondDiffWeight_nonneg hlam.1 hlam.2
    rw [abs_mul, abs_of_nonneg hw_nn]
    have h1 := hM (x - lam * h) ⟨by nlinarith [hlam.2], by nlinarith [hlam.1]⟩
    have h2 := hM (x + lam * h) ⟨by nlinarith [hlam.1], by nlinarith [hlam.2]⟩
    exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by linarith)) hw_nn
  have habs_int : |∫ lam in (0 : ℝ)..1,
      (iteratedDerivWithin 6 u (Set.Icc a b) (x - lam * h) +
        iteratedDerivWithin 6 u (Set.Icc a b) (x + lam * h)) *
      compactSecondDiffWeight lam| ≤ (3 / 2 : ℝ) * M :=
    (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans <|
      (intervalIntegral.integral_mono_on zero_le_one hint_sum.abs hint_bound hpt).trans_eq <| by
        rw [intervalIntegral.integral_const_mul, integral_compactSecondDiffWeight]; ring
  calc (h ^ 4 / 360) * |∫ lam in (0 : ℝ)..1,
          (iteratedDerivWithin 6 u (Set.Icc a b) (x - lam * h) +
            iteratedDerivWithin 6 u (Set.Icc a b) (x + lam * h)) *
          compactSecondDiffWeight lam|
      ≤ (h ^ 4 / 360) * ((3 / 2 : ℝ) * M) :=
        mul_le_mul_of_nonneg_left habs_int (by positivity)
    _ = (h ^ 4 / 240) * M := by ring

/-- **Global `C⁶` Numerov Peano-kernel remainder** for every `u ∈ C⁶(ℝ)` and `h ≠ 0`. -/
theorem compact_second_diff_peano_remainder {u : ℝ → ℝ} {x h : ℝ} (hh : h ≠ 0)
    (hu : ContDiff ℝ 6 u) :
    (1 / 12 : ℝ) * (iteratedDeriv 2 u (x - h) + 10 * iteratedDeriv 2 u x +
        iteratedDeriv 2 u (x + h)) =
      (u (x - h) - 2 * u x + u (x + h)) / h ^ 2 +
        (h ^ 4 / 360) * ∫ lam in (0 : ℝ)..1,
          (iteratedDeriv 6 u (x - lam * h) + iteratedDeriv 6 u (x + lam * h)) *
          compactSecondDiffWeight lam := by
  have hpos : 0 < |h| := abs_pos.mpr hh
  set a := x - |h| - 1
  set b := x + |h| + 1
  have hs : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc (by dsimp [a, b]; linarith)
  have heq : ∀ k : ℕ, (k : ℕ∞ω) ≤ 6 → ∀ y ∈ Set.Ioo a b,
      iteratedDerivWithin k u (Set.Icc a b) y = iteratedDeriv k u y := fun k hk y hy ↦
    iteratedDerivWithin_eq_iteratedDeriv hs ((hu.contDiffAt).of_le hk) ⟨hy.1.le, hy.2.le⟩
  have hw := compact_second_diff_peano_remainder_within (a := a) (b := b) (x := x) (h := |h|)
    (by dsimp [a]; linarith) (by dsimp [b]; linarith) hpos hu.contDiffOn
  rw [heq 2 (by norm_num) (x - |h|) ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩,
    heq 2 (by norm_num) x ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩,
    heq 2 (by norm_num) (x + |h|) ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩] at hw
  have hint_eq :
      (∫ lam in (0 : ℝ)..1,
          (iteratedDerivWithin 6 u (Set.Icc a b) (x - lam * |h|) +
            iteratedDerivWithin 6 u (Set.Icc a b) (x + lam * |h|)) *
          compactSecondDiffWeight lam) =
        ∫ lam in (0 : ℝ)..1,
          (iteratedDeriv 6 u (x - lam * h) + iteratedDeriv 6 u (x + lam * h)) *
          compactSecondDiffWeight lam := by
    refine intervalIntegral.integral_congr fun lam hlam ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hlam
    rw [heq 6 le_rfl (x - lam * |h|) ⟨by dsimp [a]; nlinarith [hlam.2],
        by dsimp [b]; nlinarith [hlam.1]⟩,
      heq 6 le_rfl (x + lam * |h|) ⟨by dsimp [a]; nlinarith [hlam.1],
        by dsimp [b]; nlinarith [hlam.2]⟩]
    rcases le_or_gt 0 h with hh0 | hh0
    · rw [abs_of_nonneg hh0]
    · rw [abs_of_neg hh0, show x - lam * -h = x + lam * h by ring,
        show x + lam * -h = x - lam * h by ring, add_comm (iteratedDeriv 6 u (x + lam * h))]
  rw [hint_eq, sq_abs, show |h| ^ 4 = h ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs,
    ← pow_mul]] at hw
  rcases le_or_gt 0 h with hh0 | hh0
  · rwa [abs_of_nonneg hh0] at hw
  · rw [abs_of_neg hh0, show x - -h = x + h by ring, show x + -h = x - h by ring] at hw
    rw [show u (x - h) - 2 * u x + u (x + h) = u (x + h) - 2 * u x + u (x - h) by ring]
    linarith

/-- **Sharp `h⁴ / 240` fourth-order compact truncation error bound** for `u ∈ C⁶(ℝ)` (`h > 0`). -/
theorem abs_compact_second_diff_error_le {u : ℝ → ℝ} {x h M : ℝ} (hh : 0 < h)
    (hu : ContDiff ℝ 6 u)
    (hM : ∀ y ∈ Set.Icc (x - h) (x + h), |iteratedDeriv 6 u y| ≤ M) :
    |(1 / 12 : ℝ) * (iteratedDeriv 2 u (x - h) + 10 * iteratedDeriv 2 u x +
        iteratedDeriv 2 u (x + h)) -
      (u (x - h) - 2 * u x + u (x + h)) / h ^ 2| ≤ (h ^ 4 / 240) * M := by
  set a := x - h - 1
  set b := x + h + 1
  have hs : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc (by dsimp [a, b]; linarith)
  have heq : ∀ k : ℕ, (k : ℕ∞ω) ≤ 6 → ∀ y ∈ Set.Ioo a b,
      iteratedDerivWithin k u (Set.Icc a b) y = iteratedDeriv k u y := fun k hk y hy ↦
    iteratedDerivWithin_eq_iteratedDeriv hs ((hu.contDiffAt).of_le hk) ⟨hy.1.le, hy.2.le⟩
  rw [← heq 2 (by norm_num) (x - h) ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩,
    ← heq 2 (by norm_num) x ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩,
    ← heq 2 (by norm_num) (x + h) ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩]
  refine abs_compact_second_diff_error_within_le (by dsimp [a]; linarith)
    (by dsimp [b]; linarith) hh hu.contDiffOn fun y hy ↦ ?_
  rw [heq 6 le_rfl y ⟨by dsimp [a]; linarith [hy.1], by dsimp [b]; linarith [hy.2]⟩]
  exact hM y hy

end NumericalAnalysis

/-! ### 5. Bilateral `ℓ²(ℤ)` Compact Averaging Operator and Exact Inverse Norm `3 / 2` -/

namespace lp

private lemma memℓp_int_shift {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞}
    (u : lp (fun _ : ℤ ↦ E) p) (d : ℤ) : Memℓp (fun i : ℤ ↦ u (i + d)) p := by
  have h := (lp.memℓp u).indicator_comp (s := Set.univ) (g := fun i : ℤ ↦ i + d)
    fun _ _ _ _ h ↦ add_right_cancel h
  rwa [Set.indicator_univ] at h

/-- Universe-polymorphic isometric bilateral left-shift `(S u)_i = u_{i + 1}` on `ℓ^p(ℤ, E)` with
inverse right-shift `(S⁻¹ u)_i = u_{i - 1}`. -/
noncomputable def bilateralShift (p : ℝ≥0∞) [Fact (1 ≤ p)] (𝕜 E : Type*) [NormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    lp (fun _ : ℤ ↦ E) p ≃ₗᵢ[𝕜] lp (fun _ : ℤ ↦ E) p :=
  LinearIsometryEquiv.ofBounds
    { toFun := fun u ↦ ⟨fun i ↦ u (i + 1), memℓp_int_shift u 1⟩
      invFun := fun u ↦ ⟨fun i ↦ u (i - 1), by
        change Memℓp (fun i : ℤ ↦ u (i - 1)) p
        simpa only [sub_eq_add_neg] using memℓp_int_shift u (-1)⟩
      left_inv := fun u ↦ by ext i; simp
      right_inv := fun u ↦ by ext i; simp
      map_add' := fun _ _ ↦ by ext i; rfl
      map_smul' := fun _ _ ↦ by ext i; rfl }
    (fun u ↦ lp.norm_le_of_forall_eq_indicator_comp
      (s := Set.univ) (g := fun i : ℤ ↦ i + 1) (fun _ _ _ _ h ↦ add_right_cancel h)
      fun i ↦ by simp)
    (fun u ↦ lp.norm_le_of_forall_eq_indicator_comp
      (s := Set.univ) (g := fun i : ℤ ↦ i - 1) (fun _ _ _ _ h ↦ sub_left_inj.mp h)
      fun i ↦ by simp)

theorem bilateralShift_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (𝕜 E : Type*) [NormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (u : lp (fun _ : ℤ ↦ E) p) :
    (bilateralShift p 𝕜 E u : ℤ → E) = fun i ↦ u (i + 1) := by rfl

@[simp, grind =]
theorem bilateralShift_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (𝕜 E : Type*) [NormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (u : lp (fun _ : ℤ ↦ E) p) (i : ℤ) :
    bilateralShift p 𝕜 E u i = u (i + 1) := by rfl

@[simp, grind =]
theorem bilateralShift_symm_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (𝕜 E : Type*) [NormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (u : lp (fun _ : ℤ ↦ E) p) (i : ℤ) :
    (bilateralShift p 𝕜 E).symm u i = u (i - 1) := by rfl

end lp

namespace NumericalAnalysis

/-- Bilateral fourth-order compact (Numerov) averaging operator on `ℓ²(ℤ, ℝ)` with stencil
`(A u)_i = (1 / 12) u_{i - 1} + (5 / 6) u_i + (1 / 12) u_{i + 1}`. -/
noncomputable def compactAvgBilateralCLM :
    lp (fun _ : ℤ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℤ ↦ ℝ) 2 :=
  (1 / 12 : ℝ) • (lp.bilateralShift 2 ℝ ℝ).symm.toLinearIsometry.toContinuousLinearMap +
    (5 / 6 : ℝ) • ContinuousLinearMap.id ℝ (lp (fun _ : ℤ ↦ ℝ) 2) +
    (1 / 12 : ℝ) • (lp.bilateralShift 2 ℝ ℝ).toLinearIsometry.toContinuousLinearMap

theorem compactAvgBilateralCLM_def :
    compactAvgBilateralCLM =
      (1 / 12 : ℝ) • (lp.bilateralShift 2 ℝ ℝ).symm.toLinearIsometry.toContinuousLinearMap +
        (5 / 6 : ℝ) • ContinuousLinearMap.id ℝ (lp (fun _ : ℤ ↦ ℝ) 2) +
        (1 / 12 : ℝ) • (lp.bilateralShift 2 ℝ ℝ).toLinearIsometry.toContinuousLinearMap := by rfl

@[simp, grind =]
theorem compactAvgBilateralCLM_apply (u : lp (fun _ : ℤ ↦ ℝ) 2) (i : ℤ) :
    compactAvgBilateralCLM u i =
      (1 / 12 : ℝ) * u (i - 1) + (5 / 6 : ℝ) * u i + (1 / 12 : ℝ) * u (i + 1) := by
  rw [compactAvgBilateralCLM_def]
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    lp.bilateralShift_apply, lp.bilateralShift_symm_apply]

private lemma exists_twoSidedInverse_compactAvgBilateralCLM :
    ∃ R : lp (fun _ : ℤ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℤ ↦ ℝ) 2,
      compactAvgBilateralCLM * R = 1 ∧ R * compactAvgBilateralCLM = 1 := by
  let S := (lp.bilateralShift 2 ℝ ℝ).toLinearIsometry.toContinuousLinearMap
  let Sinv := (lp.bilateralShift 2 ℝ ℝ).symm.toLinearIsometry.toContinuousLinearMap
  let B : lp (fun _ : ℤ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℤ ↦ ℝ) 2 := (1 / 10 : ℝ) • (Sinv + S)
  have hB_le : ‖B‖ ≤ 1 / 5 := by
    refine ContinuousLinearMap.opNorm_le_bound B (by norm_num) fun u ↦ ?_
    simp only [B, smul_apply, add_apply, norm_smul, Real.norm_eq_abs]
    have hS : ‖S u‖ = ‖u‖ := (lp.bilateralShift 2 ℝ ℝ).norm_map u
    have hSi : ‖Sinv u‖ = ‖u‖ := (lp.bilateralShift 2 ℝ ℝ).symm.norm_map u
    have htri : ‖Sinv u + S u‖ ≤ 2 * ‖u‖ := by linarith [norm_add_le (Sinv u) (S u), hS, hSi]
    rw [show |(1 / 10 : ℝ)| = 1 / 10 by norm_num]; linarith
  have hB_lt : ‖B‖ < 1 := lt_of_le_of_lt hB_le (by norm_num)
  have hdecomp : compactAvgBilateralCLM = (5 / 6 : ℝ) • (1 + B) := by
    ext u i; rw [compactAvgBilateralCLM_apply]
    simp only [B, S, Sinv, smul_apply, add_apply, one_apply_eq_self,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      lp.bilateralShift_apply, lp.bilateralShift_symm_apply]; ring
  let uB := (NormedRing.isUnit_one_add_of_norm_lt_one hB_lt).unit
  have huB : (uB : lp (fun _ : ℤ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℤ ↦ ℝ) 2) = 1 + B := IsUnit.unit_spec _
  refine ⟨(6 / 5 : ℝ) • (↑uB⁻¹ : lp (fun _ : ℤ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℤ ↦ ℝ) 2), ?_, ?_⟩
  · rw [hdecomp, smul_mul_smul_comm, ← huB, Units.mul_inv]; norm_num
  · rw [hdecomp, smul_mul_smul_comm, ← huB, Units.inv_mul]; norm_num

/-- `NumericalAnalysis.compactAvgBilateralCLM` is a unit in the Banach algebra of bounded linear
operators on `ℓ²(ℤ, ℝ)`. -/
theorem isUnit_compactAvgBilateralCLM : IsUnit compactAvgBilateralCLM := by
  obtain ⟨R, h1, h2⟩ := exists_twoSidedInverse_compactAvgBilateralCLM
  exact ⟨⟨compactAvgBilateralCLM, R, h1, h2⟩, rfl⟩

/-- Continuous linear equivalence on `ℓ²(ℤ, ℝ)` induced by `compactAvgBilateralCLM`. -/
noncomputable def compactAvgBilateralEquiv :
    lp (fun _ : ℤ ↦ ℝ) 2 ≃L[ℝ] lp (fun _ : ℤ ↦ ℝ) 2 :=
  ContinuousLinearEquiv.equivOfInverse' compactAvgBilateralCLM
    exists_twoSidedInverse_compactAvgBilateralCLM.choose
    exists_twoSidedInverse_compactAvgBilateralCLM.choose_spec.1
    exists_twoSidedInverse_compactAvgBilateralCLM.choose_spec.2

theorem compactAvgBilateralEquiv_def :
    compactAvgBilateralEquiv.toContinuousLinearMap = compactAvgBilateralCLM := by rfl

@[simp, grind =]
theorem compactAvgBilateralEquiv_apply (u : lp (fun _ : ℤ ↦ ℝ) 2) :
    compactAvgBilateralEquiv u = compactAvgBilateralCLM u := by rfl

/-- `NumericalAnalysis.compactAvgBilateralCLM` is symmetric with respect to the `ℓ²(ℤ)` inner
product: `⟪A u, v⟫ = ⟪u, A v⟫`. -/
theorem inner_compactAvgBilateralCLM_eq (u v : lp (fun _ : ℤ ↦ ℝ) 2) :
    ⟪compactAvgBilateralCLM u, v⟫_ℝ = ⟪u, compactAvgBilateralCLM v⟫_ℝ := by
  rw [compactAvgBilateralCLM_def]
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry]
  rw [(lp.bilateralShift 2 ℝ ℝ).symm.inner_map_eq_flip u v, LinearIsometryEquiv.symm_symm,
    (lp.bilateralShift 2 ℝ ℝ).inner_map_eq_flip u v]; ring

/-- Sharp coercivity bound `(2 / 3) ‖u‖² ≤ ⟪A u, u⟫` on `ℓ²(ℤ, ℝ)`. -/
theorem two_thirds_mul_norm_sq_le_inner_compactAvgBilateralCLM (u : lp (fun _ : ℤ ↦ ℝ) 2) :
    (2 / 3 : ℝ) * ‖u‖ ^ 2 ≤ ⟪compactAvgBilateralCLM u, u⟫_ℝ := by
  rw [compactAvgBilateralCLM_def]
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_left,
    real_inner_smul_left, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, real_inner_self_eq_norm_sq]
  have h1 := abs_real_inner_le_norm ((lp.bilateralShift 2 ℝ ℝ).symm u) u
  have h2 := abs_real_inner_le_norm (lp.bilateralShift 2 ℝ ℝ u) u
  rw [(lp.bilateralShift 2 ℝ ℝ).symm.norm_map, ← sq] at h1
  rw [(lp.bilateralShift 2 ℝ ℝ).norm_map, ← sq] at h2
  linarith [(abs_le.mp h1).1, (abs_le.mp h2).1]

/-- Lower norm bound `(2 / 3) ‖u‖ ≤ ‖A u‖` for every `u ∈ ℓ²(ℤ, ℝ)`. -/
theorem two_thirds_mul_norm_le_compactAvgBilateralCLM (u : lp (fun _ : ℤ ↦ ℝ) 2) :
    (2 / 3 : ℝ) * ‖u‖ ≤ ‖compactAvgBilateralCLM u‖ := by
  by_cases hu : ‖u‖ = 0
  · rw [hu, mul_zero]; exact norm_nonneg _
  · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu)
    nlinarith [real_inner_le_norm (compactAvgBilateralCLM u) u,
      two_thirds_mul_norm_sq_le_inner_compactAvgBilateralCLM u]

/-- Pointwise inverse norm bound `‖A⁻¹ v‖ ≤ (3 / 2) ‖v‖` on `ℓ²(ℤ, ℝ)`. -/
theorem norm_compactAvgBilateralEquiv_symm_apply_le (v : lp (fun _ : ℤ ↦ ℝ) 2) :
    ‖compactAvgBilateralEquiv.symm v‖ ≤ (3 / 2 : ℝ) * ‖v‖ := by
  have h := two_thirds_mul_norm_le_compactAvgBilateralCLM (compactAvgBilateralEquiv.symm v)
  rw [show compactAvgBilateralCLM (compactAvgBilateralEquiv.symm v) = v from
    compactAvgBilateralEquiv.apply_symm_apply v] at h
  linarith

private def altSign (i : ℤ) : ℝ := if Even i then 1 else -1

private lemma altSign_sq (i : ℤ) : altSign i ^ 2 = 1 := by
  by_cases h : Even i <;> simp [altSign, h]

private lemma abs_altSign (i : ℤ) : |altSign i| = 1 := by
  by_cases h : Even i <;> simp [altSign, h]

private lemma altSign_add_one (i : ℤ) : altSign (i + 1) = -altSign i := by
  have hev : Even (i + 1) ↔ ¬ Even i := Int.even_add_one
  by_cases h : Even i <;> simp [altSign, hev, h]

private lemma altSign_sub_one (i : ℤ) : altSign (i - 1) = -altSign i := by
  have h := altSign_add_one (i - 1); rw [sub_add_cancel] at h; linarith

private noncomputable def altPulse (N : ℕ) : lp (fun _ : ℤ ↦ ℝ) 2 :=
  ∑ i ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
    altSign i • lp.single (E := fun _ : ℤ ↦ ℝ) 2 i (1 : ℝ)

private lemma altPulse_apply (N : ℕ) (j : ℤ) :
    altPulse N j = if j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then altSign j else 0 := by
  have heval := map_sum (lp.evalCLM ℝ (fun _ : ℤ ↦ ℝ) 2 j)
    (fun i : ℤ ↦ altSign i • lp.single (E := fun _ : ℤ ↦ ℝ) 2 i (1 : ℝ))
    (Finset.Icc (-(N : ℤ)) (N : ℤ))
  change lp.evalCLM ℝ (fun _ : ℤ ↦ ℝ) 2 j (altPulse N) = _
  rw [altPulse, heval]
  have hterm : ∀ i : ℤ,
      lp.evalCLM ℝ (fun _ : ℤ ↦ ℝ) 2 j
          (altSign i • lp.single (E := fun _ : ℤ ↦ ℝ) 2 i (1 : ℝ)) =
        if i = j then altSign j else 0 := fun i ↦ by
    change (altSign i • lp.single (E := fun _ : ℤ ↦ ℝ) 2 i (1 : ℝ) : lp (fun _ : ℤ ↦ ℝ) 2) j = _
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply, Pi.single_apply]
    by_cases hij : j = i
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  simp_rw [hterm]; simp [Finset.sum_ite_eq']

private lemma norm_sq_altPulse (N : ℕ) : ‖altPulse N‖ ^ 2 = 2 * (N : ℝ) + 1 := by
  rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum]
  have hzero : ∀ j ∉ Finset.Icc (-(N : ℤ)) (N : ℤ), ⟪altPulse N j, altPulse N j⟫_ℝ = 0 :=
    fun j hj ↦ by simp [altPulse_apply, hj]
  rw [tsum_eq_sum hzero]
  have hterm : ∀ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ⟪altPulse N j, altPulse N j⟫_ℝ = 1 :=
    fun j hj ↦ by
      simp only [RCLike.inner_apply, conj_trivial, altPulse_apply, hj, ↓reduceIte, ← sq,
        altSign_sq]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one, Int.card_Icc]
  rw [show ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 by omega]; push_cast; ring

private lemma norm_sq_compactAvgBilateralCLM_altPulse_le {N : ℕ} (hN : 1 ≤ N) :
    ‖compactAvgBilateralCLM (altPulse N)‖ ^ 2 ≤ (4 / 9 : ℝ) * (2 * (N : ℝ) - 1) + 4 := by
  set v := compactAvgBilateralCLM (altPulse N)
  let T : Finset ℤ := Finset.Icc (-(N : ℤ) - 1) ((N : ℤ) + 1)
  let Iint : Finset ℤ := Finset.Icc (-((N : ℤ) - 1)) ((N : ℤ) - 1)
  let Bbd : Finset ℤ := {-(N : ℤ) - 1, -(N : ℤ), (N : ℤ), (N : ℤ) + 1}
  rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum]
  have hv_zero : ∀ j ∉ T, ⟪v j, v j⟫_ℝ = 0 := fun j hj ↦ by
    have hj' : ¬ (-(N : ℤ) - 1 ≤ j ∧ j ≤ (N : ℤ) + 1) := by simpa [T, Finset.mem_Icc] using hj
    have hm1 : j - 1 ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) := by simp only [Finset.mem_Icc]; omega
    have h0 : j ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) := by simp only [Finset.mem_Icc]; omega
    have hp1 : j + 1 ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) := by simp only [Finset.mem_Icc]; omega
    have hvj : v j = 0 := by simp [v, compactAvgBilateralCLM_apply, altPulse_apply, hm1, h0, hp1]
    simp [hvj]
  rw [tsum_eq_sum hv_zero]
  simp_rw [show ∀ j : ℤ, ⟪v j, v j⟫_ℝ = v j ^ 2 from fun j ↦ by simp [Real.norm_eq_abs]]
  have hv_le_one : ∀ j : ℤ, v j ^ 2 ≤ 1 := fun j ↦ by
    have hu_abs : ∀ k : ℤ, |altPulse N k| ≤ 1 := fun k ↦ by
      rw [altPulse_apply]; split_ifs <;> simp [abs_altSign]
    have hv_abs : |v j| ≤ 1 := by
      rw [show v j = (1 / 12 : ℝ) * altPulse N (j - 1) + (5 / 6 : ℝ) * altPulse N j +
          (1 / 12 : ℝ) * altPulse N (j + 1) from compactAvgBilateralCLM_apply _ _]
      have ht1 := abs_add_le ((1 / 12 : ℝ) * altPulse N (j - 1) + (5 / 6 : ℝ) * altPulse N j)
        ((1 / 12 : ℝ) * altPulse N (j + 1))
      have ht2 := abs_add_le ((1 / 12 : ℝ) * altPulse N (j - 1)) ((5 / 6 : ℝ) * altPulse N j)
      simp only [abs_mul, show |(1 / 12 : ℝ)| = 1 / 12 by norm_num,
        show |(5 / 6 : ℝ)| = 5 / 6 by norm_num] at ht1 ht2
      linarith [hu_abs (j - 1), hu_abs j, hu_abs (j + 1)]
    nlinarith [abs_nonneg (v j), sq_abs (v j)]
  have hsub : T ⊆ Iint ∪ Bbd := fun j hj ↦ by
    simp only [T, Iint, Bbd, Finset.mem_union, Finset.mem_Icc, Finset.mem_insert,
      Finset.mem_singleton] at hj ⊢; omega
  have hint_eq : ∀ j ∈ Iint, v j ^ 2 = 4 / 9 := fun j hj ↦ by
    simp only [Iint, Finset.mem_Icc] at hj
    have hm1 : j - 1 ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by simp only [Finset.mem_Icc]; omega
    have h0 : j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by simp only [Finset.mem_Icc]; omega
    have hp1 : j + 1 ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by simp only [Finset.mem_Icc]; omega
    have hvj : v j = (2 / 3 : ℝ) * altSign j := by
      simp only [v, compactAvgBilateralCLM_apply, altPulse_apply, hm1, h0, hp1, ↓reduceIte,
        altSign_sub_one, altSign_add_one]; ring
    rw [hvj, mul_pow, altSign_sq]; norm_num
  have hcard_int : (Iint.card : ℝ) = 2 * (N : ℝ) - 1 := by
    have hc : Iint.card = 2 * N - 1 := by dsimp [Iint]; rw [Int.card_Icc]; omega
    rw [hc, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hBbd_le : ∑ j ∈ Bbd, v j ^ 2 ≤ 4 := by
    calc ∑ j ∈ Bbd, v j ^ 2
        ≤ ∑ _ ∈ Bbd, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ hv_le_one j
      _ = (Bbd.card : ℝ) := by simp
      _ ≤ 4 := by
          have hcard4 : Bbd.card ≤ 4 := by
            dsimp [Bbd]
            exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ <|
              (Finset.card_insert_le _ _).trans (Nat.succ_le_succ <|
              (Finset.card_insert_le _ _).trans (by simp)))
          exact_mod_cast hcard4
  have hunion : ∑ j ∈ Iint ∪ Bbd, v j ^ 2 ≤ (∑ j ∈ Iint, v j ^ 2) + ∑ j ∈ Bbd, v j ^ 2 := by
    have h := Finset.sum_union_inter (s₁ := Iint) (s₂ := Bbd) (f := fun j ↦ v j ^ 2)
    linarith [Finset.sum_nonneg (s := Iint ∩ Bbd) fun j _ ↦ sq_nonneg (v j)]
  calc ∑ j ∈ T, v j ^ 2
      ≤ ∑ j ∈ Iint ∪ Bbd, v j ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
    _ ≤ (∑ j ∈ Iint, v j ^ 2) + ∑ j ∈ Bbd, v j ^ 2 := hunion
    _ = (4 / 9 : ℝ) * (2 * (N : ℝ) - 1) + ∑ j ∈ Bbd, v j ^ 2 := by
        rw [Finset.sum_congr rfl hint_eq, Finset.sum_const, nsmul_eq_mul, hcard_int, mul_comm]
    _ ≤ (4 / 9 : ℝ) * (2 * (N : ℝ) - 1) + 4 := by linarith

/-- **Exact operator norm `3 / 2` of the bilateral compact averaging inverse on `ℓ²(ℤ, ℝ)`**:
`‖(compactAvgBilateralEquiv.symm : ℓ²(ℤ) →L[ℝ] ℓ²(ℤ))‖ = 3 / 2`. -/
theorem norm_compactAvgBilateralEquiv_symm :
    ‖(compactAvgBilateralEquiv.symm :
      lp (fun _ : ℤ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℤ ↦ ℝ) 2)‖ = 3 / 2 := by
  set Tinv : lp (fun _ : ℤ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℤ ↦ ℝ) 2 :=
    compactAvgBilateralEquiv.symm.toContinuousLinearMap
  apply le_antisymm
  · exact ContinuousLinearMap.opNorm_le_bound Tinv (by norm_num)
      norm_compactAvgBilateralEquiv_symm_apply_le
  · by_contra! hlt
    have hC_nn : 0 ≤ ‖Tinv‖ := norm_nonneg Tinv
    have hgap : 0 < 2 * (1 - (4 / 9 : ℝ) * ‖Tinv‖ ^ 2) := by nlinarith
    obtain ⟨N, hN_gt⟩ := exists_nat_gt
      (max 1 (((32 / 9 : ℝ) * ‖Tinv‖ ^ 2 - 1) / (2 * (1 - (4 / 9 : ℝ) * ‖Tinv‖ ^ 2))))
    have hN1 : 1 ≤ N := by
      have : (1 : ℝ) < N := lt_of_le_of_lt (le_max_left _ _) hN_gt
      exact_mod_cast this.le
    have hN_bound : ((32 / 9 : ℝ) * ‖Tinv‖ ^ 2 - 1) <
        2 * (1 - (4 / 9 : ℝ) * ‖Tinv‖ ^ 2) * (N : ℝ) := by
      have hdiv := lt_of_le_of_lt (le_max_right _ _) hN_gt
      rw [div_lt_iff₀ hgap] at hdiv; linarith
    have hop : ‖altPulse N‖ ≤ ‖Tinv‖ * ‖compactAvgBilateralCLM (altPulse N)‖ := by
      conv_lhs => rw [(compactAvgBilateralEquiv.symm_apply_apply (altPulse N)).symm]
      exact Tinv.le_opNorm _
    have hsq_le : ‖altPulse N‖ ^ 2 ≤
        ‖Tinv‖ ^ 2 * ‖compactAvgBilateralCLM (altPulse N)‖ ^ 2 := by
      nlinarith [norm_nonneg (altPulse N), norm_nonneg (compactAvgBilateralCLM (altPulse N))]
    nlinarith [norm_sq_altPulse N, norm_sq_compactAvgBilateralCLM_altPulse_le hN1]

end NumericalAnalysis

/-! ### 6. Non-Degenerate `Fin 2` and Polynomial Exactness / Sharpness Witnesses -/

namespace Matrix

/-- Explicit `m = 2`, `k = 0` eigenvalue witness: `compactAvgEig 2 0 = 11 / 12`. -/
theorem compactAvgEig_two_zero : compactAvgEig 2 0 = 11 / 12 := by
  rw [compactAvgEig_eq_five_add_cos,
    show ((((0 : Fin 2).1 + 1 : ℝ) * Real.pi) / (((2 : ℕ) : ℝ) + 1)) = Real.pi / 3 by norm_num,
    Real.cos_pi_div_three]
  norm_num

/-- Explicit `m = 2`, `k = 1` eigenvalue witness: `compactAvgEig 2 1 = 3 / 4`. -/
theorem compactAvgEig_two_one : compactAvgEig 2 1 = 3 / 4 := by
  rw [compactAvgEig_eq_five_add_cos,
    show ((((1 : Fin 2).1 + 1 : ℝ) * Real.pi) / (((2 : ℕ) : ℝ) + 1)) =
      Real.pi - Real.pi / 3 by norm_num; ring,
    Real.cos_pi_sub, Real.cos_pi_div_three]
  norm_num

/-- Positive `Fin 2` witness: `compactNegLaplacian1D 2 1` is symmetric positive definite. -/
theorem posDef_compactNegLaplacian1D_two_one : (compactNegLaplacian1D 2 1).PosDef :=
  posDef_compactNegLaplacian1D 2 one_ne_zero

/-- Sharpness `Fin 2` witness: `compactNegLaplacian1D 2 0` is not positive definite. -/
theorem not_posDef_compactNegLaplacian1D_two_zero : ¬ (compactNegLaplacian1D 2 0).PosDef := by
  intro hpd; have hdiag : 0 < compactNegLaplacian1D 2 0 0 0 := hpd.diag_pos; simp at hdiag

end Matrix

namespace NumericalAnalysis

/-- Fourth-order polynomial exactness witness: for `u(t) = t⁴` and any `x` and `h ≠ 0`, the
Numerov compact second-difference stencil has zero truncation error. -/
theorem compact_second_diff_quartic_exact (x : ℝ) {h : ℝ} (hh : h ≠ 0) :
    (1 / 12 : ℝ) *
        (iteratedDeriv 2 (fun t : ℝ ↦ t ^ 4) (x - h) +
          10 * iteratedDeriv 2 (fun t : ℝ ↦ t ^ 4) x +
          iteratedDeriv 2 (fun t : ℝ ↦ t ^ 4) (x + h)) =
      ((x - h) ^ 4 - 2 * x ^ 4 + (x + h) ^ 4) / h ^ 2 := by
  have hu : ContDiff ℝ 6 (fun t : ℝ ↦ t ^ 4) := contDiff_id.pow 4
  have hrem := compact_second_diff_peano_remainder (x := x) hh hu
  have h6 : ∀ y : ℝ, iteratedDeriv 6 (fun t : ℝ ↦ t ^ 4) y = 0 := fun y ↦ by
    rw [iteratedDeriv_pow]; simp
  simp_rw [h6, zero_add, zero_mul, intervalIntegral.integral_zero, mul_zero, add_zero] at hrem
  exact hrem

/-- Sharpness of the `h⁴ / 240` constant on `u(t) = t⁶`: at `x = 0` and `h = 1`, `u⁽⁶⁾ ≡ 720`
achieves equality `|error| = (1⁴ / 240) * 720 = 3`. -/
theorem compact_second_diff_sextic_sharp :
    |(1 / 12 : ℝ) *
        (iteratedDeriv 2 (fun t : ℝ ↦ t ^ 6) (0 - 1) +
          10 * iteratedDeriv 2 (fun t : ℝ ↦ t ^ 6) 0 +
          iteratedDeriv 2 (fun t : ℝ ↦ t ^ 6) (0 + 1)) -
      (((0 - 1 : ℝ) ^ 6 - 2 * (0 : ℝ) ^ 6 + (0 + 1 : ℝ) ^ 6) / (1 : ℝ) ^ 2)| =
      ((1 : ℝ) ^ 4 / 240) * 720 := by
  have hu : ContDiff ℝ 6 (fun t : ℝ ↦ t ^ 6) := contDiff_id.pow 6
  have hrem := compact_second_diff_peano_remainder (x := 0) (h := 1) one_ne_zero hu
  have h6 : ∀ y : ℝ, iteratedDeriv 6 (fun t : ℝ ↦ t ^ 6) y = 720 := fun y ↦ by
    rw [iteratedDeriv_pow]; norm_num [Nat.descFactorial]
  have hint :
      (∫ lam in (0 : ℝ)..1,
          (iteratedDeriv 6 (fun t : ℝ ↦ t ^ 6) (0 - lam * 1) +
            iteratedDeriv 6 (fun t : ℝ ↦ t ^ 6) (0 + lam * 1)) *
          compactSecondDiffWeight lam) = 1080 := by
    simp_rw [h6]
    have hconst : (fun lam : ℝ ↦ ((720 : ℝ) + 720) * compactSecondDiffWeight lam) =
        fun lam : ℝ ↦ (1440 : ℝ) * compactSecondDiffWeight lam := by ext; ring
    rw [hconst, intervalIntegral.integral_const_mul, integral_compactSecondDiffWeight]; norm_num
  have hdiff :
      (1 / 12 : ℝ) *
          (iteratedDeriv 2 (fun t : ℝ ↦ t ^ 6) (0 - 1) +
            10 * iteratedDeriv 2 (fun t : ℝ ↦ t ^ 6) 0 +
            iteratedDeriv 2 (fun t : ℝ ↦ t ^ 6) (0 + 1)) -
        (((0 - 1 : ℝ) ^ 6 - 2 * (0 : ℝ) ^ 6 + (0 + 1 : ℝ) ^ 6) / (1 : ℝ) ^ 2) = 3 := by
    rw [hrem, hint]; norm_num
  rw [hdiff]; norm_num

end NumericalAnalysis
