/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Two-Plane Area Jacobians and Gromov's Average Area Ratio

Pointwise two-plane Gram determinants and area Jacobians for symmetric positive-semidefinite
bilinear forms and linear maps on real inner product spaces, their $O(2)$ orthonormal-basis
invariance, the basis-independent subspace Jacobian on two-dimensional subspaces, the
three-dimensional normal-vector cofactor identity, and the measure-theoretic foundations of
Gromov's average area ratio (both real-valued and extended $[0, \infty]$-valued).

## Main declarations

All public declarations live in `TauCeti`:
- `bilinGramDet2`, `bilinTwoPlaneJacobian`, `bilinGramDet2_nonneg`, `bilinTwoPlaneJacobian_nonneg`,
  `bilinTwoPlaneJacobian_sq`, `bilinGramDet2_pos_iff`, `bilinTwoPlaneJacobian_pos_iff`,
  `bilinTwoPlaneJacobian_smul`, `bilinGramDet2_changeOfBasis`,
  `bilinTwoPlaneJacobian_changeOfBasis`, `bilinTwoPlaneJacobian_orthogonal_invariant`,
  `bilinGramDet2_orthonormalBasis_eq`, `bilinTwoPlaneJacobian_orthonormalBasis_eq`: bilinear
  two-plane Gram determinant and area Jacobian, Cauchy--Schwarz nonnegativity, strict positivity,
  scaling, and $O(2)$ invariance.
- `gramDet2`, `twoPlaneAreaJacobian`, `gramDet2_nonneg`, `twoPlaneAreaJacobian_nonneg`,
  `twoPlaneAreaJacobian_sq`, `gramDet2_pos_iff`, `twoPlaneAreaJacobian_pos_iff`,
  `twoPlaneAreaJacobian_pos_of_linearIndependent`, `gramDet2_changeOfBasis`,
  `twoPlaneAreaJacobian_changeOfBasis`, `twoPlaneAreaJacobian_orthogonal_invariant`,
  `twoPlaneAreaJacobian_orthonormalBasis_eq`, `twoPlaneAreaJacobian_id_of_orthonormal`,
  `twoPlaneAreaJacobian_comp_linearIsometry`, `twoPlaneAreaJacobian_smul`: linear-map two-plane
  Gram determinant and area Jacobian.
- `subspaceTwoPlaneJacobian`, `subspaceBilinTwoPlaneJacobian`,
  `subspaceTwoPlaneJacobian_eq_of_orthonormalBasis`,
  `subspaceBilinTwoPlaneJacobian_eq_of_orthonormalBasis`,
  `subspaceTwoPlaneJacobian_id_of_finrank_eq_two`,
  `subspaceTwoPlaneJacobian_comp_linearIsometry`, `subspaceBilinTwoPlaneJacobian_smul`:
  basis-independent two-plane Jacobians on two-dimensional subspaces.
- `matrixBilinForm`, `bilinGramDet2_eq_adjugate_normal_dim3`,
  `bilinGramDet2_eq_det_mul_inv_normal_dim3`,
  `bilinGramDet2_eq_det_mul_inv_normal_dim3_of_posDef`,
  `bilinTwoPlaneJacobian_eq_sqrt_det_mul_inv_normal_dim3`: three-dimensional normal-vector
  cofactor identity $\mathrm{gramDet}_2(g; e_1, e_2) = \det(A)\langle A^{-1} n, n\rangle$.
- `averageAreaRatio`, `mapAverageAreaRatio`, `eaverageAreaRatio`, `emapAverageAreaRatio`,
  `averageAreaRatio_const`, `averageAreaRatio_one`, `averageAreaRatio_smul`,
  `averageAreaRatio_add`, `averageAreaRatio_nonneg`, `averageAreaRatio_mono`,
  `averageAreaRatio_pos_of_pos`, `mapAverageAreaRatio_eq_mul_averageAreaRatio`,
  `averageAreaRatio_map`, `eaverageAreaRatio_const`, `eaverageAreaRatio_one`,
  `eaverageAreaRatio_const_mul`, `eaverageAreaRatio_mono`,
  `eaverageAreaRatio_eq_top_of_lintegral_eq_top`, `eaverageAreaRatio_ofReal_eq`,
  `eaverageAreaRatio_map`, `emapAverageAreaRatio_eq_mul_eaverageAreaRatio`:
  measure-theoretic Gromov average area ratio, scaling, degree factorization, measure-preserving
  invariance, and $[0, \infty]$-valued extension.
- `bilinTwoPlaneJacobian_diagonal_xy`, `bilinGramDet2_diagonal_cofactor_witness`,
  `twoPlaneAreaJacobian_witness_pos`, `twoPlaneAreaJacobian_witness_zero`,
  `averageAreaRatio_count_bool_witness`, `mapAverageAreaRatio_count_fin4_bool_witness`:
  concrete nontrivial witnesses.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal InnerProductSpace Matrix

noncomputable section

namespace TauCeti

/-! ### 1. Bilinear two-plane Gram determinant and area Jacobian -/

section BilinTwoPlane

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The two-plane Gram determinant $g(u_1, u_1) g(u_2, u_2) - g(u_1, u_2)^2$ of a real bilinear
form `g` on vectors `u₁, u₂`. -/
def bilinGramDet2 (g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u₁ u₂ : V) : ℝ :=
  g u₁ u₁ * g u₂ u₂ - (g u₁ u₂) ^ 2

/-- The two-plane area Jacobian $\sqrt{g(u_1, u_1) g(u_2, u_2) - g(u_1, u_2)^2}$ of a real
bilinear form `g` on vectors `u₁, u₂`. -/
def bilinTwoPlaneJacobian (g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u₁ u₂ : V) : ℝ :=
  √(bilinGramDet2 g u₁ u₂)

theorem bilinGramDet2_def (g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u₁ u₂ : V) :
    bilinGramDet2 g u₁ u₂ = g u₁ u₁ * g u₂ u₂ - (g u₁ u₂) ^ 2 := by rfl

theorem bilinTwoPlaneJacobian_def (g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u₁ u₂ : V) :
    bilinTwoPlaneJacobian g u₁ u₂ = √(bilinGramDet2 g u₁ u₂) := by rfl

@[simp] theorem bilinGramDet2_zero_left (g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u₂ : V) :
    bilinGramDet2 g 0 u₂ = 0 := by
  simp [bilinGramDet2_def]

@[simp] theorem bilinGramDet2_zero_right (g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u₁ : V) :
    bilinGramDet2 g u₁ 0 = 0 := by
  simp [bilinGramDet2_def]

@[simp] theorem bilinGramDet2_self (g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u : V) :
    bilinGramDet2 g u u = 0 := by
  simp [bilinGramDet2_def, sq]

@[simp] theorem bilinTwoPlaneJacobian_zero_left (g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u₂ : V) :
    bilinTwoPlaneJacobian g 0 u₂ = 0 := by
  simp [bilinTwoPlaneJacobian_def]

@[simp] theorem bilinTwoPlaneJacobian_zero_right (g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u₁ : V) :
    bilinTwoPlaneJacobian g u₁ 0 = 0 := by
  simp [bilinTwoPlaneJacobian_def]

@[simp] theorem bilinTwoPlaneJacobian_self (g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u : V) :
    bilinTwoPlaneJacobian g u u = 0 := by
  simp [bilinTwoPlaneJacobian_def]

/-- Swapping `u₁` and `u₂` leaves `bilinGramDet2 g u₁ u₂` unchanged when `g` is symmetric. -/
theorem bilinGramDet2_comm {g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hsym : ∀ u v, g u v = g v u) (u₁ u₂ : V) :
    bilinGramDet2 g u₁ u₂ = bilinGramDet2 g u₂ u₁ := by
  simp only [bilinGramDet2_def, hsym u₁ u₂, mul_comm]

/-- Swapping `u₁` and `u₂` leaves `bilinTwoPlaneJacobian g u₁ u₂` unchanged when `g` is
symmetric. -/
theorem bilinTwoPlaneJacobian_comm {g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hsym : ∀ u v, g u v = g v u)
    (u₁ u₂ : V) :
    bilinTwoPlaneJacobian g u₁ u₂ = bilinTwoPlaneJacobian g u₂ u₁ := by
  simp only [bilinTwoPlaneJacobian_def, bilinGramDet2_comm hsym]

/-- Scaling `g` by `c` scales `bilinGramDet2` by `c ^ 2`. -/
theorem bilinGramDet2_smul (c : ℝ) (g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u₁ u₂ : V) :
    bilinGramDet2 (c • g) u₁ u₂ = c ^ 2 * bilinGramDet2 g u₁ u₂ := by
  simp only [bilinGramDet2_def, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- Scaling `g` by `c ≥ 0` scales `bilinTwoPlaneJacobian` linearly by `c`. -/
theorem bilinTwoPlaneJacobian_smul {c : ℝ} (hc : 0 ≤ c) (g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u₁ u₂ : V) :
    bilinTwoPlaneJacobian (c • g) u₁ u₂ = c * bilinTwoPlaneJacobian g u₁ u₂ := by
  rw [bilinTwoPlaneJacobian_def, bilinGramDet2_smul, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq hc, bilinTwoPlaneJacobian_def]

/-- **Cauchy--Schwarz nonnegativity**: for any symmetric positive-semidefinite bilinear form `g`,
the two-plane Gram determinant `bilinGramDet2 g u₁ u₂` is nonnegative. -/
theorem bilinGramDet2_nonneg {g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hsym : ∀ u v, g u v = g v u)
    (hpsd : ∀ v, 0 ≤ g v v) (u₁ u₂ : V) :
    0 ≤ bilinGramDet2 g u₁ u₂ := by
  have hquad (t : ℝ) : 0 ≤ g u₁ u₁ + 2 * t * g u₁ u₂ + t ^ 2 * g u₂ u₂ := by
    have h := hpsd (u₁ + t • u₂)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hsym u₂ u₁] at h
    linarith
  rw [bilinGramDet2_def]
  rcases (hpsd u₂).eq_or_lt with h0 | hpos
  · have hcross : g u₁ u₂ = 0 := by
      by_contra hne
      have h1 := hquad (-(g u₁ u₁ + 1) / (2 * g u₁ u₂))
      rw [← h0, mul_zero, add_zero] at h1
      have h2 : 2 * (-(g u₁ u₁ + 1) / (2 * g u₁ u₂)) * g u₁ u₂ = -(g u₁ u₁ + 1) := by
        field_simp [hne]
      linarith
    rw [← h0, hcross]
    norm_num
  · have h1 := hquad (-(g u₁ u₂) / g u₂ u₂)
    have h2 : (g u₁ u₁ + 2 * (-(g u₁ u₂) / g u₂ u₂) * g u₁ u₂ +
        (-(g u₁ u₂) / g u₂ u₂) ^ 2 * g u₂ u₂) * g u₂ u₂ =
        g u₁ u₁ * g u₂ u₂ - (g u₁ u₂) ^ 2 := by
      field_simp [hpos.ne']
      ring
    nlinarith

/-- The two-plane area Jacobian is always nonnegative. -/
theorem bilinTwoPlaneJacobian_nonneg (g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u₁ u₂ : V) :
    0 ≤ bilinTwoPlaneJacobian g u₁ u₂ :=
  Real.sqrt_nonneg _

/-- For a symmetric positive-semidefinite bilinear form `g`, squaring `bilinTwoPlaneJacobian`
recovers `bilinGramDet2`. -/
theorem bilinTwoPlaneJacobian_sq {g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hsym : ∀ u v, g u v = g v u)
    (hpsd : ∀ v, 0 ≤ g v v) (u₁ u₂ : V) :
    bilinTwoPlaneJacobian g u₁ u₂ ^ 2 = bilinGramDet2 g u₁ u₂ :=
  Real.sq_sqrt (bilinGramDet2_nonneg hsym hpsd u₁ u₂)

/-- For a symmetric positive-definite bilinear form `g`, `0 < bilinGramDet2 g u₁ u₂` holds if and
only if `u₁` and `u₂` are linearly independent. -/
theorem bilinGramDet2_pos_iff {g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hsym : ∀ u v, g u v = g v u)
    (hpd : ∀ v, v ≠ 0 → 0 < g v v) (u₁ u₂ : V) :
    0 < bilinGramDet2 g u₁ u₂ ↔ LinearIndependent ℝ ![u₁, u₂] := by
  constructor
  · intro hpos
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_two] at hc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hc
    have hc0 : c 0 = 0 := by
      by_contra h0
      have hu1 : u₁ = (-(c 1 / c 0)) • u₂ := by
        have h1 : c 0 • u₁ = -(c 1 • u₂) := eq_neg_of_add_eq_zero_left hc
        calc u₁ = (c 0)⁻¹ • (c 0 • u₁) := by rw [smul_smul, inv_mul_cancel₀ h0, one_smul]
          _ = (c 0)⁻¹ • (-(c 1 • u₂)) := by rw [h1]
          _ = (-(c 1 / c 0)) • u₂ := by rw [smul_neg, smul_smul, ← neg_smul]; ring_nf
      rw [bilinGramDet2_def, hu1] at hpos
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at hpos
      have : -(c 1 / c 0) * (-(c 1 / c 0) * g u₂ u₂) * g u₂ u₂ -
          (-(c 1 / c 0) * g u₂ u₂) ^ 2 = 0 := by ring
      linarith
    have hc1 : c 1 = 0 := by
      by_contra h1
      rw [hc0, zero_smul, zero_add] at hc
      have hu2 : u₂ = 0 := (smul_eq_zero.mp hc).resolve_left h1
      rw [hu2, bilinGramDet2_zero_right] at hpos
      exact lt_irrefl 0 hpos
    intro i
    fin_cases i
    · exact hc0
    · exact hc1
  · intro hli
    have hu2 : u₂ ≠ 0 := by
      have h := hli.ne_zero (1 : Fin 2)
      simpa using h
    have hg2 : 0 < g u₂ u₂ := hpd u₂ hu2
    set t : ℝ := -(g u₁ u₂) / g u₂ u₂
    have hw_ne : u₁ + t • u₂ ≠ 0 := by
      intro hw
      have h := Fintype.linearIndependent_iff.mp hli ![1, t]
        (by simpa [Fin.sum_univ_two] using hw) (0 : Fin 2)
      norm_num at h
    have hw_pos : 0 < g (u₁ + t • u₂) (u₁ + t • u₂) := hpd _ hw_ne
    have hexpand : g (u₁ + t • u₂) (u₁ + t • u₂) =
        bilinGramDet2 g u₁ u₂ / g u₂ u₂ := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hsym u₂ u₁, bilinGramDet2_def, t]
      field_simp [hg2.ne']
      ring
    rw [hexpand, div_pos_iff_of_pos_right hg2] at hw_pos
    exact hw_pos

/-- For a symmetric positive-definite bilinear form `g`, `0 < bilinTwoPlaneJacobian g u₁ u₂` holds
if and only if `u₁` and `u₂` are linearly independent. -/
theorem bilinTwoPlaneJacobian_pos_iff {g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hsym : ∀ u v, g u v = g v u)
    (hpd : ∀ v, v ≠ 0 → 0 < g v v) (u₁ u₂ : V) :
    0 < bilinTwoPlaneJacobian g u₁ u₂ ↔ LinearIndependent ℝ ![u₁, u₂] := by
  rw [bilinTwoPlaneJacobian_def, Real.sqrt_pos, bilinGramDet2_pos_iff hsym hpd]

/-- **Change-of-basis determinant law**: transforming `(u₁, u₂)` by a $2 \times 2$ matrix `M`
multiplies `bilinGramDet2` by `(det M) ^ 2`. -/
theorem bilinGramDet2_changeOfBasis {g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hsym : ∀ u v, g u v = g v u)
    (M : Matrix (Fin 2) (Fin 2) ℝ) (u₁ u₂ : V) :
    bilinGramDet2 g (M 0 0 • u₁ + M 1 0 • u₂) (M 0 1 • u₁ + M 1 1 • u₂) =
      M.det ^ 2 * bilinGramDet2 g u₁ u₂ := by
  simp only [bilinGramDet2_def, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, hsym u₂ u₁, Matrix.det_fin_two]
  ring

/-- Transforming `(u₁, u₂)` by a $2 \times 2$ matrix `M` scales `bilinTwoPlaneJacobian` by
`|det M|`. -/
theorem bilinTwoPlaneJacobian_changeOfBasis {g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hsym : ∀ u v, g u v = g v u)
    (M : Matrix (Fin 2) (Fin 2) ℝ) (u₁ u₂ : V) :
    bilinTwoPlaneJacobian g (M 0 0 • u₁ + M 1 0 • u₂) (M 0 1 • u₁ + M 1 1 • u₂) =
      |M.det| * bilinTwoPlaneJacobian g u₁ u₂ := by
  rw [bilinTwoPlaneJacobian_def, bilinGramDet2_changeOfBasis hsym,
    Real.sqrt_mul (sq_nonneg M.det), Real.sqrt_sq_eq_abs, bilinTwoPlaneJacobian_def]

/-- **$O(2)$ invariance of `bilinTwoPlaneJacobian`**: any orthogonal $2 \times 2$ matrix `M`
satisfying `Mᵀ * M = 1` preserves `bilinTwoPlaneJacobian`. -/
theorem bilinTwoPlaneJacobian_orthogonal_invariant {g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (hsym : ∀ u v, g u v = g v u) {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : Mᵀ * M = 1)
    (u₁ u₂ : V) :
    bilinTwoPlaneJacobian g (M 0 0 • u₁ + M 1 0 • u₂) (M 0 1 • u₁ + M 1 1 • u₂) =
      bilinTwoPlaneJacobian g u₁ u₂ := by
  have hdet_sq : M.det ^ 2 = 1 := by
    have h := congrArg Matrix.det hM
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at h
    exact h
  have habs : |M.det| = 1 := by
    rw [← Real.sqrt_sq_eq_abs, hdet_sq, Real.sqrt_one]
  rw [bilinTwoPlaneJacobian_changeOfBasis hsym, habs, one_mul]

end BilinTwoPlane

section BilinOrthonormalInvariance

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem transitionMatrix_orthogonal {P : Submodule ℝ V}
    (b₁ b₂ : OrthonormalBasis (Fin 2) ℝ P) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ inner ℝ (b₁ i) (b₂ j)
    Mᵀ * M = 1 := by
  intro M
  ext j k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply, M]
  have hsum : ∑ i : Fin 2, inner ℝ (b₁ i) (b₂ j) * inner ℝ (b₁ i) (b₂ k) =
      inner ℝ (b₂ j) (b₂ k) := by
    have h := b₁.sum_inner_mul_inner (b₂ j) (b₂ k)
    simpa only [real_inner_comm (b₂ j) (b₁ _)] using h
  rw [hsum]
  by_cases hjk : j = k
  · subst hjk
    simp [b₂.orthonormal.1 j]
  · simp [hjk, b₂.orthonormal.2 hjk]

/-- **Orthonormal-basis invariance of `bilinGramDet2`**: any two orthonormal bases `b₁, b₂` of a
two-dimensional subspace `P ≤ V` yield the same `bilinGramDet2` for any symmetric bilinear
form `g`. -/
theorem bilinGramDet2_orthonormalBasis_eq {g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hsym : ∀ u v, g u v = g v u)
    {P : Submodule ℝ V} (b₁ b₂ : OrthonormalBasis (Fin 2) ℝ P) :
    bilinGramDet2 g (b₂ 0 : V) (b₂ 1 : V) = bilinGramDet2 g (b₁ 0 : V) (b₁ 1 : V) := by
  set M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ inner ℝ (b₁ i) (b₂ j)
  have hrep (j : Fin 2) : (b₂ j : V) = M 0 j • (b₁ 0 : V) + M 1 j • (b₁ 1 : V) := by
    have h := congrArg Subtype.val (b₁.sum_repr' (b₂ j))
    simpa only [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul_of_tower,
      Matrix.of_apply, M] using h.symm
  have hM : Mᵀ * M = 1 := transitionMatrix_orthogonal b₁ b₂
  have hdet_sq : M.det ^ 2 = 1 := by
    have h := congrArg Matrix.det hM
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at h
    exact h
  rw [hrep 0, hrep 1, bilinGramDet2_changeOfBasis hsym, hdet_sq, one_mul]

/-- **Orthonormal-basis invariance of `bilinTwoPlaneJacobian`**: any two orthonormal bases
`b₁, b₂` of a two-dimensional subspace `P ≤ V` yield the same `bilinTwoPlaneJacobian` for any
symmetric bilinear form `g`. -/
theorem bilinTwoPlaneJacobian_orthonormalBasis_eq {g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (hsym : ∀ u v, g u v = g v u) {P : Submodule ℝ V} (b₁ b₂ : OrthonormalBasis (Fin 2) ℝ P) :
    bilinTwoPlaneJacobian g (b₂ 0 : V) (b₂ 1 : V) =
      bilinTwoPlaneJacobian g (b₁ 0 : V) (b₁ 1 : V) := by
  simp only [bilinTwoPlaneJacobian_def, bilinGramDet2_orthonormalBasis_eq hsym b₁ b₂]

end BilinOrthonormalInvariance

/-! ### 2. Linear-map two-plane Gram determinant and area Jacobian -/

section LinearTwoPlane

variable {V W : Type*} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The two-plane Gram determinant
$\langle L u_1, L u_1\rangle \langle L u_2, L u_2\rangle - \langle L u_1, L u_2\rangle^2$
of a linear map `L : V →ₗ[ℝ] W` on vectors `u₁, u₂`. -/
def gramDet2 (L : V →ₗ[ℝ] W) (u₁ u₂ : V) : ℝ :=
  inner ℝ (L u₁) (L u₁) * inner ℝ (L u₂) (L u₂) - (inner ℝ (L u₁) (L u₂)) ^ 2

/-- The two-plane area Jacobian $\sqrt{\mathrm{gramDet}_2(L; u_1, u_2)}$ of a linear map
`L : V →ₗ[ℝ] W` on vectors `u₁, u₂`. -/
def twoPlaneAreaJacobian (L : V →ₗ[ℝ] W) (u₁ u₂ : V) : ℝ :=
  √(gramDet2 L u₁ u₂)

theorem gramDet2_def (L : V →ₗ[ℝ] W) (u₁ u₂ : V) :
    gramDet2 L u₁ u₂ =
      inner ℝ (L u₁) (L u₁) * inner ℝ (L u₂) (L u₂) - (inner ℝ (L u₁) (L u₂)) ^ 2 := by rfl

theorem twoPlaneAreaJacobian_def (L : V →ₗ[ℝ] W) (u₁ u₂ : V) :
    twoPlaneAreaJacobian L u₁ u₂ = √(gramDet2 L u₁ u₂) := by rfl

/-- `gramDet2 L` coincides with `bilinGramDet2` of the pullback inner product along `L`. -/
theorem gramDet2_eq_bilinGramDet2 (L : V →ₗ[ℝ] W) (u₁ u₂ : V) :
    gramDet2 L u₁ u₂ = bilinGramDet2 ((innerₗ W).compl₁₂ L L) u₁ u₂ := by rfl

/-- `twoPlaneAreaJacobian L` coincides with `bilinTwoPlaneJacobian` of the pullback inner product
along `L`. -/
theorem twoPlaneAreaJacobian_eq_bilinTwoPlaneJacobian (L : V →ₗ[ℝ] W) (u₁ u₂ : V) :
    twoPlaneAreaJacobian L u₁ u₂ = bilinTwoPlaneJacobian ((innerₗ W).compl₁₂ L L) u₁ u₂ := by rfl

@[simp] theorem gramDet2_zero_left (L : V →ₗ[ℝ] W) (u₂ : V) : gramDet2 L 0 u₂ = 0 := by
  rw [gramDet2_eq_bilinGramDet2]; exact bilinGramDet2_zero_left _ u₂

@[simp] theorem gramDet2_zero_right (L : V →ₗ[ℝ] W) (u₁ : V) : gramDet2 L u₁ 0 = 0 := by
  rw [gramDet2_eq_bilinGramDet2]; exact bilinGramDet2_zero_right _ u₁

@[simp] theorem gramDet2_self (L : V →ₗ[ℝ] W) (u : V) : gramDet2 L u u = 0 := by
  rw [gramDet2_eq_bilinGramDet2]; exact bilinGramDet2_self _ u

@[simp] theorem twoPlaneAreaJacobian_zero_left (L : V →ₗ[ℝ] W) (u₂ : V) :
    twoPlaneAreaJacobian L 0 u₂ = 0 := by
  rw [twoPlaneAreaJacobian_eq_bilinTwoPlaneJacobian]; exact bilinTwoPlaneJacobian_zero_left _ u₂

@[simp] theorem twoPlaneAreaJacobian_zero_right (L : V →ₗ[ℝ] W) (u₁ : V) :
    twoPlaneAreaJacobian L u₁ 0 = 0 := by
  rw [twoPlaneAreaJacobian_eq_bilinTwoPlaneJacobian]; exact bilinTwoPlaneJacobian_zero_right _ u₁

@[simp] theorem twoPlaneAreaJacobian_self (L : V →ₗ[ℝ] W) (u : V) :
    twoPlaneAreaJacobian L u u = 0 := by
  rw [twoPlaneAreaJacobian_eq_bilinTwoPlaneJacobian]; exact bilinTwoPlaneJacobian_self _ u

/-- Swapping `u₁` and `u₂` leaves `gramDet2 L u₁ u₂` unchanged. -/
theorem gramDet2_comm (L : V →ₗ[ℝ] W) (u₁ u₂ : V) :
    gramDet2 L u₁ u₂ = gramDet2 L u₂ u₁ := by
  rw [gramDet2_eq_bilinGramDet2, gramDet2_eq_bilinGramDet2]
  exact bilinGramDet2_comm (fun u v ↦ real_inner_comm (L v) (L u)) u₁ u₂

/-- Swapping `u₁` and `u₂` leaves `twoPlaneAreaJacobian L u₁ u₂` unchanged. -/
theorem twoPlaneAreaJacobian_comm (L : V →ₗ[ℝ] W) (u₁ u₂ : V) :
    twoPlaneAreaJacobian L u₁ u₂ = twoPlaneAreaJacobian L u₂ u₁ := by
  rw [twoPlaneAreaJacobian_eq_bilinTwoPlaneJacobian, twoPlaneAreaJacobian_eq_bilinTwoPlaneJacobian]
  exact bilinTwoPlaneJacobian_comm (fun u v ↦ real_inner_comm (L v) (L u)) u₁ u₂

/-- **Cauchy--Schwarz nonnegativity**: `gramDet2 L u₁ u₂` is always nonnegative. -/
theorem gramDet2_nonneg (L : V →ₗ[ℝ] W) (u₁ u₂ : V) : 0 ≤ gramDet2 L u₁ u₂ := by
  rw [gramDet2_eq_bilinGramDet2]
  exact bilinGramDet2_nonneg (fun u v ↦ real_inner_comm (L v) (L u))
    (fun _ ↦ real_inner_self_nonneg) u₁ u₂

/-- `twoPlaneAreaJacobian L u₁ u₂` is always nonnegative. -/
theorem twoPlaneAreaJacobian_nonneg (L : V →ₗ[ℝ] W) (u₁ u₂ : V) :
    0 ≤ twoPlaneAreaJacobian L u₁ u₂ :=
  Real.sqrt_nonneg _

/-- Squaring `twoPlaneAreaJacobian L u₁ u₂` recovers `gramDet2 L u₁ u₂`. -/
theorem twoPlaneAreaJacobian_sq (L : V →ₗ[ℝ] W) (u₁ u₂ : V) :
    twoPlaneAreaJacobian L u₁ u₂ ^ 2 = gramDet2 L u₁ u₂ :=
  Real.sq_sqrt (gramDet2_nonneg L u₁ u₂)

/-- `0 < gramDet2 L u₁ u₂` holds if and only if `L u₁` and `L u₂` are linearly independent. -/
theorem gramDet2_pos_iff (L : V →ₗ[ℝ] W) (u₁ u₂ : V) :
    0 < gramDet2 L u₁ u₂ ↔ LinearIndependent ℝ ![L u₁, L u₂] := by
  have h : gramDet2 L u₁ u₂ = bilinGramDet2 (innerₗ W) (L u₁) (L u₂) := by
    rw [gramDet2_def, bilinGramDet2_def]
    simp
  rw [h]
  exact bilinGramDet2_pos_iff (g := innerₗ W) (fun u v ↦ real_inner_comm v u)
    (fun _ hv ↦ real_inner_self_pos.mpr hv) (L u₁) (L u₂)

/-- `0 < twoPlaneAreaJacobian L u₁ u₂` holds if and only if `L u₁` and `L u₂` are linearly
independent. -/
theorem twoPlaneAreaJacobian_pos_iff (L : V →ₗ[ℝ] W) (u₁ u₂ : V) :
    0 < twoPlaneAreaJacobian L u₁ u₂ ↔ LinearIndependent ℝ ![L u₁, L u₂] := by
  rw [twoPlaneAreaJacobian_def, Real.sqrt_pos, gramDet2_pos_iff]

/-- If `u₁, u₂` are linearly independent and `L` is injective on `span ℝ {u₁, u₂}`, then
`0 < twoPlaneAreaJacobian L u₁ u₂`. -/
theorem twoPlaneAreaJacobian_pos_of_linearIndependent (L : V →ₗ[ℝ] W) {u₁ u₂ : V}
    (hli : LinearIndependent ℝ ![u₁, u₂])
    (hinj : Set.InjOn L (Submodule.span ℝ {u₁, u₂})) :
    0 < twoPlaneAreaJacobian L u₁ u₂ := by
  rw [twoPlaneAreaJacobian_pos_iff, Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_two] at hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hc
  have hmem : c 0 • u₁ + c 1 • u₂ ∈ Submodule.span ℝ {u₁, u₂} :=
    Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hzero_mem : (0 : V) ∈ Submodule.span ℝ {u₁, u₂} := Submodule.zero_mem _
  have hL : L (c 0 • u₁ + c 1 • u₂) = L 0 := by
    rw [map_add, map_smul, map_smul, map_zero]
    exact hc
  have hsum : c 0 • u₁ + c 1 • u₂ = 0 := hinj hmem hzero_mem hL
  exact Fintype.linearIndependent_iff.mp hli c (by simpa [Fin.sum_univ_two] using hsum)

/-- **Change-of-basis determinant law**: transforming `(u₁, u₂)` by a $2 \times 2$ matrix `M`
multiplies `gramDet2 L` by `(det M) ^ 2`. -/
theorem gramDet2_changeOfBasis (L : V →ₗ[ℝ] W) (M : Matrix (Fin 2) (Fin 2) ℝ) (u₁ u₂ : V) :
    gramDet2 L (M 0 0 • u₁ + M 1 0 • u₂) (M 0 1 • u₁ + M 1 1 • u₂) =
      M.det ^ 2 * gramDet2 L u₁ u₂ := by
  rw [gramDet2_eq_bilinGramDet2, gramDet2_eq_bilinGramDet2]
  exact bilinGramDet2_changeOfBasis (fun u v ↦ real_inner_comm (L v) (L u)) M u₁ u₂

/-- Transforming `(u₁, u₂)` by a $2 \times 2$ matrix `M` scales `twoPlaneAreaJacobian L` by
`|det M|`. -/
theorem twoPlaneAreaJacobian_changeOfBasis (L : V →ₗ[ℝ] W) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (u₁ u₂ : V) :
    twoPlaneAreaJacobian L (M 0 0 • u₁ + M 1 0 • u₂) (M 0 1 • u₁ + M 1 1 • u₂) =
      |M.det| * twoPlaneAreaJacobian L u₁ u₂ := by
  rw [twoPlaneAreaJacobian_eq_bilinTwoPlaneJacobian, twoPlaneAreaJacobian_eq_bilinTwoPlaneJacobian]
  exact bilinTwoPlaneJacobian_changeOfBasis (fun u v ↦ real_inner_comm (L v) (L u)) M u₁ u₂

/-- **$O(2)$ invariance of `twoPlaneAreaJacobian`**: any orthogonal $2 \times 2$ matrix `M`
satisfying `Mᵀ * M = 1` preserves `twoPlaneAreaJacobian L`. -/
theorem twoPlaneAreaJacobian_orthogonal_invariant (L : V →ₗ[ℝ] W)
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : Mᵀ * M = 1) (u₁ u₂ : V) :
    twoPlaneAreaJacobian L (M 0 0 • u₁ + M 1 0 • u₂) (M 0 1 • u₁ + M 1 1 • u₂) =
      twoPlaneAreaJacobian L u₁ u₂ := by
  rw [twoPlaneAreaJacobian_eq_bilinTwoPlaneJacobian, twoPlaneAreaJacobian_eq_bilinTwoPlaneJacobian]
  exact bilinTwoPlaneJacobian_orthogonal_invariant (fun u v ↦ real_inner_comm (L v) (L u)) hM u₁ u₂

/-- Scaling a linear map `L` by `c` scales `twoPlaneAreaJacobian` by `c ^ 2`. -/
theorem twoPlaneAreaJacobian_smul (c : ℝ) (L : V →ₗ[ℝ] W) (u₁ u₂ : V) :
    twoPlaneAreaJacobian (c • L) u₁ u₂ = c ^ 2 * twoPlaneAreaJacobian L u₁ u₂ := by
  have h : gramDet2 (c • L) u₁ u₂ = (c ^ 2) ^ 2 * gramDet2 L u₁ u₂ := by
    simp only [gramDet2_def, LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right]
    ring
  rw [twoPlaneAreaJacobian_def, h, Real.sqrt_mul (sq_nonneg (c ^ 2)),
    Real.sqrt_sq (sq_nonneg c), twoPlaneAreaJacobian_def]

/-- Post-composing `L` with a linear isometry `ι : W →ₗᵢ[ℝ] Z` preserves `gramDet2`. -/
theorem gramDet2_comp_linearIsometry {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (ι : W →ₗᵢ[ℝ] Z) (L : V →ₗ[ℝ] W) (u₁ u₂ : V) :
    gramDet2 (ι.toLinearMap.comp L) u₁ u₂ = gramDet2 L u₁ u₂ := by
  simp only [gramDet2_def, LinearMap.comp_apply, LinearIsometry.coe_toLinearMap,
    LinearIsometry.inner_map_map]

/-- Post-composing `L` with a linear isometry `ι : W →ₗᵢ[ℝ] Z` preserves
`twoPlaneAreaJacobian`. -/
theorem twoPlaneAreaJacobian_comp_linearIsometry {Z : Type*} [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] (ι : W →ₗᵢ[ℝ] Z) (L : V →ₗ[ℝ] W) (u₁ u₂ : V) :
    twoPlaneAreaJacobian (ι.toLinearMap.comp L) u₁ u₂ = twoPlaneAreaJacobian L u₁ u₂ := by
  simp only [twoPlaneAreaJacobian_def, gramDet2_comp_linearIsometry]

end LinearTwoPlane

section LinearTwoPlaneInnerDomain

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- **Orthonormal-basis invariance of `twoPlaneAreaJacobian`**: any two orthonormal bases `b₁, b₂`
of a two-dimensional subspace `P ≤ V` yield the same `twoPlaneAreaJacobian L`. -/
theorem twoPlaneAreaJacobian_orthonormalBasis_eq (L : V →ₗ[ℝ] W) {P : Submodule ℝ V}
    (b₁ b₂ : OrthonormalBasis (Fin 2) ℝ P) :
    twoPlaneAreaJacobian L (b₂ 0 : V) (b₂ 1 : V) =
      twoPlaneAreaJacobian L (b₁ 0 : V) (b₁ 1 : V) := by
  rw [twoPlaneAreaJacobian_eq_bilinTwoPlaneJacobian, twoPlaneAreaJacobian_eq_bilinTwoPlaneJacobian]
  exact bilinTwoPlaneJacobian_orthonormalBasis_eq (fun u v ↦ real_inner_comm (L v) (L u)) b₁ b₂

/-- For the identity map on a real inner product space, `twoPlaneAreaJacobian` equals `1` on any
orthonormal pair `(u₁, u₂)`. -/
theorem twoPlaneAreaJacobian_id_of_orthonormal {u₁ u₂ : V} (h₁ : ‖u₁‖ = 1) (h₂ : ‖u₂‖ = 1)
    (horth : inner ℝ u₁ u₂ = 0) :
    twoPlaneAreaJacobian (LinearMap.id : V →ₗ[ℝ] V) u₁ u₂ = 1 := by
  simp [twoPlaneAreaJacobian_def, gramDet2_def, h₁, h₂, horth]

/-! ### 3. Basis-independent two-plane subspace Jacobian -/

/-- The basis-independent two-plane area Jacobian $|\wedge^2 L|_P$ of a linear map `L : V →ₗ[ℝ] W`
on a subspace `P ≤ V`, evaluated on any orthonormal basis of `P` when $\dim P = 2$ and `0`
otherwise. -/
def subspaceTwoPlaneJacobian (L : V →ₗ[ℝ] W) (P : Submodule ℝ V) : ℝ :=
  @dite ℝ (Nonempty (OrthonormalBasis (Fin 2) ℝ P)) (Classical.propDecidable _)
    (fun h ↦
      let b := Classical.choice h
      twoPlaneAreaJacobian L (b 0 : V) (b 1 : V))
    (fun _ ↦ 0)

/-- The basis-independent two-plane area Jacobian of a bilinear form `g` on a subspace `P ≤ V`,
evaluated on any orthonormal basis of `P` when $\dim P = 2$ and `0` otherwise. -/
def subspaceBilinTwoPlaneJacobian (g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (P : Submodule ℝ V) : ℝ :=
  @dite ℝ (Nonempty (OrthonormalBasis (Fin 2) ℝ P)) (Classical.propDecidable _)
    (fun h ↦
      let b := Classical.choice h
      bilinTwoPlaneJacobian g (b 0 : V) (b 1 : V))
    (fun _ ↦ 0)

/-- `subspaceTwoPlaneJacobian L P` equals `twoPlaneAreaJacobian L (b 0) (b 1)` for every
orthonormal basis `b` of `P`. -/
theorem subspaceTwoPlaneJacobian_eq_of_orthonormalBasis (L : V →ₗ[ℝ] W) {P : Submodule ℝ V}
    (b : OrthonormalBasis (Fin 2) ℝ P) :
    subspaceTwoPlaneJacobian L P = twoPlaneAreaJacobian L (b 0 : V) (b 1 : V) := by
  have h : Nonempty (OrthonormalBasis (Fin 2) ℝ P) := ⟨b⟩
  simp only [subspaceTwoPlaneJacobian, h, ↓reduceDIte]
  exact twoPlaneAreaJacobian_orthonormalBasis_eq L b (Classical.choice h)

/-- For a symmetric bilinear form `g`, `subspaceBilinTwoPlaneJacobian g P` equals
`bilinTwoPlaneJacobian g (b 0) (b 1)` for every orthonormal basis `b` of `P`. -/
theorem subspaceBilinTwoPlaneJacobian_eq_of_orthonormalBasis {g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (hsym : ∀ u v, g u v = g v u) {P : Submodule ℝ V} (b : OrthonormalBasis (Fin 2) ℝ P) :
    subspaceBilinTwoPlaneJacobian g P = bilinTwoPlaneJacobian g (b 0 : V) (b 1 : V) := by
  have h : Nonempty (OrthonormalBasis (Fin 2) ℝ P) := ⟨b⟩
  simp only [subspaceBilinTwoPlaneJacobian, h, ↓reduceDIte]
  exact bilinTwoPlaneJacobian_orthonormalBasis_eq hsym b (Classical.choice h)

/-- `subspaceTwoPlaneJacobian L P` is always nonnegative. -/
theorem subspaceTwoPlaneJacobian_nonneg (L : V →ₗ[ℝ] W) (P : Submodule ℝ V) :
    0 ≤ subspaceTwoPlaneJacobian L P := by
  by_cases h : Nonempty (OrthonormalBasis (Fin 2) ℝ P)
  · obtain ⟨b⟩ := h
    rw [subspaceTwoPlaneJacobian_eq_of_orthonormalBasis L b]
    exact twoPlaneAreaJacobian_nonneg _ _ _
  · simp only [subspaceTwoPlaneJacobian, h, ↓reduceDIte, le_refl]

/-- `subspaceBilinTwoPlaneJacobian g P` is always nonnegative. -/
theorem subspaceBilinTwoPlaneJacobian_nonneg (g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (P : Submodule ℝ V) :
    0 ≤ subspaceBilinTwoPlaneJacobian g P := by
  by_cases h : Nonempty (OrthonormalBasis (Fin 2) ℝ P)
  · simp only [subspaceBilinTwoPlaneJacobian, h, ↓reduceDIte]
    exact bilinTwoPlaneJacobian_nonneg _ _ _
  · simp only [subspaceBilinTwoPlaneJacobian, h, ↓reduceDIte, le_refl]

/-- For the identity map on a real inner product space, `subspaceTwoPlaneJacobian` equals `1` on
every two-dimensional subspace `P ≤ V`. -/
theorem subspaceTwoPlaneJacobian_id_of_finrank_eq_two {P : Submodule ℝ V} [FiniteDimensional ℝ P]
    (hP : Module.finrank ℝ P = 2) :
    subspaceTwoPlaneJacobian (LinearMap.id : V →ₗ[ℝ] V) P = 1 := by
  let b : OrthonormalBasis (Fin 2) ℝ P := (stdOrthonormalBasis ℝ P).reindex (finCongr hP)
  rw [subspaceTwoPlaneJacobian_eq_of_orthonormalBasis _ b]
  have h0 : ‖(b 0 : V)‖ = 1 := by simpa only [Submodule.norm_coe] using b.orthonormal.1 0
  have h1 : ‖(b 1 : V)‖ = 1 := by simpa only [Submodule.norm_coe] using b.orthonormal.1 1
  have horth : inner ℝ (b 0 : V) (b 1 : V) = 0 := by
    have hne : (0 : Fin 2) ≠ 1 := by decide
    simpa only [Submodule.coe_inner] using b.orthonormal.2 hne
  exact twoPlaneAreaJacobian_id_of_orthonormal h0 h1 horth

/-- Post-composing `L` with a linear isometry `ι : W →ₗᵢ[ℝ] Z` preserves
`subspaceTwoPlaneJacobian`. -/
theorem subspaceTwoPlaneJacobian_comp_linearIsometry {Z : Type*} [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] (ι : W →ₗᵢ[ℝ] Z) (L : V →ₗ[ℝ] W) (P : Submodule ℝ V) :
    subspaceTwoPlaneJacobian (ι.toLinearMap.comp L) P = subspaceTwoPlaneJacobian L P := by
  by_cases h : Nonempty (OrthonormalBasis (Fin 2) ℝ P)
  · obtain ⟨b⟩ := h
    rw [subspaceTwoPlaneJacobian_eq_of_orthonormalBasis _ b,
      subspaceTwoPlaneJacobian_eq_of_orthonormalBasis _ b,
      twoPlaneAreaJacobian_comp_linearIsometry]
  · simp only [subspaceTwoPlaneJacobian, h, ↓reduceDIte]

/-- Scaling a symmetric bilinear form `g` by `c ≥ 0` scales `subspaceBilinTwoPlaneJacobian` by
`c`. -/
theorem subspaceBilinTwoPlaneJacobian_smul {c : ℝ} (hc : 0 ≤ c) {g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (hsym : ∀ u v, g u v = g v u) (P : Submodule ℝ V) :
    subspaceBilinTwoPlaneJacobian (c • g) P = c * subspaceBilinTwoPlaneJacobian g P := by
  by_cases h : Nonempty (OrthonormalBasis (Fin 2) ℝ P)
  · obtain ⟨b⟩ := h
    have hsym' : ∀ u v, (c • g) u v = (c • g) v u := fun u v ↦ by
      simp [hsym u v]
    rw [subspaceBilinTwoPlaneJacobian_eq_of_orthonormalBasis hsym' b,
      subspaceBilinTwoPlaneJacobian_eq_of_orthonormalBasis hsym b,
      bilinTwoPlaneJacobian_smul hc]
  · simp only [subspaceBilinTwoPlaneJacobian, h, ↓reduceDIte, mul_zero]

end LinearTwoPlaneInnerDomain

/-! ### 4. Three-dimensional normal-vector cofactor identity -/

section DimThreeCofactor

/-- The bilinear form $(u, v) \mapsto \langle A u, v \rangle$ on `EuclideanSpace ℝ n` associated
with a real $n \times n$ matrix `A`. -/
def matrixBilinForm {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v ↦ dotProduct (A.mulVec u.ofLp) v.ofLp
      map_add' := fun v₁ v₂ ↦ by simp [dotProduct_add]
      map_smul' := fun c v ↦ by simp [dotProduct_smul] }
  map_add' u₁ u₂ := by ext v; simp [mulVec_add, add_dotProduct]
  map_smul' c u := by ext v; simp [mulVec_smul, smul_dotProduct]

@[simp] theorem matrixBilinForm_apply {n : Type*} [Fintype n] (A : Matrix n n ℝ)
    (u v : EuclideanSpace ℝ n) :
    matrixBilinForm A u v = dotProduct (A.mulVec u.ofLp) v.ofLp := by rfl

/-- If `A` is symmetric (`A.IsSymm`), then `matrixBilinForm A` is a symmetric bilinear form. -/
theorem matrixBilinForm_symm {n : Type*} [Fintype n] {A : Matrix n n ℝ} (hA : A.IsSymm)
    (u v : EuclideanSpace ℝ n) :
    matrixBilinForm A u v = matrixBilinForm A v u := by
  calc matrixBilinForm A u v
      = dotProduct v.ofLp (A.mulVec u.ofLp) := by rw [matrixBilinForm_apply, dotProduct_comm]
    _ = dotProduct (v.ofLp ᵥ* A) u.ofLp := dotProduct_mulVec v.ofLp A u.ofLp
    _ = dotProduct (Aᵀ.mulVec v.ofLp) u.ofLp := by rw [Matrix.mulVec_transpose]
    _ = matrixBilinForm A v u := by rw [hA.eq, matrixBilinForm_apply]

/-- If `A` is positive definite, then `matrixBilinForm A v v > 0` for all nonzero `v`. -/
theorem matrixBilinForm_posDef_self_pos {n : Type*} [Fintype n] {A : Matrix n n ℝ}
    (hA : A.PosDef) {v : EuclideanSpace ℝ n} (hv : v ≠ 0) :
    0 < matrixBilinForm A v v := by
  have hv' : v.ofLp ≠ 0 := fun h ↦ hv (WithLp.ofLp_injective 2 h)
  rw [matrixBilinForm_apply, dotProduct_comm]
  simpa using hA.dotProduct_mulVec_pos hv'

private theorem frameMatrix_orthogonal {e₁ e₂ n : EuclideanSpace ℝ (Fin 3)}
    (he : Orthonormal ℝ ![e₁, e₂, n]) :
    let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ (![e₁, e₂, n] j).ofLp i
    Qᵀ * Q = 1 := by
  intro Q
  ext j k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply, Q]
  have hinner : ∑ i : Fin 3, (![e₁, e₂, n] j).ofLp i * (![e₁, e₂, n] k).ofLp i =
      inner ℝ (![e₁, e₂, n] j) (![e₁, e₂, n] k) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hinner]
  by_cases hjk : j = k
  · subst hjk
    simp [he.1 j]
  · simp [hjk, he.2 hjk]

private theorem conjugate_apply_eq_matrixBilinForm (M : Matrix (Fin 3) (Fin 3) ℝ)
    (v : Fin 3 → EuclideanSpace ℝ (Fin 3)) (j k : Fin 3) :
    let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i r ↦ (v r).ofLp i
    (Qᵀ * M * Q) j k = matrixBilinForm M (v k) (v j) := by
  intro Q
  simp only [matrixBilinForm_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    dotProduct, Matrix.mulVec, Q]
  calc ∑ r : Fin 3, (∑ i : Fin 3, (v j).ofLp i * M i r) * (v k).ofLp r
      = ∑ r : Fin 3, ∑ i : Fin 3, (v j).ofLp i * M i r * (v k).ofLp r := by
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_mul ..
    _ = ∑ i : Fin 3, ∑ r : Fin 3, (v j).ofLp i * M i r * (v k).ofLp r := Finset.sum_comm
    _ = ∑ i : Fin 3, (∑ r : Fin 3, M i r * (v k).ofLp r) * (v j).ofLp i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ by ring

/-- **Three-dimensional normal-vector adjugate identity**: for any symmetric $3 \times 3$ matrix
`A` and any orthonormal frame `(e₁, e₂, n)` of $\mathbb{R}^3$,
$\mathrm{bilinGramDet}_2(g_A; e_1, e_2) = \langle \mathrm{adj}(A)\, n, n \rangle$. -/
theorem bilinGramDet2_eq_adjugate_normal_dim3 {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm)
    {e₁ e₂ n : EuclideanSpace ℝ (Fin 3)} (he : Orthonormal ℝ ![e₁, e₂, n]) :
    bilinGramDet2 (matrixBilinForm A) e₁ e₂ = matrixBilinForm A.adjugate n n := by
  set v : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![e₁, e₂, n]
  set Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ (v j).ofLp i
  set B : Matrix (Fin 3) (Fin 3) ℝ := Qᵀ * A * Q
  have hQ_orth : Qᵀ * Q = 1 := frameMatrix_orthogonal he
  have hQ_det_sq : Q.det ^ 2 = 1 := by
    have h := congrArg Matrix.det hQ_orth
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at h
    exact h
  have hQ_adj : Q.adjugate = Q.det • Qᵀ := by
    calc Q.adjugate = (Qᵀ * Q) * Q.adjugate := by rw [hQ_orth, Matrix.one_mul]
      _ = Qᵀ * (Q * Q.adjugate) := by rw [Matrix.mul_assoc]
      _ = Qᵀ * (Q.det • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by rw [Matrix.mul_adjugate]
      _ = Q.det • Qᵀ := by rw [Matrix.mul_smul, Matrix.mul_one]
  have hQt_adj : Qᵀ.adjugate = Q.det • Q := by
    rw [← Matrix.adjugate_transpose, hQ_adj, Matrix.transpose_smul, Matrix.transpose_transpose]
  have hB_adj : B.adjugate = Qᵀ * A.adjugate * Q := by
    calc B.adjugate = (Qᵀ * A * Q).adjugate := rfl
      _ = Q.adjugate * (Qᵀ * A).adjugate := Matrix.adjugate_mul_distrib (Qᵀ * A) Q
      _ = Q.adjugate * (A.adjugate * Qᵀ.adjugate) := by rw [Matrix.adjugate_mul_distrib]
      _ = (Q.det • Qᵀ) * (A.adjugate * (Q.det • Q)) := by rw [hQ_adj, hQt_adj]
      _ = (Q.det ^ 2) • (Qᵀ * A.adjugate * Q) := by
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, Matrix.mul_assoc]
      _ = Qᵀ * A.adjugate * Q := by rw [hQ_det_sq, one_smul]
  have hB_entry (j k : Fin 3) : B j k = matrixBilinForm A (v k) (v j) :=
    conjugate_apply_eq_matrixBilinForm A v j k
  have hB_symm : B 1 0 = B 0 1 := by
    rw [hB_entry, hB_entry, matrixBilinForm_symm hA]
  have h22 : B.adjugate 2 2 = B 0 0 * B 1 1 - B 0 1 * B 1 0 := by
    rw [Matrix.adjugate_fin_three]
    rfl
  calc bilinGramDet2 (matrixBilinForm A) e₁ e₂
      = matrixBilinForm A (v 0) (v 0) * matrixBilinForm A (v 1) (v 1) -
          (matrixBilinForm A (v 1) (v 0)) ^ 2 := by
        simp only [bilinGramDet2_def, v, Matrix.cons_val_zero, Matrix.cons_val_one,
          matrixBilinForm_symm hA e₁ e₂]
    _ = B 0 0 * B 1 1 - (B 0 1) ^ 2 := by rw [hB_entry 0 0, hB_entry 1 1, hB_entry 0 1]
    _ = B 0 0 * B 1 1 - B 0 1 * B 1 0 := by rw [hB_symm, sq]
    _ = B.adjugate 2 2 := h22.symm
    _ = (Qᵀ * A.adjugate * Q) 2 2 := by rw [hB_adj]
    _ = matrixBilinForm A.adjugate n n := by
        rw [conjugate_apply_eq_matrixBilinForm A.adjugate v 2 2]
        simp [v]

/-- **Three-dimensional normal-vector cofactor identity**: for any invertible symmetric $3 \times 3$
matrix `A` and any orthonormal frame `(e₁, e₂, n)` of $\mathbb{R}^3$,
$\mathrm{bilinGramDet}_2(g_A; e_1, e_2) = \det(A) \langle A^{-1} n, n \rangle$. -/
theorem bilinGramDet2_eq_det_mul_inv_normal_dim3 {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm)
    (hdet : A.det ≠ 0) {e₁ e₂ n : EuclideanSpace ℝ (Fin 3)} (he : Orthonormal ℝ ![e₁, e₂, n]) :
    bilinGramDet2 (matrixBilinForm A) e₁ e₂ = A.det * matrixBilinForm A⁻¹ n n := by
  have hadj : A.adjugate = A.det • A⁻¹ := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', smul_smul, mul_inv_cancel₀ hdet, one_smul]
  rw [bilinGramDet2_eq_adjugate_normal_dim3 hA he, hadj]
  simp only [matrixBilinForm_apply, Matrix.smul_mulVec, smul_dotProduct, smul_eq_mul]

/-- Specialization of the three-dimensional cofactor identity to a symmetric positive-definite
$3 \times 3$ matrix `A`. -/
theorem bilinGramDet2_eq_det_mul_inv_normal_dim3_of_posDef {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.PosDef) {e₁ e₂ n : EuclideanSpace ℝ (Fin 3)} (he : Orthonormal ℝ ![e₁, e₂, n]) :
    bilinGramDet2 (matrixBilinForm A) e₁ e₂ = A.det * matrixBilinForm A⁻¹ n n := by
  have hsym : A.IsSymm := by
    ext i j
    simpa [Matrix.conjTranspose] using congrFun (congrFun hA.isHermitian i) j
  exact bilinGramDet2_eq_det_mul_inv_normal_dim3 hsym hA.det_pos.ne' he

/-- Square-root form of the three-dimensional cofactor identity for a symmetric positive-definite
$3 \times 3$ matrix `A`. -/
theorem bilinTwoPlaneJacobian_eq_sqrt_det_mul_inv_normal_dim3 {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.PosDef) {e₁ e₂ n : EuclideanSpace ℝ (Fin 3)} (he : Orthonormal ℝ ![e₁, e₂, n]) :
    bilinTwoPlaneJacobian (matrixBilinForm A) e₁ e₂ = √(A.det * matrixBilinForm A⁻¹ n n) := by
  rw [bilinTwoPlaneJacobian_def, bilinGramDet2_eq_det_mul_inv_normal_dim3_of_posDef hA he]

end DimThreeCofactor

/-! ### 5. Measure-theoretic Gromov average area ratio -/

section AverageAreaRatio

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- **Gromov's average area ratio** of an area Jacobian `jac : X → ℝ` with respect to a measure
`μ` on `X`, normalized by total mass:
$\mathrm{averageAreaRatio}(\mu, \mathrm{jac}) = \mu(X)^{-1} \int_X \mathrm{jac}\, d\mu$. -/
def averageAreaRatio (μ : Measure X) (jac : X → ℝ) : ℝ :=
  (μ Set.univ).toReal⁻¹ * ∫ x, jac x ∂μ

/-- **Gromov's average area ratio for a map** integrating `jac : X → ℝ` against `μX` and
normalizing by the total volume of `(Y, μY)`:
$\mathrm{mapAverageAreaRatio}(\mu_X, \mu_Y, \mathrm{jac}) =
\mu_Y(Y)^{-1} \int_X \mathrm{jac}\, d\mu_X$. -/
def mapAverageAreaRatio (μX : Measure X) (μY : Measure Y) (jac : X → ℝ) : ℝ :=
  (μY Set.univ).toReal⁻¹ * ∫ x, jac x ∂μX

/-- Extended $[0, \infty]$-valued **Gromov average area ratio**, returning `⊤` automatically when
the Jacobian is not $L^1$ on a finite-volume space. -/
def eaverageAreaRatio (μ : Measure X) (jac : X → ℝ≥0∞) : ℝ≥0∞ :=
  (μ Set.univ)⁻¹ * ∫⁻ x, jac x ∂μ

/-- Extended $[0, \infty]$-valued **map average area ratio** normalizing by `μY Set.univ`. -/
def emapAverageAreaRatio (μX : Measure X) (μY : Measure Y) (jac : X → ℝ≥0∞) : ℝ≥0∞ :=
  (μY Set.univ)⁻¹ * ∫⁻ x, jac x ∂μX

theorem averageAreaRatio_def (μ : Measure X) (jac : X → ℝ) :
    averageAreaRatio μ jac = (μ Set.univ).toReal⁻¹ * ∫ x, jac x ∂μ := by rfl

theorem mapAverageAreaRatio_def (μX : Measure X) (μY : Measure Y) (jac : X → ℝ) :
    mapAverageAreaRatio μX μY jac = (μY Set.univ).toReal⁻¹ * ∫ x, jac x ∂μX := by rfl

theorem eaverageAreaRatio_def (μ : Measure X) (jac : X → ℝ≥0∞) :
    eaverageAreaRatio μ jac = (μ Set.univ)⁻¹ * ∫⁻ x, jac x ∂μ := by rfl

theorem emapAverageAreaRatio_def (μX : Measure X) (μY : Measure Y) (jac : X → ℝ≥0∞) :
    emapAverageAreaRatio μX μY jac = (μY Set.univ)⁻¹ * ∫⁻ x, jac x ∂μX := by rfl

theorem averageAreaRatio_eq_mapAverageAreaRatio_self (μ : Measure X) (jac : X → ℝ) :
    averageAreaRatio μ jac = mapAverageAreaRatio μ μ jac := by rfl

theorem eaverageAreaRatio_eq_emapAverageAreaRatio_self (μ : Measure X) (jac : X → ℝ≥0∞) :
    eaverageAreaRatio μ jac = emapAverageAreaRatio μ μ jac := by rfl

@[simp] theorem averageAreaRatio_zero (μ : Measure X) :
    averageAreaRatio μ (fun _ ↦ 0) = 0 := by
  simp [averageAreaRatio_def]

@[simp] theorem mapAverageAreaRatio_zero (μX : Measure X) (μY : Measure Y) :
    mapAverageAreaRatio μX μY (fun _ ↦ 0) = 0 := by
  simp [mapAverageAreaRatio_def]

/-- The average area ratio of a constant `c` on a space of finite positive total volume equals
`c`. -/
theorem averageAreaRatio_const {μ : Measure X} (hμ : 0 < (μ Set.univ).toReal) (c : ℝ) :
    averageAreaRatio μ (fun _ ↦ c) = c := by
  rw [averageAreaRatio_def, integral_const, Measure.real_def, smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hμ.ne', one_mul]

/-- The average area ratio of the constant `1` Jacobian equals `1`
(matching $\mathrm{Area}_{\mathrm{Id}}(h_0 / h_0) = 1$). -/
theorem averageAreaRatio_one {μ : Measure X} (hμ : 0 < (μ Set.univ).toReal) :
    averageAreaRatio μ (fun _ ↦ 1) = 1 :=
  averageAreaRatio_const hμ 1

/-- **Scaling law**: multiplying the pointwise Jacobian by `c` multiplies `averageAreaRatio` by
`c` (matching $\mathrm{Area}_{\mathrm{Id}}(c g / g_0) = c\,\mathrm{Area}_{\mathrm{Id}}(g / g_0)$).
-/
theorem averageAreaRatio_smul (μ : Measure X) (c : ℝ) (jac : X → ℝ) :
    averageAreaRatio μ (fun x ↦ c * jac x) = c * averageAreaRatio μ jac := by
  rw [averageAreaRatio_def, averageAreaRatio_def, integral_const_mul]
  ring

/-- Scaling law for `mapAverageAreaRatio`. -/
theorem mapAverageAreaRatio_smul (μX : Measure X) (μY : Measure Y) (c : ℝ) (jac : X → ℝ) :
    mapAverageAreaRatio μX μY (fun x ↦ c * jac x) = c * mapAverageAreaRatio μX μY jac := by
  rw [mapAverageAreaRatio_def, mapAverageAreaRatio_def, integral_const_mul]
  ring

/-- Additivity of `averageAreaRatio` for integrable Jacobians. -/
theorem averageAreaRatio_add {μ : Measure X} {jac₁ jac₂ : X → ℝ}
    (h₁ : Integrable jac₁ μ) (h₂ : Integrable jac₂ μ) :
    averageAreaRatio μ (fun x ↦ jac₁ x + jac₂ x) =
      averageAreaRatio μ jac₁ + averageAreaRatio μ jac₂ := by
  rw [averageAreaRatio_def, averageAreaRatio_def, averageAreaRatio_def, integral_add h₁ h₂,
    mul_add]

/-- Nonnegativity of `averageAreaRatio` for a.e. nonnegative Jacobians. -/
theorem averageAreaRatio_nonneg {μ : Measure X} {jac : X → ℝ}
    (hjac : ∀ᵐ x ∂μ, 0 ≤ jac x) :
    0 ≤ averageAreaRatio μ jac :=
  mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (integral_nonneg_of_ae hjac)

/-- Nonnegativity of `mapAverageAreaRatio` for a.e. nonnegative Jacobians. -/
theorem mapAverageAreaRatio_nonneg {μX : Measure X} (μY : Measure Y) {jac : X → ℝ}
    (hjac : ∀ᵐ x ∂μX, 0 ≤ jac x) :
    0 ≤ mapAverageAreaRatio μX μY jac :=
  mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (integral_nonneg_of_ae hjac)

/-- Monotonicity of `averageAreaRatio` for integrable Jacobians. -/
theorem averageAreaRatio_mono {μ : Measure X} {jac₁ jac₂ : X → ℝ}
    (h₁ : Integrable jac₁ μ) (h₂ : Integrable jac₂ μ) (hle : jac₁ ≤ᵐ[μ] jac₂) :
    averageAreaRatio μ jac₁ ≤ averageAreaRatio μ jac₂ :=
  mul_le_mul_of_nonneg_left (integral_mono_ae h₁ h₂ hle) (inv_nonneg.mpr ENNReal.toReal_nonneg)

/-- Monotonicity of `mapAverageAreaRatio` for integrable Jacobians. -/
theorem mapAverageAreaRatio_mono {μX : Measure X} (μY : Measure Y) {jac₁ jac₂ : X → ℝ}
    (h₁ : Integrable jac₁ μX) (h₂ : Integrable jac₂ μX) (hle : jac₁ ≤ᵐ[μX] jac₂) :
    mapAverageAreaRatio μX μY jac₁ ≤ mapAverageAreaRatio μX μY jac₂ :=
  mul_le_mul_of_nonneg_left (integral_mono_ae h₁ h₂ hle) (inv_nonneg.mpr ENNReal.toReal_nonneg)

/-- Strict positivity of `averageAreaRatio` for an integrable a.e. strictly positive Jacobian on a
space of finite positive volume. -/
theorem averageAreaRatio_pos_of_pos {μ : Measure X} {jac : X → ℝ}
    (hμ : 0 < (μ Set.univ).toReal) (hint : Integrable jac μ) (hpos : ∀ᵐ x ∂μ, 0 < jac x) :
    0 < averageAreaRatio μ jac := by
  have hnn : 0 ≤ᵐ[μ] jac := hpos.mono fun _ hx ↦ hx.le
  have hμ_ne : μ Set.univ ≠ 0 := by
    intro h0
    rw [h0, ENNReal.toReal_zero] at hμ
    exact lt_irrefl 0 hμ
  have hsupp_eq : μ (Function.support jac) = μ Set.univ := by
    refine measure_congr ?_
    filter_upwards [hpos] with x hx
    simp [Function.mem_support, hx.ne']
  have hint_pos : 0 < ∫ x, jac x ∂μ := by
    rw [integral_pos_iff_support_of_nonneg_ae hnn hint, hsupp_eq]
    exact pos_iff_ne_zero.mpr hμ_ne
  exact mul_pos (inv_pos.mpr hμ) hint_pos

/-- **Degree factorization**: if the total volume of `(X, μX)` is `d` times that of `(Y, μY)` with
`0 < (μY Set.univ).toReal` and `d ≠ 0`, then
$\mathrm{mapAverageAreaRatio}(\mu_X, \mu_Y, \mathrm{jac}) =
d \cdot \mathrm{averageAreaRatio}(\mu_X, \mathrm{jac})$. -/
theorem mapAverageAreaRatio_eq_mul_averageAreaRatio (μX : Measure X) (μY : Measure Y)
    (jac : X → ℝ) {d : ℝ} (hvol : (μX Set.univ).toReal = d * (μY Set.univ).toReal)
    (hμY : 0 < (μY Set.univ).toReal) (hd : d ≠ 0) :
    mapAverageAreaRatio μX μY jac = d * averageAreaRatio μX jac := by
  rw [mapAverageAreaRatio_def, averageAreaRatio_def, hvol]
  field_simp [hμY.ne', hd]

/-- **Measure-preserving invariance**: pulling back an a.e. strongly measurable Jacobian along a
measure-preserving map `F : X → X'` leaves `averageAreaRatio` unchanged. -/
theorem averageAreaRatio_map {X' : Type*} [MeasurableSpace X'] {μX : Measure X} {μX' : Measure X'}
    {F : X → X'} (hF : MeasurePreserving F μX μX') {jac : X' → ℝ}
    (hjac : AEStronglyMeasurable jac μX') :
    averageAreaRatio μX (jac ∘ F) = averageAreaRatio μX' jac := by
  have huniv : μX Set.univ = μX' Set.univ := by
    rw [← hF.map_eq, Measure.map_apply hF.measurable MeasurableSet.univ, Set.preimage_univ]
  have hint : ∫ x, jac (F x) ∂μX = ∫ y, jac y ∂μX' := by
    rw [← hF.map_eq, integral_map hF.measurable.aemeasurable (hF.map_eq.symm ▸ hjac)]
  rw [averageAreaRatio_def, averageAreaRatio_def, huniv]
  exact congrArg ((μX' Set.univ).toReal⁻¹ * ·) hint

@[simp] theorem eaverageAreaRatio_zero (μ : Measure X) :
    eaverageAreaRatio μ (fun _ ↦ 0) = 0 := by
  simp [eaverageAreaRatio_def]

/-- The extended average area ratio of a constant `c : ℝ≥0∞` on a space of finite positive volume
equals `c`. -/
theorem eaverageAreaRatio_const {μ : Measure X} (hμ0 : μ Set.univ ≠ 0) (hμtop : μ Set.univ ≠ ⊤)
    (c : ℝ≥0∞) :
    eaverageAreaRatio μ (fun _ ↦ c) = c := by
  rw [eaverageAreaRatio_def, lintegral_const, mul_comm c, ← mul_assoc,
    ENNReal.inv_mul_cancel hμ0 hμtop, one_mul]

/-- The extended average area ratio of `1` on a space of finite positive volume equals `1`. -/
theorem eaverageAreaRatio_one {μ : Measure X} (hμ0 : μ Set.univ ≠ 0) (hμtop : μ Set.univ ≠ ⊤) :
    eaverageAreaRatio μ (fun _ ↦ 1) = 1 :=
  eaverageAreaRatio_const hμ0 hμtop 1

/-- Scaling law for the extended average area ratio `eaverageAreaRatio` of an a.e. measurable
function. -/
theorem eaverageAreaRatio_const_mul {μ : Measure X} (c : ℝ≥0∞) {jac : X → ℝ≥0∞}
    (hjac : AEMeasurable jac μ) :
    eaverageAreaRatio μ (fun x ↦ c * jac x) = c * eaverageAreaRatio μ jac := by
  rw [eaverageAreaRatio_def, eaverageAreaRatio_def, lintegral_const_mul'' c hjac]
  ring

/-- Monotonicity of the extended average area ratio `eaverageAreaRatio`. -/
theorem eaverageAreaRatio_mono {μ : Measure X} {jac₁ jac₂ : X → ℝ≥0∞} (hle : jac₁ ≤ᵐ[μ] jac₂) :
    eaverageAreaRatio μ jac₁ ≤ eaverageAreaRatio μ jac₂ :=
  mul_le_mul_right (lintegral_mono_ae hle) _

/-- On a finite-measure space, a non-$L^1$ Jacobian (with `∫⁻ jac = ⊤`) yields
`eaverageAreaRatio μ jac = ⊤`. -/
theorem eaverageAreaRatio_eq_top_of_lintegral_eq_top {μ : Measure X} {jac : X → ℝ≥0∞}
    (hμtop : μ Set.univ ≠ ⊤) (htop : ∫⁻ x, jac x ∂μ = ⊤) :
    eaverageAreaRatio μ jac = ⊤ := by
  rw [eaverageAreaRatio_def, htop, ENNReal.mul_top]
  exact ENNReal.inv_ne_zero.mpr hμtop

/-- For an integrable a.e. nonnegative real Jacobian on a finite-measure space, `eaverageAreaRatio`
of `ENNReal.ofReal ∘ jac` agrees with `ENNReal.ofReal (averageAreaRatio μ jac)`. -/
theorem eaverageAreaRatio_ofReal_eq {μ : Measure X} {jac : X → ℝ} (hμtop : μ Set.univ ≠ ⊤)
    (hint : Integrable jac μ) (hnn : ∀ᵐ x ∂μ, 0 ≤ jac x) :
    eaverageAreaRatio μ (fun x ↦ ENNReal.ofReal (jac x)) =
      ENNReal.ofReal (averageAreaRatio μ jac) := by
  by_cases h0 : μ Set.univ = 0
  · have hμ : μ = 0 := Measure.measure_univ_eq_zero.mp h0
    simp [eaverageAreaRatio_def, averageAreaRatio_def, hμ]
  · rw [eaverageAreaRatio_def, averageAreaRatio_def,
      ← ofReal_integral_eq_lintegral_ofReal hint hnn,
      ENNReal.ofReal_mul (inv_nonneg.mpr ENNReal.toReal_nonneg),
      ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos h0 hμtop), ENNReal.ofReal_toReal hμtop]

/-- Measure-preserving invariance of the extended average area ratio `eaverageAreaRatio`. -/
theorem eaverageAreaRatio_map {X' : Type*} [MeasurableSpace X'] {μX : Measure X}
    {μX' : Measure X'} {F : X → X'} (hF : MeasurePreserving F μX μX') {jac : X' → ℝ≥0∞}
    (hjac : AEMeasurable jac μX') :
    eaverageAreaRatio μX (jac ∘ F) = eaverageAreaRatio μX' jac := by
  have huniv : μX Set.univ = μX' Set.univ := by
    rw [← hF.map_eq, Measure.map_apply hF.measurable MeasurableSet.univ, Set.preimage_univ]
  have hlint : ∫⁻ x, jac (F x) ∂μX = ∫⁻ y, jac y ∂μX' := by
    rw [← hF.map_eq, lintegral_map' (hF.map_eq.symm ▸ hjac) hF.measurable.aemeasurable]
  rw [eaverageAreaRatio_def, eaverageAreaRatio_def, huniv]
  exact congrArg ((μX' Set.univ)⁻¹ * ·) hlint

/-- Extended $[0, \infty]$-valued degree factorization for `emapAverageAreaRatio`. -/
theorem emapAverageAreaRatio_eq_mul_eaverageAreaRatio (μX : Measure X) (μY : Measure Y)
    (jac : X → ℝ≥0∞) {d : ℝ≥0∞} (hvol : μX Set.univ = d * μY Set.univ)
    (hd0 : d ≠ 0) (hdtop : d ≠ ⊤) :
    emapAverageAreaRatio μX μY jac = d * eaverageAreaRatio μX jac := by
  rw [emapAverageAreaRatio_def, eaverageAreaRatio_def, hvol,
    ENNReal.mul_inv (Or.inl hd0) (Or.inl hdtop), ← mul_assoc, ← mul_assoc,
    ENNReal.mul_inv_cancel hd0 hdtop, one_mul]

end AverageAreaRatio

/-! ### 6. Concrete nontrivial witnesses -/

section Witnesses

/-- On $\mathbb{R}^3$ with diagonal metric $\mathrm{diag}(a, b, c)$, the two-plane area Jacobian
on the $xy$-plane equals $\sqrt{a b}$. -/
theorem bilinTwoPlaneJacobian_diagonal_xy (a b c : ℝ) :
    bilinTwoPlaneJacobian (matrixBilinForm (Matrix.diagonal ![a, b, c]))
      (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) = √(a * b) := by
  rw [bilinTwoPlaneJacobian_def, bilinGramDet2_def]
  congr 1
  simp [matrixBilinForm_apply, dotProduct, Matrix.mulVec_diagonal, PiLp.ofLp_single]

/-- Explicit three-dimensional cofactor witness on $\mathbb{R}^3$ for the positive-definite
diagonal metric $A = \mathrm{diag}(a, b, c)$ ($a, b, c > 0$): $A$ is positive definite,
$\mathrm{bilinGramDet}_2(g_A; e_0, e_1) = a b = (a b c) c^{-1} =
\det(A)\langle A^{-1} e_2, e_2\rangle$. -/
theorem bilinGramDet2_diagonal_cofactor_witness {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![a, b, c]
    A.PosDef ∧
      bilinGramDet2 (matrixBilinForm A) (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) =
        a * b ∧
      A.det * matrixBilinForm A⁻¹ (EuclideanSpace.single 2 1) (EuclideanSpace.single 2 1) =
        (a * b * c) * c⁻¹ ∧
      a * b = (a * b * c) * c⁻¹ := by
  intro A
  have hpd : A.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_diagonal _) fun x hx ↦ ?_
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hx
      funext i
      fin_cases i
      · exact hall.1
      · exact hall.2.1
      · exact hall.2.2
    have hexpr : star x ⬝ᵥ A *ᵥ x =
        a * (x 0) ^ 2 + b * (x 1) ^ 2 + c * (x 2) ^ 2 := by
      simp only [A, star_trivial, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      ring
    rw [hexpr]
    rcases hne with h0 | h1 | h2
    · have : 0 < a * (x 0) ^ 2 := mul_pos ha (sq_pos_of_ne_zero h0)
      nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
    · have : 0 < b * (x 1) ^ 2 := mul_pos hb (sq_pos_of_ne_zero h1)
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 2)]
    · have : 0 < c * (x 2) ^ 2 := mul_pos hc (sq_pos_of_ne_zero h2)
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have h1 : bilinGramDet2 (matrixBilinForm A)
      (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) = a * b := by
    simp [A, bilinGramDet2_def, matrixBilinForm_apply, dotProduct, Matrix.mulVec_diagonal,
      PiLp.ofLp_single]
  have hdet : A.det = a * b * c := by
    simp [A, Matrix.det_diagonal, Fin.prod_univ_three, mul_assoc]
  have hinv_mat : A⁻¹ = Matrix.diagonal ![a⁻¹, b⁻¹, c⁻¹] := by
    refine Matrix.inv_eq_left_inv ?_
    rw [show A = Matrix.diagonal ![a, b, c] from rfl, Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [inv_mul_cancel₀ ha.ne', inv_mul_cancel₀ hb.ne', inv_mul_cancel₀ hc.ne']
  have hinv :
      matrixBilinForm A⁻¹ (EuclideanSpace.single 2 1) (EuclideanSpace.single 2 1) = c⁻¹ := by
    rw [hinv_mat]
    simp [matrixBilinForm_apply, dotProduct, Matrix.mulVec_diagonal, PiLp.ofLp_single]
  have h2 : A.det * matrixBilinForm A⁻¹ (EuclideanSpace.single 2 1) (EuclideanSpace.single 2 1) =
      (a * b * c) * c⁻¹ := by
    rw [hdet, hinv]
  have h3 : a * b = (a * b * c) * c⁻¹ := by
    field_simp [hc.ne']
  exact ⟨hpd, h1, h2, h3⟩

/-- Non-vacuity positive witness: on `EuclideanSpace ℝ (Fin 3)`, the identity map has two-plane
area Jacobian `1 > 0` on the $xy$-plane. -/
theorem twoPlaneAreaJacobian_witness_pos :
    0 < twoPlaneAreaJacobian (LinearMap.id : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _)
      (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) := by
  have h := twoPlaneAreaJacobian_id_of_orthonormal
    (u₁ := (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)))
    (u₂ := (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3)))
    (by simp) (by simp)
    (by simp [EuclideanSpace.inner_single_left])
  rw [h]
  norm_num

/-- Non-tautology degenerate witness: on `EuclideanSpace ℝ (Fin 3)`, the identity map has
two-plane area Jacobian `0` on a repeated vector. -/
theorem twoPlaneAreaJacobian_witness_zero :
    twoPlaneAreaJacobian (LinearMap.id : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _)
      (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) = 0 :=
  twoPlaneAreaJacobian_self _ _

/-- Concrete witness of `averageAreaRatio` on the nontrivial two-point space `Bool` with counting
measure: the average of `(2, 4)` is `3`. -/
theorem averageAreaRatio_count_bool_witness :
    averageAreaRatio (Measure.count : Measure Bool) (fun b ↦ if b then (2 : ℝ) else 4) = 3 := by
  have hμ : ((Measure.count : Measure Bool) Set.univ).toReal = 2 := by
    rw [Measure.count_univ, ENat.card_eq_coe_fintype_card, Fintype.card_bool]
    norm_num
  have hint : ∫ b : Bool, (if b then (2 : ℝ) else 4) ∂Measure.count = 6 := by
    rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
    simp only [Measure.real_def, Measure.count_singleton, ENNReal.toReal_one, one_smul,
      ↓reduceIte, Bool.false_eq_true]
    norm_num
  rw [averageAreaRatio_def, hμ, hint]
  norm_num

/-- Concrete degree-2 factorization witness comparing counting measure on `Fin 4` (volume `4`) and
`Bool` (volume `2`): `mapAverageAreaRatio = 2 * averageAreaRatio = 5`. -/
theorem mapAverageAreaRatio_count_fin4_bool_witness :
    mapAverageAreaRatio (Measure.count : Measure (Fin 4)) (Measure.count : Measure Bool)
        (fun i ↦ (i.val : ℝ) + 1) =
      2 * averageAreaRatio (Measure.count : Measure (Fin 4)) (fun i ↦ (i.val : ℝ) + 1) ∧
    mapAverageAreaRatio (Measure.count : Measure (Fin 4)) (Measure.count : Measure Bool)
        (fun i ↦ (i.val : ℝ) + 1) = 5 := by
  have h4 : ((Measure.count : Measure (Fin 4)) Set.univ).toReal = 4 := by
    rw [Measure.count_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    norm_num
  have h2 : ((Measure.count : Measure Bool) Set.univ).toReal = 2 := by
    rw [Measure.count_univ, ENat.card_eq_coe_fintype_card, Fintype.card_bool]
    norm_num
  have hfac := mapAverageAreaRatio_eq_mul_averageAreaRatio
    (Measure.count : Measure (Fin 4)) (Measure.count : Measure Bool)
    (fun i ↦ (i.val : ℝ) + 1) (d := 2) (by rw [h4, h2]; norm_num) (by rw [h2]; norm_num)
    (by norm_num)
  have hint : ∫ i : Fin 4, ((i.val : ℝ) + 1) ∂Measure.count = 10 := by
    rw [integral_fintype Integrable.of_finite, Fin.sum_univ_four]
    simp only [Measure.real_def, Measure.count_singleton, ENNReal.toReal_one, one_smul,
      Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
  have hval : mapAverageAreaRatio (Measure.count : Measure (Fin 4))
      (Measure.count : Measure Bool) (fun i ↦ (i.val : ℝ) + 1) = 5 := by
    rw [mapAverageAreaRatio_def, h2, hint]
    norm_num
  exact ⟨hfac, hval⟩

end Witnesses

end TauCeti
