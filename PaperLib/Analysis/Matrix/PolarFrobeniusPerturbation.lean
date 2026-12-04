/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.UnitaryStiefel
public import TauCeti.Analysis.InnerProductSpace.Projection.FrobeniusSine

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Procrustes
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Frobenius Polar Perturbation and Procrustes Stiefel Alignment

For finite matrices over an `RCLike` scalar field `𝕜 ∈ {ℝ, ℂ}`, this module develops Frobenius
unitary invariance, positive-semidefinite Sylvester coercivity, Ren-Cang Li's (1995) unitary polar
factor perturbation bounds, and Procrustes alignment of orthonormal subspace frames:

1. **Unitary Frobenius invariance, Sylvester PSD coercivity, and Li's (1995) unitary polar bound**:
   unitary invariance of `Matrix.matrixFrobNorm`; the positive-semidefinite Sylvester lower bound
   `(λ_min(Λ₁) + λ_min(Λ₂)) ‖X‖_F ≤ ‖Λ₁ X + X Λ₂‖_F`; and Li's factor-`2` inequality
   `(σ_min(A) + σ_min(B)) ‖U - V‖_F ≤ 2 ‖A - B‖_F` for polar decompositions `A = U Λ₁`, `B = V Λ₂`
   and its right-unitary counterpart.
2. **Matrix Procrustes alignment**: optimal unitary Procrustes alignment of isometric frames
   `P, P_star : Matrix m (Fin k) 𝕜` (`IsUnitaryCols`) attaining
   `‖P - P_star * Qᴴ‖_F² = 2 ∑ i, (1 - cos θᵢ)` and two-sided `Submodule.sinThetaFrobenius`
   bounds.
3. **Concrete `Fin 2` `ℂ` sharpness witness**:
   exact attainment of `2` in Li's Frobenius polar perturbation bound on `diag(1, Complex.I)`.

## Main declarations

- `Matrix.matrixFrobNorm_unitary_mul`, `Matrix.matrixFrobNorm_mul_unitary`,
  `Matrix.matrixFrobNorm_unitary_mul_mul_unitary`, `Matrix.matrixFrobNorm_unitary_conj`,
  `Matrix.IsHermitian.eigenvalues₀_last_le_eigenvalues`,
  `Matrix.PosSemidef.eigenvalues₀_last_add_mul_matrixFrobNorm_le_rect`,
  `Matrix.PosSemidef.eigenvalues₀_last_add_mul_matrixFrobNorm_le`,
  `Matrix.mul_matrixFrobNorm_unitary_sub_le_two_mul_matrixFrobNorm_sub`,
  `Matrix.matrixFrobNorm_unitary_sub_le_two_div_mul_matrixFrobNorm_sub`,
  `Matrix.mul_matrixFrobNorm_unitary_sub_le_two_mul_matrixFrobNorm_sub_right`.
- `Matrix.exists_unitaryGroup_matrixFrobNorm_sub_mul_conjTranspose_sq_eq`,
  `Matrix.exists_unitaryGroup_matrixFrobNorm_sub_sq_le_two_mul_sinThetaFrobenius_sq`,
  `Matrix.exists_unitaryGroup_matrixFrobNorm_sub_le_sqrt_two_mul_sinThetaFrobenius`,
  `Matrix.sinThetaFrobenius_sq_le_matrixFrobNorm_sub_mul_conjTranspose_sq`.
- `Matrix.li_unitary_polar_perturbation_sharp_fin_two_complex`.
-/

public section

noncomputable section

open scoped Matrix.Norms.L2Operator InnerProductSpace Matrix ComplexOrder

namespace Matrix

/-! ### 1. Sylvester PSD Lower Bound & Li's (1995) Unitary Polar Factor Perturbation Bound -/

section UnitaryFrobAndPolar

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Left multiplication by a unitary matrix preserves `Matrix.matrixFrobNorm`. -/
theorem matrixFrobNorm_unitary_mul {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (U : Matrix.unitaryGroup m 𝕜) (A : Matrix m n 𝕜) :
    ((U : Matrix m m 𝕜) * A).matrixFrobNorm = A.matrixFrobNorm := by
  open scoped Matrix.Norms.Frobenius in
  rw [matrixFrobNorm_eq_frobenius_norm, matrixFrobNorm_eq_frobenius_norm]
  exact frobenius_norm_unitary_mul U A

/-- Right multiplication by a unitary matrix preserves `Matrix.matrixFrobNorm`. -/
theorem matrixFrobNorm_mul_unitary {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) (V : Matrix.unitaryGroup n 𝕜) :
    (A * (V : Matrix n n 𝕜)).matrixFrobNorm = A.matrixFrobNorm := by
  open scoped Matrix.Norms.Frobenius in
  rw [matrixFrobNorm_eq_frobenius_norm, matrixFrobNorm_eq_frobenius_norm]
  exact frobenius_norm_mul_unitary A V

/-- Two-sided unitary multiplication preserves `Matrix.matrixFrobNorm`. -/
theorem matrixFrobNorm_unitary_mul_mul_unitary {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (U : Matrix.unitaryGroup m 𝕜) (A : Matrix m n 𝕜)
    (V : Matrix.unitaryGroup n 𝕜) :
    ((U : Matrix m m 𝕜) * A * (V : Matrix n n 𝕜)).matrixFrobNorm = A.matrixFrobNorm := by
  rw [matrixFrobNorm_mul_unitary, matrixFrobNorm_unitary_mul]

/-- Unitary conjugation `U * A * Uᴴ` preserves `Matrix.matrixFrobNorm`. -/
theorem matrixFrobNorm_unitary_conj {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n 𝕜) (A : Matrix n n 𝕜) :
    ((U : Matrix n n 𝕜) * A * (U : Matrix n n 𝕜)ᴴ).matrixFrobNorm = A.matrixFrobNorm := by
  have hstar : (U : Matrix n n 𝕜)ᴴ = ((star U : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜) := rfl
  rw [hstar, matrixFrobNorm_mul_unitary, matrixFrobNorm_unitary_mul]

/-- The smallest sorted eigenvalue `λ_{|n|-1}(H)` is at most `hH.eigenvalues i` for every
index `i : n`. -/
theorem IsHermitian.eigenvalues₀_last_le_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {H : Matrix n n 𝕜} (hH : H.IsHermitian) (i : n) :
    hH.eigenvalues₀ ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤
      hH.eigenvalues i := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  rw [← e.apply_symm_apply i, hH.eigenvalues_apply_equivOfCardEq]
  exact hH.eigenvalues₀_antitone (Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt (e.symm i).isLt))

private lemma IsHermitian.star_eigenvectorUnitary_mul {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n 𝕜} (hH : H.IsHermitian) :
    ((star hH.eigenvectorUnitary : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜) * H =
      diagonal (RCLike.ofReal ∘ hH.eigenvalues) *
        ((star hH.eigenvectorUnitary : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜) := by
  let U := hH.eigenvectorUnitary
  let Us : Matrix n n 𝕜 := (star U : Matrix.unitaryGroup n 𝕜)
  have hspec : H = (U : Matrix n n 𝕜) * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Us := by
    simpa only [U, Us, Unitary.conjStarAlgAut_apply, Unitary.coe_star] using hH.spectral_theorem
  have hmul : Us * (U : Matrix n n 𝕜) = 1 := Unitary.star_mul_self_of_mem U.2
  calc Us * H = (Us * (U : Matrix n n 𝕜)) * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Us := by
        conv_lhs => rw [hspec]
        simp only [Matrix.mul_assoc]
    _ = diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Us := by rw [hmul, Matrix.one_mul]

private lemma IsHermitian.mul_eigenvectorUnitary {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n 𝕜} (hH : H.IsHermitian) :
    H * (hH.eigenvectorUnitary : Matrix n n 𝕜) =
      (hH.eigenvectorUnitary : Matrix n n 𝕜) * diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
  let U := hH.eigenvectorUnitary
  let Us : Matrix n n 𝕜 := (star U : Matrix.unitaryGroup n 𝕜)
  have hspec : H = (U : Matrix n n 𝕜) * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Us := by
    simpa only [U, Us, Unitary.conjStarAlgAut_apply, Unitary.coe_star] using hH.spectral_theorem
  have hmul : Us * (U : Matrix n n 𝕜) = 1 := Unitary.star_mul_self_of_mem U.2
  calc H * (U : Matrix n n 𝕜)
      = (U : Matrix n n 𝕜) * diagonal (RCLike.ofReal ∘ hH.eigenvalues) *
          (Us * (U : Matrix n n 𝕜)) := by
        conv_lhs => rw [hspec]
        simp only [Matrix.mul_assoc]
    _ = (U : Matrix n n 𝕜) * diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
        rw [hmul, Matrix.mul_one]

/-- **Rectangular Sylvester Frobenius lower bound for positive-semidefinite coefficients.**
For positive-semidefinite `Λ₁ : Matrix m m 𝕜` and `Λ₂ : Matrix n n 𝕜` on nonempty finite index
types and any rectangular `X : Matrix m n 𝕜`,
`(λ_min(Λ₁) + λ_min(Λ₂)) * X.matrixFrobNorm ≤ (Λ₁ * X + X * Λ₂).matrixFrobNorm`. -/
theorem PosSemidef.eigenvalues₀_last_add_mul_matrixFrobNorm_le_rect
    {m n : Type*} [Fintype m] [DecidableEq m] [Nonempty m] [Fintype n] [DecidableEq n] [Nonempty n]
    {Λ₁ : Matrix m m 𝕜} {Λ₂ : Matrix n n 𝕜} (hΛ₁ : Λ₁.PosSemidef) (hΛ₂ : Λ₂.PosSemidef)
    (X : Matrix m n 𝕜) :
    (hΛ₁.isHermitian.eigenvalues₀
          ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ +
        hΛ₂.isHermitian.eigenvalues₀
          ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) *
      X.matrixFrobNorm ≤ (Λ₁ * X + X * Λ₂).matrixFrobNorm := by
  let U₁ := hΛ₁.isHermitian.eigenvectorUnitary
  let U₂ := hΛ₂.isHermitian.eigenvectorUnitary
  let d₁ := hΛ₁.isHermitian.eigenvalues
  let d₂ := hΛ₂.isHermitian.eigenvalues
  let Q₁s : Matrix m m 𝕜 := (star U₁ : Matrix.unitaryGroup m 𝕜)
  let Q₂ : Matrix n n 𝕜 := U₂
  let Y : Matrix m n 𝕜 := Q₁s * X * Q₂
  let D : Matrix m n 𝕜 := diagonal (RCLike.ofReal ∘ d₁) * Y + Y * diagonal (RCLike.ofReal ∘ d₂)
  let μ₁ :=
    hΛ₁.isHermitian.eigenvalues₀ ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let μ₂ :=
    hΛ₂.isHermitian.eigenvalues₀ ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hμ : 0 ≤ μ₁ + μ₂ := add_nonneg (hΛ₁.eigenvalues₀_nonneg _) (hΛ₂.eigenvalues₀_nonneg _)
  have hconj : Q₁s * (Λ₁ * X + X * Λ₂) * Q₂ = D := by
    have h1 := hΛ₁.isHermitian.star_eigenvectorUnitary_mul
    have h2 := hΛ₂.isHermitian.mul_eigenvectorUnitary
    simp only [Y, D, Matrix.mul_add, Matrix.add_mul]
    congr 1
    · dsimp only [Q₁s, d₁, U₁]
      rw [← Matrix.mul_assoc _ Λ₁ X, h1]; simp only [Matrix.mul_assoc]
    · dsimp only [Q₂, d₂, U₂]
      rw [Matrix.mul_assoc, Matrix.mul_assoc X Λ₂ _, h2]; simp only [Matrix.mul_assoc]
  rw [(matrixFrobNorm_unitary_mul_mul_unitary (star U₁) X U₂).symm,
    (matrixFrobNorm_unitary_mul_mul_unitary (star U₁) (Λ₁ * X + X * Λ₂) U₂).symm, hconj]
  refine (sq_le_sq₀ (mul_nonneg hμ (matrixFrobNorm_nonneg Y)) (matrixFrobNorm_nonneg D)).mp ?_
  rw [mul_pow, matrixFrobNorm_sq, matrixFrobNorm_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hentry : D i j = ((d₁ i + d₂ j : ℝ) : 𝕜) * Y i j := by
    simp only [D, Matrix.add_apply, diagonal_mul, mul_diagonal, Function.comp_apply,
      RCLike.ofReal_add]
    ring
  have hd_le : μ₁ + μ₂ ≤ d₁ i + d₂ j :=
    add_le_add (hΛ₁.isHermitian.eigenvalues₀_last_le_eigenvalues i)
      (hΛ₂.isHermitian.eigenvalues₀_last_le_eigenvalues j)
  rw [hentry, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hμ.trans hd_le), mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hμ hd_le 2) (sq_nonneg _)

/-- **Sylvester Frobenius lower bound for positive-semidefinite matrices.**
For positive-semidefinite `Λ₁, Λ₂ : Matrix n n 𝕜` on a nonempty finite index type `n` and any
`X : Matrix n n 𝕜`,
`(λ_{n-1}(Λ₁) + λ_{n-1}(Λ₂)) * X.matrixFrobNorm ≤ (Λ₁ * X + X * Λ₂).matrixFrobNorm`. -/
theorem PosSemidef.eigenvalues₀_last_add_mul_matrixFrobNorm_le
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {Λ₁ Λ₂ : Matrix n n 𝕜} (hΛ₁ : Λ₁.PosSemidef) (hΛ₂ : Λ₂.PosSemidef) (X : Matrix n n 𝕜) :
    (hΛ₁.isHermitian.eigenvalues₀
          ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ +
        hΛ₂.isHermitian.eigenvalues₀
          ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) *
      X.matrixFrobNorm ≤ (Λ₁ * X + X * Λ₂).matrixFrobNorm :=
  hΛ₁.eigenvalues₀_last_add_mul_matrixFrobNorm_le_rect hΛ₂ X

/-- **Unitary polar factor perturbation bound (multiplicative Frobenius form).**
If `A = U * Λ₁` and `B = V * Λ₂` are left-unitary polar decompositions over `[RCLike 𝕜]` on a
nonempty finite index type `n`, with `U, V : Matrix.unitaryGroup n 𝕜` and positive-semidefinite
`Λ₁, Λ₂ : Matrix n n 𝕜`, then
`(σ_min(A) + σ_min(B)) * (U - V).matrixFrobNorm ≤ 2 * (A - B).matrixFrobNorm`. -/
theorem mul_matrixFrobNorm_unitary_sub_le_two_mul_matrixFrobNorm_sub
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A B Λ₁ Λ₂ : Matrix n n 𝕜} {U V : Matrix.unitaryGroup n 𝕜}
    (hΛ₁ : Λ₁.PosSemidef) (hΛ₂ : Λ₂.PosSemidef)
    (hA : A = (U : Matrix n n 𝕜) * Λ₁) (hB : B = (V : Matrix n n 𝕜) * Λ₂) :
    ((toEuclideanLin A).singularValues (Fintype.card n - 1) +
        (toEuclideanLin B).singularValues (Fintype.card n - 1)) *
      ((U : Matrix n n 𝕜) - (V : Matrix n n 𝕜)).matrixFrobNorm ≤
    2 * (A - B).matrixFrobNorm := by
  let lastIdx : Fin (Fintype.card n) :=
    ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let Q_u : Matrix.unitaryGroup n 𝕜 := star U * V
  let Q : Matrix n n 𝕜 := Q_u
  let E : Matrix n n 𝕜 := ((star U : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜) * (A - B)
  have hQ_def : Q = (U : Matrix n n 𝕜)ᴴ * (V : Matrix n n 𝕜) := rfl
  have hUU : (U : Matrix n n 𝕜)ᴴ * (U : Matrix n n 𝕜) = 1 := mem_unitaryGroup_iff'.mp U.2
  have hQQ : Qᴴ * Q = 1 := mem_unitaryGroup_iff'.mp Q_u.2
  have hE_eq : E = Λ₁ - Q * Λ₂ := by
    change (U : Matrix n n 𝕜)ᴴ * (A - B) = Λ₁ - Q * Λ₂
    rw [hA, hB, Matrix.mul_sub, ← Matrix.mul_assoc, hUU, Matrix.one_mul, ← Matrix.mul_assoc, hQ_def]
  have hSyl : E - Eᴴ * Q = Λ₁ * (1 - Q) + (1 - Q) * Λ₂ := by
    have hEh : Eᴴ = Λ₁ - Λ₂ * Qᴴ := by
      rw [hE_eq, conjTranspose_sub, conjTranspose_mul, hΛ₁.isHermitian.eq, hΛ₂.isHermitian.eq]
    rw [hEh, hE_eq, Matrix.sub_mul, Matrix.mul_assoc Λ₂, hQQ, Matrix.mul_one, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]
    abel
  have hUV_norm : ((U : Matrix n n 𝕜) - (V : Matrix n n 𝕜)).matrixFrobNorm =
      (1 - Q).matrixFrobNorm := by
    have hmul : ((star U : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜) *
        ((U : Matrix n n 𝕜) - (V : Matrix n n 𝕜)) = 1 - Q := by
      change (U : Matrix n n 𝕜)ᴴ * ((U : Matrix n n 𝕜) - (V : Matrix n n 𝕜)) = 1 - Q
      rw [Matrix.mul_sub, hUU, hQ_def]
    rw [← matrixFrobNorm_unitary_mul (star U) ((U : Matrix n n 𝕜) - (V : Matrix n n 𝕜)), hmul]
  have hE_norm : E.matrixFrobNorm = (A - B).matrixFrobNorm :=
    matrixFrobNorm_unitary_mul (star U) (A - B)
  have hEhQ_norm : (Eᴴ * Q).matrixFrobNorm = (A - B).matrixFrobNorm := by
    rw [matrixFrobNorm_mul_unitary Eᴴ Q_u, matrixFrobNorm_conjTranspose, hE_norm]
  have hσA : (toEuclideanLin A).singularValues (Fintype.card n - 1) =
      hΛ₁.isHermitian.eigenvalues₀ lastIdx := by
    rw [hA, singularValues_toEuclideanLin_unitary_mul]
    exact singularValues_toEuclideanLin_of_posSemidef hΛ₁ lastIdx
  have hσB : (toEuclideanLin B).singularValues (Fintype.card n - 1) =
      hΛ₂.isHermitian.eigenvalues₀ lastIdx := by
    rw [hB, singularValues_toEuclideanLin_unitary_mul]
    exact singularValues_toEuclideanLin_of_posSemidef hΛ₂ lastIdx
  calc ((toEuclideanLin A).singularValues (Fintype.card n - 1) +
          (toEuclideanLin B).singularValues (Fintype.card n - 1)) *
        ((U : Matrix n n 𝕜) - (V : Matrix n n 𝕜)).matrixFrobNorm
      = (hΛ₁.isHermitian.eigenvalues₀ lastIdx + hΛ₂.isHermitian.eigenvalues₀ lastIdx) *
          (1 - Q).matrixFrobNorm := by rw [hσA, hσB, hUV_norm]
    _ ≤ (Λ₁ * (1 - Q) + (1 - Q) * Λ₂).matrixFrobNorm :=
          hΛ₁.eigenvalues₀_last_add_mul_matrixFrobNorm_le hΛ₂ (1 - Q)
    _ = (E - Eᴴ * Q).matrixFrobNorm := by rw [hSyl]
    _ ≤ E.matrixFrobNorm + (-(Eᴴ * Q)).matrixFrobNorm := by
          rw [sub_eq_add_neg]; exact matrixFrobNorm_add_le E (-(Eᴴ * Q))
    _ = 2 * (A - B).matrixFrobNorm := by rw [matrixFrobNorm_neg, hE_norm, hEhQ_norm]; ring

/-- **Unitary polar factor perturbation bound (divided Frobenius form).**
When `0 < σ_min(A) + σ_min(B)` in polar decompositions `A = U * Λ₁` and `B = V * Λ₂` with
`Λ₁, Λ₂` positive semidefinite,
`(U - V).matrixFrobNorm ≤ (2 / (σ_min(A) + σ_min(B))) * (A - B).matrixFrobNorm`. -/
theorem matrixFrobNorm_unitary_sub_le_two_div_mul_matrixFrobNorm_sub
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A B Λ₁ Λ₂ : Matrix n n 𝕜} {U V : Matrix.unitaryGroup n 𝕜}
    (hΛ₁ : Λ₁.PosSemidef) (hΛ₂ : Λ₂.PosSemidef)
    (hA : A = (U : Matrix n n 𝕜) * Λ₁) (hB : B = (V : Matrix n n 𝕜) * Λ₂)
    (hpos : 0 < (toEuclideanLin A).singularValues (Fintype.card n - 1) +
      (toEuclideanLin B).singularValues (Fintype.card n - 1)) :
    ((U : Matrix n n 𝕜) - (V : Matrix n n 𝕜)).matrixFrobNorm ≤
      2 / ((toEuclideanLin A).singularValues (Fintype.card n - 1) +
          (toEuclideanLin B).singularValues (Fintype.card n - 1)) *
        (A - B).matrixFrobNorm := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos, mul_comm ((U : Matrix n n 𝕜) - V).matrixFrobNorm]
  exact mul_matrixFrobNorm_unitary_sub_le_two_mul_matrixFrobNorm_sub hΛ₁ hΛ₂ hA hB

/-- **Right-unitary polar factor perturbation bound.**
If `A = Λ₁ * U` and `B = Λ₂ * V` with `U, V : Matrix.unitaryGroup n 𝕜` and positive-semidefinite
`Λ₁, Λ₂ : Matrix n n 𝕜`, then
`(σ_min(A) + σ_min(B)) * (U - V).matrixFrobNorm ≤ 2 * (A - B).matrixFrobNorm`. -/
theorem mul_matrixFrobNorm_unitary_sub_le_two_mul_matrixFrobNorm_sub_right
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A B Λ₁ Λ₂ : Matrix n n 𝕜} {U V : Matrix.unitaryGroup n 𝕜}
    (hΛ₁ : Λ₁.PosSemidef) (hΛ₂ : Λ₂.PosSemidef)
    (hA : A = Λ₁ * (U : Matrix n n 𝕜)) (hB : B = Λ₂ * (V : Matrix n n 𝕜)) :
    ((toEuclideanLin A).singularValues (Fintype.card n - 1) +
        (toEuclideanLin B).singularValues (Fintype.card n - 1)) *
      ((U : Matrix n n 𝕜) - (V : Matrix n n 𝕜)).matrixFrobNorm ≤
    2 * (A - B).matrixFrobNorm := by
  have hAh : Aᴴ = ((star U : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜) * Λ₁ := by
    rw [hA, conjTranspose_mul, hΛ₁.isHermitian.eq]; rfl
  have hBh : Bᴴ = ((star V : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜) * Λ₂ := by
    rw [hB, conjTranspose_mul, hΛ₂.isHermitian.eq]; rfl
  have hmain := mul_matrixFrobNorm_unitary_sub_le_two_mul_matrixFrobNorm_sub hΛ₁ hΛ₂ hAh hBh
  have hσ (M : Matrix n n 𝕜) :
      (toEuclideanLin Mᴴ).singularValues = (toEuclideanLin M).singularValues := by
    rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]
  have hUV : (((star U : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜) -
      ((star V : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜)).matrixFrobNorm =
      ((U : Matrix n n 𝕜) - (V : Matrix n n 𝕜)).matrixFrobNorm := by
    change ((U : Matrix n n 𝕜)ᴴ - (V : Matrix n n 𝕜)ᴴ).matrixFrobNorm = _
    rw [← conjTranspose_sub, matrixFrobNorm_conjTranspose]
  have hAB : (Aᴴ - Bᴴ).matrixFrobNorm = (A - B).matrixFrobNorm := by
    rw [← conjTranspose_sub, matrixFrobNorm_conjTranspose]
  rwa [hσ A, hσ B, hUV, hAB] at hmain

end UnitaryFrobAndPolar

/-! ### 2. Procrustes Alignment of Orthonormal Frames -/

section ProcrustesAlignment

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma matrixFrobNorm_sq_eq_sum_norm_toEuclideanLin_basisFun_sq
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (M : Matrix m n 𝕜) :
    M.matrixFrobNorm ^ 2 = ∑ j : n, ‖M.toEuclideanLin (EuclideanSpace.basisFun n 𝕜 j)‖ ^ 2 := by
  rw [matrixFrobNorm_sq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp [toEuclideanLin, EuclideanSpace.basisFun_apply, Matrix.mulVec_single]

private lemma synthesisMapIsometry_toEuclideanLin_basisFun_apply
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] {P : Matrix m n 𝕜}
    (hv : Orthonormal 𝕜 (fun j : n ↦ P.toEuclideanLin (EuclideanSpace.basisFun n 𝕜 j)))
    (a : EuclideanSpace 𝕜 n) :
    hv.synthesisMapIsometry a = P.toEuclideanLin a := by
  let e := EuclideanSpace.basisFun n 𝕜
  rw [Orthonormal.synthesisMapIsometry_apply]
  simp_rw [← map_smul, ← map_sum]
  exact congrArg P.toEuclideanLin (by simpa [e] using e.sum_repr a)

/-- **Matrix Procrustes alignment via principal cosines.**
For unitary-column frames `P, P_star : Matrix m (Fin k) 𝕜` (`P.IsUnitaryCols`,
`P_star.IsUnitaryCols`), there exists a unitary matrix `Q : Matrix.unitaryGroup (Fin k) 𝕜` aligning
the columns of `P_star` to `P` with exact squared Frobenius error
`(P - P_star * Qᴴ).matrixFrobNorm ^ 2 = 2 * ∑ i : Fin k, (1 - cos θᵢ(ran P, ran P_star))`. -/
theorem exists_unitaryGroup_matrixFrobNorm_sub_mul_conjTranspose_sq_eq
    {m : Type*} [Fintype m] {k : ℕ} {P P_star : Matrix m (Fin k) 𝕜}
    (hP : P.IsUnitaryCols) (hP_star : P_star.IsUnitaryCols) :
    ∃ Q : Matrix.unitaryGroup (Fin k) 𝕜,
      (P - P_star * (Q : Matrix (Fin k) (Fin k) 𝕜)ᴴ).matrixFrobNorm ^ 2 =
        2 * ∑ i : Fin k,
          (1 - (LinearMap.range P.toEuclideanLin).principalCosines
            (LinearMap.range P_star.toEuclideanLin) i) := by
  let e := EuclideanSpace.basisFun (Fin k) 𝕜
  let u : Fin k → EuclideanSpace 𝕜 m := fun j ↦ P.toEuclideanLin (e j)
  let v : Fin k → EuclideanSpace 𝕜 m := fun j ↦ P_star.toEuclideanLin (e j)
  have hu : Orthonormal 𝕜 u := by
    simpa only [u, e, EuclideanSpace.basisFun_apply] using hP.orthonormal_cols
  have hv : Orthonormal 𝕜 v := by
    simpa only [v, e, EuclideanSpace.basisFun_apply] using hP_star.orthonormal_cols
  have hspan_u : Submodule.span 𝕜 (Set.range u) = LinearMap.range P.toEuclideanLin := by
    simpa only [u, e, EuclideanSpace.basisFun_apply] using span_cols_eq_range_toEuclideanLin P
  have hspan_v : Submodule.span 𝕜 (Set.range v) = LinearMap.range P_star.toEuclideanLin := by
    simpa only [v, e, EuclideanSpace.basisFun_apply] using
      span_cols_eq_range_toEuclideanLin P_star
  obtain ⟨W, hW⟩ :=
    (TauCeti.overlapOperator 𝕜 u v).exists_linearIsometryEquiv_trace_comp_eq_kyFanSum
  let M_u : Matrix.unitaryGroup (Fin k) 𝕜 :=
    ⟨W.toLinearEquiv.toLinearMap.toMatrix e.toBasis e.toBasis, W.toMatrix_mem_unitaryGroup e e⟩
  let Q : Matrix.unitaryGroup (Fin k) 𝕜 := star M_u
  have hM_lin : (M_u : Matrix (Fin k) (Fin k) 𝕜).toEuclideanLin = W.toLinearEquiv.toLinearMap := by
    rw [toEuclideanLin_eq_toLin_orthonormal]
    exact Matrix.toLin_toMatrix e.toBasis e.toBasis W.toLinearEquiv.toLinearMap
  let w : Fin k → EuclideanSpace 𝕜 m :=
    fun j ↦ (P_star * (Q : Matrix (Fin k) (Fin k) 𝕜)ᴴ).toEuclideanLin (e j)
  have hw_eq (j : Fin k) : w j = hv.synthesisMapIsometry (W (e j)) := by
    rw [synthesisMapIsometry_toEuclideanLin_basisFun_apply hv]
    have hmul := toLpLin_mul (p := 2) (q := 2) (r := 2) P_star (M_u : Matrix (Fin k) (Fin k) 𝕜)
    dsimp only [w]
    rw [show (Q : Matrix (Fin k) (Fin k) 𝕜)ᴴ = M_u from conjTranspose_conjTranspose _, hmul,
      LinearMap.comp_apply, hM_lin]
    rfl
  have hw : Orthonormal 𝕜 w := by
    rw [funext hw_eq]
    exact e.orthonormal.comp_linearIsometry (hv.synthesisMapIsometry.comp W.toLinearIsometry)
  have hcos := hu.principalCosines_eq_cosPrincipalAngles hv hspan_u hspan_v
  have hinner_sum :
      ∑ j : Fin k, ⟪u j, w j⟫_𝕜 = ((∑ i : Fin k, TauCeti.cosPrincipalAngles hu hv i : ℝ) : 𝕜) := by
    rw [finrank_euclideanSpace, Fintype.card_fin,
      ← TauCeti.sum_range_cosPrincipalAngles_eq_kyFanSum hu hv,
      LinearMap.trace_eq_sum_inner _ e] at hW
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ TauCeti.cosPrincipalAngles hu hv i) k, ← hW]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hw_eq j, EuclideanSpace.basisFun_inner, TauCeti.overlapOperator_def, LinearMap.comp_apply,
      LinearMap.comp_apply, TauCeti.analysisMap_apply, ← hv.synthesisMapIsometry_toLinearMap,
      LinearIsometry.coe_toLinearMap]
    rfl
  refine ⟨Q, ?_⟩
  calc (P - P_star * (Q : Matrix (Fin k) (Fin k) 𝕜)ᴴ).matrixFrobNorm ^ 2
      = ∑ j : Fin k, ‖w j - u j‖ ^ 2 := by
        rw [matrixFrobNorm_sq_eq_sum_norm_toEuclideanLin_basisFun_sq]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [map_sub, norm_sub_rev]; rfl
    _ = 2 * ((Fintype.card (Fin k) : ℝ) - RCLike.re (∑ j : Fin k, ⟪u j, w j⟫_𝕜)) :=
        hu.sum_norm_sub_sq_eq hw
    _ = 2 * ∑ i : Fin k,
          (1 - (LinearMap.range P.toEuclideanLin).principalCosines
            (LinearMap.range P_star.toEuclideanLin) i) := by
        rw [hinner_sum, RCLike.ofReal_re, hcos, Fintype.card_fin, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- **Procrustes squared-Frobenius sine upper bound.**
For unitary-column frames `P, P_star : Matrix m (Fin k) 𝕜` (`P.IsUnitaryCols`,
`P_star.IsUnitaryCols`), there exists `Q : Matrix.unitaryGroup (Fin k) 𝕜` such that
`(P - P_star * Qᴴ).matrixFrobNorm ^ 2 ≤ 2 * sinThetaFrobenius(ran P, ran P_star) ^ 2`. -/
theorem exists_unitaryGroup_matrixFrobNorm_sub_sq_le_two_mul_sinThetaFrobenius_sq
    {m : Type*} [Fintype m] {k : ℕ} {P P_star : Matrix m (Fin k) 𝕜}
    (hP : P.IsUnitaryCols) (hP_star : P_star.IsUnitaryCols) :
    ∃ Q : Matrix.unitaryGroup (Fin k) 𝕜,
      (P - P_star * (Q : Matrix (Fin k) (Fin k) 𝕜)ᴴ).matrixFrobNorm ^ 2 ≤
        2 * ((LinearMap.range P.toEuclideanLin).sinThetaFrobenius
          (LinearMap.range P_star.toEuclideanLin)) ^ 2 := by
  obtain ⟨Q, hQ⟩ := exists_unitaryGroup_matrixFrobNorm_sub_mul_conjTranspose_sq_eq hP hP_star
  refine ⟨Q, hQ.le.trans ?_⟩
  let hu : Orthonormal 𝕜 (fun j : Fin k ↦ P.toEuclideanLin (EuclideanSpace.basisFun (Fin k) 𝕜 j)) :=
    by simpa only [EuclideanSpace.basisFun_apply] using hP.orthonormal_cols
  let hv : Orthonormal 𝕜
      (fun j : Fin k ↦ P_star.toEuclideanLin (EuclideanSpace.basisFun (Fin k) 𝕜 j)) := by
    simpa only [EuclideanSpace.basisFun_apply] using hP_star.orthonormal_cols
  have hspan_u :
      Submodule.span 𝕜 (Set.range
        fun j : Fin k ↦ P.toEuclideanLin (EuclideanSpace.basisFun (Fin k) 𝕜 j)) =
        LinearMap.range P.toEuclideanLin := by
    simpa only [EuclideanSpace.basisFun_apply] using span_cols_eq_range_toEuclideanLin P
  have hspan_v :
      Submodule.span 𝕜 (Set.range
        fun j : Fin k ↦ P_star.toEuclideanLin (EuclideanSpace.basisFun (Fin k) 𝕜 j)) =
        LinearMap.range P_star.toEuclideanLin := by
    simpa only [EuclideanSpace.basisFun_apply] using span_cols_eq_range_toEuclideanLin P_star
  have hdim : Module.finrank 𝕜 (LinearMap.range P.toEuclideanLin) =
      Module.finrank 𝕜 (LinearMap.range P_star.toEuclideanLin) := by
    rw [hP.finrank_range_toEuclideanLin, hP_star.finrank_range_toEuclideanLin]
  rw [(LinearMap.range P.toEuclideanLin).sinThetaFrobenius_comm
      (LinearMap.range P_star.toEuclideanLin) hdim,
    Submodule.sq_sinThetaFrobenius_eq_sinThetaSq_of_orthonormal _ _ hu hv hspan_u hspan_v,
    TauCeti.sinThetaSq_def, Fintype.card_fin,
    ← Fin.sum_univ_eq_sum_range (fun i ↦ 1 - TauCeti.cosPrincipalAngles hu hv i ^ 2) k,
    hu.principalCosines_eq_cosPrincipalAngles hv hspan_u hspan_v]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) zero_le_two
  nlinarith [TauCeti.cosPrincipalAngles_nonneg hu hv i, TauCeti.cosPrincipalAngles_le_one hu hv i]

/-- **Procrustes Frobenius sine upper bound (unsquared form).**
For unitary-column frames `P, P_star : Matrix m (Fin k) 𝕜`, there exists
`Q : Matrix.unitaryGroup (Fin k) 𝕜` such that
`(P - P_star * Qᴴ).matrixFrobNorm ≤ √2 * sinThetaFrobenius(ran P, ran P_star)`. -/
theorem exists_unitaryGroup_matrixFrobNorm_sub_le_sqrt_two_mul_sinThetaFrobenius
    {m : Type*} [Fintype m] {k : ℕ} {P P_star : Matrix m (Fin k) 𝕜}
    (hP : P.IsUnitaryCols) (hP_star : P_star.IsUnitaryCols) :
    ∃ Q : Matrix.unitaryGroup (Fin k) 𝕜,
      (P - P_star * (Q : Matrix (Fin k) (Fin k) 𝕜)ᴴ).matrixFrobNorm ≤
        Real.sqrt 2 * (LinearMap.range P.toEuclideanLin).sinThetaFrobenius
          (LinearMap.range P_star.toEuclideanLin) := by
  obtain ⟨Q, hQ⟩ :=
    exists_unitaryGroup_matrixFrobNorm_sub_sq_le_two_mul_sinThetaFrobenius_sq hP hP_star
  refine ⟨Q, (sq_le_sq₀ (matrixFrobNorm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (Submodule.sinThetaFrobenius_nonneg _ _))).mp ?_⟩
  rwa [mul_pow, Real.sq_sqrt zero_le_two]

/-- **Procrustes lower bound over all unitary alignments.**
For unitary-column frames `P, P_star : Matrix m (Fin k) 𝕜` and every
`R : Matrix.unitaryGroup (Fin k) 𝕜`,
`sinThetaFrobenius(ran P, ran P_star) ^ 2 ≤ (P - P_star * Rᴴ).matrixFrobNorm ^ 2`. -/
theorem sinThetaFrobenius_sq_le_matrixFrobNorm_sub_mul_conjTranspose_sq
    {m : Type*} [Fintype m] {k : ℕ} {P P_star : Matrix m (Fin k) 𝕜}
    (hP : P.IsUnitaryCols) (hP_star : P_star.IsUnitaryCols) (R : Matrix.unitaryGroup (Fin k) 𝕜) :
    ((LinearMap.range P.toEuclideanLin).sinThetaFrobenius
      (LinearMap.range P_star.toEuclideanLin)) ^ 2 ≤
      (P - P_star * (R : Matrix (Fin k) (Fin k) 𝕜)ᴴ).matrixFrobNorm ^ 2 := by
  let e := EuclideanSpace.basisFun (Fin k) 𝕜
  let u : Fin k → EuclideanSpace 𝕜 m := fun j ↦ P.toEuclideanLin (e j)
  let v : Fin k → EuclideanSpace 𝕜 m := fun j ↦ P_star.toEuclideanLin (e j)
  let w : Fin k → EuclideanSpace 𝕜 m :=
    fun j ↦ (P_star * (R : Matrix (Fin k) (Fin k) 𝕜)ᴴ).toEuclideanLin (e j)
  have hu : Orthonormal 𝕜 u := by
    simpa only [u, e, EuclideanSpace.basisFun_apply] using hP.orthonormal_cols
  have hv : Orthonormal 𝕜 v := by
    simpa only [v, e, EuclideanSpace.basisFun_apply] using hP_star.orthonormal_cols
  have hPR : (P_star * (R : Matrix (Fin k) (Fin k) 𝕜)ᴴ).IsUnitaryCols :=
    hP_star.mul (IsUnitaryCols.of_mem_unitaryGroup (star R).2)
  have hw : Orthonormal 𝕜 w := by
    simpa only [w, e, EuclideanSpace.basisFun_apply] using hPR.orthonormal_cols
  have hspan_u : Submodule.span 𝕜 (Set.range u) = LinearMap.range P.toEuclideanLin := by
    simpa only [u, e, EuclideanSpace.basisFun_apply] using span_cols_eq_range_toEuclideanLin P
  have hspan_v : Submodule.span 𝕜 (Set.range v) = LinearMap.range P_star.toEuclideanLin := by
    simpa only [v, e, EuclideanSpace.basisFun_apply] using
      span_cols_eq_range_toEuclideanLin P_star
  have hwv : ∀ j, w j ∈ Submodule.span 𝕜 (Set.range v) := fun j ↦ by
    rw [hspan_v]
    refine ⟨(R : Matrix (Fin k) (Fin k) 𝕜)ᴴ.toEuclideanLin (e j), ?_⟩
    have hmul := toLpLin_mul (p := 2) (q := 2) (r := 2) P_star (R : Matrix (Fin k) (Fin k) 𝕜)ᴴ
    dsimp only [w]
    rw [hmul, LinearMap.comp_apply]
  have hdim : Module.finrank 𝕜 (LinearMap.range P.toEuclideanLin) =
      Module.finrank 𝕜 (LinearMap.range P_star.toEuclideanLin) := by
    rw [hP.finrank_range_toEuclideanLin, hP_star.finrank_range_toEuclideanLin]
  calc ((LinearMap.range P.toEuclideanLin).sinThetaFrobenius
          (LinearMap.range P_star.toEuclideanLin)) ^ 2
      = TauCeti.sinThetaSq hu hv := by
        rw [(LinearMap.range P.toEuclideanLin).sinThetaFrobenius_comm
            (LinearMap.range P_star.toEuclideanLin) hdim,
          Submodule.sq_sinThetaFrobenius_eq_sinThetaSq_of_orthonormal _ _ hu hv hspan_u hspan_v]
    _ ≤ 2 * ∑ i ∈ Finset.range (Fintype.card (Fin k)),
          (1 - TauCeti.cosPrincipalAngles hu hv i) := by
        rw [TauCeti.sinThetaSq_def, Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ ↦ by
          nlinarith [TauCeti.cosPrincipalAngles_nonneg hu hv i,
            TauCeti.cosPrincipalAngles_le_one hu hv i]
    _ ≤ ∑ j : Fin k, ‖w j - u j‖ ^ 2 :=
        TauCeti.two_mul_sum_one_sub_cosPrincipalAngles_le_sum_norm_sub_sq hu hv hw hwv
    _ = (P - P_star * (R : Matrix (Fin k) (Fin k) 𝕜)ᴴ).matrixFrobNorm ^ 2 := by
        rw [matrixFrobNorm_sq_eq_sum_norm_toEuclideanLin_basisFun_sq]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [map_sub, norm_sub_rev]; rfl

end ProcrustesAlignment

/-! ### 3. Concrete `Fin 2` `ℂ` Sharpness Witness -/

section FinTwoComplexWitness

/-- **Sharpness and attainment of Li's unitary polar bound on `Matrix (Fin 2) (Fin 2) ℂ`.**
For `A = 1` and the `90°` complex phase perturbation `B = diagonal ![1, Complex.I]`, the unitary
polar factors `U = 1` and `V = diagonal ![1, Complex.I]` with `Λ₁ = Λ₂ = 1` satisfy
`0 < (A - B).matrixFrobNorm` (`= √2`) and attain exact equality
`(σ_min(A) + σ_min(B)) * (U - V).matrixFrobNorm = 2 * √2 = 2 * (A - B).matrixFrobNorm`
in `Matrix.mul_matrixFrobNorm_unitary_sub_le_two_mul_matrixFrobNorm_sub`. -/
theorem li_unitary_polar_perturbation_sharp_fin_two_complex :
    ∃ (A B Λ₁ Λ₂ : Matrix (Fin 2) (Fin 2) ℂ) (U V : Matrix.unitaryGroup (Fin 2) ℂ),
      A = 1 ∧ B = diagonal ![1, Complex.I] ∧
      Λ₁.PosSemidef ∧ Λ₂.PosSemidef ∧
      A = (U : Matrix (Fin 2) (Fin 2) ℂ) * Λ₁ ∧
      B = (V : Matrix (Fin 2) (Fin 2) ℂ) * Λ₂ ∧
      0 < (A - B).matrixFrobNorm ∧
      ((toEuclideanLin A).singularValues (Fintype.card (Fin 2) - 1) +
          (toEuclideanLin B).singularValues (Fintype.card (Fin 2) - 1)) *
        ((U : Matrix (Fin 2) (Fin 2) ℂ) - (V : Matrix (Fin 2) (Fin 2) ℂ)).matrixFrobNorm =
        2 * Real.sqrt 2 ∧
      2 * (A - B).matrixFrobNorm = 2 * Real.sqrt 2 := by
  let d : Fin 2 → ℂ := ![1, Complex.I]
  have hV_mem : diagonal d ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [d, star_eq_conjTranspose, diagonal_conjTranspose]
  let U : Matrix.unitaryGroup (Fin 2) ℂ := 1
  let V : Matrix.unitaryGroup (Fin 2) ℂ := ⟨diagonal d, hV_mem⟩
  let A : Matrix (Fin 2) (Fin 2) ℂ := 1
  let B : Matrix (Fin 2) (Fin 2) ℂ := diagonal d
  have hAB_frob : (A - B).matrixFrobNorm = Real.sqrt 2 := by
    rw [matrixFrobNorm_def, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, A, B, d, Matrix.sub_apply, Matrix.one_apply, diagonal_apply,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ↓reduceIte,
      Nat.succ_ne_self, Fin.one_eq_zero_iff, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_add, add_zero]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num
  have hσ_one : (toEuclideanLin (1 : Matrix (Fin 2) (Fin 2) ℂ)).singularValues 1 = 1 :=
    singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary
      (1 : Matrix (Fin 2) (Fin 2) ℂ) (fun _ ↦ 1) (fun _ ↦ zero_le_one) antitone_const
      (1 : Matrix.unitaryGroup (Fin 2) ℂ) (1 : Matrix.unitaryGroup (Fin 2) ℂ) (by simp) (1 : Fin 2)
  have hσ_B : (toEuclideanLin B).singularValues 1 = 1 := by
    rw [show B = (V : Matrix (Fin 2) (Fin 2) ℂ) * 1 from (Matrix.mul_one _).symm,
      singularValues_toEuclideanLin_unitary_mul, hσ_one]
  refine ⟨A, B, 1, 1, U, V, rfl, rfl, PosSemidef.one, PosSemidef.one,
    (Matrix.mul_one _).symm, (Matrix.mul_one _).symm, by rw [hAB_frob]; positivity, ?_,
    by rw [hAB_frob]⟩
  rw [show Fintype.card (Fin 2) - 1 = 1 by simp,
    show ((U : Matrix (Fin 2) (Fin 2) ℂ) - V) = A - B from rfl, hAB_frob,
    show A = 1 from rfl, hσ_one, hσ_B]
  ring

end FinTwoComplexWitness

end Matrix
