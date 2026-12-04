/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Rpow

/-!
# Equal-Determinant Congruence and Biedrzycki's Common-Diagonal Theorem

This module under standard Lean axioms formalizes congruence transformations of real symmetric
positive-definite matrices (`Matrix.PosDef`), including canonical whitening congruences, exact
characterizations of orthogonal-plus-isotropic-scaling congruences, scalar determinant rescaling,
and **Biedrzycki's Common-Diagonal Congruence Theorem**.

## Main declarations

- **Canonical whitening congruence**:
  `Matrix.PosDef.isUnit_rpow_neg_half_mul_rpow_half`,
  `Matrix.PosDef.rpow_neg_half_mul_rpow_half_congr`, `Matrix.PosDef.exists_congr_eq`,
  `Matrix.PosDef.rpow_neg_half_mul_rpow_half_transpose_mul_self`,
  `Matrix.PosDef.det_rpow_neg_half_mul_rpow_half`,
  `Matrix.PosDef.det_rpow_neg_half_mul_rpow_half_of_det_eq`.
- **Orthogonal and isotropic scaling characterizations**:
  `Matrix.transpose_mul_self_eq_smul_one_iff_exists_orthogonal`,
  `Matrix.PosDef.rpow_neg_half_mul_rpow_half_transpose_mul_self_eq_smul_one_iff`,
  `Matrix.PosDef.exists_pos_transpose_mul_self_whitening_eq_smul_one_iff`,
  `Matrix.PosDef.rpow_neg_half_mul_rpow_half_eq_smul_orthogonal_iff`,
  `Matrix.PosDef.exists_pos_smul_orthogonal_whitening_iff`,
  `Matrix.IsHermitian.exists_orthogonal_congr_eq_iff_charpoly_eq`,
  `Matrix.IsHermitian.exists_orthogonal_congr_smul_eq_iff_charpoly_eq`,
  `Matrix.IsHermitian.charpoly_smul_eq_charpoly_iff_eigenvalues₀`,
  `Matrix.IsHermitian.charpoly_smul_eq_charpoly_iff_exists_equiv_eigenvalues`,
  `Matrix.PosDef.exists_pos_smul_orthogonal_congr_eq_iff_charpoly`,
  `Matrix.PosDef.exists_pos_smul_charpoly_eq_iff_eigenvalues₀`,
  `Matrix.PosDef.exists_nz_smul_orthogonal_congr_eq_iff_charpoly`,
  `Matrix.PosDef.exists_nz_smul_orthogonal_congr_eq_iff_eigenvalues₀`,
  `Matrix.PosDef.exists_nz_smul_orthogonal_congr_eq_iff_exists_equiv_eigenvalues`,
  `Matrix.PosDef.det_rpow_inv_card_smul_eq`,
  `Matrix.PosDef.exists_pos_smul_det_eq`.
- **Biedrzycki's Common-Diagonal Congruence Theorem**:
  `Matrix.exists_isUnit_congr_one_and_diagonal_eq_one`,
  `Matrix.PosDef.exists_congr_diag_eq`,
  `Matrix.PosDef.exists_congr_diag_eq_same`,
  `Matrix.PosDef.exists_congr_diag_proportional`.
- **Nontrivial `Fin 2` witnesses**:
  `Matrix.whitening_not_orthogonal_fin_two_witness`,
  `Matrix.congr_diag_eq_fin_two_witness`,
  `Matrix.not_congr_diag_eq_fin_two_witness`.
-/

public section

noncomputable section

open scoped MatrixOrder

namespace Matrix

/-! ### 1. Private Real-Power and Spectral Helpers -/

section PrivateHelpers

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma isHermitian_rpow {P : Matrix n n ℝ} (hP : P.PosDef) (s : ℝ) :
    (P ^ s).IsHermitian := by
  open scoped Matrix.Norms.L2Operator in
  exact isHermitian_iff_isSelfAdjoint.mpr (hP.isStrictlyPositive.rpow P s).isSelfAdjoint

private lemma transpose_rpow {P : Matrix n n ℝ} (hP : P.PosDef) (s : ℝ) :
    (P ^ s)ᵀ = P ^ s := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact (isHermitian_rpow hP s).eq

private lemma posDef_rpow {P : Matrix n n ℝ} (hP : P.PosDef) (s : ℝ) :
    (P ^ s).PosDef := by
  open scoped Matrix.Norms.L2Operator in
  exact isStrictlyPositive_iff_posDef.mp (hP.isStrictlyPositive.rpow P s)

private lemma isUnit_rpow {P : Matrix n n ℝ} (hP : P.PosDef) (s : ℝ) :
    IsUnit (P ^ s) :=
  (posDef_rpow hP s).isUnit

private lemma rpow_half_mul_rpow_half {P : Matrix n n ℝ} (hP : P.PosDef) :
    P ^ (1 / 2 : ℝ) * P ^ (1 / 2 : ℝ) = P := by
  open scoped Matrix.Norms.L2Operator in
  rw [← CFC.rpow_add hP.isUnit]
  norm_num
  exact CFC.rpow_one P hP.posSemidef.nonneg

private lemma rpow_neg_half_mul_rpow_half {P : Matrix n n ℝ} (hP : P.PosDef) :
    P ^ (-(1 / 2 : ℝ)) * P ^ (1 / 2 : ℝ) = 1 := by
  open scoped Matrix.Norms.L2Operator in
  exact CFC.rpow_neg_mul_rpow (1 / 2 : ℝ) hP.isStrictlyPositive

private lemma rpow_half_mul_rpow_neg_half {P : Matrix n n ℝ} (hP : P.PosDef) :
    P ^ (1 / 2 : ℝ) * P ^ (-(1 / 2 : ℝ)) = 1 := by
  open scoped Matrix.Norms.L2Operator in
  exact CFC.rpow_mul_rpow_neg (1 / 2 : ℝ) hP.isStrictlyPositive

private lemma rpow_neg_half_sq_eq_inv {P : Matrix n n ℝ} (hP : P.PosDef) :
    P ^ (-(1 / 2 : ℝ)) * P ^ (-(1 / 2 : ℝ)) = P⁻¹ := by
  open scoped Matrix.Norms.L2Operator in
  rw [← CFC.rpow_add hP.isUnit, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num,
    ← hP.isUnit.unit_spec, CFC.rpow_neg_one_eq_inv hP.isUnit.unit, coe_units_inv]

private lemma rpow_neg_half_mul_self_mul_rpow_neg_half {P : Matrix n n ℝ} (hP : P.PosDef) :
    P ^ (-(1 / 2 : ℝ)) * P * P ^ (-(1 / 2 : ℝ)) = 1 := by
  calc
    P ^ (-(1 / 2 : ℝ)) * P * P ^ (-(1 / 2 : ℝ))
      = P ^ (-(1 / 2 : ℝ)) * (P ^ (1 / 2 : ℝ) * P ^ (1 / 2 : ℝ)) *
          P ^ (-(1 / 2 : ℝ)) := by rw [rpow_half_mul_rpow_half hP]
    _ = (P ^ (-(1 / 2 : ℝ)) * P ^ (1 / 2 : ℝ)) *
          (P ^ (1 / 2 : ℝ) * P ^ (-(1 / 2 : ℝ))) := by simp only [Matrix.mul_assoc]
    _ = 1 := by
          rw [rpow_neg_half_mul_rpow_half hP, rpow_half_mul_rpow_neg_half hP, Matrix.mul_one]

private lemma det_rpow_real {P : Matrix n n ℝ} (hP : P.PosDef) (s : ℝ) :
    (P ^ s).det = P.det ^ s := by
  simpa using hP.posSemidef.det_rpow s

private lemma isUnit_of_mem_orthogonalGroup {U : Matrix n n ℝ}
    (hU : U ∈ orthogonalGroup n ℝ) : IsUnit U := by
  have hmul : U * Uᵀ = 1 := (mem_orthogonalGroup_iff _ _).mp hU
  have hmul' : Uᵀ * U = 1 := (mem_orthogonalGroup_iff' _ _).mp hU
  exact ⟨⟨U, Uᵀ, hmul, hmul'⟩, rfl⟩

private lemma isHermitian_charpoly_smul_eq {A : Matrix n n ℝ} (hA : A.IsHermitian) (c : ℝ) :
    (c • A).charpoly = ∏ i : n, (Polynomial.X - Polynomial.C (c * hA.eigenvalues i)) := by
  have hdiag : c • A =
      Unitary.conjStarAlgAut ℝ _ hA.eigenvectorUnitary
        (diagonal fun i ↦ c * hA.eigenvalues i) := by
    have hspec := congrArg (c • ·) hA.spectral_theorem
    simpa only [← map_smul, ← diagonal_smul, RCLike.ofReal_real_eq_id, Function.id_comp,
      Pi.smul_def, smul_eq_mul] using hspec
  conv_lhs => rw [hdiag, Unitary.conjStarAlgAut_apply, charpoly_mul_comm, ← Matrix.mul_assoc]
  simp [charpoly_diagonal]

private lemma smul_rpow_posDef {A : Matrix n n ℝ} (hA : A.PosDef) {c : ℝ} (hc : 0 < c) (t : ℝ) :
    (c • A) ^ t = c ^ t • A ^ t := by
  let U : Matrix n n ℝ := (hA.isHermitian.eigenvectorUnitary : Matrix n n ℝ)
  have hU : U ∈ orthogonalGroup n ℝ := by
    rw [mem_orthogonalGroup_iff]
    simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary
  have hUt : Uᵀ * U = 1 := (mem_orthogonalGroup_iff' _ _).mp hU
  have hspec : A = U * diagonal hA.isHermitian.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.spectral_theorem
  have hdiag_cfc : ∀ (d : n → ℝ) (hd : ∀ i, 0 ≤ d i),
      (diagonal d) ^ t = diagonal (fun i ↦ d i ^ t) := fun d hd ↦ by
    have hD : (diagonal d).PosSemidef := PosSemidef.diagonal hd
    have hD_herm : (diagonal d).IsHermitian := hD.isHermitian
    open scoped Matrix.Norms.L2Operator in
    rw [CFC.rpow_eq_cfc_real hD.nonneg]
    apply Matrix.toEuclideanLin.injective
    refine (EuclideanSpace.basisFun n ℝ).toBasis.ext fun j ↦ ?_
    have hbasis : ∀ (f : n → ℝ) (k : n),
        (diagonal f).toEuclideanLin ((EuclideanSpace.basisFun n ℝ).toBasis k) =
          f k • (EuclideanSpace.basisFun n ℝ).toBasis k := fun f k ↦ by
      apply WithLp.ofLp_injective 2
      ext i
      rw [toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_diagonal,
        OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, WithLp.ofLp_smul,
        Pi.smul_apply, PiLp.ofLp_single, Pi.single_apply, smul_eq_mul]
      by_cases hik : i = k <;> simp [hik]
    have hact := IsHermitian.toEuclideanLin_cfc_apply_of_apply_eq_smul hD_herm
      (fun x : ℝ ↦ x ^ t) (hbasis d j)
    simpa only [RCLike.ofReal_real_eq_id] using hact.trans (hbasis (fun i ↦ d i ^ t) j).symm
  have hconj_rpow : ∀ (B : Matrix n n ℝ), B.PosSemidef →
      (U * B * Uᵀ) ^ t = U * B ^ t * Uᵀ := fun B hB ↦ by
    have hconj : (U * B * Uᵀ).PosSemidef := by
      simpa only [← conjTranspose_eq_transpose_of_trivial] using
        hB.mul_mul_conjTranspose_same U
    have hconj_herm : (U * B * Uᵀ).IsHermitian := hconj.isHermitian
    have hB_herm : B.IsHermitian := hB.isHermitian
    have hint : (U * B * Uᵀ) * U = U * B := by
      simp only [Matrix.mul_assoc, hUt, Matrix.mul_one]
    have hcfc := IsHermitian.cfc_mul_eq_mul_cfc hconj_herm hB_herm hint (fun x : ℝ ↦ x ^ t)
    open scoped Matrix.Norms.L2Operator in
    rw [← CFC.rpow_eq_cfc_real hconj.nonneg, ← CFC.rpow_eq_cfc_real hB.nonneg] at hcfc
    calc
      (U * B * Uᵀ) ^ t = (U * B * Uᵀ) ^ t * (U * Uᵀ) := by
            rw [(mem_orthogonalGroup_iff _ _).mp hU, Matrix.mul_one]
      _ = ((U * B * Uᵀ) ^ t * U) * Uᵀ := by rw [← Matrix.mul_assoc]
      _ = U * B ^ t * Uᵀ := by rw [hcfc]
  have hcA_eq : c • A = U * diagonal (fun i ↦ c * hA.isHermitian.eigenvalues i) * Uᵀ := by
    calc
      c • A = c • (U * diagonal hA.isHermitian.eigenvalues * Uᵀ) := by rw [← hspec]
      _ = c • (U * diagonal hA.isHermitian.eigenvalues) * Uᵀ := (Matrix.smul_mul _ _ _).symm
      _ = U * (c • diagonal hA.isHermitian.eigenvalues) * Uᵀ := by rw [Matrix.mul_smul]
      _ = U * diagonal (fun i ↦ c * hA.isHermitian.eigenvalues i) * Uᵀ := by
            rw [← diagonal_smul]; rfl
  have hD_psd : (diagonal hA.isHermitian.eigenvalues).PosSemidef :=
    PosSemidef.diagonal fun i ↦ (hA.eigenvalues_pos i).le
  have hcD_psd : (diagonal fun i ↦ c * hA.isHermitian.eigenvalues i).PosSemidef :=
    PosSemidef.diagonal fun i ↦ mul_nonneg hc.le (hA.eigenvalues_pos i).le
  have hrhs_eq :
      c ^ t • (U * diagonal (fun i ↦ hA.isHermitian.eigenvalues i ^ t) * Uᵀ) =
        U * diagonal (fun i ↦ (c * hA.isHermitian.eigenvalues i) ^ t) * Uᵀ := by
    calc
      c ^ t • (U * diagonal (fun i ↦ hA.isHermitian.eigenvalues i ^ t) * Uᵀ)
        = c ^ t • (U * diagonal (fun i ↦ hA.isHermitian.eigenvalues i ^ t)) * Uᵀ :=
            (Matrix.smul_mul _ _ _).symm
      _ = U * (c ^ t • diagonal (fun i ↦ hA.isHermitian.eigenvalues i ^ t)) * Uᵀ := by
            rw [Matrix.mul_smul]
      _ = U * diagonal (fun i ↦ c ^ t * hA.isHermitian.eigenvalues i ^ t) * Uᵀ := by
            rw [← diagonal_smul]; rfl
      _ = U * diagonal (fun i ↦ (c * hA.isHermitian.eigenvalues i) ^ t) * Uᵀ := by
            have hdiag_pow_eq :
                diagonal (fun i ↦ c ^ t * hA.isHermitian.eigenvalues i ^ t) =
                  diagonal (fun i ↦ (c * hA.isHermitian.eigenvalues i) ^ t) := by
              congr 1; ext i
              exact (Real.mul_rpow hc.le (hA.eigenvalues_pos i).le).symm
            rw [hdiag_pow_eq]
  have hA_pow : A ^ t = U * diagonal (fun i ↦ hA.isHermitian.eigenvalues i ^ t) * Uᵀ := by
    conv_lhs => rw [hspec]
    rw [hconj_rpow _ hD_psd, hdiag_cfc _ fun i ↦ (hA.eigenvalues_pos i).le]
  rw [hcA_eq, hconj_rpow _ hcD_psd,
    hdiag_cfc _ fun i ↦ mul_nonneg hc.le (hA.eigenvalues_pos i).le, hA_pow, hrhs_eq]

end PrivateHelpers

/-! ### 2. Canonical Whitening Congruence -/

section Whitening

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The canonical whitening transition matrix `Q^(-1/2) * P^(1/2)` between two positive-definite
real matrices `P` and `Q` is invertible. -/
theorem PosDef.isUnit_rpow_neg_half_mul_rpow_half {P Q : Matrix n n ℝ}
    (hP : P.PosDef) (hQ : Q.PosDef) :
    IsUnit (Q ^ (-(1 / 2 : ℝ)) * P ^ (1 / 2 : ℝ)) :=
  (isUnit_rpow hQ (-(1 / 2 : ℝ))).mul (isUnit_rpow hP (1 / 2 : ℝ))

/-- The canonical whitening matrix `V = Q^(-1/2) * P^(1/2)` transforms `Q` to `P` by congruence:
`Vᵀ * Q * V = P`. -/
theorem PosDef.rpow_neg_half_mul_rpow_half_congr {P Q : Matrix n n ℝ}
    (hP : P.PosDef) (hQ : Q.PosDef) :
    (Q ^ (-(1 / 2 : ℝ)) * P ^ (1 / 2 : ℝ))ᵀ * Q *
      (Q ^ (-(1 / 2 : ℝ)) * P ^ (1 / 2 : ℝ)) = P := by
  rw [transpose_mul, transpose_rpow hP (1 / 2 : ℝ), transpose_rpow hQ (-(1 / 2 : ℝ))]
  calc
    (P ^ (1 / 2 : ℝ) * Q ^ (-(1 / 2 : ℝ))) * Q * (Q ^ (-(1 / 2 : ℝ)) * P ^ (1 / 2 : ℝ))
      = P ^ (1 / 2 : ℝ) * (Q ^ (-(1 / 2 : ℝ)) * Q * Q ^ (-(1 / 2 : ℝ))) *
          P ^ (1 / 2 : ℝ) := by simp only [Matrix.mul_assoc]
    _ = P ^ (1 / 2 : ℝ) * 1 * P ^ (1 / 2 : ℝ) := by
          rw [rpow_neg_half_mul_self_mul_rpow_neg_half hQ]
    _ = P := by
          rw [Matrix.mul_one, rpow_half_mul_rpow_half hP]

/-- Any two positive-definite real `n × n` matrices are congruent over `ℝ`. -/
theorem PosDef.exists_congr_eq {P Q : Matrix n n ℝ} (hP : P.PosDef) (hQ : Q.PosDef) :
    ∃ V : Matrix n n ℝ, IsUnit V ∧ Vᵀ * Q * V = P :=
  ⟨Q ^ (-(1 / 2 : ℝ)) * P ^ (1 / 2 : ℝ),
    hP.isUnit_rpow_neg_half_mul_rpow_half hQ,
    hP.rpow_neg_half_mul_rpow_half_congr hQ⟩

/-- Gram matrix of the canonical whitening matrix `V = Q^(-1/2) * P^(1/2)`:
`Vᵀ * V = P^(1/2) * Q⁻¹ * P^(1/2)`. -/
theorem PosDef.rpow_neg_half_mul_rpow_half_transpose_mul_self {P Q : Matrix n n ℝ}
    (hP : P.PosDef) (hQ : Q.PosDef) :
    (Q ^ (-(1 / 2 : ℝ)) * P ^ (1 / 2 : ℝ))ᵀ *
        (Q ^ (-(1 / 2 : ℝ)) * P ^ (1 / 2 : ℝ)) =
      P ^ (1 / 2 : ℝ) * Q⁻¹ * P ^ (1 / 2 : ℝ) := by
  rw [transpose_mul, transpose_rpow hP (1 / 2 : ℝ), transpose_rpow hQ (-(1 / 2 : ℝ))]
  calc
    (P ^ (1 / 2 : ℝ) * Q ^ (-(1 / 2 : ℝ))) * (Q ^ (-(1 / 2 : ℝ)) * P ^ (1 / 2 : ℝ))
      = P ^ (1 / 2 : ℝ) * (Q ^ (-(1 / 2 : ℝ)) * Q ^ (-(1 / 2 : ℝ))) * P ^ (1 / 2 : ℝ) := by
          simp only [Matrix.mul_assoc]
    _ = P ^ (1 / 2 : ℝ) * Q⁻¹ * P ^ (1 / 2 : ℝ) := by
          rw [rpow_neg_half_sq_eq_inv hQ]

/-- Determinant of the canonical whitening matrix `Q^(-1/2) * P^(1/2)`. -/
theorem PosDef.det_rpow_neg_half_mul_rpow_half {P Q : Matrix n n ℝ}
    (hP : P.PosDef) (hQ : Q.PosDef) :
    (Q ^ (-(1 / 2 : ℝ)) * P ^ (1 / 2 : ℝ)).det =
      Q.det ^ (-(1 / 2 : ℝ)) * P.det ^ (1 / 2 : ℝ) := by
  rw [det_mul, det_rpow_real hQ, det_rpow_real hP]

/-- When `P.det = Q.det`, the canonical whitening matrix `Q^(-1/2) * P^(1/2)` has determinant
`1`. -/
theorem PosDef.det_rpow_neg_half_mul_rpow_half_of_det_eq {P Q : Matrix n n ℝ}
    (hP : P.PosDef) (hQ : Q.PosDef) (hdet : P.det = Q.det) :
    (Q ^ (-(1 / 2 : ℝ)) * P ^ (1 / 2 : ℝ)).det = 1 := by
  rw [hP.det_rpow_neg_half_mul_rpow_half hQ, hdet, ← Real.rpow_add hQ.det_pos]
  norm_num

end Whitening

/-! ### 3. Characterizations of Orthogonal-Plus-Scaling Congruences -/

section OrthogonalScaling

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A real matrix `V` satisfies `Vᵀ * V = c • 1` for a scalar `c > 0` if and only if
`V = k • U` for a nonzero scalar `k` (with `c = k ^ 2`) and an orthogonal matrix
`U ∈ orthogonalGroup n ℝ`. -/
theorem transpose_mul_self_eq_smul_one_iff_exists_orthogonal (V : Matrix n n ℝ) :
    (∃ c : ℝ, 0 < c ∧ Vᵀ * V = c • (1 : Matrix n n ℝ)) ↔
      ∃ k : ℝ, k ≠ 0 ∧ ∃ U ∈ orthogonalGroup n ℝ, V = k • U := by
  constructor
  · rintro ⟨c, hc, hVV⟩
    have hsqrt_ne : √c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
    refine ⟨√c, hsqrt_ne, (√c)⁻¹ • V, ?_, ?_⟩
    · rw [mem_orthogonalGroup_iff', transpose_smul, smul_mul_smul_comm, hVV, smul_smul]
      have hsq : (√c)⁻¹ * (√c)⁻¹ * c = 1 := by
        calc
          (√c)⁻¹ * (√c)⁻¹ * c = (√c * √c)⁻¹ * c := by rw [mul_inv]
          _ = c⁻¹ * c := by rw [Real.mul_self_sqrt hc.le]
          _ = 1 := inv_mul_cancel₀ hc.ne'
      rw [hsq, one_smul]
    · rw [smul_smul, mul_inv_cancel₀ hsqrt_ne, one_smul]
  · rintro ⟨k, hk, U, hU, rfl⟩
    refine ⟨k ^ 2, sq_pos_of_ne_zero hk, ?_⟩
    rw [transpose_smul, smul_mul_smul_comm, (mem_orthogonalGroup_iff' _ _).mp hU, sq]

private lemma rpow_neg_half_mul_rpow_half_transpose_mul_self_eq_iff {P Q : Matrix n n ℝ}
    (hP : P.PosDef) (hQ : Q.PosDef) {c : ℝ} (hc : 0 < c) :
    (Q ^ (-(1 / 2 : ℝ)) * P ^ (1 / 2 : ℝ))ᵀ * (Q ^ (-(1 / 2 : ℝ)) * P ^ (1 / 2 : ℝ)) =
        c • (1 : Matrix n n ℝ) ↔
      P = c • Q := by
  rw [hP.rpow_neg_half_mul_rpow_half_transpose_mul_self hQ]
  have hQ_det : IsUnit Q.det := (isUnit_iff_isUnit_det _).mp hQ.isUnit
  have hP_det : IsUnit P.det := (isUnit_iff_isUnit_det _).mp hP.isUnit
  constructor
  · intro hgram
    have hinv_eq : Q⁻¹ = c • P⁻¹ := by
      calc
        Q⁻¹ = (P ^ (-(1 / 2 : ℝ)) * P ^ (1 / 2 : ℝ)) * Q⁻¹ *
            (P ^ (1 / 2 : ℝ) * P ^ (-(1 / 2 : ℝ))) := by
              rw [rpow_neg_half_mul_rpow_half hP, rpow_half_mul_rpow_neg_half hP,
                Matrix.one_mul, Matrix.mul_one]
        _ = P ^ (-(1 / 2 : ℝ)) * (P ^ (1 / 2 : ℝ) * Q⁻¹ * P ^ (1 / 2 : ℝ)) *
            P ^ (-(1 / 2 : ℝ)) := by simp only [Matrix.mul_assoc]
        _ = P ^ (-(1 / 2 : ℝ)) * (c • (1 : Matrix n n ℝ)) * P ^ (-(1 / 2 : ℝ)) := by
              rw [hgram]
        _ = c • (P ^ (-(1 / 2 : ℝ)) * P ^ (-(1 / 2 : ℝ))) := by
              rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
        _ = c • P⁻¹ := by rw [rpow_neg_half_sq_eq_inv hP]
    have hP_inv_eq : P * (c⁻¹ • Q⁻¹) = 1 := by
      have hcP : P * (c • P⁻¹) = c • (1 : Matrix n n ℝ) := by
        rw [Matrix.mul_smul, mul_nonsing_inv P hP_det]
      calc
        P * (c⁻¹ • Q⁻¹) = c⁻¹ • (P * (c • P⁻¹)) := by rw [hinv_eq, Matrix.mul_smul]
        _ = c⁻¹ • (c • (1 : Matrix n n ℝ)) := by rw [hcP]
        _ = 1 := by rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    calc
      P = P * (1 : Matrix n n ℝ) := (Matrix.mul_one P).symm
      _ = P * ((c⁻¹ • Q⁻¹) * (c • Q)) := by
            rw [smul_mul_smul_comm, inv_mul_cancel₀ hc.ne', one_smul, nonsing_inv_mul Q hQ_det]
      _ = (P * (c⁻¹ • Q⁻¹)) * (c • Q) := (Matrix.mul_assoc P (c⁻¹ • Q⁻¹) (c • Q)).symm
      _ = c • Q := by rw [hP_inv_eq, Matrix.one_mul]
  · rintro rfl
    calc
      (c • Q) ^ (1 / 2 : ℝ) * Q⁻¹ * (c • Q) ^ (1 / 2 : ℝ)
        = (c ^ (1 / 2 : ℝ) • Q ^ (1 / 2 : ℝ)) * Q⁻¹ *
            (c ^ (1 / 2 : ℝ) • Q ^ (1 / 2 : ℝ)) := by
            rw [smul_rpow_posDef hQ hc (1 / 2 : ℝ)]
      _ = (c ^ (1 / 2 : ℝ) * c ^ (1 / 2 : ℝ)) • (Q ^ (1 / 2 : ℝ) * Q⁻¹ * Q ^ (1 / 2 : ℝ)) := by
            rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      _ = c • (Q ^ (1 / 2 : ℝ) * (Q ^ (-(1 / 2 : ℝ)) * Q ^ (-(1 / 2 : ℝ))) *
            Q ^ (1 / 2 : ℝ)) := by
            rw [← Real.rpow_add hc]; norm_num; rw [rpow_neg_half_sq_eq_inv hQ]
      _ = c • ((Q ^ (1 / 2 : ℝ) * Q ^ (-(1 / 2 : ℝ))) *
            (Q ^ (-(1 / 2 : ℝ)) * Q ^ (1 / 2 : ℝ))) := by simp only [Matrix.mul_assoc]
      _ = c • 1 := by
            rw [rpow_half_mul_rpow_neg_half hQ, rpow_neg_half_mul_rpow_half hQ, Matrix.mul_one]

/-- For a given positive scalar `c > 0`, the canonical whitening matrix `V = Q^(-1/2) * P^(1/2)`
satisfies `Vᵀ * V = c • 1` if and only if `P = c • Q`. -/
theorem PosDef.rpow_neg_half_mul_rpow_half_transpose_mul_self_eq_smul_one_iff
    {P Q : Matrix n n ℝ} (hP : P.PosDef) (hQ : Q.PosDef) {c : ℝ} (hc : 0 < c) :
    (Q ^ (-(1 / 2 : ℝ)) * P ^ (1 / 2 : ℝ))ᵀ * (Q ^ (-(1 / 2 : ℝ)) * P ^ (1 / 2 : ℝ)) =
        c • (1 : Matrix n n ℝ) ↔
      P = c • Q :=
  rpow_neg_half_mul_rpow_half_transpose_mul_self_eq_iff hP hQ hc

/-- The canonical whitening matrix `V = Q^(-1/2) * P^(1/2)` satisfies `Vᵀ * V = c • 1` for some
`c > 0` if and only if `Q = c' • P` for some `c' > 0` (equivalently `P = c • Q`). -/
theorem PosDef.exists_pos_transpose_mul_self_whitening_eq_smul_one_iff
    {P Q : Matrix n n ℝ} (hP : P.PosDef) (hQ : Q.PosDef) :
    (∃ c : ℝ, 0 < c ∧
        (Q ^ (-(1 / 2 : ℝ)) * P ^ (1 / 2 : ℝ))ᵀ * (Q ^ (-(1 / 2 : ℝ)) * P ^ (1 / 2 : ℝ)) =
          c • (1 : Matrix n n ℝ)) ↔
      ∃ c : ℝ, 0 < c ∧ Q = c • P := by
  constructor
  · rintro ⟨c, hc, hgram⟩
    have hPQ : P = c • Q :=
      (hP.rpow_neg_half_mul_rpow_half_transpose_mul_self_eq_smul_one_iff hQ hc).mp hgram
    refine ⟨c⁻¹, inv_pos.mpr hc, ?_⟩
    rw [hPQ, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  · rintro ⟨c, hc, rfl⟩
    refine ⟨c⁻¹, inv_pos.mpr hc, ?_⟩
    rw [hP.rpow_neg_half_mul_rpow_half_transpose_mul_self_eq_smul_one_iff (hP.smul hc)
      (inv_pos.mpr hc)]
    rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]

/-- For a nonzero scalar `k`, the canonical whitening matrix `V = Q^(-1/2) * P^(1/2)` equals
`k • U` for some orthogonal `U ∈ orthogonalGroup n ℝ` if and only if `P = k ^ 2 • Q`. -/
theorem PosDef.rpow_neg_half_mul_rpow_half_eq_smul_orthogonal_iff
    {P Q : Matrix n n ℝ} (hP : P.PosDef) (hQ : Q.PosDef) {k : ℝ} (hk : k ≠ 0) :
    (∃ U ∈ orthogonalGroup n ℝ, Q ^ (-(1 / 2 : ℝ)) * P ^ (1 / 2 : ℝ) = k • U) ↔
      P = k ^ 2 • Q := by
  constructor
  · rintro ⟨U, hU, hV⟩
    rw [← hP.rpow_neg_half_mul_rpow_half_transpose_mul_self_eq_smul_one_iff hQ
        (sq_pos_of_ne_zero hk), hV, transpose_smul, smul_mul_smul_comm,
      (mem_orthogonalGroup_iff' _ _).mp hU, sq]
  · intro hPQ
    have hVV : (Q ^ (-(1 / 2 : ℝ)) * P ^ (1 / 2 : ℝ))ᵀ *
        (Q ^ (-(1 / 2 : ℝ)) * P ^ (1 / 2 : ℝ)) = k ^ 2 • (1 : Matrix n n ℝ) :=
      (hP.rpow_neg_half_mul_rpow_half_transpose_mul_self_eq_smul_one_iff hQ
        (sq_pos_of_ne_zero hk)).mpr hPQ
    refine ⟨k⁻¹ • (Q ^ (-(1 / 2 : ℝ)) * P ^ (1 / 2 : ℝ)), ?_, ?_⟩
    · rw [mem_orthogonalGroup_iff', transpose_smul, smul_mul_smul_comm, hVV, smul_smul]
      rw [show k⁻¹ * k⁻¹ * k ^ 2 = 1 by field_simp [hk], one_smul]
    · rw [smul_smul, mul_inv_cancel₀ hk, one_smul]

/-- The canonical whitening matrix `Q^(-1/2) * P^(1/2)` is a nonzero scalar multiple of an
orthogonal matrix if and only if `Q = c • P` for some `c > 0`. -/
theorem PosDef.exists_pos_smul_orthogonal_whitening_iff
    {P Q : Matrix n n ℝ} (hP : P.PosDef) (hQ : Q.PosDef) :
    (∃ k : ℝ, k ≠ 0 ∧ ∃ U ∈ orthogonalGroup n ℝ,
        Q ^ (-(1 / 2 : ℝ)) * P ^ (1 / 2 : ℝ) = k • U) ↔
      ∃ c : ℝ, 0 < c ∧ Q = c • P := by
  rw [← transpose_mul_self_eq_smul_one_iff_exists_orthogonal,
    hP.exists_pos_transpose_mul_self_whitening_eq_smul_one_iff hQ]

/-- Two real Hermitian matrices `A` and `B` are orthogonally congruent (`Uᵀ * B * U = A` for some
`U ∈ orthogonalGroup n ℝ`) if and only if they have the same characteristic polynomial. -/
theorem IsHermitian.exists_orthogonal_congr_eq_iff_charpoly_eq
    {A B : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (∃ U ∈ orthogonalGroup n ℝ, Uᵀ * B * U = A) ↔ B.charpoly = A.charpoly := by
  constructor
  · rintro ⟨U, hU, rfl⟩
    have hunit : IsUnit U := isUnit_of_mem_orthogonalGroup hU
    let u : (Matrix n n ℝ)ˣ := hunit.unit
    have hu_val : (u : Matrix n n ℝ) = U := hunit.unit_spec
    have hu_inv : (u : Matrix n n ℝ)⁻¹ = Uᵀ := by
      rw [hu_val]
      refine inv_eq_left_inv ?_
      exact (mem_orthogonalGroup_iff' _ _).mp hU
    have hconj : Uᵀ * B * U = (u : Matrix n n ℝ)⁻¹ * B * (u : Matrix n n ℝ) := by
      rw [hu_inv, hu_val]
    rw [hconj]
    exact (charpoly_units_conj' u B).symm
  · intro hchar
    have heig : hB.eigenvalues = hA.eigenvalues :=
      (hB.eigenvalues_eq_eigenvalues_iff hA).mpr hchar
    let U₁ : Matrix n n ℝ := (hA.eigenvectorUnitary : Matrix n n ℝ)
    let U₂ : Matrix n n ℝ := (hB.eigenvectorUnitary : Matrix n n ℝ)
    have hU₁ : U₁ ∈ orthogonalGroup n ℝ := by
      rw [mem_orthogonalGroup_iff]
      simpa [U₁, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
        Unitary.coe_mul_star_self hA.eigenvectorUnitary
    have hU₂ : U₂ ∈ orthogonalGroup n ℝ := by
      rw [mem_orthogonalGroup_iff]
      simpa [U₂, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
        Unitary.coe_mul_star_self hB.eigenvectorUnitary
    refine ⟨U₂ * U₁ᵀ, ?_, ?_⟩
    · rw [mem_orthogonalGroup_iff, transpose_mul, transpose_transpose]
      calc
        (U₂ * U₁ᵀ) * (U₁ * U₂ᵀ) = U₂ * (U₁ᵀ * U₁) * U₂ᵀ := by simp only [Matrix.mul_assoc]
        _ = U₂ * U₂ᵀ := by rw [(mem_orthogonalGroup_iff' _ _).mp hU₁, Matrix.mul_one]
        _ = 1 := (mem_orthogonalGroup_iff _ _).mp hU₂
    · have hspecA : A = U₁ * diagonal hA.eigenvalues * U₁ᵀ := by
        simpa [U₁, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
          conjTranspose_eq_transpose_of_trivial] using hA.spectral_theorem
      have hspecB : U₂ᵀ * B * U₂ = diagonal hB.eigenvalues := by
        simpa [U₂, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
          conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
          hB.conjStarAlgAut_star_eigenvectorUnitary
      rw [transpose_mul, transpose_transpose]
      calc
        (U₁ * U₂ᵀ) * B * (U₂ * U₁ᵀ) = U₁ * (U₂ᵀ * B * U₂) * U₁ᵀ := by
              simp only [Matrix.mul_assoc]
        _ = U₁ * diagonal hA.eigenvalues * U₁ᵀ := by rw [hspecB, heig]
        _ = A := hspecA.symm

/-- For real Hermitian matrices `A` and `B` and scalar `c : ℝ`, there exists an orthogonal matrix
`U ∈ orthogonalGroup n ℝ` with `Uᵀ * (c • B) * U = A` if and only if
`(c • B).charpoly = A.charpoly`. -/
theorem IsHermitian.exists_orthogonal_congr_smul_eq_iff_charpoly_eq
    {A B : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) (c : ℝ) :
    (∃ U ∈ orthogonalGroup n ℝ, Uᵀ * (c • B) * U = A) ↔ (c • B).charpoly = A.charpoly :=
  hA.exists_orthogonal_congr_eq_iff_charpoly_eq (hB.smul (IsSelfAdjoint.all c))

/-- For real Hermitian matrices `A` and `B` and nonnegative scalar `c ≥ 0`,
`(c • B).charpoly = A.charpoly` if and only if `hA.eigenvalues₀ i = c * hB.eigenvalues₀ i` for
every sorted index `i : Fin (Fintype.card n)`. -/
theorem IsHermitian.charpoly_smul_eq_charpoly_iff_eigenvalues₀
    {A B : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) {c : ℝ} (hc : 0 ≤ c) :
    (c • B).charpoly = A.charpoly ↔ ∀ i, hA.eigenvalues₀ i = c * hB.eigenvalues₀ i := by
  let heqv : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  have hsorted :
      ((c • B).charpoly.roots).sort (· ≥ ·) =
        List.ofFn (fun i ↦ c * hB.eigenvalues₀ i) := by
    have hsplit : (c • B).charpoly =
        ∏ i : n, (Polynomial.X - Polynomial.C (c * hB.eigenvalues i)) :=
      isHermitian_charpoly_smul_eq hB c
    have hne : ∀ a : n, Polynomial.X - Polynomial.C (c * hB.eigenvalues a) ≠ 0 :=
      fun a ↦ Polynomial.X_sub_C_ne_zero _
    have hroots : (c • B).charpoly.roots =
        Multiset.map (fun i ↦ c * hB.eigenvalues i) Finset.univ.val := by
      rw [hsplit, Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun a _ ↦ hne a)]
      simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
    have hfun : (fun i : n ↦ c * hB.eigenvalues i) =
        (fun i : Fin (Fintype.card n) ↦ c * hB.eigenvalues₀ i) ∘ heqv.symm := by
      ext i
      have hi : hB.eigenvalues (heqv (heqv.symm i)) = hB.eigenvalues₀ (heqv.symm i) :=
        hB.eigenvalues_apply_equivOfCardEq (heqv.symm i)
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at hi ⊢
      rw [hi]
    have huniv : Multiset.map heqv.symm (Finset.univ : Finset n).val =
        (Finset.univ : Finset (Fin (Fintype.card n))).val := by
      have hmap := congrArg Finset.val (Finset.map_univ_equiv heqv.symm)
      simpa only [Finset.map_val, Equiv.toEmbedding_apply] using hmap
    have hroots₀ : (c • B).charpoly.roots =
        Multiset.map (fun i ↦ c * hB.eigenvalues₀ i) Finset.univ.val := by
      rw [hroots, hfun, ← Multiset.map_map, huniv]
    rw [hroots₀, Fin.univ_val_map, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact (hB.eigenvalues₀_antitone.const_mul hc).sortedGE_ofFn
  constructor
  · intro hchar
    have hlist : List.ofFn hA.eigenvalues₀ = List.ofFn (fun i ↦ c * hB.eigenvalues₀ i) := by
      have hsA : (A.charpoly.roots).sort (· ≥ ·) = List.ofFn hA.eigenvalues₀ := by
        simpa using hA.sort_roots_charpoly_eq_eigenvalues₀
      rw [← hsA, ← hchar, hsorted]
    intro i
    exact congrFun (List.ofFn_inj.mp hlist) i
  · intro hmul
    have hdiag_B : (c • B).charpoly =
        ∏ i : Fin (Fintype.card n), (Polynomial.X - Polynomial.C (c * hB.eigenvalues₀ i)) := by
      rw [isHermitian_charpoly_smul_eq hB c]
      refine (Fintype.prod_equiv heqv _ _ fun i ↦ ?_).symm
      dsimp only [heqv]
      rw [hB.eigenvalues_apply_equivOfCardEq]
    have hdiag_A : A.charpoly =
        ∏ i : Fin (Fintype.card n), (Polynomial.X - Polynomial.C (hA.eigenvalues₀ i)) := by
      rw [hA.charpoly_eq]
      refine (Fintype.prod_equiv heqv _ _ fun i ↦ ?_).symm
      dsimp only [heqv]
      simp [hA.eigenvalues_apply_equivOfCardEq]
    rw [hdiag_B, hdiag_A]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [hmul i]

/-- For real Hermitian matrices `A` and `B` and nonnegative scalar `c ≥ 0`,
`(c • B).charpoly = A.charpoly` if and only if there exists a permutation `e : n ≃ n` matching
`hA.eigenvalues i = c * hB.eigenvalues (e i)` for all `i : n`. -/
theorem IsHermitian.charpoly_smul_eq_charpoly_iff_exists_equiv_eigenvalues
    {A B : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) {c : ℝ} (hc : 0 ≤ c) :
    (c • B).charpoly = A.charpoly ↔
      ∃ e : n ≃ n, ∀ i, hA.eigenvalues i = c * hB.eigenvalues (e i) := by
  let heqv : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  have hA_perm : ∀ i, hA.eigenvalues i = hA.eigenvalues₀ (heqv.symm i) := fun i ↦ by
    have h := hA.eigenvalues_apply_equivOfCardEq (heqv.symm i)
    dsimp only [heqv] at h ⊢
    simpa only [Equiv.apply_symm_apply] using h
  have hB_perm : ∀ i, hB.eigenvalues i = hB.eigenvalues₀ (heqv.symm i) := fun i ↦ by
    have h := hB.eigenvalues_apply_equivOfCardEq (heqv.symm i)
    dsimp only [heqv] at h ⊢
    simpa only [Equiv.apply_symm_apply] using h
  rw [hA.charpoly_smul_eq_charpoly_iff_eigenvalues₀ hB hc]
  constructor
  · intro heig
    refine ⟨Equiv.refl n, fun i ↦ ?_⟩
    rw [hA_perm i, Equiv.refl_apply, hB_perm i]
    exact heig (heqv.symm i)
  · rintro ⟨e, he⟩
    have hdiag_B : (c • B).charpoly =
        ∏ i : n, (Polynomial.X - Polynomial.C (c * hB.eigenvalues (e i))) := by
      rw [isHermitian_charpoly_smul_eq hB c]
      exact (Fintype.prod_equiv e _ _ fun _ ↦ rfl).symm
    have hchar : (c • B).charpoly = A.charpoly := by
      rw [hdiag_B, hA.charpoly_eq]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [he i]
    exact (hA.charpoly_smul_eq_charpoly_iff_eigenvalues₀ hB hc).mp hchar

/-- Positive-definite matrices `P` and `Q` admit a positive-scalar orthogonal congruence
`c • (Uᵀ * Q * U) = P` (`0 < c`, `U ∈ orthogonalGroup n ℝ`) if and only if `(c • Q).charpoly =
P.charpoly` for some `c > 0`. -/
theorem PosDef.exists_pos_smul_orthogonal_congr_eq_iff_charpoly
    {P Q : Matrix n n ℝ} (hP : P.PosDef) (hQ : Q.PosDef) :
    (∃ c : ℝ, 0 < c ∧ ∃ U ∈ orthogonalGroup n ℝ, c • (Uᵀ * Q * U) = P) ↔
      ∃ c : ℝ, 0 < c ∧ (c • Q).charpoly = P.charpoly := by
  constructor
  · rintro ⟨c, hc, U, hU, hPU⟩
    refine ⟨c, hc, (hP.isHermitian.exists_orthogonal_congr_smul_eq_iff_charpoly_eq
      hQ.isHermitian c).mp ⟨U, hU, ?_⟩⟩
    simpa only [Matrix.mul_smul, Matrix.smul_mul] using hPU
  · rintro ⟨c, hc, hchar⟩
    obtain ⟨U, hU, hPU⟩ := (hP.isHermitian.exists_orthogonal_congr_smul_eq_iff_charpoly_eq
      hQ.isHermitian c).mpr hchar
    exact ⟨c, hc, U, hU, by simpa only [Matrix.mul_smul, Matrix.smul_mul] using hPU⟩

/-- For positive-definite real matrices `P` and `Q`, there exists `c > 0` with
`(c • Q).charpoly = P.charpoly` if and only if `P` and `c • Q` have identical sorted
eigenvalues. -/
theorem PosDef.exists_pos_smul_charpoly_eq_iff_eigenvalues₀
    {P Q : Matrix n n ℝ} (hP : P.PosDef) (hQ : Q.PosDef) :
    (∃ c : ℝ, 0 < c ∧ (c • Q).charpoly = P.charpoly) ↔
      ∃ c : ℝ, 0 < c ∧ ∀ i, hP.isHermitian.eigenvalues₀ i = c * hQ.isHermitian.eigenvalues₀ i :=
  exists_congr fun _ ↦
    and_congr_right fun hc ↦ hP.isHermitian.charpoly_smul_eq_charpoly_iff_eigenvalues₀
      hQ.isHermitian hc.le

/-- Positive-definite matrices `P` and `Q` are congruent via a nonzero scalar multiple `k • U` of
an orthogonal matrix (`(k • U)ᵀ * Q * (k • U) = P`, `k ≠ 0`, `U ∈ orthogonalGroup n ℝ`) if and
only if `(c • Q).charpoly = P.charpoly` for some `c > 0` (with `c = k ^ 2`). -/
theorem PosDef.exists_nz_smul_orthogonal_congr_eq_iff_charpoly
    {P Q : Matrix n n ℝ} (hP : P.PosDef) (hQ : Q.PosDef) :
    (∃ k : ℝ, k ≠ 0 ∧ ∃ U ∈ orthogonalGroup n ℝ, (k • U)ᵀ * Q * (k • U) = P) ↔
      ∃ c : ℝ, 0 < c ∧ (c • Q).charpoly = P.charpoly := by
  rw [← hP.exists_pos_smul_orthogonal_congr_eq_iff_charpoly hQ]
  constructor
  · rintro ⟨k, hk, U, hU, hPU⟩
    refine ⟨k ^ 2, sq_pos_of_ne_zero hk, U, hU, ?_⟩
    simpa only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq] using hPU
  · rintro ⟨c, hc, U, hU, hPU⟩
    refine ⟨√c, (Real.sqrt_pos.mpr hc).ne', U, hU, ?_⟩
    simpa only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Real.mul_self_sqrt hc.le] using hPU

/-- Positive-definite matrices `P` and `Q` are congruent via a nonzero scalar multiple `k • U` of
an orthogonal matrix if and only if there exists `c > 0` such that
`hP.isHermitian.eigenvalues₀ i = c * hQ.isHermitian.eigenvalues₀ i` for all sorted indices `i`. -/
theorem PosDef.exists_nz_smul_orthogonal_congr_eq_iff_eigenvalues₀
    {P Q : Matrix n n ℝ} (hP : P.PosDef) (hQ : Q.PosDef) :
    (∃ k : ℝ, k ≠ 0 ∧ ∃ U ∈ orthogonalGroup n ℝ, (k • U)ᵀ * Q * (k • U) = P) ↔
      ∃ c : ℝ, 0 < c ∧
        ∀ i, hP.isHermitian.eigenvalues₀ i = c * hQ.isHermitian.eigenvalues₀ i :=
  (hP.exists_nz_smul_orthogonal_congr_eq_iff_charpoly hQ).trans
    (hP.exists_pos_smul_charpoly_eq_iff_eigenvalues₀ hQ)

/-- Positive-definite matrices `P` and `Q` are congruent via a nonzero scalar multiple `k • U` of
an orthogonal matrix if and only if there exist `c > 0` and a permutation `e : n ≃ n` matching
`hP.isHermitian.eigenvalues i = c * hQ.isHermitian.eigenvalues (e i)`. -/
theorem PosDef.exists_nz_smul_orthogonal_congr_eq_iff_exists_equiv_eigenvalues
    {P Q : Matrix n n ℝ} (hP : P.PosDef) (hQ : Q.PosDef) :
    (∃ k : ℝ, k ≠ 0 ∧ ∃ U ∈ orthogonalGroup n ℝ, (k • U)ᵀ * Q * (k • U) = P) ↔
      ∃ c : ℝ, 0 < c ∧
        ∃ e : n ≃ n, ∀ i, hP.isHermitian.eigenvalues i = c * hQ.isHermitian.eigenvalues (e i) :=
  (hP.exists_nz_smul_orthogonal_congr_eq_iff_charpoly hQ).trans
    (exists_congr fun _ ↦
      and_congr_right fun hc ↦
        hP.isHermitian.charpoly_smul_eq_charpoly_iff_exists_equiv_eigenvalues
          hQ.isHermitian hc.le)

/-- For nonempty finite index type `n`, rescaling a positive-definite matrix `Q` by
`c = (P.det / Q.det) ^ ((Fintype.card n : ℝ)⁻¹)` yields `(c • Q).det = P.det`. -/
theorem PosDef.det_rpow_inv_card_smul_eq [Nonempty n] {P Q : Matrix n n ℝ}
    (hP : P.PosDef) (hQ : Q.PosDef) :
    (((P.det / Q.det) ^ ((Fintype.card n : ℝ)⁻¹)) • Q).det = P.det := by
  have hcard : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hratio : 0 < P.det / Q.det := div_pos hP.det_pos hQ.det_pos
  rw [det_smul, ← Real.rpow_natCast, ← Real.rpow_mul hratio.le, inv_mul_cancel₀ hcard,
    Real.rpow_one, div_mul_cancel₀ _ hQ.det_pos.ne']

/-- For nonempty finite index type `n` and any positive-definite real matrices `P` and `Q`, there
exists a positive scalar `c > 0` such that `(c • Q).det = P.det`. -/
theorem PosDef.exists_pos_smul_det_eq [Nonempty n] {P Q : Matrix n n ℝ}
    (hP : P.PosDef) (hQ : Q.PosDef) :
    ∃ c : ℝ, 0 < c ∧ (c • Q).det = P.det :=
  ⟨(P.det / Q.det) ^ ((Fintype.card n : ℝ)⁻¹),
    Real.rpow_pos_of_pos (div_pos hP.det_pos hQ.det_pos) _,
    hP.det_rpow_inv_card_smul_eq hQ⟩

end OrthogonalScaling

/-! ### 4. Biedrzycki's Common-Diagonal Congruence Theorem -/

section Biedrzycki

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
private lemma exists_gt_one_and_lt_one_of_prod_eq_one {d : n → ℝ}
    (hd_pos : ∀ i, 0 < d i) (hd_prod : ∏ i : n, d i = 1) (hnot : ¬ ∀ i, d i = 1) :
    ∃ a b : n, 1 < d a ∧ d b < 1 ∧ a ≠ b := by
  classical
  have hlt : ∃ b : n, d b < 1 := by
    by_contra h
    push Not at h
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : n, d i₀ ≠ 1 := by
      by_contra h'
      push Not at h'
      exact hnot h'
    have hgt : 1 < d i₀ := lt_of_le_of_ne (h i₀) hi₀.symm
    have herase : 1 ≤ ∏ j ∈ Finset.univ.erase i₀, d j := by
      refine Finset.prod_induction _ (fun x ↦ 1 ≤ x) ?_ (le_refl 1) (fun j _ ↦ h j)
      intro x y hx hy
      exact one_le_mul_of_one_le_of_one_le hx hy
    have hprod_gt : 1 < ∏ i : n, d i := by
      rw [← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ i₀)]
      exact one_lt_mul_of_lt_of_le hgt herase
    linarith [hd_prod]
  have hgt : ∃ a : n, 1 < d a := by
    by_contra h
    push Not at h
    obtain ⟨i₀, hi₀⟩ := hlt
    have herase_le : ∏ j ∈ Finset.univ.erase i₀, d j ≤ 1 := by
      refine (Finset.prod_induction (fun j ↦ d j) (fun x : ℝ ↦ 0 ≤ x ∧ x ≤ 1)
        (fun {x y} hx hy ↦ ⟨mul_nonneg hx.1 hy.1, by nlinarith⟩)
        ⟨zero_le_one, le_refl (1 : ℝ)⟩ (fun j _ ↦ ⟨(hd_pos j).le, h j⟩)).2
    have hprod_lt : ∏ i : n, d i < 1 := by
      rw [← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ i₀)]
      nlinarith [hd_pos i₀]
    linarith [hd_prod]
  obtain ⟨a, ha⟩ := hgt
  obtain ⟨b, hb⟩ := hlt
  exact ⟨a, b, ha, hb, fun hab ↦ by linarith [hab ▸ ha]⟩

private noncomputable def blendAlpha (u v : ℝ) : ℝ := √((1 - v) / (u - v))

private noncomputable def blendBeta (u v : ℝ) : ℝ := √((u - 1) / (u - v))

private lemma blendAlpha_pos {u v : ℝ} (hu : 1 < u) (hv : v < 1) : 0 < blendAlpha u v :=
  Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hv) (sub_pos.mpr (hv.trans hu)))

private lemma blendBeta_pos {u v : ℝ} (hu : 1 < u) (hv : v < 1) : 0 < blendBeta u v :=
  Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hu) (sub_pos.mpr (hv.trans hu)))

private lemma blendAlpha_sq_add_blendBeta_sq {u v : ℝ} (hu : 1 < u) (hv : v < 1) :
    blendAlpha u v ^ 2 + blendBeta u v ^ 2 = 1 := by
  have huv : 0 < u - v := sub_pos.mpr (hv.trans hu)
  rw [blendAlpha, blendBeta, Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hv.le) huv.le),
    Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hu.le) huv.le)]
  field_simp [huv.ne']
  ring

private lemma blend_weighted_sum_eq_one {u v : ℝ} (hu : 1 < u) (hv : v < 1) :
    u * blendAlpha u v ^ 2 + v * blendBeta u v ^ 2 = 1 := by
  have huv : 0 < u - v := sub_pos.mpr (hv.trans hu)
  rw [blendAlpha, blendBeta, Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hv.le) huv.le),
    Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hu.le) huv.le)]
  field_simp [huv.ne']
  ring

private noncomputable def blendColVec (d : n → ℝ) (a b k : n) : n → ℝ :=
  if d k = 1 then (Pi.single k (1 : ℝ) : n → ℝ)
  else if k = a then
    blendAlpha (d a) (d b) • (Pi.single a (1 : ℝ) : n → ℝ) +
      blendBeta (d a) (d b) • (Pi.single b (1 : ℝ) : n → ℝ)
  else if k = b then
    blendAlpha (d a) (d b) • (Pi.single a (1 : ℝ) : n → ℝ) -
      blendBeta (d a) (d b) • (Pi.single b (1 : ℝ) : n → ℝ)
  else if 1 < d k then
    blendAlpha (d k) (d b) • (Pi.single k (1 : ℝ) : n → ℝ) +
      blendBeta (d k) (d b) • (Pi.single b (1 : ℝ) : n → ℝ)
  else
    blendAlpha (d a) (d k) • (Pi.single a (1 : ℝ) : n → ℝ) +
      blendBeta (d a) (d k) • (Pi.single k (1 : ℝ) : n → ℝ)

omit [Fintype n] in
private lemma blendColVec_a_a {d : n → ℝ} {a b : n} (ha : 1 < d a) (hab : a ≠ b) :
    blendColVec d a b a a = blendAlpha (d a) (d b) := by
  simp [blendColVec, ha.ne', hab]

omit [Fintype n] in
private lemma blendColVec_a_b {d : n → ℝ} {a b : n} (ha : 1 < d a) (hab : a ≠ b) :
    blendColVec d a b a b = blendBeta (d a) (d b) := by
  simp [blendColVec, ha.ne', hab]

omit [Fintype n] in
private lemma blendColVec_b_a {d : n → ℝ} {a b : n} (hb : d b < 1) (hab : a ≠ b) :
    blendColVec d a b b a = blendAlpha (d a) (d b) := by
  simp [blendColVec, hb.ne, hab.symm, hab]

omit [Fintype n] in
private lemma blendColVec_b_b {d : n → ℝ} {a b : n} (hb : d b < 1) (hab : a ≠ b) :
    blendColVec d a b b b = -blendBeta (d a) (d b) := by
  simp [blendColVec, hb.ne, hab.symm]

omit [Fintype n] in
private lemma blendColVec_at_other {d : n → ℝ} {a b j k : n}
    (hja : j ≠ a) (hjb : j ≠ b) (hkj : k ≠ j) :
    blendColVec d a b k j = 0 := by
  unfold blendColVec
  split_ifs <;> simp [hja, hjb, hkj.symm]

omit [Fintype n] in
private lemma blendColVec_diag_other_pos {d : n → ℝ} {a b j : n}
    (ha : 1 < d a) (hb : d b < 1) (hja : j ≠ a) (hjb : j ≠ b) :
    0 < blendColVec d a b j j := by
  by_cases h1 : d j = 1
  · simp [blendColVec, h1]
  · by_cases h4 : 1 < d j
    · simp only [blendColVec, h1, hja, hjb, h4, ↓reduceIte, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Pi.single_eq_same, Pi.single_eq_of_ne hjb, mul_one, mul_zero, add_zero]
      exact blendAlpha_pos h4 hb
    · simp only [blendColVec, h1, hja, hjb, h4, ↓reduceIte, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Pi.single_eq_of_ne hja, Pi.single_eq_same, mul_zero, mul_one, zero_add]
      exact blendBeta_pos ha (lt_of_le_of_ne (le_of_not_gt h4) h1)

omit [Fintype n] in
private lemma sum_mul_pair_add_sq (w : n → ℝ) [Fintype n] {p q : n} (hpq : p ≠ q)
    (α β : ℝ) :
    (∑ i : n, w i *
        ((α • (Pi.single p (1 : ℝ) : n → ℝ) + β • (Pi.single q (1 : ℝ) : n → ℝ)) i) ^ 2) =
      w p * α ^ 2 + w q * β ^ 2 := by
  have hsum : (∑ i : n, w i *
      ((α • (Pi.single p (1 : ℝ) : n → ℝ) + β • (Pi.single q (1 : ℝ) : n → ℝ)) i) ^ 2) =
      ∑ i ∈ ({p, q} : Finset n), w i *
        ((α • (Pi.single p (1 : ℝ) : n → ℝ) + β • (Pi.single q (1 : ℝ) : n → ℝ)) i) ^ 2 := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
    have hip : i ≠ p := fun h ↦ hi (by simp [h])
    have hiq : i ≠ q := fun h ↦ hi (by simp [h])
    simp [hip, hiq]
  rw [hsum, Finset.sum_pair hpq]
  simp [hpq, hpq.symm]

omit [Fintype n] in
private lemma sum_mul_pair_sub_sq (w : n → ℝ) [Fintype n] {p q : n} (hpq : p ≠ q)
    (α β : ℝ) :
    (∑ i : n, w i *
        ((α • (Pi.single p (1 : ℝ) : n → ℝ) - β • (Pi.single q (1 : ℝ) : n → ℝ)) i) ^ 2) =
      w p * α ^ 2 + w q * β ^ 2 := by
  have hsum : (∑ i : n, w i *
      ((α • (Pi.single p (1 : ℝ) : n → ℝ) - β • (Pi.single q (1 : ℝ) : n → ℝ)) i) ^ 2) =
      ∑ i ∈ ({p, q} : Finset n), w i *
        ((α • (Pi.single p (1 : ℝ) : n → ℝ) - β • (Pi.single q (1 : ℝ) : n → ℝ)) i) ^ 2 := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
    have hip : i ≠ p := fun h ↦ hi (by simp [h])
    have hiq : i ≠ q := fun h ↦ hi (by simp [h])
    simp [hip, hiq]
  rw [hsum, Finset.sum_pair hpq]
  simp [hpq, hpq.symm]

omit [Fintype n] in
private lemma sum_mul_single_sq (w : n → ℝ) [Fintype n] (k : n) :
    (∑ i : n, w i * ((Pi.single k (1 : ℝ) : n → ℝ) i) ^ 2) = w k := by
  rw [Finset.sum_eq_single k (fun i _ hik ↦ by simp [hik])
    (fun hnot ↦ False.elim (hnot (Finset.mem_univ k)))]
  simp

omit [Fintype n] in
private lemma linearIndependent_blendColVec [Finite n] (d : n → ℝ)
    {a b : n} (ha : 1 < d a) (hb : d b < 1) (hab : a ≠ b) :
    LinearIndependent ℝ (blendColVec d a b) := by
  have := Fintype.ofFinite n
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hcoord : ∀ j : n, (∑ k : n, g k • blendColVec d a b k) j = 0 :=
    fun j ↦ congrFun hg j
  have hg_other : ∀ j : n, j ≠ a → j ≠ b → g j = 0 := by
    intro j hja hjb
    have hj := hcoord j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
    have hsum : ∑ k : n, g k * blendColVec d a b k j = g j * blendColVec d a b j j := by
      refine Finset.sum_eq_single j (fun k _ hkj ↦ ?_)
        (fun hnot ↦ False.elim (hnot (Finset.mem_univ j)))
      rw [blendColVec_at_other hja hjb hkj, mul_zero]
    rw [hsum] at hj
    exact (mul_eq_zero.mp hj).resolve_right (blendColVec_diag_other_pos ha hb hja hjb).ne'
  have hsum_pair : ∀ t : n, (∑ k : n, g k * blendColVec d a b k t) =
      g a * blendColVec d a b a t + g b * blendColVec d a b b t := fun t ↦ by
    have hsplit : ∑ k : n, g k * blendColVec d a b k t =
        ∑ k ∈ ({a, b} : Finset n), g k * blendColVec d a b k t := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk_not ↦ ?_).symm
      have hka : k ≠ a := fun h ↦ hk_not (by simp [h])
      have hkb : k ≠ b := fun h ↦ hk_not (by simp [h])
      rw [hg_other k hka hkb, zero_mul]
    rw [hsplit, Finset.sum_pair hab]
  have hca := hcoord a
  have hcb := hcoord b
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hca hcb
  rw [hsum_pair a, blendColVec_a_a ha hab, blendColVec_b_a hb hab] at hca
  rw [hsum_pair b, blendColVec_a_b ha hab, blendColVec_b_b hb hab] at hcb
  have hα : blendAlpha (d a) (d b) ≠ 0 := (blendAlpha_pos ha hb).ne'
  have hβ : blendBeta (d a) (d b) ≠ 0 := (blendBeta_pos ha hb).ne'
  have hadd : (g a + g b) * blendAlpha (d a) (d b) = 0 := by linarith
  have hsub : (g a - g b) * blendBeta (d a) (d b) = 0 := by linarith
  have h1 := (mul_eq_zero.mp hadd).resolve_right hα
  have h2 := (mul_eq_zero.mp hsub).resolve_right hβ
  have hga : g a = 0 := by linarith
  have hgb : g b = 0 := by linarith
  intro k
  by_cases hka : k = a
  · exact hka ▸ hga
  · by_cases hkb : k = b
    · exact hkb ▸ hgb
    · exact hg_other k hka hkb

/-- **Diagonal-to-identity common-diagonal lemma**: if `d : n → ℝ` has strictly positive entries
satisfying `∏ i, d i = 1`, then there exists an invertible real matrix `W : Matrix n n ℝ`
(`IsUnit W`) such that `(Wᵀ * 1 * W) k k = 1` and `(Wᵀ * diagonal d * W) k k = 1` for all
`k : n`. -/
theorem exists_isUnit_congr_one_and_diagonal_eq_one (d : n → ℝ) (hd_pos : ∀ i, 0 < d i)
    (hd_prod : ∏ i, d i = 1) :
    ∃ W : Matrix n n ℝ, IsUnit W ∧
      (∀ k, (Wᵀ * (1 : Matrix n n ℝ) * W) k k = 1) ∧ (∀ k, (Wᵀ * diagonal d * W) k k = 1) := by
  by_cases hne : IsEmpty n
  · exact ⟨1, isUnit_one, fun k ↦ (hne.false k).elim, fun k ↦ (hne.false k).elim⟩
  · have : Nonempty n := not_isEmpty_iff.mp hne
    by_cases hall : ∀ i, d i = 1
    · exact ⟨1, isUnit_one, fun k ↦ by simp, fun k ↦ by simp [hall k]⟩
    · obtain ⟨a, b, ha, hb, hab⟩ := exists_gt_one_and_lt_one_of_prod_eq_one hd_pos hd_prod hall
      let W : Matrix n n ℝ := Matrix.of fun i k ↦ blendColVec d a b k i
      have hW_col : W.col = blendColVec d a b := by
        ext k i
        simp [W, Matrix.col_apply]
      have hW_unit : IsUnit W := by
        rw [← linearIndependent_col_iff_isUnit, hW_col]
        exact linearIndependent_blendColVec d ha hb hab
      have hdiag_quad : ∀ (w : n → ℝ) (k : n),
          (Wᵀ * diagonal w * W) k k = ∑ i : n, w i * (blendColVec d a b k i) ^ 2 := fun w k ↦ by
        simp only [Matrix.mul_apply, transpose_apply, W, Matrix.of_apply]
        have hdiag_col : ∀ i : n,
            (∑ x : n, blendColVec d a b k x * diagonal w x i) = blendColVec d a b k i * w i :=
          fun i ↦ by
            rw [Finset.sum_eq_single i (fun x _ hxi ↦ by simp [hxi])
              (fun hnot ↦ False.elim (hnot (Finset.mem_univ i)))]
            simp
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hdiag_col i]
        ring
      have hpair_eval : ∀ (w : n → ℝ), (∀ i, w i = 1 ∨ w i = d i) →
          (∀ {u v : n}, 1 < d u → d v < 1 → w u = 1 ∧ w v = 1 ∨ w u = d u ∧ w v = d v) →
          ∀ k, (Wᵀ * diagonal w * W) k k = 1 := by
        intro w hw_cases hw_pair k
        rw [hdiag_quad w k]
        unfold blendColVec
        split_ifs with h1 h2 h3 h4
        · rw [sum_mul_single_sq]
          rcases hw_cases k with hwk | hwk
          · exact hwk
          · rw [hwk, h1]
        · rw [sum_mul_pair_add_sq w hab]
          rcases hw_pair ha hb with ⟨hwa, hwb⟩ | ⟨hwa, hwb⟩
          · rw [hwa, hwb, one_mul, one_mul]; exact blendAlpha_sq_add_blendBeta_sq ha hb
          · rw [hwa, hwb]; exact blend_weighted_sum_eq_one ha hb
        · rw [sum_mul_pair_sub_sq w hab]
          rcases hw_pair ha hb with ⟨hwa, hwb⟩ | ⟨hwa, hwb⟩
          · rw [hwa, hwb, one_mul, one_mul]; exact blendAlpha_sq_add_blendBeta_sq ha hb
          · rw [hwa, hwb]; exact blend_weighted_sum_eq_one ha hb
        · rw [sum_mul_pair_add_sq w h3]
          rcases hw_pair h4 hb with ⟨hwk, hwb⟩ | ⟨hwk, hwb⟩
          · rw [hwk, hwb, one_mul, one_mul]; exact blendAlpha_sq_add_blendBeta_sq h4 hb
          · rw [hwk, hwb]; exact blend_weighted_sum_eq_one h4 hb
        · have hka : a ≠ k := fun h ↦ h2 h.symm
          have hlt : d k < 1 := lt_of_le_of_ne (le_of_not_gt h4) h1
          rw [sum_mul_pair_add_sq w hka]
          rcases hw_pair ha hlt with ⟨hwa, hwk⟩ | ⟨hwa, hwk⟩
          · rw [hwa, hwk, one_mul, one_mul]; exact blendAlpha_sq_add_blendBeta_sq ha hlt
          · rw [hwa, hwk]; exact blend_weighted_sum_eq_one ha hlt
      refine ⟨W, hW_unit, ?_, ?_⟩
      · simpa only [diagonal_one] using
          hpair_eval (fun _ ↦ 1) (fun _ ↦ Or.inl rfl) (fun _ _ ↦ Or.inl ⟨rfl, rfl⟩)
      · exact hpair_eval d (fun _ ↦ Or.inr rfl) (fun _ _ ↦ Or.inr ⟨rfl, rfl⟩)

/-- **Biedrzycki's Common-Diagonal Congruence Theorem**: for any two positive-definite real
`n × n` matrices `P` and `Q` with equal determinants `P.det = Q.det`, there exists an invertible
matrix `V : Matrix n n ℝ` (`IsUnit V`) such that `(Vᵀ * P * V) i i = 1` and
`(Vᵀ * Q * V) i i = 1` for every `i : n`. -/
theorem PosDef.exists_congr_diag_eq {P Q : Matrix n n ℝ} (hP : P.PosDef) (hQ : Q.PosDef)
    (hdet : P.det = Q.det) :
    ∃ V : Matrix n n ℝ, IsUnit V ∧
      (∀ i, (Vᵀ * P * V) i i = 1) ∧ (∀ i, (Vᵀ * Q * V) i i = 1) := by
  let R : Matrix n n ℝ := P ^ (-(1 / 2 : ℝ))
  have hR_unit : IsUnit R := isUnit_rpow hP (-(1 / 2 : ℝ))
  have hR_tr : Rᵀ = R := transpose_rpow hP (-(1 / 2 : ℝ))
  have hR_det : R.det = P.det ^ (-(1 / 2 : ℝ)) := det_rpow_real hP (-(1 / 2 : ℝ))
  let M : Matrix n n ℝ := R * Q * R
  have hM_pos : M.PosDef := by
    have hM_eq : M = Rᵀ * Q * R := by rw [hR_tr]
    rw [hM_eq, ← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
    exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hR_unit).mpr hQ
  let U : Matrix n n ℝ := (hM_pos.isHermitian.eigenvectorUnitary : Matrix n n ℝ)
  have hU_mem : U ∈ orthogonalGroup n ℝ := by
    rw [mem_orthogonalGroup_iff]
    simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hM_pos.isHermitian.eigenvectorUnitary
  have hU_unit : IsUnit U := isUnit_of_mem_orthogonalGroup hU_mem
  have hUtU : Uᵀ * U = 1 := (mem_orthogonalGroup_iff' _ _).mp hU_mem
  let d : n → ℝ := hM_pos.isHermitian.eigenvalues
  have hd_pos : ∀ i, 0 < d i := fun i ↦ hM_pos.eigenvalues_pos i
  have hU_diag : Uᵀ * M * U = diagonal d := by
    simpa [U, d, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
      hM_pos.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have hM_det : M.det = 1 := by
    rw [det_mul, det_mul, hR_det, ← hdet]
    calc
      P.det ^ (-(1 / 2 : ℝ)) * P.det * P.det ^ (-(1 / 2 : ℝ))
        = (P.det ^ (-(1 / 2 : ℝ)) * P.det ^ (-(1 / 2 : ℝ))) * P.det := by ring
      _ = P.det ^ (-(1 / 2 : ℝ) + -(1 / 2 : ℝ)) * P.det := by
            rw [← Real.rpow_add hP.det_pos]
      _ = P.det ^ (-1 : ℝ) * P.det := by norm_num
      _ = 1 := by rw [Real.rpow_neg_one, inv_mul_cancel₀ hP.det_pos.ne']
  have hd_prod : ∏ i, d i = 1 := by
    simpa [d, hM_det] using hM_pos.isHermitian.det_eq_prod_eigenvalues.symm
  obtain ⟨W, hW_unit, hW_one, hW_diag⟩ :=
    exists_isUnit_congr_one_and_diagonal_eq_one d hd_pos hd_prod
  let V : Matrix n n ℝ := R * U * W
  refine ⟨V, (hR_unit.mul hU_unit).mul hW_unit, fun k ↦ ?_, fun k ↦ ?_⟩
  · have hVPV : Vᵀ * P * V = Wᵀ * 1 * W := by
      have h1 : (R * U)ᵀ * P * (R * U) = 1 := by
        calc
          (R * U)ᵀ * P * (R * U) = Uᵀ * (Rᵀ * P * R) * U := by
                rw [transpose_mul]; simp only [Matrix.mul_assoc]
          _ = Uᵀ * (R * P * R) * U := by rw [hR_tr]
          _ = Uᵀ * 1 * U := by rw [rpow_neg_half_mul_self_mul_rpow_neg_half hP]
          _ = 1 := by rw [Matrix.mul_one, hUtU]
      calc
        Vᵀ * P * V = Wᵀ * ((R * U)ᵀ * P * (R * U)) * W := by
              simp only [V, transpose_mul, Matrix.mul_assoc]
        _ = Wᵀ * 1 * W := by rw [h1]
    rw [hVPV]
    exact hW_one k
  · have hVQV : Vᵀ * Q * V = Wᵀ * diagonal d * W := by
      calc
        Vᵀ * Q * V = Wᵀ * (Uᵀ * (Rᵀ * Q * R) * U) * W := by
              simp only [V, transpose_mul, Matrix.mul_assoc]
        _ = Wᵀ * (Uᵀ * M * U) * W := by rw [hR_tr]
        _ = Wᵀ * diagonal d * W := by rw [hU_diag]
    rw [hVQV]
    exact hW_diag k

/-- **Biedrzycki's Common-Diagonal Congruence Theorem (equal-diagonal form)**: for
positive-definite real matrices `P` and `Q` with `P.det = Q.det`, there exists an invertible
`V : Matrix n n ℝ` such that `(Vᵀ * P * V) i i = (Vᵀ * Q * V) i i` for every `i : n`. -/
theorem PosDef.exists_congr_diag_eq_same {P Q : Matrix n n ℝ} (hP : P.PosDef) (hQ : Q.PosDef)
    (hdet : P.det = Q.det) :
    ∃ V : Matrix n n ℝ, IsUnit V ∧ ∀ i, (Vᵀ * P * V) i i = (Vᵀ * Q * V) i i := by
  obtain ⟨V, hV, hVP, hVQ⟩ := hP.exists_congr_diag_eq hQ hdet
  exact ⟨V, hV, fun i ↦ (hVP i).trans (hVQ i).symm⟩

/-- **Proportional common-diagonal congruence for arbitrary positive-definite matrices**: when `n`
is nonempty, for any two positive-definite real matrices `P` and `Q`, there exists an invertible
matrix `V : Matrix n n ℝ` such that `Vᵀ * P * V` and `Vᵀ * Q * V` have proportional diagonals:
`∃ c > 0, ∀ i, (Vᵀ * P * V) i i = c * (Vᵀ * Q * V) i i`. -/
theorem PosDef.exists_congr_diag_proportional [Nonempty n] {P Q : Matrix n n ℝ}
    (hP : P.PosDef) (hQ : Q.PosDef) :
    ∃ (c : ℝ) (V : Matrix n n ℝ), 0 < c ∧ IsUnit V ∧
      ∀ i, (Vᵀ * P * V) i i = c * (Vᵀ * Q * V) i i := by
  obtain ⟨c, hc, hdet⟩ := hP.exists_pos_smul_det_eq hQ
  obtain ⟨V, hV, hVP, hVQ⟩ := hP.exists_congr_diag_eq (hQ.smul hc) hdet.symm
  refine ⟨c, V, hc, hV, fun i ↦ ?_⟩
  have hQi : (Vᵀ * (c • Q) * V) i i = c * (Vᵀ * Q * V) i i := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
  have h1 : (Vᵀ * Q * V) i i = c⁻¹ := by
    have := hVQ i
    rw [hQi] at this
    calc
      (Vᵀ * Q * V) i i = c⁻¹ * (c * (Vᵀ * Q * V) i i) := by
            rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
      _ = c⁻¹ * 1 := by rw [this]
      _ = c⁻¹ := mul_one _
  rw [hVP i, h1, mul_inv_cancel₀ hc.ne']

end Biedrzycki

/-! ### 5. Nontrivial `Fin 2` Witnesses -/

section Witnesses

/-- Non-proportional positive-definite `Fin 2` witness: for `P = diagonal ![4, 1 / 4]` and
`Q = 1`, `P` and `Q` are positive definite with `P.det = Q.det = 1`, yet the canonical whitening
matrix `Q^(-1/2) * P^(1/2)` is not a scalar multiple of an orthogonal matrix (since `P` is not a
scalar multiple of `Q`). -/
theorem whitening_not_orthogonal_fin_two_witness :
    let P : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![4, (4 : ℝ)⁻¹]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    P.PosDef ∧ Q.PosDef ∧ P.det = Q.det ∧
      ¬ ∃ k : ℝ, k ≠ 0 ∧ ∃ U ∈ orthogonalGroup (Fin 2) ℝ,
        Q ^ (-(1 / 2 : ℝ)) * P ^ (1 / 2 : ℝ) = k • U := by
  intro P Q
  have hP : P.PosDef := by
    rw [posDef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hQ : Q.PosDef := PosDef.one
  have hdet : P.det = Q.det := by
    simp [P, Q, det_diagonal, Fin.prod_univ_two]
  refine ⟨hP, hQ, hdet, ?_⟩
  rw [hP.exists_pos_smul_orthogonal_whitening_iff hQ]
  rintro ⟨c, hc, hQP⟩
  have h00 := congrFun (congrFun hQP 0) 0
  have h11 := congrFun (congrFun hQP 1) 1
  simp [P, Q] at h00 h11
  linarith

/-- Positive `Fin 2` witness for Biedrzycki's Common-Diagonal Congruence Theorem: for
`P = diagonal ![4, 1 / 4]` and `Q = 1` (with `P.det = Q.det = 1`), the invertible matrix
`V = Matrix.of ![![1 / √5, 1 / √5], ![2 / √5, -2 / √5]]` satisfies
`(Vᵀ * P * V) i i = 1` and `(Vᵀ * Q * V) i i = 1` for all `i : Fin 2`. -/
theorem congr_diag_eq_fin_two_witness :
    let P : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![4, (4 : ℝ)⁻¹]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let V : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of ![![1 / √5, 1 / √5], ![2 / √5, -2 / √5]]
    P.PosDef ∧ Q.PosDef ∧ P.det = Q.det ∧ IsUnit V ∧
      (∀ i, (Vᵀ * P * V) i i = 1) ∧ (∀ i, (Vᵀ * Q * V) i i = 1) := by
  intro P Q V
  have hP : P.PosDef := by
    rw [posDef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hQ : Q.PosDef := PosDef.one
  have hdet : P.det = Q.det := by
    simp [P, Q, det_diagonal, Fin.prod_univ_two]
  have hV_det : V.det = -4 / 5 := by
    rw [det_fin_two_of]
    have h5 : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
    calc
      (1 / √5) * (-2 / √5) - (1 / √5) * (2 / √5)
        = -4 / (√5 * √5) := by ring
      _ = -4 / 5 := by rw [h5]
  have hV_unit : IsUnit V := by
    rw [isUnit_iff_isUnit_det, hV_det]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have h5 : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
  refine ⟨hP, hQ, hdet, hV_unit, fun i ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i
    · simp only [V, P, Matrix.mul_apply, transpose_apply, Fin.sum_univ_two, Matrix.of_apply,
        diagonal_apply, Fin.zero_eta, cons_val_zero, cons_val_one, Fin.isValue]
      norm_num
      field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 5)]
      nlinarith [h5]
    · simp only [V, P, Matrix.mul_apply, transpose_apply, Fin.sum_univ_two, Matrix.of_apply,
        diagonal_apply, Fin.mk_one, cons_val_zero, cons_val_one, Fin.isValue]
      norm_num
      field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 5)]
      nlinarith [h5]
  · fin_cases i
    · simp only [V, Q, Matrix.mul_one, Matrix.mul_apply, transpose_apply, Fin.sum_univ_two,
        Matrix.of_apply, Fin.zero_eta, cons_val_zero, cons_val_one, Fin.isValue]
      field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 5)]
      nlinarith [h5]
    · simp only [V, Q, Matrix.mul_one, Matrix.mul_apply, transpose_apply, Fin.sum_univ_two,
        Matrix.of_apply, Fin.mk_one, cons_val_zero, cons_val_one, Fin.isValue]
      field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 5)]
      nlinarith [h5]

/-- Negative sharpness `Fin 2` witness for Biedrzycki's theorem: dropping `P.det = Q.det` allows
`P = 1` and `Q = 2 • 1` (with `P.det = 1 ≠ 4 = Q.det`), for which NO invertible `V` satisfies
`∀ i, (Vᵀ * P * V) i i = (Vᵀ * Q * V) i i` (indeed `(Vᵀ * Q * V) i i = 2 * (Vᵀ * P * V) i i >
(Vᵀ * P * V) i i` for every `i`). -/
theorem not_congr_diag_eq_fin_two_witness :
    let P : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Q : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    P.PosDef ∧ Q.PosDef ∧ P.det ≠ Q.det ∧
      ¬ ∃ V : Matrix (Fin 2) (Fin 2) ℝ, IsUnit V ∧
        ∀ i, (Vᵀ * P * V) i i = (Vᵀ * Q * V) i i := by
  intro P Q
  have hP : P.PosDef := PosDef.one
  have hQ : Q.PosDef := hP.smul (by norm_num)
  have hdet : P.det ≠ Q.det := by
    simp [P, Q, Fintype.card_fin]
    norm_num
  refine ⟨hP, hQ, hdet, ?_⟩
  rintro ⟨V, hV, heq⟩
  have hPV : (Vᵀ * P * V).PosDef := by
    simpa only [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose] using
      (Matrix.IsUnit.posDef_star_left_conjugate_iff hV).mpr hP
  have hpos : 0 < (Vᵀ * P * V) 0 0 := hPV.diag_pos
  have h0 := heq 0
  have hQ0 : (Vᵀ * Q * V) 0 0 = 2 * (Vᵀ * P * V) 0 0 := by
    simp [P, Q]
  rw [hQ0] at h0
  linarith

end Witnesses

end Matrix

