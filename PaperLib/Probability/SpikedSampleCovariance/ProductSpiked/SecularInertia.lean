/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.SpikedSampleCovariance.ProductSpiked.SpikeSplit
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm
public import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Real-Axis Secular Lipschitz Transfer, Schur Congruence Inertia, and Weyl Perturbation

This module builds on `SpikeSplit` to prove:

1. **Real-axis Lipschitz transfer** (`l2_opNorm_ofRealMat_secWReal_sub_secW_le`): for
   `‖M_B‖ ≤ a₀ < x` and `0 < y`, `‖W_r(x) - W_r(x + i y)‖ ≤ y ‖(√n)⁻¹ Z‖² / (x - a₀)²`.
2. **Double Schur congruence inertia** (`secularMat_eigenvalue_pos_iff`,
   `secularMat_eigenvalue_neg_iff`, `nthEigenvalue_rank_le_l2_opNorm_bulk`): for every
   `x > ‖M_B‖` and `a : Fin r`, `0 < λ_a(S_r(x)) ↔ x < λ_a(M_A)` and
   `λ_a(S_r(x)) < 0 ↔ λ_a(M_A) < x`, and `λ_r(M_A) ≤ ‖M_B‖`.
3. **Weyl secular perturbation** (`nthEigenvalue_gt_of_secWReal_close`,
   `nthEigenvalue_lt_of_secWReal_close`): translates closeness of `W_r(x)` to `-(ξ⁻¹) I_r`
   and closeness of `λ_a(A)` to `α a` into strict eigenvalue inequalities.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder
open Matrix MeasureTheory Complex

namespace ProbabilityTheory

section RealAxisLipschitz

private lemma isUnit_det_real_psd_sub_smul_one_and_opNorm {m : ℕ}
    {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosSemidef) {a₀ x : ℝ}
    (hG_le : ‖G‖ ≤ a₀) (hax : a₀ < x) :
    IsUnit (G - x • (1 : Matrix (Fin m) (Fin m) ℝ)).det ∧
      ‖(G - x • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹‖ ≤ (x - a₀)⁻¹ ∧
      ∀ {y : ℝ}, 0 < y →
        ‖(ofRealMat G - ((x : ℂ) + (y : ℂ) * I) • (1 : Matrix (Fin m) (Fin m) ℂ))⁻¹‖ ≤
          (x - a₀)⁻¹ := by
  let U := orderedUnitary hG.isHermitian
  have hU_mul : U * Uᵀ = 1 := orderedUnitary_mul_transpose_self hG.isHermitian
  have hU_t_mul : Uᵀ * U = 1 := orderedUnitary_transpose_mul_self hG.isHermitian
  have hG_eq : G = U * Matrix.diagonal (fun j : Fin m ↦ hG.isHermitian.nthEigenvalue j.val) * Uᵀ :=
    eq_orderedUnitary_mul_diagonal_mul_transpose hG.isHermitian
  have hlam_le : ∀ j : Fin m, hG.isHermitian.nthEigenvalue j.val ≤ a₀ := fun j ↦ by
    calc hG.isHermitian.nthEigenvalue j.val
        ≤ hG.isHermitian.nthEigenvalue 0 := hG.nthEigenvalue_antitone (Nat.zero_le _)
      _ = ‖G‖ := hG.l2_opNorm_eq_nthEigenvalue_zero.symm
      _ ≤ a₀ := hG_le
  have hgap : ∀ j : Fin m, x - a₀ ≤ x - hG.isHermitian.nthEigenvalue j.val := fun j ↦ by
    linarith [hlam_le j]
  have hdx_pos : 0 < x - a₀ := sub_pos.mpr hax
  have hdiag_sub : G - x • (1 : Matrix (Fin m) (Fin m) ℝ) =
      U * Matrix.diagonal (fun j : Fin m ↦ hG.isHermitian.nthEigenvalue j.val - x) * Uᵀ := by
    have h1 : x • (1 : Matrix (Fin m) (Fin m) ℝ) =
        U * Matrix.diagonal (fun _ : Fin m ↦ x) * Uᵀ := by
      rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU_mul]
    conv_lhs => rw [hG_eq]
    rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
  have hne : ∀ j : Fin m, hG.isHermitian.nthEigenvalue j.val - x ≠ 0 := fun j ↦ by
    linarith [hgap j]
  have hMinv : (G - x • (1 : Matrix (Fin m) (Fin m) ℝ)) *
      (U * Matrix.diagonal (fun j : Fin m ↦ (hG.isHermitian.nthEigenvalue j.val - x)⁻¹) * Uᵀ) =
      1 := by
    rw [hdiag_sub, orderedUnitary_mul_diagonal_mul_orderedUnitary_mul_diagonal hG.isHermitian]
    have h1 : (fun j : Fin m ↦ (hG.isHermitian.nthEigenvalue j.val - x) *
        (hG.isHermitian.nthEigenvalue j.val - x)⁻¹) = fun _ ↦ (1 : ℝ) := by
      ext j; exact mul_inv_cancel₀ (hne j)
    rw [h1, Matrix.diagonal_one, Matrix.mul_one, hU_mul]
  have hu : IsUnit (G - x • (1 : Matrix (Fin m) (Fin m) ℝ)).det :=
    isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one
      (b := (U * Matrix.diagonal (fun j : Fin m ↦
        (hG.isHermitian.nthEigenvalue j.val - x)⁻¹) * Uᵀ).det)
      (by rw [← Matrix.det_mul, hMinv, Matrix.det_one]))
  have hinv_eq : (G - x • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ =
      U * Matrix.diagonal (fun j : Fin m ↦ (hG.isHermitian.nthEigenvalue j.val - x)⁻¹) * Uᵀ := by
    calc (G - x • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹
        = (G - x • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ *
            ((G - x • (1 : Matrix (Fin m) (Fin m) ℝ)) *
              (U * Matrix.diagonal (fun j : Fin m ↦
                (hG.isHermitian.nthEigenvalue j.val - x)⁻¹) * Uᵀ)) := by
          rw [hMinv, Matrix.mul_one]
      _ = ((G - x • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ *
            (G - x • (1 : Matrix (Fin m) (Fin m) ℝ))) *
            (U * Matrix.diagonal (fun j : Fin m ↦
              (hG.isHermitian.nthEigenvalue j.val - x)⁻¹) * Uᵀ) := by
          rw [← Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun j : Fin m ↦
            (hG.isHermitian.nthEigenvalue j.val - x)⁻¹) * Uᵀ := by
          rw [Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
  have hreal_norm : ‖(G - x • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹‖ ≤ (x - a₀)⁻¹ := by
    rw [hinv_eq]
    refine l2_opNorm_orderedUnitary_mul_diagonal_le hG.isHermitian (inv_nonneg.mpr hdx_pos.le)
      fun j ↦ ?_
    rw [abs_inv, abs_of_neg (by linarith [hgap j])]
    exact inv_anti₀ hdx_pos (by linarith [hgap j])
  refine ⟨hu, hreal_norm, fun {y} hy ↦ ?_⟩
  let z : ℂ := (x : ℂ) + (y : ℂ) * I
  let Uc := ofRealMat U
  have hUc_mem : Uc ∈ Matrix.unitaryGroup (Fin m) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    dsimp only [Uc]
    rw [Matrix.star_eq_conjTranspose, ← ofRealMat_conjTranspose, ← ofRealMat_mul, hU_t_mul,
      ofRealMat_one]
  let Uu : Matrix.unitaryGroup (Fin m) ℂ := ⟨Uc, hUc_mem⟩
  have hUc_star : Ucᴴ = ((star Uu : Matrix.unitaryGroup (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) :=
    rfl
  have hUc_mul : Uc * Ucᴴ = 1 := Unitary.mul_star_self_of_mem hUc_mem
  have hUc_star_mul : Ucᴴ * Uc = 1 := Unitary.star_mul_self_of_mem hUc_mem
  have hUc_conj : Ucᴴ = (ofRealMat U)ᵀ := by
    dsimp only [Uc]
    rw [← ofRealMat_conjTranspose, ofRealMat_transpose]
  have hC_diag : ofRealMat G - z • (1 : Matrix (Fin m) (Fin m) ℂ) =
      Uc * Matrix.diagonal (fun j : Fin m ↦ ((hG.isHermitian.nthEigenvalue j.val : ℝ) : ℂ) - z) *
        Ucᴴ := by
    have hGc : ofRealMat G =
        Uc * Matrix.diagonal (fun j : Fin m ↦ ((hG.isHermitian.nthEigenvalue j.val : ℝ) : ℂ)) *
          Ucᴴ := by
      conv_lhs => rw [hG_eq]
      rw [ofRealMat_mul, ofRealMat_mul, ofRealMat_transpose, ← hUc_conj]
      congr 1; congr 1; ext i j
      simp only [ofRealMat_apply, Matrix.diagonal_apply]
      split_ifs <;> simp
    have h1 : z • (1 : Matrix (Fin m) (Fin m) ℂ) =
        Uc * Matrix.diagonal (fun _ : Fin m ↦ z) * Ucᴴ := by
      rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUc_mul]
    rw [hGc, h1, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
  have hC_ne : ∀ j : Fin m, ((hG.isHermitian.nthEigenvalue j.val : ℝ) : ℂ) - z ≠ 0 := fun j h0 ↦ by
    have him := congrArg Complex.im h0
    simp [z] at him; linarith
  have hC_inv_mul : (ofRealMat G - z • (1 : Matrix (Fin m) (Fin m) ℂ)) *
      (Uc * Matrix.diagonal (fun j : Fin m ↦
        (((hG.isHermitian.nthEigenvalue j.val : ℝ) : ℂ) - z)⁻¹) * Ucᴴ) = 1 := by
    rw [hC_diag]
    calc (Uc * Matrix.diagonal (fun j ↦ ((hG.isHermitian.nthEigenvalue j.val : ℝ) : ℂ) - z) * Ucᴴ) *
          (Uc * Matrix.diagonal (fun j ↦
            (((hG.isHermitian.nthEigenvalue j.val : ℝ) : ℂ) - z)⁻¹) * Ucᴴ)
        = Uc * Matrix.diagonal (fun j ↦ ((hG.isHermitian.nthEigenvalue j.val : ℝ) : ℂ) - z) *
            (Ucᴴ * Uc) * Matrix.diagonal (fun j ↦
              (((hG.isHermitian.nthEigenvalue j.val : ℝ) : ℂ) - z)⁻¹) * Ucᴴ := by
          simp only [Matrix.mul_assoc]
      _ = Uc * Matrix.diagonal (fun _ : Fin m ↦ (1 : ℂ)) * Ucᴴ := by
          rw [hUc_star_mul, Matrix.mul_one, Matrix.mul_assoc Uc, Matrix.diagonal_mul_diagonal]
          congr 1; congr 1; congr 1; ext j; exact mul_inv_cancel₀ (hC_ne j)
      _ = 1 := by rw [Matrix.diagonal_one, Matrix.mul_one, hUc_mul]
  have hCu : IsUnit (ofRealMat G - z • (1 : Matrix (Fin m) (Fin m) ℂ)).det :=
    isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one
      (b := (Uc * Matrix.diagonal (fun j : Fin m ↦
        (((hG.isHermitian.nthEigenvalue j.val : ℝ) : ℂ) - z)⁻¹) * Ucᴴ).det)
      (by rw [← Matrix.det_mul, hC_inv_mul, Matrix.det_one]))
  have hC_inv_eq : (ofRealMat G - z • (1 : Matrix (Fin m) (Fin m) ℂ))⁻¹ =
      Uc * Matrix.diagonal (fun j : Fin m ↦
        (((hG.isHermitian.nthEigenvalue j.val : ℝ) : ℂ) - z)⁻¹) * Ucᴴ := by
    calc (ofRealMat G - z • (1 : Matrix (Fin m) (Fin m) ℂ))⁻¹
        = (ofRealMat G - z • (1 : Matrix (Fin m) (Fin m) ℂ))⁻¹ *
            ((ofRealMat G - z • (1 : Matrix (Fin m) (Fin m) ℂ)) *
              (Uc * Matrix.diagonal (fun j : Fin m ↦
                (((hG.isHermitian.nthEigenvalue j.val : ℝ) : ℂ) - z)⁻¹) * Ucᴴ)) := by
          rw [hC_inv_mul, Matrix.mul_one]
      _ = ((ofRealMat G - z • (1 : Matrix (Fin m) (Fin m) ℂ))⁻¹ *
            (ofRealMat G - z • (1 : Matrix (Fin m) (Fin m) ℂ))) *
            (Uc * Matrix.diagonal (fun j : Fin m ↦
              (((hG.isHermitian.nthEigenvalue j.val : ℝ) : ℂ) - z)⁻¹) * Ucᴴ) := by
          rw [← Matrix.mul_assoc]
      _ = Uc * Matrix.diagonal (fun j : Fin m ↦
            (((hG.isHermitian.nthEigenvalue j.val : ℝ) : ℂ) - z)⁻¹) * Ucᴴ := by
          rw [Matrix.nonsing_inv_mul _ hCu, Matrix.one_mul]
  rw [hC_inv_eq, hUc_star, show Uc = (Uu : Matrix (Fin m) (Fin m) ℂ) from rfl,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal,
    pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hdx_pos.le)]
  intro j
  rw [norm_inv]
  refine inv_anti₀ hdx_pos ?_
  calc x - a₀ ≤ x - hG.isHermitian.nthEigenvalue j.val := hgap j
    _ ≤ |((hG.isHermitian.nthEigenvalue j.val : ℝ) - x)| := by
        rw [abs_of_neg (by linarith [hgap j])]; linarith
    _ = |(((hG.isHermitian.nthEigenvalue j.val : ℝ) : ℂ) - z).re| := by simp [z]
    _ ≤ ‖((hG.isHermitian.nthEigenvalue j.val : ℝ) : ℂ) - z‖ := Complex.abs_re_le_norm _

lemma isUnit_det_bulkGram_sub_smul_one {p n : ℕ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.IsHermitian) (r : ℕ)
    (Z : Matrix (Fin p) (Fin n) ℝ) {x : ℝ}
    (hx : ‖Matrix.anisotropicSampleCovariance (bulkMat hA r) Z‖ < x) :
    IsUnit ((bulkData hA r Z)ᵀ * bulkData hA r Z - x • (1 : Matrix (Fin n) (Fin n) ℝ)).det := by
  have hG : ((bulkData hA r Z)ᵀ * bulkData hA r Z).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (bulkData hA r Z)
  exact (isUnit_det_real_psd_sub_smul_one_and_opNorm hG
    (l2_opNorm_bulkData_transpose_mul_self hA r Z).le hx).1

lemma isHermitian_secWReal {p r n : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsHermitian) (hrp : r ≤ p) (Z : Matrix (Fin p) (Fin n) ℝ) (x : ℝ) :
    (secWReal hA hrp Z x).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, secWReal_def,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv]
  have hQ_t : ((bulkData hA r Z)ᵀ * bulkData hA r Z - x • (1 : Matrix (Fin n) (Fin n) ℝ))ᵀ =
      (bulkData hA r Z)ᵀ * bulkData hA r Z - x • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_smul, Matrix.transpose_one]
  rw [hQ_t, Matrix.mul_assoc]

@[simp] lemma isSymm_secWReal {p r n : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsHermitian) (hrp : r ≤ p) (Z : Matrix (Fin p) (Fin n) ℝ) (x : ℝ) :
    (secWReal hA hrp Z x).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (isHermitian_secWReal hA hrp Z x)

/-- **Real-axis Lipschitz transfer**: for `‖M_B‖ ≤ a₀ < x` and `0 < y`,
`‖ofRealMat (W_r(x)) - W_r(x + i y)‖ ≤ y * ‖(√n)⁻¹ • Z‖² / (x - a₀)²`. -/
theorem l2_opNorm_ofRealMat_secWReal_sub_secW_le {p r n : ℕ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.IsHermitian) (hrp : r ≤ p)
    (Z : Matrix (Fin p) (Fin n) ℝ) {a₀ x y : ℝ}
    (hB_le : ‖Matrix.anisotropicSampleCovariance (bulkMat hA r) Z‖ ≤ a₀)
    (hax : a₀ < x) (hy : 0 < y) :
    ‖ofRealMat (secWReal hA hrp Z x) - secW hA hrp Z ((x : ℂ) + (y : ℂ) * I)‖ ≤
      y * ‖scaledZ Z‖ ^ 2 / (x - a₀) ^ 2 := by
  set G := (bulkData hA r Z)ᵀ * bulkData hA r Z
  have hG : G.PosSemidef := by
    simpa [G, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (bulkData hA r Z)
  have hG_le : ‖G‖ ≤ a₀ := (l2_opNorm_bulkData_transpose_mul_self hA r Z).le.trans hB_le
  obtain ⟨hu_real, hnorm_real, hnorm_z⟩ :=
    isUnit_det_real_psd_sub_smul_one_and_opNorm hG hG_le hax
  let z : ℂ := (x : ℂ) + (y : ℂ) * I
  set Q_r := G - x • (1 : Matrix (Fin n) (Fin n) ℝ)
  set Q_rc := ofRealMat Q_r
  set Q_z := ofRealMat G - z • (1 : Matrix (Fin n) (Fin n) ℂ)
  have hQrc_inv : Q_rc⁻¹ = ofRealMat Q_r⁻¹ := by
    have hmul : Q_rc * ofRealMat Q_r⁻¹ = 1 := by
      dsimp only [Q_rc]
      rw [← ofRealMat_mul, Matrix.mul_nonsing_inv Q_r hu_real, ofRealMat_one]
    have huc : IsUnit Q_rc.det := isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one
      (b := (ofRealMat Q_r⁻¹).det) (by rw [← Matrix.det_mul, hmul, Matrix.det_one]))
    calc Q_rc⁻¹ = Q_rc⁻¹ * (Q_rc * ofRealMat Q_r⁻¹) := by rw [hmul, Matrix.mul_one]
      _ = (Q_rc⁻¹ * Q_rc) * ofRealMat Q_r⁻¹ := by rw [Matrix.mul_assoc]
      _ = ofRealMat Q_r⁻¹ := by rw [Matrix.nonsing_inv_mul Q_rc huc, Matrix.one_mul]
  have hQz_unit : IsUnit Q_z.det := by
    have hGh : (ofRealMat G).IsHermitian := by
      rw [Matrix.IsHermitian, ← ofRealMat_conjTranspose]
      exact congrArg ofRealMat (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hG.isHermitian.eq)
    exact isUnit_det_hermitian_sub_smul_one_complex hGh (by simp [z, hy])
  have hQ_sub : Q_z - Q_rc = -((y : ℂ) * I) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    dsimp only [Q_z, Q_rc, Q_r, z]
    rw [ofRealMat_sub, ofRealMat_smul, ofRealMat_one]
    ext i j; simp [Matrix.one_apply]; split_ifs <;> ring
  have hres_id : ofRealMat Q_r⁻¹ - Q_z⁻¹ =
      ofRealMat Q_r⁻¹ * (Q_z - Q_rc) * Q_z⁻¹ := by
    have hl : ofRealMat Q_r⁻¹ * Q_rc = 1 := by
      rw [← ofRealMat_mul, Matrix.nonsing_inv_mul Q_r hu_real, ofRealMat_one]
    have hr : Q_z * Q_z⁻¹ = 1 := Matrix.mul_nonsing_inv Q_z hQz_unit
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hr, Matrix.mul_one, hl, Matrix.one_mul]
  have hinv_diff : ‖ofRealMat Q_r⁻¹ - Q_z⁻¹‖ ≤ y / (x - a₀) ^ 2 := by
    rw [hres_id, hQ_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, norm_smul,
      norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy, Complex.norm_I,
      mul_one]
    have hnr : ‖ofRealMat Q_r⁻¹‖ ≤ (x - a₀)⁻¹ := (l2_opNorm_ofRealMat_le _).trans hnorm_real
    have hnz : ‖Q_z⁻¹‖ ≤ (x - a₀)⁻¹ := hnorm_z hy
    have hdx_pos : 0 < x - a₀ := sub_pos.mpr hax
    calc y * ‖ofRealMat Q_r⁻¹ * Q_z⁻¹‖
        ≤ y * (‖ofRealMat Q_r⁻¹‖ * ‖Q_z⁻¹‖) := by gcongr; exact norm_mul_le _ _
      _ ≤ y * ((x - a₀)⁻¹ * (x - a₀)⁻¹) := by gcongr
      _ = y / (x - a₀) ^ 2 := by field_simp [hdx_pos.ne']
  have hX₁_norm : ‖ofRealMat (spikeData hA hrp Z)‖ ≤ ‖scaledZ Z‖ := by
    refine (l2_opNorm_ofRealMat_le _).trans ?_
    rw [spikeData_def]
    have hU₁_norm : ‖(spikeCols hA hrp)ᵀ‖ ≤ 1 := by
      have hsq : ‖(spikeCols hA hrp)ᵀ‖ ^ 2 ≤ 1 := by
        have h1 : ‖(spikeCols hA hrp)ᵀ * spikeCols hA hrp‖ = ‖spikeCols hA hrp‖ ^ 2 := by
          simpa [sq, Matrix.conjTranspose_eq_transpose_of_trivial] using
            Matrix.l2_opNorm_conjTranspose_mul_self (spikeCols hA hrp)
        have h2 : ‖(spikeCols hA hrp)ᵀ‖ = ‖spikeCols hA hrp‖ := by
          simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
            Matrix.l2_opNorm_conjTranspose (spikeCols hA hrp)
        rw [h2, ← h1, spikeCols_transpose_mul_self hA hrp]
        exact Matrix.l2_opNorm_one_le
      nlinarith [norm_nonneg (spikeCols hA hrp)ᵀ]
    exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hU₁_norm)
  have hX₁t_norm : ‖(ofRealMat (spikeData hA hrp Z))ᵀ‖ ≤ ‖scaledZ Z‖ := by
    have h1 : ‖(ofRealMat (spikeData hA hrp Z))ᵀ‖ = ‖ofRealMat (spikeData hA hrp Z)‖ := by
      rw [← ofRealMat_transpose]
      have hconj : (ofRealMat (spikeData hA hrp Z))ᴴ = ofRealMat (spikeData hA hrp Z)ᵀ := by
        rw [← ofRealMat_conjTranspose]
      rw [← hconj, Matrix.l2_opNorm_conjTranspose]
    exact h1.le.trans hX₁_norm
  have hdiff_eq : ofRealMat (secWReal hA hrp Z x) - secW hA hrp Z z =
      ofRealMat (spikeData hA hrp Z) * (ofRealMat Q_r⁻¹ - Q_z⁻¹) *
        (ofRealMat (spikeData hA hrp Z))ᵀ := by
    rw [secWReal_def, secW_def, ofRealMat_mul, ofRealMat_mul, ofRealMat_transpose,
      Matrix.mul_sub, Matrix.sub_mul]
  rw [hdiff_eq]
  calc ‖ofRealMat (spikeData hA hrp Z) * (ofRealMat Q_r⁻¹ - Q_z⁻¹) *
        (ofRealMat (spikeData hA hrp Z))ᵀ‖
      ≤ ‖ofRealMat (spikeData hA hrp Z) * (ofRealMat Q_r⁻¹ - Q_z⁻¹)‖ *
          ‖(ofRealMat (spikeData hA hrp Z))ᵀ‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖ofRealMat (spikeData hA hrp Z)‖ * ‖ofRealMat Q_r⁻¹ - Q_z⁻¹‖) *
          ‖(ofRealMat (spikeData hA hrp Z))ᵀ‖ := by gcongr; exact Matrix.l2_opNorm_mul _ _
    _ ≤ (‖scaledZ Z‖ * (y / (x - a₀) ^ 2)) * ‖scaledZ Z‖ := by gcongr
    _ = y * ‖scaledZ Z‖ ^ 2 / (x - a₀) ^ 2 := by ring

end RealAxisLipschitz

section SchurCongruenceInertia

private lemma sigPos_toQuadraticForm'_sub_smul_one {m : ℕ}
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsHermitian) (x : ℝ) :
    sigPos (M - x • (1 : Matrix (Fin m) (Fin m) ℝ)).toQuadraticForm' =
      {j : Fin m | x < hM.nthEigenvalue j.val}.ncard := by
  let U := orderedUnitary hM
  have hdiag : M - x • (1 : Matrix (Fin m) (Fin m) ℝ) =
      U * Matrix.diagonal (fun j : Fin m ↦ hM.nthEigenvalue j.val - x) * Uᵀ := by
    have h1 : x • (1 : Matrix (Fin m) (Fin m) ℝ) =
        U * Matrix.diagonal (fun _ : Fin m ↦ x) * Uᵀ := by
      rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
        orderedUnitary_mul_transpose_self hM]
    conv_lhs => rw [eq_orderedUnitary_mul_diagonal_mul_transpose hM]
    rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
  rw [hdiag, QuadraticMap.Equivalent.sigPos_eq
      ⟨Matrix.isometryEquivCongr (isUnit_det_orderedUnitary hM) _⟩,
    Matrix.toQuadraticForm'_diagonal, QuadraticForm.sigPos_weightedSumSquares]
  congr 1; ext j; exact sub_pos

private lemma sigNeg_toQuadraticForm'_sub_smul_one {m : ℕ}
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsHermitian) (x : ℝ) :
    sigNeg (M - x • (1 : Matrix (Fin m) (Fin m) ℝ)).toQuadraticForm' =
      {j : Fin m | hM.nthEigenvalue j.val < x}.ncard := by
  let U := orderedUnitary hM
  have hdiag : M - x • (1 : Matrix (Fin m) (Fin m) ℝ) =
      U * Matrix.diagonal (fun j : Fin m ↦ hM.nthEigenvalue j.val - x) * Uᵀ := by
    have h1 : x • (1 : Matrix (Fin m) (Fin m) ℝ) =
        U * Matrix.diagonal (fun _ : Fin m ↦ x) * Uᵀ := by
      rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
        orderedUnitary_mul_transpose_self hM]
    conv_lhs => rw [eq_orderedUnitary_mul_diagonal_mul_transpose hM]
    rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
  rw [hdiag, QuadraticMap.Equivalent.sigNeg_eq
      ⟨Matrix.isometryEquivCongr (isUnit_det_orderedUnitary hM) _⟩,
    Matrix.toQuadraticForm'_diagonal, QuadraticForm.sigNeg_weightedSumSquares]
  congr 1; ext j; exact sub_neg

private lemma sigPos_neg_smul_one {m : ℕ} {x : ℝ} (hx : 0 < x) :
    sigPos (-x • (1 : Matrix (Fin m) (Fin m) ℝ)).toQuadraticForm' = 0 := by
  rw [show -x • (1 : Matrix (Fin m) (Fin m) ℝ) = Matrix.diagonal (fun _ : Fin m ↦ -x) by
      rw [← Matrix.smul_one_eq_diagonal],
    Matrix.toQuadraticForm'_diagonal, QuadraticForm.sigPos_weightedSumSquares]
  have hempty : {j : Fin m | 0 < -x} = ∅ := by ext j; simp; linarith
  rw [hempty, Set.ncard_empty]

private lemma sigNeg_neg_smul_one {m : ℕ} {x : ℝ} (hx : 0 < x) :
    sigNeg (-x • (1 : Matrix (Fin m) (Fin m) ℝ)).toQuadraticForm' = m := by
  rw [show -x • (1 : Matrix (Fin m) (Fin m) ℝ) = Matrix.diagonal (fun _ : Fin m ↦ -x) by
      rw [← Matrix.smul_one_eq_diagonal],
    Matrix.toQuadraticForm'_diagonal, QuadraticForm.sigNeg_weightedSumSquares]
  have huniv : {j : Fin m | -x < 0} = Set.univ := by ext j; simp [hx]
  rw [huniv, Set.ncard_univ, Nat.card_fin]

private lemma sigPos_neg_one {m : ℕ} :
    sigPos (-(1 : Matrix (Fin m) (Fin m) ℝ)).toQuadraticForm' = 0 := by
  simpa using sigPos_neg_smul_one (m := m) zero_lt_one

private lemma sigNeg_neg_one {m : ℕ} :
    sigNeg (-(1 : Matrix (Fin m) (Fin m) ℝ)).toQuadraticForm' = m := by
  simpa using sigNeg_neg_smul_one (m := m) zero_lt_one

/-- The `r × r` real secular matrix `S_r(x) = -(I_r + D₁ W_r(x) D₁)`. -/
@[expose] noncomputable def secularMat {p r n : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsHermitian) (hrp : r ≤ p) (Z : Matrix (Fin p) (Fin n) ℝ) (x : ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  -((1 : Matrix (Fin r) (Fin r) ℝ) +
    Matrix.diagonal (fun a : Fin r ↦ √(hA.nthEigenvalue a.val)) *
      secWReal hA hrp Z x *
      Matrix.diagonal (fun a : Fin r ↦ √(hA.nthEigenvalue a.val)))

lemma secularMat_def {p r n : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsHermitian) (hrp : r ≤ p) (Z : Matrix (Fin p) (Fin n) ℝ) (x : ℝ) :
    secularMat hA hrp Z x =
      -((1 : Matrix (Fin r) (Fin r) ℝ) +
        Matrix.diagonal (fun a : Fin r ↦ √(hA.nthEigenvalue a.val)) *
          secWReal hA hrp Z x *
          Matrix.diagonal (fun a : Fin r ↦ √(hA.nthEigenvalue a.val))) := rfl

lemma isHermitian_secularMat {p r n : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsHermitian) (hrp : r ≤ p) (Z : Matrix (Fin p) (Fin n) ℝ) (x : ℝ) :
    (secularMat hA hrp Z x).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, secularMat_def,
    Matrix.transpose_neg, Matrix.transpose_add, Matrix.transpose_one,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose]
  have hWt : (secWReal hA hrp Z x)ᵀ = secWReal hA hrp Z x := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (isHermitian_secWReal hA hrp Z x).eq
  rw [hWt, Matrix.mul_assoc]

@[simp] lemma isSymm_secularMat {p r n : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsHermitian) (hrp : r ≤ p) (Z : Matrix (Fin p) (Fin n) ℝ) (x : ℝ) :
    (secularMat hA hrp Z x).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (isHermitian_secularMat hA hrp Z x)

/-- **Double Schur Congruence Inertia Theorem**: for any PSD `A`, `r ≤ p`, `0 < n`, and
`‖M_B‖ < x`, the positive and negative inertia of `M_A - x • 1_p` match those of `S_r(x)`:
`sigPos (M_A - x • 1) = sigPos S_r(x)` and `sigNeg (M_A - x • 1) + r = p + sigNeg S_r(x)`. -/
theorem sigPos_and_sigNeg_secularMat {p r n : ℕ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) (hrp : r ≤ p)
    (Z : Matrix (Fin p) (Fin n) ℝ) {x : ℝ}
    (hx : ‖Matrix.anisotropicSampleCovariance (bulkMat hA.isHermitian r) Z‖ < x) :
    sigPos (Matrix.anisotropicSampleCovariance A Z -
        x • (1 : Matrix (Fin p) (Fin p) ℝ)).toQuadraticForm' =
      sigPos (secularMat hA.isHermitian hrp Z x).toQuadraticForm' ∧
    sigNeg (Matrix.anisotropicSampleCovariance A Z -
        x • (1 : Matrix (Fin p) (Fin p) ℝ)).toQuadraticForm' + r =
      p + sigNeg (secularMat hA.isHermitian hrp Z x).toQuadraticForm' := by
  have hx_pos : 0 < x := lt_of_le_of_lt (norm_nonneg _) hx
  let Y_A := CFC.sqrt A * scaledZ Z
  let M_A := Matrix.anisotropicSampleCovariance A Z
  let N_A := Y_Aᵀ * Y_A
  let D₁ := Matrix.diagonal (fun a : Fin r ↦ √(hA.isHermitian.nthEigenvalue a.val))
  let U₁ := spikeCols hA.isHermitian hrp
  let X₁ := spikeData hA.isHermitian hrp Z
  let Y₂ := bulkData hA.isHermitian r Z
  let L := D₁ * X₁
  let Q := Y₂ᵀ * Y₂ - x • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hMA_eq : Y_A * Y_Aᵀ = M_A := cfc_sqrt_mul_scaledZ_mul_transpose A Z
  have hU₁Y₂ : U₁ᵀ * Y₂ = 0 := by
    have hsqrt_t : (CFC.sqrt (bulkMat hA.isHermitian r))ᵀ =
        CFC.sqrt (bulkMat hA.isHermitian r) := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.nonneg_iff_posSemidef.mp
          (CFC.sqrt_nonneg (bulkMat hA.isHermitian r))).isHermitian.eq
    have h0 : U₁ᵀ * CFC.sqrt (bulkMat hA.isHermitian r) = 0 := by
      have ht := congrArg Matrix.transpose (cfc_sqrt_bulkMat_mul_spikeCols hA hrp)
      simpa [U₁, Matrix.transpose_mul, hsqrt_t] using ht
    calc U₁ᵀ * Y₂ = (U₁ᵀ * CFC.sqrt (bulkMat hA.isHermitian r)) * scaledZ Z := by
          simp only [Y₂, bulkData_def, Matrix.mul_assoc]
      _ = 0 := by rw [h0, Matrix.zero_mul]
  have hY₂tU₁ : Y₂ᵀ * U₁ = 0 := by
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hU₁Y₂
  have hYA_eq : Y_A = U₁ * L + Y₂ := by
    dsimp only [Y_A, U₁, L, D₁, X₁, Y₂]
    rw [cfc_sqrt_eq_spike_add_bulk hA hrp, Matrix.add_mul, spikeData_def, bulkData_def]
    simp only [Matrix.mul_assoc]
  have hNA_eq : N_A = Lᵀ * L + Y₂ᵀ * Y₂ := by
    dsimp only [N_A]
    rw [hYA_eq, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.transpose_mul]
    have h1 : Lᵀ * U₁ᵀ * (U₁ * L) = Lᵀ * L := by
      calc Lᵀ * U₁ᵀ * (U₁ * L) = Lᵀ * (U₁ᵀ * U₁) * L := by simp only [Matrix.mul_assoc]
        _ = Lᵀ * L := by rw [spikeCols_transpose_mul_self hA.isHermitian hrp, Matrix.mul_one]
    have h2 : Lᵀ * U₁ᵀ * Y₂ = 0 := by rw [Matrix.mul_assoc, hU₁Y₂, Matrix.mul_zero]
    have h3 : Y₂ᵀ * (U₁ * L) = 0 := by rw [← Matrix.mul_assoc, hY₂tU₁, Matrix.zero_mul]
    rw [h1, h2, h3, add_zero, zero_add]
  -- Block congruence 1: relate M_A - x • 1 and N_A - x • 1
  let H := Matrix.fromBlocks (-x • (1 : Matrix (Fin p) (Fin p) ℝ)) Y_A Y_Aᵀ
    (-(1 : Matrix (Fin n) (Fin n) ℝ))
  let R₁ := Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℝ) Y_A 0
    (1 : Matrix (Fin n) (Fin n) ℝ)
  let R₂ := Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℝ) 0 (x⁻¹ • Y_Aᵀ)
    (1 : Matrix (Fin n) (Fin n) ℝ)
  have hR₁_det : IsUnit R₁.det := by
    dsimp only [R₁]; rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]
    exact isUnit_one
  have hR₂_det : IsUnit R₂.det := by
    dsimp only [R₂]; rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
    exact isUnit_one
  have hR₁_H : R₁ * H * R₁ᵀ =
      Matrix.fromBlocks (M_A - x • (1 : Matrix (Fin p) (Fin p) ℝ)) 0 0
        (-(1 : Matrix (Fin n) (Fin n) ℝ)) := by
    dsimp only [R₁, H]
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    congr 1 <;> simp [hMA_eq, sub_eq_add_neg, add_comm]
  have hR₂_H : R₂ * H * R₂ᵀ =
      Matrix.fromBlocks (-x • (1 : Matrix (Fin p) (Fin p) ℝ)) 0 0
        (x⁻¹ • (N_A - x • (1 : Matrix (Fin n) (Fin n) ℝ))) := by
    dsimp only [R₂, H]
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
      Matrix.transpose_smul, Matrix.transpose_transpose,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    congr 1
    · simp
    · simp [Matrix.mul_smul, smul_smul, hx_pos.ne']
    · simp [Matrix.smul_mul, smul_smul, hx_pos.ne']
    · simp [N_A, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hx_pos.ne',
        sub_eq_add_neg, add_comm]
  have hblock1_pos :
      sigPos (M_A - x • (1 : Matrix (Fin p) (Fin p) ℝ)).toQuadraticForm' =
        sigPos (N_A - x • (1 : Matrix (Fin n) (Fin n) ℝ)).toQuadraticForm' := by
    have heq₁ := QuadraticMap.Equivalent.sigPos_eq ⟨Matrix.isometryEquivCongr hR₁_det H⟩
    have heq₂ := QuadraticMap.Equivalent.sigPos_eq ⟨Matrix.isometryEquivCongr hR₂_det H⟩
    rw [hR₁_H, QuadraticMap.Equivalent.sigPos_eq ⟨Matrix.isometryEquivFromBlocks _ _⟩,
      QuadraticForm.sigPos_prod, sigPos_neg_one, add_zero] at heq₁
    rw [hR₂_H, QuadraticMap.Equivalent.sigPos_eq ⟨Matrix.isometryEquivFromBlocks _ _⟩,
      QuadraticForm.sigPos_prod, sigPos_neg_smul_one hx_pos, zero_add,
      Matrix.toQuadraticForm'_smul, QuadraticForm.sigPos_smul_of_pos _ (inv_pos.mpr hx_pos)] at heq₂
    exact heq₁.trans heq₂.symm
  have hblock1_neg :
      sigNeg (M_A - x • (1 : Matrix (Fin p) (Fin p) ℝ)).toQuadraticForm' + n =
        p + sigNeg (N_A - x • (1 : Matrix (Fin n) (Fin n) ℝ)).toQuadraticForm' := by
    have heq₁ := QuadraticMap.Equivalent.sigNeg_eq ⟨Matrix.isometryEquivCongr hR₁_det H⟩
    have heq₂ := QuadraticMap.Equivalent.sigNeg_eq ⟨Matrix.isometryEquivCongr hR₂_det H⟩
    rw [hR₁_H, QuadraticMap.Equivalent.sigNeg_eq ⟨Matrix.isometryEquivFromBlocks _ _⟩,
      QuadraticForm.sigNeg_prod, sigNeg_neg_one] at heq₁
    rw [hR₂_H, QuadraticMap.Equivalent.sigNeg_eq ⟨Matrix.isometryEquivFromBlocks _ _⟩,
      QuadraticForm.sigNeg_prod, sigNeg_neg_smul_one hx_pos,
      Matrix.toQuadraticForm'_smul, QuadraticForm.sigNeg_smul_of_pos _ (inv_pos.mpr hx_pos)] at heq₂
    exact heq₁.trans heq₂.symm
  -- Block congruence 2: relate N_A - x • 1 and secularMat
  have hQ_unit : IsUnit Q.det := isUnit_det_bulkGram_sub_smul_one hA.isHermitian r Z hx
  have hQ_t : Qᵀ = Q := by
    dsimp only [Q]
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_smul, Matrix.transpose_one]
  have hQinv_t : (Q⁻¹)ᵀ = Q⁻¹ := by rw [Matrix.transpose_nonsing_inv, hQ_t]
  have hQ_mul_inv : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hQ_unit
  have hQ_inv_mul : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul Q hQ_unit
  let K := Matrix.fromBlocks (-(1 : Matrix (Fin r) (Fin r) ℝ)) L Lᵀ Q
  let P₁ := Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℝ) 0 Lᵀ
    (1 : Matrix (Fin n) (Fin n) ℝ)
  let P₂ := Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℝ) (-(L * Q⁻¹)) 0
    (1 : Matrix (Fin n) (Fin n) ℝ)
  have hP₁_det : IsUnit P₁.det := by
    dsimp only [P₁]; rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
    exact isUnit_one
  have hP₂_det : IsUnit P₂.det := by
    dsimp only [P₂]; rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]
    exact isUnit_one
  have hP₁_K : P₁ * K * P₁ᵀ =
      Matrix.fromBlocks (-(1 : Matrix (Fin r) (Fin r) ℝ)) 0 0
        (N_A - x • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
    dsimp only [P₁, K]
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
      Matrix.transpose_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    congr 1
    · simp
    · simp
    · simp
    · simp [hNA_eq, Q, add_sub_assoc]
  have hS_eq : -(1 : Matrix (Fin r) (Fin r) ℝ) - L * Q⁻¹ * Lᵀ =
      secularMat hA.isHermitian hrp Z x := by
    rw [secularMat_def, secWReal_def]
    have hD₁t : D₁ᵀ = D₁ := Matrix.diagonal_transpose _
    dsimp only [L, Q, X₁, Y₂]
    rw [Matrix.transpose_mul, hD₁t]
    dsimp only [D₁]
    simp only [Matrix.mul_assoc, neg_add, sub_eq_add_neg]
  have hP₂_K : P₂ * K * P₂ᵀ =
      Matrix.fromBlocks (secularMat hA.isHermitian hrp Z x) 0 0 Q := by
    have hLQt : (L * Q⁻¹)ᵀ = Q⁻¹ * Lᵀ := by rw [Matrix.transpose_mul, hQinv_t]
    dsimp only [P₂, K]
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
      Matrix.transpose_neg, hLQt, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    congr 1
    · simp only [Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul, Matrix.mul_assoc, hQ_inv_mul,
        add_neg_cancel, Matrix.zero_mul, add_zero]
      rw [← Matrix.mul_assoc, ← hS_eq, sub_eq_add_neg]
    · simp [Matrix.mul_assoc, hQ_inv_mul]
    · simp only [Matrix.zero_mul, Matrix.one_mul, Matrix.mul_one, zero_add, Matrix.mul_neg,
        neg_zero]
      rw [← Matrix.mul_assoc, hQ_mul_inv, Matrix.one_mul, add_neg_cancel]
    · simp
  have hG_psd : (Y₂ᵀ * Y₂).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self Y₂
  have hG_lt : ∀ j : Fin n, hG_psd.isHermitian.nthEigenvalue j.val < x := fun j ↦
    calc hG_psd.isHermitian.nthEigenvalue j.val
        ≤ hG_psd.isHermitian.nthEigenvalue 0 := hG_psd.nthEigenvalue_antitone (Nat.zero_le _)
      _ = ‖Y₂ᵀ * Y₂‖ := hG_psd.l2_opNorm_eq_nthEigenvalue_zero.symm
      _ = ‖Matrix.anisotropicSampleCovariance (bulkMat hA.isHermitian r) Z‖ :=
          l2_opNorm_bulkData_transpose_mul_self hA.isHermitian r Z
      _ < x := hx
  have hQ_pos : sigPos Q.toQuadraticForm' = 0 := by
    rw [sigPos_toQuadraticForm'_sub_smul_one hG_psd.isHermitian x]
    have hempty : {j : Fin n | x < hG_psd.isHermitian.nthEigenvalue j.val} = ∅ := by
      ext j
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact (hG_lt j).le
    rw [hempty, Set.ncard_empty]
  have hQ_neg : sigNeg Q.toQuadraticForm' = n := by
    rw [sigNeg_toQuadraticForm'_sub_smul_one hG_psd.isHermitian x]
    have huniv : {j : Fin n | hG_psd.isHermitian.nthEigenvalue j.val < x} = Set.univ := by
      ext j
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact hG_lt j
    rw [huniv, Set.ncard_univ, Nat.card_fin]
  have hblock2_pos :
      sigPos (N_A - x • (1 : Matrix (Fin n) (Fin n) ℝ)).toQuadraticForm' =
        sigPos (secularMat hA.isHermitian hrp Z x).toQuadraticForm' := by
    have heq₁ := QuadraticMap.Equivalent.sigPos_eq ⟨Matrix.isometryEquivCongr hP₁_det K⟩
    have heq₂ := QuadraticMap.Equivalent.sigPos_eq ⟨Matrix.isometryEquivCongr hP₂_det K⟩
    rw [hP₁_K, QuadraticMap.Equivalent.sigPos_eq ⟨Matrix.isometryEquivFromBlocks _ _⟩,
      QuadraticForm.sigPos_prod, sigPos_neg_one, zero_add] at heq₁
    rw [hP₂_K, QuadraticMap.Equivalent.sigPos_eq ⟨Matrix.isometryEquivFromBlocks _ _⟩,
      QuadraticForm.sigPos_prod, hQ_pos, add_zero] at heq₂
    exact heq₁.trans heq₂.symm
  have hblock2_neg :
      r + sigNeg (N_A - x • (1 : Matrix (Fin n) (Fin n) ℝ)).toQuadraticForm' =
        sigNeg (secularMat hA.isHermitian hrp Z x).toQuadraticForm' + n := by
    have heq₁ := QuadraticMap.Equivalent.sigNeg_eq ⟨Matrix.isometryEquivCongr hP₁_det K⟩
    have heq₂ := QuadraticMap.Equivalent.sigNeg_eq ⟨Matrix.isometryEquivCongr hP₂_det K⟩
    rw [hP₁_K, QuadraticMap.Equivalent.sigNeg_eq ⟨Matrix.isometryEquivFromBlocks _ _⟩,
      QuadraticForm.sigNeg_prod, sigNeg_neg_one] at heq₁
    rw [hP₂_K, QuadraticMap.Equivalent.sigNeg_eq ⟨Matrix.isometryEquivFromBlocks _ _⟩,
      QuadraticForm.sigNeg_prod, hQ_neg] at heq₂
    exact heq₁.trans heq₂.symm
  dsimp only [M_A] at hblock1_pos hblock1_neg
  exact ⟨hblock1_pos.trans hblock2_pos, by omega⟩

private lemma lt_ncard_gt_iff_of_antitone {m : ℕ} {f : Fin m → ℝ} (hf : Antitone f)
    (x : ℝ) (a : Fin m) :
    a.val < {j : Fin m | x < f j}.ncard ↔ x < f a := by
  have hset_eq : {j : Fin m | x < f j}.ncard =
      (Finset.univ.filter fun j : Fin m ↦ x < f j).card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext j; simp
  rw [hset_eq]
  constructor
  · intro hlt
    by_contra hle
    push Not at hle
    have hsub : (Finset.univ.filter fun j : Fin m ↦ x < f j) ⊆
        (Finset.univ.filter fun j : Fin m ↦ j.val < a.val) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_contra hge
      have hfa : f j ≤ f a := hf (Fin.le_def.mpr (not_lt.mp hge))
      linarith
    have hcard : (Finset.univ.filter fun j : Fin m ↦ j.val < a.val).card ≤ a.val := by
      calc (Finset.univ.filter fun j : Fin m ↦ j.val < a.val).card
          ≤ (Finset.range a.val).card := by
            refine Finset.card_le_card_of_injOn (fun j : Fin m ↦ j.val) ?_ ?_
            · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
            · intro _ _ _ _ h; exact Fin.ext h
        _ = a.val := Finset.card_range a.val
    exact absurd (lt_of_lt_of_le hlt ((Finset.card_le_card hsub).trans hcard)) (lt_irrefl _)
  · intro hgt
    have hsub : (Finset.univ.filter fun j : Fin m ↦ j.val ≤ a.val) ⊆
        (Finset.univ.filter fun j : Fin m ↦ x < f j) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact lt_of_lt_of_le hgt (hf (Fin.le_def.mpr hj))
    have hcard : a.val + 1 ≤ (Finset.univ.filter fun j : Fin m ↦ j.val ≤ a.val).card := by
      have hinj : (Finset.range (a.val + 1)).card ≤
          (Finset.univ.filter fun j : Fin m ↦ j.val ≤ a.val).card := by
        refine Finset.card_le_card_of_injOn
          (fun k ↦ if hk : k < m then (⟨k, hk⟩ : Fin m) else a) ?_ ?_
        · intro k hk
          have hk_le : k ≤ a.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hkm : k < m := lt_of_le_of_lt hk_le a.isLt
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
            dite_eq_left hkm]
          exact hk_le
        · intro k₁ hk₁ k₂ hk₂ heq
          have h1 : k₁ < m := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₁)) a.isLt
          have h2 : k₂ < m := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₂)) a.isLt
          simp only [dite_eq_left h1, dite_eq_left h2, Fin.mk.injEq] at heq
          exact heq
      simpa [Finset.card_range] using hinj
    exact lt_of_lt_of_le (Nat.lt_succ_self a.val) (hcard.trans (Finset.card_le_card hsub))

private lemma sub_le_ncard_lt_iff_of_antitone {m : ℕ} {f : Fin m → ℝ} (hf : Antitone f)
    (x : ℝ) (a : Fin m) :
    m - a.val ≤ {j : Fin m | f j < x}.ncard ↔ f a < x := by
  have hset_eq : {j : Fin m | f j < x}.ncard =
      (Finset.univ.filter fun j : Fin m ↦ f j < x).card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext j; simp
  rw [hset_eq]
  constructor
  · intro hge
    by_contra hle
    push Not at hle
    have hsub : (Finset.univ.filter fun j : Fin m ↦ f j < x) ⊆
        (Finset.univ.filter fun j : Fin m ↦ a.val < j.val) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_contra hle'
      have hfa : f a ≤ f j := hf (Fin.le_def.mpr (not_lt.mp hle'))
      linarith
    have hcard : (Finset.univ.filter fun j : Fin m ↦ a.val < j.val).card ≤ m - (a.val + 1) := by
      calc (Finset.univ.filter fun j : Fin m ↦ a.val < j.val).card
          ≤ (Finset.range (m - (a.val + 1))).card := by
            refine Finset.card_le_card_of_injOn (fun j : Fin m ↦ j.val - (a.val + 1)) ?_ ?_
            · intro j hj
              have hja : a.val < j.val := (Finset.mem_filter.mp hj).2
              have hjm : j.val < m := j.isLt
              exact Finset.mem_range.mpr (by dsimp only; omega)
            · intro j₁ hj₁ j₂ hj₂ h
              have h1 : a.val < j₁.val := (Finset.mem_filter.mp hj₁).2
              have h2 : a.val < j₂.val := (Finset.mem_filter.mp hj₂).2
              dsimp only at h
              exact Fin.ext (by omega)
        _ = m - (a.val + 1) := Finset.card_range _
    have hlt_le := hge.trans ((Finset.card_le_card hsub).trans hcard)
    omega
  · intro hlt
    have hsub : (Finset.univ.filter fun j : Fin m ↦ a.val ≤ j.val) ⊆
        (Finset.univ.filter fun j : Fin m ↦ f j < x) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact lt_of_le_of_lt (hf (Fin.le_def.mpr hj)) hlt
    have hcard : m - a.val ≤ (Finset.univ.filter fun j : Fin m ↦ a.val ≤ j.val).card := by
      have hinj : (Finset.range (m - a.val)).card ≤
          (Finset.univ.filter fun j : Fin m ↦ a.val ≤ j.val).card := by
        refine Finset.card_le_card_of_injOn
          (fun k ↦ if hk : a.val + k < m then (⟨a.val + k, hk⟩ : Fin m) else a) ?_ ?_
        · intro k hk
          have hkm : a.val + k < m := by have := Finset.mem_range.mp hk; omega
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
            dite_eq_left hkm]
          omega
        · intro k₁ hk₁ k₂ hk₂ heq
          have h1 : a.val + k₁ < m := by have := Finset.mem_range.mp hk₁; omega
          have h2 : a.val + k₂ < m := by have := Finset.mem_range.mp hk₂; omega
          simp only [dite_eq_left h1, dite_eq_left h2, Fin.mk.injEq] at heq
          omega
      simpa [Finset.card_range] using hinj
    exact hcard.trans (Finset.card_le_card hsub)

/-- **Secular eigenvalue sign characterization (strictly above `x`)**: for `‖M_B‖ < x`,
`0 < λ_a(S_r(x)) ↔ x < λ_a(M_A)` for every `a : Fin r`. -/
theorem secularMat_eigenvalue_pos_iff {p r n : ℕ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) (hrp : r ≤ p)
    (Z : Matrix (Fin p) (Fin n) ℝ) {x : ℝ}
    (hx : ‖Matrix.anisotropicSampleCovariance (bulkMat hA.isHermitian r) Z‖ < x) (a : Fin r) :
    0 < (isHermitian_secularMat hA.isHermitian hrp Z x).nthEigenvalue a.val ↔
      x < (Matrix.isHermitian_anisotropicSampleCovariance A Z).nthEigenvalue a.val := by
  have hsig := (sigPos_and_sigNeg_secularMat hA hrp Z hx).1
  rw [sigPos_toQuadraticForm'_sub_smul_one (Matrix.isHermitian_anisotropicSampleCovariance A Z) x,
    show (secularMat hA.isHermitian hrp Z x) =
      secularMat hA.isHermitian hrp Z x - (0 : ℝ) • (1 : Matrix (Fin r) (Fin r) ℝ) by simp,
    sigPos_toQuadraticForm'_sub_smul_one (isHermitian_secularMat hA.isHermitian hrp Z x) 0] at hsig
  have hanti_S : Antitone (fun j : Fin r ↦
      (isHermitian_secularMat hA.isHermitian hrp Z x).nthEigenvalue j.val) := fun i j hij ↦
    (isHermitian_secularMat hA.isHermitian hrp Z x).nthEigenvalue_le_nthEigenvalue hij (by simp)
  have hanti_M : Antitone (fun j : Fin p ↦
      (Matrix.isHermitian_anisotropicSampleCovariance A Z).nthEigenvalue j.val) := fun i j hij ↦
    (Matrix.isHermitian_anisotropicSampleCovariance A Z).nthEigenvalue_le_nthEigenvalue hij
      (by simp)
  rw [← lt_ncard_gt_iff_of_antitone hanti_S 0 a, ← hsig]
  simpa using lt_ncard_gt_iff_of_antitone hanti_M x (Fin.castLE hrp a)

/-- **Secular eigenvalue sign characterization (strictly below `x`)**: for `‖M_B‖ < x`,
`λ_a(S_r(x)) < 0 ↔ λ_a(M_A) < x` for every `a : Fin r`. -/
theorem secularMat_eigenvalue_neg_iff {p r n : ℕ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) (hrp : r ≤ p)
    (Z : Matrix (Fin p) (Fin n) ℝ) {x : ℝ}
    (hx : ‖Matrix.anisotropicSampleCovariance (bulkMat hA.isHermitian r) Z‖ < x) (a : Fin r) :
    (isHermitian_secularMat hA.isHermitian hrp Z x).nthEigenvalue a.val < 0 ↔
      (Matrix.isHermitian_anisotropicSampleCovariance A Z).nthEigenvalue a.val < x := by
  have hsig := (sigPos_and_sigNeg_secularMat hA hrp Z hx).2
  rw [sigNeg_toQuadraticForm'_sub_smul_one (Matrix.isHermitian_anisotropicSampleCovariance A Z) x,
    show (secularMat hA.isHermitian hrp Z x) =
      secularMat hA.isHermitian hrp Z x - (0 : ℝ) • (1 : Matrix (Fin r) (Fin r) ℝ) by simp,
    sigNeg_toQuadraticForm'_sub_smul_one (isHermitian_secularMat hA.isHermitian hrp Z x) 0] at hsig
  have hanti_S : Antitone (fun j : Fin r ↦
      (isHermitian_secularMat hA.isHermitian hrp Z x).nthEigenvalue j.val) := fun i j hij ↦
    (isHermitian_secularMat hA.isHermitian hrp Z x).nthEigenvalue_le_nthEigenvalue hij (by simp)
  have hanti_M : Antitone (fun j : Fin p ↦
      (Matrix.isHermitian_anisotropicSampleCovariance A Z).nthEigenvalue j.val) := fun i j hij ↦
    (Matrix.isHermitian_anisotropicSampleCovariance A Z).nthEigenvalue_le_nthEigenvalue hij
      (by simp)
  rw [← sub_le_ncard_lt_iff_of_antitone hanti_S 0 a]
  have hM := sub_le_ncard_lt_iff_of_antitone hanti_M x (Fin.castLE hrp a)
  simp only [Fin.val_castLE] at hM
  rw [← hM]
  have ha_lt : a.val < r := a.isLt
  omega

/-- **Top bulk eigenvalue upper bound**: for any PSD `A`, any `r : ℕ`, and `0 < n`,
`λ_r(M_A) ≤ ‖M_B‖`. -/
theorem nthEigenvalue_rank_le_l2_opNorm_bulk {p r n : ℕ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) (Z : Matrix (Fin p) (Fin n) ℝ) :
    (Matrix.isHermitian_anisotropicSampleCovariance A Z).nthEigenvalue r ≤
      ‖Matrix.anisotropicSampleCovariance (bulkMat hA.isHermitian r) Z‖ := by
  by_cases hrp : r < p
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set x := ‖Matrix.anisotropicSampleCovariance (bulkMat hA.isHermitian r) Z‖ + ε
    have hx : ‖Matrix.anisotropicSampleCovariance (bulkMat hA.isHermitian r) Z‖ < x := by
      dsimp only [x]; linarith
    have hsig := (sigPos_and_sigNeg_secularMat hA hrp.le Z hx).1
    rw [sigPos_toQuadraticForm'_sub_smul_one
      (Matrix.isHermitian_anisotropicSampleCovariance A Z) x] at hsig
    have hle_r : {j : Fin p |
        x < (Matrix.isHermitian_anisotropicSampleCovariance A Z).nthEigenvalue j.val}.ncard ≤
        r := by
      rw [hsig]
      simpa using sigPos_le_finrank (Q := (secularMat hA.isHermitian hrp.le Z x).toQuadraticForm')
    by_contra hgt
    push Not at hgt
    have hanti_M : Antitone (fun j : Fin p ↦
        (Matrix.isHermitian_anisotropicSampleCovariance A Z).nthEigenvalue j.val) := fun i j hij ↦
      (Matrix.isHermitian_anisotropicSampleCovariance A Z).nthEigenvalue_le_nthEigenvalue hij
        (by simp)
    have hr_lt := (lt_ncard_gt_iff_of_antitone hanti_M x ⟨r, hrp⟩).mpr hgt
    exact absurd (lt_of_lt_of_le hr_lt hle_r) (lt_irrefl _)
  · rw [(Matrix.isHermitian_anisotropicSampleCovariance A Z).nthEigenvalue_of_le
      (by simpa using not_lt.mp hrp)]
    exact norm_nonneg _

end SchurCongruenceInertia

section WeylSecularPerturbation

private lemma l2_opNorm_secularMat_sub_diagonal_le {p r n : ℕ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) (hrp : r ≤ p)
    (Z : Matrix (Fin p) (Fin n) ℝ) (x : ℝ) {α : Fin r → ℝ} {ξ η_W δ_α M_sp : ℝ}
    (hξ : 0 < ξ) (hM : 0 ≤ M_sp) (hη : 0 ≤ η_W) (hδ : 0 ≤ δ_α)
    (hW : ‖secWReal hA.isHermitian hrp Z x - (-(ξ⁻¹)) • (1 : Matrix (Fin r) (Fin r) ℝ)‖ ≤ η_W)
    (hα_close : ∀ a : Fin r, |hA.isHermitian.nthEigenvalue a.val - α a| ≤ δ_α)
    (hsp_le : ∀ a : Fin r, hA.isHermitian.nthEigenvalue a.val ≤ M_sp) :
    ‖secularMat hA.isHermitian hrp Z x -
        Matrix.diagonal (fun a : Fin r ↦ α a / ξ - 1)‖ ≤
      M_sp * η_W + ξ⁻¹ * δ_α := by
  let D₁ := Matrix.diagonal (fun a : Fin r ↦ √(hA.isHermitian.nthEigenvalue a.val))
  let W := secWReal hA.isHermitian hrp Z x
  let m : ℝ := -(ξ⁻¹)
  have hD₁_sq : D₁ * D₁ = Matrix.diagonal (fun a : Fin r ↦ hA.isHermitian.nthEigenvalue a.val) := by
    dsimp only [D₁]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext a; exact Real.mul_self_sqrt (hA.nthEigenvalue_nonneg a.val)
  have hdiag_α : Matrix.diagonal (fun a : Fin r ↦ α a / ξ - 1) =
      -((1 : Matrix (Fin r) (Fin r) ℝ) + m • Matrix.diagonal α) := by
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_add, Matrix.diagonal_neg]
    congr 1; ext a; dsimp only [m]; simp only [Pi.smul_apply, smul_eq_mul]
    field_simp [hξ.ne']; ring
  have hdiff : secularMat hA.isHermitian hrp Z x -
      Matrix.diagonal (fun a : Fin r ↦ α a / ξ - 1) =
      -(D₁ * (W - m • (1 : Matrix (Fin r) (Fin r) ℝ)) * D₁ +
        m • Matrix.diagonal (fun a : Fin r ↦ hA.isHermitian.nthEigenvalue a.val - α a)) := by
    rw [secularMat_def, hdiag_α, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, hD₁_sq, ← Matrix.diagonal_sub, smul_sub]
    dsimp only [D₁, W]
    abel
  have hD₁_norm : ‖D₁‖ ≤ √M_sp := by
    dsimp only [D₁]
    rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg M_sp)]
    intro a
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (hsp_le a)
  have hterm1 : ‖D₁ * (W - m • (1 : Matrix (Fin r) (Fin r) ℝ)) * D₁‖ ≤ M_sp * η_W := by
    calc ‖D₁ * (W - m • (1 : Matrix (Fin r) (Fin r) ℝ)) * D₁‖
        ≤ ‖D₁ * (W - m • (1 : Matrix (Fin r) (Fin r) ℝ))‖ * ‖D₁‖ := norm_mul_le _ _
      _ ≤ (‖D₁‖ * ‖W - m • (1 : Matrix (Fin r) (Fin r) ℝ)‖) * ‖D₁‖ := by
          gcongr; exact norm_mul_le _ _
      _ ≤ (√M_sp * η_W) * √M_sp := by gcongr
      _ = (√M_sp * √M_sp) * η_W := by ring
      _ = M_sp * η_W := by rw [Real.mul_self_sqrt hM]
  have hterm2 : ‖m • Matrix.diagonal (fun a : Fin r ↦ hA.isHermitian.nthEigenvalue a.val - α a)‖ ≤
      ξ⁻¹ * δ_α := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr hξ),
      Matrix.l2_opNorm_diagonal]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hξ.le)
    rw [pi_norm_le_iff_of_nonneg hδ]
    intro a; simpa [Real.norm_eq_abs] using hα_close a
  rw [hdiff, norm_neg]
  exact (norm_add_le _ _).trans (add_le_add hterm1 hterm2)

private lemma nthEigenvalue_diagonal_of_antitone {r : ℕ} {d : Fin r → ℝ} (hd : Antitone d)
    (j : Fin r) :
    (by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.diagonal_transpose] : (Matrix.diagonal d).IsHermitian).nthEigenvalue j.val =
      d j := by
  have hD : (Matrix.diagonal d).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose]
  rw [hD.nthEigenvalue_of_lt (by simp)]
  have hmult : Multiset.map hD.eigenvalues₀ Finset.univ.val = Multiset.map d Finset.univ.val := by
    have h1 := hD.roots_charpoly_eq_eigenvalues₀
    rw [Matrix.charpoly_diagonal, Polynomial.roots_prod] at h1
    · simpa [Polynomial.roots_X_sub_C] using h1.symm
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hanti₁ : Antitone (fun a : Fin r ↦ hD.eigenvalues₀ (finCongr (Fintype.card_fin r).symm a)) :=
    fun a b hab ↦ hD.eigenvalues₀_antitone
      (show (finCongr (Fintype.card_fin r).symm a) ≤ finCongr (Fintype.card_fin r).symm b from
        Fin.le_def.mpr hab)
  have hmult' : Multiset.map (fun a : Fin r ↦
      hD.eigenvalues₀ (finCongr (Fintype.card_fin r).symm a)) Finset.univ.val =
      Multiset.map d Finset.univ.val := by
    rw [← hmult]
    have heq : (Finset.univ : Finset (Fin (Fintype.card (Fin r)))).val =
        Multiset.map (finCongr (Fintype.card_fin r).symm) Finset.univ.val := by
      have hmap : Finset.map (finCongr (Fintype.card_fin r).symm).toEmbedding Finset.univ =
          Finset.univ := by
        ext x; simp
      rw [← hmap, Finset.map_val]; rfl
    rw [heq, Multiset.map_map]; rfl
  have hncard_countP : ∀ (g : Fin r → ℝ) (c : ℝ),
      {k : Fin r | c < g k}.ncard =
        (Multiset.map g Finset.univ.val).countP (fun t ↦ decide (c < t)) := fun g c ↦ by
    rw [show {k : Fin r | c < g k} = ↑(Finset.univ.filter fun k : Fin r ↦ c < g k) by ext k; simp,
      Set.ncard_coe_finset, Multiset.countP_map, Finset.card_def, Finset.filter_val]
    congr 1
  have hfn_eq : (fun a : Fin r ↦ hD.eigenvalues₀ (finCongr (Fintype.card_fin r).symm a)) = d := by
    ext a
    by_contra hne
    let mid := (hD.eigenvalues₀ (finCongr (Fintype.card_fin r).symm a) + d a) / 2
    have hcard_eq :
        {k : Fin r | mid < hD.eigenvalues₀ (finCongr (Fintype.card_fin r).symm k)}.ncard =
          {k : Fin r | mid < d k}.ncard := by
      rw [hncard_countP, hncard_countP, hmult']
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hm1 : ¬ (a.val < {k : Fin r |
          mid < hD.eigenvalues₀ (finCongr (Fintype.card_fin r).symm k)}.ncard) :=
        (lt_ncard_gt_iff_of_antitone hanti₁ mid a).not.mpr (by dsimp only [mid]; linarith)
      have hm2 : a.val < {k : Fin r | mid < d k}.ncard :=
        (lt_ncard_gt_iff_of_antitone hd mid a).mpr (by dsimp only [mid]; linarith)
      exact hm1 (hcard_eq ▸ hm2)
    · have hm1 : a.val < {k : Fin r |
          mid < hD.eigenvalues₀ (finCongr (Fintype.card_fin r).symm k)}.ncard :=
        (lt_ncard_gt_iff_of_antitone hanti₁ mid a).mpr (by dsimp only [mid]; linarith)
      have hm2 : ¬ (a.val < {k : Fin r | mid < d k}.ncard) :=
        (lt_ncard_gt_iff_of_antitone hd mid a).not.mpr (by dsimp only [mid]; linarith)
      exact hm2 (hcard_eq ▸ hm1)
  have hj := congrFun hfn_eq j
  have hfin : (⟨j.val, by simp⟩ : Fin (Fintype.card (Fin r))) =
      finCongr (Fintype.card_fin r).symm j := Fin.ext rfl
  rw [hfin]
  exact hj

/-- **Weyl secular lower bound**: if `‖M_B‖ < x`, `W_r(x)` is `η_W`-close to `-(ξ⁻¹) I_r`,
`λ_a(A)` is `δ_α`-close to antitone `α a` and bounded by `M_sp`, and
`M_sp η_W + ξ⁻¹ δ_α < α j / ξ - 1`, then `x < λ_j(M_A)`. -/
theorem nthEigenvalue_gt_of_secWReal_close {p r n : ℕ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) (hrp : r ≤ p)
    (Z : Matrix (Fin p) (Fin n) ℝ) {x : ℝ}
    (hx : ‖Matrix.anisotropicSampleCovariance (bulkMat hA.isHermitian r) Z‖ < x)
    {α : Fin r → ℝ} (hα : Antitone α) {ξ η_W δ_α M_sp : ℝ}
    (hξ : 0 < ξ) (hM : 0 ≤ M_sp) (hη : 0 ≤ η_W) (hδ : 0 ≤ δ_α)
    (hW : ‖secWReal hA.isHermitian hrp Z x - (-(ξ⁻¹)) • (1 : Matrix (Fin r) (Fin r) ℝ)‖ ≤ η_W)
    (hα_close : ∀ a : Fin r, |hA.isHermitian.nthEigenvalue a.val - α a| ≤ δ_α)
    (hsp_le : ∀ a : Fin r, hA.isHermitian.nthEigenvalue a.val ≤ M_sp)
    (j : Fin r) (hgap : M_sp * η_W + ξ⁻¹ * δ_α < α j / ξ - 1) :
    x < (Matrix.isHermitian_anisotropicSampleCovariance A Z).nthEigenvalue j.val := by
  rw [← secularMat_eigenvalue_pos_iff hA hrp Z hx j]
  have hSr := isHermitian_secularMat hA.isHermitian hrp Z x
  have hD : (Matrix.diagonal (fun a : Fin r ↦ α a / ξ - 1)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose]
  have hanti_d : Antitone (fun a : Fin r ↦ α a / ξ - 1) := fun a b hab ↦
    sub_le_sub_right (div_le_div_of_nonneg_right (hα hab) hξ.le) 1
  have hweyl := hSr.abs_eigenvalues₀_sub_le_norm hD (finCongr (Fintype.card_fin r).symm j)
  have hnorm := l2_opNorm_secularMat_sub_diagonal_le hA hrp Z x hξ hM hη hδ hW hα_close hsp_le
  have hD_ev : hD.eigenvalues₀ (finCongr (Fintype.card_fin r).symm j) = α j / ξ - 1 := by
    have h1 := nthEigenvalue_diagonal_of_antitone hanti_d j
    rw [hD.nthEigenvalue_of_lt (by simp)] at h1
    have hfin : (⟨j.val, by simp⟩ : Fin (Fintype.card (Fin r))) =
        finCongr (Fintype.card_fin r).symm j := Fin.ext rfl
    rwa [hfin] at h1
  have hS_ev : hSr.nthEigenvalue j.val =
      hSr.eigenvalues₀ (finCongr (Fintype.card_fin r).symm j) := by
    rw [hSr.nthEigenvalue_of_lt (by simp)]
    exact congrArg hSr.eigenvalues₀ (Fin.ext rfl)
  rw [hS_ev]
  rw [hD_ev] at hweyl
  linarith [(abs_le.mp (hweyl.trans hnorm)).1]

/-- **Weyl secular upper bound**: if `‖M_B‖ < x`, `W_r(x)` is `η_W`-close to `-(ξ⁻¹) I_r`,
`λ_a(A)` is `δ_α`-close to antitone `α a` and bounded by `M_sp`, and
`M_sp η_W + ξ⁻¹ δ_α < 1 - α j / ξ`, then `λ_j(M_A) < x`. -/
theorem nthEigenvalue_lt_of_secWReal_close {p r n : ℕ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) (hrp : r ≤ p)
    (Z : Matrix (Fin p) (Fin n) ℝ) {x : ℝ}
    (hx : ‖Matrix.anisotropicSampleCovariance (bulkMat hA.isHermitian r) Z‖ < x)
    {α : Fin r → ℝ} (hα : Antitone α) {ξ η_W δ_α M_sp : ℝ}
    (hξ : 0 < ξ) (hM : 0 ≤ M_sp) (hη : 0 ≤ η_W) (hδ : 0 ≤ δ_α)
    (hW : ‖secWReal hA.isHermitian hrp Z x - (-(ξ⁻¹)) • (1 : Matrix (Fin r) (Fin r) ℝ)‖ ≤ η_W)
    (hα_close : ∀ a : Fin r, |hA.isHermitian.nthEigenvalue a.val - α a| ≤ δ_α)
    (hsp_le : ∀ a : Fin r, hA.isHermitian.nthEigenvalue a.val ≤ M_sp)
    (j : Fin r) (hgap : M_sp * η_W + ξ⁻¹ * δ_α < 1 - α j / ξ) :
    (Matrix.isHermitian_anisotropicSampleCovariance A Z).nthEigenvalue j.val < x := by
  rw [← secularMat_eigenvalue_neg_iff hA hrp Z hx j]
  have hSr := isHermitian_secularMat hA.isHermitian hrp Z x
  have hD : (Matrix.diagonal (fun a : Fin r ↦ α a / ξ - 1)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose]
  have hanti_d : Antitone (fun a : Fin r ↦ α a / ξ - 1) := fun a b hab ↦
    sub_le_sub_right (div_le_div_of_nonneg_right (hα hab) hξ.le) 1
  have hweyl := hSr.abs_eigenvalues₀_sub_le_norm hD (finCongr (Fintype.card_fin r).symm j)
  have hnorm := l2_opNorm_secularMat_sub_diagonal_le hA hrp Z x hξ hM hη hδ hW hα_close hsp_le
  have hD_ev : hD.eigenvalues₀ (finCongr (Fintype.card_fin r).symm j) = α j / ξ - 1 := by
    have h1 := nthEigenvalue_diagonal_of_antitone hanti_d j
    rw [hD.nthEigenvalue_of_lt (by simp)] at h1
    have hfin : (⟨j.val, by simp⟩ : Fin (Fintype.card (Fin r))) =
        finCongr (Fintype.card_fin r).symm j := Fin.ext rfl
    rwa [hfin] at h1
  have hS_ev : hSr.nthEigenvalue j.val =
      hSr.eigenvalues₀ (finCongr (Fintype.card_fin r).symm j) := by
    rw [hSr.nthEigenvalue_of_lt (by simp)]
    exact congrArg hSr.eigenvalues₀ (Fin.ext rfl)
  rw [hS_ev]
  rw [hD_ev] at hweyl
  linarith [(abs_le.mp (hweyl.trans hnorm)).2]

end WeylSecularPerturbation

end ProbabilityTheory
