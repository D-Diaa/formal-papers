/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.Diagonalizable.Circulant
public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic

/-!
# Unitary Discrete Fourier Diagonalization and Operator Norms of Circulant Matrices

This module develops the normalized discrete Fourier transform matrix
`PaperLib.Matrix.normalizedFourierVandermonde`,
establishes its unitarity and unitary spectral factorization for complex circulant and real
row-circulant matrices, proves exact closed-form `ℓ²` operator norm formulas for circulant,
row-circulant, and centered unit-row-sum row-circulant matrices, and provides a concrete
non-symmetric `Fin 3` doubly stochastic circulant witness.

## Main declarations

* `PaperLib.Matrix.normalizedFourierVandermonde`: normalized discrete Fourier transform matrix
  `((Real.sqrt n : ℂ)⁻¹) • fourierVandermonde ω`, with
  `PaperLib.Matrix.normalizedFourierVandermonde_conjTranspose_mul_self`,
  `PaperLib.Matrix.normalizedFourierVandermonde_mul_conjTranspose_self`, and
  `PaperLib.Matrix.normalizedFourierVandermonde_mem_unitaryGroup`.
* `PaperLib.Matrix.circulant_eq_normalizedFourierVandermonde_mul_diagonal`,
  `PaperLib.Matrix.rowCirculant_map_eq_normalizedFourierVandermonde`:
  unitary spectral factorizations of complex circulant and complexified real row-circulant
  matrices.
* `PaperLib.Matrix.l2_opNorm_circulant`, `PaperLib.Matrix.l2_opNorm_rowCirculant`: exact `ℓ²`
  operator norms of complex circulant and real row-circulant matrices as the maximum modulus of
  their Fourier eigenvalues.
* `PaperLib.Matrix.l2_opNorm_sub_completeConsensus_of_rowCirculant`: centered `ℓ²` operator norm
  `‖rowCirculant a - completeConsensus (Fin n)‖` for unit-row-sum row-circulant matrices.
* `PaperLib.Matrix.nonSymmCirculantFinThree`,
  `PaperLib.Matrix.nonSymmCirculantFinThree_properties`: non-symmetric doubly stochastic `Fin 3`
  witness with `‖W‖ = 1` and `‖W - completeConsensus (Fin 3)‖ = 1 / 2`.
-/

public section

open Finset
open scoped BigOperators Matrix Matrix.Norms.L2Operator InnerProductSpace

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### Normalized Discrete Fourier Transform and Unitarity -/

section NormalizedFourierVandermonde

/-- The normalized `n × n` discrete Fourier transform matrix `((Real.sqrt n : ℂ)⁻¹) •
fourierVandermonde ω`. -/
@[expose] noncomputable def normalizedFourierVandermonde (n : ℕ) (ω : ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  ((Real.sqrt n : ℂ)⁻¹) • fourierVandermonde ω

theorem normalizedFourierVandermonde_def (n : ℕ) (ω : ℂ) :
    normalizedFourierVandermonde n ω = ((Real.sqrt n : ℂ)⁻¹) • fourierVandermonde ω := rfl

@[simp]
theorem normalizedFourierVandermonde_apply (n : ℕ) (ω : ℂ) (r j : Fin n) :
    normalizedFourierVandermonde n ω r j = (Real.sqrt n : ℂ)⁻¹ * ω ^ ((r : ℕ) * (j : ℕ)) := by
  simp [normalizedFourierVandermonde_def]

private lemma star_primitiveRoot_eq_inv {n : ℕ} [NeZero n] {ω : ℂ}
    (hω : IsPrimitiveRoot ω n) : star ω = ω⁻¹ := by
  have hnorm : ‖ω‖ = 1 := hω.norm'_eq_one (NeZero.ne n)
  have hmul : ω * star ω = 1 := by
    have hsq : (‖ω‖ ^ 2 : ℂ) = 1 := by simp [hnorm]
    simpa [Complex.mul_conj'] using hsq
  exact (inv_eq_of_mul_eq_one_right hmul).symm

private lemma sum_star_fourierMode_mul {n : ℕ} [NeZero n] {ω : ℂ}
    (hω : IsPrimitiveRoot ω n) (r s : Fin n) :
    ∑ k : Fin n, star (ω ^ ((k : ℕ) * (r : ℕ))) * ω ^ ((k : ℕ) * (s : ℕ)) =
      if r = s then (n : ℂ) else 0 := by
  have hω_ne : ω ≠ 0 := hω.ne_zero (NeZero.ne n)
  have hstar : star ω = ω⁻¹ := star_primitiveRoot_eq_inv hω
  have hterm : ∀ k : Fin n,
      star (ω ^ ((k : ℕ) * (r : ℕ))) * ω ^ ((k : ℕ) * (s : ℕ)) =
        (ω⁻¹ ^ (r : ℕ) * ω ^ (s : ℕ)) ^ (k : ℕ) := by
    intro k
    rw [star_pow, hstar, mul_pow, ← pow_mul, ← pow_mul, mul_comm (r : ℕ) (k : ℕ),
      mul_comm (s : ℕ) (k : ℕ)]
  simp_rw [hterm]
  split_ifs with hrs
  · subst hrs
    have hone : ω⁻¹ ^ (r : ℕ) * ω ^ (r : ℕ) = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hω_ne, one_pow]
    simp_rw [hone]
    simp
  · have hratio_ne : ω⁻¹ ^ (r : ℕ) * ω ^ (s : ℕ) ≠ 1 := by
      intro h1
      have heq : ω ^ (s : ℕ) = ω ^ (r : ℕ) := by
        calc ω ^ (s : ℕ) = ω ^ (r : ℕ) * (ω⁻¹ ^ (r : ℕ) * ω ^ (s : ℕ)) := by
              rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hω_ne, one_pow, one_mul]
          _ = ω ^ (r : ℕ) * 1 := by rw [h1]
          _ = ω ^ (r : ℕ) := mul_one _
      exact hrs (Fin.ext (hω.pow_inj s.isLt r.isLt heq).symm)
    have hratio_pow : (ω⁻¹ ^ (r : ℕ) * ω ^ (s : ℕ)) ^ n = 1 := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (r : ℕ) n, mul_comm (s : ℕ) n,
        pow_mul, pow_mul, inv_pow, hω.pow_eq_one, inv_one, one_pow, one_pow, mul_one]
    have hgeom : (∑ k : Fin n, (ω⁻¹ ^ (r : ℕ) * ω ^ (s : ℕ)) ^ (k : ℕ)) *
        (ω⁻¹ ^ (r : ℕ) * ω ^ (s : ℕ) - 1) = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ (ω⁻¹ ^ (r : ℕ) * ω ^ (s : ℕ)) ^ k),
        geom_sum_mul, hratio_pow, sub_self]
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hratio_ne)

/-- If `n ≠ 0` and `ω : ℂ` is a primitive `n`-th root of unity, then
`(normalizedFourierVandermonde n ω)ᴴ * normalizedFourierVandermonde n ω = 1`. -/
theorem normalizedFourierVandermonde_conjTranspose_mul_self {n : ℕ} [NeZero n] {ω : ℂ}
    (hω : IsPrimitiveRoot ω n) :
    (normalizedFourierVandermonde n ω)ᴴ * normalizedFourierVandermonde n ω = 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hsqrt_ne : (Real.sqrt n : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hn_pos)
  have hsqrt_star : star ((Real.sqrt n : ℂ)⁻¹) = (Real.sqrt n : ℂ)⁻¹ := by
    simp
  ext r s
  simp only [Matrix.mul_apply, conjTranspose_apply, normalizedFourierVandermonde_apply,
    Matrix.one_apply]
  have hfactor : ∑ k : Fin n,
      star ((Real.sqrt n : ℂ)⁻¹ * ω ^ ((k : ℕ) * (r : ℕ))) *
        ((Real.sqrt n : ℂ)⁻¹ * ω ^ ((k : ℕ) * (s : ℕ))) =
      ((Real.sqrt n : ℂ)⁻¹ * (Real.sqrt n : ℂ)⁻¹) *
        ∑ k : Fin n, star (ω ^ ((k : ℕ) * (r : ℕ))) * ω ^ ((k : ℕ) * (s : ℕ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [star_mul, hsqrt_star]
    ring
  rw [hfactor, sum_star_fourierMode_mul hω r s]
  split_ifs with hrs
  · have hsq : (Real.sqrt n : ℂ) ^ 2 = (n : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hn_pos.le, Complex.ofReal_natCast]
    field_simp [hsqrt_ne]
    exact hsq.symm
  · simp

/-- If `n ≠ 0` and `ω : ℂ` is a primitive `n`-th root of unity, then
`normalizedFourierVandermonde n ω * (normalizedFourierVandermonde n ω)ᴴ = 1`. -/
theorem normalizedFourierVandermonde_mul_conjTranspose_self {n : ℕ} [NeZero n] {ω : ℂ}
    (hω : IsPrimitiveRoot ω n) :
    normalizedFourierVandermonde n ω * (normalizedFourierVandermonde n ω)ᴴ = 1 := by
  let U := normalizedFourierVandermonde n ω
  have hdet : IsUnit U.det := by
    have hd := congrArg Matrix.det (normalizedFourierVandermonde_conjTranspose_mul_self hω)
    rw [Matrix.det_mul, Matrix.det_one] at hd
    refine isUnit_iff_exists_inv.mpr ⟨Uᴴ.det, ?_⟩
    rw [mul_comm]
    exact hd
  calc U * Uᴴ
      = U * Uᴴ * (U * U⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
    _ = U * (Uᴴ * U) * U⁻¹ := by
          simp only [Matrix.mul_assoc]
    _ = 1 := by
          rw [normalizedFourierVandermonde_conjTranspose_mul_self hω, Matrix.mul_one,
            Matrix.mul_nonsing_inv _ hdet]

/-- If `n ≠ 0` and `ω : ℂ` is a primitive `n`-th root of unity, then
`normalizedFourierVandermonde n ω` lies in `Matrix.unitaryGroup (Fin n) ℂ`. -/
theorem normalizedFourierVandermonde_mem_unitaryGroup {n : ℕ} [NeZero n] {ω : ℂ}
    (hω : IsPrimitiveRoot ω n) :
    normalizedFourierVandermonde n ω ∈ Matrix.unitaryGroup (Fin n) ℂ :=
  ⟨normalizedFourierVandermonde_conjTranspose_mul_self hω,
    normalizedFourierVandermonde_mul_conjTranspose_self hω⟩

end NormalizedFourierVandermonde

/-! ### Unitary Spectral Factorization and Euclidean Operator Norms of Circulants -/

section CirculantOperatorNorm

/-- **Unitary spectral factorization of complex circulant matrices**: for `n ≠ 0` and a primitive
`n`-th root of unity `ω : ℂ`, `Matrix.circulant c` equals
`normalizedFourierVandermonde n ω * Matrix.diagonal (circulantEigenvalue c ω) *`
`(normalizedFourierVandermonde n ω)ᴴ`. -/
theorem circulant_eq_normalizedFourierVandermonde_mul_diagonal {n : ℕ} [NeZero n]
    (c : Fin n → ℂ) {ω : ℂ} (hω : IsPrimitiveRoot ω n) :
    Matrix.circulant c =
      normalizedFourierVandermonde n ω * Matrix.diagonal (circulantEigenvalue c ω) *
        (normalizedFourierVandermonde n ω)ᴴ := by
  let U := normalizedFourierVandermonde n ω
  have hinter : Matrix.circulant c * U =
      U * Matrix.diagonal (circulantEigenvalue c ω) := by
    dsimp [U]
    rw [normalizedFourierVandermonde_def, Matrix.mul_smul,
      circulant_mul_fourierVandermonde c hω.pow_eq_one,
      Matrix.smul_mul]
  calc Matrix.circulant c = Matrix.circulant c * 1 := (Matrix.mul_one _).symm
    _ = Matrix.circulant c * (U * Uᴴ) := by
        rw [normalizedFourierVandermonde_mul_conjTranspose_self hω]
    _ = (Matrix.circulant c * U) * Uᴴ := (Matrix.mul_assoc _ _ _).symm
    _ = U * Matrix.diagonal (circulantEigenvalue c ω) * Uᴴ := by
        rw [hinter]

/-- Complexification of a real row-circulant matrix via `normalizedFourierVandermonde n ω`. -/
theorem rowCirculant_map_eq_normalizedFourierVandermonde {n : ℕ} [NeZero n] (a : Fin n → ℝ) {ω : ℂ}
    (hω : IsPrimitiveRoot ω n) :
    (rowCirculant a).map Complex.ofReal =
      normalizedFourierVandermonde n ω *
        Matrix.diagonal (fun j : Fin n ↦ ∑ r : Fin n, (a r : ℂ) * ω ^ ((r : ℕ) * (j : ℕ))) *
        (normalizedFourierVandermonde n ω)ᴴ := by
  have hrc : (rowCirculant a).map Complex.ofReal =
      Matrix.circulant (fun r : Fin n ↦ (a (-r) : ℂ)) := by
    ext i j
    simp [rowCirculant_eq_circulant_neg]
  have hdiag :
      Matrix.diagonal (circulantEigenvalue (fun r : Fin n ↦ (a (-r) : ℂ)) ω) =
        Matrix.diagonal (fun j : Fin n ↦ ∑ r : Fin n, (a r : ℂ) * ω ^ ((r : ℕ) * (j : ℕ))) := by
    congr 1
    ext j
    simp [circulantEigenvalue_def]
  rw [hrc, circulant_eq_normalizedFourierVandermonde_mul_diagonal _ hω, hdiag]

/-- **Euclidean operator norm of a complex circulant matrix**: for `n ≠ 0` and a primitive `n`-th
root of unity `ω : ℂ`, `‖Matrix.circulant c‖ = ‖circulantEigenvalue c ω‖` (which is the maximum
modulus `sup' j, ‖circulantEigenvalue c ω j‖`). -/
theorem l2_opNorm_circulant {n : ℕ} [NeZero n] (c : Fin n → ℂ) {ω : ℂ}
    (hω : IsPrimitiveRoot ω n) :
    ‖Matrix.circulant c‖ = ‖circulantEigenvalue c ω‖ := by
  let u : unitary (Matrix (Fin n) (Fin n) ℂ) :=
    ⟨normalizedFourierVandermonde n ω, normalizedFourierVandermonde_mem_unitaryGroup hω⟩
  have hu_coe : (u : Matrix (Fin n) (Fin n) ℂ) = normalizedFourierVandermonde n ω := rfl
  have hus_coe :
      ((star u : unitary (Matrix (Fin n) (Fin n) ℂ)) : Matrix (Fin n) (Fin n) ℂ) =
        (normalizedFourierVandermonde n ω)ᴴ := by
    simp [u, Matrix.star_eq_conjTranspose]
  have hspec : Matrix.circulant c =
      (u : Matrix (Fin n) (Fin n) ℂ) *
        (Matrix.diagonal (circulantEigenvalue c ω) *
          ((star u : unitary (Matrix (Fin n) (Fin n) ℂ)) : Matrix (Fin n) (Fin n) ℂ)) := by
    rw [← Matrix.mul_assoc, hu_coe, hus_coe]
    exact circulant_eq_normalizedFourierVandermonde_mul_diagonal c hω
  rw [hspec, CStarRing.norm_coe_unitary_mul, CStarRing.norm_mul_coe_unitary,
    Matrix.l2_opNorm_diagonal]

private lemma l2_opNorm_map_ofReal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A.map Complex.ofReal‖ = ‖A‖ := by
  let Tℂ := (Matrix.toEuclideanLin (𝕜 := ℂ) (m := Fin m) (n := Fin n)).trans
    LinearMap.toContinuousLinearMap
  let Tℝ := (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin m) (n := Fin n)).trans
    LinearMap.toContinuousLinearMap
  have hTℂ : ‖A.map Complex.ofReal‖ = ‖Tℂ (A.map Complex.ofReal)‖ := Matrix.l2_opNorm_def _
  have hTℝ : ‖A‖ = ‖Tℝ A‖ := Matrix.l2_opNorm_def _
  rw [hTℂ, hTℝ]
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z ↦ ?_
    let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j ↦ (z j).re)
    let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j ↦ (z j).im)
    have hx : ‖Tℝ A x‖ ≤ ‖Tℝ A‖ * ‖x‖ := (Tℝ A).le_opNorm x
    have hy : ‖Tℝ A y‖ ≤ ‖Tℝ A‖ * ‖y‖ := (Tℝ A).le_opNorm y
    have hx_sq : ‖x‖ ^ 2 = ∑ j : Fin n, (z j).re ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [x, sq]
    have hy_sq : ‖y‖ ^ 2 = ∑ j : Fin n, (z j).im ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [y, sq]
    have hz_sq : ‖z‖ ^ 2 = ∑ j : Fin n, ((z j).re ^ 2 + (z j).im ^ 2) := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    have hz_split : ‖x‖ ^ 2 + ‖y‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [hx_sq, hy_sq, hz_sq, ← Finset.sum_add_distrib]
    let w := Tℂ (A.map Complex.ofReal) z
    have hwi : ∀ i : Fin m, w i = (A.map Complex.ofReal *ᵥ z.ofLp) i := fun _ ↦ rfl
    have hwi_re : ∀ i : Fin m, (w i).re = (A *ᵥ x.ofLp) i := by
      intro i
      rw [hwi]
      simp [mulVec, dotProduct, x]
    have hwi_im : ∀ i : Fin m, (w i).im = (A *ᵥ y.ofLp) i := by
      intro i
      rw [hwi]
      simp [mulVec, dotProduct, y]
    have hw_sq : ‖w‖ ^ 2 = ∑ i : Fin m, ((A *ᵥ x.ofLp) i ^ 2 + (A *ᵥ y.ofLp) i ^ 2) := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hwi_re, hwi_im]
      ring
    have hAx_sq : ‖Tℝ A x‖ ^ 2 = ∑ i : Fin m, (A *ᵥ x.ofLp) i ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ‖(A *ᵥ x.ofLp) i‖ ^ 2 = _
      simp [sq]
    have hAy_sq : ‖Tℝ A y‖ ^ 2 = ∑ i : Fin m, (A *ᵥ y.ofLp) i ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ‖(A *ᵥ y.ofLp) i‖ ^ 2 = _
      simp [sq]
    have hw_eq : ‖w‖ ^ 2 = ‖Tℝ A x‖ ^ 2 + ‖Tℝ A y‖ ^ 2 := by
      rw [hw_sq, hAx_sq, hAy_sq, ← Finset.sum_add_distrib]
    have hle_sq : ‖w‖ ^ 2 ≤ (‖Tℝ A‖ * ‖z‖) ^ 2 := by
      calc ‖w‖ ^ 2 = ‖Tℝ A x‖ ^ 2 + ‖Tℝ A y‖ ^ 2 := hw_eq
        _ ≤ (‖Tℝ A‖ * ‖x‖) ^ 2 + (‖Tℝ A‖ * ‖y‖) ^ 2 := by gcongr
        _ = ‖Tℝ A‖ ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by ring
        _ = (‖Tℝ A‖ * ‖z‖) ^ 2 := by rw [hz_split]; ring
    exact le_of_sq_le_sq hle_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    let z : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun j ↦ (x j : ℂ))
    have hz : ‖z‖ = ‖x‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change ‖(x j : ℂ)‖ ^ 2 = ‖x j‖ ^ 2
      simp
    have hAz : ‖Tℂ (A.map Complex.ofReal) z‖ = ‖Tℝ A x‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcoord : (A.map Complex.ofReal *ᵥ z.ofLp) i = ((A *ᵥ x.ofLp) i : ℂ) := by
        simp [mulVec, dotProduct, z]
      change ‖(A.map Complex.ofReal *ᵥ z.ofLp) i‖ ^ 2 = ‖(A *ᵥ x.ofLp) i‖ ^ 2
      rw [hcoord]
      simp
    rw [← hAz, ← hz]
    exact (Tℂ (A.map Complex.ofReal)).le_opNorm z

/-- **Euclidean operator norm of a real row-circulant matrix**: for `n ≠ 0` and a primitive
`n`-th root of unity `ω : ℂ`, `‖Matrix.rowCirculant a‖` equals the maximum modulus of the
Fourier eigenvalues `∑ r : Fin n, (a r : ℂ) * ω ^ ((r : ℕ) * (j : ℕ))`. -/
theorem l2_opNorm_rowCirculant {n : ℕ} [NeZero n] (a : Fin n → ℝ) {ω : ℂ}
    (hω : IsPrimitiveRoot ω n) :
    ‖rowCirculant a‖ =
      ‖fun j : Fin n ↦ ∑ r : Fin n, (a r : ℂ) * ω ^ ((r : ℕ) * (j : ℕ))‖ := by
  rw [← l2_opNorm_map_ofReal (rowCirculant a)]
  have hrc : (rowCirculant a).map Complex.ofReal =
      Matrix.circulant (fun r : Fin n ↦ (a (-r) : ℂ)) := by
    ext i j
    simp [rowCirculant_eq_circulant_neg]
  rw [hrc, l2_opNorm_circulant _ hω]
  congr 1
  ext j
  simp [circulantEigenvalue_def]

/-- **Centered Euclidean operator norm of a unit-row-sum row-circulant matrix**: if
`∑ r : Fin n, a r = 1` (`n ≠ 0`) and `ω : ℂ` is a primitive `n`-th root of unity, then
`‖rowCirculant a - completeConsensus (Fin n)‖` equals the supremum of `0` at `j = 0` and
`‖∑ r : Fin n, (a r : ℂ) * ω ^ ((r : ℕ) * (j : ℕ))‖` at `j ≠ 0`. -/
theorem l2_opNorm_sub_completeConsensus_of_rowCirculant {n : ℕ} [NeZero n] (a : Fin n → ℝ)
    (ha : ∑ r : Fin n, a r = 1) {ω : ℂ} (hω : IsPrimitiveRoot ω n) :
    ‖rowCirculant a - completeConsensus (Fin n)‖ =
      ‖fun j : Fin n ↦ if j = 0 then (0 : ℂ)
        else ∑ r : Fin n, (a r : ℂ) * ω ^ ((r : ℕ) * (j : ℕ))‖ := by
  let b : Fin n → ℝ := fun r ↦ a r - (n : ℝ)⁻¹
  have hsub : rowCirculant a - completeConsensus (Fin n) = rowCirculant b := by
    ext i j
    simp [rowCirculant_apply, completeConsensus_apply, b]
  rw [hsub, l2_opNorm_rowCirculant b hω]
  congr 1
  ext j
  simp only [b, Complex.ofReal_sub, Complex.ofReal_inv, Complex.ofReal_natCast, sub_mul,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  split_ifs with hj
  · subst hj
    simp only [Fin.val_zero, mul_zero, pow_zero, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hsum_c : ∑ r : Fin n, (a r : ℂ) = 1 := by exact_mod_cast ha
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    rw [hsum_c, inv_mul_cancel₀ hn_ne, sub_self]
  · have hmode : ∑ r : Fin n, ω ^ ((r : ℕ) * (j : ℕ)) = 0 := by
      simpa [fourierMode_apply] using sum_fourierMode_eq_zero hω hj
    rw [hmode, mul_zero, sub_zero]

end CirculantOperatorNorm

/-! ### Non-Symmetric Circulant Operator Norm Witness -/

section Witness

/-- Non-symmetric doubly stochastic `3 × 3` row-circulant matrix `rcirc(1/2, 1/2, 0)`. -/
@[expose] noncomputable def nonSymmCirculantFinThree : Matrix (Fin 3) (Fin 3) ℝ :=
  rowCirculant ![1 / 2, 1 / 2, 0]

theorem nonSymmCirculantFinThree_def :
    nonSymmCirculantFinThree = rowCirculant ![1 / 2, 1 / 2, 0] := rfl

/-- Non-symmetry, double stochasticity, unit operator norm, and `1 / 2` centered contraction of
`PaperLib.Matrix.nonSymmCirculantFinThree`. -/
theorem nonSymmCirculantFinThree_properties :
    nonSymmCirculantFinThree ∈ doublyStochastic ℝ (Fin 3) ∧
      nonSymmCirculantFinThree 0 1 ≠ nonSymmCirculantFinThree 1 0 ∧
      ‖nonSymmCirculantFinThree‖ = 1 ∧
      ‖nonSymmCirculantFinThree - completeConsensus (Fin 3)‖ = 1 / 2 := by
  let a : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]
  have ha0 : a 0 = 1 / 2 := rfl
  have ha1 : a 1 = 1 / 2 := rfl
  have ha2 : a 2 = 0 := rfl
  have ha_sum : ∑ r : Fin 3, a r = 1 := by
    simp only [Fin.sum_univ_three, ha0, ha1, ha2]
    norm_num
  have hds : nonSymmCirculantFinThree ∈ doublyStochastic ℝ (Fin 3) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [nonSymmCirculantFinThree_def, rowCirculant_apply]
    · fin_cases i <;>
        simp [nonSymmCirculantFinThree_def, Fin.sum_univ_three, rowCirculant_apply] <;>
        norm_num
    · fin_cases j <;>
        simp [nonSymmCirculantFinThree_def, Fin.sum_univ_three, rowCirculant_apply] <;>
        norm_num
  have hnsymm : nonSymmCirculantFinThree 0 1 ≠ nonSymmCirculantFinThree 1 0 := by
    simp [nonSymmCirculantFinThree_def, rowCirculant_apply]
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hω : IsPrimitiveRoot ω 3 := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  have hω_pow3 : ω ^ 3 = 1 := hω.pow_eq_one
  have hω_ne1 : ω ≠ 1 := hω.ne_one (by norm_num)
  have hcyc : 1 + ω + ω ^ 2 = 0 := by
    have hmul : (1 + ω + ω ^ 2) * (ω - 1) = 0 := by
      calc (1 + ω + ω ^ 2) * (ω - 1) = ω ^ 3 - 1 := by ring
        _ = 0 := by rw [hω_pow3, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hω_ne1)
  have hω_norm : ‖ω‖ = 1 := hω.norm'_eq_one (by norm_num)
  have heig0 : (∑ r : Fin 3, (a r : ℂ) * ω ^ ((r : ℕ) * 0)) = 1 := by
    simp only [Fin.sum_univ_three, mul_zero, pow_zero, mul_one, ha0, ha1, ha2]
    norm_num
  have heig1 : ‖∑ r : Fin 3, (a r : ℂ) * ω ^ ((r : ℕ) * 1)‖ = 1 / 2 := by
    have hval : (∑ r : Fin 3, (a r : ℂ) * ω ^ ((r : ℕ) * 1)) = -(ω ^ 2) / 2 := by
      simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, ha0, ha1, ha2]
      have h1w : (1 : ℂ) + ω = -(ω ^ 2) := eq_neg_of_add_eq_zero_left hcyc
      push_cast
      linear_combination (1 / 2 : ℂ) * h1w
    rw [hval, norm_div, norm_neg, norm_pow, hω_norm, one_pow, Complex.norm_ofNat]
  have heig2 : ‖∑ r : Fin 3, (a r : ℂ) * ω ^ ((r : ℕ) * 2)‖ = 1 / 2 := by
    have hval : (∑ r : Fin 3, (a r : ℂ) * ω ^ ((r : ℕ) * 2)) = -ω / 2 := by
      simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, ha0, ha1, ha2]
      have hω4 : ω ^ 4 = ω := by
        calc ω ^ 4 = ω ^ 3 * ω := by ring
          _ = 1 * ω := by rw [hω_pow3]
          _ = ω := one_mul ω
      have h1w2 : (1 : ℂ) + ω ^ 2 = -ω := by linear_combination hcyc
      push_cast
      rw [hω4]
      linear_combination (1 / 2 : ℂ) * h1w2
    rw [hval, norm_div, norm_neg, hω_norm, Complex.norm_ofNat]
  have hnorm_full : ‖nonSymmCirculantFinThree‖ = 1 := by
    rw [nonSymmCirculantFinThree_def, l2_opNorm_rowCirculant a hω]
    let f : Fin 3 → ℂ := fun j ↦ ∑ r : Fin 3, (a r : ℂ) * ω ^ ((r : ℕ) * (j : ℕ))
    change ‖f‖ = 1
    have hle : ‖f‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by
      fin_cases j
      · change ‖∑ r : Fin 3, (a r : ℂ) * ω ^ ((r : ℕ) * 0)‖ ≤ 1
        rw [heig0, norm_one]
      · change ‖∑ r : Fin 3, (a r : ℂ) * ω ^ ((r : ℕ) * 1)‖ ≤ 1
        rw [heig1]
        norm_num
      · change ‖∑ r : Fin 3, (a r : ℂ) * ω ^ ((r : ℕ) * 2)‖ ≤ 1
        rw [heig2]
        norm_num
    have hge : 1 ≤ ‖f‖ := by
      have h0 := norm_le_pi_norm f 0
      change ‖∑ r : Fin 3, (a r : ℂ) * ω ^ ((r : ℕ) * 0)‖ ≤ ‖f‖ at h0
      rwa [heig0, norm_one] at h0
    exact le_antisymm hle hge
  have hnorm_cent : ‖nonSymmCirculantFinThree - completeConsensus (Fin 3)‖ = 1 / 2 := by
    rw [nonSymmCirculantFinThree_def, l2_opNorm_sub_completeConsensus_of_rowCirculant a ha_sum hω]
    let g : Fin 3 → ℂ := fun j ↦
      if j = 0 then (0 : ℂ) else ∑ r : Fin 3, (a r : ℂ) * ω ^ ((r : ℕ) * (j : ℕ))
    change ‖g‖ = 1 / 2
    have hle : ‖g‖ ≤ 1 / 2 := (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun j ↦ by
      fin_cases j
      · change ‖if (0 : Fin 3) = 0 then (0 : ℂ)
          else ∑ r : Fin 3, (a r : ℂ) * ω ^ ((r : ℕ) * 0)‖ ≤ 1 / 2
        simp
      · change ‖if (1 : Fin 3) = 0 then (0 : ℂ)
          else ∑ r : Fin 3, (a r : ℂ) * ω ^ ((r : ℕ) * 1)‖ ≤ 1 / 2
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)), heig1]
      · change ‖if (2 : Fin 3) = 0 then (0 : ℂ)
          else ∑ r : Fin 3, (a r : ℂ) * ω ^ ((r : ℕ) * 2)‖ ≤ 1 / 2
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)), heig2]
    have hge : 1 / 2 ≤ ‖g‖ := by
      have h1 := norm_le_pi_norm g 1
      change ‖if (1 : Fin 3) = 0 then (0 : ℂ)
        else ∑ r : Fin 3, (a r : ℂ) * ω ^ ((r : ℕ) * 1)‖ ≤ ‖g‖ at h1
      rwa [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)), heig1] at h1
    exact le_antisymm hle hge
  exact ⟨hds, hnsymm, hnorm_full, hnorm_cent⟩

end Witness

end PaperLib.Matrix
