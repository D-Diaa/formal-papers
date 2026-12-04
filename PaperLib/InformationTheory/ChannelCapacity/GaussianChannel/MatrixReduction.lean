/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Matrix.Order

import PaperLib.LinearAlgebra.Matrix.Woodbury
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.LinearAlgebra.Matrix.PosDef.Kronecker

/-!
# Matrix Reductions for Vector Gaussian Channels and Compute–Forward

Matrix-algebraic, Schur-complement, and Kronecker block-diagonal reductions underlying
multi-antenna (MIMO) Gaussian multiple-access channels and sequential compute–forward (CFMA-SCS)
rate derivations:

1. **Matrix Schur-complement, Woodbury, and projection bridges**:
   dual Schur-complement determinant swap (`PaperLib.Matrix.det_mul_det_schur`), symmetric
   positive-definiteness transfer (`PaperLib.Matrix.PosDef.fromBlocks_of_schur_complement₁₁`),
   general Woodbury MMSE covariance reduction (`PaperLib.Matrix.mul_conjTranspose_sub_mul_inv_mul`,
   `PaperLib.Matrix.mul_conjTranspose_sub_mul_one_add_inv_mul`), and multi-user Gram-projection
   Schur positivity (`PaperLib.Matrix.sum_mul_conjTranspose_sub_inv_smul`,
   `PaperLib.Matrix.PosDef.one_add_sum_mul_conjTranspose_sub_inv_smul`).
2. **Vector MMSE quadratic error covariance & two-user CFMA-SCS reductions**:
   quadratic matrix error covariance `PaperLib.InformationTheory.linearEstimatorErrorCov`,
   completing the square (`linearEstimatorErrorCov_eq_schur_add`), Loewner-order, determinant, and
   log-determinant optimality (`schur_le_linearEstimatorErrorCov`,
   `det_schur_le_det_linearEstimatorErrorCov`, `half_log_det_linearEstimatorErrorCov_le`), and
   two-user CFMA-SCS Stage-1 and Stage-2 minimum-error covariance determinant reductions
   (`cfmaStage2ErrorCov`, `cfma_stage1_errorCov_eq`, `cfma_stage1_errorCov_schur_det`,
   `cfma_stage2_elim_left`, `cfma_stage2_min_errorCov_eq`, `cfma_stage2_min_errorCov_det`).
3. **Kronecker time-extension block-diagonal reduction**:
   unconstrained block-matrix minimization collapse onto `1 ⊗ₖ (R₀ * S⁻¹)`
   (`det_schur_pow_le_det_linearEstimatorErrorCov_kronecker`), and exact block-length
   normalization of the two-user CFMA-SCS Stage-1 and Stage-2 rate formulas
   (`cfma_stage1_block_rate_eq`, `cfma_stage2_block_rate_eq`).
4. **Non-vacuous `2 × 2` MIMO CFMA-SCS witness**:
   an internal (`private`) witness jointly exercising Stage-1 Schur reduction, strict
   Loewner/determinant gap over `W = 0`, and `2`-block Kronecker invariance.

## Main declarations

* `PaperLib.Matrix.det_mul_det_schur`, `PaperLib.Matrix.PosDef.fromBlocks_of_schur_complement₁₁`,
  `PaperLib.Matrix.mul_conjTranspose_sub_mul_inv_mul`,
  `PaperLib.Matrix.mul_conjTranspose_sub_mul_one_add_inv_mul`,
  `PaperLib.Matrix.sum_mul_conjTranspose_sub_inv_smul`,
  `PaperLib.Matrix.PosDef.one_add_sum_mul_conjTranspose_sub_inv_smul`
* `PaperLib.InformationTheory.linearEstimatorErrorCov`,
  `PaperLib.InformationTheory.linearEstimatorErrorCov_def`,
  `PaperLib.InformationTheory.linearEstimatorErrorCov_zero`,
  `PaperLib.InformationTheory.linearEstimatorErrorCov_zero_cross`,
  `PaperLib.InformationTheory.linearEstimatorErrorCov_opt`,
  `PaperLib.InformationTheory.linearEstimatorErrorCov_one_kronecker`,
  `PaperLib.InformationTheory.linearEstimatorErrorCov_eq_schur_add`,
  `PaperLib.InformationTheory.schur_le_linearEstimatorErrorCov`,
  `PaperLib.InformationTheory.det_schur_le_det_linearEstimatorErrorCov`,
  `PaperLib.InformationTheory.half_log_det_linearEstimatorErrorCov_le`
* `PaperLib.InformationTheory.cfmaStage2ErrorCov`,
  `PaperLib.InformationTheory.cfmaStage2ErrorCov_def`,
  `PaperLib.InformationTheory.cfmaStage2ErrorCov_apply`,
  `PaperLib.InformationTheory.cfmaStage2ErrorCov_zero_cancel`,
  `PaperLib.InformationTheory.cfma_stage1_errorCov_eq`,
  `PaperLib.InformationTheory.cfma_stage1_errorCov_schur_det`,
  `PaperLib.InformationTheory.cfma_stage2_elim_left`,
  `PaperLib.InformationTheory.cfma_stage2_min_errorCov_eq`,
  `PaperLib.InformationTheory.cfma_stage2_min_errorCov_det`
* `PaperLib.InformationTheory.det_schur_pow_le_det_linearEstimatorErrorCov_kronecker`,
  `PaperLib.InformationTheory.cfma_stage1_block_rate_eq`,
  `PaperLib.InformationTheory.cfma_stage2_block_rate_eq`

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012.
* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  2006.
* B. Nazer and M. Gastpar, "Compute-and-Forward: Harnessing Interference through Structured
  Codes," *IEEE Trans. Inf. Theory* 57(10), 6463–6486, 2011 (arXiv:0908.2119).
-/

public section

open scoped ComplexOrder Kronecker MatrixOrder

/-! ### 1. Matrix Schur-Complement, Woodbury, and Projection Bridges -/

namespace PaperLib.Matrix

open _root_.Matrix

section SchurWoodbury

variable {ι m n r t R 𝕜 : Type*}

/-- **Dual Schur-complement determinant swap**: over any commutative ring `R`, when both diagonal
blocks `A` and `D` are invertible, `A.det * (D - C * A⁻¹ * B).det = D.det * (A - B * D⁻¹ * C).det`.
-/
theorem det_mul_det_schur [CommRing R] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A : Matrix m m R} (B : Matrix m n R) (C : Matrix n m R) {D : Matrix n n R}
    (hA : IsUnit A) (hD : IsUnit D) :
    A.det * (D - C * A⁻¹ * B).det = D.det * (A - B * D⁻¹ * C).det := by
  let _ : Invertible A := hA.invertible
  let _ : Invertible D := hD.invertible
  have h1 := det_fromBlocks₁₁ A B C D
  have h2 := det_fromBlocks₂₂ A B C D
  simp only [invOf_eq_nonsing_inv] at h1 h2
  exact h1.symm.trans h2

private lemma isHermitian_conjTranspose_mul_hermitian_mul [Ring R] [StarRing R]
    [Fintype m] {A : Matrix m m R} (hA : A.IsHermitian) (B : Matrix m n R) :
    (Bᴴ * A * B).IsHermitian := by
  rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hA.eq,
    _root_.Matrix.mul_assoc]

/-- **Symmetric positive-definiteness transfer for block Schur complements**: if `A` and its Schur
complement `D - Bᴴ * A⁻¹ * B` are positive definite over `[RCLike 𝕜]`, then `fromBlocks A B Bᴴ D`,
`D`, and the reverse Schur complement `A - B * D⁻¹ * Bᴴ` are all positive definite. -/
theorem PosDef.fromBlocks_of_schur_complement₁₁ [RCLike 𝕜] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : Matrix m m 𝕜} {B : Matrix m n 𝕜} {D : Matrix n n 𝕜}
    (hA : A.PosDef) (hS : (D - Bᴴ * A⁻¹ * B).PosDef) :
    (fromBlocks A B Bᴴ D).PosDef ∧ D.PosDef ∧ (A - B * D⁻¹ * Bᴴ).PosDef := by
  have hBA : (Bᴴ * A⁻¹ * B).IsHermitian :=
    isHermitian_conjTranspose_mul_hermitian_mul hA.inv.isHermitian B
  have hD_herm : D.IsHermitian := by
    have hsum : D = (D - Bᴴ * A⁻¹ * B) + Bᴴ * A⁻¹ * B := (sub_add_cancel _ _).symm
    rw [hsum]
    exact hS.isHermitian.add hBA
  have hHerm : (fromBlocks A B Bᴴ D).IsHermitian := by
    rw [IsHermitian, fromBlocks_conjTranspose, hA.isHermitian.eq, conjTranspose_conjTranspose,
      hD_herm.eq]
  have hAinv_herm : (A⁻¹).IsHermitian := hA.inv.isHermitian
  have hAdet : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA.isUnit
  have hBlock : (fromBlocks A B Bᴴ D).PosDef := by
    refine posDef_iff_dotProduct_mulVec.mpr ⟨hHerm, fun z hz ↦ ?_⟩
    let x : m → 𝕜 := z ∘ Sum.inl
    let y : n → 𝕜 := z ∘ Sum.inr
    have hz_elim : z = Sum.elim x y := by
      ext (i | j) <;> rfl
    let u : m → 𝕜 := x + A⁻¹ *ᵥ (B *ᵥ y)
    have hmul_u : A *ᵥ u = A *ᵥ x + B *ᵥ y := by
      rw [mulVec_add, mulVec_mulVec, mul_nonsing_inv _ hAdet, one_mulVec]
    have hquad :
        star z ⬝ᵥ (fromBlocks A B Bᴴ D *ᵥ z) =
          star u ⬝ᵥ (A *ᵥ u) + star y ⬝ᵥ ((D - Bᴴ * A⁻¹ * B) *ᵥ y) := by
      have hdot_elim : ∀ (a₁ b₁ : m → 𝕜) (a₂ b₂ : n → 𝕜),
          Sum.elim a₁ a₂ ⬝ᵥ Sum.elim b₁ b₂ = a₁ ⬝ᵥ b₁ + a₂ ⬝ᵥ b₂ := by
        intro a₁ b₁ a₂ b₂
        simp [dotProduct, Fintype.sum_sum_type]
      have hmul_block : fromBlocks A B Bᴴ D *ᵥ Sum.elim x y =
          Sum.elim (A *ᵥ x + B *ᵥ y) (Bᴴ *ᵥ x + D *ᵥ y) := by
        simp [fromBlocks_mulVec]
      have hstar_block : star (Sum.elim x y) = Sum.elim (star x) (star y) := by
        ext (i | j) <;> rfl
      rw [hz_elim, hmul_block, hstar_block, hdot_elim]
      have h1 : star u ⬝ᵥ (A *ᵥ u) =
          star x ⬝ᵥ (A *ᵥ x + B *ᵥ y) + star y ⬝ᵥ (Bᴴ *ᵥ x) +
            star y ⬝ᵥ ((Bᴴ * A⁻¹ * B) *ᵥ y) := by
        have hstar_u : star u = star x + star y ᵥ* (Bᴴ * A⁻¹) := by
          ext i
          simp only [u, Pi.add_apply, Pi.star_apply, star_add]
          congr 1
          have hsm := congrFun (star_mulVec (A⁻¹ * B) y) i
          simpa [mulVec_mulVec, conjTranspose_mul, hAinv_herm.eq, _root_.Matrix.mul_assoc] using hsm
        rw [hstar_u, hmul_u, add_dotProduct, dotProduct_add, dotProduct_add]
        have hcross : (star y ᵥ* (Bᴴ * A⁻¹)) ⬝ᵥ (A *ᵥ x) = star y ⬝ᵥ (Bᴴ *ᵥ x) := by
          rw [dotProduct_mulVec, vecMul_vecMul, _root_.Matrix.mul_assoc,
            nonsing_inv_mul _ hAdet, _root_.Matrix.mul_one, ← dotProduct_mulVec]
        have hquad_y : (star y ᵥ* (Bᴴ * A⁻¹)) ⬝ᵥ (B *ᵥ y) =
            star y ⬝ᵥ ((Bᴴ * A⁻¹ * B) *ᵥ y) := by
          rw [dotProduct_mulVec, vecMul_vecMul, ← dotProduct_mulVec]
        rw [hcross, hquad_y]
        abel
      rw [sub_mulVec, dotProduct_sub, _root_.Matrix.mul_assoc, h1]
      simp only [_root_.Matrix.mul_assoc, dotProduct_add]
      abel
    rw [hquad]
    by_cases hy : y = 0
    · have hx : x ≠ 0 := by
        intro hx0
        apply hz
        rw [hz_elim, hx0, hy]
        ext (i | j) <;> rfl
      have hu : u ≠ 0 := by simpa [u, hy] using hx
      simpa [u, hy] using hA.dotProduct_mulVec_pos hu
    · exact add_pos_of_nonneg_of_pos (hA.posSemidef.dotProduct_mulVec_nonneg u)
        (hS.dotProduct_mulVec_pos hy)
  have hD : D.PosDef := hBlock.submatrix Sum.inr_injective
  have hDdet : IsUnit D.det := (isUnit_iff_isUnit_det D).mp hD.isUnit
  have hRev_herm : (A - B * D⁻¹ * Bᴴ).IsHermitian :=
    hA.isHermitian.sub (by
      rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
        hD.inv.isHermitian.eq, _root_.Matrix.mul_assoc])
  have hRev : (A - B * D⁻¹ * Bᴴ).PosDef := by
    refine posDef_iff_dotProduct_mulVec.mpr ⟨hRev_herm, fun x hx ↦ ?_⟩
    let z : m ⊕ n → 𝕜 := Sum.elim x (- (D⁻¹ *ᵥ (Bᴴ *ᵥ x)))
    have hz : z ≠ 0 := by
      intro hz0
      apply hx
      ext i
      exact congrFun hz0 (Sum.inl i)
    have hval : star z ⬝ᵥ (fromBlocks A B Bᴴ D *ᵥ z) =
        star x ⬝ᵥ ((A - B * D⁻¹ * Bᴴ) *ᵥ x) := by
      have hsub_z : Bᴴ *ᵥ x + D *ᵥ (-(D⁻¹ *ᵥ (Bᴴ *ᵥ x))) = 0 := by
        rw [mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ hDdet, one_mulVec, add_neg_cancel]
      have hmul_z : fromBlocks A B Bᴴ D *ᵥ z =
          Sum.elim (A *ᵥ x + B *ᵥ (-(D⁻¹ *ᵥ (Bᴴ *ᵥ x)))) 0 := by
        rw [fromBlocks_mulVec]
        congr 1
      have hstar_z : star z = Sum.elim (star x) (star (-(D⁻¹ *ᵥ (Bᴴ *ᵥ x)))) := by
        ext (i | j) <;> rfl
      have hdot_elim : ∀ (a₁ b₁ : m → 𝕜) (a₂ b₂ : n → 𝕜),
          Sum.elim a₁ a₂ ⬝ᵥ Sum.elim b₁ b₂ = a₁ ⬝ᵥ b₁ + a₂ ⬝ᵥ b₂ := by
        intro a₁ b₁ a₂ b₂
        simp [dotProduct, Fintype.sum_sum_type]
      rw [hmul_z, hstar_z, hdot_elim, dotProduct_zero, add_zero, mulVec_neg,
        sub_mulVec, dotProduct_sub, mulVec_mulVec, _root_.Matrix.mul_assoc]
      simp [sub_eq_add_neg, _root_.Matrix.mul_assoc]
    rw [← hval]
    exact hBlock.dotProduct_mulVec_pos hz
  exact ⟨hBlock, hD, hRev⟩

/-- **General Woodbury MMSE covariance identity**: for positive-definite `P : Matrix m m 𝕜` and
`N : Matrix r r 𝕜`, and arbitrary linear maps `Q : Matrix t m 𝕜` and `A : Matrix r m 𝕜`,
`Q * P * Qᴴ - (Q * P * Aᴴ) * (N + A * P * Aᴴ)⁻¹ * (A * P * Qᴴ) = Q * (P⁻¹ + Aᴴ * N⁻¹ * A)⁻¹ * Qᴴ`.
-/
theorem mul_conjTranspose_sub_mul_inv_mul [RCLike 𝕜] [Fintype m] [DecidableEq m]
    [Fintype r] [DecidableEq r] {P : Matrix m m 𝕜} {N : Matrix r r 𝕜}
    (hP : P.PosDef) (hN : N.PosDef) (Q : Matrix t m 𝕜) (A : Matrix r m 𝕜) :
    Q * P * Qᴴ - (Q * P * Aᴴ) * (N + A * P * Aᴴ)⁻¹ * (A * P * Qᴴ) =
      Q * (P⁻¹ + Aᴴ * N⁻¹ * A)⁻¹ * Qᴴ := by
  have hPinv : P⁻¹⁻¹ = P := nonsing_inv_nonsing_inv P ((isUnit_iff_isUnit_det P).mp hP.isUnit)
  have hNinv : N⁻¹⁻¹ = N := nonsing_inv_nonsing_inv N ((isUnit_iff_isUnit_det N).mp hN.isUnit)
  have hW : (P⁻¹ + Aᴴ * N⁻¹ * A)⁻¹ = P - P * Aᴴ * (N + A * P * Aᴴ)⁻¹ * A * P := by
    have h := hP.inv.woodbury_inv_eq_sub hN.inv A
    rwa [hPinv, hNinv] at h
  rw [hW]
  simp only [_root_.Matrix.mul_sub, _root_.Matrix.sub_mul, _root_.Matrix.mul_assoc]

/-- Specialization of `PaperLib.Matrix.mul_conjTranspose_sub_mul_inv_mul` with identity signal and
noise covariances `P = 1` and `N = 1`. -/
theorem mul_conjTranspose_sub_mul_one_add_inv_mul [RCLike 𝕜] [Fintype m] [DecidableEq m]
    [Fintype r] [DecidableEq r] (Q : Matrix t m 𝕜) (A : Matrix r m 𝕜) :
    Q * Qᴴ - (Q * Aᴴ) * (1 + A * Aᴴ)⁻¹ * (A * Qᴴ) = Q * (1 + Aᴴ * A)⁻¹ * Qᴴ := by
  simpa using mul_conjTranspose_sub_mul_inv_mul (_root_.Matrix.PosDef.one (n := m) (R := 𝕜))
    (_root_.Matrix.PosDef.one (n := r) (R := 𝕜)) Q A

/-- **Multi-user Gram projection identity**: for any finite index family `v : ι → 𝕜` with
`α := ∑ i, ‖v i‖ ^ 2 ≠ 0` and matrices `A : ι → Matrix r t 𝕜`, writing `R₀ := ∑ i, v i • (A i)ᴴ`,
the difference `(∑ i, A i * (A i)ᴴ) - (α : 𝕜)⁻¹ • (R₀ᴴ * R₀)` equals the sum of squared
projections `∑ i, (A i - (v i / (α : 𝕜)) • R₀ᴴ) * (A i - (v i / (α : 𝕜)) • R₀ᴴ)ᴴ`. -/
theorem sum_mul_conjTranspose_sub_inv_smul [RCLike 𝕜] [Fintype ι] [Fintype t]
    (v : ι → 𝕜) (A : ι → Matrix r t 𝕜) {α : ℝ} (hα_eq : α = ∑ i, ‖v i‖ ^ 2)
    (hα : α ≠ 0) :
    (∑ i, A i * (A i)ᴴ) - ((α : 𝕜)⁻¹ • ((∑ i, v i • (A i)ᴴ)ᴴ * ∑ i, v i • (A i)ᴴ)) =
      ∑ i, (A i - (v i / (α : 𝕜)) • (∑ j, v j • (A j)ᴴ)ᴴ) *
        (A i - (v i / (α : 𝕜)) • (∑ j, v j • (A j)ᴴ)ᴴ)ᴴ := by
  let R₀ : Matrix t r 𝕜 := ∑ i, v i • (A i)ᴴ
  let S₀ : Matrix r t 𝕜 := R₀ᴴ
  have hS₀ : S₀ = ∑ i, star (v i) • A i := by
    dsimp [S₀, R₀]
    simp [conjTranspose_sum, conjTranspose_smul]
  have hαK : (α : 𝕜) ≠ 0 := by simpa [map_eq_zero] using hα
  have hsum_v : (∑ i : ι, (v i / (α : 𝕜)) * (star (v i) / (α : 𝕜))) = (α : 𝕜)⁻¹ := by
    have hnorm : ∀ i, v i * star (v i) = ((‖v i‖ ^ 2 : ℝ) : 𝕜) := fun i ↦ by
      rw [RCLike.star_def, RCLike.mul_conj, RCLike.ofReal_pow]
    calc
      ∑ i : ι, (v i / (α : 𝕜)) * (star (v i) / (α : 𝕜))
          = ∑ i : ι, (v i * star (v i)) * ((α : 𝕜)⁻¹ * (α : 𝕜)⁻¹) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
      _ = (∑ i : ι, v i * star (v i)) * ((α : 𝕜)⁻¹ * (α : 𝕜)⁻¹) := by
            rw [← Finset.sum_mul]
      _ = (α : 𝕜) * ((α : 𝕜)⁻¹ * (α : 𝕜)⁻¹) := by
            simp only [hnorm, ← RCLike.ofReal_sum, ← hα_eq]
      _ = (α : 𝕜)⁻¹ := by
            field_simp
  have hleft :
      ∑ i, A i * ((v i / (α : 𝕜)) • S₀)ᴴ = (α : 𝕜)⁻¹ • (S₀ * R₀) := by
    have hcongr : ∀ i, A i * ((v i / (α : 𝕜)) • S₀)ᴴ =
        (star (v i) / (α : 𝕜)) • (A i * R₀) := fun i ↦ by
      rw [conjTranspose_smul, _root_.Matrix.mul_smul, star_div₀, RCLike.star_def,
        RCLike.conj_ofReal, ← RCLike.star_def]
      simp only [S₀, conjTranspose_conjTranspose]
    simp_rw [hcongr, ← _root_.Matrix.smul_mul]
    rw [← _root_.Matrix.sum_mul]
    rw [show (∑ i, (star (v i) / (α : 𝕜)) • A i) = (α : 𝕜)⁻¹ • S₀ by
      rw [hS₀, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, div_eq_inv_mul, mul_comm]]
  have hright :
      ∑ i, ((v i / (α : 𝕜)) • S₀) * (A i)ᴴ = (α : 𝕜)⁻¹ • (S₀ * R₀) := by
    have hcongr : ∀ i, ((v i / (α : 𝕜)) • S₀) * (A i)ᴴ =
        S₀ * ((v i / (α : 𝕜)) • (A i)ᴴ) := fun i ↦ by
      rw [_root_.Matrix.smul_mul, _root_.Matrix.mul_smul]
    simp_rw [hcongr, ← _root_.Matrix.mul_sum]
    rw [show (∑ i, (v i / (α : 𝕜)) • (A i)ᴴ) = (α : 𝕜)⁻¹ • R₀ by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, div_eq_inv_mul, mul_comm]]
    rw [_root_.Matrix.mul_smul]
  have hsq :
      ∑ i, ((v i / (α : 𝕜)) • S₀) * ((v i / (α : 𝕜)) • S₀)ᴴ =
        (α : 𝕜)⁻¹ • (S₀ * R₀) := by
    have hcongr : ∀ i, ((v i / (α : 𝕜)) • S₀) * ((v i / (α : 𝕜)) • S₀)ᴴ =
        ((v i / (α : 𝕜)) * (star (v i) / (α : 𝕜))) • (S₀ * R₀) := fun i ↦ by
      rw [conjTranspose_smul, star_div₀, RCLike.star_def, RCLike.conj_ofReal,
        _root_.Matrix.smul_mul, _root_.Matrix.mul_smul, smul_smul, ← RCLike.star_def]
      simp only [S₀, conjTranspose_conjTranspose]
    simp_rw [hcongr, ← Finset.sum_smul, hsum_v]
  calc
    (∑ i, A i * (A i)ᴴ) - ((α : 𝕜)⁻¹ • ((∑ i, v i • (A i)ᴴ)ᴴ * ∑ i, v i • (A i)ᴴ))
        = (∑ i, A i * (A i)ᴴ) - ((α : 𝕜)⁻¹ • (S₀ * R₀)) := by rfl
    _ = (∑ i, A i * (A i)ᴴ) - (α : 𝕜)⁻¹ • (S₀ * R₀) - (α : 𝕜)⁻¹ • (S₀ * R₀) +
          (α : 𝕜)⁻¹ • (S₀ * R₀) := by abel
    _ = (∑ i, A i * (A i)ᴴ) -
          (∑ i, A i * ((v i / (α : 𝕜)) • S₀)ᴴ) -
          (∑ i, ((v i / (α : 𝕜)) • S₀) * (A i)ᴴ) +
          (∑ i, ((v i / (α : 𝕜)) • S₀) * ((v i / (α : 𝕜)) • S₀)ᴴ) := by
        rw [hleft, hright, hsq]
    _ = ∑ i, (A i - (v i / (α : 𝕜)) • S₀) *
          (A i - (v i / (α : 𝕜)) • S₀)ᴴ := by
        simp only [conjTranspose_sub, _root_.Matrix.sub_mul, _root_.Matrix.mul_sub,
          Finset.sum_sub_distrib]
        abel

/-- **Multi-user Schur positivity for MIMO MACs**: if `α = ∑ i, ‖v i‖ ^ 2 > 0`, then
`S := 1 + ∑ i, A i * (A i)ᴴ` and the optimal MMSE covariance
`((α : 𝕜) • 1) - R₀ * S⁻¹ * R₀ᴴ` (with `R₀ = ∑ i, v i • (A i)ᴴ`) are both positive definite. -/
theorem PosDef.one_add_sum_mul_conjTranspose_sub_inv_smul [RCLike 𝕜] [Fintype ι] [Fintype r]
    [DecidableEq r] [Fintype t] [DecidableEq t] (v : ι → 𝕜) (A : ι → Matrix r t 𝕜)
    {α : ℝ} (hα_eq : α = ∑ i, ‖v i‖ ^ 2) (hα_pos : 0 < α) :
    let R₀ : Matrix t r 𝕜 := ∑ i, v i • (A i)ᴴ
    let S : Matrix r r 𝕜 := 1 + ∑ i, A i * (A i)ᴴ
    (S - R₀ᴴ * ((α : 𝕜) • (1 : Matrix t t 𝕜))⁻¹ * R₀).PosDef ∧
      S.PosDef ∧ (((α : 𝕜) • (1 : Matrix t t 𝕜)) - R₀ * S⁻¹ * R₀ᴴ).PosDef := by
  intro R₀ S
  have hαK : (0 : 𝕜) < (α : 𝕜) := RCLike.ofReal_pos.2 hα_pos
  have hC₀ : ((α : 𝕜) • (1 : Matrix t t 𝕜)).PosDef := (_root_.Matrix.PosDef.one).smul hαK
  have hinv_C₀ : ((α : 𝕜) • (1 : Matrix t t 𝕜))⁻¹ = (α : 𝕜)⁻¹ • (1 : Matrix t t 𝕜) := by
    refine inv_eq_right_inv ?_
    rw [_root_.Matrix.smul_mul, _root_.Matrix.mul_smul, smul_smul, _root_.Matrix.one_mul,
      mul_inv_cancel₀ hαK.ne', one_smul]
  have hS_schur : S - R₀ᴴ * ((α : 𝕜) • (1 : Matrix t t 𝕜))⁻¹ * R₀ =
      1 + ∑ i, (A i - (v i / (α : 𝕜)) • R₀ᴴ) *
        (A i - (v i / (α : 𝕜)) • R₀ᴴ)ᴴ := by
    rw [hinv_C₀, _root_.Matrix.mul_smul, _root_.Matrix.mul_one, _root_.Matrix.smul_mul,
      sub_eq_add_neg, add_assoc, ← sub_eq_add_neg]
    congr 1
    exact sum_mul_conjTranspose_sub_inv_smul v A hα_eq hα_pos.ne'
  have hSchur₁ : (S - R₀ᴴ * ((α : 𝕜) • (1 : Matrix t t 𝕜))⁻¹ * R₀).PosDef := by
    rw [hS_schur]
    refine _root_.Matrix.PosDef.one.add_posSemidef ?_
    refine Finset.sum_induction (fun i ↦ _) PosSemidef
      (fun _ _ ha hb ↦ ha.add hb) PosSemidef.zero fun i _ ↦
        posSemidef_self_mul_conjTranspose _
  obtain ⟨_, hS_pd, hRev_pd⟩ := PosDef.fromBlocks_of_schur_complement₁₁ hC₀ hSchur₁
  exact ⟨hSchur₁, hS_pd, hRev_pd⟩

end SchurWoodbury

end PaperLib.Matrix

/-! ### 2. Vector MMSE Quadratic Error Covariance & Two-User CFMA-SCS Reductions -/

namespace PaperLib.InformationTheory

open _root_.Matrix PaperLib.Matrix

section LinearEstimatorMMSE

variable {𝕜 t r : Type*}

/-- **Quadratic error covariance of a linear estimator**: for target covariance `C₀`,
target-observation cross-covariance `R₀`, observation covariance `S`, and linear equalizer `W`,
`linearEstimatorErrorCov C₀ R₀ S W = C₀ + W * S * Wᴴ - R₀ * Wᴴ - W * R₀ᴴ`. -/
def linearEstimatorErrorCov [CommRing 𝕜] [StarRing 𝕜] [Fintype r]
    (C₀ : Matrix t t 𝕜) (R₀ : Matrix t r 𝕜) (S : Matrix r r 𝕜) (W : Matrix t r 𝕜) :
    Matrix t t 𝕜 :=
  C₀ + W * S * Wᴴ - R₀ * Wᴴ - W * R₀ᴴ

/-- Definitional equation for `PaperLib.InformationTheory.linearEstimatorErrorCov`. -/
theorem linearEstimatorErrorCov_def [CommRing 𝕜] [StarRing 𝕜] [Fintype r]
    (C₀ : Matrix t t 𝕜) (R₀ : Matrix t r 𝕜) (S : Matrix r r 𝕜) (W : Matrix t r 𝕜) :
    linearEstimatorErrorCov C₀ R₀ S W = C₀ + W * S * Wᴴ - R₀ * Wᴴ - W * R₀ᴴ := by
  rfl

/-- Entrywise evaluation of `PaperLib.InformationTheory.linearEstimatorErrorCov`. -/
@[simp, grind =]
theorem linearEstimatorErrorCov_apply [CommRing 𝕜] [StarRing 𝕜] [Fintype r]
    (C₀ : Matrix t t 𝕜) (R₀ : Matrix t r 𝕜) (S : Matrix r r 𝕜) (W : Matrix t r 𝕜) (i j : t) :
    linearEstimatorErrorCov C₀ R₀ S W i j = (C₀ + W * S * Wᴴ - R₀ * Wᴴ - W * R₀ᴴ) i j := by
  rfl

/-- Evaluating `linearEstimatorErrorCov` at the zero equalizer `W = 0` yields `C₀`. -/
@[simp, grind =]
theorem linearEstimatorErrorCov_zero [CommRing 𝕜] [StarRing 𝕜] [Fintype r]
    (C₀ : Matrix t t 𝕜) (R₀ : Matrix t r 𝕜) (S : Matrix r r 𝕜) :
    linearEstimatorErrorCov C₀ R₀ S 0 = C₀ := by
  simp [linearEstimatorErrorCov]

/-- Evaluating `linearEstimatorErrorCov` with zero cross-covariance `R₀ = 0` yields
`C₀ + W * S * Wᴴ`. -/
@[simp, grind =]
theorem linearEstimatorErrorCov_zero_cross [CommRing 𝕜] [StarRing 𝕜] [Fintype r]
    (C₀ : Matrix t t 𝕜) (S : Matrix r r 𝕜) (W : Matrix t r 𝕜) :
    linearEstimatorErrorCov C₀ 0 S W = C₀ + W * S * Wᴴ := by
  simp [linearEstimatorErrorCov]

/-- **Completing the square for matrix linear estimation**: when `S` is Hermitian and a unit,
`linearEstimatorErrorCov C₀ R₀ S W = (C₀ - R₀ * S⁻¹ * R₀ᴴ) + (W - R₀ * S⁻¹) * S * (W - R₀ * S⁻¹)ᴴ`.
-/
theorem linearEstimatorErrorCov_eq_schur_add [CommRing 𝕜] [StarRing 𝕜]
    [Fintype r] [DecidableEq r]
    (C₀ : Matrix t t 𝕜) (R₀ : Matrix t r 𝕜) {S : Matrix r r 𝕜}
    (hS : S.IsHermitian) (hu : IsUnit S) (W : Matrix t r 𝕜) :
    linearEstimatorErrorCov C₀ R₀ S W =
      (C₀ - R₀ * S⁻¹ * R₀ᴴ) + (W - R₀ * S⁻¹) * S * (W - R₀ * S⁻¹)ᴴ := by
  have hSdet : IsUnit S.det := (isUnit_iff_isUnit_det S).mp hu
  have hSinv_herm : (S⁻¹).IsHermitian := by
    rw [IsHermitian, conjTranspose_nonsing_inv, hS.eq]
  have h1 : R₀ * S⁻¹ * S = R₀ := by
    rw [_root_.Matrix.mul_assoc, nonsing_inv_mul _ hSdet, _root_.Matrix.mul_one]
  have h2 : S * (S⁻¹)ᴴ * R₀ᴴ = R₀ᴴ := by
    rw [hSinv_herm.eq, mul_nonsing_inv _ hSdet, _root_.Matrix.one_mul]
  rw [linearEstimatorErrorCov]
  simp only [conjTranspose_sub, conjTranspose_mul, _root_.Matrix.sub_mul, _root_.Matrix.mul_sub]
  rw [h1, _root_.Matrix.mul_assoc W S ((S⁻¹)ᴴ * R₀ᴴ), ← _root_.Matrix.mul_assoc S (S⁻¹)ᴴ R₀ᴴ, h2,
    hSinv_herm.eq, _root_.Matrix.mul_assoc R₀ S⁻¹ R₀ᴴ]
  abel

/-- Evaluating `linearEstimatorErrorCov` at the MMSE equalizer `W = R₀ * S⁻¹` yields the Schur
complement `C₀ - R₀ * S⁻¹ * R₀ᴴ`. -/
@[grind =]
theorem linearEstimatorErrorCov_opt [CommRing 𝕜] [StarRing 𝕜] [Fintype r]
    [DecidableEq r] (C₀ : Matrix t t 𝕜) (R₀ : Matrix t r 𝕜) {S : Matrix r r 𝕜}
    (hS : S.IsHermitian) (hu : IsUnit S) :
    linearEstimatorErrorCov C₀ R₀ S (R₀ * S⁻¹) = C₀ - R₀ * S⁻¹ * R₀ᴴ := by
  rw [linearEstimatorErrorCov_eq_schur_add C₀ R₀ hS hu (R₀ * S⁻¹), sub_self,
    _root_.Matrix.zero_mul, _root_.Matrix.zero_mul, add_zero]

/-- **Loewner-order MMSE optimality**: over `[RCLike 𝕜]`, when `S` is positive definite,
`C₀ - R₀ * S⁻¹ * R₀ᴴ ≤ linearEstimatorErrorCov C₀ R₀ S W` for every linear equalizer `W`. -/
theorem schur_le_linearEstimatorErrorCov [RCLike 𝕜] [Fintype r] [DecidableEq r]
    (C₀ : Matrix t t 𝕜) (R₀ : Matrix t r 𝕜) {S : Matrix r r 𝕜} (hS : S.PosDef)
    (W : Matrix t r 𝕜) :
    C₀ - R₀ * S⁻¹ * R₀ᴴ ≤ linearEstimatorErrorCov C₀ R₀ S W := by
  rw [linearEstimatorErrorCov_eq_schur_add C₀ R₀ hS.isHermitian hS.isUnit W,
    _root_.Matrix.le_iff, add_sub_cancel_left]
  exact hS.posSemidef.mul_mul_conjTranspose_same (W - R₀ * S⁻¹)

/-- **Determinant MMSE optimality**: when `S` is positive definite and the Schur complement
`C₀ - R₀ * S⁻¹ * R₀ᴴ` is positive semidefinite, `(C₀ - R₀ * S⁻¹ * R₀ᴴ).det ≤
(linearEstimatorErrorCov C₀ R₀ S W).det` for every linear equalizer `W`. -/
theorem det_schur_le_det_linearEstimatorErrorCov [RCLike 𝕜] [Fintype t] [DecidableEq t]
    [Fintype r] [DecidableEq r] (C₀ : Matrix t t 𝕜) (R₀ : Matrix t r 𝕜) {S : Matrix r r 𝕜}
    (hS : S.PosDef) (hSchur : (C₀ - R₀ * S⁻¹ * R₀ᴴ).PosSemidef) (W : Matrix t r 𝕜) :
    (C₀ - R₀ * S⁻¹ * R₀ᴴ).det ≤ (linearEstimatorErrorCov C₀ R₀ S W).det := by
  rw [linearEstimatorErrorCov_eq_schur_add C₀ R₀ hS.isHermitian hS.isUnit W]
  exact hSchur.det_le_det_add (hS.posSemidef.mul_mul_conjTranspose_same (W - R₀ * S⁻¹))

/-- **Log-determinant rate optimality over `ℝ`**: when `S` and `C₀ - R₀ * S⁻¹ * R₀ᴴ` are
positive definite and `0 < c`, the MMSE equalizer `R₀ * S⁻¹` maximizes
`(1 / 2) * Real.log (c / (linearEstimatorErrorCov C₀ R₀ S W).det)`. -/
theorem half_log_det_linearEstimatorErrorCov_le [Fintype t] [DecidableEq t]
    [Fintype r] [DecidableEq r] (C₀ : Matrix t t ℝ) (R₀ : Matrix t r ℝ) {S : Matrix r r ℝ}
    (hS : S.PosDef) (hSchur : (C₀ - R₀ * S⁻¹ * R₀ᴴ).PosDef) {c : ℝ} (hc : 0 < c)
    (W : Matrix t r ℝ) :
    (1 / 2 : ℝ) * Real.log (c / (linearEstimatorErrorCov C₀ R₀ S W).det) ≤
      (1 / 2 : ℝ) * Real.log (c / (C₀ - R₀ * S⁻¹ * R₀ᴴ).det) := by
  have hdet_pos : 0 < (C₀ - R₀ * S⁻¹ * R₀ᴴ).det := hSchur.det_pos
  have hdet_le : (C₀ - R₀ * S⁻¹ * R₀ᴴ).det ≤ (linearEstimatorErrorCov C₀ R₀ S W).det :=
    det_schur_le_det_linearEstimatorErrorCov C₀ R₀ hS hSchur.posSemidef W
  have hW_pos : 0 < (linearEstimatorErrorCov C₀ R₀ S W).det := lt_of_lt_of_le hdet_pos hdet_le
  refine mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hc hW_pos) ?_) (by norm_num)
  exact div_le_div_of_nonneg_left hc.le hdet_pos hdet_le

end LinearEstimatorMMSE

section TwoUserCFMASCS

variable {𝕜 r t : Type*}

/-- **Two-user CFMA-SCS Stage-1 error covariance identity**: the sum-of-squares effective noise
covariance `(c₁ • 1 - W * A₁) * (c₁ • 1 - W * A₁)ᴴ + (c₂ • 1 - W * A₂) * (c₂ • 1 - W * A₂)ᴴ +
W * Wᴴ` equals `linearEstimatorErrorCov C₁ R₁ S W` with `C₁ = (‖c₁‖^2 + ‖c₂‖^2) • 1`,
`R₁ = c₁ • A₁ᴴ + c₂ • A₂ᴴ`, and `S = 1 + A₁ * A₁ᴴ + A₂ * A₂ᴴ`. -/
theorem cfma_stage1_errorCov_eq [RCLike 𝕜] [Fintype r] [Fintype t] [DecidableEq t] [DecidableEq r]
    (A₁ A₂ : Matrix r t 𝕜) (c₁ c₂ : 𝕜) (W : Matrix t r 𝕜) :
    (c₁ • (1 : Matrix t t 𝕜) - W * A₁) * (c₁ • (1 : Matrix t t 𝕜) - W * A₁)ᴴ +
        (c₂ • (1 : Matrix t t 𝕜) - W * A₂) * (c₂ • (1 : Matrix t t 𝕜) - W * A₂)ᴴ +
        W * Wᴴ =
      linearEstimatorErrorCov
        (((‖c₁‖ ^ 2 + ‖c₂‖ ^ 2 : ℝ) : 𝕜) • (1 : Matrix t t 𝕜))
        (c₁ • A₁ᴴ + c₂ • A₂ᴴ)
        (1 + A₁ * A₁ᴴ + A₂ * A₂ᴴ)
        W := by
  have hc_sq : ∀ c : 𝕜, star c * c = ((‖c‖ ^ 2 : ℝ) : 𝕜) := fun c ↦ by
    rw [RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_pow]
  rw [linearEstimatorErrorCov]
  simp only [conjTranspose_sub, conjTranspose_add, conjTranspose_smul, conjTranspose_one,
    conjTranspose_mul, conjTranspose_conjTranspose, _root_.Matrix.sub_mul, _root_.Matrix.mul_sub,
    _root_.Matrix.add_mul, _root_.Matrix.mul_add, _root_.Matrix.smul_mul, _root_.Matrix.mul_smul,
    _root_.Matrix.one_mul, _root_.Matrix.mul_one, smul_sub, smul_smul, hc_sq, RCLike.ofReal_add,
    add_smul, _root_.Matrix.mul_assoc]
  abel

/-- **Two-user CFMA-SCS Stage-1 MMSE Schur-complement determinant reduction**: for any
`A₁ A₂ : Matrix r t 𝕜` and `c₁ c₂ : 𝕜`, letting `S = 1 + A₁ * A₁ᴴ + A₂ * A₂ᴴ`,
`R₁ = c₁ • A₁ᴴ + c₂ • A₂ᴴ`, `C₁ = (‖c₁‖^2 + ‖c₂‖^2) • 1`, and
`M = C₁ + (c₁ • A₂ - c₂ • A₁)ᴴ * (c₁ • A₂ - c₂ • A₁)`:
1. `S.PosDef`, `M.PosSemidef`, and `(C₁ - R₁ * S⁻¹ * R₁ᴴ).PosSemidef`;
2. `C₁ - R₁ * S⁻¹ * R₁ᴴ ≤ linearEstimatorErrorCov C₁ R₁ S W` and
   `(C₁ - R₁ * S⁻¹ * R₁ᴴ).det ≤ (linearEstimatorErrorCov C₁ R₁ S W).det` for all `W`;
3. `(C₁ - R₁ * S⁻¹ * R₁ᴴ).det * S.det = M.det` unconditionally. -/
theorem cfma_stage1_errorCov_schur_det [RCLike 𝕜] [Fintype r] [DecidableEq r]
    [Fintype t] [DecidableEq t] (A₁ A₂ : Matrix r t 𝕜) (c₁ c₂ : 𝕜) :
    let S : Matrix r r 𝕜 := 1 + A₁ * A₁ᴴ + A₂ * A₂ᴴ
    let R₁ : Matrix t r 𝕜 := c₁ • A₁ᴴ + c₂ • A₂ᴴ
    let C₁ : Matrix t t 𝕜 := ((‖c₁‖ ^ 2 + ‖c₂‖ ^ 2 : ℝ) : 𝕜) • (1 : Matrix t t 𝕜)
    let M : Matrix t t 𝕜 := C₁ + (c₁ • A₂ - c₂ • A₁)ᴴ * (c₁ • A₂ - c₂ • A₁)
    S.PosDef ∧ M.PosSemidef ∧ (C₁ - R₁ * S⁻¹ * R₁ᴴ).PosSemidef ∧
      (∀ W, C₁ - R₁ * S⁻¹ * R₁ᴴ ≤ linearEstimatorErrorCov C₁ R₁ S W ∧
        (C₁ - R₁ * S⁻¹ * R₁ᴴ).det ≤ (linearEstimatorErrorCov C₁ R₁ S W).det) ∧
      (C₁ - R₁ * S⁻¹ * R₁ᴴ).det * S.det = M.det := by
  intro S R₁ C₁ M
  have hS : S.PosDef := by
    have h12 : (A₁ * A₁ᴴ + A₂ * A₂ᴴ).PosSemidef :=
      (posSemidef_self_mul_conjTranspose A₁).add (posSemidef_self_mul_conjTranspose A₂)
    simpa [S, add_assoc] using _root_.Matrix.PosDef.one.add_posSemidef h12
  have hM : M.PosSemidef := by
    have hC₁ : C₁.PosSemidef :=
      PosSemidef.one.smul (RCLike.ofReal_nonneg.2 (by positivity))
    exact hC₁.add (posSemidef_conjTranspose_mul_self _)
  by_cases hα : ‖c₁‖ ^ 2 + ‖c₂‖ ^ 2 = 0
  · have hc₁ : c₁ = 0 := by
      have hsq : ‖c₁‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖c₁‖, sq_nonneg ‖c₂‖]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hc₂ : c₂ = 0 := by
      have hsq : ‖c₂‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖c₁‖, sq_nonneg ‖c₂‖]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hC₁0 : C₁ = 0 := by simp [C₁, hα]
    have hR₁0 : R₁ = 0 := by simp [R₁, hc₁, hc₂]
    have hM0 : M = 0 := by simp [M, hC₁0, hc₁, hc₂]
    have hSchur0 : (C₁ - R₁ * S⁻¹ * R₁ᴴ) = 0 := by simp [hC₁0, hR₁0]
    refine ⟨hS, hM, by rw [hSchur0]; exact PosSemidef.zero, fun W ↦ ?_, ?_⟩
    · exact ⟨schur_le_linearEstimatorErrorCov C₁ R₁ hS W,
        det_schur_le_det_linearEstimatorErrorCov C₁ R₁ hS
          (by rw [hSchur0]; exact PosSemidef.zero) W⟩
    · simp only [hSchur0, hM0]
      by_cases ht : IsEmpty t
      · have hA1 : A₁ * A₁ᴴ = 0 := by ext i j; simp [_root_.Matrix.mul_apply]
        have hA2 : A₂ * A₂ᴴ = 0 := by ext i j; simp [_root_.Matrix.mul_apply]
        simp [S, hA1, hA2, det_isEmpty]
      · have hne : Nonempty t := not_isEmpty_iff.mp ht
        simp
  · have hα_pos : 0 < ‖c₁‖ ^ 2 + ‖c₂‖ ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hα)
    let v : Fin 2 → 𝕜 := ![c₁, c₂]
    let As : Fin 2 → Matrix r t 𝕜 := ![A₁, A₂]
    have hα_eq : ‖c₁‖ ^ 2 + ‖c₂‖ ^ 2 = ∑ i : Fin 2, ‖v i‖ ^ 2 := by
      simp [v, Fin.sum_univ_two]
    have hR_eq : R₁ = ∑ i : Fin 2, v i • (As i)ᴴ := by
      simp [R₁, v, As, Fin.sum_univ_two]
    have hS_eq : S = 1 + ∑ i : Fin 2, As i * (As i)ᴴ := by
      simp [S, As, Fin.sum_univ_two, add_assoc]
    obtain ⟨hSchur₁, _, hSchur₂⟩ :=
      PaperLib.Matrix.PosDef.one_add_sum_mul_conjTranspose_sub_inv_smul v As hα_eq hα_pos
    rw [← hR_eq, ← hS_eq] at hSchur₁ hSchur₂
    change (S - R₁ᴴ * C₁⁻¹ * R₁).PosDef at hSchur₁
    change (C₁ - R₁ * S⁻¹ * R₁ᴴ).PosDef at hSchur₂
    have hC₁_pd : C₁.PosDef := _root_.Matrix.PosDef.one.smul (RCLike.ofReal_pos.2 hα_pos)
    let D := c₁ • A₂ - c₂ • A₁
    have hLag : ((‖c₁‖ ^ 2 + ‖c₂‖ ^ 2 : ℝ) : 𝕜) • (A₁ * A₁ᴴ + A₂ * A₂ᴴ) - R₁ᴴ * R₁ = D * Dᴴ := by
      have hnorm : ∀ z : 𝕜, star z * z = ((‖z‖ ^ 2 : ℝ) : 𝕜) := fun z ↦ by
        rw [RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_pow]
      have hnorm' : ∀ z : 𝕜, z * star z = ((‖z‖ ^ 2 : ℝ) : 𝕜) := fun z ↦ by
        rw [RCLike.star_def, RCLike.mul_conj, RCLike.ofReal_pow]
      dsimp only [R₁, D]
      ext i j
      simp only [_root_.Matrix.sub_apply, _root_.Matrix.add_apply, _root_.Matrix.smul_apply,
        smul_eq_mul, _root_.Matrix.mul_apply, conjTranspose_apply, star_add, star_sub, star_mul,
        star_star, RCLike.ofReal_add, ← hnorm c₁, ← hnorm c₂, mul_sub, sub_mul, mul_add, add_mul,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
      simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    have hS_schur_eq : S - R₁ᴴ * C₁⁻¹ * R₁ =
        1 + ((‖c₁‖ ^ 2 + ‖c₂‖ ^ 2 : ℝ) : 𝕜)⁻¹ • (D * Dᴴ) := by
      have hinvC₁ : C₁⁻¹ = ((‖c₁‖ ^ 2 + ‖c₂‖ ^ 2 : ℝ) : 𝕜)⁻¹ • (1 : Matrix t t 𝕜) := by
        refine inv_eq_right_inv ?_
        dsimp only [C₁]
        rw [_root_.Matrix.smul_mul, _root_.Matrix.mul_smul, smul_smul, _root_.Matrix.one_mul,
          mul_inv_cancel₀ (RCLike.ofReal_ne_zero.2 hα), one_smul]
      rw [hinvC₁, _root_.Matrix.mul_smul, _root_.Matrix.mul_one, _root_.Matrix.smul_mul, ← hLag,
        smul_sub, smul_smul, inv_mul_cancel₀ (RCLike.ofReal_ne_zero.2 hα), one_smul]
      dsimp only [S]
      abel
    have hDetSwap : (C₁ - R₁ * S⁻¹ * R₁ᴴ).det * S.det =
        C₁.det * (S - R₁ᴴ * C₁⁻¹ * R₁).det := by
      rw [mul_comm]
      exact (det_mul_det_schur R₁ R₁ᴴ hC₁_pd.isUnit hS.isUnit).symm
    have hSyl : (S - R₁ᴴ * C₁⁻¹ * R₁).det =
        (1 + ((‖c₁‖ ^ 2 + ‖c₂‖ ^ 2 : ℝ) : 𝕜)⁻¹ • (Dᴴ * D)).det := by
      rw [hS_schur_eq]
      have hmul : ((‖c₁‖ ^ 2 + ‖c₂‖ ^ 2 : ℝ) : 𝕜)⁻¹ • (D * Dᴴ) =
          ((((‖c₁‖ ^ 2 + ‖c₂‖ ^ 2 : ℝ) : 𝕜)⁻¹ • D) * Dᴴ) := (_root_.Matrix.smul_mul _ _ _).symm
      have hmul' : ((‖c₁‖ ^ 2 + ‖c₂‖ ^ 2 : ℝ) : 𝕜)⁻¹ • (Dᴴ * D) =
          (Dᴴ * (((‖c₁‖ ^ 2 + ‖c₂‖ ^ 2 : ℝ) : 𝕜)⁻¹ • D)) := (_root_.Matrix.mul_smul _ _ _).symm
      rw [hmul, hmul', det_one_add_mul_comm]
    have hC₁_mul : C₁ * (1 + ((‖c₁‖ ^ 2 + ‖c₂‖ ^ 2 : ℝ) : 𝕜)⁻¹ • (Dᴴ * D)) = M := by
      dsimp only [C₁, M, D]
      rw [_root_.Matrix.smul_mul, _root_.Matrix.one_mul, smul_add, smul_smul,
        mul_inv_cancel₀ (RCLike.ofReal_ne_zero.2 hα), one_smul]
    refine ⟨hS, hM, hSchur₂.posSemidef, fun W ↦ ?_, ?_⟩
    · exact ⟨schur_le_linearEstimatorErrorCov C₁ R₁ hS W,
        det_schur_le_det_linearEstimatorErrorCov C₁ R₁ hS hSchur₂.posSemidef W⟩
    · rw [hDetSwap, hSyl, ← det_mul, hC₁_mul]

/-- **Two-user CFMA-SCS Stage-2 error covariance**: the effective noise covariance of the second
linear combination `(b₁, b₂)` after cancelling the first combination `(c₁, c₂)` via cancellation
matrix `L : Matrix t t 𝕜` and equalizer `F : Matrix t r 𝕜`. -/
def cfmaStage2ErrorCov [CommRing 𝕜] [StarRing 𝕜] [Fintype r] [Fintype t] [DecidableEq t]
    (A₁ A₂ : Matrix r t 𝕜) (c₁ c₂ b₁ b₂ : 𝕜) (F : Matrix t r 𝕜) (L : Matrix t t 𝕜) :
    Matrix t t 𝕜 :=
  (b₁ • (1 : Matrix t t 𝕜) - F * A₁ - c₁ • L) *
      (b₁ • (1 : Matrix t t 𝕜) - F * A₁ - c₁ • L)ᴴ +
    (b₂ • (1 : Matrix t t 𝕜) - F * A₂ - c₂ • L) *
      (b₂ • (1 : Matrix t t 𝕜) - F * A₂ - c₂ • L)ᴴ +
    F * Fᴴ

/-- Definitional equation for `PaperLib.InformationTheory.cfmaStage2ErrorCov`. -/
theorem cfmaStage2ErrorCov_def [CommRing 𝕜] [StarRing 𝕜] [Fintype r] [Fintype t] [DecidableEq t]
    (A₁ A₂ : Matrix r t 𝕜) (c₁ c₂ b₁ b₂ : 𝕜) (F : Matrix t r 𝕜) (L : Matrix t t 𝕜) :
    cfmaStage2ErrorCov A₁ A₂ c₁ c₂ b₁ b₂ F L =
      (b₁ • (1 : Matrix t t 𝕜) - F * A₁ - c₁ • L) *
          (b₁ • (1 : Matrix t t 𝕜) - F * A₁ - c₁ • L)ᴴ +
        (b₂ • (1 : Matrix t t 𝕜) - F * A₂ - c₂ • L) *
          (b₂ • (1 : Matrix t t 𝕜) - F * A₂ - c₂ • L)ᴴ +
        F * Fᴴ := by
  rfl

/-- Entrywise evaluation of `PaperLib.InformationTheory.cfmaStage2ErrorCov`. -/
@[simp, grind =]
theorem cfmaStage2ErrorCov_apply [CommRing 𝕜] [StarRing 𝕜] [Fintype r] [Fintype t] [DecidableEq t]
    (A₁ A₂ : Matrix r t 𝕜) (c₁ c₂ b₁ b₂ : 𝕜) (F : Matrix t r 𝕜) (L : Matrix t t 𝕜)
    (i j : t) :
    cfmaStage2ErrorCov A₁ A₂ c₁ c₂ b₁ b₂ F L i j =
      ((b₁ • (1 : Matrix t t 𝕜) - F * A₁ - c₁ • L) *
          (b₁ • (1 : Matrix t t 𝕜) - F * A₁ - c₁ • L)ᴴ +
        (b₂ • (1 : Matrix t t 𝕜) - F * A₂ - c₂ • L) *
          (b₂ • (1 : Matrix t t 𝕜) - F * A₂ - c₂ • L)ᴴ +
        F * Fᴴ) i j := by
  rfl

/-- Evaluating `cfmaStage2ErrorCov` with zero cancellation `L = 0` matches Stage-1 error
covariance for `(b₁, b₂)`. -/
@[simp, grind =]
theorem cfmaStage2ErrorCov_zero_cancel [RCLike 𝕜] [Fintype r] [Fintype t] [DecidableEq t]
    [DecidableEq r] (A₁ A₂ : Matrix r t 𝕜) (c₁ c₂ b₁ b₂ : 𝕜) (F : Matrix t r 𝕜) :
    cfmaStage2ErrorCov A₁ A₂ c₁ c₂ b₁ b₂ F 0 =
      linearEstimatorErrorCov
        (((‖b₁‖ ^ 2 + ‖b₂‖ ^ 2 : ℝ) : 𝕜) • (1 : Matrix t t 𝕜))
        (b₁ • A₁ᴴ + b₂ • A₂ᴴ)
        (1 + A₁ * A₁ᴴ + A₂ * A₂ᴴ)
        F := by
  simpa [cfmaStage2ErrorCov] using cfma_stage1_errorCov_eq A₁ A₂ b₁ b₂ F

/-- **Stage-2 cancellation elimination**: for any `(c₁, c₂) ≠ (0, 0)`, writing
`α := ‖c₁‖^2 + ‖c₂‖^2`, `Δ := c₁ * b₂ - c₂ * b₁`, `D := c₁ • A₂ - c₂ • A₁`, and
`R_L(F) := (b₁ * star c₁ + b₂ * star c₂) • 1 - F * (star c₁ • A₁ + star c₂ • A₂)`,
the optimal cancellation `L*(F) := (α : 𝕜)⁻¹ • R_L(F)` minimizes `cfmaStage2ErrorCov` over `L`
and reduces it to `linearEstimatorErrorCov ((‖Δ‖^2 / α) • 1) ((Δ / α) • Dᴴ) (1 + α⁻¹ • (D * Dᴴ)) F`.
-/
theorem cfma_stage2_elim_left [RCLike 𝕜] [Fintype r] [DecidableEq r] [Fintype t] [DecidableEq t]
    (A₁ A₂ : Matrix r t 𝕜) {c₁ c₂ : 𝕜} (b₁ b₂ : 𝕜)
    (hc : ‖c₁‖ ^ 2 + ‖c₂‖ ^ 2 ≠ 0) (F : Matrix t r 𝕜) :
    let α : ℝ := ‖c₁‖ ^ 2 + ‖c₂‖ ^ 2
    let Δ : 𝕜 := c₁ * b₂ - c₂ * b₁
    let D : Matrix r t 𝕜 := c₁ • A₂ - c₂ • A₁
    let R_L : Matrix t t 𝕜 :=
      (b₁ * star c₁ + b₂ * star c₂) • (1 : Matrix t t 𝕜) - F * (star c₁ • A₁ + star c₂ • A₂)
    let L_opt : Matrix t t 𝕜 := (α : 𝕜)⁻¹ • R_L
    (∀ L, cfmaStage2ErrorCov A₁ A₂ c₁ c₂ b₁ b₂ F L_opt ≤
      cfmaStage2ErrorCov A₁ A₂ c₁ c₂ b₁ b₂ F L) ∧
      cfmaStage2ErrorCov A₁ A₂ c₁ c₂ b₁ b₂ F L_opt =
        linearEstimatorErrorCov
          (((‖Δ‖ ^ 2 / α : ℝ) : 𝕜) • (1 : Matrix t t 𝕜))
          ((Δ / (α : 𝕜)) • Dᴴ)
          (1 + (α : 𝕜)⁻¹ • (D * Dᴴ))
          F := by
  intro α Δ D R_L L_opt
  have hα_pos : 0 < α := lt_of_le_of_ne (by positivity) (Ne.symm hc)
  have hαK : (α : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.2 hc
  let U₁ := b₁ • (1 : Matrix t t 𝕜) - F * A₁
  let U₂ := b₂ • (1 : Matrix t t 𝕜) - F * A₂
  have hnorm : ∀ z : 𝕜, z * star z = ((‖z‖ ^ 2 : ℝ) : 𝕜) := fun z ↦ by
    rw [RCLike.star_def, RCLike.mul_conj, RCLike.ofReal_pow]
  have hnorm' : ∀ z : 𝕜, star z * z = ((‖z‖ ^ 2 : ℝ) : 𝕜) := fun z ↦ by
    rw [RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_pow]
  have hR_L_eq : R_L = U₁ * (star c₁ • (1 : Matrix t t 𝕜)) +
      U₂ * (star c₂ • (1 : Matrix t t 𝕜)) := by
    simp only [R_L, U₁, U₂, _root_.Matrix.mul_smul, _root_.Matrix.mul_one, _root_.Matrix.mul_add,
      smul_sub, smul_smul, add_smul, mul_comm b₁ (star c₁), mul_comm b₂ (star c₂)]
    abel
  have hStage_eq (L : Matrix t t 𝕜) :
      cfmaStage2ErrorCov A₁ A₂ c₁ c₂ b₁ b₂ F L =
        linearEstimatorErrorCov (U₁ * U₁ᴴ + U₂ * U₂ᴴ + F * Fᴴ) R_L
          ((α : 𝕜) • (1 : Matrix t t 𝕜)) L := by
    rw [cfmaStage2ErrorCov, linearEstimatorErrorCov]
    have hL_quad : L * ((α : 𝕜) • (1 : Matrix t t 𝕜)) * Lᴴ =
        (c₁ • L) * (c₁ • L)ᴴ + (c₂ • L) * (c₂ • L)ᴴ := by
      simp only [conjTranspose_smul, _root_.Matrix.mul_add, _root_.Matrix.add_mul,
        _root_.Matrix.smul_mul, _root_.Matrix.mul_smul, _root_.Matrix.mul_one, smul_smul, hnorm',
        RCLike.ofReal_add, add_smul, α]
    have hL_cross₁ : R_L * Lᴴ = U₁ * (c₁ • L)ᴴ + U₂ * (c₂ • L)ᴴ := by
      rw [hR_L_eq]
      simp only [conjTranspose_smul, _root_.Matrix.add_mul, _root_.Matrix.smul_mul,
        _root_.Matrix.mul_smul, _root_.Matrix.mul_one]
    have hL_cross₂ : L * R_Lᴴ = (c₁ • L) * U₁ᴴ + (c₂ • L) * U₂ᴴ := by
      rw [hR_L_eq]
      simp only [conjTranspose_add, conjTranspose_mul, conjTranspose_smul, conjTranspose_one,
        _root_.Matrix.mul_add, _root_.Matrix.mul_smul, _root_.Matrix.smul_mul,
        _root_.Matrix.one_mul, star_star]
    rw [hL_quad, hL_cross₁, hL_cross₂]
    change (U₁ - c₁ • L) * (U₁ - c₁ • L)ᴴ + (U₂ - c₂ • L) * (U₂ - c₂ • L)ᴴ + F * Fᴴ = _
    simp only [conjTranspose_sub, _root_.Matrix.sub_mul, _root_.Matrix.mul_sub]
    abel
  have hS_L : ((α : 𝕜) • (1 : Matrix t t 𝕜)).PosDef :=
    _root_.Matrix.PosDef.one.smul (RCLike.ofReal_pos.2 hα_pos)
  have hinv_S_L : ((α : 𝕜) • (1 : Matrix t t 𝕜))⁻¹ = (α : 𝕜)⁻¹ • (1 : Matrix t t 𝕜) := by
    refine inv_eq_right_inv ?_
    rw [_root_.Matrix.smul_mul, _root_.Matrix.mul_smul, smul_smul, _root_.Matrix.one_mul,
      mul_inv_cancel₀ hαK, one_smul]
  have hLopt_eq : R_L * ((α : 𝕜) • (1 : Matrix t t 𝕜))⁻¹ = L_opt := by
    rw [hinv_S_L, _root_.Matrix.mul_smul, _root_.Matrix.mul_one]
  refine ⟨fun L ↦ ?_, ?_⟩
  · rw [hStage_eq L_opt, hStage_eq L, ← hLopt_eq,
      linearEstimatorErrorCov_opt _ _ hS_L.isHermitian hS_L.isUnit]
    exact schur_le_linearEstimatorErrorCov _ _ hS_L L
  · rw [hStage_eq L_opt, ← hLopt_eq,
      linearEstimatorErrorCov_opt _ _ hS_L.isHermitian hS_L.isUnit, hinv_S_L,
      _root_.Matrix.mul_smul, _root_.Matrix.mul_one, _root_.Matrix.smul_mul]
    have hdiff : U₁ * U₁ᴴ + U₂ * U₂ᴴ - (α : 𝕜)⁻¹ • (R_L * R_Lᴴ) =
        (α : 𝕜)⁻¹ • ((c₁ • U₂ - c₂ • U₁) * (c₁ • U₂ - c₂ • U₁)ᴴ) := by
      have hsc : ((α : 𝕜) • (U₁ * U₁ᴴ + U₂ * U₂ᴴ) - R_L * R_Lᴴ) =
          (c₁ • U₂ - c₂ • U₁) * (c₁ • U₂ - c₂ • U₁)ᴴ := by
        rw [hR_L_eq, _root_.Matrix.mul_smul, _root_.Matrix.mul_one, _root_.Matrix.mul_smul,
          _root_.Matrix.mul_one]
        dsimp only [α]
        ext i j
        simp only [_root_.Matrix.sub_apply, _root_.Matrix.add_apply, _root_.Matrix.smul_apply,
          smul_eq_mul, _root_.Matrix.mul_apply, conjTranspose_apply, star_add, star_sub, star_mul,
          star_star, RCLike.ofReal_add, ← hnorm c₁, ← hnorm c₂, mul_sub, sub_mul, mul_add, add_mul,
          Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
        simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      calc
        U₁ * U₁ᴴ + U₂ * U₂ᴴ - (α : 𝕜)⁻¹ • (R_L * R_Lᴴ)
            = (α : 𝕜)⁻¹ • ((α : 𝕜) • (U₁ * U₁ᴴ + U₂ * U₂ᴴ) - R_L * R_Lᴴ) := by
              rw [smul_sub, smul_smul, inv_mul_cancel₀ hαK, one_smul]
        _ = (α : 𝕜)⁻¹ • ((c₁ • U₂ - c₂ • U₁) * (c₁ • U₂ - c₂ • U₁)ᴴ) := by rw [hsc]
    have hcU : c₁ • U₂ - c₂ • U₁ = Δ • (1 : Matrix t t 𝕜) - F * D := by
      dsimp only [U₁, U₂, Δ, D]
      simp only [smul_sub, smul_smul, _root_.Matrix.mul_sub, _root_.Matrix.mul_smul, sub_smul]
      abel
    rw [show U₁ * U₁ᴴ + U₂ * U₂ᴴ + F * Fᴴ - (α : 𝕜)⁻¹ • (R_L * R_Lᴴ) =
        (U₁ * U₁ᴴ + U₂ * U₂ᴴ - (α : 𝕜)⁻¹ • (R_L * R_Lᴴ)) + F * Fᴴ by abel,
      hdiff, hcU, linearEstimatorErrorCov]
    have hΔnorm : star Δ * Δ = ((‖Δ‖ ^ 2 : ℝ) : 𝕜) := hnorm' Δ
    have hdiv_real : (((‖Δ‖ ^ 2 / α : ℝ) : 𝕜)) = (α : 𝕜)⁻¹ * ((‖Δ‖ ^ 2 : ℝ) : 𝕜) := by
      rw [RCLike.ofReal_div, div_eq_inv_mul, mul_comm]
    rw [hdiv_real]
    simp only [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, conjTranspose_mul,
      conjTranspose_conjTranspose, _root_.Matrix.sub_mul, _root_.Matrix.mul_sub,
      _root_.Matrix.add_mul, _root_.Matrix.mul_add, _root_.Matrix.smul_mul, _root_.Matrix.mul_smul,
      _root_.Matrix.one_mul, _root_.Matrix.mul_one, smul_sub, smul_smul, star_mul, div_eq_inv_mul,
      _root_.Matrix.mul_assoc, hΔnorm]
    have hstar_inv : star (α : 𝕜)⁻¹ = (α : 𝕜)⁻¹ := by
      rw [star_inv₀, RCLike.star_def, RCLike.conj_ofReal]
    rw [hstar_inv, mul_comm (star Δ) (α : 𝕜)⁻¹]
    abel

/-- **Two-user CFMA-SCS Stage-2 minimum error covariance matrix**: for `(c₁, c₂) ≠ (0, 0)`,
letting `α := ‖c₁‖^2 + ‖c₂‖^2`, `Δ := c₁ * b₂ - c₂ * b₁`, `D := c₁ • A₂ - c₂ • A₁`, and
`M := (α : 𝕜) • 1 + Dᴴ * D`, there exist optimal `(F*, L*)` such that
`cfmaStage2ErrorCov A₁ A₂ c₁ c₂ b₁ b₂ F* L* = ((‖Δ‖^2 : ℝ) : 𝕜) • M⁻¹`, and for every `(F, L)`,
`((‖Δ‖^2 : ℝ) : 𝕜) • M⁻¹ ≤ cfmaStage2ErrorCov A₁ A₂ c₁ c₂ b₁ b₂ F L`. -/
theorem cfma_stage2_min_errorCov_eq [RCLike 𝕜] [Fintype r] [DecidableEq r]
    [Fintype t] [DecidableEq t] (A₁ A₂ : Matrix r t 𝕜) {c₁ c₂ : 𝕜} (b₁ b₂ : 𝕜)
    (hc : ‖c₁‖ ^ 2 + ‖c₂‖ ^ 2 ≠ 0) :
    let α : ℝ := ‖c₁‖ ^ 2 + ‖c₂‖ ^ 2
    let Δ : 𝕜 := c₁ * b₂ - c₂ * b₁
    let D : Matrix r t 𝕜 := c₁ • A₂ - c₂ • A₁
    let M : Matrix t t 𝕜 := (α : 𝕜) • (1 : Matrix t t 𝕜) + Dᴴ * D
    let F_opt : Matrix t r 𝕜 := (Δ / (α : 𝕜)) • Dᴴ * (1 + (α : 𝕜)⁻¹ • (D * Dᴴ))⁻¹
    let L_opt : Matrix t t 𝕜 :=
      (α : 𝕜)⁻¹ • ((b₁ * star c₁ + b₂ * star c₂) • (1 : Matrix t t 𝕜) -
        F_opt * (star c₁ • A₁ + star c₂ • A₂))
    M.PosDef ∧
      cfmaStage2ErrorCov A₁ A₂ c₁ c₂ b₁ b₂ F_opt L_opt = ((‖Δ‖ ^ 2 : ℝ) : 𝕜) • M⁻¹ ∧
      (∀ F L, ((‖Δ‖ ^ 2 : ℝ) : 𝕜) • M⁻¹ ≤ cfmaStage2ErrorCov A₁ A₂ c₁ c₂ b₁ b₂ F L) := by
  intro α Δ D M F_opt L_opt
  have hα_pos : 0 < α := lt_of_le_of_ne (by positivity) (Ne.symm hc)
  have hαK : (α : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.2 hc
  have hM : M.PosDef :=
    (_root_.Matrix.PosDef.one.smul (RCLike.ofReal_pos.2 hα_pos)).add_posSemidef
      (posSemidef_conjTranspose_mul_self D)
  let S₂ : Matrix r r 𝕜 := 1 + (α : 𝕜)⁻¹ • (D * Dᴴ)
  have hinv_nn : (0 : 𝕜) ≤ (α : 𝕜)⁻¹ := by
    have h : ((α⁻¹ : ℝ) : 𝕜) = (α : 𝕜)⁻¹ := RCLike.ofReal_inv α
    rw [← h]
    exact RCLike.ofReal_nonneg.2 (inv_nonneg.2 hα_pos.le)
  have hS₂ : S₂.PosDef :=
    _root_.Matrix.PosDef.one.add_posSemidef ((posSemidef_self_mul_conjTranspose D).smul hinv_nn)
  have hSchur_eq : (((‖Δ‖ ^ 2 / α : ℝ) : 𝕜) • (1 : Matrix t t 𝕜)) -
      ((Δ / (α : 𝕜)) • Dᴴ) * S₂⁻¹ * ((Δ / (α : 𝕜)) • Dᴴ)ᴴ =
      ((‖Δ‖ ^ 2 : ℝ) : 𝕜) • M⁻¹ := by
    have hwood : (1 + (α : 𝕜)⁻¹ • (Dᴴ * D))⁻¹ =
        1 - (α : 𝕜)⁻¹ • (Dᴴ * S₂⁻¹ * D) := by
      have hW := (_root_.Matrix.PosDef.one (n := t) (R := 𝕜)).woodbury_inv_eq_sub
        ((_root_.Matrix.PosDef.one (n := r) (R := 𝕜)).smul
          ((RCLike.ofReal_pos (K := 𝕜)).2 (inv_pos.2 hα_pos))) D
      have hinvα : (((α⁻¹ : ℝ) : 𝕜) • (1 : Matrix r r 𝕜))⁻¹ =
          (α : 𝕜) • (1 : Matrix r r 𝕜) := by
        refine inv_eq_right_inv ?_
        have hinv_eq : ((α⁻¹ : ℝ) : 𝕜) = (α : 𝕜)⁻¹ := RCLike.ofReal_inv α
        rw [hinv_eq, _root_.Matrix.smul_mul, _root_.Matrix.mul_smul, smul_smul,
          _root_.Matrix.one_mul, inv_mul_cancel₀ hαK, one_smul]
      have hS₂_fac : (α : 𝕜) • (1 : Matrix r r 𝕜) + D * (1 : Matrix t t 𝕜) * Dᴴ =
          (α : 𝕜) • S₂ := by
        dsimp only [S₂]
        rw [_root_.Matrix.mul_one, smul_add, smul_smul, mul_inv_cancel₀ hαK, one_smul]
      have hS₂_inv : ((α : 𝕜) • S₂)⁻¹ = (α : 𝕜)⁻¹ • S₂⁻¹ := by
        refine inv_eq_right_inv ?_
        have hunit : IsUnit S₂.det := (isUnit_iff_isUnit_det _).mp hS₂.isUnit
        rw [_root_.Matrix.smul_mul, _root_.Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hαK,
          one_smul, mul_nonsing_inv _ hunit]
      rw [inv_one, hinvα, hS₂_fac, hS₂_inv] at hW
      have hinv_eq : ((α⁻¹ : ℝ) : 𝕜) = (α : 𝕜)⁻¹ := RCLike.ofReal_inv α
      simpa only [hinv_eq, _root_.Matrix.mul_smul, _root_.Matrix.smul_mul, _root_.Matrix.mul_one,
        _root_.Matrix.one_mul, _root_.Matrix.mul_assoc] using hW
    have hMinv : M⁻¹ = (α : 𝕜)⁻¹ • (1 + (α : 𝕜)⁻¹ • (Dᴴ * D))⁻¹ := by
      refine inv_eq_right_inv ?_
      have hM_fac : M = (α : 𝕜) • (1 + (α : 𝕜)⁻¹ • (Dᴴ * D)) := by
        rw [smul_add, smul_smul, mul_inv_cancel₀ hαK, one_smul]
      have hunit : IsUnit (1 + (α : 𝕜)⁻¹ • (Dᴴ * D)).det := by
        have hpd : (1 + (α : 𝕜)⁻¹ • (Dᴴ * D)).PosDef :=
          _root_.Matrix.PosDef.one.add_posSemidef
            ((posSemidef_conjTranspose_mul_self D).smul hinv_nn)
        exact (isUnit_iff_isUnit_det _).mp hpd.isUnit
      rw [hM_fac, _root_.Matrix.smul_mul, _root_.Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hαK,
        one_smul, mul_nonsing_inv _ hunit]
    have hΔ_mul : (Δ / (α : 𝕜)) * star (Δ / (α : 𝕜)) =
        ((‖Δ‖ ^ 2 : ℝ) : 𝕜) * (α : 𝕜)⁻¹ * (α : 𝕜)⁻¹ := by
      rw [star_div₀, RCLike.star_def, RCLike.conj_ofReal, div_mul_div_comm, ← RCLike.star_def,
        RCLike.star_def, RCLike.mul_conj, RCLike.ofReal_pow]
      ring
    rw [conjTranspose_smul, conjTranspose_conjTranspose, _root_.Matrix.smul_mul,
      _root_.Matrix.smul_mul, _root_.Matrix.mul_smul, smul_smul, hΔ_mul, hMinv, hwood, smul_sub,
      RCLike.ofReal_div]
    simp only [smul_sub, smul_smul, div_eq_inv_mul, _root_.Matrix.mul_assoc, mul_assoc]
    rw [mul_comm (α : 𝕜)⁻¹ ((‖Δ‖ ^ 2 : ℝ) : 𝕜)]
  refine ⟨hM, ?_, fun F L ↦ ?_⟩
  · have h2 := (cfma_stage2_elim_left A₁ A₂ b₁ b₂ hc F_opt).2
    rw [h2, linearEstimatorErrorCov_opt _ _ hS₂.isHermitian hS₂.isUnit, hSchur_eq]
  · obtain ⟨hL_min, hL_eq⟩ := cfma_stage2_elim_left A₁ A₂ b₁ b₂ hc F
    have hF_min := schur_le_linearEstimatorErrorCov
      (((‖Δ‖ ^ 2 / α : ℝ) : 𝕜) • (1 : Matrix t t 𝕜)) ((Δ / (α : 𝕜)) • Dᴴ) hS₂ F
    rw [hSchur_eq, ← hL_eq] at hF_min
    exact hF_min.trans (hL_min L)

/-- **Two-user CFMA-SCS Stage-2 minimum determinant**: under `(c₁, c₂) ≠ (0, 0)`,
`(cfmaStage2ErrorCov A₁ A₂ c₁ c₂ b₁ b₂ F_opt L_opt).det = ((‖Δ‖^2 ^ card t : ℝ) : 𝕜) / M.det`,
and this minimum determinant lower-bounds `(cfmaStage2ErrorCov A₁ A₂ c₁ c₂ b₁ b₂ F L).det` for all
`(F, L)`. -/
theorem cfma_stage2_min_errorCov_det [RCLike 𝕜] [Fintype r] [DecidableEq r]
    [Fintype t] [DecidableEq t] (A₁ A₂ : Matrix r t 𝕜) {c₁ c₂ : 𝕜} (b₁ b₂ : 𝕜)
    (hc : ‖c₁‖ ^ 2 + ‖c₂‖ ^ 2 ≠ 0) :
    let α : ℝ := ‖c₁‖ ^ 2 + ‖c₂‖ ^ 2
    let Δ : 𝕜 := c₁ * b₂ - c₂ * b₁
    let D : Matrix r t 𝕜 := c₁ • A₂ - c₂ • A₁
    let M : Matrix t t 𝕜 := (α : 𝕜) • (1 : Matrix t t 𝕜) + Dᴴ * D
    let F_opt : Matrix t r 𝕜 := (Δ / (α : 𝕜)) • Dᴴ * (1 + (α : 𝕜)⁻¹ • (D * Dᴴ))⁻¹
    let L_opt : Matrix t t 𝕜 :=
      (α : 𝕜)⁻¹ • ((b₁ * star c₁ + b₂ * star c₂) • (1 : Matrix t t 𝕜) -
        F_opt * (star c₁ • A₁ + star c₂ • A₂))
    (cfmaStage2ErrorCov A₁ A₂ c₁ c₂ b₁ b₂ F_opt L_opt).det =
        (((‖Δ‖ ^ 2) ^ Fintype.card t : ℝ) : 𝕜) / M.det ∧
      (∀ F L, (cfmaStage2ErrorCov A₁ A₂ c₁ c₂ b₁ b₂ F_opt L_opt).det ≤
        (cfmaStage2ErrorCov A₁ A₂ c₁ c₂ b₁ b₂ F L).det) := by
  intro α Δ D M F_opt L_opt
  obtain ⟨hM, hopt, hle⟩ := cfma_stage2_min_errorCov_eq A₁ A₂ b₁ b₂ hc
  have hdet_opt : (cfmaStage2ErrorCov A₁ A₂ c₁ c₂ b₁ b₂ F_opt L_opt).det =
      (((‖Δ‖ ^ 2) ^ Fintype.card t : ℝ) : 𝕜) / M.det := by
    rw [hopt, det_smul, det_nonsing_inv, Ring.inverse_eq_inv', ← RCLike.ofReal_pow, div_eq_mul_inv]
  refine ⟨hdet_opt, fun F L ↦ ?_⟩
  have hdiff : (cfmaStage2ErrorCov A₁ A₂ c₁ c₂ b₁ b₂ F L -
      cfmaStage2ErrorCov A₁ A₂ c₁ c₂ b₁ b₂ F_opt L_opt).PosSemidef := by
    rw [hopt]
    exact _root_.Matrix.le_iff.mp (hle F L)
  have hmin_psd' : (cfmaStage2ErrorCov A₁ A₂ c₁ c₂ b₁ b₂ F_opt L_opt).PosSemidef := by
    rw [hopt]
    exact hM.inv.posSemidef.smul (RCLike.ofReal_nonneg.2 (sq_nonneg _))
  simpa only [add_sub_cancel] using hmin_psd'.det_le_det_add hdiff

end TwoUserCFMASCS

/-! ### 3. Kronecker Time-Extension Block-Diagonal Reduction -/

section KroneckerReduction

variable {𝕜 n r t : Type*}

private lemma neg_kronecker_one [CommRing 𝕜] [DecidableEq n] (A : Matrix t t 𝕜) :
    -((1 : Matrix n n 𝕜) ⊗ₖ A) = (1 : Matrix n n 𝕜) ⊗ₖ (-A) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp

/-- Lifting every matrix argument of `linearEstimatorErrorCov` by `(1 : Matrix n n 𝕜) ⊗ₖ ·`
commutes with `linearEstimatorErrorCov`. -/
@[simp, grind =]
theorem linearEstimatorErrorCov_one_kronecker [CommRing 𝕜] [StarRing 𝕜] [Fintype n] [DecidableEq n]
    [Fintype r] (C₀ : Matrix t t 𝕜) (R₀ : Matrix t r 𝕜) (S : Matrix r r 𝕜)
    (W : Matrix t r 𝕜) :
    linearEstimatorErrorCov ((1 : Matrix n n 𝕜) ⊗ₖ C₀) ((1 : Matrix n n 𝕜) ⊗ₖ R₀)
      ((1 : Matrix n n 𝕜) ⊗ₖ S) ((1 : Matrix n n 𝕜) ⊗ₖ W) =
      (1 : Matrix n n 𝕜) ⊗ₖ linearEstimatorErrorCov C₀ R₀ S W := by
  simp only [linearEstimatorErrorCov, conjTranspose_kronecker, conjTranspose_one]
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
    _root_.Matrix.one_mul]
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [sub_eq_add_neg, mul_add]

private lemma inv_one_kronecker [CommRing 𝕜] [Fintype n] [DecidableEq n] [Fintype r]
    [DecidableEq r] (S : Matrix r r 𝕜) :
    ((1 : Matrix n n 𝕜) ⊗ₖ S)⁻¹ = (1 : Matrix n n 𝕜) ⊗ₖ S⁻¹ := by
  rw [inv_kronecker, inv_one]

/-- **Unconstrained block-matrix MMSE collapse**: when `S` is positive definite and
`C₀ - R₀ * S⁻¹ * R₀ᴴ` is positive semidefinite, minimizing `det (linearEstimatorErrorCov (1 ⊗ₖ C₀)
(1 ⊗ₖ R₀) (1 ⊗ₖ S) W)` over all block matrices `W : Matrix (n × t) (n × r) 𝕜` (not assumed
block-diagonal) attains its minimum `(C₀ - R₀ * S⁻¹ * R₀ᴴ).det ^ Fintype.card n` at the
block-diagonal equalizer `W = 1 ⊗ₖ (R₀ * S⁻¹)`. -/
theorem det_schur_pow_le_det_linearEstimatorErrorCov_kronecker [RCLike 𝕜]
    [Fintype n] [DecidableEq n] [Fintype t] [DecidableEq t] [Fintype r] [DecidableEq r]
    (C₀ : Matrix t t 𝕜) (R₀ : Matrix t r 𝕜) {S : Matrix r r 𝕜}
    (hS : S.PosDef) (hSchur : (C₀ - R₀ * S⁻¹ * R₀ᴴ).PosSemidef)
    (W : Matrix (n × t) (n × r) 𝕜) :
    (C₀ - R₀ * S⁻¹ * R₀ᴴ).det ^ Fintype.card n ≤
        (linearEstimatorErrorCov ((1 : Matrix n n 𝕜) ⊗ₖ C₀) ((1 : Matrix n n 𝕜) ⊗ₖ R₀)
          ((1 : Matrix n n 𝕜) ⊗ₖ S) W).det ∧
      (linearEstimatorErrorCov ((1 : Matrix n n 𝕜) ⊗ₖ C₀) ((1 : Matrix n n 𝕜) ⊗ₖ R₀)
          ((1 : Matrix n n 𝕜) ⊗ₖ S) ((1 : Matrix n n 𝕜) ⊗ₖ (R₀ * S⁻¹))).det =
        (C₀ - R₀ * S⁻¹ * R₀ᴴ).det ^ Fintype.card n := by
  have hS_kron : ((1 : Matrix n n 𝕜) ⊗ₖ S).PosDef := hS.one_kronecker
  have hSchur_eq :
      ((1 : Matrix n n 𝕜) ⊗ₖ C₀) - ((1 : Matrix n n 𝕜) ⊗ₖ R₀) *
          ((1 : Matrix n n 𝕜) ⊗ₖ S)⁻¹ * ((1 : Matrix n n 𝕜) ⊗ₖ R₀)ᴴ =
        (1 : Matrix n n 𝕜) ⊗ₖ (C₀ - R₀ * S⁻¹ * R₀ᴴ) := by
    rw [inv_one_kronecker, conjTranspose_kronecker, conjTranspose_one]
    have hmul :
        ((1 : Matrix n n 𝕜) ⊗ₖ R₀) * ((1 : Matrix n n 𝕜) ⊗ₖ S⁻¹) *
            ((1 : Matrix n n 𝕜) ⊗ₖ R₀ᴴ) =
          (1 : Matrix n n 𝕜) ⊗ₖ (R₀ * S⁻¹ * R₀ᴴ) := by
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, _root_.Matrix.one_mul, _root_.Matrix.one_mul]
    rw [hmul, sub_eq_add_neg, neg_kronecker_one, ← kronecker_add, ← sub_eq_add_neg]
  have hSchur_kron :
      (((1 : Matrix n n 𝕜) ⊗ₖ C₀) - ((1 : Matrix n n 𝕜) ⊗ₖ R₀) *
          ((1 : Matrix n n 𝕜) ⊗ₖ S)⁻¹ * ((1 : Matrix n n 𝕜) ⊗ₖ R₀)ᴴ).PosSemidef := by
    rw [hSchur_eq]
    exact PosSemidef.one.kronecker hSchur
  have hdet_eq :
      (((1 : Matrix n n 𝕜) ⊗ₖ C₀) - ((1 : Matrix n n 𝕜) ⊗ₖ R₀) *
          ((1 : Matrix n n 𝕜) ⊗ₖ S)⁻¹ * ((1 : Matrix n n 𝕜) ⊗ₖ R₀)ᴴ).det =
        (C₀ - R₀ * S⁻¹ * R₀ᴴ).det ^ Fintype.card n := by
    rw [hSchur_eq, det_kronecker, det_one, one_pow, one_mul]
  refine ⟨?_, ?_⟩
  · rw [← hdet_eq]
    exact det_schur_le_det_linearEstimatorErrorCov _ _ hS_kron hSchur_kron W
  · rw [linearEstimatorErrorCov_one_kronecker,
      linearEstimatorErrorCov_opt C₀ R₀ hS.isHermitian hS.isUnit,
      det_kronecker, det_one, one_pow, one_mul]

/-- **Two-user CFMA-SCS Stage-1 block-length rate normalization over `ℝ`**: lifting the channel
matrices by `1 ⊗ₖ ·` over `n` time slots reduces the normalized rate
`(1 / (2 * card n)) * Real.log (β ^ (2 * card t * card n) / det Sigma₁)` to the single-letter
expression `(1 / 2) * Real.log (β ^ (2 * card t) * S.det / M.det)`. -/
theorem cfma_stage1_block_rate_eq [Fintype n] [Nonempty n] [DecidableEq n]
    [Fintype r] [DecidableEq r] [Fintype t] [DecidableEq t]
    (A₁ A₂ : Matrix r t ℝ) {c₁ c₂ β : ℝ} (hc : c₁ ^ 2 + c₂ ^ 2 ≠ 0) (hβ : 0 < β) :
    let S : Matrix r r ℝ := 1 + A₁ * A₁ᴴ + A₂ * A₂ᴴ
    let M : Matrix t t ℝ := (c₁ ^ 2 + c₂ ^ 2) • 1 + (c₁ • A₂ - c₂ • A₁)ᴴ * (c₁ • A₂ - c₂ • A₁)
    let Sigma₁ : Matrix (n × t) (n × t) ℝ :=
      (c₁ ^ 2 + c₂ ^ 2) • (1 : Matrix (n × t) (n × t) ℝ) -
        (c₁ • ((1 : Matrix n n ℝ) ⊗ₖ A₁)ᴴ + c₂ • ((1 : Matrix n n ℝ) ⊗ₖ A₂)ᴴ) *
          (1 + ((1 : Matrix n n ℝ) ⊗ₖ A₁) * ((1 : Matrix n n ℝ) ⊗ₖ A₁)ᴴ +
            ((1 : Matrix n n ℝ) ⊗ₖ A₂) * ((1 : Matrix n n ℝ) ⊗ₖ A₂)ᴴ)⁻¹ *
          (c₁ • ((1 : Matrix n n ℝ) ⊗ₖ A₁) + c₂ • ((1 : Matrix n n ℝ) ⊗ₖ A₂))
    (1 / (2 * (Fintype.card n : ℝ))) *
        Real.log (β ^ (2 * Fintype.card t * Fintype.card n) / Sigma₁.det) =
      (1 / 2 : ℝ) * Real.log (β ^ (2 * Fintype.card t) * S.det / M.det) := by
  intro S M Sigma₁
  have hn : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  have hc_pos : 0 < c₁ ^ 2 + c₂ ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hc)
  have hM_pd : M.PosDef := (_root_.Matrix.PosDef.one.smul hc_pos).add_posSemidef
    (posSemidef_conjTranspose_mul_self _)
  let R₁ : Matrix t r ℝ := c₁ • A₁ᴴ + c₂ • A₂ᴴ
  let C₁ : Matrix t t ℝ := (c₁ ^ 2 + c₂ ^ 2) • (1 : Matrix t t ℝ)
  obtain ⟨hS_pd, _, _, _, hDet⟩ := cfma_stage1_errorCov_schur_det A₁ A₂ c₁ c₂
  have hS_det_pos : 0 < S.det := hS_pd.det_pos
  have hM_det_pos : 0 < M.det := hM_pd.det_pos
  have hSigma₁_kron : Sigma₁ = (1 : Matrix n n ℝ) ⊗ₖ (C₁ - R₁ * S⁻¹ * R₁ᴴ) := by
    have hS_kron :
        1 + ((1 : Matrix n n ℝ) ⊗ₖ A₁) * ((1 : Matrix n n ℝ) ⊗ₖ A₁)ᴴ +
            ((1 : Matrix n n ℝ) ⊗ₖ A₂) * ((1 : Matrix n n ℝ) ⊗ₖ A₂)ᴴ =
          (1 : Matrix n n ℝ) ⊗ₖ S := by
      simp only [S, ← one_kronecker_one (α := ℝ) (m := n) (n := r), conjTranspose_kronecker,
        conjTranspose_one]
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, _root_.Matrix.one_mul, ← kronecker_add,
        ← kronecker_add]
    have hR₁_kron :
        c₁ • ((1 : Matrix n n ℝ) ⊗ₖ A₁)ᴴ + c₂ • ((1 : Matrix n n ℝ) ⊗ₖ A₂)ᴴ =
          (1 : Matrix n n ℝ) ⊗ₖ R₁ := by
      simp only [R₁, conjTranspose_kronecker, conjTranspose_one, ← kronecker_smul, ← kronecker_add]
    have hR₁H_kron :
        c₁ • ((1 : Matrix n n ℝ) ⊗ₖ A₁) + c₂ • ((1 : Matrix n n ℝ) ⊗ₖ A₂) =
          (1 : Matrix n n ℝ) ⊗ₖ R₁ᴴ := by
      simp only [R₁, conjTranspose_add, conjTranspose_smul, conjTranspose_conjTranspose,
        star_trivial, ← kronecker_smul, ← kronecker_add]
    have hC₁_kron :
        (c₁ ^ 2 + c₂ ^ 2) • (1 : Matrix (n × t) (n × t) ℝ) = (1 : Matrix n n ℝ) ⊗ₖ C₁ := by
      simp only [C₁, ← one_kronecker_one (α := ℝ) (m := n) (n := t), ← kronecker_smul]
    have hSig : Sigma₁ = (1 : Matrix n n ℝ) ⊗ₖ C₁ -
        ((1 : Matrix n n ℝ) ⊗ₖ R₁) * ((1 : Matrix n n ℝ) ⊗ₖ S)⁻¹ *
          ((1 : Matrix n n ℝ) ⊗ₖ R₁ᴴ) := by
      dsimp only [Sigma₁]
      rw [hC₁_kron, hR₁_kron, hS_kron, hR₁H_kron]
    rw [hSig, inv_one_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, _root_.Matrix.one_mul,
      _root_.Matrix.one_mul, sub_eq_add_neg, neg_kronecker_one, ← kronecker_add, ← sub_eq_add_neg]
  have hdet_single : (C₁ - R₁ * S⁻¹ * R₁ᴴ).det = M.det / S.det := by
    rw [eq_div_iff hS_det_pos.ne']
    simpa [C₁, R₁, S, M] using hDet
  have hdet_bar : Sigma₁.det = (M.det / S.det) ^ Fintype.card n := by
    rw [hSigma₁_kron, det_kronecker, det_one, one_pow, one_mul, hdet_single]
  have hpow : β ^ (2 * Fintype.card t * Fintype.card n) / (M.det / S.det) ^ Fintype.card n =
      (β ^ (2 * Fintype.card t) * S.det / M.det) ^ Fintype.card n := by
    rw [pow_mul, ← div_pow]
    congr 1
    field_simp
  rw [hdet_bar, hpow, Real.log_pow]
  field_simp

/-- **Two-user CFMA-SCS Stage-2 block-length rate normalization over `ℝ`**: lifting the channel
matrices by `1 ⊗ₖ ·` over `n` time slots reduces the normalized Stage-2 rate
`(1 / (2 * card n)) * Real.log (β ^ (2 * card t * card n) / det Sigma₂)` to the single-letter
expression `(1 / 2) * Real.log (β ^ (2 * card t) * M.det / Δ ^ (2 * card t))`. -/
theorem cfma_stage2_block_rate_eq [Fintype n] [Nonempty n] [DecidableEq n]
    [Fintype r] [Fintype t] [DecidableEq t]
    (A₁ A₂ : Matrix r t ℝ) {c₁ c₂ b₁ b₂ β : ℝ} (hc : c₁ ^ 2 + c₂ ^ 2 ≠ 0)
    (hΔ : c₁ * b₂ - c₂ * b₁ ≠ 0) (hβ : 0 < β) :
    let Δ : ℝ := c₁ * b₂ - c₂ * b₁
    let M : Matrix t t ℝ := (c₁ ^ 2 + c₂ ^ 2) • 1 + (c₁ • A₂ - c₂ • A₁)ᴴ * (c₁ • A₂ - c₂ • A₁)
    let Sigma₂ : Matrix (n × t) (n × t) ℝ :=
      (Δ ^ 2) • ((c₁ ^ 2 + c₂ ^ 2) • (1 : Matrix (n × t) (n × t) ℝ) +
        (c₁ • ((1 : Matrix n n ℝ) ⊗ₖ A₂) - c₂ • ((1 : Matrix n n ℝ) ⊗ₖ A₁))ᴴ *
          (c₁ • ((1 : Matrix n n ℝ) ⊗ₖ A₂) - c₂ • ((1 : Matrix n n ℝ) ⊗ₖ A₁)))⁻¹
    (1 / (2 * (Fintype.card n : ℝ))) *
        Real.log (β ^ (2 * Fintype.card t * Fintype.card n) / Sigma₂.det) =
      (1 / 2 : ℝ) * Real.log (β ^ (2 * Fintype.card t) * M.det / Δ ^ (2 * Fintype.card t)) := by
  intro Δ M Sigma₂
  have hn : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  have hc_pos : 0 < c₁ ^ 2 + c₂ ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hc)
  have hM_pd : M.PosDef := (_root_.Matrix.PosDef.one.smul hc_pos).add_posSemidef
    (posSemidef_conjTranspose_mul_self _)
  have hM_det_pos : 0 < M.det := hM_pd.det_pos
  have hΔ_sq_pos : 0 < Δ ^ 2 := sq_pos_of_ne_zero hΔ
  have hΔ_pow_pos : 0 < Δ ^ (2 * Fintype.card t) := by
    rw [pow_mul]
    exact pow_pos hΔ_sq_pos _
  have hβ_pow_pos : 0 < β ^ (2 * Fintype.card t) := pow_pos hβ _
  have hSigma₂_kron : Sigma₂ = (1 : Matrix n n ℝ) ⊗ₖ ((Δ ^ 2) • M⁻¹) := by
    have hD_kron :
        c₁ • ((1 : Matrix n n ℝ) ⊗ₖ A₂) - c₂ • ((1 : Matrix n n ℝ) ⊗ₖ A₁) =
          (1 : Matrix n n ℝ) ⊗ₖ (c₁ • A₂ - c₂ • A₁) := by
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      simp
      ring
    have hM_kron :
        (c₁ ^ 2 + c₂ ^ 2) • (1 : Matrix (n × t) (n × t) ℝ) +
            (c₁ • ((1 : Matrix n n ℝ) ⊗ₖ A₂) - c₂ • ((1 : Matrix n n ℝ) ⊗ₖ A₁))ᴴ *
              (c₁ • ((1 : Matrix n n ℝ) ⊗ₖ A₂) - c₂ • ((1 : Matrix n n ℝ) ⊗ₖ A₁)) =
          (1 : Matrix n n ℝ) ⊗ₖ M := by
      rw [hD_kron, conjTranspose_kronecker, conjTranspose_one]
      rw [← mul_kronecker_mul, _root_.Matrix.one_mul]
      simp only [M, ← one_kronecker_one (α := ℝ) (m := n) (n := t), ← kronecker_smul,
        ← kronecker_add]
    have hSig : Sigma₂ = (Δ ^ 2) • ((1 : Matrix n n ℝ) ⊗ₖ M)⁻¹ := by
      dsimp only [Sigma₂]
      rw [hM_kron]
    rw [hSig, inv_one_kronecker, ← kronecker_smul]
  have hdet_single : ((Δ ^ 2) • M⁻¹).det = Δ ^ (2 * Fintype.card t) / M.det := by
    rw [det_smul, det_nonsing_inv, Ring.inverse_eq_inv', div_eq_mul_inv, pow_mul]
  have hdet_single_pos : 0 < Δ ^ (2 * Fintype.card t) / M.det :=
    div_pos hΔ_pow_pos hM_det_pos
  have hdet_bar : Sigma₂.det = (Δ ^ (2 * Fintype.card t) / M.det) ^ Fintype.card n := by
    rw [hSigma₂_kron, det_kronecker, det_one, one_pow, one_mul, hdet_single]
  have hpow :
      β ^ (2 * Fintype.card t * Fintype.card n) /
          (Δ ^ (2 * Fintype.card t) / M.det) ^ Fintype.card n =
        (β ^ (2 * Fintype.card t) * M.det / Δ ^ (2 * Fintype.card t)) ^ Fintype.card n := by
    rw [pow_mul, ← div_pow]
    congr 1
    field_simp
  rw [hdet_bar, hpow, Real.log_pow,
    Real.log_div (mul_pos hβ_pow_pos hM_det_pos).ne' hΔ_pow_pos.ne']
  field_simp

end KroneckerReduction

/-! ### 4. Non-Vacuous `2 × 2` MIMO CFMA-SCS Witness -/

section Witnesses

/-- **Non-vacuous `2 × 2` MIMO CFMA-SCS witness**: explicit non-diagonal `2 × 2` real channel
matrices `A₁, A₂` and coefficients `c₁ = 1, c₂ = 1` jointly satisfying
`cfma_stage1_errorCov_schur_det`, strict determinant gap over `W = 0`, and `2`-block Kronecker
rate invariance. -/
private theorem exists_cfma_scs_two_user_witness :
    ∃ (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ),
      let S := 1 + A₁ * A₁ᴴ + A₂ * A₂ᴴ
      let R₁ := (1 : ℝ) • A₁ᴴ + (1 : ℝ) • A₂ᴴ
      let C₁ := (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
      let M := C₁ + (A₂ - A₁)ᴴ * (A₂ - A₁)
      S.PosDef ∧ M.PosDef ∧
        (C₁ - R₁ * S⁻¹ * R₁ᴴ).det * S.det = M.det ∧
        (C₁ - R₁ * S⁻¹ * R₁ᴴ).det < (linearEstimatorErrorCov C₁ R₁ S 0).det ∧
        (1 / (2 * (2 : ℝ))) * Real.log (2 ^ (2 * 2 * 2) /
          ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ (C₁ - R₁ * S⁻¹ * R₁ᴴ)).det) =
          (1 / 2 : ℝ) * Real.log (2 ^ (2 * 2) * S.det / M.det) := by
  let A₁ : Matrix (Fin 2) (Fin 2) ℝ :=
    _root_.Matrix.of fun i j ↦ if i = j then 1 else if i = 0 then 1 else 0
  let A₂ : Matrix (Fin 2) (Fin 2) ℝ := _root_.Matrix.of fun i j ↦ if i = j then 2 else 0
  refine ⟨A₁, A₂, ?_⟩
  have hstage1 := cfma_stage1_errorCov_schur_det A₁ A₂ (1 : ℝ) (1 : ℝ)
  have hS_eq : 1 + A₁ * A₁ᴴ + A₂ * A₂ᴴ =
      _root_.Matrix.of (fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then 7 else if i = 1 ∧ j = 1 then 6 else 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A₁, A₂, _root_.Matrix.mul_apply] <;> norm_num
  have hM_eq : (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (A₂ - A₁)ᴴ * (A₂ - A₁) =
      _root_.Matrix.of (fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then 3 else if i = 1 ∧ j = 1 then 4 else -1) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A₁, A₂, _root_.Matrix.mul_apply, Function.swap] <;> norm_num
  have hSdet : (1 + A₁ * A₁ᴴ + A₂ * A₂ᴴ).det = 41 := by
    rw [hS_eq, det_fin_two]
    norm_num
  have hMdet : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (A₂ - A₁)ᴴ * (A₂ - A₁)).det = 11 := by
    rw [hM_eq, det_fin_two]
    norm_num
  have hM_pd : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (A₂ - A₁)ᴴ * (A₂ - A₁)).PosDef :=
    (_root_.Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 2)).add_posSemidef
      (posSemidef_conjTranspose_mul_self _)
  have hDet_id :
      ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
          ((1 : ℝ) • A₁ᴴ + (1 : ℝ) • A₂ᴴ) * (1 + A₁ * A₁ᴴ + A₂ * A₂ᴴ)⁻¹ *
            ((1 : ℝ) • A₁ᴴ + (1 : ℝ) • A₂ᴴ)ᴴ).det *
          (1 + A₁ * A₁ᴴ + A₂ * A₂ᴴ).det =
        ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (A₂ - A₁)ᴴ * (A₂ - A₁)).det := by
    have h := hstage1.2.2.2.2
    simpa [norm_one, one_add_one_eq_two] using h
  have hSchur_det :
      ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        ((1 : ℝ) • A₁ᴴ + (1 : ℝ) • A₂ᴴ) * (1 + A₁ * A₁ᴴ + A₂ * A₂ᴴ)⁻¹ *
          ((1 : ℝ) • A₁ᴴ + (1 : ℝ) • A₂ᴴ)ᴴ).det = 11 / 41 := by
    have h := hDet_id
    rw [hSdet, hMdet] at h
    linarith
  have hzero_det : (linearEstimatorErrorCov
      ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      ((1 : ℝ) • A₁ᴴ + (1 : ℝ) • A₂ᴴ)
      (1 + A₁ * A₁ᴴ + A₂ * A₂ᴴ) 0).det = 4 := by
    rw [linearEstimatorErrorCov_zero, det_smul, det_one]
    norm_num
  have hrate :
      (1 / (2 * (2 : ℝ))) * Real.log (2 ^ (2 * 2 * 2) /
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ
          ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
            ((1 : ℝ) • A₁ᴴ + (1 : ℝ) • A₂ᴴ) * (1 + A₁ * A₁ᴴ + A₂ * A₂ᴴ)⁻¹ *
              ((1 : ℝ) • A₁ᴴ + (1 : ℝ) • A₂ᴴ)ᴴ)).det) =
        (1 / 2 : ℝ) * Real.log (2 ^ (2 * 2) * (1 + A₁ * A₁ᴴ + A₂ * A₂ᴴ).det /
          ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (A₂ - A₁)ᴴ * (A₂ - A₁)).det) := by
    have hkron : ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ
        ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
          ((1 : ℝ) • A₁ᴴ + (1 : ℝ) • A₂ᴴ) * (1 + A₁ * A₁ᴴ + A₂ * A₂ᴴ)⁻¹ *
            ((1 : ℝ) • A₁ᴴ + (1 : ℝ) • A₂ᴴ)ᴴ)).det = (11 / 41) ^ 2 := by
      rw [det_kronecker, det_one, one_pow, one_mul, hSchur_det, Fintype.card_fin]
    rw [hkron, hSdet, hMdet]
    have h16 : (2 : ℝ) ^ (2 * 2 * 2) / (11 / 41 : ℝ) ^ 2 = (2 ^ (2 * 2) * 41 / 11 : ℝ) ^ 2 := by
      norm_num
    rw [h16, Real.log_pow]
    ring
  refine ⟨hstage1.1, hM_pd, hDet_id, ?_, hrate⟩
  rw [hSchur_det, hzero_det]
  norm_num

end Witnesses

end PaperLib.InformationTheory
