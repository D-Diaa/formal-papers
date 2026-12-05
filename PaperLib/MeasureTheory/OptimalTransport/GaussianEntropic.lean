module

public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.MeasureTheory.OptimalTransport.Entropic.Basic
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Closed-Form Entropic Optimal Transport Between Nondegenerate Multivariate Gaussians

Closed-form solution to quadratic entropic optimal transport between nondegenerate multivariate
Gaussians on `EuclideanSpace ℝ ι` (Janati–Muzellec–Peyré–Cuturi 2020; Mallasto–Gerolin–Minh 2022):
1. `gaussianEntropicCrossCov`, `gaussianEntropicCov`, `gaussianEntropicBures`, Riccati equation,
   Schur complement, determinant identity, block precision, and nonnegative scalar homogeneity.
2. `gaussianEntropicPlan`, coupling property, quadratic moment, KL mutual information, and Gibbs
   density via `gaussianEntropicPotentialFst` and `gaussianEntropicPotentialSnd`.
3. `entropicTransportCost_half_norm_sub_sq_multivariateGaussian`, unique attainment, and an
   explicit anisotropic witness on `EuclideanSpace ℝ (Fin 2)`.
-/

public section
noncomputable section

open InformationTheory Matrix ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal MatrixOrder RealInnerProductSpace

namespace MeasureTheory

/-! ### 1. Entropic Cross-Covariance, Schur Complement, Block Covariance, and Bures Functional -/

section SqrtHelpers
attribute [local instance] Classical.decEq

private lemma posDef_cfc_sqrt {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    (CFC.sqrt M).PosDef := by
  rw [(CFC.sqrt_nonneg M).posSemidef.posDef_iff_det_ne_zero, hM.posSemidef.det_sqrt,
    RCLike.sqrt_of_nonneg hM.det_pos.le]
  exact (Real.sqrt_pos.mpr hM.det_pos).ne'

private lemma cfc_sqrt_smul {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 ≤ c) (M : Matrix ι ι ℝ) :
    CFC.sqrt (c • M) = √c • CFC.sqrt M := by
  rcases eq_or_lt_of_le hc with rfl | hpos
  · simp
  · by_cases hM : 0 ≤ M
    · refine CFC.sqrt_unique ?_ ((CFC.sqrt_nonneg M).posSemidef.smul (Real.sqrt_nonneg c)).nonneg
      rw [smul_mul_smul_comm, ← Real.sqrt_mul hc, Real.sqrt_mul_self hc,
        CFC.sqrt_mul_sqrt_self M hM]
    · have hcM : ¬ 0 ≤ c • M := fun h ↦ hM (by
        simpa [inv_smul_smul₀ hpos.ne'] using (h.posSemidef.smul (inv_nonneg.mpr hc)).nonneg)
      rw [CFC.sqrt_of_not_nonneg hcM, CFC.sqrt_of_not_nonneg hM, smul_zero]

end SqrtHelpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Optimal cross-covariance matrix for quadratic Gaussian entropic optimal transport at `ε`. -/
def gaussianEntropicCrossCov (ε : ℝ) (A B : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  CFC.sqrt A * CFC.sqrt (CFC.sqrt A * B * CFC.sqrt A + (ε ^ 2 / 4 : ℝ) • 1) * (CFC.sqrt A)⁻¹ -
    (ε / 2 : ℝ) • 1

/-- Definitional expansion of `gaussianEntropicCrossCov`. -/
theorem gaussianEntropicCrossCov_def (ε : ℝ) (A B : Matrix ι ι ℝ) : gaussianEntropicCrossCov ε A B =
    CFC.sqrt A * CFC.sqrt (CFC.sqrt A * B * CFC.sqrt A + (ε ^ 2 / 4 : ℝ) • 1) * (CFC.sqrt A)⁻¹ -
      (ε / 2 : ℝ) • 1 := by rfl

/-- Joint `2 × 2` block covariance `fromBlocks A C Cᵀ B` for Gaussian entropic transport. -/
def gaussianEntropicCov (ε : ℝ) (A B : Matrix ι ι ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks A (gaussianEntropicCrossCov ε A B) (gaussianEntropicCrossCov ε A B)ᵀ B

/-- Definitional expansion of `gaussianEntropicCov`. -/
theorem gaussianEntropicCov_def (ε : ℝ) (A B : Matrix ι ι ℝ) : gaussianEntropicCov ε A B =
    Matrix.fromBlocks A (gaussianEntropicCrossCov ε A B) (gaussianEntropicCrossCov ε A B)ᵀ B := by
  rfl

@[simp, grind =] theorem toBlocks₁₁_gaussianEntropicCov (ε : ℝ) (A B : Matrix ι ι ℝ) :
    (gaussianEntropicCov ε A B).toBlocks₁₁ = A := by rfl

@[simp, grind =] theorem toBlocks₁₂_gaussianEntropicCov (ε : ℝ) (A B : Matrix ι ι ℝ) :
    (gaussianEntropicCov ε A B).toBlocks₁₂ = gaussianEntropicCrossCov ε A B := by rfl

@[simp, grind =] theorem toBlocks₂₁_gaussianEntropicCov (ε : ℝ) (A B : Matrix ι ι ℝ) :
    (gaussianEntropicCov ε A B).toBlocks₂₁ = (gaussianEntropicCrossCov ε A B)ᵀ := by rfl

@[simp, grind =] theorem toBlocks₂₂_gaussianEntropicCov (ε : ℝ) (A B : Matrix ι ι ℝ) :
    (gaussianEntropicCov ε A B).toBlocks₂₂ = B := by rfl

/-- Entropically regularized Bures–Wasserstein covariance functional. -/
def gaussianEntropicBures (ε : ℝ) (A B : Matrix ι ι ℝ) : ℝ :=
  A.trace + B.trace - 2 * (gaussianEntropicCrossCov ε A B).trace +
    ε * Real.log ((ε⁻¹ • gaussianEntropicCrossCov ε A B + 1).det)

/-- Definitional expansion of `gaussianEntropicBures`. -/
theorem gaussianEntropicBures_def (ε : ℝ) (A B : Matrix ι ι ℝ) :
    gaussianEntropicBures ε A B = A.trace + B.trace - 2 * (gaussianEntropicCrossCov ε A B).trace +
      ε * Real.log ((ε⁻¹ • gaussianEntropicCrossCov ε A B + 1).det) := by rfl

private lemma mul_inv_posDef {M : Matrix ι ι ℝ} (hM : M.PosDef) : M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM.det_pos.ne')

private lemma inv_mul_posDef {M : Matrix ι ι ℝ} (hM : M.PosDef) : M⁻¹ * M = 1 :=
  Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM.det_pos.ne')

omit [DecidableEq ι] in
private lemma posDef_conj_posDef {U X : Matrix ι ι ℝ} (hU : U.PosDef) (hX : X.PosDef) :
    (U * X * U).PosDef := by
  classical
  have h := (Matrix.IsUnit.posDef_star_left_conjugate_iff hU.isUnit).mpr hX
  change (Uᴴ * X * U).PosDef at h; rwa [hU.isHermitian.eq] at h

private lemma inv_smul_matrix {c : ℝ} (hc : c ≠ 0) (M : Matrix ι ι ℝ) : (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  by_cases hM : IsUnit M
  · exact Matrix.inv_eq_right_inv (by rw [smul_mul_smul_comm, mul_inv_cancel₀ hc,
      Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det _).mp hM), one_smul])
  · have hcM : ¬ IsUnit (c • M) := fun h ↦ hM <| by
      have h1 : IsUnit (c⁻¹ • (c • M)) := by
        rw [isUnit_iff_isUnit_det, det_smul]
        exact IsUnit.mul (isUnit_iff_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero hc)))
          ((Matrix.isUnit_iff_isUnit_det _).mp h)
      simpa [inv_smul_smul₀ hc] using h1
    rw [nonsing_inv_eq_ringInverse, nonsing_inv_eq_ringInverse,
      Ring.inverse_non_unit _ hcM, Ring.inverse_non_unit _ hM, smul_zero]

/-- Nonnegative-scalar homogeneity of `gaussianEntropicCrossCov`. -/
theorem gaussianEntropicCrossCov_smul {c : ℝ} (hc : 0 ≤ c) (ε : ℝ) (A B : Matrix ι ι ℝ) :
    gaussianEntropicCrossCov (c * ε) (c • A) (c • B) = c • gaussianEntropicCrossCov ε A B := by
  rcases eq_or_lt_of_le hc with rfl | hpos
  · simp [gaussianEntropicCrossCov]
  · have hs : √c ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hinner : CFC.sqrt (c • A) * (c • B) * CFC.sqrt (c • A) + ((c * ε) ^ 2 / 4 : ℝ) • 1 =
        c ^ 2 • (CFC.sqrt A * B * CFC.sqrt A + (ε ^ 2 / 4 : ℝ) • 1) := by
      ext i j; simp only [cfc_sqrt_smul hc, Matrix.mul_smul, Matrix.smul_mul, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul]
      linear_combination (c * (CFC.sqrt A * B * CFC.sqrt A) i j) * Real.mul_self_sqrt hc
    rw [gaussianEntropicCrossCov, gaussianEntropicCrossCov, hinner, cfc_sqrt_smul (sq_nonneg c),
      Real.sqrt_sq hc, cfc_sqrt_smul hc, inv_smul_matrix hs]
    set D := CFC.sqrt (CFC.sqrt A * B * CFC.sqrt A + (ε ^ 2 / 4 : ℝ) • 1)
    ext i j; simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul]
    linear_combination (c * (CFC.sqrt A * D * (CFC.sqrt A)⁻¹) i j) * inv_mul_cancel₀ hs

/-- Specialization of `gaussianEntropicCrossCov_smul` to `c = ω ^ 2` and `ε = 1`. -/
theorem gaussianEntropicCrossCov_sq_smul (ω : ℝ) (A B : Matrix ι ι ℝ) :
    gaussianEntropicCrossCov (ω ^ 2) (ω ^ 2 • A) (ω ^ 2 • B) =
      ω ^ 2 • gaussianEntropicCrossCov 1 A B := by
  simpa only [mul_one] using gaussianEntropicCrossCov_smul (sq_nonneg ω) 1 A B

private def innerSqrtShifted (ε : ℝ) (A B : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  CFC.sqrt (CFC.sqrt A * B * CFC.sqrt A + (ε ^ 2 / 4 : ℝ) • 1) - (ε / 2 : ℝ) • 1

private lemma crossCov_eq_conj_innerSqrtShifted {A : Matrix ι ι ℝ} (hA : A.PosDef) (ε : ℝ)
    (B : Matrix ι ι ℝ) : gaussianEntropicCrossCov ε A B =
      CFC.sqrt A * innerSqrtShifted ε A B * (CFC.sqrt A)⁻¹ := by
  rw [gaussianEntropicCrossCov, innerSqrtShifted, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, mul_inv_posDef (posDef_cfc_sqrt hA)]

private lemma sq_innerSqrtShifted_add_smul {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    {ε : ℝ} (hε : 0 < ε) : innerSqrtShifted ε A B * innerSqrtShifted ε A B +
      ε • innerSqrtShifted ε A B = CFC.sqrt A * B * CFC.sqrt A := by
  set M := CFC.sqrt A * B * CFC.sqrt A + (ε ^ 2 / 4 : ℝ) • (1 : Matrix ι ι ℝ)
  have hM : M.PosDef := (posDef_conj_posDef (posDef_cfc_sqrt hA) hB).add
    (Matrix.PosDef.one.smul (by positivity))
  have hexp : innerSqrtShifted ε A B * innerSqrtShifted ε A B + ε • innerSqrtShifted ε A B =
      CFC.sqrt M * CFC.sqrt M - (ε ^ 2 / 4 : ℝ) • 1 := by
    simp only [innerSqrtShifted, M, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_sub, smul_smul]
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hexp, CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg, add_sub_cancel_right]

private lemma posDef_innerSqrtShifted {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    {ε : ℝ} (hε : 0 < ε) : (innerSqrtShifted ε A B).PosDef := by
  set S := CFC.sqrt A; set D := CFC.sqrt (S * B * S + (ε ^ 2 / 4 : ℝ) • (1 : Matrix ι ι ℝ))
  set Q := innerSqrtShifted ε A B
  have hSBS : (S * B * S).PosDef := posDef_conj_posDef (posDef_cfc_sqrt hA) hB
  have hD_psd : D.PosSemidef := (CFC.sqrt_nonneg _).posSemidef
  have hQ_herm : Q.IsHermitian := by
    rw [Matrix.IsHermitian, show Q = D - (ε / 2 : ℝ) • 1 from rfl, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one, hD_psd.isHermitian.eq]
  rw [hQ_herm.posDef_iff_eigenvalues_pos]; intro i; set v : ι → ℝ := ⇑(hQ_herm.eigenvectorBasis i)
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have hn : ‖hQ_herm.eigenvectorBasis i‖ = 0 := by rw [PiLp.norm_eq_of_L2]; simp [v, h0]
    linarith [hQ_herm.eigenvectorBasis.orthonormal.1 i]
  have hv_dot : 0 < v ⬝ᵥ v := by simpa using Matrix.PosDef.one.dotProduct_mulVec_pos hv_ne
  have hQv : Q *ᵥ v = hQ_herm.eigenvalues i • v := hQ_herm.mulVec_eigenvectorBasis i
  have hDv : D *ᵥ v = (hQ_herm.eigenvalues i + ε / 2) • v := by
    rw [show D = Q + (ε / 2 : ℝ) • 1 from (sub_add_cancel D _).symm, add_mulVec, hQv,
      smul_mulVec, one_mulVec, ← add_smul]
  have hD_nn : 0 ≤ (hQ_herm.eigenvalues i + ε / 2) * (v ⬝ᵥ v) := by
    simpa only [star_trivial, hDv, dotProduct_smul, smul_eq_mul] using
      hD_psd.dotProduct_mulVec_nonneg v
  have hSBS_v : (S * B * S) *ᵥ v = (hQ_herm.eigenvalues i ^ 2 + ε * hQ_herm.eigenvalues i) • v := by
    rw [← sq_innerSqrtShifted_add_smul hA hB hε, add_mulVec, ← mulVec_mulVec, hQv, mulVec_smul,
      hQv, smul_mulVec, hQv, smul_smul, smul_smul, ← add_smul, sq]
  have hSBS_pos : 0 < (hQ_herm.eigenvalues i ^ 2 + ε * hQ_herm.eigenvalues i) * (v ⬝ᵥ v) := by
    simpa only [star_trivial, hSBS_v, dotProduct_smul, smul_eq_mul] using
      hSBS.dotProduct_mulVec_pos hv_ne
  nlinarith [show 0 < hQ_herm.eigenvalues i + ε by nlinarith]

private lemma inv_mul_crossCov_eq_conj {A : Matrix ι ι ℝ} (hA : A.PosDef) (ε : ℝ)
    (B : Matrix ι ι ℝ) : A⁻¹ * gaussianEntropicCrossCov ε A B =
      (CFC.sqrt A)⁻¹ * innerSqrtShifted ε A B * (CFC.sqrt A)⁻¹ := by
  set S := CFC.sqrt A
  have hAinv : A⁻¹ = S⁻¹ * S⁻¹ := by
    rw [← CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg, Matrix.mul_inv_rev]
  rw [crossCov_eq_conj_innerSqrtShifted hA, hAinv]
  calc (S⁻¹ * S⁻¹) * (S * innerSqrtShifted ε A B * S⁻¹)
      = S⁻¹ * ((S⁻¹ * S) * innerSqrtShifted ε A B) * S⁻¹ := by simp only [Matrix.mul_assoc]
    _ = S⁻¹ * innerSqrtShifted ε A B * S⁻¹ := by
        rw [inv_mul_posDef (posDef_cfc_sqrt hA), Matrix.one_mul]

/-- `A⁻¹ * gaussianEntropicCrossCov ε A B` is positive definite for `A, B ≻ 0` and `ε > 0`. -/
theorem posDef_inv_mul_gaussianEntropicCrossCov {A B : Matrix ι ι ℝ} (hA : A.PosDef)
    (hB : B.PosDef) {ε : ℝ} (hε : 0 < ε) : (A⁻¹ * gaussianEntropicCrossCov ε A B).PosDef := by
  rw [inv_mul_crossCov_eq_conj hA]
  exact posDef_conj_posDef (posDef_cfc_sqrt hA).inv (posDef_innerSqrtShifted hA hB hε)

/-- `A⁻¹ * gaussianEntropicCrossCov ε A B` is symmetric for `A, B ≻ 0` and `ε > 0`. -/
theorem isSymm_inv_mul_gaussianEntropicCrossCov {A B : Matrix ι ι ℝ} (hA : A.PosDef)
    (hB : B.PosDef) {ε : ℝ} (hε : 0 < ε) : (A⁻¹ * gaussianEntropicCrossCov ε A B).IsSymm := by
  rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (posDef_inv_mul_gaussianEntropicCrossCov hA hB hε).isHermitian

/-- Symmetry `(gaussianEntropicCrossCov ε A B)ᵀ * A⁻¹ = A⁻¹ * gaussianEntropicCrossCov ε A B`. -/
theorem transpose_gaussianEntropicCrossCov_mul_inv {A B : Matrix ι ι ℝ} (hA : A.PosDef)
    (hB : B.PosDef) {ε : ℝ} (hε : 0 < ε) :
    (gaussianEntropicCrossCov ε A B)ᵀ * A⁻¹ = A⁻¹ * gaussianEntropicCrossCov ε A B := by
  have hAt : (A⁻¹)ᵀ = A⁻¹ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hA.inv.isHermitian.eq
  rw [← hAt, ← Matrix.transpose_mul, hAt, (isSymm_inv_mul_gaussianEntropicCrossCov hA hB hε).eq]

/-- **Quadratic Riccati equation**: `C * C + ε • C = A * B` for `gaussianEntropicCrossCov`. -/
theorem sq_gaussianEntropicCrossCov_add_smul {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    {ε : ℝ} (hε : 0 < ε) : gaussianEntropicCrossCov ε A B * gaussianEntropicCrossCov ε A B +
      ε • gaussianEntropicCrossCov ε A B = A * B := by
  set S := CFC.sqrt A; have hS : S.PosDef := posDef_cfc_sqrt hA
  rw [crossCov_eq_conj_innerSqrtShifted hA]
  calc (S * innerSqrtShifted ε A B * S⁻¹) * (S * innerSqrtShifted ε A B * S⁻¹) +
        ε • (S * innerSqrtShifted ε A B * S⁻¹)
      = S * (innerSqrtShifted ε A B * ((S⁻¹ * S) * innerSqrtShifted ε A B) +
          ε • innerSqrtShifted ε A B) * S⁻¹ := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_assoc]
    _ = (S * S) * B * (S * S⁻¹) := by
        rw [inv_mul_posDef hS, Matrix.one_mul, sq_innerSqrtShifted_add_smul hA hB hε]
        simp only [S, Matrix.mul_assoc]
    _ = A * B := by
        rw [CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg, mul_inv_posDef hS, Matrix.mul_one]

/-- **Schur complement identity**: `B - Cᵀ * A⁻¹ * C = ε • (A⁻¹ * C)`. -/
theorem schurComplement_gaussianEntropicCrossCov {A B : Matrix ι ι ℝ} (hA : A.PosDef)
    (hB : B.PosDef) {ε : ℝ} (hε : 0 < ε) :
    B - (gaussianEntropicCrossCov ε A B)ᵀ * A⁻¹ * gaussianEntropicCrossCov ε A B =
      ε • (A⁻¹ * gaussianEntropicCrossCov ε A B) := by
  have hquad := congrArg (A⁻¹ * ·) (sq_gaussianEntropicCrossCov_add_smul hA hB hε)
  simp only [Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc, inv_mul_posDef hA,
    Matrix.one_mul] at hquad
  rw [transpose_gaussianEntropicCrossCov_mul_inv hA hB hε, sub_eq_iff_eq_add, add_comm]
  exact hquad.symm

/-- Positive definiteness of the Schur complement `B - Cᵀ * A⁻¹ * C`. -/
theorem posDef_schurComplement_gaussianEntropicCrossCov {A B : Matrix ι ι ℝ} (hA : A.PosDef)
    (hB : B.PosDef) {ε : ℝ} (hε : 0 < ε) :
    (B - (gaussianEntropicCrossCov ε A B)ᵀ * A⁻¹ * gaussianEntropicCrossCov ε A B).PosDef := by
  rw [schurComplement_gaussianEntropicCrossCov hA hB hε]
  exact (posDef_inv_mul_gaussianEntropicCrossCov hA hB hε).smul hε

/-- Positive definiteness of the joint block covariance `gaussianEntropicCov ε A B`. -/
theorem posDef_gaussianEntropicCov {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    {ε : ℝ} (hε : 0 < ε) : (gaussianEntropicCov ε A B).PosDef := by
  let _ : Invertible A := Matrix.invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr hA.det_pos.ne')
  have hschur := posDef_schurComplement_gaussianEntropicCrossCov hA hB hε
  have hpsd : (gaussianEntropicCov ε A B).PosSemidef := by
    rw [gaussianEntropicCov_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.PosDef.fromBlocks₁₁ _ B hA).mpr hschur.posSemidef
  rw [hpsd.posDef_iff_det_ne_zero, gaussianEntropicCov_def, Matrix.det_fromBlocks₁₁,
    invOf_eq_nonsing_inv]
  exact (mul_pos hA.det_pos hschur.det_pos).ne'

/-- Square-root similarity makes `ε⁻¹ • gaussianEntropicCrossCov ε A B + 1` positive definite. -/
theorem posDef_conj_sqrt_smul_gaussianEntropicCrossCov_add_one {A B : Matrix ι ι ℝ} (hA : A.PosDef)
    (hB : B.PosDef) {ε : ℝ} (hε : 0 < ε) :
    ((CFC.sqrt A)⁻¹ * (ε⁻¹ • gaussianEntropicCrossCov ε A B + 1) * CFC.sqrt A).PosDef := by
  set S := CFC.sqrt A; have hinv_mul : S⁻¹ * S = 1 := inv_mul_posDef (posDef_cfc_sqrt hA)
  have heq : S⁻¹ * (ε⁻¹ • gaussianEntropicCrossCov ε A B + 1) * S =
      ε⁻¹ • innerSqrtShifted ε A B + 1 := by
    rw [crossCov_eq_conj_innerSqrtShifted hA, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one]
    calc ε⁻¹ • (S⁻¹ * (S * innerSqrtShifted ε A B * S⁻¹) * S) + S⁻¹ * S
        = ε⁻¹ • ((S⁻¹ * S) * innerSqrtShifted ε A B * (S⁻¹ * S)) + S⁻¹ * S := by
          simp only [S, Matrix.mul_assoc]
      _ = ε⁻¹ • innerSqrtShifted ε A B + 1 := by rw [hinv_mul, Matrix.one_mul, Matrix.mul_one]
  rw [heq]; exact ((posDef_innerSqrtShifted hA hB hε).smul (inv_pos.mpr hε)).add Matrix.PosDef.one

/-- Left multiplication by `A⁻¹` makes `ε⁻¹ • gaussianEntropicCrossCov ε A B + 1` SPD. -/
theorem posDef_inv_mul_smul_gaussianEntropicCrossCov_add_one {A B : Matrix ι ι ℝ} (hA : A.PosDef)
    (hB : B.PosDef) {ε : ℝ} (hε : 0 < ε) :
    (A⁻¹ * (ε⁻¹ • gaussianEntropicCrossCov ε A B + 1)).PosDef := by
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]
  exact ((posDef_inv_mul_gaussianEntropicCrossCov hA hB hε).smul (inv_pos.mpr hε)).add hA.inv

/-- Commuting specialization of `gaussianEntropicCrossCov`. -/
theorem gaussianEntropicCrossCov_eq_of_commute {A B : Matrix ι ι ℝ} (hA : A.PosDef)
    (hAB : Commute A B) (ε : ℝ) : gaussianEntropicCrossCov ε A B =
      CFC.sqrt (A * B + (ε ^ 2 / 4 : ℝ) • 1) - (ε / 2 : ℝ) • 1 := by
  set S := CFC.sqrt A; have hSS : S * S = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hSB : Commute S B := hAB.cfcₙ_nnreal NNReal.sqrt
  have hSA : Commute S A := by rw [← hSS]; exact Commute.mul_right rfl rfl
  have hSBS : S * B * S = A * B := by rw [hSB.eq, Matrix.mul_assoc, hSS, hAB.symm.eq]
  have hSD : Commute S (CFC.sqrt (A * B + (ε ^ 2 / 4 : ℝ) • 1)) :=
    (((hSA.mul_right hSB).add_right
      (Commute.smul_right (Commute.one_right S) _)).symm.cfcₙ_nnreal NNReal.sqrt).symm
  rw [gaussianEntropicCrossCov, hSBS, hSD.eq, Matrix.mul_assoc,
    mul_inv_posDef (posDef_cfc_sqrt hA), Matrix.mul_one]

/-- When `A` and `B` commute, `gaussianEntropicCrossCov ε A B` is positive definite. -/
theorem posDef_gaussianEntropicCrossCov_of_commute {A B : Matrix ι ι ℝ} (hA : A.PosDef)
    (hB : B.PosDef) (hAB : Commute A B) {ε : ℝ} (hε : 0 < ε) :
    (gaussianEntropicCrossCov ε A B).PosDef := by
  have hSS : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hSB : Commute (CFC.sqrt A) B := hAB.cfcₙ_nnreal NNReal.sqrt
  have hSBS : CFC.sqrt A * B * CFC.sqrt A = A * B := by
    rw [hSB.eq, Matrix.mul_assoc, hSS, hAB.symm.eq]
  rw [gaussianEntropicCrossCov_eq_of_commute hA hAB, ← hSBS]; exact posDef_innerSqrtShifted hA hB hε

/-- When `A` and `B` commute, `ε⁻¹ • gaussianEntropicCrossCov ε A B + 1` is positive definite. -/
theorem posDef_smul_gaussianEntropicCrossCov_add_one_of_commute {A B : Matrix ι ι ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (hAB : Commute A B) {ε : ℝ} (hε : 0 < ε) :
    (ε⁻¹ • gaussianEntropicCrossCov ε A B + 1).PosDef :=
  ((posDef_gaussianEntropicCrossCov_of_commute hA hB hAB hε).smul (inv_pos.mpr hε)).add
    Matrix.PosDef.one

private lemma schur_mul_smul_crossCov_add_one {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    {ε : ℝ} (hε : 0 < ε) : (B - (gaussianEntropicCrossCov ε A B)ᵀ * A⁻¹ *
      gaussianEntropicCrossCov ε A B) * (ε⁻¹ • gaussianEntropicCrossCov ε A B + 1) = B := by
  set C := gaussianEntropicCrossCov ε A B
  rw [schurComplement_gaussianEntropicCrossCov hA hB hε, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_inv_cancel₀ hε.ne', one_smul]
  calc A⁻¹ * C * C + ε • (A⁻¹ * C)
      = A⁻¹ * (C * C + ε • C) := by rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_assoc]
    _ = B := by rw [sq_gaussianEntropicCrossCov_add_smul hA hB hε, ← Matrix.mul_assoc,
        inv_mul_posDef hA, Matrix.one_mul]

/-- **Determinant product identity** for `gaussianEntropicCov` and `ε⁻¹ • C + 1`. -/
theorem det_gaussianEntropicCov_mul_det_smul_add_one {A B : Matrix ι ι ℝ} (hA : A.PosDef)
    (hB : B.PosDef) {ε : ℝ} (hε : 0 < ε) : (gaussianEntropicCov ε A B).det *
      (ε⁻¹ • gaussianEntropicCrossCov ε A B + 1).det = A.det * B.det := by
  let _ : Invertible A := Matrix.invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr hA.det_pos.ne')
  rw [gaussianEntropicCov_def, Matrix.det_fromBlocks₁₁, invOf_eq_nonsing_inv, mul_assoc,
    ← Matrix.det_mul, schur_mul_smul_crossCov_add_one hA hB hε]

/-- Strict positivity of `(ε⁻¹ • gaussianEntropicCrossCov ε A B + 1).det` for `A, B ≻ 0`. -/
theorem det_smul_gaussianEntropicCrossCov_add_one_pos {A B : Matrix ι ι ℝ} (hA : A.PosDef)
    (hB : B.PosDef) {ε : ℝ} (hε : 0 < ε) : 0 < (ε⁻¹ • gaussianEntropicCrossCov ε A B + 1).det := by
  nlinarith [det_gaussianEntropicCov_mul_det_smul_add_one hA hB hε,
    (posDef_gaussianEntropicCov hA hB hε).det_pos, mul_pos hA.det_pos hB.det_pos]

/-- **Block precision formula**: `(gaussianEntropicCov ε A B)⁻¹` has off-diagonal `-(ε⁻¹ • 1)`. -/
theorem inv_gaussianEntropicCov {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    {ε : ℝ} (hε : 0 < ε) : (gaussianEntropicCov ε A B)⁻¹ =
      Matrix.fromBlocks (A⁻¹ + ε⁻¹ • (A⁻¹ * gaussianEntropicCrossCov ε A B))
        (-(ε⁻¹ • 1)) (-(ε⁻¹ • 1)) ((ε • (A⁻¹ * gaussianEntropicCrossCov ε A B))⁻¹) := by
  set C := gaussianEntropicCrossCov ε A B; set K := ε • (A⁻¹ * C)
  have hAAinv : A * A⁻¹ = 1 := mul_inv_posDef hA
  have hKKinv : K * K⁻¹ = 1 :=
    mul_inv_posDef ((posDef_inv_mul_gaussianEntropicCrossCov hA hB hε).smul hε)
  have hCtAinv : Cᵀ * A⁻¹ = A⁻¹ * C := transpose_gaussianEntropicCrossCov_mul_inv hA hB hε
  have hCK₂ : C * K⁻¹ = ε⁻¹ • A := by
    have h1 : ε • (C * K⁻¹) = A := by
      calc ε • (C * K⁻¹) = A * (K * K⁻¹) := by
            simp only [K, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, hAAinv,
              Matrix.one_mul]
        _ = A := by rw [hKKinv, Matrix.mul_one]
    simpa [inv_smul_smul₀ hε.ne'] using congrArg (ε⁻¹ • ·) h1
  have hBK₂ : B * K⁻¹ = ε⁻¹ • Cᵀ + 1 := by
    have h1 : (ε⁻¹ • Cᵀ + 1) * K = B := by
      rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        inv_mul_cancel₀ hε.ne', one_smul, ← Matrix.mul_assoc,
        show K = B - Cᵀ * A⁻¹ * C from (schurComplement_gaussianEntropicCrossCov hA hB hε).symm,
        add_sub_cancel]
    rw [← h1, Matrix.mul_assoc, hKKinv, Matrix.mul_one]
  refine Matrix.inv_eq_right_inv ?_
  rw [gaussianEntropicCov_def, Matrix.fromBlocks_multiply]
  have h11 : A * (A⁻¹ + ε⁻¹ • (A⁻¹ * C)) + C * -(ε⁻¹ • 1) = 1 := by
    rw [Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc, hAAinv, Matrix.one_mul,
      Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_one, add_neg_cancel_right]
  have h12 : A * -(ε⁻¹ • 1) + C * K⁻¹ = 0 := by
    rw [Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_one, hCK₂, neg_add_cancel]
  have h21 : Cᵀ * (A⁻¹ + ε⁻¹ • (A⁻¹ * C)) + B * -(ε⁻¹ • 1) = 0 := by
    have hb := eq_add_of_sub_eq (schurComplement_gaussianEntropicCrossCov hA hB hε)
    rw [Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc, hCtAinv, Matrix.mul_neg,
      Matrix.mul_smul, Matrix.mul_one, hb, hCtAinv, smul_add, smul_smul,
      inv_mul_cancel₀ hε.ne', one_smul]; abel
  have h22 : Cᵀ * -(ε⁻¹ • 1) + B * K⁻¹ = 1 := by
    rw [Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_one, hBK₂, neg_add_cancel_left]
  rw [h11, h12, h21, h22, Matrix.fromBlocks_one]

/-! ### 2. Gaussian Entropic Plan, Moments, Mutual Information, and Schrödinger Potentials -/

omit [DecidableEq ι] in
private lemma trace_fromBlocks (P Q R T : Matrix ι ι ℝ) :
    (Matrix.fromBlocks P Q R T).trace = P.trace + T.trace := by
  simp [Matrix.trace, Fintype.sum_sum_type]

private lemma posDef_fromBlocks_zero {κ : Type*} [Finite κ] {A B : Matrix κ κ ℝ}
    (hA : A.PosDef) (hB : B.PosDef) : (Matrix.fromBlocks A 0 0 B).PosDef := by
  have := Fintype.ofFinite κ; classical
  let _ : Invertible A := Matrix.invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr hA.det_pos.ne')
  have hpsd : (Matrix.fromBlocks A 0 0 B).PosSemidef := by
    simpa using (Matrix.PosDef.fromBlocks₁₁ (0 : Matrix κ κ ℝ) B hA).mpr
      (by simpa using hB.posSemidef)
  rw [hpsd.posDef_iff_det_ne_zero, Matrix.det_fromBlocks_zero₁₂]
  exact (mul_pos hA.det_pos hB.det_pos).ne'

/-- Optimal joint Gaussian coupling for quadratic entropic transport at regularization `ε`. -/
def gaussianEntropicPlan (ε : ℝ) (a b : EuclideanSpace ℝ ι) (A B : Matrix ι ι ℝ) :
    Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
  (multivariateGaussian (EuclideanSpace.sumEquivProd.symm (a, b))
    (gaussianEntropicCov ε A B)).map EuclideanSpace.sumEquivProd

/-- Definitional expansion of `gaussianEntropicPlan`. -/
theorem gaussianEntropicPlan_def (ε : ℝ) (a b : EuclideanSpace ℝ ι) (A B : Matrix ι ι ℝ) :
    gaussianEntropicPlan ε a b A B = (multivariateGaussian (EuclideanSpace.sumEquivProd.symm (a, b))
      (gaussianEntropicCov ε A B)).map EuclideanSpace.sumEquivProd := by rfl

/-- `gaussianEntropicPlan ε a b A B` is a Borel probability measure. -/
instance instIsProbabilityMeasureGaussianEntropicPlan (ε : ℝ) (a b : EuclideanSpace ℝ ι)
    (A B : Matrix ι ι ℝ) : IsProbabilityMeasure (gaussianEntropicPlan ε a b A B) := by
  rw [gaussianEntropicPlan_def]; infer_instance

/-- `gaussianEntropicPlan ε a b A B` is a Gaussian measure on the product Euclidean space. -/
instance instIsGaussianGaussianEntropicPlan (ε : ℝ) (a b : EuclideanSpace ℝ ι)
    (A B : Matrix ι ι ℝ) : IsGaussian (gaussianEntropicPlan ε a b A B) := by
  rw [gaussianEntropicPlan_def]
  change IsGaussian ((multivariateGaussian _ _).map (EuclideanSpace.sumEquivProd :
    EuclideanSpace ℝ (ι ⊕ ι) → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)); infer_instance

/-- First quadratic Schrödinger potential `φ` for `gaussianEntropicPlan ε a b A B`. -/
def gaussianEntropicPotentialFst (ε : ℝ) (a b : EuclideanSpace ℝ ι) (A B : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  (ε / 2 : ℝ) * Real.log ((ε⁻¹ • gaussianEntropicCrossCov ε A B + 1).det) + (1 / 2 : ℝ) *
    (‖x - b‖ ^ 2 - ‖a - b‖ ^ 2 -
      ⟪x - a, (A⁻¹ * gaussianEntropicCrossCov ε A B).toEuclideanLin (x - a)⟫)

/-- Definitional expansion of `gaussianEntropicPotentialFst`. -/
theorem gaussianEntropicPotentialFst_def (ε : ℝ) (a b : EuclideanSpace ℝ ι) (A B : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) : gaussianEntropicPotentialFst ε a b A B x =
      (ε / 2 : ℝ) * Real.log ((ε⁻¹ • gaussianEntropicCrossCov ε A B + 1).det) + (1 / 2 : ℝ) *
        (‖x - b‖ ^ 2 - ‖a - b‖ ^ 2 -
          ⟪x - a, (A⁻¹ * gaussianEntropicCrossCov ε A B).toEuclideanLin (x - a)⟫) := by rfl

/-- Second quadratic Schrödinger potential `ψ` for `gaussianEntropicPlan ε a b A B`. -/
def gaussianEntropicPotentialSnd (ε : ℝ) (a b : EuclideanSpace ℝ ι) (A B : Matrix ι ι ℝ)
    (y : EuclideanSpace ℝ ι) : ℝ :=
  (1 / 2 : ℝ) * (‖y - a‖ ^ 2 +
    ε * ⟪y - b, (B⁻¹ - (ε • (A⁻¹ * gaussianEntropicCrossCov ε A B))⁻¹).toEuclideanLin (y - b)⟫)

/-- Definitional expansion of `gaussianEntropicPotentialSnd`. -/
theorem gaussianEntropicPotentialSnd_def (ε : ℝ) (a b : EuclideanSpace ℝ ι) (A B : Matrix ι ι ℝ)
    (y : EuclideanSpace ℝ ι) : gaussianEntropicPotentialSnd ε a b A B y =
      (1 / 2 : ℝ) * (‖y - a‖ ^ 2 + ε * ⟪y - b,
        (B⁻¹ - (ε • (A⁻¹ * gaussianEntropicCrossCov ε A B))⁻¹).toEuclideanLin (y - b)⟫) := by rfl

private lemma inner_fromBlocks_sumEquivProd_symm (P Q R T : Matrix ι ι ℝ)
    (u v : EuclideanSpace ℝ ι) : ⟪EuclideanSpace.sumEquivProd.symm (u, v),
      (Matrix.fromBlocks P Q R T).toEuclideanLin (EuclideanSpace.sumEquivProd.symm (u, v))⟫ =
      ⟪u, P.toEuclideanLin u⟫ + ⟪u, Q.toEuclideanLin v⟫ +
        ⟪v, R.toEuclideanLin u⟫ + ⟪v, T.toEuclideanLin v⟫ := by
  have hinl (i : ι) :
      (EuclideanSpace.sumEquivProd.symm (u, v)).ofLp (Sum.inl i) = u.ofLp i := by simp
  have hinr (i : ι) :
      (EuclideanSpace.sumEquivProd.symm (u, v)).ofLp (Sum.inr i) = v.ofLp i := by simp
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hinl, hinr, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    add_mul, Finset.sum_add_distrib]; ring

/-- `gaussianEntropicPlan ε a b A B` couples the two marginal multivariate Gaussians. -/
theorem isCoupling_gaussianEntropicPlan (a b : EuclideanSpace ℝ ι) {A B : Matrix ι ι ℝ}
    (hA : A.PosDef) (hB : B.PosDef) {ε : ℝ} (hε : 0 < ε) : TauCeti.IsCoupling
      (gaussianEntropicPlan ε a b A B) (multivariateGaussian a A) (multivariateGaussian b B) := by
  have hpsd := (posDef_gaussianEntropicCov hA hB hε).posSemidef
  refine ⟨?_, ?_⟩
  · rw [Measure.fst, gaussianEntropicPlan_def, Measure.map_map (by fun_prop) (by fun_prop)]
    change (multivariateGaussian _ _).map (fun x ↦ WithLp.toLp 2 fun i ↦ x (Sum.inl i)) = _
    rw [TauCeti.Probability.map_comp_multivariateGaussian _ hpsd Sum.inl]; congr 1
  · rw [Measure.snd, gaussianEntropicPlan_def, Measure.map_map (by fun_prop) (by fun_prop)]
    change (multivariateGaussian _ _).map (fun x ↦ WithLp.toLp 2 fun i ↦ x (Sum.inr i)) = _
    rw [TauCeti.Probability.map_comp_multivariateGaussian _ hpsd Sum.inr]; congr 1

/-- Cross-covariance of `gaussianEntropicPlan ε a b A B` equals `gaussianEntropicCrossCov ε A B`. -/
theorem covariance_gaussianEntropicPlan (a b : EuclideanSpace ℝ ι) {A B : Matrix ι ι ℝ}
    (hA : A.PosDef) (hB : B.PosDef) {ε : ℝ} (hε : 0 < ε) (i j : ι) :
    cov[fun z ↦ z.1 i, fun z ↦ z.2 j; gaussianEntropicPlan ε a b A B] =
      gaussianEntropicCrossCov ε A B i j := by
  have hpsd := (posDef_gaussianEntropicCov hA hB hε).posSemidef
  rw [covariance, gaussianEntropicPlan_def,
    integral_map EuclideanSpace.sumEquivProd.continuous.aemeasurable (by fun_prop),
    integral_map EuclideanSpace.sumEquivProd.continuous.aemeasurable (by fun_prop),
    integral_map EuclideanSpace.sumEquivProd.continuous.aemeasurable (by fun_prop)]
  have hentry := covariance_eval_multivariateGaussian
    (μ := EuclideanSpace.sumEquivProd.symm (a, b)) hpsd (Sum.inl i) (Sum.inr j)
  rw [covariance] at hentry
  exact (integral_congr_ae (.of_forall fun _ ↦ rfl)).trans
    (hentry.trans (by simp [gaussianEntropicCov_def]))

/-- **Exact quadratic cost expectation** under `gaussianEntropicPlan ε a b A B`. -/
theorem integral_norm_sub_sq_gaussianEntropicPlan (a b : EuclideanSpace ℝ ι) {A B : Matrix ι ι ℝ}
    (hA : A.PosDef) (hB : B.PosDef) {ε : ℝ} (hε : 0 < ε) :
    ∫ z, ((1 / 2 : ℝ) * ‖z.1 - z.2‖ ^ 2) ∂gaussianEntropicPlan ε a b A B = (1 / 2 : ℝ) * ‖a - b‖ ^ 2
      + (1 / 2 : ℝ) * (A.trace + B.trace - 2 * (gaussianEntropicCrossCov ε A B).trace) := by
  set m₀ := EuclideanSpace.sumEquivProd.symm (a, b); set S_cov := gaussianEntropicCov ε A B
  set L : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := Matrix.fromBlocks 1 (-1) (-1) 1
  have hS : S_cov.PosDef := posDef_gaussianEntropicCov hA hB hε
  have hL : L.IsHermitian := Matrix.IsHermitian.fromBlocks isHermitian_one (by simp) isHermitian_one
  have hpt (u v : EuclideanSpace ℝ ι) : ⟪EuclideanSpace.sumEquivProd.symm (u, v),
      L.toEuclideanLin (EuclideanSpace.sumEquivProd.symm (u, v))⟫ = ‖u - v‖ ^ 2 := by
    rw [inner_fromBlocks_sumEquivProd_symm]
    simp only [Matrix.toLpLin_one, LinearMap.id_apply, map_neg, LinearMap.neg_apply,
      inner_neg_right, norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_comm v u]; ring
  have hmap : ∫ z, ‖z.1 - z.2‖ ^ 2 ∂gaussianEntropicPlan ε a b A B =
      ∫ w, ⟪w - 0, L.toEuclideanLin (w - 0)⟫ ∂multivariateGaussian m₀ S_cov := by
    rw [gaussianEntropicPlan_def,
      integral_map EuclideanSpace.sumEquivProd.continuous.aemeasurable (by fun_prop)]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    have hw := hpt (EuclideanSpace.sumEquivProd w).1 (EuclideanSpace.sumEquivProd w).2
    rw [Prod.mk.eta, EuclideanSpace.sumEquivProd.symm_apply_apply w] at hw
    simpa only [sub_zero] using hw.symm
  have htr : (L * S_cov).trace =
      A.trace + B.trace - 2 * (gaussianEntropicCrossCov ε A B).trace := by
    rw [show S_cov = _ from gaussianEntropicCov_def ε A B, Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.neg_mul, trace_fromBlocks, Matrix.trace_add,
      Matrix.trace_neg, Matrix.trace_transpose]; ring
  rw [integral_const_mul, hmap,
    integral_inner_toEuclideanLin_sub_eq_trace_add IsGaussian.memLp_two_id hL 0,
    integral_id_multivariateGaussian, covMatrix_multivariateGaussian m₀ hS.posSemidef,
    sub_zero, hpt a b, htr]; ring

private lemma map_sumEquivProd_fromBlocks_zero (a b : EuclideanSpace ℝ ι) {A B : Matrix ι ι ℝ}
    (hA : A.PosDef) (hB : B.PosDef) :
    (multivariateGaussian (EuclideanSpace.sumEquivProd.symm (a, b))
      (Matrix.fromBlocks A 0 0 B)).map EuclideanSpace.sumEquivProd =
      (multivariateGaussian a A).prod (multivariateGaussian b B) := by
  set m₀ := EuclideanSpace.sumEquivProd.symm (a, b)
  set S₀ := Matrix.fromBlocks A (0 : Matrix ι ι ℝ) 0 B
  have hS₀ : S₀.PosSemidef := (posDef_fromBlocks_zero hA hB).posSemidef
  have hind : IndepFun (fun x ↦ (EuclideanSpace.sumEquivProd x).1)
      (fun x ↦ (EuclideanSpace.sumEquivProd x).2) (multivariateGaussian m₀ S₀) :=
    (TauCeti.Probability.indepFun_sumEquivProd_multivariateGaussian_iff m₀ hS₀).mpr (by ext; rfl)
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)).mp hind
  have hfst : (multivariateGaussian m₀ S₀).map (fun x ↦ (EuclideanSpace.sumEquivProd x).1) =
      multivariateGaussian a A := by
    change (multivariateGaussian m₀ S₀).map (fun x ↦ WithLp.toLp 2 fun i ↦ x (Sum.inl i)) = _
    rw [TauCeti.Probability.map_comp_multivariateGaussian _ hS₀ Sum.inl]; congr 1
  have hsnd : (multivariateGaussian m₀ S₀).map (fun x ↦ (EuclideanSpace.sumEquivProd x).2) =
      multivariateGaussian b B := by
    change (multivariateGaussian m₀ S₀).map (fun x ↦ WithLp.toLp 2 fun i ↦ x (Sum.inr i)) = _
    rw [TauCeti.Probability.map_comp_multivariateGaussian _ hS₀ Sum.inr]; congr 1
  simpa only [hfst, hsnd] using hprod

private lemma klDiv_map_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have hsymm (ρ : Measure α) : (ρ.map e).map e.symm = ρ := by
    rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]
  simpa only [hsymm] using klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable

private lemma inv_fromBlocks_zero {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    (Matrix.fromBlocks A 0 0 B)⁻¹ = Matrix.fromBlocks A⁻¹ 0 0 B⁻¹ :=
  Matrix.inv_eq_right_inv
    (by simp [Matrix.fromBlocks_multiply, mul_inv_posDef hA, mul_inv_posDef hB])

/-- **Real-valued mutual information formula** for `gaussianEntropicPlan ε a b A B`. -/
theorem toReal_klDiv_gaussianEntropicPlan_prod (a b : EuclideanSpace ℝ ι) {A B : Matrix ι ι ℝ}
    (hA : A.PosDef) (hB : B.PosDef) {ε : ℝ} (hε : 0 < ε) :
    (klDiv (gaussianEntropicPlan ε a b A B)
      ((multivariateGaussian a A).prod (multivariateGaussian b B))).toReal =
      (1 / 2 : ℝ) * Real.log ((ε⁻¹ • gaussianEntropicCrossCov ε A B + 1).det) := by
  let e := (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι) (κ := ι)).toHomeomorph.toMeasurableEquiv
  set m₀ := EuclideanSpace.sumEquivProd.symm (a, b); set S_cov := gaussianEntropicCov ε A B
  set S₀ := Matrix.fromBlocks A (0 : Matrix ι ι ℝ) 0 B
  have hS : S_cov.PosDef := posDef_gaussianEntropicCov hA hB hε
  have hS₀ : S₀.PosDef := posDef_fromBlocks_zero hA hB
  have hmap₁ : gaussianEntropicPlan ε a b A B = (multivariateGaussian m₀ S_cov).map e := rfl
  have hmap₂ : (multivariateGaussian a A).prod (multivariateGaussian b B) =
      (multivariateGaussian m₀ S₀).map e := (map_sumEquivProd_fromBlocks_zero a b hA hB).symm
  have htr : (S₀⁻¹ * S_cov).trace = (Fintype.card (ι ⊕ ι) : ℝ) := by
    rw [inv_fromBlocks_zero hA hB, show S_cov = _ from gaussianEntropicCov_def ε A B,
      Matrix.fromBlocks_multiply]
    simp [trace_fromBlocks, inv_mul_posDef hA, inv_mul_posDef hB, Fintype.card_sum, Nat.cast_add]
  have hdet : S₀.det / S_cov.det = (ε⁻¹ • gaussianEntropicCrossCov ε A B + 1).det := by
    rw [show S₀.det = A.det * B.det from Matrix.det_fromBlocks_zero₁₂ A 0 B,
      ← det_gaussianEntropicCov_mul_det_smul_add_one hA hB hε,
      mul_div_cancel_left₀ _ hS.det_pos.ne']
  rw [hmap₁, hmap₂, klDiv_map_measurableEquiv,
    toReal_klDiv_multivariateGaussian_same_mean m₀ hS hS₀, htr, hdet]; ring

/-- **Extended-nonnegative mutual information formula** for `gaussianEntropicPlan ε a b A B`. -/
theorem klDiv_gaussianEntropicPlan_prod (a b : EuclideanSpace ℝ ι) {A B : Matrix ι ι ℝ}
    (hA : A.PosDef) (hB : B.PosDef) {ε : ℝ} (hε : 0 < ε) :
    klDiv (gaussianEntropicPlan ε a b A B)
      ((multivariateGaussian a A).prod (multivariateGaussian b B)) =
      ENNReal.ofReal ((1 / 2 : ℝ) * Real.log ((ε⁻¹ • gaussianEntropicCrossCov ε A B + 1).det)) := by
  let e := (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι) (κ := ι)).toHomeomorph.toMeasurableEquiv
  set m₀ := EuclideanSpace.sumEquivProd.symm (a, b)
  have hne : klDiv (gaussianEntropicPlan ε a b A B)
      ((multivariateGaussian a A).prod (multivariateGaussian b B)) ≠ ∞ := by
    rw [gaussianEntropicPlan_def, ← map_sumEquivProd_fromBlocks_zero a b hA hB]
    change klDiv ((multivariateGaussian m₀ _).map e) ((multivariateGaussian m₀ _).map e) ≠ ∞
    rw [klDiv_map_measurableEquiv]
    exact klDiv_multivariateGaussian_ne_top (posDef_gaussianEntropicCov hA hB hε)
      (posDef_fromBlocks_zero hA hB)
  rw [← ENNReal.ofReal_toReal hne, toReal_klDiv_gaussianEntropicPlan_prod a b hA hB hε]

/-- `gaussianEntropicPotentialFst ε a b A B` is integrable under `multivariateGaussian a A`. -/
theorem integrable_gaussianEntropicPotentialFst (ε : ℝ) (a b : EuclideanSpace ℝ ι)
    (A B : Matrix ι ι ℝ) :
    Integrable (gaussianEntropicPotentialFst ε a b A B) (multivariateGaussian a A) := by
  have hnorm : Integrable (fun x : EuclideanSpace ℝ ι ↦ ‖x - b‖ ^ 2) (multivariateGaussian a A) :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).mp
      (IsGaussian.memLp_two_id.sub (memLp_const b))
  have hquad := integrable_inner_toEuclideanLin_sub_of_memLp_two
    (P := multivariateGaussian a A) IsGaussian.memLp_two_id (A⁻¹ * gaussianEntropicCrossCov ε A B) a
  exact (integrable_const _).add (((hnorm.sub (integrable_const _)).sub hquad).const_mul _)

/-- `gaussianEntropicPotentialSnd ε a b A B` is integrable under `multivariateGaussian b B`. -/
theorem integrable_gaussianEntropicPotentialSnd (ε : ℝ) (a b : EuclideanSpace ℝ ι)
    (A B : Matrix ι ι ℝ) :
    Integrable (gaussianEntropicPotentialSnd ε a b A B) (multivariateGaussian b B) := by
  have hnorm : Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖y - a‖ ^ 2) (multivariateGaussian b B) :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).mp
      (IsGaussian.memLp_two_id.sub (memLp_const a))
  have hquad := integrable_inner_toEuclideanLin_sub_of_memLp_two
    (P := multivariateGaussian b B) IsGaussian.memLp_two_id
    (B⁻¹ - (ε • (A⁻¹ * gaussianEntropicCrossCov ε A B))⁻¹) b
  exact (hnorm.add (hquad.const_mul _)).const_mul _

omit [DecidableEq ι] in
private lemma two_mul_inner_sub_sub (x y a b : EuclideanSpace ℝ ι) :
    2 * ⟪x - a, y - b⟫ = ‖x - b‖ ^ 2 + ‖y - a‖ ^ 2 - ‖a - b‖ ^ 2 - ‖x - y‖ ^ 2 := by
  simp only [norm_sub_sq_real, inner_sub_left, inner_sub_right]; linarith [real_inner_comm y a]

/-- **Multiplicative Schrödinger density factorization** of `gaussianEntropicPlan ε a b A B`. -/
theorem gaussianEntropicPlan_eq_withDensity_prod (a b : EuclideanSpace ℝ ι) {A B : Matrix ι ι ℝ}
    (hA : A.PosDef) (hB : B.PosDef) {ε : ℝ} (hε : 0 < ε) : gaussianEntropicPlan ε a b A B =
      ((multivariateGaussian a A).prod (multivariateGaussian b B)).withDensity fun z ↦
        ENNReal.ofReal (Real.exp ((gaussianEntropicPotentialFst ε a b A B z.1 +
          gaussianEntropicPotentialSnd ε a b A B z.2 - (1 / 2 : ℝ) * ‖z.1 - z.2‖ ^ 2) / ε)) := by
  let e := (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι) (κ := ι)).toHomeomorph.toMeasurableEquiv
  set m₀ := EuclideanSpace.sumEquivProd.symm (a, b); set S_cov := gaussianEntropicCov ε A B
  set S₀ := Matrix.fromBlocks A (0 : Matrix ι ι ℝ) 0 B
  have hS : S_cov.PosDef := posDef_gaussianEntropicCov hA hB hε
  have hS₀ : S₀.PosDef := posDef_fromBlocks_zero hA hB
  have hP_eq : multivariateGaussian m₀ S_cov = (multivariateGaussian m₀ S₀).withDensity fun w ↦
      ENNReal.ofReal (multivariateGaussianPDFReal m₀ S_cov w /
        multivariateGaussianPDFReal m₀ S₀ w) := by
    rw [multivariateGaussian_eq_withDensity hS m₀, multivariateGaussian_eq_withDensity hS₀ m₀,
      ← withDensity_mul volume (measurable_multivariateGaussianPDF m₀ S₀) ?_]
    · congr 1; ext w; have hq_pos := multivariateGaussianPDFReal_pos hS₀.det_pos m₀ w
      rw [Pi.mul_apply, multivariateGaussianPDF_def, multivariateGaussianPDF_def,
        ← ENNReal.ofReal_mul hq_pos.le, mul_div_cancel₀ _ hq_pos.ne']
    · exact ((measurable_multivariateGaussianPDFReal m₀ S_cov).div
        (measurable_multivariateGaussianPDFReal m₀ S₀)).ennreal_ofReal
  have hpush : gaussianEntropicPlan ε a b A B =
      ((multivariateGaussian a A).prod (multivariateGaussian b B)).withDensity fun z ↦
        ENNReal.ofReal (multivariateGaussianPDFReal m₀ S_cov (e.symm z) /
          multivariateGaussianPDFReal m₀ S₀ (e.symm z)) := by
    change (multivariateGaussian m₀ S_cov).map e = _
    rw [hP_eq, MeasurableEquiv.map_withDensity, ← map_sumEquivProd_fromBlocks_zero a b hA hB]; rfl
  rw [hpush]; congr 1; ext ⟨x, y⟩; congr 1
  have hsymm_eq : e.symm (x, y) - m₀ = EuclideanSpace.sumEquivProd.symm (x - a, y - b) := by
    change EuclideanSpace.sumEquivProd.symm (x, y) - EuclideanSpace.sumEquivProd.symm (a, b) = _
    rw [← map_sub]; rfl
  have hdet_eq : S₀.det / S_cov.det = (ε⁻¹ • gaussianEntropicCrossCov ε A B + 1).det := by
    rw [show S₀.det = A.det * B.det from Matrix.det_fromBlocks_zero₁₂ A 0 B,
      ← det_gaussianEntropicCov_mul_det_smul_add_one hA hB hε,
      mul_div_cancel_left₀ _ hS.det_pos.ne']
  have hpi_ne : (2 * Real.pi) ^ (-(Fintype.card (ι ⊕ ι) : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hdet_ratio : S_cov.det ^ (-(1 : ℝ) / 2) / S₀.det ^ (-(1 : ℝ) / 2) =
      Real.exp ((1 / 2 : ℝ) * Real.log ((ε⁻¹ • gaussianEntropicCrossCov ε A B + 1).det)) := by
    rw [Real.rpow_def_of_pos hS.det_pos, Real.rpow_def_of_pos hS₀.det_pos, ← Real.exp_sub,
      ← hdet_eq, Real.log_div hS₀.det_pos.ne' hS.det_pos.ne']; congr 1; ring
  have hBsub : ⟪y - b, (B⁻¹ - (ε • (A⁻¹ * gaussianEntropicCrossCov ε A B))⁻¹).toEuclideanLin
        (y - b)⟫ = ⟪y - b, B⁻¹.toEuclideanLin (y - b)⟫ -
      ⟪y - b, ((ε • (A⁻¹ * gaussianEntropicCrossCov ε A B))⁻¹).toEuclideanLin (y - b)⟫ := by
    rw [map_sub Matrix.toEuclideanLin, LinearMap.sub_apply, inner_sub_right]
  have hquad_diff : ⟪e.symm (x, y) - m₀, S₀⁻¹.toEuclideanLin (e.symm (x, y) - m₀)⟫ -
      ⟪e.symm (x, y) - m₀, S_cov⁻¹.toEuclideanLin (e.symm (x, y) - m₀)⟫ =
      -ε⁻¹ * ⟪x - a, (A⁻¹ * gaussianEntropicCrossCov ε A B).toEuclideanLin (x - a)⟫ +
        ε⁻¹ * (‖x - b‖ ^ 2 + ‖y - a‖ ^ 2 - ‖a - b‖ ^ 2 - ‖x - y‖ ^ 2) +
        ⟪y - b, (B⁻¹ - (ε • (A⁻¹ * gaussianEntropicCrossCov ε A B))⁻¹).toEuclideanLin (y - b)⟫ := by
    rw [hBsub, hsymm_eq, inv_fromBlocks_zero hA hB, show S_cov = _ from rfl,
      inv_gaussianEntropicCov hA hB hε, inner_fromBlocks_sumEquivProd_symm,
      inner_fromBlocks_sumEquivProd_symm]
    simp only [map_zero, LinearMap.zero_apply, inner_zero_right, map_add, map_neg, map_smul,
      LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply, Matrix.toLpLin_one,
      LinearMap.id_apply, inner_add_right, inner_neg_right, inner_smul_right]
    rw [real_inner_comm (x - a) (y - b)]
    linear_combination ε⁻¹ * two_mul_inner_sub_sub x y a b
  rw [multivariateGaussianPDFReal_def, multivariateGaussianPDFReal_def]; dsimp only
  rw [mul_assoc, mul_assoc, mul_div_mul_left _ _ hpi_ne, ← div_mul_div_comm, hdet_ratio,
    ← Real.exp_sub, ← Real.exp_add]; congr 1
  have hexp_eq : -⟪e.symm (x, y) - m₀, S_cov⁻¹.toEuclideanLin (e.symm (x, y) - m₀)⟫ / 2 -
      -⟪e.symm (x, y) - m₀, S₀⁻¹.toEuclideanLin (e.symm (x, y) - m₀)⟫ / 2 =
      (⟪e.symm (x, y) - m₀, S₀⁻¹.toEuclideanLin (e.symm (x, y) - m₀)⟫ -
        ⟪e.symm (x, y) - m₀, S_cov⁻¹.toEuclideanLin (e.symm (x, y) - m₀)⟫) / 2 := by ring
  rw [hexp_eq, hquad_diff, gaussianEntropicPotentialFst_def, gaussianEntropicPotentialSnd_def,
    eq_div_iff hε.ne']
  linear_combination ((-⟪x - a, (A⁻¹ * gaussianEntropicCrossCov ε A B).toEuclideanLin (x - a)⟫ +
    (‖x - b‖ ^ 2 + ‖y - a‖ ^ 2 - ‖a - b‖ ^ 2 - ‖x - y‖ ^ 2)) / 2) * inv_mul_cancel₀ hε.ne'

/-! ### 3. Main Theorem: Closed-Form Entropic Transport Cost and Unique Attainment -/

/-- **Attainment of `TauCeti.entropicTransportCost`** by `gaussianEntropicPlan ε a b A B`. -/
theorem lintegral_add_mul_klDiv_gaussianEntropicPlan (a b : EuclideanSpace ℝ ι)
    {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef) {ε : ℝ≥0} (hε : ε ≠ 0) :
    let c : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ≥0∞ :=
      fun z ↦ ENNReal.ofReal ((1 / 2 : ℝ) * ‖z.1 - z.2‖ ^ 2)
    (∫⁻ z, c z ∂gaussianEntropicPlan ε a b A B) +
      ε * klDiv (gaussianEntropicPlan ε a b A B)
        ((multivariateGaussian a A).prod (multivariateGaussian b B)) =
      TauCeti.entropicTransportCost c ε (multivariateGaussian a A) (multivariateGaussian b B) := by
  intro c; have hε_pos : (0 : ℝ) < ε := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hε)
  have hc_meas : AEMeasurable c ((multivariateGaussian a A).prod (multivariateGaussian b B)) := by
    dsimp [c]; fun_prop
  have hdens : gaussianEntropicPlan ε a b A B =
      ((multivariateGaussian a A).prod (multivariateGaussian b B)).withDensity fun z ↦
        ENNReal.ofReal (Real.exp ((gaussianEntropicPotentialFst ε a b A B z.1 +
          gaussianEntropicPotentialSnd ε a b A B z.2 - (c z).toReal) / ε)) := by
    convert gaussianEntropicPlan_eq_withDensity_prod a b hA hB hε_pos using 3 with z
    rw [ENNReal.toReal_ofReal (by positivity)]
  exact (isCoupling_gaussianEntropicPlan a b hA hB hε_pos)
    |>.lintegral_add_mul_klDiv_eq_entropicTransportCost_of_eq_withDensity
      hc_meas (.of_forall fun _ ↦ ENNReal.ofReal_ne_top) hε hdens
      (integrable_gaussianEntropicPotentialFst ε a b A B)
      (integrable_gaussianEntropicPotentialSnd ε a b A B)

/-- **Closed-form Gaussian entropic optimal transport cost** for cost `(1 / 2) ‖x - y‖²`. -/
theorem entropicTransportCost_half_norm_sub_sq_multivariateGaussian (a b : EuclideanSpace ℝ ι)
    {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef) {ε : ℝ≥0} (hε : ε ≠ 0) :
    TauCeti.entropicTransportCost (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        ENNReal.ofReal ((1 / 2 : ℝ) * ‖z.1 - z.2‖ ^ 2))
      ε (multivariateGaussian a A) (multivariateGaussian b B) =
      ENNReal.ofReal ((1 / 2 : ℝ) * ‖a - b‖ ^ 2 + (1 / 2 : ℝ) * gaussianEntropicBures ε A B) := by
  have hε_pos : (0 : ℝ) < ε := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hε)
  set π := gaussianEntropicPlan ε a b A B
  have hπ := isCoupling_gaussianEntropicPlan a b hA hB hε_pos
  have hsub : MemLp (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ z.1 - z.2) 2 π :=
    (IsGaussian.memLp_two_id.comp_measurePreserving hπ.measurePreserving_fst).sub
      (IsGaussian.memLp_two_id.comp_measurePreserving hπ.measurePreserving_snd)
  have hint : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      (1 / 2 : ℝ) * ‖z.1 - z.2‖ ^ 2) π :=
    ((memLp_two_iff_integrable_sq_norm hsub.aestronglyMeasurable).mp hsub).const_mul (1 / 2)
  have hcost_nn : 0 ≤ ∫ z, ((1 / 2 : ℝ) * ‖z.1 - z.2‖ ^ 2) ∂π :=
    integral_nonneg fun _ ↦ by positivity
  have hkl_nn : 0 ≤ (1 / 2 : ℝ) *
      Real.log (((ε : ℝ)⁻¹ • gaussianEntropicCrossCov ε A B + 1).det) := by
    rw [← toReal_klDiv_gaussianEntropicPlan_prod a b hA hB hε_pos]; exact ENNReal.toReal_nonneg
  rw [← lintegral_add_mul_klDiv_gaussianEntropicPlan a b hA hB hε,
    ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ by positivity),
    klDiv_gaussianEntropicPlan_prod a b hA hB hε_pos, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul ε.coe_nonneg,
    ← ENNReal.ofReal_add hcost_nn (mul_nonneg ε.coe_nonneg hkl_nn),
    integral_norm_sub_sq_gaussianEntropicPlan a b hA hB hε_pos, gaussianEntropicBures_def]
  congr 1; ring

/-- Nonnegativity of `gaussianEntropicBures ε A B` for `A, B ≻ 0` and `ε > 0`. -/
theorem gaussianEntropicBures_nonneg {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    {ε : ℝ} (hε : 0 < ε) : 0 ≤ gaussianEntropicBures ε A B := by
  have hcost : 0 ≤ ∫ z, ((1 / 2 : ℝ) * ‖z.1 - z.2‖ ^ 2) ∂gaussianEntropicPlan ε 0 0 A B :=
    integral_nonneg fun _ ↦ by positivity
  rw [integral_norm_sub_sq_gaussianEntropicPlan 0 0 hA hB hε, sub_self, norm_zero] at hcost
  have hkl : 0 ≤ (1 / 2 : ℝ) * Real.log ((ε⁻¹ • gaussianEntropicCrossCov ε A B + 1).det) := by
    rw [← toReal_klDiv_gaussianEntropicPlan_prod 0 0 hA hB hε]; exact ENNReal.toReal_nonneg
  rw [gaussianEntropicBures_def]; nlinarith

/-- **Uniqueness of the optimal Gaussian entropic coupling** at `ε ≠ 0`. -/
theorem eq_gaussianEntropicPlan_of_entropicTransportCost (a b : EuclideanSpace ℝ ι)
    {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef) {ε : ℝ≥0} (hε : ε ≠ 0)
    {γ : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)}
    (hγ : TauCeti.IsCoupling γ (multivariateGaussian a A) (multivariateGaussian b B))
    (hopt : (∫⁻ z, ENNReal.ofReal ((1 / 2 : ℝ) * ‖z.1 - z.2‖ ^ 2) ∂γ) +
      ε * klDiv γ ((multivariateGaussian a A).prod (multivariateGaussian b B)) =
      TauCeti.entropicTransportCost (fun z ↦ ENNReal.ofReal ((1 / 2 : ℝ) * ‖z.1 - z.2‖ ^ 2))
        ε (multivariateGaussian a A) (multivariateGaussian b B)) :
    γ = gaussianEntropicPlan ε a b A B := by
  set c : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ≥0∞ :=
    fun z ↦ ENNReal.ofReal ((1 / 2 : ℝ) * ‖z.1 - z.2‖ ^ 2)
  set μ := multivariateGaussian a A; set ν := multivariateGaussian b B
  set R := (μ.prod ν).tilted fun z ↦ -((c z).toReal / ε)
  have hε_pos : (0 : ℝ) < ε := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hε)
  have hc_meas : AEMeasurable c (μ.prod ν) := by dsimp [c]; fun_prop
  have hc_top : ∀ᵐ z ∂μ.prod ν, c z ≠ ∞ := .of_forall fun _ ↦ ENNReal.ofReal_ne_top
  have hexp : Integrable (fun z ↦ Real.exp (-((c z).toReal / ε))) (μ.prod ν) :=
    (integrable_const (1 : ℝ)).mono'
      (hc_meas.ennreal_toReal.div_const _).neg.exp.aestronglyMeasurable (.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have _ : IsProbabilityMeasure R := isProbabilityMeasure_tilted hexp
  have hγR : klDiv γ R = TauCeti.schroedingerValue R μ ν :=
    (TauCeti.lintegral_add_mul_klDiv_eq_entropicTransportCost_iff hγ hc_meas hc_top hε).mp hopt
  have hπ := isCoupling_gaussianEntropicPlan a b hA hB hε_pos
  have hπR : klDiv (gaussianEntropicPlan ε a b A B) R = TauCeti.schroedingerValue R μ ν :=
    (TauCeti.lintegral_add_mul_klDiv_eq_entropicTransportCost_iff hπ hc_meas hc_top hε).mp
      (lintegral_add_mul_klDiv_gaussianEntropicPlan a b hA hB hε)
  have hS_ne_top : TauCeti.schroedingerValue R μ ν ≠ ∞ := by
    have hval : TauCeti.entropicTransportCost c ε μ ν ≠ ∞ := by
      rw [entropicTransportCost_half_norm_sub_sq_multivariateGaussian a b hA hB hε]
      exact ENNReal.ofReal_ne_top
    rw [TauCeti.entropicTransportCost_eq_mul_schroedingerValue_add hc_meas hc_top hε] at hval
    intro htop; simp [R, htop, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hε)] at hval
  exact (TauCeti.existsUnique_isCoupling_klDiv_eq_schroedingerValue hS_ne_top).unique
    ⟨hγ, hγR⟩ ⟨hπ, hπR⟩

/-- Characterization of optimal couplings for Gaussian quadratic entropic optimal transport. -/
theorem entropicTransportCost_attained_iff_eq_gaussianEntropicPlan (a b : EuclideanSpace ℝ ι)
    {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef) {ε : ℝ≥0} (hε : ε ≠ 0)
    {γ : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)}
    (hγ : TauCeti.IsCoupling γ (multivariateGaussian a A) (multivariateGaussian b B)) :
    (∫⁻ z, ENNReal.ofReal ((1 / 2 : ℝ) * ‖z.1 - z.2‖ ^ 2) ∂γ) +
      ε * klDiv γ ((multivariateGaussian a A).prod (multivariateGaussian b B)) =
      TauCeti.entropicTransportCost (fun z ↦ ENNReal.ofReal ((1 / 2 : ℝ) * ‖z.1 - z.2‖ ^ 2))
        ε (multivariateGaussian a A) (multivariateGaussian b B) ↔
      γ = gaussianEntropicPlan ε a b A B :=
  ⟨eq_gaussianEntropicPlan_of_entropicTransportCost a b hA hB hε hγ, fun h ↦ by
    subst h; exact lintegral_add_mul_klDiv_gaussianEntropicPlan a b hA hB hε⟩

/-- **Existence and uniqueness** of the entropically optimal Gaussian coupling at `ε ≠ 0`. -/
theorem existsUnique_entropicOptimalPlan_multivariateGaussian (a b : EuclideanSpace ℝ ι)
    {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef) {ε : ℝ≥0} (hε : ε ≠ 0) :
    let c : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ≥0∞ :=
      fun z ↦ ENNReal.ofReal ((1 / 2 : ℝ) * ‖z.1 - z.2‖ ^ 2)
    ∃! π, TauCeti.IsCoupling π (multivariateGaussian a A) (multivariateGaussian b B) ∧
      (∫⁻ z, c z ∂π) + ε * klDiv π ((multivariateGaussian a A).prod (multivariateGaussian b B)) =
        TauCeti.entropicTransportCost c ε (multivariateGaussian a A) (multivariateGaussian b B) :=
  ⟨gaussianEntropicPlan ε a b A B,
    ⟨isCoupling_gaussianEntropicPlan a b hA hB (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hε)),
      lintegral_add_mul_klDiv_gaussianEntropicPlan a b hA hB hε⟩,
    fun _ hγ ↦ eq_gaussianEntropicPlan_of_entropicTransportCost a b hA hB hε hγ.1 hγ.2⟩

/-! ### 4. Concrete Non-Vacuity Witness on `EuclideanSpace ℝ (Fin 2)` -/

private lemma cfc_sqrt_diagonal_fin_two {d s : Fin 2 → ℝ} (hs : ∀ i, 0 ≤ s i)
    (hsq : ∀ i, s i * s i = d i) : CFC.sqrt (Matrix.diagonal d) = Matrix.diagonal s := by
  refine CFC.sqrt_unique ?_ (Matrix.PosSemidef.diagonal hs).nonneg
  rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases h : i = j <;> simp [h, hsq]

/-- Explicit anisotropic witness on `EuclideanSpace ℝ (Fin 2)` at `ε = 2`. -/
theorem entropicTransportCost_multivariateGaussian_fin_two_witness :
    let a : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 2
    let b : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 2
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 2]
    A.PosDef ∧ B.PosDef ∧ gaussianEntropicCrossCov 2 A B = Matrix.diagonal ![1, 2] ∧
      gaussianEntropicBures 2 A B = 4 + 2 * Real.log 3 ∧
      TauCeti.entropicTransportCost (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          ENNReal.ofReal ((1 / 2 : ℝ) * ‖z.1 - z.2‖ ^ 2))
        (2 : ℝ≥0) (multivariateGaussian a A) (multivariateGaussian b B) =
        ENNReal.ofReal (6 + Real.log 3) := by
  intro a b A B
  have hA : A.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hB : B.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hsqrtA : CFC.sqrt A = Matrix.diagonal ![1, 2] :=
    cfc_sqrt_diagonal_fin_two (fun i ↦ by fin_cases i <;> norm_num)
      (fun i ↦ by fin_cases i <;> norm_num)
  have hinv_sqrtA : (Matrix.diagonal (![1, 2] : Fin 2 → ℝ))⁻¹ = Matrix.diagonal ![1, 2⁻¹] :=
    Matrix.inv_eq_right_inv (by
      rw [Matrix.diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp)
  have hinner : Matrix.diagonal (![1, 2] : Fin 2 → ℝ) * B * Matrix.diagonal ![1, 2] +
      ((2 : ℝ) ^ 2 / 4 : ℝ) • 1 = Matrix.diagonal ![4, 9] := by
    rw [show B = Matrix.diagonal ![3, 2] from rfl, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hsqrtM : CFC.sqrt (Matrix.diagonal (![4, 9] : Fin 2 → ℝ)) = Matrix.diagonal ![2, 3] :=
    cfc_sqrt_diagonal_fin_two (fun i ↦ by fin_cases i <;> norm_num)
      (fun i ↦ by fin_cases i <;> norm_num)
  have hC : gaussianEntropicCrossCov 2 A B = Matrix.diagonal ![1, 2] := by
    rw [gaussianEntropicCrossCov_def, hsqrtA, hinner, hsqrtM, hinv_sqrtA,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hdet : ((2 : ℝ)⁻¹ • Matrix.diagonal (![1, 2] : Fin 2 → ℝ) + 1).det = 3 := by
    have hd : (2 : ℝ)⁻¹ • Matrix.diagonal (![1, 2] : Fin 2 → ℝ) + 1 = Matrix.diagonal ![3 / 2, 2] :=
      by rw [← Matrix.diagonal_one]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
    rw [hd, Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
  have hbures : gaussianEntropicBures 2 A B = 4 + 2 * Real.log 3 := by
    rw [gaussianEntropicBures_def, hC, hdet]
    simp only [A, B, Matrix.trace_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]; ring
  have hnorm : ‖a - b‖ ^ 2 = 8 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [a, b]; norm_num
  refine ⟨hA, hB, hC, hbures, ?_⟩
  rw [entropicTransportCost_half_norm_sub_sq_multivariateGaussian a b hA hB (by norm_num)]
  simp only [NNReal.coe_ofNat, hnorm, hbures]; congr 1; ring

end MeasureTheory
