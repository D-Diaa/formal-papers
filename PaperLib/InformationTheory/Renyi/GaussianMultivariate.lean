module

public import PaperLib.InformationTheory.Renyi.Divergence
public import TauCeti.Probability.Distributions.Gaussian.Density

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import PaperLib.InformationTheory.Renyi.Gaussian
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Multivariate Gaussian Rényi Divergence with Distinct Covariances

This module establishes the closed-form Hellinger integral and Rényi divergence of arbitrary
positive order $\alpha > 0$ ($\alpha \ne 1$) between nondegenerate multivariate Gaussian Borel
probability measures $\mathcal{N}(m_1, \Sigma_1)$ and $\mathcal{N}(m_2, \Sigma_2)$ on
`EuclideanSpace ℝ ι` with possibly distinct positive-definite covariances, following Gil,
Alajaji, and Linder (2013).

For positive-definite $\Sigma_1, \Sigma_2$ and any real $\alpha$, the effective covariance
combination $\Sigma_\alpha = (1 - \alpha)\Sigma_1 + \alpha\Sigma_2$ and precision combination
$T_\alpha = \alpha\Sigma_1^{-1} + (1 - \alpha)\Sigma_2^{-1}$ satisfy
$\Sigma_1 T_\alpha \Sigma_2 = \Sigma_\alpha$, so $T_\alpha \succ 0$ if and only if
$\Sigma_\alpha \succ 0$. Whenever $\Sigma_\alpha \succ 0$, the Hellinger integral and Rényi
divergence are finite and given by the Gil–Alajaji–Linder determinant-ratio and Mahalanobis
closed form; whenever $\alpha > 1$ and $\Sigma_\alpha$ fails to be positive definite, both
diverge to $+\infty$.

## Main declarations

* `InformationTheory.posDef_smul_inv_add_iff`: equivalence
  `(α • S₁⁻¹ + (1 - α) • S₂⁻¹).PosDef ↔ ((1 - α) • S₁ + α • S₂).PosDef` for `α : ℝ`.
* `InformationTheory.hellingerIntegral_multivariateGaussian_of_posDef_comb`,
  `InformationTheory.hellingerIntegral_multivariateGaussian_of_not_posDef_comb`: closed-form
  Hellinger integral when `(1 - α) • S₁ + α • S₂` is positive definite and `∞` otherwise.
* `InformationTheory.renyiDiv_multivariateGaussian_of_posDef`,
  `InformationTheory.renyiDiv_multivariateGaussian_of_inv_posDef`,
  `InformationTheory.renyiDiv_multivariateGaussian_of_not_posDef`,
  `InformationTheory.renyiDiv_multivariateGaussian_of_lt_one`: closed-form Rényi divergence and
  supercritical threshold divergence (`α > 1`).
* `InformationTheory.renyiDiv_multivariateGaussian_same_mean`,
  `InformationTheory.renyiDiv_multivariateGaussian_diagonal`,
  `InformationTheory.renyiDiv_two_multivariateGaussian_fin2_witness`: equal-mean, diagonal, and
  concrete 2D finite/infinite threshold specializations.
-/

public section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder

namespace InformationTheory

/-! ### Positive-definiteness equivalence and quadratic completion -/

section MatrixHelpers

variable {ι : Type*}

private lemma isHermitian_smul_add_smul {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.IsHermitian) (hS₂ : S₂.IsHermitian) (a b : ℝ) :
    (a • S₁ + b • S₂).IsHermitian :=
  (hS₁.smul (isSelfAdjoint_iff.mpr rfl)).add (hS₂.smul (isSelfAdjoint_iff.mpr rfl))

private lemma mul_invAlphaComb_mul [Fintype ι] [DecidableEq ι] (S₁ S₂ : Matrix ι ι ℝ)
    (hu₁ : IsUnit S₁.det) (hu₂ : IsUnit S₂.det) (α : ℝ) :
    S₁ * (α • S₁⁻¹ + (1 - α) • S₂⁻¹) * S₂ = (1 - α) • S₁ + α • S₂ := by
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv S₁ hu₁, Matrix.nonsing_inv_mul S₂ hu₂, Matrix.one_mul, Matrix.mul_one]
  rw [add_comm]

private lemma mul_invAlphaComb_mul_comm [Fintype ι] [DecidableEq ι] (S₁ S₂ : Matrix ι ι ℝ)
    (hu₁ : IsUnit S₁.det) (hu₂ : IsUnit S₂.det) (α : ℝ) :
    S₂ * (α • S₁⁻¹ + (1 - α) • S₂⁻¹) * S₁ = (1 - α) • S₁ + α • S₂ := by
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul S₁ hu₁, Matrix.mul_nonsing_inv S₂ hu₂, Matrix.mul_one, Matrix.one_mul]
  rw [add_comm]

private lemma posDef_of_isHermitian_similar [Fintype ι] [DecidableEq ι] {X Y M : Matrix ι ι ℝ}
    (hX : X.PosDef) (hY : Y.IsHermitian) (hM : IsUnit M.det) (hsim : Y = M * X * M⁻¹) :
    Y.PosDef := by
  rw [hY.posDef_iff_eigenvalues_pos]
  intro i
  let u : EuclideanSpace ℝ ι := hY.eigenvectorBasis i
  let w : EuclideanSpace ℝ ι := (M⁻¹).toEuclideanLin u
  have hu_ne : u ≠ 0 := fun h ↦ by
    have hu : ‖u‖ = 1 := hY.eigenvectorBasis.orthonormal.norm_eq_one i
    rw [h, norm_zero] at hu; exact one_ne_zero hu.symm
  have hMu : M.toEuclideanLin w = u := by
    have hmul : M.toEuclideanLin ((M⁻¹).toEuclideanLin u) = (M * M⁻¹).toEuclideanLin u := by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    simpa [w, Matrix.mul_nonsing_inv M hM, Matrix.toEuclideanLin, Matrix.toLpLin_one] using hmul
  have hw_ne : w ≠ 0 := fun h ↦ hu_ne (by rw [← hMu, h, map_zero])
  have hMinv_Y : M⁻¹ * Y = X * M⁻¹ := by
    rw [hsim, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul M hM, Matrix.one_mul]
  have hXw : X.toEuclideanLin w = hY.eigenvalues i • w := by
    have hl : (X * M⁻¹).toEuclideanLin u = X.toEuclideanLin w := by
      simp only [w, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    have hr : (M⁻¹ * Y).toEuclideanLin u = (M⁻¹).toEuclideanLin (Y.toEuclideanLin u) := by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    rw [← hl, ← hMinv_Y, hr, hY.toEuclideanLin_eigenvectorBasis i, map_smul]
    simp only [w, u, RCLike.ofReal_real_eq_id, id_eq]
  have hpos_inner : 0 < ⟪w, X.toEuclideanLin w⟫ := by
    have hwof : w.ofLp ≠ 0 := fun h ↦ hw_ne (WithLp.ofLp_injective 2 h)
    simpa [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, RCLike.inner_apply,
      conj_trivial, dotProduct, mul_comm] using hX.dotProduct_mulVec_pos hwof
  have hnorm_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
  rw [show ⟪w, X.toEuclideanLin w⟫ = hY.eigenvalues i * ‖w‖ ^ 2 by
    rw [hXw, inner_smul_right, real_inner_self_eq_norm_sq]] at hpos_inner
  exact pos_of_mul_pos_left hpos_inner hnorm_pos.le

private lemma posDef_triple_iff [Fintype ι] {A B C : Matrix ι ι ℝ}
    (hA : A.PosDef) (hC : C.PosDef) (hB : B.IsHermitian) (hABC : (A * B * C).IsHermitian) :
    (A * B * C).PosDef ↔ B.PosDef := by
  classical
  let RA := CFC.sqrt A; let RC := CFC.sqrt C
  have hRA_herm : RA.IsHermitian := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg A)).isHermitian
  have hRC_herm : RC.IsHermitian := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg C)).isHermitian
  have hRA_sq : RA * RA = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hRC_sq : RC * RC = C := CFC.sqrt_mul_sqrt_self C hC.posSemidef.nonneg
  have hRA_unit := hA.isStrictlyPositive.isUnit_cfcSqrt A
  have hRC_unit := hC.isStrictlyPositive.isUnit_cfcSqrt C
  have hRA_det := (Matrix.isUnit_iff_isUnit_det RA).1 hRA_unit
  have hRC_det := (Matrix.isUnit_iff_isUnit_det RC).1 hRC_unit
  have hRC_inv_unit := Matrix.isUnit_nonsing_inv_iff.2 hRC_unit
  have hRC_inv_det := (Matrix.isUnit_iff_isUnit_det RC⁻¹).1 hRC_inv_unit
  have hRC_inv_herm : (RC⁻¹).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, hRC_herm.eq]
  let X := RA * B * RA; let Y := RC⁻¹ * (A * B * C) * RC⁻¹
  have hX_herm : X.IsHermitian :=
    by simpa only [X, hRA_herm.eq] using Matrix.isHermitian_conjTranspose_mul_mul RA hB
  have hY_herm : Y.IsHermitian :=
    by simpa only [Y, hRC_inv_herm.eq] using Matrix.isHermitian_conjTranspose_mul_mul RC⁻¹ hABC
  have hX_iff : X.PosDef ↔ B.PosDef := by
    dsimp [X]; nth_rewrite 1 [← hRA_herm.star_eq]
    exact Matrix.IsUnit.posDef_star_left_conjugate_iff hRA_unit
  have hY_iff : Y.PosDef ↔ (A * B * C).PosDef := by
    dsimp [Y]; nth_rewrite 1 [← hRC_inv_herm.star_eq]
    exact Matrix.IsUnit.posDef_star_left_conjugate_iff hRC_inv_unit
  let M := RC⁻¹ * RA
  have hM_det : IsUnit M.det := by simpa only [M, Matrix.det_mul] using hRC_inv_det.mul hRA_det
  have hMinv : M⁻¹ = RA⁻¹ * RC := Matrix.inv_eq_right_inv <| by
    rw [show M * (RA⁻¹ * RC) = RC⁻¹ * ((RA * RA⁻¹) * RC) by simp only [M, Matrix.mul_assoc],
      Matrix.mul_nonsing_inv RA hRA_det, Matrix.one_mul, Matrix.nonsing_inv_mul RC hRC_det]
  have hMinv_det : IsUnit (M⁻¹).det := (Matrix.isUnit_iff_isUnit_det M⁻¹).1
    (Matrix.isUnit_nonsing_inv_iff.2 ((Matrix.isUnit_iff_isUnit_det M).2 hM_det))
  have hMinv_inv : (M⁻¹)⁻¹ = M := Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul M hM_det)
  have hsimY : Y = M * X * M⁻¹ := by
    dsimp [Y, X, M]; rw [hMinv]
    rw [show RC⁻¹ * (A * B * C) * RC⁻¹ = RC⁻¹ * (A * B * RC) by
        rw [← hRC_sq]
        simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv RC hRC_det, Matrix.mul_one],
      show (RC⁻¹ * RA) * (RA * B * RA) * (RA⁻¹ * RC) = RC⁻¹ * (A * B * RC) by
        rw [show (RC⁻¹ * RA) * (RA * B * RA) * (RA⁻¹ * RC) =
            RC⁻¹ * ((RA * RA) * B * (RA * RA⁻¹) * RC) by simp only [Matrix.mul_assoc],
          hRA_sq, Matrix.mul_nonsing_inv RA hRA_det, Matrix.mul_one]]
  refine ⟨fun hABC_pos ↦ hX_iff.1 ?_, fun hB_pos ↦ hY_iff.1 ?_⟩
  · rw [← hY_iff] at hABC_pos
    have hsimX : X = M⁻¹ * Y * (M⁻¹)⁻¹ := by
      rw [hsimY, hMinv_inv, show M⁻¹ * (M * X * M⁻¹) * M = (M⁻¹ * M) * X * (M⁻¹ * M) by
          simp only [Matrix.mul_assoc], Matrix.nonsing_inv_mul M hM_det, Matrix.one_mul,
        Matrix.mul_one]
    exact posDef_of_isHermitian_similar hABC_pos hX_herm hMinv_det hsimX
  · rw [← hX_iff] at hB_pos; exact posDef_of_isHermitian_similar hB_pos hY_herm hM_det hsimY

/-- **Covariance-precision positive-definiteness equivalence**: for any two positive-definite
matrices `S₁, S₂ : Matrix ι ι ℝ` and any real scalar `α : ℝ`, the precision combination
`α • S₁⁻¹ + (1 - α) • S₂⁻¹` is positive definite if and only if the covariance combination
`(1 - α) • S₁ + α • S₂` is positive definite. -/
theorem posDef_smul_inv_add_iff [Fintype ι] [DecidableEq ι] {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) (α : ℝ) :
    (α • S₁⁻¹ + (1 - α) • S₂⁻¹).PosDef ↔ ((1 - α) • S₁ + α • S₂).PosDef := by
  have hu₁ : IsUnit S₁.det := hS₁.det_pos.ne'.isUnit
  have hu₂ : IsUnit S₂.det := hS₂.det_pos.ne'.isUnit
  have hT_herm : (α • S₁⁻¹ + (1 - α) • S₂⁻¹).IsHermitian :=
    isHermitian_smul_add_smul hS₁.inv.isHermitian hS₂.inv.isHermitian α (1 - α)
  have hS_herm : ((1 - α) • S₁ + α • S₂).IsHermitian :=
    isHermitian_smul_add_smul hS₁.isHermitian hS₂.isHermitian (1 - α) α
  have hprod := mul_invAlphaComb_mul S₁ S₂ hu₁ hu₂ α
  rw [← hprod]
  exact (posDef_triple_iff hS₁ hS₂ hT_herm (hprod ▸ hS_herm)).symm

end MatrixHelpers

/-! ### Quadratic completion and density power-product integration -/

section DensityIntegral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma inner_toEuclideanLin_symm {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (u v : EuclideanSpace ℝ ι) :
    ⟪u, A.toEuclideanLin v⟫ = ⟪v, A.toEuclideanLin u⟫ := by
  rw [real_inner_comm, ← LinearMap.adjoint_inner_right,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hA.eq]

private lemma inner_toEuclideanLin_mul3 {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (B C : Matrix ι ι ℝ) (u v : EuclideanSpace ℝ ι) :
    ⟪A.toEuclideanLin u, B.toEuclideanLin (C.toEuclideanLin v)⟫ =
      ⟪u, (A * B * C).toEuclideanLin v⟫ := by
  rw [real_inner_comm, inner_toEuclideanLin_symm hA]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

private lemma inner_sub_toEuclideanLin_sub {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (u v : EuclideanSpace ℝ ι) :
    ⟪u - v, A.toEuclideanLin (u - v)⟫ =
      ⟪u, A.toEuclideanLin u⟫ - 2 * ⟪u, A.toEuclideanLin v⟫ + ⟪v, A.toEuclideanLin v⟫ := by
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, inner_toEuclideanLin_symm hA v u]
  ring

private lemma gaussian_exponent_complete_square (α : ℝ)
    (m₁ m₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    (hSα : ((1 - α) • S₁ + α • S₂).PosDef) (x : EuclideanSpace ℝ ι) :
    let Sα := (1 - α) • S₁ + α • S₂
    let T := α • S₁⁻¹ + (1 - α) • S₂⁻¹
    let mα := T⁻¹.toEuclideanLin (α • S₁⁻¹.toEuclideanLin m₁ + (1 - α) • S₂⁻¹.toEuclideanLin m₂)
    α * ⟪x - m₁, S₁⁻¹.toEuclideanLin (x - m₁)⟫ +
        (1 - α) * ⟪x - m₂, S₂⁻¹.toEuclideanLin (x - m₂)⟫ =
      ⟪x - mα, T.toEuclideanLin (x - mα)⟫ +
        α * (1 - α) * ⟪m₁ - m₂, Sα⁻¹.toEuclideanLin (m₁ - m₂)⟫ := by
  intro Sα T mα
  have hT : T.PosDef := (posDef_smul_inv_add_iff hS₁ hS₂ α).mpr hSα
  have hu₁ := hS₁.det_pos.ne'.isUnit; have hu₂ := hS₂.det_pos.ne'.isUnit
  have huT := hT.det_pos.ne'.isUnit; have huSα := hSα.det_pos.ne'.isUnit
  have hfac₁ : S₁ * T * S₂ = Sα := mul_invAlphaComb_mul S₁ S₂ hu₁ hu₂ α
  have hfac₂ : S₂ * T * S₁ = Sα := mul_invAlphaComb_mul_comm S₁ S₂ hu₁ hu₂ α
  have hinv₁ : Sα⁻¹ = S₂⁻¹ * T⁻¹ * S₁⁻¹ := Matrix.inv_eq_right_inv <| by
    rw [← hfac₁, show S₁ * T * S₂ * (S₂⁻¹ * T⁻¹ * S₁⁻¹) =
        S₁ * (T * ((S₂ * S₂⁻¹) * (T⁻¹ * S₁⁻¹))) by simp only [Matrix.mul_assoc],
      Matrix.mul_nonsing_inv S₂ hu₂, Matrix.one_mul, ← Matrix.mul_assoc T,
      Matrix.mul_nonsing_inv T huT, Matrix.one_mul, Matrix.mul_nonsing_inv S₁ hu₁]
  have hinv₂ : Sα⁻¹ = S₁⁻¹ * T⁻¹ * S₂⁻¹ := Matrix.inv_eq_right_inv <| by
    rw [← hfac₂, show S₂ * T * S₁ * (S₁⁻¹ * T⁻¹ * S₂⁻¹) =
        S₂ * (T * ((S₁ * S₁⁻¹) * (T⁻¹ * S₂⁻¹))) by simp only [Matrix.mul_assoc],
      Matrix.mul_nonsing_inv S₁ hu₁, Matrix.one_mul, ← Matrix.mul_assoc T,
      Matrix.mul_nonsing_inv T huT, Matrix.one_mul, Matrix.mul_nonsing_inv S₂ hu₂]
  have hTinv₁ : T⁻¹ * S₁⁻¹ = S₂ * Sα⁻¹ := by
    rw [hinv₁, ← Matrix.mul_assoc S₂, ← Matrix.mul_assoc S₂, Matrix.mul_nonsing_inv S₂ hu₂,
      Matrix.one_mul]
  have hTinv₂ : T⁻¹ * S₂⁻¹ = S₁ * Sα⁻¹ := by
    rw [hinv₂, ← Matrix.mul_assoc S₁, ← Matrix.mul_assoc S₁, Matrix.mul_nonsing_inv S₁ hu₁,
      Matrix.one_mul]
  have hM₁ : S₁⁻¹ = α • (S₁⁻¹ * T⁻¹ * S₁⁻¹) + (1 - α) • Sα⁻¹ := by
    have h1 : S₁⁻¹ = S₁⁻¹ * ((1 - α) • S₁ + α • S₂) * Sα⁻¹ := by
      rw [← show Sα = (1 - α) • S₁ + α • S₂ from rfl, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv Sα huSα, Matrix.mul_one]
    conv_lhs => rw [h1]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, add_comm, ← hTinv₁,
      ← Matrix.mul_assoc S₁⁻¹ T⁻¹ S₁⁻¹, ← Matrix.mul_assoc S₁⁻¹ S₁ Sα⁻¹,
      Matrix.nonsing_inv_mul S₁ hu₁, Matrix.one_mul]
  have hM₂ : S₂⁻¹ = (1 - α) • (S₂⁻¹ * T⁻¹ * S₂⁻¹) + α • Sα⁻¹ := by
    have h2 : S₂⁻¹ = S₂⁻¹ * ((1 - α) • S₁ + α • S₂) * Sα⁻¹ := by
      rw [← show Sα = (1 - α) • S₁ + α • S₂ from rfl, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv Sα huSα, Matrix.mul_one]
    conv_lhs => rw [h2]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← hTinv₂,
      ← Matrix.mul_assoc S₂⁻¹ T⁻¹ S₂⁻¹, ← Matrix.mul_assoc S₂⁻¹ S₂ Sα⁻¹,
      Matrix.nonsing_inv_mul S₂ hu₂, Matrix.one_mul]
  set w : EuclideanSpace ℝ ι := α • S₁⁻¹.toEuclideanLin m₁ + (1 - α) • S₂⁻¹.toEuclideanLin m₂
  have hTmα : T.toEuclideanLin mα = w := by
    have hmul : T.toEuclideanLin (T⁻¹.toEuclideanLin w) = (T * T⁻¹).toEuclideanLin w := by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    dsimp only [mα]; rw [hmul, Matrix.mul_nonsing_inv T huT]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
  have hTx : T.toEuclideanLin x = α • S₁⁻¹.toEuclideanLin x + (1 - α) • S₂⁻¹.toEuclideanLin x :=
    by simp [T]
  have hxx : ⟪x, T.toEuclideanLin x⟫ =
      α * ⟪x, S₁⁻¹.toEuclideanLin x⟫ + (1 - α) * ⟪x, S₂⁻¹.toEuclideanLin x⟫ := by
    rw [hTx, inner_add_right, inner_smul_right, inner_smul_right]
  have hxm : ⟪x, T.toEuclideanLin mα⟫ =
      α * ⟪x, S₁⁻¹.toEuclideanLin m₁⟫ + (1 - α) * ⟪x, S₂⁻¹.toEuclideanLin m₂⟫ := by
    rw [hTmα, inner_add_right, inner_smul_right, inner_smul_right]
  have hmm : ⟪mα, T.toEuclideanLin mα⟫ =
      α * α * ⟪S₁⁻¹.toEuclideanLin m₁, T⁻¹.toEuclideanLin (S₁⁻¹.toEuclideanLin m₁)⟫ +
        2 * α * (1 - α) * ⟪m₁, Sα⁻¹.toEuclideanLin m₂⟫ + (1 - α) * (1 - α) *
          ⟪S₂⁻¹.toEuclideanLin m₂, T⁻¹.toEuclideanLin (S₂⁻¹.toEuclideanLin m₂)⟫ := by
    rw [hTmα]; change ⟪T⁻¹.toEuclideanLin w, w⟫ = _; rw [real_inner_comm]; dsimp [w]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, conj_trivial]
    rw [inner_toEuclideanLin_symm hT.inv.isHermitian (S₂⁻¹.toEuclideanLin m₂),
      inner_toEuclideanLin_mul3 hS₁.inv.isHermitian T⁻¹ S₂⁻¹ m₁ m₂, ← hinv₂]; ring
  have hq₁ : ⟪m₁, S₁⁻¹.toEuclideanLin m₁⟫ =
      α * ⟪S₁⁻¹.toEuclideanLin m₁, T⁻¹.toEuclideanLin (S₁⁻¹.toEuclideanLin m₁)⟫ +
        (1 - α) * ⟪m₁, Sα⁻¹.toEuclideanLin m₁⟫ := by
    conv_lhs => rw [hM₁]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      inner_add_right, inner_smul_right]
    rw [inner_toEuclideanLin_mul3 hS₁.inv.isHermitian T⁻¹ S₁⁻¹ m₁ m₁]
  have hq₂ : ⟪m₂, S₂⁻¹.toEuclideanLin m₂⟫ =
      (1 - α) * ⟪S₂⁻¹.toEuclideanLin m₂, T⁻¹.toEuclideanLin (S₂⁻¹.toEuclideanLin m₂)⟫ +
        α * ⟪m₂, Sα⁻¹.toEuclideanLin m₂⟫ := by
    conv_lhs => rw [hM₂]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      inner_add_right, inner_smul_right]
    rw [inner_toEuclideanLin_mul3 hS₂.inv.isHermitian T⁻¹ S₂⁻¹ m₂ m₂]
  rw [inner_sub_toEuclideanLin_sub hS₁.inv.isHermitian x m₁,
    inner_sub_toEuclideanLin_sub hS₂.inv.isHermitian x m₂,
    inner_sub_toEuclideanLin_sub hT.isHermitian x mα,
    inner_sub_toEuclideanLin_sub hSα.inv.isHermitian m₁ m₂, hxx, hxm, hmm, hq₁, hq₂]
  ring

private lemma multivariateGaussianPDFReal_rpow_mul_repr (α : ℝ)
    (m₁ m₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) (x : EuclideanSpace ℝ ι) :
    multivariateGaussianPDFReal m₁ S₁ x ^ α *
        multivariateGaussianPDFReal m₂ S₂ x ^ (1 - α) =
      ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) *
          S₁.det ^ (-(1 : ℝ) / 2 * α) * S₂.det ^ (-(1 : ℝ) / 2 * (1 - α))) *
        Real.exp (-2⁻¹ * (α * ⟪x - m₁, S₁⁻¹.toEuclideanLin (x - m₁)⟫ +
          (1 - α) * ⟪x - m₂, S₂⁻¹.toEuclideanLin (x - m₂)⟫)) := by
  have hdet₁ := hS₁.det_pos; have hdet₂ := hS₂.det_pos
  have h2π : ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2)) ^ α *
      ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2)) ^ (1 - α) =
      (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) := by
    rw [← Real.rpow_add (by positivity), add_sub_cancel, Real.rpow_one]
  rw [multivariateGaussianPDFReal_def, multivariateGaussianPDFReal_def]; dsimp only
  rw [Real.mul_rpow (by positivity) (Real.exp_nonneg _),
    Real.mul_rpow (by positivity) (Real.rpow_nonneg hdet₁.le _),
    Real.mul_rpow (by positivity) (Real.exp_nonneg _),
    Real.mul_rpow (by positivity) (Real.rpow_nonneg hdet₂.le _),
    ← Real.rpow_mul hdet₁.le, ← Real.rpow_mul hdet₂.le, ← Real.exp_mul, ← Real.exp_mul]
  have hreord : ∀ a₁ b₁ c₁ a₂ b₂ c₂ : ℝ,
      a₁ * b₁ * c₁ * (a₂ * b₂ * c₂) = (a₁ * a₂) * b₁ * b₂ * (c₁ * c₂) := fun _ _ _ _ _ _ ↦ by ring
  rw [hreord, h2π, ← Real.exp_add]; congr 3; ring

private lemma multivariateGaussianPDFReal_rpow_mul_eq (α : ℝ)
    (m₁ m₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    (hSα : ((1 - α) • S₁ + α • S₂).PosDef) (x : EuclideanSpace ℝ ι) :
    let Sα := (1 - α) • S₁ + α • S₂
    let T := α • S₁⁻¹ + (1 - α) • S₂⁻¹
    let mα := T⁻¹.toEuclideanLin (α • S₁⁻¹.toEuclideanLin m₁ + (1 - α) • S₂⁻¹.toEuclideanLin m₂)
    multivariateGaussianPDFReal m₁ S₁ x ^ α * multivariateGaussianPDFReal m₂ S₂ x ^ (1 - α) =
      ((Sα.det / (S₁.det ^ (1 - α) * S₂.det ^ α)) ^ (-(1 / 2 : ℝ)) *
        Real.exp (α * (α - 1) / 2 * ⟪m₁ - m₂, Sα⁻¹.toEuclideanLin (m₁ - m₂)⟫)) *
          multivariateGaussianPDFReal mα T⁻¹ x := by
  intro Sα T mα
  have hT : T.PosDef := (posDef_smul_inv_add_iff hS₁ hS₂ α).mpr hSα
  have hdet₁ := hS₁.det_pos; have hdet₂ := hS₂.det_pos
  have hdetT := hT.det_pos; have hdetSα := hSα.det_pos
  have hfac : S₁ * T * S₂ = Sα := mul_invAlphaComb_mul S₁ S₂ hdet₁.ne'.isUnit hdet₂.ne'.isUnit α
  have hdet : Sα.det = S₁.det * T.det * S₂.det := by rw [← hfac, Matrix.det_mul, Matrix.det_mul]
  have hTinv_inv : T⁻¹⁻¹ = T := Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul T hdetT.ne'.isUnit)
  have hdetTinv : (T⁻¹).det ^ (-(1 : ℝ) / 2) = T.det ^ (1 / 2 : ℝ) := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, ← Real.rpow_neg_one, ← Real.rpow_mul hdetT.le]
    congr 1; ring
  have hdet_ratio :
      S₁.det ^ (-(1 : ℝ) / 2 * α) * S₂.det ^ (-(1 : ℝ) / 2 * (1 - α)) =
        (Sα.det / (S₁.det ^ (1 - α) * S₂.det ^ α)) ^ (-(1 / 2 : ℝ)) *
          (T⁻¹).det ^ (-(1 : ℝ) / 2) := by
    have hnum : Sα.det ^ (-(1 / 2 : ℝ)) =
        S₁.det ^ (-(1 / 2 : ℝ)) * T.det ^ (-(1 / 2 : ℝ)) * S₂.det ^ (-(1 / 2 : ℝ)) := by
      rw [hdet, Real.mul_rpow (mul_nonneg hdet₁.le hdetT.le) hdet₂.le,
        Real.mul_rpow hdet₁.le hdetT.le]
    have hden : (S₁.det ^ (1 - α) * S₂.det ^ α) ^ (-(1 / 2 : ℝ)) =
        S₁.det ^ (-((1 - α) / 2)) * S₂.det ^ (-(α / 2)) := by
      rw [Real.mul_rpow (Real.rpow_nonneg hdet₁.le _) (Real.rpow_nonneg hdet₂.le _),
        ← Real.rpow_mul hdet₁.le, ← Real.rpow_mul hdet₂.le]
      congr 2 <;> ring
    have hT_cancel : T.det ^ (-(1 / 2 : ℝ)) * T.det ^ (1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hdetT, neg_add_cancel, Real.rpow_zero]
    have hS₁_pow : S₁.det ^ (-(1 / 2 : ℝ)) / S₁.det ^ (-((1 - α) / 2)) =
        S₁.det ^ (-(1 : ℝ) / 2 * α) := by rw [← Real.rpow_sub hdet₁]; congr 1; ring
    have hS₂_pow : S₂.det ^ (-(1 / 2 : ℝ)) / S₂.det ^ (-(α / 2)) =
        S₂.det ^ (-(1 : ℝ) / 2 * (1 - α)) := by rw [← Real.rpow_sub hdet₂]; congr 1; ring
    rw [Real.div_rpow hdetSα.le (by positivity), hnum, hden, hdetTinv, ← hS₁_pow, ← hS₂_pow]
    have hmul1 : (S₁.det ^ (-(1 / 2 : ℝ)) / S₁.det ^ (-((1 - α) / 2))) *
        (S₂.det ^ (-(1 / 2 : ℝ)) / S₂.det ^ (-(α / 2))) =
        (S₁.det ^ (-(1 / 2 : ℝ)) / S₁.det ^ (-((1 - α) / 2))) *
          (S₂.det ^ (-(1 / 2 : ℝ)) / S₂.det ^ (-(α / 2))) *
          (T.det ^ (-(1 / 2 : ℝ)) * T.det ^ (1 / 2 : ℝ)) := by rw [hT_cancel, mul_one]
    rw [hmul1]; ring
  have hexp_eq :
      Real.exp (-2⁻¹ * (α * ⟪x - m₁, S₁⁻¹.toEuclideanLin (x - m₁)⟫ +
          (1 - α) * ⟪x - m₂, S₂⁻¹.toEuclideanLin (x - m₂)⟫)) =
        Real.exp (α * (α - 1) / 2 * ⟪m₁ - m₂, Sα⁻¹.toEuclideanLin (m₁ - m₂)⟫) *
          Real.exp (-⟪x - mα, (T⁻¹)⁻¹.toEuclideanLin (x - mα)⟫ / 2) := by
    rw [← Real.exp_add, hTinv_inv]; congr 1
    have hsq := gaussian_exponent_complete_square α m₁ m₂ hS₁ hS₂ hSα x
    dsimp only [T, mα, Sα] at hsq ⊢
    linear_combination -1 / 2 * hsq
  rw [multivariateGaussianPDFReal_rpow_mul_repr α m₁ m₂ hS₁ hS₂ x, multivariateGaussianPDFReal_def]
  dsimp only; rw [hexp_eq, mul_assoc ((2 * π) ^ _), hdet_ratio]; ring

private lemma hellingerIntegral_multivariateGaussian_eq_lintegral
    (m₁ m₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) {α : ℝ} (hα : 0 < α) :
    hellingerIntegral α (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂) =
      ∫⁻ x : EuclideanSpace ℝ ι, ENNReal.ofReal
        (multivariateGaussianPDFReal m₁ S₁ x ^ α *
          multivariateGaussianPDFReal m₂ S₂ x ^ (1 - α)) := by
  have hac₁₂ := multivariateGaussian_absolutelyContinuous_multivariateGaussian m₁ m₂ hS₁ hS₂
  have hac₂v := volume_absolutelyContinuous_multivariateGaussian m₂ hS₂
  have hdiv : (multivariateGaussian m₁ S₁).rnDeriv (multivariateGaussian m₂ S₂) =ᵐ[volume]
      fun x ↦ (multivariateGaussian m₁ S₁).rnDeriv volume x /
        (multivariateGaussian m₂ S₂).rnDeriv volume x :=
    hac₂v.ae_le (Measure.rnDeriv_eq_div
      (multivariateGaussian_absolutelyContinuous_volume m₁ hS₁)
      (multivariateGaussian_absolutelyContinuous_volume m₂ hS₂))
  rw [hellingerIntegral_of_pos_of_ac hα hac₁₂]
  conv_lhs => arg 1; rw [multivariateGaussian_eq_withDensity hS₂ m₂]
  rw [lintegral_withDensity_eq_lintegral_mul₀
      (measurable_multivariateGaussianPDF m₂ S₂).aemeasurable
      ((Measure.measurable_rnDeriv _ _).pow_const α).aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [hdiv, rnDeriv_multivariateGaussian hS₁ m₁,
    rnDeriv_multivariateGaussian hS₂ m₂] with x hx h₁ h₂
  have hp₁ := multivariateGaussianPDFReal_pos hS₁.det_pos m₁ x
  have hp₂ := multivariateGaussianPDFReal_pos hS₂.det_pos m₂ x
  rw [Pi.mul_apply, hx, h₁, h₂, multivariateGaussianPDF_def, multivariateGaussianPDF_def]
  dsimp only
  rw [← ENNReal.ofReal_div_of_pos hp₂, ENNReal.ofReal_rpow_of_pos (div_pos hp₁ hp₂),
    ← ENNReal.ofReal_mul hp₂.le]
  congr 1
  rw [Real.div_rpow hp₁.le hp₂.le, div_eq_mul_inv, ← Real.rpow_neg hp₂.le, mul_left_comm,
    mul_comm (multivariateGaussianPDFReal m₂ S₂ x), ← Real.rpow_add_one hp₂.ne',
    show -α + 1 = 1 - α by ring]

end DensityIntegral

/-! ### Closed-form Hellinger integral and threshold dichotomy -/

section HellingerGaussian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Closed-form Hellinger integral for distinct-covariance multivariate Gaussians**: for any
positive real order `α > 0`, mean vectors `m₁, m₂ : EuclideanSpace ℝ ι`, and positive-definite
covariances `S₁, S₂` such that `(1 - α) • S₁ + α • S₂` is positive definite,
`hellingerIntegral α (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂)` equals the
Gil–Alajaji–Linder closed-form expression. -/
theorem hellingerIntegral_multivariateGaussian_of_posDef_comb
    (m₁ m₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) {α : ℝ} (hα : 0 < α)
    (hSα : ((1 - α) • S₁ + α • S₂).PosDef) :
    hellingerIntegral α (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂) =
      ENNReal.ofReal
        ((((1 - α) • S₁ + α • S₂).det / (S₁.det ^ (1 - α) * S₂.det ^ α)) ^
            (-(1 / 2 : ℝ)) *
          Real.exp (α * (α - 1) / 2 *
            ⟪m₁ - m₂, ((1 - α) • S₁ + α • S₂)⁻¹.toEuclideanLin (m₁ - m₂)⟫)) := by
  set Sα := (1 - α) • S₁ + α • S₂
  set T := α • S₁⁻¹ + (1 - α) • S₂⁻¹
  set mα := T⁻¹.toEuclideanLin (α • S₁⁻¹.toEuclideanLin m₁ + (1 - α) • S₂⁻¹.toEuclideanLin m₂)
  set C : ℝ := (Sα.det / (S₁.det ^ (1 - α) * S₂.det ^ α)) ^ (-(1 / 2 : ℝ)) *
    Real.exp (α * (α - 1) / 2 * ⟪m₁ - m₂, Sα⁻¹.toEuclideanLin (m₁ - m₂)⟫)
  have hT : T.PosDef := (posDef_smul_inv_add_iff hS₁ hS₂ α).mpr hSα
  have hC_pos : 0 < C := by
    have h₁ := hS₁.det_pos; have h₂ := hS₂.det_pos; have hαd := hSα.det_pos
    dsimp only [C]; positivity
  have hlaw : (volume : Measure (EuclideanSpace ℝ ι)).withDensity
      (fun x ↦ ENNReal.ofReal (multivariateGaussianPDFReal mα T⁻¹ x)) =
      multivariateGaussian mα T⁻¹ := by
    rw [multivariateGaussian_eq_withDensity hT.inv mα]; simp_rw [multivariateGaussianPDF_def]
  have hlint_one :
      ∫⁻ x : EuclideanSpace ℝ ι, ENNReal.ofReal (multivariateGaussianPDFReal mα T⁻¹ x) = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, hlaw, measure_univ]
  rw [hellingerIntegral_multivariateGaussian_eq_lintegral m₁ m₂ hS₁ hS₂ hα]
  have hcongr :
      (fun x : EuclideanSpace ℝ ι ↦ ENNReal.ofReal (multivariateGaussianPDFReal m₁ S₁ x ^ α *
          multivariateGaussianPDFReal m₂ S₂ x ^ (1 - α))) =
        fun x : EuclideanSpace ℝ ι ↦
          ENNReal.ofReal C * ENNReal.ofReal (multivariateGaussianPDFReal mα T⁻¹ x) := by
    funext x
    rw [multivariateGaussianPDFReal_rpow_mul_eq α m₁ m₂ hS₁ hS₂ hSα x,
      ← ENNReal.ofReal_mul hC_pos.le]
  rw [hcongr, lintegral_const_mul _ (measurable_multivariateGaussianPDFReal mα T⁻¹).ennreal_ofReal,
    hlint_one, mul_one]

/-- **Divergence of the Gaussian Hellinger integral when `(1 - α) • S₁ + α • S₂` fails to be
positive definite**: for `α > 0` and positive-definite `S₁, S₂`, if
`¬ ((1 - α) • S₁ + α • S₂).PosDef`, then
`hellingerIntegral α (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂) = ∞`. -/
theorem hellingerIntegral_multivariateGaussian_of_not_posDef_comb
    (m₁ m₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) {α : ℝ} (hα : 0 < α)
    (hSα : ¬ ((1 - α) • S₁ + α • S₂).PosDef) :
    hellingerIntegral α (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂) = ∞ := by
  set T := α • S₁⁻¹ + (1 - α) • S₂⁻¹
  have hT_herm : T.IsHermitian :=
    isHermitian_smul_add_smul hS₁.inv.isHermitian hS₂.inv.isHermitian α (1 - α)
  have hT_not : ¬ T.PosDef := (posDef_smul_inv_add_iff hS₁ hS₂ α).not.mpr hSα
  rw [hT_herm.posDef_iff_eigenvalues_pos, not_forall] at hT_not
  obtain ⟨i₀, hi₀⟩ := hT_not
  have hlam_le : hT_herm.eigenvalues i₀ ≤ 0 := not_lt.mp hi₀
  set b := hT_herm.eigenvectorBasis
  set w : EuclideanSpace ℝ ι := α • S₁⁻¹.toEuclideanLin m₁ + (1 - α) • S₂⁻¹.toEuclideanLin m₂
  set q₀ : ℝ := α * ⟪m₁, S₁⁻¹.toEuclideanLin m₁⟫ + (1 - α) * ⟪m₂, S₂⁻¹.toEuclideanLin m₂⟫
  set c₀ : ℝ := (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) *
    S₁.det ^ (-(1 : ℝ) / 2 * α) * S₂.det ^ (-(1 : ℝ) / 2 * (1 - α))
  have hdet₁ := hS₁.det_pos; have hdet₂ := hS₂.det_pos
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  have hpt : ∀ x : EuclideanSpace ℝ ι,
      multivariateGaussianPDFReal m₁ S₁ x ^ α * multivariateGaussianPDFReal m₂ S₂ x ^ (1 - α) =
        c₀ * Real.exp (-2⁻¹ * (⟪x, T.toEuclideanLin x⟫ - 2 * ⟪x, w⟫ + q₀)) := fun x ↦ by
    have hquad : α * ⟪x - m₁, S₁⁻¹.toEuclideanLin (x - m₁)⟫ +
        (1 - α) * ⟪x - m₂, S₂⁻¹.toEuclideanLin (x - m₂)⟫ =
        ⟪x, T.toEuclideanLin x⟫ - 2 * ⟪x, w⟫ + q₀ := by
      have hTx : T.toEuclideanLin x = α • S₁⁻¹.toEuclideanLin x + (1 - α) • S₂⁻¹.toEuclideanLin x :=
        by simp [T]
      rw [inner_sub_toEuclideanLin_sub hS₁.inv.isHermitian x m₁,
        inner_sub_toEuclideanLin_sub hS₂.inv.isHermitian x m₂,
        hTx, inner_add_right, inner_smul_right, inner_smul_right]
      dsimp only [w, q₀]; rw [inner_add_right, inner_smul_right, inner_smul_right]; ring
    rw [multivariateGaussianPDFReal_rpow_mul_repr α m₁ m₂ hS₁ hS₂ x, hquad]
  let Φ : (ι → ℝ) ≃ᵐ EuclideanSpace ℝ ι :=
    (MeasurableEquiv.toLp 2 (ι → ℝ)).trans b.repr.symm.toHomeomorph.toMeasurableEquiv
  have hΦ_mp : MeasurePreserving Φ volume volume :=
    b.repr.symm.measurePreserving.comp (PiLp.volume_preserving_toLp ι)
  have hΦ_eq : ∀ y : ι → ℝ, Φ y = ∑ j : ι, y j • b j := fun y ↦
    (b.sum_repr_symm (WithLp.toLp 2 y)).symm
  set s : ι → Set ℝ := fun j ↦
    if j = i₀ then (if 0 ≤ ⟪b i₀, w⟫ then Set.Ici 0 else Set.Iic 0) else Set.Icc 0 1
  set R : Set (ι → ℝ) := Set.univ.pi s
  have hR_meas : MeasurableSet R := MeasurableSet.univ_pi fun j ↦ by
    dsimp only [s]; split_ifs <;> first | exact measurableSet_Ici | exact measurableSet_Iic |
      exact measurableSet_Icc
  have hR_vol : (volume : Measure (ι → ℝ)) R = ∞ := by
    rw [volume_pi, Measure.pi_pi, ← Finset.mul_prod_erase Finset.univ
        (fun j ↦ (volume : Measure ℝ) (s j)) (Finset.mem_univ i₀)]
    have hi₀_vol : (volume : Measure ℝ) (s i₀) = ∞ := by
      simp only [s, ↓reduceIte]; split_ifs <;> [exact Real.volume_Ici; exact Real.volume_Iic]
    have hrest_vol : ∏ j ∈ Finset.univ.erase i₀, (volume : Measure ℝ) (s j) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_; dsimp only [s]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.ne_of_mem_erase hj)), Real.volume_Icc,
        sub_zero, ENNReal.ofReal_one]
    rw [hi₀_vol, hrest_vol, mul_one]
  set M : ℝ := -2⁻¹ * (q₀ + ∑ j : ι, (|hT_herm.eigenvalues j| + 2 * |⟪b j, w⟫|))
  set C_min : ℝ := c₀ * Real.exp M
  have hC_min_ne : ENNReal.ofReal C_min ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by dsimp [C_min]; positivity)).ne'
  have hbound : ∀ y ∈ R, C_min ≤ multivariateGaussianPDFReal m₁ S₁ (Φ y) ^ α *
      multivariateGaussianPDFReal m₂ S₂ (Φ y) ^ (1 - α) := by
    intro y hy; rw [hpt (Φ y)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc₀_pos.le
    rw [hΦ_eq y]
    have hquad_y : ⟪∑ j, y j • b j, T.toEuclideanLin (∑ j, y j • b j)⟫ =
        ∑ j, hT_herm.eigenvalues j * (y j) ^ 2 := by
      dsimp only [b]; simpa [RCLike.ofReal_real_eq_id, Real.norm_eq_abs, sq_abs] using
        hT_herm.inner_toEuclideanLin_sum_smul_eigenvectorBasis y
    have hlin_y : ⟪∑ j, y j • b j, w⟫ = ∑ j, y j * ⟪b j, w⟫ := by
      simp [sum_inner, real_inner_smul_left]
    rw [hquad_y, hlin_y]
    have hsum_le : ∑ j : ι, (hT_herm.eigenvalues j * (y j) ^ 2 - 2 * (y j * ⟪b j, w⟫)) ≤
        ∑ j : ι, (|hT_herm.eigenvalues j| + 2 * |⟪b j, w⟫|) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hyj : y j ∈ s j := hy j (Set.mem_univ j)
      by_cases hj : j = i₀
      · subst hj
        have hterm1 : hT_herm.eigenvalues j * (y j) ^ 2 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hlam_le (sq_nonneg _)
        have hterm2 : 0 ≤ 2 * (y j * ⟪b j, w⟫) := by
          simp only [s, ↓reduceIte] at hyj; split_ifs at hyj with hbw
          · exact mul_nonneg (by positivity) (mul_nonneg hyj hbw)
          · exact mul_nonneg (by positivity) (mul_nonneg_of_nonpos_of_nonpos hyj
              (not_le.mp hbw).le)
        have : 0 ≤ |hT_herm.eigenvalues j| + 2 * |⟪b j, w⟫| := by positivity
        linarith
      · dsimp only [s] at hyj; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj)] at hyj
        rcases hyj with ⟨hy0, hy1⟩
        have hsq_le : (y j) ^ 2 ≤ 1 := by nlinarith
        have hy_abs : |y j| ≤ 1 := abs_le.mpr ⟨by linarith, hy1⟩
        have h1 : hT_herm.eigenvalues j * (y j) ^ 2 ≤ |hT_herm.eigenvalues j| := by
          nlinarith [le_abs_self (hT_herm.eigenvalues j), abs_nonneg (hT_herm.eigenvalues j)]
        have h2 : -(2 * (y j * ⟪b j, w⟫)) ≤ 2 * |⟪b j, w⟫| := by
          have hmul : |y j * ⟪b j, w⟫| ≤ |⟪b j, w⟫| := by
            rw [abs_mul]; nlinarith [abs_nonneg (⟪b j, w⟫)]
          linarith [neg_le_abs (y j * ⟪b j, w⟫)]
        linarith
    have hsub : (∑ j, hT_herm.eigenvalues j * (y j) ^ 2) - 2 * (∑ j, y j * ⟪b j, w⟫) =
        ∑ j, (hT_herm.eigenvalues j * (y j) ^ 2 - 2 * (y j * ⟪b j, w⟫)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    dsimp only [M]; linarith
  rw [hellingerIntegral_multivariateGaussian_eq_lintegral m₁ m₂ hS₁ hS₂ hα, ← top_le_iff]
  calc (∞ : ℝ≥0∞) = ENNReal.ofReal C_min * (volume : Measure (ι → ℝ)) R := by
        rw [hR_vol, ENNReal.mul_top hC_min_ne]
    _ = ∫⁻ _ in R, ENNReal.ofReal C_min := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ y in R, ENNReal.ofReal (multivariateGaussianPDFReal m₁ S₁ (Φ y) ^ α *
          multivariateGaussianPDFReal m₂ S₂ (Φ y) ^ (1 - α)) :=
        setLIntegral_mono' hR_meas fun y hy ↦ ENNReal.ofReal_le_ofReal (hbound y hy)
    _ ≤ ∫⁻ y, ENNReal.ofReal (multivariateGaussianPDFReal m₁ S₁ (Φ y) ^ α *
          multivariateGaussianPDFReal m₂ S₂ (Φ y) ^ (1 - α)) := setLIntegral_le_lintegral _ _
    _ = ∫⁻ x : EuclideanSpace ℝ ι, ENNReal.ofReal (multivariateGaussianPDFReal m₁ S₁ x ^ α *
          multivariateGaussianPDFReal m₂ S₂ x ^ (1 - α)) := by
        rw [← hΦ_mp.lintegral_comp_emb Φ.measurableEmbedding]

end HellingerGaussian

/-! ### Closed-form Rényi divergence, threshold dichotomy, and specializations -/

section RenyiGaussian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Closed-form Rényi divergence for distinct-covariance multivariate Gaussians**: for positive
real order `0 < α` (`α ≠ 1`), mean vectors `m₁, m₂ : EuclideanSpace ℝ ι`, and positive-definite
covariances `S₁, S₂` such that `(1 - α) • S₁ + α • S₂` is positive definite,
`renyiDiv (ENNReal.ofReal α) (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂)` equals
the Gil–Alajaji–Linder closed-form expression. -/
theorem renyiDiv_multivariateGaussian_of_posDef
    (m₁ m₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1)
    (hSα : ((1 - α) • S₁ + α • S₂).PosDef) :
    renyiDiv (ENNReal.ofReal α) (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂) =
      ENNReal.ofReal (α / 2 * ⟪m₁ - m₂, ((1 - α) • S₁ + α • S₂)⁻¹.toEuclideanLin (m₁ - m₂)⟫ -
        (1 / (2 * (α - 1))) *
          Real.log (((1 - α) • S₁ + α • S₂).det / (S₁.det ^ (1 - α) * S₂.det ^ α))) := by
  set Sα := (1 - α) • S₁ + α • S₂
  set R : ℝ := (Sα.det / (S₁.det ^ (1 - α) * S₂.det ^ α)) ^ (-(1 / 2 : ℝ)) *
    Real.exp (α * (α - 1) / 2 * ⟪m₁ - m₂, Sα⁻¹.toEuclideanLin (m₁ - m₂)⟫)
  have h₁ := hS₁.det_pos; have h₂ := hS₂.det_pos; have hαd := hSα.det_pos
  have hR : 0 < R := by dsimp [R]; positivity
  rw [renyiDiv_ofReal hα₀ hα₁,
    hellingerIntegral_multivariateGaussian_of_posDef_comb m₁ m₂ hS₁ hS₂ hα₀ hSα,
    ENNReal.log_ofReal_of_pos hR, ← EReal.coe_mul, EReal.real_coe_toENNReal]
  congr 1; dsimp only [R]
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_rpow (div_pos hαd (by positivity)), Real.log_exp]
  field_simp [sub_ne_zero.mpr hα₁]; ring

/-- **Closed-form Rényi divergence under the precision-combination condition**: equivalent
formulation of `InformationTheory.renyiDiv_multivariateGaussian_of_posDef` assuming
`(α • S₁⁻¹ + (1 - α) • S₂⁻¹).PosDef`. -/
theorem renyiDiv_multivariateGaussian_of_inv_posDef
    (m₁ m₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1)
    (hT : (α • S₁⁻¹ + (1 - α) • S₂⁻¹).PosDef) :
    renyiDiv (ENNReal.ofReal α) (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂) =
      ENNReal.ofReal (α / 2 * ⟪m₁ - m₂, ((1 - α) • S₁ + α • S₂)⁻¹.toEuclideanLin (m₁ - m₂)⟫ -
        (1 / (2 * (α - 1))) *
          Real.log (((1 - α) • S₁ + α • S₂).det / (S₁.det ^ (1 - α) * S₂.det ^ α))) :=
  renyiDiv_multivariateGaussian_of_posDef m₁ m₂ hS₁ hS₂ hα₀ hα₁
    ((posDef_smul_inv_add_iff hS₁ hS₂ α).mp hT)

/-- **Infinite supercritical Rényi divergence when `(1 - α) • S₁ + α • S₂` fails to be positive
definite**: for `1 < α` and positive-definite covariances `S₁, S₂`, if
`¬ ((1 - α) • S₁ + α • S₂).PosDef`, then
`renyiDiv (ENNReal.ofReal α) (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂) = ∞`. -/
theorem renyiDiv_multivariateGaussian_of_not_posDef
    (m₁ m₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) {α : ℝ} (hα : 1 < α)
    (hSα : ¬ ((1 - α) • S₁ + α • S₂).PosDef) :
    renyiDiv (ENNReal.ofReal α) (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂) = ∞ := by
  have hα₀ : 0 < α := zero_lt_one.trans hα
  have hpos : 0 < (α - 1)⁻¹ := inv_pos.mpr (sub_pos.mpr hα)
  rw [renyiDiv_ofReal hα₀ hα.ne',
    hellingerIntegral_multivariateGaussian_of_not_posDef_comb m₁ m₂ hS₁ hS₂ hα₀ hSα,
    ENNReal.log_top, EReal.coe_mul_top_of_pos hpos, EReal.toENNReal_top]

/-- **Subcritical distinct-covariance multivariate Gaussian Rényi divergence**: for `0 < α < 1`,
positive definiteness of `(1 - α) • S₁ + α • S₂` holds automatically, yielding the closed-form
formula without an auxiliary matrix hypothesis. -/
theorem renyiDiv_multivariateGaussian_of_lt_one
    (m₁ m₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    renyiDiv (ENNReal.ofReal α) (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂) =
      ENNReal.ofReal (α / 2 * ⟪m₁ - m₂, ((1 - α) • S₁ + α • S₂)⁻¹.toEuclideanLin (m₁ - m₂)⟫ -
        (1 / (2 * (α - 1))) *
          Real.log (((1 - α) • S₁ + α • S₂).det / (S₁.det ^ (1 - α) * S₂.det ^ α))) :=
  renyiDiv_multivariateGaussian_of_posDef m₁ m₂ hS₁ hS₂ hα₀ hα₁.ne
    ((hS₁.smul (sub_pos.mpr hα₁)).add (hS₂.smul hα₀))

/-- **Equal-mean pure-covariance specialization**: for common mean `m : EuclideanSpace ℝ ι`,
positive-definite covariances `S₁, S₂`, and order `0 < α` (`α ≠ 1`) with
`((1 - α) • S₁ + α • S₂).PosDef`, the Rényi divergence depends only on the determinant ratio. -/
theorem renyiDiv_multivariateGaussian_same_mean
    (m : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1)
    (hSα : ((1 - α) • S₁ + α • S₂).PosDef) :
    renyiDiv (ENNReal.ofReal α) (multivariateGaussian m S₁) (multivariateGaussian m S₂) =
      ENNReal.ofReal (-(1 / (2 * (α - 1))) *
        Real.log (((1 - α) • S₁ + α • S₂).det / (S₁.det ^ (1 - α) * S₂.det ^ α))) := by
  rw [renyiDiv_multivariateGaussian_of_posDef m m hS₁ hS₂ hα₀ hα₁ hSα, sub_self, map_zero,
    inner_zero_right, mul_zero, zero_sub]
  congr 1; ring

/-- **Diagonal-covariance specialization**: for diagonal positive-definite covariances
`Matrix.diagonal d₁` and `Matrix.diagonal d₂` satisfying `∀ i, 0 < (1 - α) * d₁ i + α * d₂ i`,
the multivariate Gaussian Rényi divergence reduces to the coordinatewise sum of univariate
Gaussian Rényi divergences. -/
theorem renyiDiv_multivariateGaussian_diagonal
    (m₁ m₂ : EuclideanSpace ℝ ι) {d₁ d₂ : ι → ℝ}
    (hd₁ : ∀ i, 0 < d₁ i) (hd₂ : ∀ i, 0 < d₂ i) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1)
    (hdα : ∀ i, 0 < (1 - α) * d₁ i + α * d₂ i) :
    renyiDiv (ENNReal.ofReal α)
        (multivariateGaussian m₁ (Matrix.diagonal d₁))
        (multivariateGaussian m₂ (Matrix.diagonal d₂)) =
      ENNReal.ofReal (∑ i : ι,
        (α * (m₁ i - m₂ i) ^ 2 / (2 * ((1 - α) * d₁ i + α * d₂ i)) -
          (1 / (2 * (α - 1))) *
            Real.log (((1 - α) * d₁ i + α * d₂ i) / (d₁ i ^ (1 - α) * d₂ i ^ α)))) := by
  set dα : ι → ℝ := fun i ↦ (1 - α) * d₁ i + α * d₂ i
  have hS₁ := Matrix.posDef_diagonal_iff.mpr hd₁; have hS₂ := Matrix.posDef_diagonal_iff.mpr hd₂
  have hcomb : (1 - α) • Matrix.diagonal d₁ + α • Matrix.diagonal d₂ = Matrix.diagonal dα := by
    ext i j; by_cases hij : i = j <;> simp [dα, hij]
  have hSα : ((1 - α) • Matrix.diagonal d₁ + α • Matrix.diagonal d₂).PosDef :=
    hcomb ▸ Matrix.posDef_diagonal_iff.mpr hdα
  have hinv_diag : (Matrix.diagonal dα)⁻¹ = Matrix.diagonal (fun i ↦ (dα i)⁻¹) :=
    Matrix.inv_eq_right_inv <| by
      ext i j; by_cases hij : i = j
      · subst hij; simp only [Matrix.mul_diagonal, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
        exact mul_inv_cancel₀ (hdα i).ne'
      · simp [hij]
  have hquad : ⟪m₁ - m₂, (Matrix.diagonal dα)⁻¹.toEuclideanLin (m₁ - m₂)⟫ =
      ∑ i : ι, (m₁ i - m₂ i) ^ 2 / dα i := by
    rw [hinv_diag]; simp only [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec_diagonal, RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  have hlog_det : Real.log ((Matrix.diagonal dα).det /
        ((Matrix.diagonal d₁).det ^ (1 - α) * (Matrix.diagonal d₂).det ^ α)) =
      ∑ i : ι, Real.log (dα i / (d₁ i ^ (1 - α) * d₂ i ^ α)) := by
    simp only [Matrix.det_diagonal]
    have hpα := Finset.prod_pos fun i (_ : i ∈ Finset.univ) ↦ hdα i
    have hp₁ := Finset.prod_pos fun i (_ : i ∈ Finset.univ) ↦ hd₁ i
    have hp₂ := Finset.prod_pos fun i (_ : i ∈ Finset.univ) ↦ hd₂ i
    rw [Real.log_div hpα.ne' (by positivity),
      Real.log_mul (Real.rpow_pos_of_pos hp₁ _).ne' (Real.rpow_pos_of_pos hp₂ _).ne',
      Real.log_rpow hp₁, Real.log_rpow hp₂, Real.log_prod fun i _ ↦ (hdα i).ne',
      Real.log_prod fun i _ ↦ (hd₁ i).ne', Real.log_prod fun i _ ↦ (hd₂ i).ne',
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; have h₁ := hd₁ i; have h₂ := hd₂ i
    rw [Real.log_div (hdα i).ne' (by positivity),
      Real.log_mul (Real.rpow_pos_of_pos h₁ _).ne' (Real.rpow_pos_of_pos h₂ _).ne',
      Real.log_rpow h₁, Real.log_rpow h₂]
  rw [renyiDiv_multivariateGaussian_of_posDef m₁ m₂ hS₁ hS₂ hα₀ hα₁ hSα, hcomb, hquad, hlog_det,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only [dα]; field_simp [(hdα i).ne']

/-- **Concrete 2D heteroscedastic finite and infinite threshold witness**: on
`EuclideanSpace ℝ (Fin 2)` with `S₁ = diag(1, 1)`, `S₂ = diag(1, 2)`, `m₁ = (1, 0)`, and
`m₂ = (0, 0)`, the order-`2` Rényi divergence satisfies `renyiDiv 2 P P = 0`,
`0 < renyiDiv 2 P Q = ENNReal.ofReal (1 + 2⁻¹ * Real.log (4 / 3)) < ∞`, and `renyiDiv 2 Q P = ∞`
(since `(1 - 2) • S₂ + 2 • S₁ = diag(1, 0)` fails to be positive definite). -/
theorem renyiDiv_two_multivariateGaussian_fin2_witness :
    let S₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 1]
    let S₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let m₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let m₂ : EuclideanSpace ℝ (Fin 2) := 0
    let P : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian m₁ S₁
    let Q : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian m₂ S₂
    renyiDiv 2 P P = 0 ∧ renyiDiv 2 P Q = ENNReal.ofReal (1 + 2⁻¹ * Real.log (4 / 3)) ∧
      0 < renyiDiv 2 P Q ∧ renyiDiv 2 P Q < ∞ ∧ renyiDiv 2 Q P = ∞ := by
  let d₁ : Fin 2 → ℝ := ![1, 1]; let d₂ : Fin 2 → ℝ := ![1, 2]
  let m₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]; let m₂ : EuclideanSpace ℝ (Fin 2) := 0
  let P := multivariateGaussian m₁ (Matrix.diagonal d₁)
  let Q := multivariateGaussian m₂ (Matrix.diagonal d₂)
  have hd₁ : ∀ i : Fin 2, 0 < d₁ i := fun i ↦ by fin_cases i <;> norm_num [d₁]
  have hd₂ : ∀ i : Fin 2, 0 < d₂ i := fun i ↦ by fin_cases i <;> norm_num [d₂]
  have hS₁ := Matrix.posDef_diagonal_iff.mpr hd₁; have hS₂ := Matrix.posDef_diagonal_iff.mpr hd₂
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  have hval : renyiDiv 2 P Q = ENNReal.ofReal (1 + 2⁻¹ * Real.log (4 / 3)) := by
    have hd_comb : ∀ i : Fin 2, 0 < (1 - 2 : ℝ) * d₁ i + 2 * d₂ i := fun i ↦ by
      fin_cases i <;> norm_num [d₁, d₂]
    conv_lhs => arg 1; rw [h2]
    rw [renyiDiv_multivariateGaussian_diagonal m₁ m₂ hd₁ hd₂ zero_lt_two (by norm_num) hd_comb]
    congr 1; rw [Fin.sum_univ_two]
    simp only [m₁, m₂, d₁, d₂, PiLp.zero_apply, sub_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num [Real.one_rpow]; rw [show Real.log ((3 : ℝ) / 4) = -Real.log (4 / 3) by
      rw [← Real.log_inv, inv_div]]; ring
  have hnot : ¬ ((1 - (2 : ℝ)) • Matrix.diagonal d₂ + (2 : ℝ) • Matrix.diagonal d₁).PosDef := by
    have hcomb : (1 - (2 : ℝ)) • Matrix.diagonal d₂ + (2 : ℝ) • Matrix.diagonal d₁ =
        Matrix.diagonal ![1, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [d₁, d₂]; norm_num
    rw [hcomb, Matrix.posDef_diagonal_iff]; intro h; have h1 := h 1; norm_num at h1
  have htop : renyiDiv 2 Q P = ∞ := by
    conv_lhs => arg 1; rw [h2]
    exact renyiDiv_multivariateGaussian_of_not_posDef m₂ m₁ hS₂ hS₁ one_lt_two hnot
  have hlog := Real.log_pos (show (1 : ℝ) < 4 / 3 by norm_num)
  exact ⟨renyiDiv_self 2 P, hval, by rw [hval]; exact ENNReal.ofReal_pos.mpr (by linarith),
    hval ▸ ENNReal.ofReal_lt_top, htop⟩

end RenyiGaussian

end InformationTheory
