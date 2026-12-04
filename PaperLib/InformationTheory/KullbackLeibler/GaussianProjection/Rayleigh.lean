/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.KullbackLeibler.GaussianProjection.Basic
public import PaperLib.Statistics.Whitening.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Covariance Contrast, Generalized Rayleigh Quotients, and Same-Mean Gaussian KL Maximization

Spectral reduction of the generalized eigenproblem `R₁ v = λ R₀ v` to the symmetric covariance
contrast `C = R₀^{-1/2} R₁ R₀^{-1/2}`, generalized Rayleigh quotient bounds via ordered eigenvalues,
properties of the scalar covariance KL loss `klCovScalar`, and global maximization of same-mean
directional Gaussian Kullback–Leibler divergence by a unit generalized eigenvector.

## Main definitions

* `PaperLib.Matrix.covarianceContrast`: whitened covariance contrast matrix
  `R₀^{-1/2} R₁ R₀^{-1/2}`.
* `PaperLib.InformationTheory.klCovScalar`: 1D scalar covariance KL loss
  `2⁻¹ * (t - 1 - log t)`.

## Main results

* `PaperLib.Matrix.covarianceContrast_def`, `PaperLib.Matrix.covarianceContrast_apply`,
  `PaperLib.Matrix.isSymm_covarianceContrast`, `PaperLib.Matrix.isHermitian_covarianceContrast`,
  `PaperLib.Matrix.PosDef.covarianceContrast`: defining equations, symmetry, and preservation of
  positive definiteness for `covarianceContrast`.
* `PaperLib.Matrix.generalizedEigen_iff_covarianceContrast`,
  `PaperLib.Matrix.inner_covSqrt_covarianceContrast`,
  `PaperLib.Matrix.inner_toEuclideanLin_eq_norm_sq_covSqrt`,
  `PaperLib.Matrix.generalizedRayleigh_eq_covarianceContrast`: exact equivalence between
  generalized eigenvectors of `(R₁, R₀)` and eigenvectors of `covarianceContrast R₀ R₁` under
  `covSqrt R₀`, together with the generalized Rayleigh quotient identity.
* `PaperLib.Matrix.PosDef.eigenvalues₀_covarianceContrast_pos`,
  `PaperLib.Matrix.generalizedRayleigh_le_maxEigen`,
  `PaperLib.Matrix.minEigen_le_generalizedRayleigh`,
  `PaperLib.Matrix.exists_unit_generalizedEigenvector_attains_max`,
  `PaperLib.Matrix.exists_unit_generalizedEigenvector_attains_min`: positivity of eigenvalues for
  positive-definite `(R₀, R₁)` and sharp Rayleigh spectral bounds with unit generalized eigenvector
  attainment.
* `PaperLib.InformationTheory.klCovScalar_def`, `PaperLib.InformationTheory.klCovScalar_one`,
  `PaperLib.InformationTheory.klCovScalar_nonneg`, `PaperLib.InformationTheory.klCovScalar_pos`,
  `PaperLib.InformationTheory.klCovScalar_eq_zero_iff`,
  `PaperLib.InformationTheory.strictAntiOn_klCovScalar`,
  `PaperLib.InformationTheory.strictMonoOn_klCovScalar`,
  `PaperLib.InformationTheory.klCovScalar_le_max`: nonnegativity, monotonicity on `(0, 1]` and
  `[1, ∞)`, and interval-endpoint domination for `klCovScalar`.
* `PaperLib.InformationTheory.toReal_gaussianProjectedKL_same_mean_eq_klCovScalar`,
  `PaperLib.InformationTheory.toReal_gaussianProjectedKL_same_mean_le`, and
  `exists_unit_generalizedEigenvector_maximizes_gaussianProjectedKL_same_mean`:
  global same-mean directional Gaussian KL maximization over `EuclideanSpace ℝ ι`.

## References

* S. Kullback and R. A. Leibler, "On information and sufficiency", *The Annals of Mathematical
  Statistics* 22 (1951), 79–86, `doi:10.1214/aoms/1177729694`.
* R. J. Muirhead, *Aspects of Multivariate Statistical Theory*, Wiley (1982),
  `doi:10.1002/9780470316559`.
* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience
  (2006), `ISBN 978-0-471-24195-9`, `doi:10.1002/047174882x`.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press (2012),
  `doi:10.1017/cbo9781139020411`.
-/

public section

open Real
open scoped RealInnerProductSpace

namespace PaperLib.Matrix

open _root_.Matrix

section CovarianceContrast

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The whitened covariance contrast matrix `R₀^{-1/2} * R₁ * R₀^{-1/2}` associated with a
reference covariance `R₀` and target matrix `R₁`. -/
noncomputable def covarianceContrast (R₀ R₁ : _root_.Matrix ι ι ℝ) : _root_.Matrix ι ι ℝ :=
  posDefInvSqrt R₀ * R₁ * posDefInvSqrt R₀

/-- Definitional unfolding of `PaperLib.Matrix.covarianceContrast`. -/
theorem covarianceContrast_def (R₀ R₁ : _root_.Matrix ι ι ℝ) :
    covarianceContrast R₀ R₁ = posDefInvSqrt R₀ * R₁ * posDefInvSqrt R₀ := by
  rfl

/-- Entrywise expansion of `PaperLib.Matrix.covarianceContrast`. -/
@[simp, grind =]
theorem covarianceContrast_apply (R₀ R₁ : _root_.Matrix ι ι ℝ) (i j : ι) :
    covarianceContrast R₀ R₁ i j =
      ∑ k, ∑ l, posDefInvSqrt R₀ i k * R₁ k l * posDefInvSqrt R₀ l j := by
  simp only [covarianceContrast, _root_.Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

private lemma isSymm_posDefInvSqrt_raw (R₀ : _root_.Matrix ι ι ℝ) :
    (posDefInvSqrt R₀).IsSymm := by
  rw [IsSymm, posDefInvSqrt_def, transpose_nonsing_inv, (isSymm_covSqrt R₀).eq]

/-- Symmetry of `PaperLib.Matrix.covarianceContrast R₀ R₁` whenever `R₁` is symmetric. -/
theorem isSymm_covarianceContrast (R₀ : _root_.Matrix ι ι ℝ) {R₁ : _root_.Matrix ι ι ℝ}
    (hR₁ : R₁.IsSymm) :
    (covarianceContrast R₀ R₁).IsSymm := by
  have hinv : (posDefInvSqrt R₀)ᵀ = posDefInvSqrt R₀ := isSymm_posDefInvSqrt_raw R₀
  rw [IsSymm, covarianceContrast_def, transpose_mul, transpose_mul, hinv, hR₁.eq,
    _root_.Matrix.mul_assoc]

/-- Hermitianness of `PaperLib.Matrix.covarianceContrast R₀ R₁` whenever `R₁` is Hermitian. -/
theorem isHermitian_covarianceContrast (R₀ : _root_.Matrix ι ι ℝ) {R₁ : _root_.Matrix ι ι ℝ}
    (hR₁ : R₁.IsHermitian) :
    (covarianceContrast R₀ R₁).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_covarianceContrast R₀ hR₁.isSymm)

/-- For positive-definite `R₀` and `R₁`, `PaperLib.Matrix.covarianceContrast R₀ R₁` is positive
definite. -/
theorem PosDef.covarianceContrast {R₀ R₁ : _root_.Matrix ι ι ℝ} (hR₀ : R₀.PosDef)
    (hR₁ : R₁.PosDef) :
    (PaperLib.Matrix.covarianceContrast R₀ R₁).PosDef := by
  have hu : IsUnit (posDefInvSqrt R₀) := hR₀.posDef_posDefInvSqrt.isUnit
  have hform : PaperLib.Matrix.covarianceContrast R₀ R₁ =
      posDefInvSqrt R₀ * R₁ * star (posDefInvSqrt R₀) := by
    rw [covarianceContrast_def, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
      hR₀.isSymm_posDefInvSqrt.eq]
  rw [hform]
  exact (_root_.Matrix.IsUnit.posDef_star_right_conjugate_iff hu (x := R₁)).mpr hR₁

private lemma toEuclideanLin_covSqrt_comp_posDefInvSqrt {R₀ : _root_.Matrix ι ι ℝ}
    (hR₀ : R₀.PosDef) (v : EuclideanSpace ℝ ι) :
    (covSqrt R₀).toEuclideanLin ((posDefInvSqrt R₀).toEuclideanLin v) = v := by
  rw [← LinearMap.comp_apply, ← _root_.Matrix.toLpLin_mul_same, hR₀.covSqrt_mul_posDefInvSqrt]
  simp

private lemma toEuclideanLin_posDefInvSqrt_comp_covSqrt {R₀ : _root_.Matrix ι ι ℝ}
    (hR₀ : R₀.PosDef) (v : EuclideanSpace ℝ ι) :
    (posDefInvSqrt R₀).toEuclideanLin ((covSqrt R₀).toEuclideanLin v) = v := by
  rw [← LinearMap.comp_apply, ← _root_.Matrix.toLpLin_mul_same, hR₀.posDefInvSqrt_mul_covSqrt]
  simp

/-- **Generalized eigenproblem equivalence**: for positive-definite `R₀`, `v` is a generalized
eigenvector of `(R₁, R₀)` with eigenvalue `lam` if and only if `(covSqrt R₀).toEuclideanLin v` is
an eigenvector of `covarianceContrast R₀ R₁` with eigenvalue `lam`. -/
theorem generalizedEigen_iff_covarianceContrast {R₀ : _root_.Matrix ι ι ℝ} (hR₀ : R₀.PosDef)
    (R₁ : _root_.Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) (lam : ℝ) :
    R₁.toEuclideanLin v = lam • R₀.toEuclideanLin v ↔
      (covarianceContrast R₀ R₁).toEuclideanLin ((covSqrt R₀).toEuclideanLin v) =
        lam • (covSqrt R₀).toEuclideanLin v := by
  have hS : (covarianceContrast R₀ R₁) * covSqrt R₀ = posDefInvSqrt R₀ * R₁ := by
    rw [covarianceContrast_def, _root_.Matrix.mul_assoc, _root_.Matrix.mul_assoc,
      hR₀.posDefInvSqrt_mul_covSqrt, mul_one]
  have hLHS : (covarianceContrast R₀ R₁).toEuclideanLin ((covSqrt R₀).toEuclideanLin v) =
      (posDefInvSqrt R₀).toEuclideanLin (R₁.toEuclideanLin v) := by
    rw [← LinearMap.comp_apply, ← _root_.Matrix.toLpLin_mul_same, hS,
      _root_.Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  rw [hLHS]
  constructor
  · intro h
    have hinv : posDefInvSqrt R₀ * R₀ = covSqrt R₀ := by
      calc posDefInvSqrt R₀ * R₀
        _ = posDefInvSqrt R₀ * (covSqrt R₀ * covSqrt R₀) := by rw [hR₀.posSemidef.covSqrt_mul_self]
        _ = (posDefInvSqrt R₀ * covSqrt R₀) * covSqrt R₀ := by rw [_root_.Matrix.mul_assoc]
        _ = covSqrt R₀ := by rw [hR₀.posDefInvSqrt_mul_covSqrt, one_mul]
    rw [h, map_smul, ← LinearMap.comp_apply, ← _root_.Matrix.toLpLin_mul_same, hinv]
  · intro h
    have h1 := congrArg (covSqrt R₀).toEuclideanLin h
    rw [toEuclideanLin_covSqrt_comp_posDefInvSqrt hR₀, map_smul, ← LinearMap.comp_apply,
      ← _root_.Matrix.toLpLin_mul_same, hR₀.posSemidef.covSqrt_mul_self] at h1
    exact h1

/-- Quadratic form identity pulling `covarianceContrast R₀ R₁` back along `covSqrt R₀`. -/
theorem inner_covSqrt_covarianceContrast {R₀ : _root_.Matrix ι ι ℝ} (hR₀ : R₀.PosDef)
    (R₁ : _root_.Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    ⟪(covSqrt R₀).toEuclideanLin v,
      (covarianceContrast R₀ R₁).toEuclideanLin ((covSqrt R₀).toEuclideanLin v)⟫ =
      ⟪v, R₁.toEuclideanLin v⟫ := by
  have hS : (covarianceContrast R₀ R₁) * covSqrt R₀ = posDefInvSqrt R₀ * R₁ := by
    rw [covarianceContrast_def, _root_.Matrix.mul_assoc, _root_.Matrix.mul_assoc,
      hR₀.posDefInvSqrt_mul_covSqrt, mul_one]
  have hR : (covarianceContrast R₀ R₁).toEuclideanLin ((covSqrt R₀).toEuclideanLin v) =
      (posDefInvSqrt R₀).toEuclideanLin (R₁.toEuclideanLin v) := by
    rw [← LinearMap.comp_apply, ← _root_.Matrix.toLpLin_mul_same, hS,
      _root_.Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  have hsym : (posDefInvSqrt R₀).toEuclideanLin.IsSymmetric :=
    isSymmetric_toEuclideanLin_iff.mpr hR₀.posDef_posDefInvSqrt.isHermitian
  rw [hR, ← hsym _ _, toEuclideanLin_posDefInvSqrt_comp_covSqrt hR₀]

/-- Quadratic form of `R₀` as squared Euclidean norm of `(covSqrt R₀).toEuclideanLin v`. -/
theorem inner_toEuclideanLin_eq_norm_sq_covSqrt {R₀ : _root_.Matrix ι ι ℝ} (hR₀ : R₀.PosSemidef)
    (v : EuclideanSpace ℝ ι) :
    ⟪v, R₀.toEuclideanLin v⟫ = ‖(covSqrt R₀).toEuclideanLin v‖ ^ 2 := by
  have hsym : (covSqrt R₀).toEuclideanLin.IsSymmetric :=
    isSymmetric_toEuclideanLin_iff.mpr (posSemidef_covSqrt R₀).isHermitian
  calc ⟪v, R₀.toEuclideanLin v⟫
    _ = ⟪v, (covSqrt R₀ * covSqrt R₀).toEuclideanLin v⟫ := by rw [hR₀.covSqrt_mul_self]
    _ = ⟪v, (covSqrt R₀).toEuclideanLin ((covSqrt R₀).toEuclideanLin v)⟫ := by
      rw [_root_.Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    _ = ⟪(covSqrt R₀).toEuclideanLin v, (covSqrt R₀).toEuclideanLin v⟫ := (hsym _ _).symm
    _ = ‖(covSqrt R₀).toEuclideanLin v‖ ^ 2 := real_inner_self_eq_norm_sq _

/-- **Generalized Rayleigh quotient identity**: the generalized Rayleigh quotient of `(R₁, R₀)` at
`v` equals the ordinary Rayleigh quotient of `covarianceContrast R₀ R₁` at
`(covSqrt R₀).toEuclideanLin v`. -/
theorem generalizedRayleigh_eq_covarianceContrast {R₀ : _root_.Matrix ι ι ℝ} (hR₀ : R₀.PosDef)
    (R₁ : _root_.Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    ⟪v, R₁.toEuclideanLin v⟫ / ⟪v, R₀.toEuclideanLin v⟫ =
      ⟪(covSqrt R₀).toEuclideanLin v,
        (covarianceContrast R₀ R₁).toEuclideanLin ((covSqrt R₀).toEuclideanLin v)⟫ /
        ‖(covSqrt R₀).toEuclideanLin v‖ ^ 2 := by
  rw [inner_covSqrt_covarianceContrast hR₀ R₁ v,
    inner_toEuclideanLin_eq_norm_sq_covSqrt hR₀.posSemidef v]

end CovarianceContrast

section SpectralBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For positive-definite `R₀` and `R₁`, every ordered eigenvalue of `covarianceContrast R₀ R₁`
is strictly positive. -/
theorem PosDef.eigenvalues₀_covarianceContrast_pos {R₀ R₁ : _root_.Matrix ι ι ℝ}
    (hR₀ : R₀.PosDef) (hR₁ : R₁.PosDef) (i : Fin (Fintype.card ι)) :
    0 < (isHermitian_covarianceContrast R₀ hR₁.isHermitian).eigenvalues₀ i := by
  have hC : (PaperLib.Matrix.covarianceContrast R₀ R₁).PosDef :=
    PosDef.covarianceContrast hR₀ hR₁
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  have he : (isHermitian_covarianceContrast R₀ hR₁.isHermitian).eigenvalues₀ i =
      hC.1.eigenvalues (e i) := by
    simp only [IsHermitian.eigenvalues, Equiv.symm_apply_apply, e]
  rw [he]
  exact hC.eigenvalues_pos (e i)

variable [Nonempty ι]

private lemma hermitian_rayleigh_bounds {A : _root_.Matrix ι ι ℝ} (hA : A.IsHermitian)
    {w : EuclideanSpace ℝ ι} (hw : w ≠ 0) :
    hA.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩ ≤
        ⟪w, A.toEuclideanLin w⟫ / ‖w‖ ^ 2 ∧
      ⟪w, A.toEuclideanLin w⟫ / ‖w‖ ^ 2 ≤ hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  set T := A.toEuclideanLin
  have hT : T.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hA
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  have hexp : ⟪w, A.toEuclideanLin w⟫ =
      ∑ i : Fin (Fintype.card ι), hA.eigenvalues₀ i * ‖b.repr w i‖ ^ 2 := by
    rw [real_inner_comm]
    exact hT.re_inner_apply_self_eq_sum_eigenvalues_mul_sq finrank_euclideanSpace w
  have hsum_norm : ∑ i : Fin (Fintype.card ι), ‖b.repr w i‖ ^ 2 = ‖w‖ ^ 2 := by
    simp_rw [b.repr_apply_apply]
    exact b.sum_sq_norm_inner_right w
  have hwnorm : 0 < ‖w‖ ^ 2 := pow_pos (norm_pos_iff.mpr hw) 2
  set idxMax : Fin (Fintype.card ι) := ⟨0, Fintype.card_pos⟩
  set idxMin : Fin (Fintype.card ι) := ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩
  have hlow_sum : hA.eigenvalues₀ idxMin * ‖w‖ ^ 2 ≤ ⟪w, A.toEuclideanLin w⟫ := by
    rw [hexp, ← hsum_norm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    refine mul_le_mul_of_nonneg_right (hA.eigenvalues₀_antitone ?_) (sq_nonneg _)
    exact Fin.mk_le_mk.mpr (Nat.le_pred_of_lt i.isLt)
  have hup_sum : ⟪w, A.toEuclideanLin w⟫ ≤ hA.eigenvalues₀ idxMax * ‖w‖ ^ 2 := by
    rw [hexp, ← hsum_norm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    refine mul_le_mul_of_nonneg_right (hA.eigenvalues₀_antitone ?_) (sq_nonneg _)
    exact Fin.zero_le i
  exact ⟨(le_div_iff₀ hwnorm).mpr hlow_sum, (div_le_iff₀ hwnorm).mpr hup_sum⟩

/-- Upper spectral bound on the generalized Rayleigh quotient: for positive-definite `R₀`,
symmetric `R₁`, and nonzero `v`, `⟪v, R₁.toEuclideanLin v⟫ / ⟪v, R₀.toEuclideanLin v⟫` is at most
the largest eigenvalue of `covarianceContrast R₀ R₁`. -/
theorem generalizedRayleigh_le_maxEigen {R₀ R₁ : _root_.Matrix ι ι ℝ}
    (hR₀ : R₀.PosDef) (hR₁ : R₁.IsSymm) {v : EuclideanSpace ℝ ι} (hv : v ≠ 0) :
    ⟪v, R₁.toEuclideanLin v⟫ / ⟪v, R₀.toEuclideanLin v⟫ ≤
      (isHermitian_covarianceContrast R₀ (isHermitian_iff_isSymm.mpr hR₁)).eigenvalues₀
        ⟨0, Fintype.card_pos⟩ := by
  have hw_ne : (covSqrt R₀).toEuclideanLin v ≠ 0 := by
    intro h0
    exact hv (PosDef.toEuclideanLin_injective hR₀.posDef_covSqrt (by simpa using h0))
  rw [generalizedRayleigh_eq_covarianceContrast hR₀ R₁ v]
  exact (hermitian_rayleigh_bounds
    (isHermitian_covarianceContrast R₀ (isHermitian_iff_isSymm.mpr hR₁)) hw_ne).2

/-- Lower spectral bound on the generalized Rayleigh quotient: for positive-definite `R₀`,
symmetric `R₁`, and nonzero `v`, the smallest eigenvalue of `covarianceContrast R₀ R₁` is at most
`⟪v, R₁.toEuclideanLin v⟫ / ⟪v, R₀.toEuclideanLin v⟫`. -/
theorem minEigen_le_generalizedRayleigh {R₀ R₁ : _root_.Matrix ι ι ℝ}
    (hR₀ : R₀.PosDef) (hR₁ : R₁.IsSymm) {v : EuclideanSpace ℝ ι} (hv : v ≠ 0) :
    (isHermitian_covarianceContrast R₀ (isHermitian_iff_isSymm.mpr hR₁)).eigenvalues₀
        ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩ ≤
      ⟪v, R₁.toEuclideanLin v⟫ / ⟪v, R₀.toEuclideanLin v⟫ := by
  have hw_ne : (covSqrt R₀).toEuclideanLin v ≠ 0 := by
    intro h0
    exact hv (PosDef.toEuclideanLin_injective hR₀.posDef_covSqrt (by simpa using h0))
  rw [generalizedRayleigh_eq_covarianceContrast hR₀ R₁ v]
  exact (hermitian_rayleigh_bounds
    (isHermitian_covarianceContrast R₀ (isHermitian_iff_isSymm.mpr hR₁)) hw_ne).1

omit [Nonempty ι] in
private lemma exists_unit_generalizedEigenvector_at {R₀ R₁ : _root_.Matrix ι ι ℝ}
    (hR₀ : R₀.PosDef) (hR₁ : R₁.IsSymm) (k : Fin (Fintype.card ι)) :
    ∃ u : EuclideanSpace ℝ ι, ‖u‖ = 1 ∧
      R₁.toEuclideanLin u =
        (isHermitian_covarianceContrast R₀ (isHermitian_iff_isSymm.mpr hR₁)).eigenvalues₀ k •
          R₀.toEuclideanLin u ∧
      ⟪u, R₁.toEuclideanLin u⟫ / ⟪u, R₀.toEuclideanLin u⟫ =
        (isHermitian_covarianceContrast R₀ (isHermitian_iff_isSymm.mpr hR₁)).eigenvalues₀ k := by
  set hC := isHermitian_covarianceContrast R₀ (isHermitian_iff_isSymm.mpr hR₁)
  set e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  set w := hC.eigenvectorBasis (e k)
  have hw_norm : ‖w‖ = 1 := hC.eigenvectorBasis.orthonormal.1 (e k)
  have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw_norm
  have hw_eig : (covarianceContrast R₀ R₁).toEuclideanLin w = hC.eigenvalues₀ k • w := by
    have h2 : hC.eigenvalues (e k) = hC.eigenvalues₀ k := by
      simp only [IsHermitian.eigenvalues, Equiv.symm_apply_apply, e]
    simp [w, h2]
  set v₀ := (posDefInvSqrt R₀).toEuclideanLin w
  have hv₀_cov : (covSqrt R₀).toEuclideanLin v₀ = w :=
    toEuclideanLin_covSqrt_comp_posDefInvSqrt hR₀ w
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hv₀_cov
    exact hw_ne hv₀_cov.symm
  have hv₀_eig : R₁.toEuclideanLin v₀ = hC.eigenvalues₀ k • R₀.toEuclideanLin v₀ := by
    rw [generalizedEigen_iff_covarianceContrast hR₀ R₁ v₀ (hC.eigenvalues₀ k), hv₀_cov]
    exact hw_eig
  have hnorm_ne : ‖v₀‖ ≠ 0 := norm_ne_zero_iff.mpr hv₀_ne
  set u := ‖v₀‖⁻¹ • v₀
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v₀)), inv_mul_cancel₀ hnorm_ne]
  have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu_norm
  have hu_eig : R₁.toEuclideanLin u = hC.eigenvalues₀ k • R₀.toEuclideanLin u := by
    simp only [u, map_smul, hv₀_eig, smul_comm (‖v₀‖⁻¹) (hC.eigenvalues₀ k)]
  have hpos : 0 < ⟪u, R₀.toEuclideanLin u⟫ := PosDef.inner_toEuclideanLin_pos hR₀ hu_ne
  have hu_ray : ⟪u, R₁.toEuclideanLin u⟫ / ⟪u, R₀.toEuclideanLin u⟫ = hC.eigenvalues₀ k := by
    rw [hu_eig, real_inner_smul_right, mul_div_cancel_right₀ _ hpos.ne']
  exact ⟨u, hu_norm, hu_eig, hu_ray⟩

/-- Attainment of the maximum generalized Rayleigh quotient by a unit generalized eigenvector. -/
theorem exists_unit_generalizedEigenvector_attains_max {R₀ R₁ : _root_.Matrix ι ι ℝ}
    (hR₀ : R₀.PosDef) (hR₁ : R₁.IsSymm) :
    ∃ u : EuclideanSpace ℝ ι, ‖u‖ = 1 ∧
      R₁.toEuclideanLin u =
        (isHermitian_covarianceContrast R₀ (isHermitian_iff_isSymm.mpr hR₁)).eigenvalues₀
          ⟨0, Fintype.card_pos⟩ • R₀.toEuclideanLin u ∧
      ⟪u, R₁.toEuclideanLin u⟫ / ⟪u, R₀.toEuclideanLin u⟫ =
        (isHermitian_covarianceContrast R₀ (isHermitian_iff_isSymm.mpr hR₁)).eigenvalues₀
          ⟨0, Fintype.card_pos⟩ ∧
      ∀ v : EuclideanSpace ℝ ι, v ≠ 0 →
        ⟪v, R₁.toEuclideanLin v⟫ / ⟪v, R₀.toEuclideanLin v⟫ ≤
          ⟪u, R₁.toEuclideanLin u⟫ / ⟪u, R₀.toEuclideanLin u⟫ := by
  obtain ⟨u, hu_norm, hu_eig, hu_ray⟩ :=
    exists_unit_generalizedEigenvector_at hR₀ hR₁ ⟨0, Fintype.card_pos⟩
  exact ⟨u, hu_norm, hu_eig, hu_ray, fun v hv ↦
    hu_ray.symm ▸ generalizedRayleigh_le_maxEigen hR₀ hR₁ hv⟩

/-- Attainment of the minimum generalized Rayleigh quotient by a unit generalized eigenvector. -/
theorem exists_unit_generalizedEigenvector_attains_min {R₀ R₁ : _root_.Matrix ι ι ℝ}
    (hR₀ : R₀.PosDef) (hR₁ : R₁.IsSymm) :
    ∃ u : EuclideanSpace ℝ ι, ‖u‖ = 1 ∧
      R₁.toEuclideanLin u =
        (isHermitian_covarianceContrast R₀ (isHermitian_iff_isSymm.mpr hR₁)).eigenvalues₀
          ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩ • R₀.toEuclideanLin u ∧
      ⟪u, R₁.toEuclideanLin u⟫ / ⟪u, R₀.toEuclideanLin u⟫ =
        (isHermitian_covarianceContrast R₀ (isHermitian_iff_isSymm.mpr hR₁)).eigenvalues₀
          ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩ ∧
      ∀ v : EuclideanSpace ℝ ι, v ≠ 0 →
        ⟪u, R₁.toEuclideanLin u⟫ / ⟪u, R₀.toEuclideanLin u⟫ ≤
          ⟪v, R₁.toEuclideanLin v⟫ / ⟪v, R₀.toEuclideanLin v⟫ := by
  obtain ⟨u, hu_norm, hu_eig, hu_ray⟩ := exists_unit_generalizedEigenvector_at hR₀ hR₁
    ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩
  exact ⟨u, hu_norm, hu_eig, hu_ray, fun v hv ↦
    hu_ray.symm ▸ minEigen_le_generalizedRayleigh hR₀ hR₁ hv⟩

end SpectralBounds

end PaperLib.Matrix

namespace PaperLib.InformationTheory

/-! ### 1D scalar covariance KL loss -/

section ScalarKLCov

/-- The scalar covariance Kullback–Leibler loss `2⁻¹ * (t - 1 - Real.log t)` for a variance
ratio `t > 0`. -/
noncomputable def klCovScalar (t : ℝ) : ℝ :=
  2⁻¹ * (t - 1 - Real.log t)

/-- Definitional unfolding of `PaperLib.InformationTheory.klCovScalar`. -/
theorem klCovScalar_def (t : ℝ) :
    klCovScalar t = 2⁻¹ * (t - 1 - Real.log t) := by
  rfl

/-- At unit variance ratio `t = 1`, `klCovScalar 1 = 0`. -/
@[simp, grind =]
theorem klCovScalar_one : klCovScalar 1 = 0 := by
  simp [klCovScalar]

/-- `klCovScalar` is nonnegative on `(0, ∞)`. -/
theorem klCovScalar_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ klCovScalar t := by
  rw [klCovScalar_def]
  exact mul_nonneg (by positivity) (sub_nonneg.mpr (Real.log_le_sub_one_of_pos ht))

/-- `klCovScalar` is strictly positive on `(0, ∞) \ {1}`. -/
theorem klCovScalar_pos {t : ℝ} (ht : 0 < t) (ht1 : t ≠ 1) : 0 < klCovScalar t := by
  rw [klCovScalar_def]
  exact mul_pos (by positivity) (sub_pos.mpr (Real.log_lt_sub_one_of_pos ht ht1))

/-- For `t > 0`, `klCovScalar t = 0` if and only if `t = 1`. -/
theorem klCovScalar_eq_zero_iff {t : ℝ} (ht : 0 < t) : klCovScalar t = 0 ↔ t = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra ht1
  exact (klCovScalar_pos ht ht1).ne' h

/-- `klCovScalar` is strictly antitone on `(0, 1]`. -/
theorem strictAntiOn_klCovScalar : StrictAntiOn klCovScalar (Set.Ioc 0 1) := by
  intro x hx y hy hxy
  have hxpos : 0 < x := hx.1
  have hypos : 0 < y := hy.1
  have hy1 : y ≤ 1 := hy.2
  have hxy_ne : x / y ≠ 1 := (div_lt_one hypos).mpr hxy |>.ne
  have hlog : Real.log (x / y) < x / y - 1 :=
    Real.log_lt_sub_one_of_pos (div_pos hxpos hypos) hxy_ne
  have hmul : y * Real.log (x / y) < x - y := by
    have h1 := mul_lt_mul_of_pos_left hlog hypos
    rwa [mul_sub, mul_div_cancel₀ _ hypos.ne', mul_one] at h1
  have hlog_neg : Real.log x - Real.log y < 0 := sub_neg.mpr (Real.log_lt_log hxpos hxy)
  have hscale : Real.log x - Real.log y ≤ y * (Real.log x - Real.log y) := by
    have h0 : (1 - y) * (Real.log x - Real.log y) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hy1) hlog_neg.le
    linarith
  rw [Real.log_div hxpos.ne' hypos.ne'] at hmul
  rw [klCovScalar_def, klCovScalar_def]
  linarith

/-- `klCovScalar` is strictly monotone on `[1, ∞)`. -/
theorem strictMonoOn_klCovScalar : StrictMonoOn klCovScalar (Set.Ici 1) := by
  intro x hx y _ hxy
  have hx1 : 1 ≤ x := hx
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hypos : 0 < y := lt_trans hxpos hxy
  have hyx_ne : y / x ≠ 1 := (one_lt_div hxpos).mpr hxy |>.ne'
  have hlog : Real.log (y / x) < y / x - 1 :=
    Real.log_lt_sub_one_of_pos (div_pos hypos hxpos) hyx_ne
  have hmul : x * Real.log (y / x) < y - x := by
    have h1 := mul_lt_mul_of_pos_left hlog hxpos
    rwa [mul_sub, mul_div_cancel₀ _ hxpos.ne', mul_one] at h1
  have hlog_pos : 0 < Real.log y - Real.log x := sub_pos.mpr (Real.log_lt_log hxpos hxy)
  have hscale : Real.log y - Real.log x ≤ x * (Real.log y - Real.log x) := by
    have h0 : 0 ≤ (x - 1) * (Real.log y - Real.log x) :=
      mul_nonneg (sub_nonneg.mpr hx1) hlog_pos.le
    linarith
  rw [Real.log_div hypos.ne' hxpos.ne'] at hmul
  rw [klCovScalar_def, klCovScalar_def]
  linarith

/-- Endpoint domination for `klCovScalar`: for `0 < a ≤ t ≤ b`, `klCovScalar t` is bounded above
by `max (klCovScalar a) (klCovScalar b)`. -/
theorem klCovScalar_le_max {a t b : ℝ} (ha : 0 < a) (hat : a ≤ t) (htb : t ≤ b) :
    klCovScalar t ≤ max (klCovScalar a) (klCovScalar b) := by
  rcases le_total t 1 with ht1 | h1t
  · exact (strictAntiOn_klCovScalar.antitoneOn ⟨ha, hat.trans ht1⟩ ⟨lt_of_lt_of_le ha hat, ht1⟩
      hat).trans (le_max_left _ _)
  · exact (strictMonoOn_klCovScalar.monotoneOn h1t (h1t.trans htb) htb).trans (le_max_right _ _)

end ScalarKLCov

/-! ### Global same-mean directional Gaussian KL maximization -/

section SameMeanMaximization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Closed form for the same-mean directional projected Gaussian KL divergence in terms of the
scalar covariance KL loss `klCovScalar` applied to the generalized Rayleigh quotient. -/
theorem toReal_gaussianProjectedKL_same_mean_eq_klCovScalar (μ : EuclideanSpace ℝ ι)
    {R₀ R₁ : Matrix ι ι ℝ} (hR₀ : R₀.PosDef) (hR₁ : R₁.PosDef)
    {v : EuclideanSpace ℝ ι} (hv : v ≠ 0) :
    (gaussianProjectedKL μ μ R₁ R₀ v).toReal =
      klCovScalar (⟪v, R₁.toEuclideanLin v⟫ / ⟪v, R₀.toEuclideanLin v⟫) := by
  rw [toReal_gaussianProjectedKL μ μ hR₁ hR₀ hv, sub_self, inner_zero_right, zero_pow two_ne_zero,
    zero_div, add_zero, klCovScalar_def]
  have hlog : Real.log (⟪v, R₀.toEuclideanLin v⟫ / ⟪v, R₁.toEuclideanLin v⟫) =
      -Real.log (⟪v, R₁.toEuclideanLin v⟫ / ⟪v, R₀.toEuclideanLin v⟫) := by
    rw [← inv_div, Real.log_inv]
  rw [hlog]
  ring

/-- Global endpoint spectral upper bound on the same-mean directional projected Gaussian KL
divergence over all directions `v : EuclideanSpace ℝ ι`. -/
theorem toReal_gaussianProjectedKL_same_mean_le [Nonempty ι] (μ : EuclideanSpace ℝ ι)
    {R₀ R₁ : Matrix ι ι ℝ} (hR₀ : R₀.PosDef) (hR₁ : R₁.PosDef) (v : EuclideanSpace ℝ ι) :
    (gaussianProjectedKL μ μ R₁ R₀ v).toReal ≤
      max (klCovScalar ((PaperLib.Matrix.isHermitian_covarianceContrast R₀
              hR₁.isHermitian).eigenvalues₀
            ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩))
          (klCovScalar ((PaperLib.Matrix.isHermitian_covarianceContrast R₀
              hR₁.isHermitian).eigenvalues₀
            ⟨0, Fintype.card_pos⟩)) := by
  set idxMin : Fin (Fintype.card ι) :=
    ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩
  set idxMax : Fin (Fintype.card ι) := ⟨0, Fintype.card_pos⟩
  have hmin_pos :
      0 < (PaperLib.Matrix.isHermitian_covarianceContrast R₀ hR₁.isHermitian).eigenvalues₀ idxMin :=
    PaperLib.Matrix.PosDef.eigenvalues₀_covarianceContrast_pos hR₀ hR₁ idxMin
  by_cases hv : v = 0
  · subst hv
    rw [gaussianProjectedKL_zero, ENNReal.toReal_zero]
    exact (klCovScalar_nonneg hmin_pos).trans (le_max_left _ _)
  · rw [toReal_gaussianProjectedKL_same_mean_eq_klCovScalar μ hR₀ hR₁ hv]
    exact klCovScalar_le_max hmin_pos
      (PaperLib.Matrix.minEigen_le_generalizedRayleigh hR₀ hR₁.isHermitian.isSymm hv)
      (PaperLib.Matrix.generalizedRayleigh_le_maxEigen hR₀ hR₁.isHermitian.isSymm hv)

/-- Global maximization of the same-mean directional projected Gaussian KL divergence by a unit
generalized eigenvector of `(R₁, R₀)` (attaining either the minimum or the maximum generalized
eigenvalue of `covarianceContrast R₀ R₁`). -/
theorem exists_unit_generalizedEigenvector_maximizes_gaussianProjectedKL_same_mean
    [Nonempty ι] (μ : EuclideanSpace ℝ ι) {R₀ R₁ : Matrix ι ι ℝ}
    (hR₀ : R₀.PosDef) (hR₁ : R₁.PosDef) :
    ∃ u : EuclideanSpace ℝ ι, ‖u‖ = 1 ∧
      (∃ lam : ℝ, 0 < lam ∧ R₁.toEuclideanLin u = lam • R₀.toEuclideanLin u) ∧
      (gaussianProjectedKL μ μ R₁ R₀ u).toReal =
        max (klCovScalar ((PaperLib.Matrix.isHermitian_covarianceContrast R₀
                hR₁.isHermitian).eigenvalues₀
              ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩))
            (klCovScalar ((PaperLib.Matrix.isHermitian_covarianceContrast R₀
                hR₁.isHermitian).eigenvalues₀
              ⟨0, Fintype.card_pos⟩)) ∧
      ∀ v : EuclideanSpace ℝ ι,
        (gaussianProjectedKL μ μ R₁ R₀ v).toReal ≤ (gaussianProjectedKL μ μ R₁ R₀ u).toReal := by
  set idxMin : Fin (Fintype.card ι) :=
    ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩
  set idxMax : Fin (Fintype.card ι) := ⟨0, Fintype.card_pos⟩
  set lamMin :=
    (PaperLib.Matrix.isHermitian_covarianceContrast R₀ hR₁.isHermitian).eigenvalues₀ idxMin
  set lamMax :=
    (PaperLib.Matrix.isHermitian_covarianceContrast R₀ hR₁.isHermitian).eigenvalues₀ idxMax
  have hmin_pos : 0 < lamMin :=
    PaperLib.Matrix.PosDef.eigenvalues₀_covarianceContrast_pos hR₀ hR₁ idxMin
  have hmax_pos : 0 < lamMax :=
    PaperLib.Matrix.PosDef.eigenvalues₀_covarianceContrast_pos hR₀ hR₁ idxMax
  rcases le_total (klCovScalar lamMin) (klCovScalar lamMax) with hle | hle
  · obtain ⟨u, hu_norm, hu_eig, hu_ray, _⟩ :=
      PaperLib.Matrix.exists_unit_generalizedEigenvector_attains_max hR₀ hR₁.isHermitian.isSymm
    have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu_norm
    have hu_kl : (gaussianProjectedKL μ μ R₁ R₀ u).toReal =
        max (klCovScalar lamMin) (klCovScalar lamMax) := by
      rw [toReal_gaussianProjectedKL_same_mean_eq_klCovScalar μ hR₀ hR₁ hu_ne, hu_ray,
        max_eq_right hle]
    exact ⟨u, hu_norm, ⟨lamMax, hmax_pos, hu_eig⟩, hu_kl, fun v ↦
      (toReal_gaussianProjectedKL_same_mean_le μ hR₀ hR₁ v).trans_eq hu_kl.symm⟩
  · obtain ⟨u, hu_norm, hu_eig, hu_ray, _⟩ :=
      PaperLib.Matrix.exists_unit_generalizedEigenvector_attains_min hR₀ hR₁.isHermitian.isSymm
    have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu_norm
    have hu_kl : (gaussianProjectedKL μ μ R₁ R₀ u).toReal =
        max (klCovScalar lamMin) (klCovScalar lamMax) := by
      rw [toReal_gaussianProjectedKL_same_mean_eq_klCovScalar μ hR₀ hR₁ hu_ne, hu_ray,
        max_eq_left hle]
    exact ⟨u, hu_norm, ⟨lamMin, hmin_pos, hu_eig⟩, hu_kl, fun v ↦
      (toReal_gaussianProjectedKL_same_mean_le μ hR₀ hR₁ v).trans_eq hu_kl.symm⟩

end SameMeanMaximization

/-! ### Domain-authentic bivariate witnesses -/

section Witnesses

private noncomputable def witnessRefCov : Matrix (Fin 2) (Fin 2) ℝ :=
  _root_.Matrix.diagonal fun i ↦ if i = 0 then 1 else 4

private noncomputable def witnessAltCov : Matrix (Fin 2) (Fin 2) ℝ :=
  _root_.Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 1 then 8 else 2

private lemma posDef_witnessRefCov : witnessRefCov.PosDef :=
  _root_.Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num

private lemma isHermitian_witnessAltCov : witnessAltCov.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [witnessAltCov]

private lemma posDef_witnessAltCov : witnessAltCov.PosDef := by
  refine _root_.Matrix.PosDef.of_dotProduct_mulVec_pos isHermitian_witnessAltCov fun x hx ↦ ?_
  have hval : star x ⬝ᵥ (witnessAltCov.mulVec x) =
      (x 0 + 2 * x 1) ^ 2 + x 0 ^ 2 + 4 * x 1 ^ 2 := by
    simp only [star_trivial, dotProduct, _root_.Matrix.mulVec, witnessAltCov, Fin.sum_univ_two,
      _root_.Matrix.of_apply]
    norm_num
    ring
  rw [hval]
  by_contra hle
  push Not at hle
  have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0 + 2 * x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
  have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0 + 2 * x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
  exact hx (funext fun i ↦ by fin_cases i <;> assumption)

private lemma covSqrt_witnessRefCov :
    _root_.Matrix.covSqrt witnessRefCov =
      _root_.Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then 1 else 2 := by
  let D : Matrix (Fin 2) (Fin 2) ℝ := _root_.Matrix.diagonal fun i ↦ if i = 0 then 1 else 2
  have hDpsd : D.PosSemidef :=
    _root_.Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hsq : D * D = witnessRefCov := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D, witnessRefCov, _root_.Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  exact ((posDef_witnessRefCov.posSemidef.eq_covSqrt_iff hDpsd).mpr hsq).symm

private lemma posDefInvSqrt_witnessRefCov :
    _root_.Matrix.posDefInvSqrt witnessRefCov =
      _root_.Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then 1 else (2 : ℝ)⁻¹ := by
  rw [_root_.Matrix.posDefInvSqrt_def, covSqrt_witnessRefCov]
  refine _root_.Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [_root_.Matrix.mul_apply, Fin.sum_univ_two]

/-- Concrete `EuclideanSpace ℝ (Fin 2)` witness showing that a contrast eigenvector need not be
a generalized eigenvector. -/
private theorem exists_contrastEigenvector_not_generalized_witness :
    ∃ (R₀ R₁ : Matrix (Fin 2) (Fin 2) ℝ) (w u : EuclideanSpace ℝ (Fin 2)),
      R₀.PosDef ∧ R₁.PosDef ∧ ‖w‖ = 1 ∧ ‖u‖ = 1 ∧
      (PaperLib.Matrix.covarianceContrast R₀ R₁).toEuclideanLin w = (3 : ℝ) • w ∧
      ¬ (∃ lam : ℝ, R₁.toEuclideanLin w = lam • R₀.toEuclideanLin w) ∧
      R₁.toEuclideanLin u = (3 : ℝ) • R₀.toEuclideanLin u ∧
      (gaussianProjectedKL 0 0 R₁ R₀ w).toReal < (gaussianProjectedKL 0 0 R₁ R₀ u).toReal := by
  let R₀ := witnessRefCov
  let R₁ := witnessAltCov
  have hR₀ : R₀.PosDef := posDef_witnessRefCov
  have hR₁ : R₁.PosDef := posDef_witnessAltCov
  let s2 : ℝ := Real.sqrt 2
  let s5 : ℝ := Real.sqrt 5
  have hs2 : 0 < s2 := Real.sqrt_pos.mpr (by norm_num)
  have hs5 : 0 < s5 := Real.sqrt_pos.mpr (by norm_num)
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ ↦ s2⁻¹
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ if i = 0 then 2 * s5⁻¹ else s5⁻¹
  have hw_norm : ‖w‖ = 1 := by
    have hsq : ‖w‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [w, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two]
      have hs2sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      field_simp [hs2.ne']
      nlinarith [hs2sq]
    nlinarith [norm_nonneg w]
  have hu_norm : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [u, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two, Fin.isValue, ↓reduceIte,
        one_ne_zero]
      have hs5sq : s5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      field_simp [hs5.ne']
      nlinarith [hs5sq]
    nlinarith [norm_nonneg u]
  have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw_norm
  have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu_norm
  have hC_eq : PaperLib.Matrix.covarianceContrast R₀ R₁ = _root_.Matrix.of fun i j : Fin 2 ↦
      if i = j then (2 : ℝ) else 1 := by
    rw [PaperLib.Matrix.covarianceContrast_def, posDefInvSqrt_witnessRefCov]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [R₁, witnessAltCov, _root_.Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hw_eigC : (PaperLib.Matrix.covarianceContrast R₀ R₁).toEuclideanLin w = (3 : ℝ) • w := by
    rw [hC_eq]
    ext i
    fin_cases i <;>
      simp [w, _root_.Matrix.toLpLin_apply, _root_.Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      ring
  have hw_not_gen : ¬ (∃ lam : ℝ, R₁.toEuclideanLin w = lam • R₀.toEuclideanLin w) := by
    rintro ⟨lam, hlam⟩
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hlam
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hlam
    simp only [w, R₀, R₁, witnessRefCov, witnessAltCov, _root_.Matrix.toLpLin_apply,
      _root_.Matrix.mulVec, dotProduct, Fin.sum_univ_two, _root_.Matrix.of_apply,
      _root_.Matrix.diagonal_apply, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul, Fin.isValue,
      ↓reduceIte, one_ne_zero, zero_ne_one, and_self, and_true, and_false] at h0 h1
    have h0' : 4 * s2⁻¹ = lam * s2⁻¹ := by linarith
    have h1' : 10 * s2⁻¹ = lam * (4 * s2⁻¹) := by linarith
    have hlam4 : lam = 4 := mul_right_cancel₀ (inv_ne_zero hs2.ne') h0'.symm
    rw [hlam4] at h1'
    have h16 : (10 : ℝ) = 16 := mul_right_cancel₀ (inv_ne_zero hs2.ne') (by linarith)
    norm_num at h16
  have hu_eig : R₁.toEuclideanLin u = (3 : ℝ) • R₀.toEuclideanLin u := by
    ext i
    fin_cases i <;>
      simp [u, R₀, R₁, witnessRefCov, witnessAltCov, _root_.Matrix.toLpLin_apply,
        _root_.Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have hw_ray : ⟪w, R₁.toEuclideanLin w⟫ / ⟪w, R₀.toEuclideanLin w⟫ = 14 / 5 := by
    have hnum : ⟪w, R₁.toEuclideanLin w⟫ = 7 := by
      have hs2sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hcomp : ⟪w, R₁.toEuclideanLin w⟫ = 14 * (s2⁻¹) ^ 2 := by
        simp only [w, R₁, witnessAltCov, PiLp.inner_apply, _root_.Matrix.toLpLin_apply,
          _root_.Matrix.mulVec, dotProduct, Fin.sum_univ_two, _root_.Matrix.of_apply,
          RCLike.inner_apply, conj_trivial, Fin.isValue, ↓reduceIte, zero_ne_one, and_false,
          and_true, one_ne_zero]
        ring
      rw [hcomp, inv_pow, hs2sq]
      norm_num
    have hden : ⟪w, R₀.toEuclideanLin w⟫ = 5 / 2 := by
      have hs2sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hcomp : ⟪w, R₀.toEuclideanLin w⟫ = 5 * (s2⁻¹) ^ 2 := by
        simp only [w, R₀, witnessRefCov, PiLp.inner_apply, _root_.Matrix.toLpLin_apply,
          _root_.Matrix.mulVec, dotProduct, Fin.sum_univ_two, _root_.Matrix.diagonal_apply,
          RCLike.inner_apply, conj_trivial, Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one]
        ring
      rw [hcomp, inv_pow, hs2sq]
      norm_num
    rw [hnum, hden]
    norm_num
  have hu_ray : ⟪u, R₁.toEuclideanLin u⟫ / ⟪u, R₀.toEuclideanLin u⟫ = 3 := by
    rw [hu_eig, real_inner_smul_right,
      mul_div_cancel_right₀ _ (PaperLib.Matrix.PosDef.inner_toEuclideanLin_pos hR₀ hu_ne).ne']
  have hlt :
      (gaussianProjectedKL 0 0 R₁ R₀ w).toReal < (gaussianProjectedKL 0 0 R₁ R₀ u).toReal := by
    rw [toReal_gaussianProjectedKL_same_mean_eq_klCovScalar 0 hR₀ hR₁ hw_ne,
      toReal_gaussianProjectedKL_same_mean_eq_klCovScalar 0 hR₀ hR₁ hu_ne, hw_ray, hu_ray]
    exact strictMonoOn_klCovScalar (by norm_num) (by norm_num) (by norm_num)
  exact ⟨R₀, R₁, w, u, hR₀, hR₁, hw_norm, hu_norm, hw_eigC, hw_not_gen, hu_eig, hlt⟩

/-- Concrete `EuclideanSpace ℝ (Fin 2)` witness showing that the smaller generalized eigenvalue
can dominate `klCovScalar`. -/
private theorem exists_smallEigenvalue_dominates_klCovScalar_witness :
    ∃ (R₀ R₁ : Matrix (Fin 2) (Fin 2) ℝ) (uMin uMax : EuclideanSpace ℝ (Fin 2)),
      R₀.PosDef ∧ R₁.PosDef ∧ ‖uMin‖ = 1 ∧ ‖uMax‖ = 1 ∧
      R₁.toEuclideanLin uMin = ((10 : ℝ)⁻¹) • R₀.toEuclideanLin uMin ∧
      R₁.toEuclideanLin uMax = (2 : ℝ) • R₀.toEuclideanLin uMax ∧
      |(10 : ℝ)⁻¹ - 1| < |(2 : ℝ) - 1| ∧
      klCovScalar 2 < klCovScalar (10 : ℝ)⁻¹ ∧
      (gaussianProjectedKL 0 0 R₁ R₀ uMax).toReal <
        (gaussianProjectedKL 0 0 R₁ R₀ uMin).toReal ∧
      ∀ v : EuclideanSpace ℝ (Fin 2),
        (gaussianProjectedKL 0 0 R₁ R₀ v).toReal ≤ (gaussianProjectedKL 0 0 R₁ R₀ uMin).toReal := by
  let R₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let R₁ : Matrix (Fin 2) (Fin 2) ℝ :=
    _root_.Matrix.diagonal fun i ↦ if i = 0 then (10 : ℝ)⁻¹ else 2
  have hR₀ : R₀.PosDef := _root_.Matrix.PosDef.one
  have hR₁ : R₁.PosDef := _root_.Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  let uMin : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let uMax : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have huMin_norm : ‖uMin‖ = 1 := by simp [uMin]
  have huMax_norm : ‖uMax‖ = 1 := by simp [uMax]
  have huMin_ne : uMin ≠ 0 := fun h0 ↦ by simp [h0] at huMin_norm
  have huMax_ne : uMax ≠ 0 := fun h0 ↦ by simp [h0] at huMax_norm
  have huMin_eig : R₁.toEuclideanLin uMin = ((10 : ℝ)⁻¹) • R₀.toEuclideanLin uMin := by
    ext i
    fin_cases i <;> simp [uMin, R₀, R₁, _root_.Matrix.toLpLin_apply]
  have huMax_eig : R₁.toEuclideanLin uMax = (2 : ℝ) • R₀.toEuclideanLin uMax := by
    ext i
    fin_cases i <;> simp [uMax, R₀, R₁, _root_.Matrix.toLpLin_apply]
  have hkl_lt : klCovScalar 2 < klCovScalar (10 : ℝ)⁻¹ := by
    have hexp : Real.exp (19 / 10 : ℝ) < 20 := by
      have h1 : Real.exp (19 / 10 : ℝ) < Real.exp 2 := Real.exp_lt_exp.mpr (by norm_num)
      have h2 : Real.exp (2 : ℝ) = Real.exp 1 * Real.exp 1 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      have h3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      nlinarith [Real.exp_pos (1 : ℝ)]
    have hlog20 : (19 / 10 : ℝ) < Real.log 20 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp
    have hlog_eq : Real.log (20 : ℝ) = Real.log 2 + Real.log 10 := by
      rw [show (20 : ℝ) = 2 * 10 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    rw [klCovScalar_def, klCovScalar_def, Real.log_inv]
    linarith
  have hproj_lt : (gaussianProjectedKL 0 0 R₁ R₀ uMax).toReal <
      (gaussianProjectedKL 0 0 R₁ R₀ uMin).toReal := by
    rw [toReal_gaussianProjectedKL_same_mean_eq_klCovScalar 0 hR₀ hR₁ huMax_ne,
      toReal_gaussianProjectedKL_same_mean_eq_klCovScalar 0 hR₀ hR₁ huMin_ne,
      huMax_eig, huMin_eig,
      real_inner_smul_right,
      mul_div_cancel_right₀ _ (PaperLib.Matrix.PosDef.inner_toEuclideanLin_pos hR₀ huMax_ne).ne',
      real_inner_smul_right,
      mul_div_cancel_right₀ _ (PaperLib.Matrix.PosDef.inner_toEuclideanLin_pos hR₀ huMin_ne).ne']
    exact hkl_lt
  have hmax_all : ∀ v : EuclideanSpace ℝ (Fin 2),
      (gaussianProjectedKL 0 0 R₁ R₀ v).toReal ≤ (gaussianProjectedKL 0 0 R₁ R₀ uMin).toReal := by
    intro v
    by_cases hv : v = 0
    · subst hv
      rw [gaussianProjectedKL_zero, ENNReal.toReal_zero]
      exact ENNReal.toReal_nonneg
    · have hray_bounds : (10 : ℝ)⁻¹ ≤ ⟪v, R₁.toEuclideanLin v⟫ / ⟪v, R₀.toEuclideanLin v⟫ ∧
          ⟪v, R₁.toEuclideanLin v⟫ / ⟪v, R₀.toEuclideanLin v⟫ ≤ 2 := by
        have hden : 0 < ⟪v, R₀.toEuclideanLin v⟫ :=
          PaperLib.Matrix.PosDef.inner_toEuclideanLin_pos hR₀ hv
        have hq0 : ⟪v, R₀.toEuclideanLin v⟫ = v 0 ^ 2 + v 1 ^ 2 := by
          rw [show R₀.toEuclideanLin v = v by simp [R₀], real_inner_self_eq_norm_sq,
            EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [sq]
        have hq1 : ⟪v, R₁.toEuclideanLin v⟫ = (10 : ℝ)⁻¹ * v 0 ^ 2 + 2 * v 1 ^ 2 := by
          simp only [R₁, PiLp.inner_apply, _root_.Matrix.toLpLin_apply, _root_.Matrix.mulVec,
            dotProduct, Fin.sum_univ_two, _root_.Matrix.diagonal_apply, RCLike.inner_apply,
            conj_trivial, Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one]
          ring
        refine ⟨(le_div_iff₀ hden).mpr ?_, (div_le_iff₀ hden).mpr ?_⟩ <;>
          nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      rw [toReal_gaussianProjectedKL_same_mean_eq_klCovScalar 0 hR₀ hR₁ hv,
        toReal_gaussianProjectedKL_same_mean_eq_klCovScalar 0 hR₀ hR₁ huMin_ne,
        huMin_eig, real_inner_smul_right,
        mul_div_cancel_right₀ _ (PaperLib.Matrix.PosDef.inner_toEuclideanLin_pos hR₀ huMin_ne).ne']
      exact (klCovScalar_le_max (by norm_num) hray_bounds.1 hray_bounds.2).trans
        (max_eq_left hkl_lt.le).le
  exact ⟨R₀, R₁, uMin, uMax, hR₀, hR₁, huMin_norm, huMax_norm, huMin_eig, huMax_eig,
    by norm_num, hkl_lt, hproj_lt, hmax_all⟩

end Witnesses

end PaperLib.InformationTheory
