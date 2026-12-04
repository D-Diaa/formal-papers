/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Whitening.PCAOptimality
public import PaperLib.Statistics.Nonparametric.HigherMoments
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Principal Component Analysis, Sample Covariance Spectra, and Equivariant Degeneracy

Finite-sample and unbiased sample covariance matrices, symmetry, positive semidefiniteness, trace
identities, explained and cumulative variance ratios, positive-scaling invariance, observation
reindexing invariance, permutation-equivariant covariance commutation, orthogonal eigenbasis
conjugation invariance, and equivariant spectral degeneracy on irreducible invariant subspaces,
built directly on `Matrix.IsSortedEigenDecomp`, `Matrix.pcaCompVec`,
`ProbabilityTheory.sampleMean`, `ProbabilityTheory.centerVec`, `ProbabilityTheory.sampleVariance`,
`ProbabilityTheory.sampleCovariance`, and `ProbabilityTheory.empiricalCorrelation`. All results are
proved under standard Lean axioms.

## Main definitions

- `ProbabilityTheory.sampleCovMatrix`, `ProbabilityTheory.unbiasedCovMatrix`: population ($n^{-1}$)
  and Bessel-corrected ($(n - 1)^{-1}$) finite-sample covariance matrices.
- `ProbabilityTheory.pcaExplainedVarianceRatio`, `ProbabilityTheory.pcaCumulativeVarianceRatio`:
  individual and leading-$k$ cumulative explained variance ratios.
- `ProbabilityTheory.zeroSumSubspace`: the zero-sum contrast subspace $\{v \mid \sum_i v_i = 0\}$.

## Main results

- `ProbabilityTheory.unbiasedCovMatrix_apply_eq`, `ProbabilityTheory.isSymm_sampleCovMatrix`,
  `ProbabilityTheory.isHermitian_sampleCovMatrix`, `ProbabilityTheory.posSemidef_sampleCovMatrix`,
  `ProbabilityTheory.isSymm_unbiasedCovMatrix`, `ProbabilityTheory.isHermitian_unbiasedCovMatrix`,
  `ProbabilityTheory.posSemidef_unbiasedCovMatrix`,
  `ProbabilityTheory.trace_sampleCovMatrix_eq_sum_sampleVariance`,
  `ProbabilityTheory.trace_unbiasedCovMatrix_eq`,
  `ProbabilityTheory.trace_eq_sum_eigenvalues_of_isSortedEigenDecomp`,
  `ProbabilityTheory.eigenvalues_nonneg_of_isSortedEigenDecomp`: entrywise formula, symmetry,
  positive semidefiniteness, trace identities, and spectral nonnegativity.
- `ProbabilityTheory.pcaExplainedVarianceRatio_smul`,
  `ProbabilityTheory.pcaCumulativeVarianceRatio_smul`,
  `ProbabilityTheory.sum_pcaExplainedVarianceRatio_eq_one`,
  `ProbabilityTheory.isSortedEigenDecomp_unbiasedCovMatrix_of_sampleCovMatrix`,
  `ProbabilityTheory.pcaCumulativeVarianceRatio_kyFan_le`: positive-scaling invariance, unit sum,
  and Ky Fan compression optimality.
- `ProbabilityTheory.sampleCovMatrix_comp_equiv_obs`,
  `ProbabilityTheory.unbiasedCovMatrix_comp_equiv_obs`,
  `ProbabilityTheory.empiricalCorrelation_multiset_eq_of_equivariant`,
  `ProbabilityTheory.sampleCovMatrix_comm_permMatrix_of_equivariant`,
  `ProbabilityTheory.unbiasedCovMatrix_comm_permMatrix_of_equivariant`: reindexing and
  permutation-equivariant covariance/correlation symmetries.
- `ProbabilityTheory.isSortedEigenDecomp_mul_left_of_commute`,
  `ProbabilityTheory.spectral_degeneracy_of_irreducible_invariant`,
  `ProbabilityTheory.spectral_degeneracy_of_transitive_zeroSum_subspace`,
  `ProbabilityTheory.irreducible_zeroSumSubspace_perm`,
  `ProbabilityTheory.eigenvalue_multiplicity_of_zeroSum_scalar`,
  `ProbabilityTheory.not_strictAnti_eigenvalues_of_commute_perm`: orthogonal conjugation and
  equivariant spectral degeneracy on irreducible/zero-sum subspaces.

## References

- [K. Pearson, *On lines and planes of closest fit to systems of points in space*][pearson1901],
  Philos. Mag. (6) **2** (1901), 559–572, doi:10.1080/14786440109462720.
- [H. Hotelling, *Analysis of a complex of statistical variables into principal
  components*][hotelling1933], J. Educ. Psychol. **24** (1933), 417–441, doi:10.1037/h0071325.
- [Ky Fan, *On a theorem of Weyl concerning eigenvalues of linear transformations
  I*][fan1949], Proc. Natl. Acad. Sci. USA **35** (1949), 652–655, doi:10.1073/pnas.35.11.652.
- [J.-P. Serre, *Linear Representations of Finite Groups*][serre1977], Springer, 1977,
  doi:10.1007/978-1-4684-9458-7.
- [R. J. Muirhead, *Aspects of Multivariate Statistical Theory*][muirhead1982], Wiley, 1982,
  doi:10.1002/9780470316559.
- [I. T. Jolliffe, *Principal Component Analysis*][jolliffe2002], 2nd ed., Springer, 2002,
  doi:10.1007/b98835.
- [R. A. Horn and C. R. Johnson, *Matrix Analysis*][horn_johnson_2012], 2nd ed., Cambridge
  University Press, 2012, doi:10.1017/cbo9781139020411.
-/

public section

open scoped Matrix MatrixOrder

namespace ProbabilityTheory

/-! ### Sample and Unbiased Covariance Matrices -/

section CovarianceMatrices

variable {κ ι : Type*} [Fintype κ]

/-- Population-normalized finite-sample covariance matrix
$\hat{\Sigma}(X)_{ij} = \mathrm{Cov}_n(X_{\cdot, i}, X_{\cdot, j})$ of a data matrix
`X : κ → ι → ℝ` with observations indexed by `κ` and features by `ι`. -/
@[expose] noncomputable def sampleCovMatrix (X : κ → ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ sampleCovariance (fun k ↦ X k i) (fun k ↦ X k j)

lemma sampleCovMatrix_def (X : κ → ι → ℝ) :
    sampleCovMatrix X = Matrix.of fun i j ↦ sampleCovariance (fun k ↦ X k i) (fun k ↦ X k j) := rfl

@[simp, grind =]
lemma sampleCovMatrix_apply (X : κ → ι → ℝ) (i j : ι) :
    sampleCovMatrix X i j = sampleCovariance (fun k ↦ X k i) (fun k ↦ X k j) := rfl

lemma sampleCovMatrix_diag (X : κ → ι → ℝ) (i : ι) :
    sampleCovMatrix X i i = sampleVariance (fun k ↦ X k i) := sampleCovariance_self _

/-- Unbiased (Bessel-corrected, $(n - 1)^{-1}$) finite-sample covariance matrix
$S(X) = \frac{|\kappa|}{|\kappa| - 1} \hat{\Sigma}(X)$. -/
@[expose] noncomputable def unbiasedCovMatrix (X : κ → ι → ℝ) : Matrix ι ι ℝ :=
  ((Fintype.card κ : ℝ) / ((Fintype.card κ : ℝ) - 1)) • sampleCovMatrix X

lemma unbiasedCovMatrix_def (X : κ → ι → ℝ) :
    unbiasedCovMatrix X =
      ((Fintype.card κ : ℝ) / ((Fintype.card κ : ℝ) - 1)) • sampleCovMatrix X := rfl

@[simp, grind =]
lemma unbiasedCovMatrix_apply (X : κ → ι → ℝ) (i j : ι) :
    unbiasedCovMatrix X i j =
      ((Fintype.card κ : ℝ) / ((Fintype.card κ : ℝ) - 1)) * sampleCovMatrix X i j := rfl

/-- Entrywise centered-sum formula for `unbiasedCovMatrix` when `1 < Fintype.card κ`. -/
theorem unbiasedCovMatrix_apply_eq (hκ : 1 < Fintype.card κ) (X : κ → ι → ℝ) (i j : ι) :
    unbiasedCovMatrix X i j =
      (∑ k : κ, centerVec (fun k ↦ X k i) k * centerVec (fun k ↦ X k j) k) /
        ((Fintype.card κ : ℝ) - 1) := by
  have hn : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [unbiasedCovMatrix_apply, sampleCovMatrix_apply, sampleCovariance_eq_sum_centerVec]; field_simp

/-- Symmetry of `sampleCovMatrix`. -/
theorem isSymm_sampleCovMatrix (X : κ → ι → ℝ) : (sampleCovMatrix X).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, sampleCovMatrix_apply, sampleCovariance_comm]

/-- Hermitian property of `sampleCovMatrix`. -/
theorem isHermitian_sampleCovMatrix (X : κ → ι → ℝ) :
    (sampleCovMatrix X).IsHermitian := isSymm_sampleCovMatrix X

/-- Positive semidefiniteness of `sampleCovMatrix`. -/
theorem posSemidef_sampleCovMatrix [Finite ι] (X : κ → ι → ℝ) :
    (sampleCovMatrix X).PosSemidef := by
  have := Fintype.ofFinite ι
  have hsum : sampleCovMatrix X =
      (1 / (Fintype.card κ : ℝ)) •
        ∑ k : κ, Matrix.vecMulVec (fun i ↦ centerVec (fun r ↦ X r i) k)
          (star fun i ↦ centerVec (fun r ↦ X r i) k) := by
    ext i j
    simp only [sampleCovMatrix_apply, sampleCovariance_eq_sum_centerVec, Matrix.smul_apply,
      Matrix.sum_apply, Matrix.vecMulVec_apply, star_trivial, smul_eq_mul]
    ring
  rw [hsum]
  exact (Matrix.posSemidef_sum _ fun k _ ↦ Matrix.posSemidef_vecMulVec_self_star _).smul
    (by positivity)

/-- Symmetry of `unbiasedCovMatrix`. -/
theorem isSymm_unbiasedCovMatrix (X : κ → ι → ℝ) :
    (unbiasedCovMatrix X).IsSymm := (isSymm_sampleCovMatrix X).smul _

/-- Hermitian property of `unbiasedCovMatrix`. -/
theorem isHermitian_unbiasedCovMatrix (X : κ → ι → ℝ) :
    (unbiasedCovMatrix X).IsHermitian := isSymm_unbiasedCovMatrix X

private lemma besselFactor_nonneg (n : ℕ) : 0 ≤ (n : ℝ) / ((n : ℝ) - 1) := by
  rcases le_or_gt (1 : ℕ) n with hn1 | hn0
  · exact div_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr (by exact_mod_cast hn1))
  · obtain rfl : n = 0 := by omega
    simp

/-- Positive semidefiniteness of `unbiasedCovMatrix`. -/
theorem posSemidef_unbiasedCovMatrix [Finite ι] (X : κ → ι → ℝ) :
    (unbiasedCovMatrix X).PosSemidef :=
  (posSemidef_sampleCovMatrix X).smul (besselFactor_nonneg (Fintype.card κ))

/-- Trace of `sampleCovMatrix` equals the sum of coordinate sample variances. -/
theorem trace_sampleCovMatrix_eq_sum_sampleVariance [Fintype ι] (X : κ → ι → ℝ) :
    (sampleCovMatrix X).trace = ∑ i : ι, sampleVariance (fun k ↦ X k i) := by
  simp only [Matrix.trace, Matrix.diag_apply, sampleCovMatrix_diag]

/-- Trace of `unbiasedCovMatrix` equals the Bessel-rescaled sum of coordinate sample variances. -/
theorem trace_unbiasedCovMatrix_eq [Fintype ι] (X : κ → ι → ℝ) :
    (unbiasedCovMatrix X).trace =
      ((Fintype.card κ : ℝ) / ((Fintype.card κ : ℝ) - 1)) *
        ∑ i : ι, sampleVariance (fun k ↦ X k i) := by
  rw [unbiasedCovMatrix_def, Matrix.trace_smul, smul_eq_mul,
    trace_sampleCovMatrix_eq_sum_sampleVariance]

end CovarianceMatrices

/-! ### Spectral Trace Identity, Explained Variance Ratios, and Scaling Invariance -/

section ExplainedVariance

/-- Trace of any matrix admitting a sorted orthogonal eigendecomposition `S = U * diag(lam) * Uᵀ`
equals the sum of its eigenvalues $\sum_i \lambda_i$. -/
theorem trace_eq_sum_eigenvalues_of_isSortedEigenDecomp {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Preorder ι]
    {S U : Matrix ι ι ℝ} {lam : ι → ℝ} (heig : Matrix.IsSortedEigenDecomp S lam U) :
    S.trace = ∑ i, lam i := by
  rcases heig with ⟨hU, _, hdecomp⟩
  have hUtU : Uᵀ * U = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hU
  calc S.trace
    _ = (U * Matrix.diagonal lam * Uᵀ).trace := by rw [hdecomp]
    _ = (Uᵀ * (U * Matrix.diagonal lam)).trace := Matrix.trace_mul_comm _ Uᵀ
    _ = ((Uᵀ * U) * Matrix.diagonal lam).trace := by rw [Matrix.mul_assoc]
    _ = ∑ i, lam i := by rw [hUtU, one_mul, Matrix.trace_diagonal]

/-- Every eigenvalue in a sorted eigendecomposition of a positive-semidefinite matrix is
nonnegative. -/
theorem eigenvalues_nonneg_of_isSortedEigenDecomp {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Preorder ι]
    {S U : Matrix ι ι ℝ} {lam : ι → ℝ}
    (hS : S.PosSemidef) (heig : Matrix.IsSortedEigenDecomp S lam U) (i : ι) :
    0 ≤ lam i := by
  rcases heig with ⟨hU, _, hdecomp⟩
  have hUtU : Uᵀ * U = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hU
  have hdiag : Uᵀ * S * U = Matrix.diagonal lam := by
    rw [hdecomp]
    simp only [Matrix.mul_assoc]
    rw [hUtU, mul_one, ← Matrix.mul_assoc, hUtU, one_mul]
  have hpsd : (Matrix.diagonal lam).PosSemidef := by
    rw [← hdiag]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.mul_mul_conjTranspose_same Uᵀ
  simpa using hpsd.diag_nonneg (i := i)

/-- Proportion of total variance explained by the `i`-th principal component:
$\lambda_i / \sum_j \lambda_j$. -/
@[expose] noncomputable def pcaExplainedVarianceRatio {ι : Type*} [Fintype ι] (lam : ι → ℝ)
    (i : ι) : ℝ :=
  lam i / ∑ j, lam j

lemma pcaExplainedVarianceRatio_def {ι : Type*} [Fintype ι] (lam : ι → ℝ) :
    pcaExplainedVarianceRatio lam = fun i ↦ lam i / ∑ j, lam j := rfl

@[simp, grind =]
lemma pcaExplainedVarianceRatio_apply {ι : Type*} [Fintype ι] (lam : ι → ℝ) (i : ι) :
    pcaExplainedVarianceRatio lam i = lam i / ∑ j, lam j := rfl

/-- Cumulative proportion of variance explained by the top `k` principal components:
$(\sum_{i < k} \lambda_i) / \sum_j \lambda_j$. -/
@[expose] noncomputable def pcaCumulativeVarianceRatio {d : ℕ} (lam : Fin d → ℝ) (k : ℕ) : ℝ :=
  (∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 < k), lam i) / ∑ j, lam j

lemma pcaCumulativeVarianceRatio_def {d : ℕ} (lam : Fin d → ℝ) :
    pcaCumulativeVarianceRatio lam = fun k ↦
      (∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 < k), lam i) / ∑ j, lam j := rfl

@[simp, grind =]
lemma pcaCumulativeVarianceRatio_apply {d : ℕ} (lam : Fin d → ℝ) (k : ℕ) :
    pcaCumulativeVarianceRatio lam k =
      (∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 < k), lam i) / ∑ j, lam j := rfl

/-- Positive scaling invariance of `pcaExplainedVarianceRatio`: multiplying all eigenvalues by
`c > 0` leaves explained variance ratios unchanged. -/
theorem pcaExplainedVarianceRatio_smul {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 < c)
    (lam : ι → ℝ) (i : ι) :
    pcaExplainedVarianceRatio (fun j ↦ c * lam j) i = pcaExplainedVarianceRatio lam i := by
  rw [pcaExplainedVarianceRatio_apply, pcaExplainedVarianceRatio_apply, ← Finset.mul_sum,
    mul_div_mul_left _ _ hc.ne']

/-- Positive scaling invariance of `pcaCumulativeVarianceRatio`. -/
theorem pcaCumulativeVarianceRatio_smul {d : ℕ} {c : ℝ} (hc : 0 < c)
    (lam : Fin d → ℝ) (k : ℕ) :
    pcaCumulativeVarianceRatio (fun j ↦ c * lam j) k = pcaCumulativeVarianceRatio lam k := by
  rw [pcaCumulativeVarianceRatio_apply, pcaCumulativeVarianceRatio_apply,
    ← Finset.mul_sum, ← Finset.mul_sum, mul_div_mul_left _ _ hc.ne']

/-- Explained variance ratios sum to `1` whenever the total eigenvalue sum is nonzero. -/
theorem sum_pcaExplainedVarianceRatio_eq_one {ι : Type*} [Fintype ι]
    {lam : ι → ℝ} (hsum : ∑ j, lam j ≠ 0) :
    ∑ i : ι, pcaExplainedVarianceRatio lam i = 1 := by
  simp_rw [pcaExplainedVarianceRatio_apply, ← Finset.sum_div, div_self hsum]

/-- When `1 < Fintype.card κ`, any sorted eigendecomposition `(lam, U)` of `sampleCovMatrix X`
induces a sorted eigendecomposition of `unbiasedCovMatrix X` with the same orthogonal eigenbasis `U`
and Bessel-rescaled eigenvalues, leaving explained variance ratios identical. -/
theorem isSortedEigenDecomp_unbiasedCovMatrix_of_sampleCovMatrix {κ ι : Type*}
    [Fintype κ] [Fintype ι] [DecidableEq ι] [Preorder ι]
    (hκ : 1 < Fintype.card κ) {X : κ → ι → ℝ} {lam : ι → ℝ} {U : Matrix ι ι ℝ}
    (heig : Matrix.IsSortedEigenDecomp (sampleCovMatrix X) lam U) :
    let c : ℝ := (Fintype.card κ : ℝ) / ((Fintype.card κ : ℝ) - 1)
    Matrix.IsSortedEigenDecomp (unbiasedCovMatrix X) (fun i ↦ c * lam i) U ∧
      ∀ i : ι, pcaExplainedVarianceRatio (fun j ↦ c * lam j) i =
        pcaExplainedVarianceRatio lam i := by
  intro c
  have hc_pos : 0 < c := div_pos (Nat.cast_pos.mpr (by omega))
    (sub_pos.mpr (by exact_mod_cast hκ : (1 : ℝ) < Fintype.card κ))
  refine ⟨⟨heig.1, fun i j hij ↦ mul_le_mul_of_nonneg_left (heig.2.1 hij) hc_pos.le, ?_⟩,
    fun i ↦ pcaExplainedVarianceRatio_smul hc_pos lam i⟩
  rw [unbiasedCovMatrix_def, heig.2.2]
  change _ • (U * Matrix.diagonal lam * Uᵀ) = U * Matrix.diagonal (c • lam) * Uᵀ
  rw [Matrix.diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]

/-- Ky Fan subspace variance capture optimality: for any sorted eigendecomposition
`Matrix.IsSortedEigenDecomp S lam U` with positive trace `0 < S.trace`, any orthogonal rotation
`Q₁ ∈ orthogonalGroup (Fin d) ℝ`, and any `k ≤ d`, the captured variance fraction in the first `k`
coordinates is at most `pcaCumulativeVarianceRatio lam k`. -/
theorem pcaCumulativeVarianceRatio_kyFan_le {d : ℕ}
    {S U Q₁ : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (heig : Matrix.IsSortedEigenDecomp S lam U) (htr : 0 < S.trace)
    (hQ₁ : Q₁ ∈ Matrix.orthogonalGroup (Fin d) ℝ) {k : ℕ} (hk : k ≤ d) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 < k), Matrix.pcaCompVec S Q₁ i) / S.trace ≤
      pcaCumulativeVarianceRatio lam k := by
  rw [pcaCumulativeVarianceRatio_apply, ← trace_eq_sum_eigenvalues_of_isSortedEigenDecomp heig]
  exact div_le_div_of_nonneg_right (heig.pcaCompVec_prefix_sum_le hQ₁ hk) htr.le

end ExplainedVariance

/-! ### Group-Equivariant Covariance and Correlation Symmetries -/

section EquivariantSymmetry

/-- Reindexing observations along an equivalence `e : κ' ≃ κ` preserves `sampleCovMatrix`. -/
theorem sampleCovMatrix_comp_equiv_obs {κ κ' ι : Type*} [Fintype κ] [Fintype κ']
    (e : κ' ≃ κ) (X : κ → ι → ℝ) :
    sampleCovMatrix (fun k' ↦ X (e k')) = sampleCovMatrix X := by
  ext i j; exact sampleCovariance_comp_equiv e (fun k ↦ X k i) (fun k ↦ X k j)

/-- Reindexing observations along an equivalence `e : κ' ≃ κ` preserves `unbiasedCovMatrix`. -/
theorem unbiasedCovMatrix_comp_equiv_obs {κ κ' ι : Type*} [Fintype κ] [Fintype κ']
    (e : κ' ≃ κ) (X : κ → ι → ℝ) :
    unbiasedCovMatrix (fun k' ↦ X (e k')) = unbiasedCovMatrix X := by
  rw [unbiasedCovMatrix_def, unbiasedCovMatrix_def, Fintype.card_congr e,
    sampleCovMatrix_comp_equiv_obs]

private lemma col_comp_equiv_of_equivariant {κ ι : Type*} (X : κ → ι → ℝ)
    (τ : κ ≃ κ) (π : ι ≃ ι) (hX : ∀ k l, X (τ k) (π l) = X k l) (a : ι) :
    (fun k ↦ X k (π a)) = (fun k ↦ X k a) ∘ τ.symm :=
  funext fun k ↦ by
    change X k (π a) = X (τ.symm k) a
    conv_lhs => rw [← τ.apply_symm_apply k]
    exact hX _ a

private lemma empiricalCorrelation_perm_of_equivariant {κ ι : Type*} [Fintype κ]
    (X : κ → ι → ℝ) (τ : κ ≃ κ) (π : ι ≃ ι) (hX : ∀ k l, X (τ k) (π l) = X k l) (a b : ι) :
    empiricalCorrelation (fun k ↦ X k (π a)) (fun k ↦ X k (π b)) =
      empiricalCorrelation (fun k ↦ X k a) (fun k ↦ X k b) := by
  rw [col_comp_equiv_of_equivariant X τ π hX a, col_comp_equiv_of_equivariant X τ π hX b,
    empiricalCorrelation_comp_equiv]

/-- Equivariance under a joint observation/feature symmetry `(τ, π)` preserves the multiset of
pairwise empirical correlations incident to each feature. -/
theorem empiricalCorrelation_multiset_eq_of_equivariant {κ ι : Type*}
    [Fintype κ] [Fintype ι] (X : κ → ι → ℝ) (τ : κ ≃ κ) (π : ι ≃ ι)
    (hX : ∀ k l, X (τ k) (π l) = X k l) (i : ι) :
    (Finset.univ.val.map fun l ↦
      empiricalCorrelation (fun k ↦ X k (π i)) (fun k ↦ X k l)) =
    (Finset.univ.val.map fun l ↦
      empiricalCorrelation (fun k ↦ X k i) (fun k ↦ X k l)) := by
  have huniv : Finset.univ.val.map π = (Finset.univ : Finset ι).val :=
    congrArg Finset.val (Finset.map_univ_equiv π)
  conv_lhs => rw [← huniv, Multiset.map_map]
  exact Multiset.map_congr rfl fun l _ ↦ empiricalCorrelation_perm_of_equivariant X τ π hX i l

/-- Joint observation/feature equivariance `∀ k l, X (τ k) (π l) = X k l` implies commutation
`π.permMatrix ℝ * sampleCovMatrix X = sampleCovMatrix X * π.permMatrix ℝ`. -/
theorem sampleCovMatrix_comm_permMatrix_of_equivariant {κ ι : Type*}
    [Fintype κ] [Fintype ι] [DecidableEq ι]
    (X : κ → ι → ℝ) (τ : κ ≃ κ) (π : Equiv.Perm ι)
    (hX : ∀ k l, X (τ k) (π l) = X k l) :
    π.permMatrix ℝ * sampleCovMatrix X = sampleCovMatrix X * π.permMatrix ℝ := by
  ext i j
  have hi := col_comp_equiv_of_equivariant X τ π hX i
  have hj : (fun k ↦ X k j) = (fun k ↦ X k (π.symm j)) ∘ τ.symm := by
    have := col_comp_equiv_of_equivariant X τ π hX (π.symm j)
    simpa [Equiv.apply_symm_apply] using this
  have hperm : ∀ x y : ι, π.permMatrix ℝ x y = if y = π x then 1 else 0 := fun x y ↦ by
    have h1 : (π.permMatrix ℝ *ᵥ Pi.single (M := fun _ : ι ↦ ℝ) y 1) x =
        Pi.single (M := fun _ : ι ↦ ℝ) y 1 (π x) :=
      congrFun (Matrix.permMatrix_mulVec (σ := π) (v := Pi.single (M := fun _ : ι ↦ ℝ) y 1)) x
    have h2 : (π.permMatrix ℝ *ᵥ Pi.single (M := fun _ : ι ↦ ℝ) y 1) x =
        π.permMatrix ℝ x y := by
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single y (fun r _ hr ↦ by simp [hr])
        (fun h ↦ absurd (Finset.mem_univ y) h)]
      simp
    rw [← h2, h1, Pi.single_apply]
    by_cases h : y = π x
    · subst h; simp
    · simp [h, Ne.symm h]
  have hL : (π.permMatrix ℝ * sampleCovMatrix X) i j = sampleCovMatrix X (π i) j := by
    simp only [Matrix.mul_apply, hperm, boole_mul]
    rw [Finset.sum_eq_single (π i) (fun r _ hr ↦ by simp [hr])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  have hR : (sampleCovMatrix X * π.permMatrix ℝ) i j = sampleCovMatrix X i (π.symm j) := by
    simp only [Matrix.mul_apply, hperm, mul_boole]
    rw [Finset.sum_eq_single (π.symm j)
      (fun r _ hr ↦ ite_eq_right fun h ↦
        hr (π.injective (h.symm.trans (π.apply_symm_apply j).symm)))
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  rw [hL, hR, sampleCovMatrix_apply, sampleCovMatrix_apply, hi, hj, sampleCovariance_comp_equiv]

/-- Joint observation/feature equivariance implies commutation with `unbiasedCovMatrix X`. -/
theorem unbiasedCovMatrix_comm_permMatrix_of_equivariant {κ ι : Type*}
    [Fintype κ] [Fintype ι] [DecidableEq ι]
    (X : κ → ι → ℝ) (τ : κ ≃ κ) (π : Equiv.Perm ι)
    (hX : ∀ k l, X (τ k) (π l) = X k l) :
    π.permMatrix ℝ * unbiasedCovMatrix X = unbiasedCovMatrix X * π.permMatrix ℝ := by
  rw [unbiasedCovMatrix_def, Matrix.mul_smul, Matrix.smul_mul,
    sampleCovMatrix_comm_permMatrix_of_equivariant X τ π hX]

end EquivariantSymmetry

/-! ### Orthogonal Conjugation Preservation and Equivariant Spectral Degeneracy -/

section SpectralDegeneracy

/-- Orthogonal conjugation preservation: if `Matrix.IsSortedEigenDecomp S lam U` and
`P ∈ Matrix.orthogonalGroup ι ℝ` commutes with `S` (`P * S = S * P`), then `P * U` is also a
sorted orthogonal eigenmatrix of `S` with the same eigenvalues `lam`. -/
theorem isSortedEigenDecomp_mul_left_of_commute {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Preorder ι]
    {S P U : Matrix ι ι ℝ} {lam : ι → ℝ}
    (heig : Matrix.IsSortedEigenDecomp S lam U)
    (hP : P ∈ Matrix.orthogonalGroup ι ℝ) (hcomm : P * S = S * P) :
    Matrix.IsSortedEigenDecomp S lam (P * U) := by
  refine ⟨Submonoid.mul_mem _ hP heig.1, heig.2.1, ?_⟩
  have hPPt : P * Pᵀ = 1 := by rwa [Matrix.mem_orthogonalGroup_iff] at hP
  calc S = S * (P * Pᵀ) := by rw [hPPt, mul_one]
    _ = (P * S) * Pᵀ := by rw [← Matrix.mul_assoc, hcomm]
    _ = (P * U) * Matrix.diagonal lam * (P * U)ᵀ := by
      rw [heig.2.2]; simp [Matrix.transpose_mul, Matrix.mul_assoc]

/-- The zero-sum contrast subspace $\{v : \iota \to \mathbb{R} \mid \sum_{i \in \iota} v_i = 0\}$.
-/
@[expose] def zeroSumSubspace (ι : Type*) [Fintype ι] : Submodule ℝ (ι → ℝ) where
  carrier := {v : ι → ℝ | ∑ i : ι, v i = 0}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change ∑ i : ι, (a + b) i = 0
    simp only [Pi.add_apply, Finset.sum_add_distrib]; rw [ha, hb, add_zero]
  smul_mem' c v hv := by
    change ∑ i : ι, (c • v) i = 0
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; rw [hv, mul_zero]

lemma zeroSumSubspace_def (ι : Type*) [Fintype ι] :
    (zeroSumSubspace ι : Set (ι → ℝ)) = {v : ι → ℝ | ∑ i : ι, v i = 0} := rfl

@[simp, grind =]
lemma mem_zeroSumSubspace_iff {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    v ∈ zeroSumSubspace ι ↔ ∑ i : ι, v i = 0 := Iff.rfl

private lemma exists_eigenvalue_on_invariant_submodule {ι : Type*} [Fintype ι]
    {S : Matrix ι ι ℝ} (hS : S.IsSymm)
    {V : Submodule ℝ (ι → ℝ)} (hVne : V ≠ ⊥) (hVS : ∀ v ∈ V, S *ᵥ v ∈ V) :
    ∃ c : ℝ, ∃ v ∈ V, v ≠ 0 ∧ S *ᵥ v = c • v := by
  classical
  let e : EuclideanSpace ℝ ι ≃ₗ[ℝ] (ι → ℝ) := WithLp.linearEquiv 2 ℝ (ι → ℝ)
  let V_E : Submodule ℝ (EuclideanSpace ℝ ι) := V.comap e.toLinearMap
  have hV_E_ne : V_E ≠ ⊥ := by
    intro hbot; apply hVne; rw [Submodule.eq_bot_iff]; intro v hv
    have hev : e.symm v ∈ V_E := by simpa [V_E, e] using hv
    rw [hbot, Submodule.mem_bot] at hev; simpa [e] using congrArg e hev
  let T_E : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι := S.toEuclideanLin
  have hT_E_symm : T_E.IsSymmetric := fun x y ↦ by
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial, hS.eq]
  have hmul : ∀ x : EuclideanSpace ℝ ι, e (T_E x) = S *ᵥ e x := fun x ↦ by
    ext i; simp [T_E, e]
  have hV_E_inv : ∀ x ∈ V_E, T_E x ∈ V_E := fun x hx ↦ by
    change e (T_E x) ∈ V; rw [hmul]; exact hVS (e x) hx
  let T_V : V_E →ₗ[ℝ] V_E := T_E.restrict hV_E_inv
  have hT_V_symm : T_V.IsSymmetric := hT_E_symm.restrict_invariant hV_E_inv
  have : Nontrivial V_E := Submodule.nontrivial_iff_ne_bot.mpr hV_E_ne
  let idx : Fin (Module.finrank ℝ V_E) := ⟨0, Module.finrank_pos⟩
  let x₀ : V_E := hT_V_symm.eigenvectorBasis rfl idx
  refine ⟨hT_V_symm.eigenvalues rfl idx, e x₀.1, x₀.2,
    fun hzero ↦ (hT_V_symm.eigenvectorBasis rfl).orthonormal.ne_zero idx
      (by ext i; exact congrFun hzero i), ?_⟩
  have h1 : e (T_E x₀.1) = e ((hT_V_symm.eigenvalues rfl idx) • x₀.1) :=
    congrArg (fun y : V_E ↦ e y.1) (hT_V_symm.apply_eigenvectorBasis rfl idx)
  rw [hmul, map_smul] at h1
  exact h1

/-- **Schur-type spectral degeneracy on irreducible symmetric-equivariant subspaces**: if `S` is a
real symmetric matrix commuting with a subgroup `G ≤ Equiv.Perm ι`, and `V : Submodule ℝ (ι → ℝ)`
is a nonzero `S`-invariant, `G`-invariant subspace on which `G` acts irreducibly, then `S` acts on
`V` as scalar multiplication `c • id` for some `c : ℝ`. -/
theorem spectral_degeneracy_of_irreducible_invariant {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.IsSymm)
    (G : Subgroup (Equiv.Perm ι))
    (hcomm : ∀ π ∈ G, π.permMatrix ℝ * S = S * π.permMatrix ℝ)
    {V : Submodule ℝ (ι → ℝ)} (hVne : V ≠ ⊥)
    (hVS : ∀ v ∈ V, S *ᵥ v ∈ V)
    (hVG : ∀ π ∈ G, ∀ v ∈ V, π.permMatrix ℝ *ᵥ v ∈ V)
    (hVirr : ∀ W ≤ V, (∀ π ∈ G, ∀ w ∈ W, π.permMatrix ℝ *ᵥ w ∈ W) → W = ⊥ ∨ W = V) :
    ∃ c : ℝ, ∀ v ∈ V, S *ᵥ v = c • v := by
  obtain ⟨c, v₀, hv₀V, hv₀ne, hv₀eig⟩ :=
    exists_eigenvalue_on_invariant_submodule hS hVne hVS
  let E : Submodule ℝ (ι → ℝ) := V ⊓ Module.End.eigenspace S.mulVecLin c
  have hEG : ∀ π ∈ G, ∀ w ∈ E, π.permMatrix ℝ *ᵥ w ∈ E := by
    intro π hπ w hw
    refine ⟨hVG π hπ w hw.1, ?_⟩
    rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff]
    change S *ᵥ (π.permMatrix ℝ *ᵥ w) = c • (π.permMatrix ℝ *ᵥ w)
    have hw_eig : S *ᵥ w = c • w := Module.End.mem_eigenspace_iff.mp hw.2
    rw [Matrix.mulVec_mulVec, ← hcomm π hπ, ← Matrix.mulVec_mulVec, hw_eig, Matrix.mulVec_smul]
  have hEne : E ≠ ⊥ := fun hbot ↦ hv₀ne <| by
    have hv₀E : v₀ ∈ E := ⟨hv₀V, Module.End.mem_eigenspace_iff.mpr hv₀eig⟩
    rwa [hbot, Submodule.mem_bot] at hv₀E
  rcases hVirr E inf_le_left hEG with hbot | htop
  · exact absurd hbot hEne
  · exact ⟨c, fun v hv ↦ Module.End.mem_eigenspace_iff.mp (htop ▸ hv).2⟩

private lemma zeroSumSubspace_perm_invariant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (π : Equiv.Perm ι) {v : ι → ℝ} (hv : v ∈ zeroSumSubspace ι) :
    π.permMatrix ℝ *ᵥ v ∈ zeroSumSubspace ι := by
  rw [mem_zeroSumSubspace_iff] at hv ⊢
  simp_rw [Matrix.permMatrix_mulVec]
  exact (Equiv.sum_comp π v).trans hv

private lemma zeroSumSubspace_invariant_of_commute_transitive {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.IsSymm)
    (G : Subgroup (Equiv.Perm ι))
    (hGtrans : ∀ i j : ι, ∃ π ∈ G, π i = j)
    (hcomm : ∀ π ∈ G, π.permMatrix ℝ * S = S * π.permMatrix ℝ)
    {v : ι → ℝ} (hv : v ∈ zeroSumSubspace ι) :
    S *ᵥ v ∈ zeroSumSubspace ι := by
  rw [mem_zeroSumSubspace_iff] at hv ⊢
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · simp
  · let ones : ι → ℝ := fun _ ↦ 1
    have hones_perm : ∀ π : Equiv.Perm ι, π.permMatrix ℝ *ᵥ ones = ones := fun π ↦ by
      ext i; simp [ones, Matrix.permMatrix_mulVec]
    have hSones_const : ∀ i : ι, (S *ᵥ ones) i = (S *ᵥ ones) i₀ := fun i ↦ by
      obtain ⟨π, hπG, hπi⟩ := hGtrans i₀ i
      have h1 : (π.permMatrix ℝ *ᵥ (S *ᵥ ones)) i₀ = (S *ᵥ ones) i₀ := by
        rw [Matrix.mulVec_mulVec, hcomm π hπG, ← Matrix.mulVec_mulVec, hones_perm π]
      rwa [Matrix.permMatrix_mulVec, Function.comp_apply, hπi] at h1
    calc ∑ i : ι, (S *ᵥ v) i
      _ = dotProduct ones (S *ᵥ v) := by simp [dotProduct, ones]
      _ = dotProduct (S *ᵥ ones) v := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS.eq]
      _ = ∑ i : ι, (S *ᵥ ones) i₀ * v i :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hSones_const i]
      _ = 0 := by rw [← Finset.mul_sum, hv, mul_zero]

/-- **Spectral degeneracy on the zero-sum contrast subspace**: if `S` is a real symmetric matrix
commuting with a subgroup `G ≤ Equiv.Perm ι` that acts transitively on `ι` and irreducibly on
`zeroSumSubspace ι`, then `S` acts as a single scalar multiple `c • id` on `zeroSumSubspace ι`
(so for `Fintype.card ι ≥ 3`, the eigenvalue `c` has multiplicity at least `Fintype.card ι - 1`).
-/
theorem spectral_degeneracy_of_transitive_zeroSum_subspace {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.IsSymm)
    (G : Subgroup (Equiv.Perm ι))
    (hGtrans : ∀ i j : ι, ∃ π ∈ G, π i = j)
    (hcomm : ∀ π ∈ G, π.permMatrix ℝ * S = S * π.permMatrix ℝ)
    (hVirr : ∀ W ≤ zeroSumSubspace ι,
      (∀ π ∈ G, ∀ w ∈ W, π.permMatrix ℝ *ᵥ w ∈ W) → W = ⊥ ∨ W = zeroSumSubspace ι) :
    ∃ c : ℝ, ∀ v ∈ zeroSumSubspace ι, S *ᵥ v = c • v := by
  rcases subsingleton_or_nontrivial ι with hsub | hnontriv
  · refine ⟨0, fun v hv ↦ ?_⟩
    have hv0 : v = 0 := by
      rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
      · exact Subsingleton.elim _ _
      · ext i; rw [Subsingleton.elim i i₀]
        exact (Finset.sum_eq_single i₀ (fun j _ hj ↦ absurd (Subsingleton.elim j i₀) hj)
          (fun h ↦ absurd (Finset.mem_univ i₀) h)).symm.trans ((mem_zeroSumSubspace_iff v).mp hv)
    simp [hv0]
  · have hVne : zeroSumSubspace ι ≠ ⊥ := by
      obtain ⟨i, j, hij⟩ := exists_pair_ne ι
      intro hbot
      have hmem : Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ) ∈ zeroSumSubspace ι := by
        rw [mem_zeroSumSubspace_iff]; simp [Finset.sum_sub_distrib]
      rw [hbot, Submodule.mem_bot] at hmem
      have hi := congrFun hmem i; simp [hij.symm] at hi
    exact spectral_degeneracy_of_irreducible_invariant hS G hcomm hVne
      (fun v hv ↦ zeroSumSubspace_invariant_of_commute_transitive hS G hGtrans hcomm hv)
      (fun π _ v hv ↦ zeroSumSubspace_perm_invariant π hv) hVirr

/-- Irreducibility of `zeroSumSubspace ι` under the full symmetric group `Equiv.Perm ι`. -/
theorem irreducible_zeroSumSubspace_perm (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ∀ W ≤ zeroSumSubspace ι,
      (∀ π : Equiv.Perm ι, ∀ w ∈ W, π.permMatrix ℝ *ᵥ w ∈ W) →
      W = ⊥ ∨ W = zeroSumSubspace ι := by
  intro W hWV hWG
  by_cases hWbot : W = ⊥
  · exact Or.inl hWbot
  right; apply le_antisymm hWV
  -- Step 1: Extract a nonzero `v ∈ W` with two distinct coordinates `v i ≠ v j`.
  obtain ⟨v, hvW, hvne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWbot
  have hv_sum : ∑ i : ι, v i = 0 := (mem_zeroSumSubspace_iff v).mp (hWV hvW)
  have hex_ne : ∃ i j : ι, v i ≠ v j := by
    by_contra hconst; push Not at hconst; apply hvne; ext i
    have hsum_eq : (Fintype.card ι : ℝ) * v i = 0 := by
      calc (Fintype.card ι : ℝ) * v i
        _ = ∑ _j : ι, v i := by simp
        _ = ∑ j : ι, v j := Finset.sum_congr rfl fun j _ ↦ hconst i j
        _ = 0 := hv_sum
    exact (mul_eq_zero.mp hsum_eq).resolve_left
      (Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨i⟩).ne')
  obtain ⟨i, j, hvij⟩ := hex_ne
  have hij : i ≠ j := fun h ↦ hvij (congrArg v h)
  -- Step 2: Generate all elementary contrasts `e_a - e_b ∈ W` via `(i j)` and transitivity.
  have hdiff_mem : ∀ a b : ι, Pi.single a (1 : ℝ) - Pi.single b (1 : ℝ) ∈ W := by
    intro a b
    by_cases hab : a = b
    · subst hab; simp
    · obtain ⟨π, hπa, hπb⟩ : ∃ π : Equiv.Perm ι, π a = i ∧ π b = j := by
        by_cases hai : a = i
        · subst hai
          exact ⟨Equiv.swap b j, Equiv.swap_apply_of_ne_of_ne hab hij, Equiv.swap_apply_left b j⟩
        · let π₁ := Equiv.swap a i
          have hπ₁b : π₁ b ≠ i :=
            fun h ↦ hab (π₁.injective ((Equiv.swap_apply_left a i).trans h.symm))
          refine ⟨π₁.trans (Equiv.swap (π₁ b) j), ?_, ?_⟩
          · simp only [Equiv.trans_apply, π₁, Equiv.swap_apply_left]
            exact Equiv.swap_apply_of_ne_of_ne hπ₁b.symm hij
          · simp only [Equiv.trans_apply, Equiv.swap_apply_left]
      let w0 : ι → ℝ := (v i - v j)⁻¹ • (v - (Equiv.swap i j).permMatrix ℝ *ᵥ v)
      have hw0_eq : w0 = Pi.single i 1 - Pi.single j 1 := by
        ext k
        simp only [w0, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Matrix.permMatrix_mulVec,
          Function.comp_apply]
        by_cases hki : k = i
        · subst hki; simp [hij, Equiv.swap_apply_left, inv_mul_cancel₀ (sub_ne_zero.mpr hvij)]
        · by_cases hkj : k = j
          · subst hkj
            simp only [Equiv.swap_apply_right, Pi.single_eq_same, Pi.single_eq_of_ne hij.symm,
              zero_sub]
            rw [show v k - v i = -(v i - v k) by ring, mul_neg,
              inv_mul_cancel₀ (sub_ne_zero.mpr hvij)]
          · simp [hki, hkj, Equiv.swap_apply_of_ne_of_ne hki hkj]
      have hpi_eq : π.permMatrix ℝ *ᵥ w0 = Pi.single a 1 - Pi.single b 1 := by
        rw [hw0_eq]; ext k
        simp only [Matrix.permMatrix_mulVec, Function.comp_apply, Pi.sub_apply]
        rw [← hπa, ← hπb]; simp only [Pi.single_apply, π.injective.eq_iff]
      exact hpi_eq ▸ hWG π w0 (W.smul_mem _ (W.sub_mem hvW (hWG (Equiv.swap i j) v hvW)))
  -- Step 3: Expand any `u ∈ zeroSumSubspace ι` in the spanning contrasts `e_a - e_i`.
  intro u hu
  have hu_sum : ∑ a : ι, u a = 0 := (mem_zeroSumSubspace_iff u).mp hu
  have hu_eq : u = ∑ a : ι, u a • (Pi.single a (1 : ℝ) - Pi.single i (1 : ℝ)) := by
    ext k
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_mul, hu_sum, zero_mul, sub_zero]
    rw [Finset.sum_eq_single k (fun a _ hak ↦ by simp [Pi.single_eq_of_ne (Ne.symm hak)])
      (fun hk ↦ False.elim (hk (Finset.mem_univ k)))]; simp
  exact hu_eq ▸ Submodule.sum_mem W fun a _ ↦ W.smul_mem (u a) (hdiff_mem a i)

/-- If `S : Matrix (Fin d) (Fin d) ℝ` acts as scalar `c • id` on `zeroSumSubspace (Fin d)`, then
at least `d - 1` eigenvalues in any sorted eigendecomposition `IsSortedEigenDecomp S lam U` equal
`c`. -/
theorem eigenvalue_multiplicity_of_zeroSum_scalar {d : ℕ}
    {S U : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (heig : Matrix.IsSortedEigenDecomp S lam U)
    {c : ℝ} (hc : ∀ v ∈ zeroSumSubspace (Fin d), S *ᵥ v = c • v) :
    d - 1 ≤ (Finset.univ.filter fun k : Fin d ↦ lam k = c).card := by
  rcases Nat.lt_trichotomy d 1 with hd0 | rfl | hd2
  · obtain rfl : d = 0 := by omega
    simp
  · simp
  · -- Step 1: Extract column eigenvectors and orthonormality from `Uᵀ * U = 1`.
    have hUtU : Uᵀ * U = 1 := by have h := heig.1; rwa [Matrix.mem_orthogonalGroup_iff'] at h
    have hcol_eig : ∀ k : Fin d, S *ᵥ (fun i ↦ U i k) = lam k • (fun i ↦ U i k) := fun k ↦ by
      ext i
      have h1 : (S * U) i k = (U * Matrix.diagonal lam) i k := by
        rw [heig.2.2, Matrix.mul_assoc, hUtU, mul_one]
      simp only [Matrix.mulVec, Matrix.mul_apply, dotProduct, Pi.smul_apply, smul_eq_mul] at h1 ⊢
      rw [h1, Finset.sum_eq_single k (fun j _ hj ↦ by simp [hj])
        (fun hk ↦ absurd (Finset.mem_univ k) hk), Matrix.diagonal_apply_eq, mul_comm]
    have hcol_norm : ∀ k : Fin d, dotProduct (fun i ↦ U i k) (fun i ↦ U i k) = 1 := fun k ↦ by
      simpa [dotProduct, Matrix.mul_apply, Matrix.transpose_apply] using
        congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M k k) hUtU
    have hcol_orth : ∀ k₁ k₂ : Fin d, k₁ ≠ k₂ →
        dotProduct (fun i ↦ U i k₁) (fun i ↦ U i k₂) = 0 := fun k₁ k₂ hk ↦ by
      simpa [dotProduct, Matrix.mul_apply, Matrix.transpose_apply, hk] using
        congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M k₁ k₂) hUtU
    -- Step 2: Show at most one eigenbasis column can have eigenvalue different from `c`.
    have hatmost1 : (Finset.univ.filter fun k : Fin d ↦ lam k ≠ c).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro k₁ hk₁ k₂ hk₂
      by_contra hk12
      have hne1 : lam k₁ ≠ c := (Finset.mem_filter.mp hk₁).2
      have hne2 : lam k₂ ≠ c := (Finset.mem_filter.mp hk₂).2
      let s1 : ℝ := ∑ i : Fin d, U i k₁
      let s2 : ℝ := ∑ i : Fin d, U i k₂
      let v : Fin d → ℝ := s2 • (fun i ↦ U i k₁) - s1 • (fun i ↦ U i k₂)
      have hv_mem : v ∈ zeroSumSubspace (Fin d) := by
        rw [mem_zeroSumSubspace_iff]
        simp only [v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
          ← Finset.mul_sum]; ring
      have hv_eig : S *ᵥ v =
          (s2 * lam k₁) • (fun i ↦ U i k₁) - (s1 * lam k₂) • (fun i ↦ U i k₂) := by
        simp only [v, Matrix.mulVec_sub, Matrix.mulVec_smul, hcol_eig, smul_smul]
      have hcomb : (s2 * (lam k₁ - c)) • (fun i ↦ U i k₁) -
          (s1 * (lam k₂ - c)) • (fun i ↦ U i k₂) = 0 := by
        ext i; have hi1 := congrFun (hc v hv_mem) i; have hi2 := congrFun hv_eig i
        dsimp only [v, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi1 hi2 ⊢
        linarith
      have hdot_zero : ∀ k : Fin d, dotProduct (fun i ↦ U i k)
          ((s2 * (lam k₁ - c)) • (fun i ↦ U i k₁) -
            (s1 * (lam k₂ - c)) • (fun i ↦ U i k₂)) = 0 :=
        fun k ↦ by rw [hcomb, dotProduct_zero]
      have hdot1 := hdot_zero k₁
      simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul, hcol_norm k₁,
        hcol_orth k₁ k₂ hk12, mul_one, mul_zero, sub_zero] at hdot1
      have hdot2 := hdot_zero k₂
      simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul, hcol_norm k₂,
        hcol_orth k₂ k₁ (Ne.symm hk12), mul_one, mul_zero, zero_sub, neg_eq_zero] at hdot2
      have hs1 : s1 = 0 := (mul_eq_zero.mp hdot2).resolve_right (sub_ne_zero.mpr hne2)
      have hdot_u1 : dotProduct (fun i ↦ U i k₁) (S *ᵥ (fun i ↦ U i k₁)) = lam k₁ := by
        rw [hcol_eig k₁, dotProduct_smul, hcol_norm k₁, smul_eq_mul, mul_one]
      have hdot_u1' : dotProduct (fun i ↦ U i k₁) (S *ᵥ (fun i ↦ U i k₁)) = c := by
        rw [hc _ ((mem_zeroSumSubspace_iff _).mpr hs1), dotProduct_smul, hcol_norm k₁,
          smul_eq_mul, mul_one]
      exact hne1 (hdot_u1.symm.trans hdot_u1')
    -- Step 3: Partition `Fin d` into `lam k = c` and `lam k ≠ c`.
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin d))) (p := fun k : Fin d ↦ lam k = c)
    simp only [ne_eq] at hatmost1
    rw [Finset.card_univ, Fintype.card_fin] at hpart
    omega

/-- Any symmetric matrix `S : Matrix (Fin d) (Fin d) ℝ` with `3 ≤ d` commuting with all
permutation matrices has a degenerate eigenvalue on `zeroSumSubspace (Fin d)`, so its sorted
eigenvalues cannot be strictly decreasing (`¬ StrictAnti lam`). -/
theorem not_strictAnti_eigenvalues_of_commute_perm {d : ℕ} (hd : 3 ≤ d)
    {S U : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (hS : S.IsSymm) (heig : Matrix.IsSortedEigenDecomp S lam U)
    (hcomm : ∀ π : Equiv.Perm (Fin d), π.permMatrix ℝ * S = S * π.permMatrix ℝ) :
    ¬ StrictAnti lam := by
  intro hstrict
  obtain ⟨c, hc⟩ := spectral_degeneracy_of_transitive_zeroSum_subspace hS ⊤
    (fun i j ↦ ⟨Equiv.swap i j, Subgroup.mem_top _, Equiv.swap_apply_left i j⟩)
    (fun π _ ↦ hcomm π)
    (fun W hWV hWG ↦
      irreducible_zeroSumSubspace_perm (Fin d) W hWV fun π ↦ hWG π (Subgroup.mem_top _))
  have hmult := eigenvalue_multiplicity_of_zeroSum_scalar heig hc
  have hcard1 : (Finset.univ.filter fun k : Fin d ↦ lam k = c).card ≤ 1 :=
    Finset.card_le_one.mpr fun k₁ hk₁ k₂ hk₂ ↦ hstrict.injective
      ((Finset.mem_filter.mp hk₁).2.trans (Finset.mem_filter.mp hk₂).2.symm)
  omega

end SpectralDegeneracy

/-! ### Concrete Witnesses on `Fin 3 × Fin 2` and `Fin 4 × Fin 3` -/

section PCAWitnesses

private lemma sc3 (x₀ x₁ x₂ y₀ y₁ y₂ : ℝ) :
    sampleCovariance (![x₀, x₁, x₂] : Fin 3 → ℝ) (![y₀, y₁, y₂] : Fin 3 → ℝ) =
      ((x₀ - (x₀ + x₁ + x₂) / 3) * (y₀ - (y₀ + y₁ + y₂) / 3) +
        (x₁ - (x₀ + x₁ + x₂) / 3) * (y₁ - (y₀ + y₁ + y₂) / 3) +
        (x₂ - (x₀ + x₁ + x₂) / 3) * (y₂ - (y₀ + y₁ + y₂) / 3)) / 3 := by
  rw [sampleCovariance_def, sampleMean_apply, sampleMean_apply, Fin.sum_univ_three,
    Fin.sum_univ_three, Fin.sum_univ_three, Fintype.card_fin]; norm_num

private lemma sc4 (x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ : ℝ) :
    sampleCovariance (![x₀, x₁, x₂, x₃] : Fin 4 → ℝ) (![y₀, y₁, y₂, y₃] : Fin 4 → ℝ) =
      ((x₀ - (x₀ + x₁ + x₂ + x₃) / 4) * (y₀ - (y₀ + y₁ + y₂ + y₃) / 4) +
        (x₁ - (x₀ + x₁ + x₂ + x₃) / 4) * (y₁ - (y₀ + y₁ + y₂ + y₃) / 4) +
        (x₂ - (x₀ + x₁ + x₂ + x₃) / 4) * (y₂ - (y₀ + y₁ + y₂ + y₃) / 4) +
        (x₃ - (x₀ + x₁ + x₂ + x₃) / 4) * (y₃ - (y₀ + y₁ + y₂ + y₃) / 4)) / 4 := by
  rw [sampleCovariance_def, sampleMean_apply, sampleMean_apply, Fin.sum_univ_four,
    Fin.sum_univ_four, Fin.sum_univ_four, Fintype.card_fin]; norm_num

/-- Concrete nontrivial `Fin 3 × Fin 2` PCA witness: for `X = ![ ![-2, -2], ![0, 2], ![2, 0] ]`,
`sampleCovMatrix X` has diagonal `8 / 3` and off-diagonal `4 / 3`, trace `16 / 3`, sorted
eigenvalues `(4, 4 / 3)`, explained variance ratios `(3 / 4, 1 / 4)` invariant under Bessel
rescaling to `unbiasedCovMatrix X` (trace `8`), and strict positive definiteness. -/
theorem pca_fin_three_by_two_witness :
    let X : Fin 3 → Fin 2 → ℝ := ![ ![-2, -2], ![0, 2], ![2, 0] ]
    let lam : Fin 2 → ℝ := ![4, 4 / 3]
    let U : Matrix (Fin 2) (Fin 2) ℝ :=
      (1 / Real.sqrt 2) • Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then (-1 : ℝ) else 1
    (sampleCovMatrix X).PosDef ∧
      (sampleCovMatrix X).trace = 16 / 3 ∧
      (unbiasedCovMatrix X).trace = 8 ∧
      Matrix.IsSortedEigenDecomp (sampleCovMatrix X) lam U ∧
      pcaExplainedVarianceRatio lam 0 = 3 / 4 ∧
      pcaExplainedVarianceRatio lam 1 = 1 / 4 ∧
      pcaCumulativeVarianceRatio lam 1 = 3 / 4 ∧
      pcaCumulativeVarianceRatio lam 2 = 1 := by
  intro X lam U
  set S := sampleCovMatrix X with hS_def
  have hcol0 : (fun k : Fin 3 ↦ X k 0) = ![-2, 0, 2] := by ext k; fin_cases k <;> rfl
  have hcol1 : (fun k : Fin 3 ↦ X k 1) = ![-2, 2, 0] := by ext k; fin_cases k <;> rfl
  have hS00 : S 0 0 = 8 / 3 := by rw [hS_def, sampleCovMatrix_apply, hcol0, sc3]; norm_num
  have hS11 : S 1 1 = 8 / 3 := by rw [hS_def, sampleCovMatrix_apply, hcol1, sc3]; norm_num
  have hS01 : S 0 1 = 4 / 3 := by rw [hS_def, sampleCovMatrix_apply, hcol0, hcol1, sc3]; norm_num
  have hS10 : S 1 0 = 4 / 3 := by
    rw [← Matrix.transpose_apply S 0 1, hS_def, (isSymm_sampleCovMatrix X).eq, ← hS_def, hS01]
  have hsq2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
  have hUorth : U ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]; ext i j
    simp only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, Fin.sum_univ_two, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp [hsq2] <;> norm_num
  have hanti : Antitone lam := by
    intro i j hij; fin_cases i <;> fin_cases j
    · exact le_rfl
    · dsimp [lam]; norm_num
    · exact absurd hij (by decide)
    · exact le_rfl
  have hdecomp : S = U * Matrix.diagonal lam * Uᵀ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      · dsimp
        first | rw [hS00] | rw [hS01] | rw [hS10] | rw [hS11]
        simp [U, lam, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]
        ring_nf; simp only [sq, hsq2]; norm_num
  have heig : Matrix.IsSortedEigenDecomp S lam U := ⟨hUorth, hanti, hdecomp⟩
  have hpd : S.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by rw [hS_def]; exact isHermitian_sampleCovMatrix X, fun v hv ↦ ?_⟩
    have hquad : star v ⬝ᵥ S *ᵥ v =
        (4 / 3 : ℝ) * (v 0 + v 1) ^ 2 + (4 / 3 : ℝ) * (v 0 ^ 2 + v 1 ^ 2) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial,
        hS00, hS01, hS10, hS11]; ring
    have hv01 : v 0 ^ 2 + v 1 ^ 2 > 0 := by
      by_contra hle; push Not at hle
      have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      apply hv; ext i; fin_cases i <;> simp [h0, h1]
    rw [hquad]; nlinarith [sq_nonneg (v 0 + v 1)]
  have htrS : S.trace = 16 / 3 := by
    rw [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply, hS00, hS11]; norm_num
  have htrU : (unbiasedCovMatrix X).trace = 8 := by
    rw [unbiasedCovMatrix_def, Matrix.trace_smul, smul_eq_mul, ← hS_def, htrS, Fintype.card_fin]
    norm_num
  have hsum_lam : ∑ j : Fin 2, lam j = 16 / 3 := by rw [Fin.sum_univ_two]; norm_num [lam]
  have hf1 : Finset.univ.filter (fun i : Fin 2 ↦ i.1 < 1) = {0} := by decide
  have hf2 : Finset.univ.filter (fun i : Fin 2 ↦ i.1 < 2) = Finset.univ := by decide
  refine ⟨hpd, htrS, htrU, heig, ?_, ?_, ?_, ?_⟩
  · rw [pcaExplainedVarianceRatio_apply, hsum_lam]; norm_num [lam]
  · rw [pcaExplainedVarianceRatio_apply, hsum_lam]; norm_num [lam]
  · rw [pcaCumulativeVarianceRatio_apply, hf1, hsum_lam]; simp [lam]; norm_num
  · rw [pcaCumulativeVarianceRatio_apply, hf2, hsum_lam, div_self (by norm_num)]

/-- Concrete equivariant `Fin 4 × Fin 3` witness exhibiting `Equiv.Perm (Fin 3)` symmetry and
spectral degeneracy on `zeroSumSubspace (Fin 3)`: for
`Y = Fin.cases (fun _ ↦ 4) (fun i j ↦ if i = j then 2 else 0)`, `sampleCovMatrix Y` commutes
with every `π : Equiv.Perm (Fin 3)`, acts as `1 • id` on `zeroSumSubspace (Fin 3)`, has trace
`33 / 4`, and admits no strictly decreasing sorted eigenvalue profile (`¬ StrictAnti lam`). -/
theorem pca_fin_four_by_three_equivariant_witness :
    let Y : Fin 4 → Fin 3 → ℝ := Fin.cases (fun _ ↦ 4) (fun i j ↦ if i = j then 2 else 0)
    (sampleCovMatrix Y).trace = 33 / 4 ∧
      (∀ π : Equiv.Perm (Fin 3),
        π.permMatrix ℝ * sampleCovMatrix Y = sampleCovMatrix Y * π.permMatrix ℝ) ∧
      (∀ v ∈ zeroSumSubspace (Fin 3), sampleCovMatrix Y *ᵥ v = (1 : ℝ) • v) ∧
      (∀ (lam : Fin 3 → ℝ) (U : Matrix (Fin 3) (Fin 3) ℝ),
        Matrix.IsSortedEigenDecomp (sampleCovMatrix Y) lam U →
        ¬ StrictAnti lam ∧ 2 ≤ (Finset.univ.filter fun k : Fin 3 ↦ lam k = 1).card) ∧
      pcaExplainedVarianceRatio (![25 / 4, 1, 1] : Fin 3 → ℝ) 0 = 25 / 33 ∧
      pcaExplainedVarianceRatio (![25 / 4, 1, 1] : Fin 3 → ℝ) 1 = 4 / 33 := by
  intro Y
  set M := sampleCovMatrix Y with hM_def
  have hcomm : ∀ π : Equiv.Perm (Fin 3), π.permMatrix ℝ * M = M * π.permMatrix ℝ := by
    intro π
    let τ : Equiv.Perm (Fin 4) :=
      { toFun := Fin.cases 0 (fun i ↦ (π i).succ)
        invFun := Fin.cases 0 (fun i ↦ (π⁻¹ i).succ)
        left_inv := fun k ↦ Fin.cases rfl (fun i ↦ by simp) k
        right_inv := fun k ↦ Fin.cases rfl (fun i ↦ by simp) k }
    rw [hM_def]
    refine sampleCovMatrix_comm_permMatrix_of_equivariant Y τ π fun k l ↦ ?_
    exact Fin.cases rfl (fun i ↦ by simp [Y, τ, π.injective.eq_iff]) k
  have hcol0 : (fun k : Fin 4 ↦ Y k 0) = ![4, 2, 0, 0] := by ext k; fin_cases k <;> rfl
  have hcol1 : (fun k : Fin 4 ↦ Y k 1) = ![4, 0, 2, 0] := by ext k; fin_cases k <;> rfl
  have hcol2 : (fun k : Fin 4 ↦ Y k 2) = ![4, 0, 0, 2] := by ext k; fin_cases k <;> rfl
  have h00 : M 0 0 = 11 / 4 := by rw [hM_def, sampleCovMatrix_apply, hcol0, sc4]; norm_num
  have h11 : M 1 1 = 11 / 4 := by rw [hM_def, sampleCovMatrix_apply, hcol1, sc4]; norm_num
  have h22 : M 2 2 = 11 / 4 := by rw [hM_def, sampleCovMatrix_apply, hcol2, sc4]; norm_num
  have h01 : M 0 1 = 7 / 4 := by rw [hM_def, sampleCovMatrix_apply, hcol0, hcol1, sc4]; norm_num
  have h02 : M 0 2 = 7 / 4 := by rw [hM_def, sampleCovMatrix_apply, hcol0, hcol2, sc4]; norm_num
  have h12 : M 1 2 = 7 / 4 := by rw [hM_def, sampleCovMatrix_apply, hcol1, hcol2, sc4]; norm_num
  have hsym : Mᵀ = M := by rw [hM_def, (isSymm_sampleCovMatrix Y).eq]
  have h10 : M 1 0 = 7 / 4 := by rw [← Matrix.transpose_apply M 0 1, hsym, h01]
  have h20 : M 2 0 = 7 / 4 := by rw [← Matrix.transpose_apply M 0 2, hsym, h02]
  have h21 : M 2 1 = 7 / 4 := by rw [← Matrix.transpose_apply M 1 2, hsym, h12]
  have htr : M.trace = 33 / 4 := by
    rw [Matrix.trace, Fin.sum_univ_three]; simp only [Matrix.diag_apply, h00, h11, h22]; norm_num
  have hzeroSum : ∀ v ∈ zeroSumSubspace (Fin 3), M *ᵥ v = (1 : ℝ) • v := by
    intro v hv; rw [mem_zeroSumSubspace_iff, Fin.sum_univ_three] at hv; ext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, one_mul]
    fin_cases i
    · change M 0 0 * v 0 + M 0 1 * v 1 + M 0 2 * v 2 = v 0; rw [h00, h01, h02]; linarith
    · change M 1 0 * v 0 + M 1 1 * v 1 + M 1 2 * v 2 = v 1; rw [h10, h11, h12]; linarith
    · change M 2 0 * v 0 + M 2 1 * v 1 + M 2 2 * v 2 = v 2; rw [h20, h21, h22]; linarith
  have hdeg : ∀ (lam : Fin 3 → ℝ) (U : Matrix (Fin 3) (Fin 3) ℝ),
      Matrix.IsSortedEigenDecomp M lam U →
      ¬ StrictAnti lam ∧ 2 ≤ (Finset.univ.filter fun k : Fin 3 ↦ lam k = 1).card := fun lam U heig ↦
    ⟨not_strictAnti_eigenvalues_of_commute_perm (by decide)
      (by rw [hM_def]; exact isSymm_sampleCovMatrix Y) heig hcomm,
      by simpa using eigenvalue_multiplicity_of_zeroSum_scalar heig hzeroSum⟩
  have hsum_ev : ∑ j : Fin 3, (![25 / 4, 1, 1] : Fin 3 → ℝ) j = 33 / 4 := by
    rw [Fin.sum_univ_three]; norm_num
  refine ⟨htr, hcomm, hzeroSum, hdeg, ?_, ?_⟩
  · rw [pcaExplainedVarianceRatio_apply, hsum_ev]; norm_num
  · rw [pcaExplainedVarianceRatio_apply, hsum_ev]; norm_num

end PCAWitnesses

end ProbabilityTheory
