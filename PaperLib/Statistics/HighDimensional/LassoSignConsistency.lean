/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Sparse.LassoScreening
public import PaperLib.Statistics.HighDimensional.GaussianSparseRIP

/-!
# Lasso $\ell_\infty$ Estimation Bound, Sign Consistency, and Gaussian Mutual Coherence

Deterministic $\ell_\infty$ estimation error, sign recovery, and exact support consistency for the
$\ell_1$-penalized Lasso estimator under bounded mutual coherence (Lounici 2008), together with
exponentially high-probability mutual coherence and Lasso sign-consistency guarantees for standard
Gaussian design matrices:

1. **Deterministic Lounici $\ell_\infty$ and sign/support consistency**:
   - `Matrix.HasBoundedMutualCoherence.abs_empiricalGram_mulVec_sub_le`:
     $|(\widehat{\Sigma} \Delta)_j - \Delta_j| \le \mu \|\Delta\|_1$ for every vector
     $\Delta \in \mathbb{R}^J$ and coordinate $j \in J$.
   - `Matrix.IsLassoMinimizer.abs_empiricalGram_mulVec_sub_le`:
     for $y = X\theta^* + w$ with $\|\frac{1}{|M|} X^\top w\|_\infty \le \lambda / 2$
     ($\lambda \ge 0$), every Lasso minimizer $\hat{\theta}$ satisfies
     $|(\widehat{\Sigma}(\hat{\theta} - \theta^*))_j| \le \frac{3}{2}\lambda$.
   - `Matrix.IsLassoMinimizer.vecL1Norm_sub_le_of_hasBoundedMutualCoherence` and
     `Matrix.IsLassoMinimizer.abs_sub_le_two_mul_of_hasBoundedMutualCoherence`:
     under $24 |S| \mu \le 1$ and $\lambda > 0$, combining the Gram $\ell_\infty$ bound with
     compatibility cone reduction yields $\|\hat{\theta} - \theta^*\|_1 \le \frac{36}{5}\lambda |S|$
     and $\|\hat{\theta} - \theta^*\|_\infty \le 2\lambda$.
   - `Matrix.IsLassoMinimizer.sign_eq_and_support_eq_of_hasBoundedMutualCoherence`:
     under the beta-min signal condition $|\theta^*_j| > 2\lambda$ for all $j \in S$, KKT dual
     screening on $S^c$ and the $\ell_\infty$ error bound on $S$ imply exact sign recovery
     $\mathrm{sign}(\hat{\theta}_j) = \mathrm{sign}(\theta^*_j)$ for all $j \in J$ and exact
     support recovery $\{j \in J : \hat{\theta}_j \ne 0\} = S$.
2. **Column normalization and RIP polarization to mutual coherence**:
   - `Matrix.columnNormalize`, `Matrix.columnNormalize_def`, `Matrix.columnNormalize_apply`,
     `Matrix.columnNormalize_smul_of_pos`, and `Matrix.columnNormalize_hasBoundedMutualCoherence`.
   - `Matrix.IsRestrictedIsometry.empiricalGram_coherence_of_inv_sqrt_smul` and
     `Matrix.IsRestrictedIsometry.columnNormalize_hasBoundedMutualCoherence_of_inv_sqrt_smul`:
     polarization of `((Real.sqrt n)⁻¹ • G).designNormSq` on coordinate unit vectors $e_j$ and
     two-sparse pairs $e_j \pm e_k$ derives diagonal concentration and off-diagonal mutual
     coherence from order-$2$ restricted isometry.
3. **High-probability Gaussian mutual coherence and Lasso sign consistency**:
   - `ProbabilityTheory.stdGaussianMatrixMeasure_empiricalGram_coherence_tail`,
     `ProbabilityTheory.stdGaussianMatrixMeasure_hasBoundedMutualCoherence_tail`, and
     `ProbabilityTheory.stdGaussianMatrixMeasure_lasso_sign_consistency_tail`, instantiated with
     the concrete `Fin 2 × Fin 2` witness `Matrix.hadamardTwo_lasso_sign_consistency_witness`.

## Main declarations

* `Matrix.HasBoundedMutualCoherence.abs_empiricalGram_mulVec_sub_le`,
  `Matrix.IsLassoMinimizer.abs_empiricalGram_mulVec_sub_le`,
  `Matrix.IsLassoMinimizer.vecL1Norm_sub_le_of_hasBoundedMutualCoherence`,
  `Matrix.IsLassoMinimizer.abs_sub_le_two_mul_of_hasBoundedMutualCoherence`,
  `Matrix.IsLassoMinimizer.sign_eq_and_support_eq_of_hasBoundedMutualCoherence`.
* `Matrix.columnNormalize`, `Matrix.columnNormalize_def`, `Matrix.columnNormalize_apply`,
  `Matrix.columnNormalize_smul_of_pos`, `Matrix.columnNormalize_hasBoundedMutualCoherence`,
  `Matrix.IsRestrictedIsometry.empiricalGram_coherence_of_inv_sqrt_smul`,
  `Matrix.IsRestrictedIsometry.columnNormalize_hasBoundedMutualCoherence_of_inv_sqrt_smul`.
* `ProbabilityTheory.stdGaussianMatrixMeasure_empiricalGram_coherence_tail`,
  `ProbabilityTheory.stdGaussianMatrixMeasure_hasBoundedMutualCoherence_tail`,
  `ProbabilityTheory.stdGaussianMatrixMeasure_lasso_sign_consistency_tail`,
  `Matrix.hadamardTwo_lasso_sign_consistency_witness`.
-/

public section

noncomputable section

open MeasureTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal ProbabilityTheory

namespace Matrix

open PaperLib.Matrix

/-! ### 1. Deterministic Lounici $\ell_\infty$ Bound and Sign/Support Consistency -/

section DeterministicLounici

variable {M J : Type*} [Fintype M] [Fintype J]

/-- Off-diagonal Gram perturbation bound under bounded mutual coherence: if
`HasBoundedMutualCoherence X μ`, then every vector $\Delta \in \mathbb{R}^J$ and coordinate
$j \in J$ satisfy $|(\widehat{\Sigma}\Delta)_j - \Delta_j| \le \mu \|\Delta\|_1$. -/
theorem HasBoundedMutualCoherence.abs_empiricalGram_mulVec_sub_le
    {X : Matrix M J ℝ} {μ : ℝ} (hCoh : HasBoundedMutualCoherence X μ) (Δ : J → ℝ) (j : J) :
    |(empiricalGram X *ᵥ Δ) j - Δ j| ≤ μ * vecL1Norm Δ := by
  classical
  have hdiff : (empiricalGram X *ᵥ Δ) j - Δ j =
      ∑ k ∈ Finset.univ.erase j, empiricalGram X j k * Δ k := by
    simp only [mulVec, dotProduct]
    rw [← Finset.add_sum_erase Finset.univ (fun k ↦ empiricalGram X j k * Δ k) (Finset.mem_univ j),
      hCoh.diag_eq_one j, one_mul, add_sub_cancel_left]
  rw [hdiff]
  calc |∑ k ∈ Finset.univ.erase j, empiricalGram X j k * Δ k|
      ≤ ∑ k ∈ Finset.univ.erase j, |empiricalGram X j k * Δ k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k ∈ Finset.univ.erase j, |empiricalGram X j k| * |Δ k| :=
        Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
    _ ≤ ∑ k ∈ Finset.univ.erase j, μ * |Δ k| :=
        Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
          (hCoh.abs_offDiag_le (Finset.ne_of_mem_erase hk).symm) (abs_nonneg _)
    _ = μ * ∑ k ∈ Finset.univ.erase j, |Δ k| := (Finset.mul_sum _ _ _).symm
    _ ≤ μ * vecL1Norm Δ := by
        refine mul_le_mul_of_nonneg_left ?_ hCoh.nonneg
        rw [vecL1Norm_def]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          fun _ _ _ ↦ abs_nonneg _

/-- KKT dual-feasibility bound on the empirical Gram error image: when $M$ is nonempty,
$\lambda \ge 0$, $\|\frac{1}{|M|} X^\top w\|_\infty \le \lambda / 2$, and $\hat{\theta}$ is a Lasso
minimizer for $y = X\theta^* + w$, every coordinate $j \in J$ satisfies
$|(\widehat{\Sigma}(\hat{\theta} - \theta^*))_j| \le \frac{3}{2}\lambda$. -/
theorem IsLassoMinimizer.abs_empiricalGram_mulVec_sub_le [Nonempty M]
    {X : Matrix M J ℝ} {θStar θHat : J → ℝ} {w : M → ℝ} {lam : ℝ}
    (hlam : 0 ≤ lam)
    (hDual : ∀ j : J, |(1 / (Fintype.card M : ℝ)) * ∑ i : M, w i * X i j| ≤ lam / 2)
    (hMin : IsLassoMinimizer X (X.mulVec θStar + w) lam θHat) (j : J) :
    |(empiricalGram X *ᵥ (θHat - θStar)) j| ≤ (3 / 2 : ℝ) * lam := by
  have hm : (0 : ℝ) < (Fintype.card M : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hw_nonneg : ∀ k : J, 0 ≤ (Fintype.card M : ℝ) * lam := fun _ ↦ mul_nonneg hm.le hlam
  have hKKT := Optimization.abs_transpose_mulVec_sub_le_of_isWeightedLassoMin hw_nonneg
    (Optimization.isLassoMinimizer_iff_isWeightedLassoMin.mp hMin) j
  have hres : (Xᵀ *ᵥ ((X.mulVec θStar + w) - X.mulVec θHat)) j =
      (Fintype.card M : ℝ) *
        ((1 / (Fintype.card M : ℝ)) * ∑ i : M, w i * X i j -
          (empiricalGram X *ᵥ (θHat - θStar)) j) := by
    have hy : (X.mulVec θStar + w) - X.mulVec θHat = w - X.mulVec (θHat - θStar) := by
      rw [mulVec_sub]; abel
    have hgram : (Fintype.card M : ℝ) * (empiricalGram X *ᵥ (θHat - θStar)) j =
        (Xᵀ *ᵥ (X.mulVec (θHat - θStar))) j := by
      rw [empiricalGram_def, smul_mulVec, Pi.smul_apply, smul_eq_mul, mulVec_mulVec,
        ← mul_assoc, mul_one_div_cancel hm.ne', one_mul]
    have hXw : (Fintype.card M : ℝ) *
        ((1 / (Fintype.card M : ℝ)) * ∑ i : M, w i * X i j) = (Xᵀ *ᵥ w) j := by
      rw [← mul_assoc, mul_one_div_cancel hm.ne', one_mul]
      simp only [mulVec, dotProduct, transpose_apply]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hy, mulVec_sub, Pi.sub_apply, mul_sub, hXw, hgram]
  rw [hres, abs_mul, abs_of_pos hm, mul_le_mul_iff_right₀ hm] at hKKT
  have htri : |(empiricalGram X *ᵥ (θHat - θStar)) j| ≤
      |(1 / (Fintype.card M : ℝ)) * ∑ i : M, w i * X i j| +
        |(1 / (Fintype.card M : ℝ)) * ∑ i : M, w i * X i j -
          (empiricalGram X *ᵥ (θHat - θStar)) j| := by
    calc |(empiricalGram X *ᵥ (θHat - θStar)) j|
        = |((1 / (Fintype.card M : ℝ)) * ∑ i : M, w i * X i j) -
            ((1 / (Fintype.card M : ℝ)) * ∑ i : M, w i * X i j -
              (empiricalGram X *ᵥ (θHat - θStar)) j)| := by ring_nf
      _ ≤ _ := abs_sub _ _
  linarith [hDual j]

/-- Refined $\ell_1$ estimation error bound under bounded mutual coherence: when $24 |S| \mu \le 1$,
$\lambda > 0$, $\theta^*$ vanishes outside $S$, and
$\|\frac{1}{|M|} X^\top w\|_\infty \le \lambda / 2$, every Lasso minimizer $\hat{\theta}$ satisfies
$\|\hat{\theta} - \theta^*\|_1 \le \frac{36}{5} \lambda |S|$. -/
theorem IsLassoMinimizer.vecL1Norm_sub_le_of_hasBoundedMutualCoherence [Nonempty M]
    {X : Matrix M J ℝ} {S : Finset J} {θStar θHat : J → ℝ} {w : M → ℝ} {lam μ : ℝ}
    (hCoh : HasBoundedMutualCoherence X μ) (hlam : 0 < lam)
    (hS : ∀ j ∉ S, θStar j = 0)
    (hDual : ∀ j : J, |(1 / (Fintype.card M : ℝ)) * ∑ i : M, w i * X i j| ≤ lam / 2)
    (hμS : 24 * (S.card : ℝ) * μ ≤ 1)
    (hMin : IsLassoMinimizer X (X.mulVec θStar + w) lam θHat) :
    vecL1Norm (θHat - θStar) ≤ (36 / 5 : ℝ) * lam * (S.card : ℝ) := by
  classical
  set Δ := θHat - θStar
  have hcoord : ∀ j : J, |Δ j| ≤ (3 / 2 : ℝ) * lam + μ * vecL1Norm Δ := fun j ↦ by
    have h1 := Matrix.IsLassoMinimizer.abs_empiricalGram_mulVec_sub_le hlam.le hDual hMin j
    have h2 := Matrix.HasBoundedMutualCoherence.abs_empiricalGram_mulVec_sub_le hCoh Δ j
    calc |Δ j| = |(empiricalGram X *ᵥ Δ) j - ((empiricalGram X *ᵥ Δ) j - Δ j)| := by ring_nf
      _ ≤ |(empiricalGram X *ᵥ Δ) j| + |(empiricalGram X *ᵥ Δ) j - Δ j| := abs_sub _ _
      _ ≤ (3 / 2 : ℝ) * lam + μ * vecL1Norm Δ := add_le_add h1 h2
  have hS_sum : vecL1NormOn S Δ ≤
      (3 / 2 : ℝ) * lam * (S.card : ℝ) + (S.card : ℝ) * μ * vecL1Norm Δ := by
    rw [vecL1NormOn_def]
    calc ∑ j ∈ S, |Δ j|
        ≤ ∑ _j ∈ S, ((3 / 2 : ℝ) * lam + μ * vecL1Norm Δ) :=
          Finset.sum_le_sum fun j _ ↦ hcoord j
      _ = (3 / 2 : ℝ) * lam * (S.card : ℝ) + (S.card : ℝ) * μ * vecL1Norm Δ := by
          simp [nsmul_eq_mul]; ring
  have hcone := vecL1Norm_le_of_mem_compatibilityCone (hMin.sub_mem_compatibilityCone hlam hS hDual)
  have hL1_lin : (1 - 4 * (S.card : ℝ) * μ) * vecL1Norm Δ ≤ 6 * lam * (S.card : ℝ) := by
    linarith
  have hSμ_nn : 0 ≤ (S.card : ℝ) * μ := mul_nonneg (Nat.cast_nonneg _) hCoh.nonneg
  have hden : (5 / 6 : ℝ) ≤ 1 - 4 * (S.card : ℝ) * μ := by linarith
  have hL1_nn : 0 ≤ vecL1Norm Δ := vecL1Norm_nonneg Δ
  have h56 : (5 / 6 : ℝ) * vecL1Norm Δ ≤ (1 - 4 * (S.card : ℝ) * μ) * vecL1Norm Δ :=
    mul_le_mul_of_nonneg_right hden hL1_nn
  linarith

/-- **Lounici (2008) $\ell_\infty$ estimation error bound**: under bounded mutual coherence
`HasBoundedMutualCoherence X μ`, $24 |S| \mu \le 1$, $\lambda > 0$, $\theta^*$ supported on $S$,
and $\|\frac{1}{|M|} X^\top w\|_\infty \le \lambda / 2$, every Lasso minimizer $\hat{\theta}$
satisfies $\|\hat{\theta} - \theta^*\|_\infty \le 2\lambda$. -/
theorem IsLassoMinimizer.abs_sub_le_two_mul_of_hasBoundedMutualCoherence [Nonempty M]
    {X : Matrix M J ℝ} {S : Finset J} {θStar θHat : J → ℝ} {w : M → ℝ} {lam μ : ℝ}
    (hCoh : HasBoundedMutualCoherence X μ) (hlam : 0 < lam)
    (hS : ∀ j ∉ S, θStar j = 0)
    (hDual : ∀ j : J, |(1 / (Fintype.card M : ℝ)) * ∑ i : M, w i * X i j| ≤ lam / 2)
    (hμS : 24 * (S.card : ℝ) * μ ≤ 1)
    (hMin : IsLassoMinimizer X (X.mulVec θStar + w) lam θHat) (j : J) :
    |θHat j - θStar j| ≤ 2 * lam := by
  classical
  set Δ := θHat - θStar
  have hL1 := Matrix.IsLassoMinimizer.vecL1Norm_sub_le_of_hasBoundedMutualCoherence
    hCoh hlam hS hDual hμS hMin
  have hμL1 : μ * vecL1Norm Δ ≤ (3 / 10 : ℝ) * lam := by
    calc μ * vecL1Norm Δ
        ≤ μ * ((36 / 5 : ℝ) * lam * (S.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hL1 hCoh.nonneg
      _ = (3 / 10 : ℝ) * lam * (24 * (S.card : ℝ) * μ) := by ring
      _ ≤ (3 / 10 : ℝ) * lam * 1 :=
          mul_le_mul_of_nonneg_left hμS (by positivity)
      _ = (3 / 10 : ℝ) * lam := mul_one _
  have h1 := Matrix.IsLassoMinimizer.abs_empiricalGram_mulVec_sub_le hlam.le hDual hMin j
  have h2 := Matrix.HasBoundedMutualCoherence.abs_empiricalGram_mulVec_sub_le hCoh Δ j
  have htri : |Δ j| ≤ |(empiricalGram X *ᵥ Δ) j| + |(empiricalGram X *ᵥ Δ) j - Δ j| := by
    calc |Δ j| = |(empiricalGram X *ᵥ Δ) j - ((empiricalGram X *ᵥ Δ) j - Δ j)| := by ring_nf
      _ ≤ _ := abs_sub _ _
  change |Δ j| ≤ 2 * lam
  linarith

/-- **Lounici (2008) sign and support recovery theorem**: under bounded mutual coherence
`HasBoundedMutualCoherence X μ`, $24 |S| \mu \le 1$, $\lambda > 0$, $\theta^*$ vanishing outside
$S$, $\|\frac{1}{|M|} X^\top w\|_\infty \le \lambda / 2$, and the beta-min signal strength
condition $|\theta^*_j| > 2\lambda$ for all $j \in S$, every Lasso minimizer $\hat{\theta}$
recovers the exact coordinatewise sign pattern $\mathrm{sign}(\hat{\theta}_j) =
\mathrm{sign}(\theta^*_j)$ for all $j \in J$ and the exact support
$\{j \in J : \hat{\theta}_j \ne 0\} = S$. -/
theorem IsLassoMinimizer.sign_eq_and_support_eq_of_hasBoundedMutualCoherence [Nonempty M]
    {X : Matrix M J ℝ} {S : Finset J} {θStar θHat : J → ℝ} {w : M → ℝ} {lam μ : ℝ}
    (hCoh : HasBoundedMutualCoherence X μ) (hlam : 0 < lam)
    (hS : ∀ j ∉ S, θStar j = 0)
    (hDual : ∀ j : J, |(1 / (Fintype.card M : ℝ)) * ∑ i : M, w i * X i j| ≤ lam / 2)
    (hμS : 24 * (S.card : ℝ) * μ ≤ 1)
    (hBetaMin : ∀ j ∈ S, 2 * lam < |θStar j|)
    (hMin : IsLassoMinimizer X (X.mulVec θStar + w) lam θHat) :
    (∀ j : J, Real.sign (θHat j) = Real.sign (θStar j)) ∧
      {j : J | θHat j ≠ 0} = (S : Set J) := by
  classical
  have hm : (0 : ℝ) < (Fintype.card M : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hw_nonneg : ∀ k : J, 0 ≤ (Fintype.card M : ℝ) * lam := fun _ ↦ mul_nonneg hm.le hlam.le
  have hWMin := Optimization.isLassoMinimizer_iff_isWeightedLassoMin.mp hMin
  have hL1 := Matrix.IsLassoMinimizer.vecL1Norm_sub_le_of_hasBoundedMutualCoherence
    hCoh hlam hS hDual hμS hMin
  have hμL1 : μ * vecL1Norm (θHat - θStar) ≤ (3 / 10 : ℝ) * lam := by
    calc μ * vecL1Norm (θHat - θStar)
        ≤ μ * ((36 / 5 : ℝ) * lam * (S.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hL1 hCoh.nonneg
      _ = (3 / 10 : ℝ) * lam * (24 * (S.card : ℝ) * μ) := by ring
      _ ≤ (3 / 10 : ℝ) * lam * 1 := mul_le_mul_of_nonneg_left hμS (by positivity)
      _ = (3 / 10 : ℝ) * lam := mul_one _
  have hzero_out : ∀ j ∉ S, θHat j = 0 := by
    intro j hjS
    by_contra hne
    have hsat := Optimization.transpose_mulVec_sub_eq_mul_sign_of_ne_zero hw_nonneg hWMin hne
    have hres : (Xᵀ *ᵥ ((X.mulVec θStar + w) - X.mulVec θHat)) j =
        (Fintype.card M : ℝ) *
          ((1 / (Fintype.card M : ℝ)) * ∑ i : M, w i * X i j -
            (empiricalGram X *ᵥ (θHat - θStar)) j) := by
      have hy : (X.mulVec θStar + w) - X.mulVec θHat = w - X.mulVec (θHat - θStar) := by
        rw [mulVec_sub]; abel
      have hgram : (Fintype.card M : ℝ) * (empiricalGram X *ᵥ (θHat - θStar)) j =
          (Xᵀ *ᵥ (X.mulVec (θHat - θStar))) j := by
        rw [empiricalGram_def, smul_mulVec, Pi.smul_apply, smul_eq_mul, mulVec_mulVec,
          ← mul_assoc, mul_one_div_cancel hm.ne', one_mul]
      have hXw : (Fintype.card M : ℝ) *
          ((1 / (Fintype.card M : ℝ)) * ∑ i : M, w i * X i j) = (Xᵀ *ᵥ w) j := by
        rw [← mul_assoc, mul_one_div_cancel hm.ne', one_mul]
        simp only [mulVec, dotProduct, transpose_apply]
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      rw [hy, mulVec_sub, Pi.sub_apply, mul_sub, hXw, hgram]
    rw [hres, mul_assoc (Fintype.card M : ℝ) lam, mul_right_inj' hm.ne'] at hsat
    have hΔj : (θHat - θStar) j = θHat j := by simp [hS j hjS]
    have hsum_sign : |θHat j + lam * Real.sign (θHat j)| = |θHat j| + lam := by
      rcases lt_trichotomy (θHat j) 0 with hneg | heq | hpos
      · rw [Real.sign_of_neg hneg, abs_of_neg hneg]
        have hlt0 : θHat j + lam * (-1) < 0 := by linarith
        rw [abs_of_neg hlt0]; ring
      · exact False.elim (hne heq)
      · rw [Real.sign_of_pos hpos, abs_of_pos hpos]
        have hgt0 : 0 < θHat j + lam * 1 := by linarith
        rw [abs_of_pos hgt0]; ring
    have heq_rhs : θHat j + lam * Real.sign (θHat j) =
        (1 / (Fintype.card M : ℝ)) * ∑ i : M, w i * X i j -
          ((empiricalGram X *ᵥ (θHat - θStar)) j - (θHat - θStar) j) := by
      linarith [hsat, hΔj]
    have habs_le : |θHat j| + lam ≤ lam / 2 + μ * vecL1Norm (θHat - θStar) := by
      calc |θHat j| + lam
          = |θHat j + lam * Real.sign (θHat j)| := hsum_sign.symm
        _ = |(1 / (Fintype.card M : ℝ)) * ∑ i : M, w i * X i j -
              ((empiricalGram X *ᵥ (θHat - θStar)) j - (θHat - θStar) j)| := by rw [heq_rhs]
        _ ≤ |(1 / (Fintype.card M : ℝ)) * ∑ i : M, w i * X i j| +
              |(empiricalGram X *ᵥ (θHat - θStar)) j - (θHat - θStar) j| := abs_sub _ _
        _ ≤ lam / 2 + μ * vecL1Norm (θHat - θStar) :=
              add_le_add (hDual j)
                (Matrix.HasBoundedMutualCoherence.abs_empiricalGram_mulVec_sub_le
                  hCoh (θHat - θStar) j)
    linarith [abs_nonneg (θHat j)]
  have hsign_in : ∀ j ∈ S, Real.sign (θHat j) = Real.sign (θStar j) ∧ θHat j ≠ 0 := by
    intro j hjS
    have hinf := Matrix.IsLassoMinimizer.abs_sub_le_two_mul_of_hasBoundedMutualCoherence
      hCoh hlam hS hDual hμS hMin j
    have hbm := hBetaMin j hjS
    rcases abs_le.mp hinf with ⟨hlo, hhi⟩
    rcases lt_trichotomy (θStar j) 0 with hneg | heq | hpos
    · rw [abs_of_neg hneg] at hbm
      have hhat_neg : θHat j < 0 := by linarith
      exact ⟨by rw [Real.sign_of_neg hhat_neg, Real.sign_of_neg hneg], hhat_neg.ne⟩
    · rw [heq, abs_zero] at hbm; linarith
    · rw [abs_of_pos hpos] at hbm
      have hhat_pos : 0 < θHat j := by linarith
      exact ⟨by rw [Real.sign_of_pos hhat_pos, Real.sign_of_pos hpos], hhat_pos.ne'⟩
  refine ⟨fun j ↦ ?_, Set.ext fun j ↦ ?_⟩
  · by_cases hjS : j ∈ S
    · exact (hsign_in j hjS).1
    · rw [hzero_out j hjS, hS j hjS]
  · simp only [Set.mem_ofPred_eq, Finset.mem_coe]
    exact ⟨fun hne ↦ by_contra fun hjS ↦ hne (hzero_out j hjS), fun hjS ↦ (hsign_in j hjS).2⟩

end DeterministicLounici

/-! ### 2. Column Normalization and Order-2 RIP Polarization to Mutual Coherence -/

section ColumnNormalizeAndPolarization

variable {M J : Type*} [Fintype M]

/-- Column-normalized design matrix $X_{\mathrm{col}}$ with entries
$(X_{\mathrm{col}})_{i, j} = X_{i, j} / \sqrt{\widehat{\Sigma}_{j, j}}$, normalizing every
non-degenerate column to unit empirical $\ell_2$ norm. -/
@[expose] def columnNormalize (X : Matrix M J ℝ) : Matrix M J ℝ :=
  Matrix.of fun i j ↦ X i j / Real.sqrt (empiricalGram X j j)

/-- Definitional unfolding of `Matrix.columnNormalize`. -/
lemma columnNormalize_def (X : Matrix M J ℝ) :
    X.columnNormalize = Matrix.of fun i j ↦ X i j / Real.sqrt (empiricalGram X j j) := rfl

/-- Entrywise evaluation of `Matrix.columnNormalize`. -/
@[simp, grind =]
lemma columnNormalize_apply (X : Matrix M J ℝ) (i : M) (j : J) :
    X.columnNormalize i j = X i j / Real.sqrt (empiricalGram X j j) := rfl

/-- Positive scalar rescaling invariance of `Matrix.columnNormalize`: for any $c > 0$,
$(c X)_{\mathrm{col}} = X_{\mathrm{col}}$. -/
lemma columnNormalize_smul_of_pos (X : Matrix M J ℝ) {c : ℝ} (hc : 0 < c) :
    (c • X).columnNormalize = X.columnNormalize := by
  ext i j
  simp only [columnNormalize_apply, Matrix.smul_apply, smul_eq_mul, empiricalGram_apply]
  have hsq : (1 / (Fintype.card M : ℝ)) * ∑ r : M, (c * X r j) * (c * X r j) =
      c ^ 2 * ((1 / (Fintype.card M : ℝ)) * ∑ r : M, X r j * X r j) := by
    simp_rw [show ∀ r : M, (c * X r j) * (c * X r j) = c ^ 2 * (X r j * X r j) by intro r; ring,
      ← Finset.mul_sum]
    ring
  rw [hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  exact mul_div_mul_left _ _ hc.ne'

/-- Column normalization preserves off-diagonal coherence up to a factor of $3$: if
$0 \le \mu \le 2$, $|\widehat{\Sigma}_{j, j} - 1| \le \mu / 3$ for all $j$, and
$|\widehat{\Sigma}_{j, k}| \le \mu / 3$ for all $j \ne k$, then
`HasBoundedMutualCoherence X.columnNormalize μ`. -/
theorem columnNormalize_hasBoundedMutualCoherence {X : Matrix M J ℝ} {μ : ℝ}
    (hμ0 : 0 ≤ μ) (hμ2 : μ ≤ 2)
    (hdiag : ∀ j : J, |empiricalGram X j j - 1| ≤ μ / 3)
    (hoff : ∀ j k : J, j ≠ k → |empiricalGram X j k| ≤ μ / 3) :
    HasBoundedMutualCoherence X.columnNormalize μ := by
  have hdiag_low : ∀ j : J, (1 / 3 : ℝ) ≤ empiricalGram X j j := fun j ↦ by
    have h := (abs_le.mp (hdiag j)).1
    linarith
  have hgram_col : ∀ j k : J, empiricalGram X.columnNormalize j k =
      empiricalGram X j k / Real.sqrt (empiricalGram X j j * empiricalGram X k k) := fun j k ↦ by
    simp only [empiricalGram_apply, columnNormalize_apply, div_mul_div_comm, ← Finset.sum_div]
    rw [← Real.sqrt_mul (mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _))]
    ring
  refine ⟨hμ0, fun j ↦ ?_, fun j k hjk ↦ ?_⟩
  · rw [hgram_col j j, Real.sqrt_mul_self (by linarith [hdiag_low j])]
    exact div_self (by linarith [hdiag_low j])
  · rw [hgram_col j k, abs_div, abs_of_pos (Real.sqrt_pos.mpr
      (mul_pos (by linarith [hdiag_low j]) (by linarith [hdiag_low k])))]
    have hsqrt_ge : 1 - μ / 3 ≤ Real.sqrt (empiricalGram X j j * empiricalGram X k k) := by
      have h1 : 1 - μ / 3 ≤ empiricalGram X j j := by linarith [(abs_le.mp (hdiag j)).1]
      have h2 : 1 - μ / 3 ≤ empiricalGram X k k := by linarith [(abs_le.mp (hdiag k)).1]
      have hnn : 0 ≤ 1 - μ / 3 := by linarith
      rw [Real.le_sqrt hnn (mul_nonneg (by linarith) (by linarith)), sq]
      exact mul_le_mul h1 h2 hnn (by linarith [hdiag_low j])
    have hden_pos : 0 < 1 - μ / 3 := by linarith
    calc |empiricalGram X j k| / Real.sqrt (empiricalGram X j j * empiricalGram X k k)
        ≤ (μ / 3) / Real.sqrt (empiricalGram X j j * empiricalGram X k k) :=
          div_le_div_of_nonneg_right (hoff j k hjk) (Real.sqrt_nonneg _)
      _ ≤ (μ / 3) / (1 - μ / 3) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hsqrt_ge
      _ ≤ μ := by
          rw [div_le_iff₀ hden_pos]
          nlinarith

private lemma designNormSq_eq_vecL2NormSq_inv_sqrt_smul {n p : ℕ} (hn : 1 ≤ n)
    (G : Matrix (Fin n) (Fin p) ℝ) (v : Fin p → ℝ) :
    designNormSq G v = vecL2NormSq (((Real.sqrt (n : ℝ))⁻¹ • G) *ᵥ v) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [designNormSq_def, vecL2NormSq_def, Fintype.card_fin]
  have hrow : ∀ i : Fin n,
      (((Real.sqrt (n : ℝ))⁻¹ • G) *ᵥ v) i ^ 2 = (n : ℝ)⁻¹ * ((G *ᵥ v) i) ^ 2 := fun i ↦ by
    rw [smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow, Real.sq_sqrt hn_pos.le]
  simp_rw [hrow, ← Finset.mul_sum, one_div]

private lemma empiricalGram_diag_eq_designNormSq_single {n p : ℕ}
    (G : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) :
    empiricalGram G j j = designNormSq G (Pi.single j 1) := by
  classical
  simp only [empiricalGram_apply, designNormSq_def, mulVec, dotProduct, Pi.single_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsum : (∑ k : Fin p, G i k * (if k = j then (1 : ℝ) else 0)) = G i j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  rw [hsum, sq]

private lemma empiricalGram_offDiag_eq_quarter_sub_designNormSq {n p : ℕ}
    (G : Matrix (Fin n) (Fin p) ℝ) (j k : Fin p) :
    empiricalGram G j k =
      (1 / 4 : ℝ) * (designNormSq G (Pi.single j 1 + Pi.single k 1) -
        designNormSq G (Pi.single j 1 - Pi.single k 1)) := by
  classical
  have hcol : ∀ (r : Fin p) (i : Fin n), (G *ᵥ Pi.single r 1) i = G i r := fun r i ↦ by
    simp only [mulVec, dotProduct, Pi.single_apply]
    rw [Finset.sum_eq_single r]
    · simp
    · intro l _ hlr; simp [hlr]
    · intro hr; exact False.elim (hr (Finset.mem_univ r))
  simp only [empiricalGram_apply, designNormSq_def, mulVec_add, mulVec_sub, Pi.add_apply,
    Pi.sub_apply, hcol, ← mul_sub, ← Finset.sum_sub_distrib]
  have hquad : ∀ i : Fin n, (G i j + G i k) ^ 2 - (G i j - G i k) ^ 2 = 4 * (G i j * G i k) :=
    fun i ↦ by ring
  simp_rw [hquad, ← Finset.mul_sum]
  ring

private lemma isSparseVec_two_single {p : ℕ} (j : Fin p) :
    Matrix.IsSparseVec 2 (Pi.single j (1 : ℝ)) := by
  classical
  refine ⟨{j}, by simp, fun r hr ↦ ?_⟩
  simp only [Finset.mem_singleton] at hr
  simp [hr]

private lemma isSparseVec_two_single_add {p : ℕ} (j k : Fin p) :
    Matrix.IsSparseVec 2 (Pi.single j (1 : ℝ) + Pi.single k (1 : ℝ)) := by
  classical
  refine ⟨{j, k}, (Finset.card_insert_le j {k}).trans (by simp), fun r hr ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
  simp [hr.1, hr.2]

private lemma isSparseVec_two_single_sub {p : ℕ} (j k : Fin p) :
    Matrix.IsSparseVec 2 (Pi.single j (1 : ℝ) - Pi.single k (1 : ℝ)) := by
  classical
  refine ⟨{j, k}, (Finset.card_insert_le j {k}).trans (by simp), fun r hr ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
  simp [hr.1, hr.2]

private lemma vecL2NormSq_single {p : ℕ} (j : Fin p) :
    vecL2NormSq (Pi.single j (1 : ℝ)) = 1 := by
  classical
  simp only [vecL2NormSq_def, Pi.single_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro r _ hrj; simp [hrj]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

private lemma vecL2NormSq_single_add {p : ℕ} {j k : Fin p} (hjk : j ≠ k) :
    vecL2NormSq (Pi.single j (1 : ℝ) + Pi.single k (1 : ℝ)) = 2 := by
  classical
  simp only [vecL2NormSq_def, Pi.add_apply, Pi.single_apply]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase (Finset.univ.erase j) _
      (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩)]
  have hrest : ∑ r ∈ (Finset.univ.erase j).erase k,
      ((if r = j then (1 : ℝ) else 0) + if r = k then 1 else 0) ^ 2 = 0 :=
    Finset.sum_eq_zero fun r hr ↦ by
      have hrk : r ≠ k := (Finset.mem_erase.mp hr).1
      have hrj : r ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      simp [hrj, hrk]
  simp [hjk, hjk.symm, hrest]
  norm_num

private lemma vecL2NormSq_single_sub {p : ℕ} {j k : Fin p} (hjk : j ≠ k) :
    vecL2NormSq (Pi.single j (1 : ℝ) - Pi.single k (1 : ℝ)) = 2 := by
  classical
  simp only [vecL2NormSq_def, Pi.sub_apply, Pi.single_apply]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase (Finset.univ.erase j) _
      (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩)]
  have hrest : ∑ r ∈ (Finset.univ.erase j).erase k,
      ((if r = j then (1 : ℝ) else 0) - if r = k then 1 else 0) ^ 2 = 0 :=
    Finset.sum_eq_zero fun r hr ↦ by
      have hrk : r ≠ k := (Finset.mem_erase.mp hr).1
      have hrj : r ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      simp [hrj, hrk]
  simp [hjk, hjk.symm, hrest]
  norm_num

/-- **Order-$2$ RIP polarization to empirical Gram coherence**: if $n \ge 1$ and
$(\sqrt{n})^{-1} G$ satisfies the Restricted Isometry Property of order $2$ with constant $\delta$,
then the empirical Gram matrix $\widehat{\Sigma} = \frac{1}{n} G^\top G$ satisfies
$|\widehat{\Sigma}_{j, j} - 1| \le \delta$ for all $j$ and $|\widehat{\Sigma}_{j, k}| \le \delta$
for all $j \ne k$. -/
theorem IsRestrictedIsometry.empiricalGram_coherence_of_inv_sqrt_smul {n p : ℕ} (hn : 1 ≤ n)
    {G : Matrix (Fin n) (Fin p) ℝ} {δ : ℝ}
    (hRIP : (((Real.sqrt (n : ℝ))⁻¹ • G).IsRestrictedIsometry 2 δ)) :
    (∀ j : Fin p, |empiricalGram G j j - 1| ≤ δ) ∧
      ∀ j k : Fin p, j ≠ k → |empiricalGram G j k| ≤ δ := by
  have hRIP' := (Matrix.isRestrictedIsometry_iff.mp hRIP).2
  refine ⟨fun j ↦ ?_, fun j k hjk ↦ ?_⟩
  · have h := hRIP' _ (isSparseVec_two_single j)
    rw [← designNormSq_eq_vecL2NormSq_inv_sqrt_smul hn,
      ← empiricalGram_diag_eq_designNormSq_single, vecL2NormSq_single, mul_one, mul_one] at h
    exact abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
  · have hadd := hRIP' _ (isSparseVec_two_single_add j k)
    have hsub := hRIP' _ (isSparseVec_two_single_sub j k)
    rw [← designNormSq_eq_vecL2NormSq_inv_sqrt_smul hn, vecL2NormSq_single_add hjk] at hadd
    rw [← designNormSq_eq_vecL2NormSq_inv_sqrt_smul hn, vecL2NormSq_single_sub hjk] at hsub
    rw [empiricalGram_offDiag_eq_quarter_sub_designNormSq, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have hdiff : |designNormSq G (Pi.single j 1 + Pi.single k 1) -
        designNormSq G (Pi.single j 1 - Pi.single k 1)| ≤ 4 * δ :=
      abs_le.mpr ⟨by linarith [hadd.1, hsub.2], by linarith [hadd.2, hsub.1]⟩
    linarith

/-- **Order-$2$ RIP polarization to `PaperLib.Matrix.HasBoundedMutualCoherence` on
`columnNormalize`**: if $n \ge 1$, $0 \le \mu \le 2$, and $(\sqrt{n})^{-1} G$ satisfies
`IsRestrictedIsometry 2 (μ / 3)`, then `HasBoundedMutualCoherence G.columnNormalize μ` (and
equivalently `HasBoundedMutualCoherence (((Real.sqrt n)⁻¹ • G).columnNormalize) μ`). -/
theorem IsRestrictedIsometry.columnNormalize_hasBoundedMutualCoherence_of_inv_sqrt_smul
    {n p : ℕ} (hn : 1 ≤ n) {G : Matrix (Fin n) (Fin p) ℝ} {μ : ℝ}
    (hμ0 : 0 ≤ μ) (hμ2 : μ ≤ 2)
    (hRIP : (((Real.sqrt (n : ℝ))⁻¹ • G).IsRestrictedIsometry 2 (μ / 3))) :
    HasBoundedMutualCoherence G.columnNormalize μ :=
  let ⟨hdiag, hoff⟩ := hRIP.empiricalGram_coherence_of_inv_sqrt_smul hn
  columnNormalize_hasBoundedMutualCoherence hμ0 hμ2 hdiag hoff

end ColumnNormalizeAndPolarization

end Matrix

/-! ### 3. High-Probability Gaussian Mutual Coherence and Lasso Sign Consistency -/

namespace ProbabilityTheory

section GaussianMutualCoherence

private lemma one_le_n_of_log_two_bound {n p : ℕ} (hp : 2 ≤ p) {c : ℝ} (hc : 0 < c)
    (hn : c * (2 : ℝ) * Real.log (Real.exp 1 * (p : ℝ) / (2 : ℝ)) ≤ (n : ℝ)) : 1 ≤ n := by
  have hlog : 1 ≤ Real.log (Real.exp 1 * (p : ℝ) / (2 : ℝ)) := by
    conv_lhs => rw [← Real.log_exp 1]
    refine Real.log_le_log (Real.exp_pos 1) ?_
    rw [le_div_iff₀ (by norm_num)]
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp
    exact mul_le_mul_of_nonneg_left hp2 (Real.exp_nonneg 1)
  have hpos : (0 : ℝ) < (n : ℝ) := by
    have : (0 : ℝ) < c * (2 : ℝ) * Real.log (Real.exp 1 * (p : ℝ) / (2 : ℝ)) := by positivity
    linarith
  exact Nat.succ_le_of_lt (Nat.cast_pos.mp hpos)

/-- **High-probability empirical Gram coherence for standard Gaussian matrices**: if $p \ge 2$,
$0 < \mu \le 3 / 4$, and
$$n \ge \frac{2304}{\mu^2}\, 2 \log\!\left(\frac{e p}{2}\right),$$
then under `MeasureTheory.stdGaussianMatrixMeasure n p`, the unnormalized Gram matrix
$\widehat{\Sigma} = \frac{1}{n} G^\top G$ fails $|\widehat{\Sigma}_{j, j} - 1| \le \mu$ or
$\max_{j \ne k} |\widehat{\Sigma}_{j, k}| \le \mu$ with probability at most
$2 \exp\!\left(-\frac{\mu^2}{256} n\right)$. -/
theorem stdGaussianMatrixMeasure_empiricalGram_coherence_tail {n p : ℕ}
    (hp : 2 ≤ p) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 3 / 4)
    (hn : (2304 / μ ^ 2) * (2 : ℝ) * Real.log (Real.exp 1 * (p : ℝ) / (2 : ℝ)) ≤ (n : ℝ)) :
    (stdGaussianMatrixMeasure n p).real
        {G : Matrix (Fin n) (Fin p) ℝ |
          ¬ ((∀ j : Fin p, |PaperLib.Matrix.empiricalGram G j j - 1| ≤ μ) ∧
            ∀ j k : Fin p, j ≠ k → |PaperLib.Matrix.empiricalGram G j k| ≤ μ)} ≤
      2 * Real.exp (-(μ ^ 2 / 256) * (n : ℝ)) := by
  have hn1 : 1 ≤ n := one_le_n_of_log_two_bound hp (by positivity) hn
  have hsub :
      {G : Matrix (Fin n) (Fin p) ℝ |
        ¬ ((∀ j : Fin p, |PaperLib.Matrix.empiricalGram G j j - 1| ≤ μ) ∧
          ∀ j k : Fin p, j ≠ k → |PaperLib.Matrix.empiricalGram G j k| ≤ μ)} ⊆
      {G : Matrix (Fin n) (Fin p) ℝ |
        ¬ (((Real.sqrt (n : ℝ))⁻¹ • G).IsRestrictedIsometry 2 μ)} := fun G hG hrip ↦
    hG (hrip.empiricalGram_coherence_of_inv_sqrt_smul hn1)
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans
    (stdGaussianMatrixMeasure_isRestrictedIsometry_tail (by norm_num) hp hμ0 hμ1 hn)

/-- **High-probability bounded mutual coherence for column-normalized Gaussian designs**: if
$p \ge 2$, $0 < \mu \le 3 / 4$, and
$$n \ge \frac{2304}{(\mu / 3)^2}\, 2 \log\!\left(\frac{e p}{2}\right),$$
then under `MeasureTheory.stdGaussianMatrixMeasure n p`, the column-normalized design
`G.columnNormalize` (which coincides with `(((Real.sqrt n)⁻¹ • G).columnNormalize)`) fails
`PaperLib.Matrix.HasBoundedMutualCoherence μ` with probability at most
$2 \exp\!\left(-\frac{(\mu / 3)^2}{256} n\right)$. -/
theorem stdGaussianMatrixMeasure_hasBoundedMutualCoherence_tail {n p : ℕ}
    (hp : 2 ≤ p) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 3 / 4)
    (hn : (2304 / (μ / 3) ^ 2) * (2 : ℝ) *
      Real.log (Real.exp 1 * (p : ℝ) / (2 : ℝ)) ≤ (n : ℝ)) :
    (stdGaussianMatrixMeasure n p).real
        {G : Matrix (Fin n) (Fin p) ℝ |
          ¬ PaperLib.Matrix.HasBoundedMutualCoherence G.columnNormalize μ} ≤
      2 * Real.exp (-((μ / 3) ^ 2 / 256) * (n : ℝ)) := by
  have hn1 : 1 ≤ n := one_le_n_of_log_two_bound hp (by positivity) hn
  have hsub :
      {G : Matrix (Fin n) (Fin p) ℝ |
        ¬ PaperLib.Matrix.HasBoundedMutualCoherence G.columnNormalize μ} ⊆
      {G : Matrix (Fin n) (Fin p) ℝ |
        ¬ (((Real.sqrt (n : ℝ))⁻¹ • G).IsRestrictedIsometry 2 (μ / 3))} := fun G hG hrip ↦
    hG (hrip.columnNormalize_hasBoundedMutualCoherence_of_inv_sqrt_smul hn1 hμ0.le (by linarith))
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans
    (stdGaussianMatrixMeasure_isRestrictedIsometry_tail (by norm_num) hp
      (by positivity) (by linarith) hn)

/-- **Combined high-probability Gaussian Lasso $\ell_\infty$ and sign-consistency theorem**:
under `MeasureTheory.stdGaussianMatrixMeasure n p` with $p \ge 2$, $0 < \mu \le 3 / 4$,
$24 |S| \mu \le 1$, $n \ge \frac{2304}{(\mu / 3)^2} \cdot 2 \log(e p / 2)$, $\lambda > 0$,
$\theta^*$ supported on $S$, and $|\theta^*_j| > 2\lambda$ for all $j \in S$, outside an event of
probability at most $2 \exp\!\left(-\frac{(\mu / 3)^2}{256} n\right)$, every noise vector
$w \in \mathbb{R}^n$ obeying $\|\frac{1}{n} X_{\mathrm{col}}^\top w\|_\infty \le \lambda / 2$ and
every Lasso minimizer $\hat{\theta}$ for $(X_{\mathrm{col}}, X_{\mathrm{col}}\theta^* + w, \lambda)$
simultaneously satisfy $\|\hat{\theta} - \theta^*\|_\infty \le 2\lambda$,
$\mathrm{sign}(\hat{\theta}_j) = \mathrm{sign}(\theta^*_j)$ for all $j$, and
$\{j : \hat{\theta}_j \ne 0\} = S$. -/
theorem stdGaussianMatrixMeasure_lasso_sign_consistency_tail {n p : ℕ}
    (hp : 2 ≤ p) (S : Finset (Fin p)) (θStar : Fin p → ℝ) {lam μ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 3 / 4) (hμS : 24 * (S.card : ℝ) * μ ≤ 1)
    (hn : (2304 / (μ / 3) ^ 2) * (2 : ℝ) *
      Real.log (Real.exp 1 * (p : ℝ) / (2 : ℝ)) ≤ (n : ℝ))
    (hlam : 0 < lam) (hS : ∀ j ∉ S, θStar j = 0)
    (hBetaMin : ∀ j ∈ S, 2 * lam < |θStar j|) :
    (stdGaussianMatrixMeasure n p).real
        {G : Matrix (Fin n) (Fin p) ℝ |
          ¬ ∀ (w : Fin n → ℝ) (θHat : Fin p → ℝ),
            (∀ j : Fin p,
              |(1 / (n : ℝ)) * ∑ i : Fin n, w i * G.columnNormalize i j| ≤ lam / 2) →
            PaperLib.Matrix.IsLassoMinimizer G.columnNormalize
              (G.columnNormalize.mulVec θStar + w) lam θHat →
              (∀ j : Fin p, |θHat j - θStar j| ≤ 2 * lam) ∧
              (∀ j : Fin p, Real.sign (θHat j) = Real.sign (θStar j)) ∧
              {j : Fin p | θHat j ≠ 0} = (S : Set (Fin p))} ≤
      2 * Real.exp (-((μ / 3) ^ 2 / 256) * (n : ℝ)) := by
  have hn1 : 1 ≤ n := one_le_n_of_log_two_bound hp (by positivity) hn
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn1
  have hsub :
      {G : Matrix (Fin n) (Fin p) ℝ |
        ¬ ∀ (w : Fin n → ℝ) (θHat : Fin p → ℝ),
          (∀ j : Fin p,
            |(1 / (n : ℝ)) * ∑ i : Fin n, w i * G.columnNormalize i j| ≤ lam / 2) →
          PaperLib.Matrix.IsLassoMinimizer G.columnNormalize
            (G.columnNormalize.mulVec θStar + w) lam θHat →
            (∀ j : Fin p, |θHat j - θStar j| ≤ 2 * lam) ∧
            (∀ j : Fin p, Real.sign (θHat j) = Real.sign (θStar j)) ∧
            {j : Fin p | θHat j ≠ 0} = (S : Set (Fin p))} ⊆
      {G : Matrix (Fin n) (Fin p) ℝ |
        ¬ PaperLib.Matrix.HasBoundedMutualCoherence G.columnNormalize μ} := by
    intro G hG hCoh
    apply hG
    intro w θHat hDual hMin
    have hDual' : ∀ j : Fin p,
        |(1 / (Fintype.card (Fin n) : ℝ)) * ∑ i : Fin n, w i * G.columnNormalize i j| ≤
          lam / 2 := by
      simpa only [Fintype.card_fin] using hDual
    obtain ⟨hsign, hsupp⟩ :=
      Matrix.IsLassoMinimizer.sign_eq_and_support_eq_of_hasBoundedMutualCoherence
        hCoh hlam hS hDual' hμS hBetaMin hMin
    exact ⟨fun j ↦ Matrix.IsLassoMinimizer.abs_sub_le_two_mul_of_hasBoundedMutualCoherence
      hCoh hlam hS hDual' hμS hMin j, hsign, hsupp⟩
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans
    (stdGaussianMatrixMeasure_hasBoundedMutualCoherence_tail hp hμ0 hμ1 hn)

end GaussianMutualCoherence

end ProbabilityTheory

/-! ### 4. Concrete `Fin 2 × Fin 2` Non-Vacuity Witness -/

namespace Matrix

open PaperLib.Matrix

section ConcreteWitness

/-- **Concrete `Fin 2 × Fin 2` Lasso sign-consistency witness**: on `PaperLib.Matrix.hadamardTwo`
($\mu = 0$), with active support $S = \{0\}$, sparse signal $\theta^* = (1, 0)^\top$, noise
$w = (1, 1)^\top$, and $\lambda = 1$ ($y = H_2 \theta^* + w = (2, 2)^\top$), the global Lasso
minimizer $\hat{\theta} = (1, 0)^\top$ achieves $\|\hat{\theta} - \theta^*\|_\infty \le 2$, exact
coordinatewise sign agreement, and exact support recovery $\{0\}$. -/
theorem hadamardTwo_lasso_sign_consistency_witness :
    HasBoundedMutualCoherence hadamardTwo 0 ∧
    IsLassoMinimizer hadamardTwo
      (hadamardTwo.mulVec (![1, 0] : Fin 2 → ℝ) + (![1, 1] : Fin 2 → ℝ)) 1 ![1, 0] ∧
    (∀ j : Fin 2, |(![1, 0] : Fin 2 → ℝ) j - (![1, 0] : Fin 2 → ℝ) j| ≤ 2 * 1) ∧
    (∀ j : Fin 2,
      Real.sign ((![1, 0] : Fin 2 → ℝ) j) = Real.sign ((![1, 0] : Fin 2 → ℝ) j)) ∧
    {j : Fin 2 | (![1, 0] : Fin 2 → ℝ) j ≠ 0} = (({0} : Finset (Fin 2)) : Set (Fin 2)) := by
  have hy : hadamardTwo.mulVec (![1, 0] : Fin 2 → ℝ) + (![1, 1] : Fin 2 → ℝ) = fun _ ↦ 2 := by
    ext i
    fin_cases i <;> simp [hadamardTwo_def, Matrix.vecHead] <;> norm_num
  refine ⟨hadamardTwo_hasBoundedMutualCoherence_zero, ?_, fun j ↦ by simp, fun _ ↦ rfl, ?_⟩
  · rw [hy]
    exact hadamardTwo_isLassoMinimizer
  · ext j
    fin_cases j <;> simp

end ConcreteWitness

end Matrix
