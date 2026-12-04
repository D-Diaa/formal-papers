/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.RayleighBound
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.Order.Chebyshev
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Bounded-Covariance Resilience and Spectral Subset Trimming in Euclidean Space

This module develops finite-sample empirical covariance matrices, directional variance bounds via
top eigenvalues, subset-resilience inequalities, and deterministic dimension-free robust mean
estimation under bounded second-moment / spectral covariance assumptions on
`EuclideanSpace ℝ (Fin d)`:

1. **Subset means and empirical covariance matrices**:
   `ProbabilityTheory.subsetVecMean r S` computes `(1 / S.card) • ∑ i ∈ S, r i` over a
   subset `S : Finset (Fin N)` of vectors `r : Fin N → EuclideanSpace ℝ (Fin d)`, satisfying
   exact centering `∑ i ∈ S, (r i - subsetVecMean r S) = 0` for nonempty `S`
   (`ProbabilityTheory.sum_sub_subsetVecMean_eq_zero`). Its empirical covariance matrix
   `ProbabilityTheory.empCovMatrix r S` is real symmetric
   (`ProbabilityTheory.isHermitian_empCovMatrix`) and positive semidefinite
   (`ProbabilityTheory.posSemidef_empCovMatrix`), with quadratic form
   `⟪v, (empCovMatrix r S).toEuclideanLin v⟫_ℝ = (1 / S.card) * ∑ i ∈ S, ⟪r i - μ_S, v⟫_ℝ ^ 2`
   (`ProbabilityTheory.inner_toEuclideanLin_empCovMatrix`).
2. **Spectral covariance bounds and resilience**:
   For `0 < d`, bounding the largest eigenvalue `λ_max(empCovMatrix r S) ≤ σ ^ 2` is equivalent
   to the directional variance bound
   `(1 / S.card) * ∑ i ∈ S, ⟪r i - μ_S, v⟫_ℝ ^ 2 ≤ σ ^ 2 * ‖v‖ ^ 2`
   (`ProbabilityTheory.avg_inner_sq_le_of_eigenvalues₀_zero_le`,
   `ProbabilityTheory.eigenvalues₀_zero_empCovMatrix_le_of_forall_inner_le`), and holds
   automatically with `σ = R₀` whenever every `i ∈ S` satisfies `‖r i - μ_S‖ ≤ R₀`
   (`ProbabilityTheory.eigenvalues₀_zero_empCovMatrix_le_of_norm_sub_le`). By Cauchy–Schwarz, any
   nonempty subset `T ⊆ S` obeys the resilience bound
   `‖μ_T - μ_S‖ ≤ (√((S \ T).card * S.card) / T.card) * σ`
   (`ProbabilityTheory.norm_subsetVecMean_sub_subsetVecMean_le`).
3. **Dimension-free bounded-covariance robust mean estimation**:
   `ProbabilityTheory.covTrimmedSubset r α` selects a nonempty subset `S` of size at least
   `(1 - α) * N` minimizing `λ_max(empCovMatrix r S)` (requiring no knowledge of the clean
   subset `H`), and `ProbabilityTheory.covTrimmedMean r α` outputs
   `subsetVecMean r (covTrimmedSubset r α)`. Whenever `0 ≤ α < 1 / 2`, `H` has size at
   least `(1 - α) * N`, and `λ_max(empCovMatrix r H) ≤ σ ^ 2`, we obtain the dimension-free
   bound `‖covTrimmedMean r α - subsetVecMean r H‖ ≤ (2 * √α / (1 - 2 * α)) * σ`
   (`ProbabilityTheory.norm_covTrimmedMean_sub_mean_le`), specializing for `0 ≤ α < 1 / 4` to
   `4 * σ * √α` (`ProbabilityTheory.norm_covTrimmedMean_sub_mean_le_four`).
4. **Non-vacuity and `α = 1 / 2` breakdown sharpness**:
   `ProbabilityTheory.covTrimmedMean_witness` exhibits explicit recovery on a `Fin 5` sample in
   `EuclideanSpace ℝ (Fin 2)`, while `ProbabilityTheory.covTrimmedMean_sharpness_half` shows
   that no estimator oblivious to `H` can guarantee finite error at `α = 1 / 2` even when
   `σ = 0`.

## Main declarations

- `ProbabilityTheory.subsetVecMean`, `ProbabilityTheory.subsetVecMean_def`,
  `ProbabilityTheory.subsetVecMean_empty`,
  `ProbabilityTheory.sum_sub_subsetVecMean_eq_zero`,
  `ProbabilityTheory.norm_subsetVecMean_sub_le_of_mem_le`: subset empirical mean and
  centering.
- `ProbabilityTheory.empCovMatrix`, `ProbabilityTheory.empCovMatrix_def`,
  `ProbabilityTheory.empCovMatrix_apply`, `ProbabilityTheory.isHermitian_empCovMatrix`,
  `ProbabilityTheory.posSemidef_empCovMatrix`,
  `ProbabilityTheory.inner_toEuclideanLin_empCovMatrix`: empirical covariance matrix and
  Rayleigh quadratic form identity.
- `ProbabilityTheory.avg_inner_sq_le_of_eigenvalues₀_zero_le`,
  `ProbabilityTheory.eigenvalues₀_zero_empCovMatrix_le_of_forall_inner_le`,
  `ProbabilityTheory.eigenvalues₀_zero_empCovMatrix_le_of_norm_sub_le`,
  `ProbabilityTheory.norm_subsetVecMean_sub_subsetVecMean_le`: spectral variance and
  resilience inequalities.
- `ProbabilityTheory.covTrimmedSubset`, `ProbabilityTheory.covTrimmedSubset_def`,
  `ProbabilityTheory.covTrimmedMean`, `ProbabilityTheory.covTrimmedMean_def`,
  `ProbabilityTheory.norm_covTrimmedMean_sub_mean_le`,
  `ProbabilityTheory.norm_covTrimmedMean_sub_mean_le_four`: deterministic spectral-variance
  trimmed mean and dimension-free `O(σ √α)` error bounds.
- `ProbabilityTheory.covTrimmedMean_witness`,
  `ProbabilityTheory.covTrimmedMean_sharpness_half`: non-vacuity witness and `α = 1 / 2`
  breakdown sharpness.
-/

public section

open scoped InnerProductSpace Matrix

namespace ProbabilityTheory

section SubsetMeanAndCovariance

/-- Empirical arithmetic mean `(1 / S.card) • ∑ i ∈ S, r i` over a finite subset `S` of sample
indices, defaulting to `0` when `S = ∅`. -/
@[expose] noncomputable def subsetVecMean {N d : ℕ}
    (r : Fin N → EuclideanSpace ℝ (Fin d)) (S : Finset (Fin N)) : EuclideanSpace ℝ (Fin d) :=
  (1 / (S.card : ℝ)) • ∑ i ∈ S, r i

/-- Definitional unfolding of `ProbabilityTheory.subsetVecMean`. -/
lemma subsetVecMean_def {N d : ℕ} (r : Fin N → EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin N)) :
    subsetVecMean r S = (1 / (S.card : ℝ)) • ∑ i ∈ S, r i :=
  rfl

/-- The subset sample mean over the empty set is `0`. -/
@[simp, grind =]
lemma subsetVecMean_empty {N d : ℕ} (r : Fin N → EuclideanSpace ℝ (Fin d)) :
    subsetVecMean r ∅ = 0 := by
  simp [subsetVecMean_def]

/-- Centering identity: for any nonempty subset `S`, the centered deviations `r i - μ_S` sum to
zero over `S`. -/
theorem sum_sub_subsetVecMean_eq_zero {N d : ℕ} (r : Fin N → EuclideanSpace ℝ (Fin d))
    {S : Finset (Fin N)} (hS : S.Nonempty) :
    ∑ i ∈ S, (r i - subsetVecMean r S) = 0 := by
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, subsetVecMean_def, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, mul_one_div_cancel hcard, one_smul, sub_self]

/-- Diameter transfer for `subsetVecMean`: if every observation in nonempty `S` lies within
Euclidean distance `R` of `c`, then `‖subsetVecMean r S - c‖ ≤ R`. -/
theorem norm_subsetVecMean_sub_le_of_mem_le {N d : ℕ} {r : Fin N → EuclideanSpace ℝ (Fin d)}
    {S : Finset (Fin N)} (hS : S.Nonempty) {c : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    (hR : ∀ i ∈ S, ‖r i - c‖ ≤ R) :
    ‖subsetVecMean r S - c‖ ≤ R := by
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hcard_ne : (S.card : ℝ) ≠ 0 := hcard_pos.ne'
  have hdiff : subsetVecMean r S - c = (1 / (S.card : ℝ)) • ∑ i ∈ S, (r i - c) := by
    rw [subsetVecMean_def, Finset.sum_sub_distrib, Finset.sum_const, smul_sub,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, one_div_mul_cancel hcard_ne, one_smul]
  rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc
    (1 / (S.card : ℝ)) * ‖∑ i ∈ S, (r i - c)‖
      ≤ (1 / (S.card : ℝ)) * ∑ i ∈ S, ‖r i - c‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (1 / (S.card : ℝ)) * ∑ _i ∈ S, R :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ hR i hi) (by positivity)
    _ = R := by
        rw [Finset.sum_const, nsmul_eq_mul, one_div, inv_mul_cancel_left₀ hcard_ne]

/-- Empirical covariance matrix `(1 / S.card) • ∑ i ∈ S, (r i - μ_S) (r i - μ_S)ᵀ` of the
sub-sample indexed by `S : Finset (Fin N)` in `EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def empCovMatrix {N d : ℕ} (r : Fin N → EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin N)) : Matrix (Fin d) (Fin d) ℝ :=
  (1 / (S.card : ℝ)) • ∑ i ∈ S,
    Matrix.of fun a b : Fin d ↦
      (r i - subsetVecMean r S) a * (r i - subsetVecMean r S) b

/-- Definitional unfolding of `ProbabilityTheory.empCovMatrix`. -/
lemma empCovMatrix_def {N d : ℕ} (r : Fin N → EuclideanSpace ℝ (Fin d)) (S : Finset (Fin N)) :
    empCovMatrix r S = (1 / (S.card : ℝ)) • ∑ i ∈ S,
      Matrix.of fun a b : Fin d ↦
        (r i - subsetVecMean r S) a * (r i - subsetVecMean r S) b :=
  rfl

/-- Entrywise evaluation of `ProbabilityTheory.empCovMatrix`. -/
@[simp, grind =]
lemma empCovMatrix_apply {N d : ℕ} (r : Fin N → EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin N)) (a b : Fin d) :
    empCovMatrix r S a b =
      (1 / (S.card : ℝ)) *
        ∑ i ∈ S, (r i - subsetVecMean r S) a * (r i - subsetVecMean r S) b := by
  simp [empCovMatrix_def, Matrix.sum_apply]

/-- Every empirical covariance matrix `ProbabilityTheory.empCovMatrix r S` is real symmetric
(`Matrix.IsHermitian`). -/
theorem isHermitian_empCovMatrix {N d : ℕ} (r : Fin N → EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin N)) : (empCovMatrix r S).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, star_trivial, empCovMatrix_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Quadratic form identity: `⟪v, (empCovMatrix r S).toEuclideanLin v⟫_ℝ` equals the empirical
directional second moment `(1 / S.card) * ∑ i ∈ S, ⟪r i - subsetVecMean r S, v⟫_ℝ ^ 2`. -/
theorem inner_toEuclideanLin_empCovMatrix {N d : ℕ} (r : Fin N → EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin N)) (v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, (empCovMatrix r S).toEuclideanLin v⟫_ℝ =
      (1 / (S.card : ℝ)) * ∑ i ∈ S, ⟪r i - subsetVecMean r S, v⟫_ℝ ^ 2 := by
  let μ := subsetVecMean r S
  have hinner_lhs :
      ⟪v, (empCovMatrix r S).toEuclideanLin v⟫_ℝ =
        ∑ a : Fin d, v a * ((empCovMatrix r S).toEuclideanLin v) a := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  rw [hinner_lhs]
  have hlin : ∀ a : Fin d,
      ((empCovMatrix r S).toEuclideanLin v) a =
        (1 / (S.card : ℝ)) * ∑ i ∈ S, (r i - μ) a * ⟪r i - μ, v⟫_ℝ := by
    intro a
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      empCovMatrix_apply, μ]
    have hswap : ∀ i ∈ S, (r i - μ) a * ⟪r i - μ, v⟫_ℝ =
        ∑ b : Fin d, ((r i - μ) a * (r i - μ) b) * v b := fun i _ ↦ by
      have hid : ⟪r i - μ, v⟫_ℝ = ∑ b : Fin d, (r i - μ) b * v b := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, mul_comm]
      rw [hid, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      ring
    calc
      ∑ b : Fin d, ((1 / (S.card : ℝ)) * ∑ i ∈ S, (r i - μ) a * (r i - μ) b) * v.ofLp b
        = ∑ b : Fin d,
            (1 / (S.card : ℝ)) * ∑ i ∈ S, ((r i - μ) a * (r i - μ) b) * v.ofLp b := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [mul_assoc, Finset.sum_mul]
      _ = (1 / (S.card : ℝ)) *
            ∑ b : Fin d, ∑ i ∈ S, ((r i - μ) a * (r i - μ) b) * v.ofLp b := by
          rw [← Finset.mul_sum]
      _ = (1 / (S.card : ℝ)) *
            ∑ i ∈ S, ∑ b : Fin d, ((r i - μ) a * (r i - μ) b) * v.ofLp b := by
          rw [Finset.sum_comm]
      _ = (1 / (S.card : ℝ)) * ∑ i ∈ S, (r i - μ) a * ⟪r i - μ, v⟫_ℝ := by
          congr 1
          exact Finset.sum_congr rfl fun i hi ↦ (hswap i hi).symm
  simp_rw [hlin]
  have hpull :
      ∑ a : Fin d, v a * ((1 / (S.card : ℝ)) * ∑ i ∈ S, (r i - μ) a * ⟪r i - μ, v⟫_ℝ) =
        (1 / (S.card : ℝ)) *
          ∑ i ∈ S, (∑ a : Fin d, (r i - μ) a * v a) * ⟪r i - μ, v⟫_ℝ := by
    calc
      ∑ a : Fin d, v a * ((1 / (S.card : ℝ)) * ∑ i ∈ S, (r i - μ) a * ⟪r i - μ, v⟫_ℝ)
        = (1 / (S.card : ℝ)) * ∑ a : Fin d, ∑ i ∈ S, v a * ((r i - μ) a * ⟪r i - μ, v⟫_ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [← mul_assoc, mul_comm (v a) (1 / (S.card : ℝ)), mul_assoc, Finset.mul_sum]
      _ = (1 / (S.card : ℝ)) * ∑ i ∈ S, ∑ a : Fin d, (r i - μ) a * v a * ⟪r i - μ, v⟫_ℝ := by
          rw [Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
      _ = (1 / (S.card : ℝ)) *
            ∑ i ∈ S, (∑ a : Fin d, (r i - μ) a * v a) * ⟪r i - μ, v⟫_ℝ := by
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_mul]
  rw [hpull]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hid : ∑ a : Fin d, (r i - μ) a * v a = ⟪r i - μ, v⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  rw [hid, sq]

/-- Every empirical covariance matrix `ProbabilityTheory.empCovMatrix r S` is positive
semidefinite (`Matrix.PosSemidef`). -/
theorem posSemidef_empCovMatrix {N d : ℕ} (r : Fin N → EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin N)) : (empCovMatrix r S).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_empCovMatrix r S) fun x ↦ ?_
  let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
  have hinner :
      star x ⬝ᵥ ((empCovMatrix r S) *ᵥ x) = ⟪v, (empCovMatrix r S).toEuclideanLin v⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [v, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, star_trivial,
      WithLp.ofLp_toLp]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hinner, inner_toEuclideanLin_empCovMatrix]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

end SubsetMeanAndCovariance

section SpectralBoundsAndResilience

/-- Top-eigenvalue bound implies uniform directional variance bound: if `0 < d` and
`λ_max(empCovMatrix r S) ≤ C`, then `(1 / S.card) * ∑ i ∈ S, ⟪r i - μ_S, v⟫_ℝ ^ 2 ≤ C * ‖v‖ ^ 2`
for all `v : EuclideanSpace ℝ (Fin d)`. -/
theorem avg_inner_sq_le_of_eigenvalues₀_zero_le {N d : ℕ} (hd : 0 < d)
    {r : Fin N → EuclideanSpace ℝ (Fin d)} {S : Finset (Fin N)} {C : ℝ}
    (heig : (isHermitian_empCovMatrix r S).eigenvalues₀ ⟨0, by simp [hd]⟩ ≤ C)
    (v : EuclideanSpace ℝ (Fin d)) :
    (1 / (S.card : ℝ)) * ∑ i ∈ S, ⟪r i - subsetVecMean r S, v⟫_ℝ ^ 2 ≤ C * ‖v‖ ^ 2 := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hray :=
    (isHermitian_empCovMatrix r S).inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq v
  rw [inner_toEuclideanLin_empCovMatrix] at hray
  have heig' : (isHermitian_empCovMatrix r S).eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ C := by
    convert heig using 2
  exact hray.trans (mul_le_mul_of_nonneg_right heig' (sq_nonneg _))

/-- Uniform directional variance bound implies top-eigenvalue bound: if `0 < d` and
`(1 / S.card) * ∑ i ∈ S, ⟪r i - μ_S, v⟫_ℝ ^ 2 ≤ C * ‖v‖ ^ 2` for all `v`, then
`λ_max(empCovMatrix r S) ≤ C`. -/
theorem eigenvalues₀_zero_empCovMatrix_le_of_forall_inner_le {N d : ℕ} (hd : 0 < d)
    {r : Fin N → EuclideanSpace ℝ (Fin d)} {S : Finset (Fin N)} {C : ℝ}
    (hvar : ∀ v : EuclideanSpace ℝ (Fin d),
      (1 / (S.card : ℝ)) * ∑ i ∈ S, ⟪r i - subsetVecMean r S, v⟫_ℝ ^ 2 ≤ C * ‖v‖ ^ 2) :
    (isHermitian_empCovMatrix r S).eigenvalues₀ ⟨0, by simp [hd]⟩ ≤ C := by
  let hB := isHermitian_empCovMatrix r S
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  let k₀ : Fin (Fintype.card (Fin d)) := ⟨0, by simp [hd]⟩
  let u : EuclideanSpace ℝ (Fin d) := b k₀
  have hu_norm : ‖u‖ = 1 := b.orthonormal.1 k₀
  have heig_vec : (empCovMatrix r S).toEuclideanLin u = hB.eigenvalues₀ k₀ • u :=
    hT.apply_eigenvectorBasis finrank_euclideanSpace k₀
  have hquad : ⟪u, (empCovMatrix r S).toEuclideanLin u⟫_ℝ = hB.eigenvalues₀ k₀ := by
    rw [heig_vec, real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]
  have hle := hvar u
  rw [← inner_toEuclideanLin_empCovMatrix, hquad, hu_norm, one_pow, mul_one] at hle
  exact hle

/-- Radius-to-spectral-covariance bound: if `0 < d` and every observation in `S` lies within
Euclidean distance `R₀` of `subsetVecMean r S`, then `λ_max(empCovMatrix r S) ≤ R₀ ^ 2`. -/
theorem eigenvalues₀_zero_empCovMatrix_le_of_norm_sub_le {N d : ℕ} (hd : 0 < d)
    {r : Fin N → EuclideanSpace ℝ (Fin d)} {S : Finset (Fin N)} {R₀ : ℝ}
    (hS : ∀ i ∈ S, ‖r i - subsetVecMean r S‖ ≤ R₀) :
    (isHermitian_empCovMatrix r S).eigenvalues₀ ⟨0, by simp [hd]⟩ ≤ R₀ ^ 2 := by
  refine eigenvalues₀_zero_empCovMatrix_le_of_forall_inner_le hd fun v ↦ ?_
  by_cases hSne : S.Nonempty
  · have hsum : ∑ i ∈ S, ⟪r i - subsetVecMean r S, v⟫_ℝ ^ 2 ≤
        ∑ _i ∈ S, (R₀ ^ 2 * ‖v‖ ^ 2) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hcs : |⟪r i - subsetVecMean r S, v⟫_ℝ| ≤ R₀ * ‖v‖ :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hS i hi) (norm_nonneg _))
      have hsq : ⟪r i - subsetVecMean r S, v⟫_ℝ ^ 2 ≤ (R₀ * ‖v‖) ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hcs 2
      exact hsq.trans_eq (by ring)
    have hcard_ne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hSne.card_pos.ne'
    calc
      (1 / (S.card : ℝ)) * ∑ i ∈ S, ⟪r i - subsetVecMean r S, v⟫_ℝ ^ 2
        ≤ (1 / (S.card : ℝ)) * ∑ _i ∈ S, (R₀ ^ 2 * ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = R₀ ^ 2 * ‖v‖ ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, one_div, inv_mul_cancel_left₀ hcard_ne]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hSne]
    simp only [Finset.card_empty, Nat.cast_zero, div_zero, Finset.sum_empty, mul_zero]
    exact mul_nonneg (sq_nonneg R₀) (sq_nonneg ‖v‖)

/-- **Subset resilience inequality**: if `T ⊆ S`, `T.Nonempty`, `0 ≤ σ`, and `S` has directional
variance at most `σ ^ 2`, then
`‖subsetVecMean r T - subsetVecMean r S‖ ≤ (√((S \ T).card * S.card) / T.card) * σ`. -/
theorem norm_subsetVecMean_sub_subsetVecMean_le {N d : ℕ}
    {r : Fin N → EuclideanSpace ℝ (Fin d)} {S T : Finset (Fin N)} (hTS : T ⊆ S)
    (hT : T.Nonempty) {σ : ℝ} (hσ : 0 ≤ σ)
    (hvar : ∀ v : EuclideanSpace ℝ (Fin d),
      (1 / (S.card : ℝ)) * ∑ i ∈ S, ⟪r i - subsetVecMean r S, v⟫_ℝ ^ 2 ≤ σ ^ 2 * ‖v‖ ^ 2) :
    ‖subsetVecMean r T - subsetVecMean r S‖ ≤
      (Real.sqrt (((S \ T).card : ℝ) * (S.card : ℝ)) / (T.card : ℝ)) * σ := by
  let μS := subsetVecMean r S
  let μT := subsetVecMean r T
  let Δ := μT - μS
  have hS : S.Nonempty := hT.mono hTS
  have hT_pos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hT.card_pos
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  by_cases hΔ : ‖Δ‖ = 0
  · change ‖Δ‖ ≤ _
    rw [hΔ]
    positivity
  have hΔ_pos : 0 < ‖Δ‖ := lt_of_le_of_ne (norm_nonneg Δ) (Ne.symm hΔ)
  have hsum_T : ∑ i ∈ T, (r i - μS) = (T.card : ℝ) • Δ := by
    have hT_ne : (T.card : ℝ) ≠ 0 := hT_pos.ne'
    rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
    change ∑ i ∈ T, r i - (T.card : ℝ) • μS =
      (T.card : ℝ) • ((1 / (T.card : ℝ)) • ∑ i ∈ T, r i - μS)
    rw [smul_sub, smul_smul, mul_one_div_cancel hT_ne, one_smul]
  have hsplit : ∑ i ∈ T, (r i - μS) + ∑ i ∈ S \ T, (r i - μS) = ∑ i ∈ S, (r i - μS) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hTS]
  have hsum_S_zero : ∑ i ∈ S, (r i - μS) = 0 := sum_sub_subsetVecMean_eq_zero r hS
  have hT_neg : (T.card : ℝ) • Δ = - ∑ i ∈ S \ T, (r i - μS) := by
    rw [← hsum_T]
    exact eq_neg_of_add_eq_zero_left (hsplit.trans hsum_S_zero)
  have hinner_eq : (T.card : ℝ) * ‖Δ‖ ^ 2 = - ∑ i ∈ S \ T, ⟪r i - μS, Δ⟫_ℝ := by
    calc
      (T.card : ℝ) * ‖Δ‖ ^ 2 = ⟪(T.card : ℝ) • Δ, Δ⟫_ℝ := by
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
      _ = ⟪- ∑ i ∈ S \ T, (r i - μS), Δ⟫_ℝ := by rw [hT_neg]
      _ = - ∑ i ∈ S \ T, ⟪r i - μS, Δ⟫_ℝ := by rw [inner_neg_left, sum_inner]
  have hcs : ((T.card : ℝ) * ‖Δ‖ ^ 2) ^ 2 ≤
      ((S \ T).card : ℝ) * ∑ i ∈ S \ T, ⟪r i - μS, Δ⟫_ℝ ^ 2 := by
    rw [hinner_eq, neg_sq]
    simpa only [one_mul, mul_one] using
      (sq_sum_le_card_mul_sum_sq (s := S \ T) (f := fun i ↦ ⟪r i - μS, Δ⟫_ℝ))
  have hsub_sum : ∑ i ∈ S \ T, ⟪r i - μS, Δ⟫_ℝ ^ 2 ≤ ∑ i ∈ S, ⟪r i - μS, Δ⟫_ℝ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ ↦ sq_nonneg _
  have hS_sum : ∑ i ∈ S, ⟪r i - μS, Δ⟫_ℝ ^ 2 ≤ (S.card : ℝ) * σ ^ 2 * ‖Δ‖ ^ 2 := by
    have hvarΔ := hvar Δ
    rw [one_div, ← div_eq_inv_mul, div_le_iff₀ hS_pos] at hvarΔ
    linarith
  have hcomb : ((T.card : ℝ) * ‖Δ‖ ^ 2) ^ 2 ≤
      ((S \ T).card : ℝ) * (S.card : ℝ) * σ ^ 2 * ‖Δ‖ ^ 2 := by
    calc
      ((T.card : ℝ) * ‖Δ‖ ^ 2) ^ 2
        ≤ ((S \ T).card : ℝ) * ∑ i ∈ S \ T, ⟪r i - μS, Δ⟫_ℝ ^ 2 := hcs
      _ ≤ ((S \ T).card : ℝ) * ∑ i ∈ S, ⟪r i - μS, Δ⟫_ℝ ^ 2 :=
          mul_le_mul_of_nonneg_left hsub_sum (Nat.cast_nonneg _)
      _ ≤ ((S \ T).card : ℝ) * ((S.card : ℝ) * σ ^ 2 * ‖Δ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hS_sum (Nat.cast_nonneg _)
      _ = ((S \ T).card : ℝ) * (S.card : ℝ) * σ ^ 2 * ‖Δ‖ ^ 2 := by ring
  have hsq_le : ((T.card : ℝ) * ‖Δ‖) ^ 2 ≤ ((S \ T).card : ℝ) * (S.card : ℝ) * σ ^ 2 := by
    have hΔ2_pos : 0 < ‖Δ‖ ^ 2 := sq_pos_of_pos hΔ_pos
    have heq : ((T.card : ℝ) * ‖Δ‖ ^ 2) ^ 2 = ((T.card : ℝ) * ‖Δ‖) ^ 2 * ‖Δ‖ ^ 2 := by ring
    rw [heq] at hcomb
    exact le_of_mul_le_mul_right hcomb hΔ2_pos
  have hsqrt : (T.card : ℝ) * ‖Δ‖ ≤ Real.sqrt (((S \ T).card : ℝ) * (S.card : ℝ)) * σ := by
    have hrhs_eq :
        ((S \ T).card : ℝ) * (S.card : ℝ) * σ ^ 2 =
          (Real.sqrt (((S \ T).card : ℝ) * (S.card : ℝ)) * σ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    rw [hrhs_eq] at hsq_le
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq_le
  calc
    ‖Δ‖ ≤ (Real.sqrt (((S \ T).card : ℝ) * (S.card : ℝ)) * σ) / (T.card : ℝ) :=
      (le_div_iff₀' hT_pos).mpr hsqrt
    _ = (Real.sqrt (((S \ T).card : ℝ) * (S.card : ℝ)) / (T.card : ℝ)) * σ := by
      rw [div_mul_eq_mul_div]

end SpectralBoundsAndResilience

section SpectralSubsetTrimming

/-- Top eigenvalue of `empCovMatrix r S` (`0` when `d = 0`). -/
@[expose] noncomputable def topCovEig {N d : ℕ} (r : Fin N → EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin N)) : ℝ :=
  @dite ℝ (0 < d) (Nat.decLt 0 d)
    (fun hd ↦ (isHermitian_empCovMatrix r S).eigenvalues₀ ⟨0, by simp [hd]⟩)
    (fun _ ↦ 0)

/-- Finite family of nonempty subsets `S : Finset (Fin N)` of size at least `(1 - α) * N`. -/
@[expose] noncomputable def candidateTrimSubsets (N : ℕ) (α : ℝ) : Finset (Finset (Fin N)) :=
  @Finset.filter (Finset (Fin N))
    (fun S ↦ S.Nonempty ∧ (1 - α) * (N : ℝ) ≤ (S.card : ℝ))
    (Classical.decPred _) Finset.univ

/-- Deterministic subset selector for bounded-covariance robust mean estimation: among all nonempty
subsets `S : Finset (Fin N)` of size at least `(1 - α) * N`, selects one minimizing the top
eigenvalue `λ_max(empCovMatrix r S)` (or `∅` if no such subset exists). -/
@[expose] noncomputable def covTrimmedSubset {N d : ℕ} (r : Fin N → EuclideanSpace ℝ (Fin d))
    (α : ℝ) : Finset (Fin N) :=
  @dite (Finset (Fin N)) (candidateTrimSubsets N α).Nonempty (Classical.propDecidable _)
    (fun hℱ ↦ (Finset.exists_min_image (candidateTrimSubsets N α) (topCovEig r) hℱ).choose)
    (fun _ ↦ ∅)

/-- Definitional unfolding of `ProbabilityTheory.covTrimmedSubset`. -/
lemma covTrimmedSubset_def {N d : ℕ} (r : Fin N → EuclideanSpace ℝ (Fin d)) (α : ℝ) :
    covTrimmedSubset r α =
      @dite (Finset (Fin N)) (candidateTrimSubsets N α).Nonempty (Classical.propDecidable _)
        (fun hℱ ↦ (Finset.exists_min_image (candidateTrimSubsets N α) (topCovEig r) hℱ).choose)
        (fun _ ↦ ∅) :=
  rfl

/-- Deterministic dimension-free bounded-covariance robust mean estimator: the sample mean over the
minimum-spectral-covariance `(1 - α) * N`-subset `ProbabilityTheory.covTrimmedSubset r α`. -/
@[expose] noncomputable def covTrimmedMean {N d : ℕ} (r : Fin N → EuclideanSpace ℝ (Fin d))
    (α : ℝ) : EuclideanSpace ℝ (Fin d) :=
  subsetVecMean r (covTrimmedSubset r α)

/-- Definitional unfolding of `ProbabilityTheory.covTrimmedMean`. -/
lemma covTrimmedMean_def {N d : ℕ} (r : Fin N → EuclideanSpace ℝ (Fin d)) (α : ℝ) :
    covTrimmedMean r α = subsetVecMean r (covTrimmedSubset r α) :=
  rfl

/-- **Sharp dimension-free bounded-covariance mean estimation theorem**: for any `0 ≤ α < 1 / 2`,
`0 ≤ σ`, and any unknown clean subset `H : Finset (Fin N)` with `(1 - α) * N ≤ H.card` whose
empirical covariance satisfies `λ_max(empCovMatrix r H) ≤ σ ^ 2` (when `0 < d`), the oblivious
estimator `ProbabilityTheory.covTrimmedMean r α` satisfies
`‖covTrimmedMean r α - subsetVecMean r H‖ ≤ (2 * √α / (1 - 2 * α)) * σ`. -/
theorem norm_covTrimmedMean_sub_mean_le {N d : ℕ} [NeZero N]
    {r : Fin N → EuclideanSpace ℝ (Fin d)} {H : Finset (Fin N)} {α σ : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1 / 2) (hσ : 0 ≤ σ)
    (hHcard : (1 - α) * (N : ℝ) ≤ (H.card : ℝ))
    (hcov : ∀ hd : 0 < d,
      (isHermitian_empCovMatrix r H).eigenvalues₀ ⟨0, by simp [hd]⟩ ≤ σ ^ 2) :
    ‖covTrimmedMean r α - subsetVecMean r H‖ ≤
      (2 * Real.sqrt α / (1 - 2 * α)) * σ := by
  classical
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have h1α_pos : 0 < 1 - α := by linarith
  have h12α_pos : 0 < 1 - 2 * α := by linarith
  have hH_pos : (0 : ℝ) < (H.card : ℝ) := lt_of_lt_of_le (mul_pos h1α_pos hN_pos) hHcard
  have hHne : H.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hH_pos)
  let ℱ := candidateTrimSubsets N α
  have hHmem : H ∈ ℱ := by
    simp only [ℱ, candidateTrimSubsets, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hHne, hHcard⟩
  have hℱne : ℱ.Nonempty := ⟨H, hHmem⟩
  let S := covTrimmedSubset r α
  have hSeq : S = (Finset.exists_min_image ℱ (topCovEig r) hℱne).choose := by
    dsimp only [S, ℱ]
    rw [covTrimmedSubset_def]
    split_ifs with hneg
    · rfl
    · exact absurd hℱne hneg
  have hS_spec := (Finset.exists_min_image ℱ (topCovEig r) hℱne).choose_spec
  have hSmem : S ∈ ℱ := hSeq ▸ hS_spec.1
  have hS_min : topCovEig r S ≤ topCovEig r H := hSeq ▸ hS_spec.2 H hHmem
  simp only [ℱ, candidateTrimSubsets, Finset.mem_filter, Finset.mem_univ, true_and] at hSmem
  rcases hSmem with ⟨hSne, hScard⟩
  by_cases hd : 0 < d
  · have htop_H : topCovEig r H ≤ σ ^ 2 := by
      dsimp only [topCovEig]
      split_ifs
      exact hcov hd
    have htop_S : topCovEig r S ≤ σ ^ 2 := hS_min.trans htop_H
    have heig_H : (isHermitian_empCovMatrix r H).eigenvalues₀ ⟨0, by simp [hd]⟩ ≤ σ ^ 2 := by
      dsimp only [topCovEig] at htop_H
      split_ifs at htop_H
      exact htop_H
    have heig_S : (isHermitian_empCovMatrix r S).eigenvalues₀ ⟨0, by simp [hd]⟩ ≤ σ ^ 2 := by
      dsimp only [topCovEig] at htop_S
      split_ifs at htop_S
      exact htop_S
    have hvar_H : ∀ v : EuclideanSpace ℝ (Fin d),
        (1 / (H.card : ℝ)) * ∑ i ∈ H, ⟪r i - subsetVecMean r H, v⟫_ℝ ^ 2 ≤
          σ ^ 2 * ‖v‖ ^ 2 :=
      avg_inner_sq_le_of_eigenvalues₀_zero_le hd heig_H
    have hvar_S : ∀ v : EuclideanSpace ℝ (Fin d),
        (1 / (S.card : ℝ)) * ∑ i ∈ S, ⟪r i - subsetVecMean r S, v⟫_ℝ ^ 2 ≤
          σ ^ 2 * ‖v‖ ^ 2 :=
      avg_inner_sq_le_of_eigenvalues₀_zero_le hd heig_S
    let T := S ∩ H
    have hSU : S.card ≤ N := by simpa [Fintype.card_fin] using Finset.card_le_univ S
    have hHU : H.card ≤ N := by simpa [Fintype.card_fin] using Finset.card_le_univ H
    have hunion_U : (S ∪ H).card ≤ N := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (S ∪ H)
    have hT_card_nat : S.card + H.card = (S ∪ H).card + T.card :=
      (Finset.card_union_add_card_inter S H).symm
    have hT_card_real : (1 - 2 * α) * (N : ℝ) ≤ (T.card : ℝ) := by
      have h1 : (S.card : ℝ) + (H.card : ℝ) = ((S ∪ H).card : ℝ) + (T.card : ℝ) := by
        exact_mod_cast hT_card_nat
      have h2 : ((S ∪ H).card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hunion_U
      linarith
    have hT_pos : (0 : ℝ) < (T.card : ℝ) :=
      lt_of_lt_of_le (mul_pos h12α_pos hN_pos) hT_card_real
    have hTne : T.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hT_pos)
    have hST_card : ((S \ T).card : ℝ) ≤ α * (N : ℝ) := by
      have hsub : S \ T ⊆ Hᶜ := fun i hi ↦ by
        simp only [Finset.mem_sdiff, T, Finset.mem_inter, not_and] at hi
        exact Finset.mem_compl.mpr (hi.2 hi.1)
      have hle : (S \ T).card ≤ N - H.card := by
        calc
          (S \ T).card ≤ Hᶜ.card := Finset.card_le_card hsub
          _ = N - H.card := by rw [Finset.card_compl, Fintype.card_fin]
      have hle_real : ((S \ T).card : ℝ) ≤ (N : ℝ) - (H.card : ℝ) := by
        have : ((N - H.card : ℕ) : ℝ) = (N : ℝ) - (H.card : ℝ) := Nat.cast_sub hHU
        exact (Nat.cast_le.mpr hle).trans_eq this
      linarith
    have hHT_card : ((H \ T).card : ℝ) ≤ α * (N : ℝ) := by
      have hsub : H \ T ⊆ Sᶜ := fun i hi ↦ by
        simp only [Finset.mem_sdiff, T, Finset.mem_inter, not_and] at hi
        exact Finset.mem_compl.mpr fun hSi ↦ hi.2 hSi hi.1
      have hle : (H \ T).card ≤ N - S.card := by
        calc
          (H \ T).card ≤ Sᶜ.card := Finset.card_le_card hsub
          _ = N - S.card := by rw [Finset.card_compl, Fintype.card_fin]
      have hle_real : ((H \ T).card : ℝ) ≤ (N : ℝ) - (S.card : ℝ) := by
        have : ((N - S.card : ℕ) : ℝ) = (N : ℝ) - (S.card : ℝ) := Nat.cast_sub hSU
        exact (Nat.cast_le.mpr hle).trans_eq this
      linarith
    have hT_sub_S : T ⊆ S := Finset.inter_subset_left
    have hT_sub_H : T ⊆ H := Finset.inter_subset_right
    have hbound_S := norm_subsetVecMean_sub_subsetVecMean_le hT_sub_S hTne hσ hvar_S
    have hbound_H := norm_subsetVecMean_sub_subsetVecMean_le hT_sub_H hTne hσ hvar_H
    have hcoef_S : Real.sqrt (((S \ T).card : ℝ) * (S.card : ℝ)) / (T.card : ℝ) ≤
        Real.sqrt α / (1 - 2 * α) := by
      have hprod : ((S \ T).card : ℝ) * (S.card : ℝ) ≤ α * (N : ℝ) ^ 2 := by
        have hS_real : (S.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hSU
        calc
          ((S \ T).card : ℝ) * (S.card : ℝ) ≤ (α * (N : ℝ)) * (N : ℝ) :=
            mul_le_mul hST_card hS_real (Nat.cast_nonneg _) (by positivity)
          _ = α * (N : ℝ) ^ 2 := by ring
      have hsqrt_le : Real.sqrt (((S \ T).card : ℝ) * (S.card : ℝ)) ≤ Real.sqrt α * (N : ℝ) := by
        calc
          Real.sqrt (((S \ T).card : ℝ) * (S.card : ℝ)) ≤ Real.sqrt (α * (N : ℝ) ^ 2) :=
            Real.sqrt_le_sqrt hprod
          _ = Real.sqrt α * (N : ℝ) := by
            rw [Real.sqrt_mul hα₀, Real.sqrt_sq hN_pos.le]
      calc
        Real.sqrt (((S \ T).card : ℝ) * (S.card : ℝ)) / (T.card : ℝ)
          ≤ (Real.sqrt α * (N : ℝ)) / ((1 - 2 * α) * (N : ℝ)) :=
            div_le_div₀ (by positivity) hsqrt_le (mul_pos h12α_pos hN_pos) hT_card_real
        _ = Real.sqrt α / (1 - 2 * α) := by
            rw [mul_div_mul_right _ _ hN_pos.ne']
    have hcoef_H : Real.sqrt (((H \ T).card : ℝ) * (H.card : ℝ)) / (T.card : ℝ) ≤
        Real.sqrt α / (1 - 2 * α) := by
      have hprod : ((H \ T).card : ℝ) * (H.card : ℝ) ≤ α * (N : ℝ) ^ 2 := by
        have hH_real : (H.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hHU
        calc
          ((H \ T).card : ℝ) * (H.card : ℝ) ≤ (α * (N : ℝ)) * (N : ℝ) :=
            mul_le_mul hHT_card hH_real (Nat.cast_nonneg _) (by positivity)
          _ = α * (N : ℝ) ^ 2 := by ring
      have hsqrt_le : Real.sqrt (((H \ T).card : ℝ) * (H.card : ℝ)) ≤ Real.sqrt α * (N : ℝ) := by
        calc
          Real.sqrt (((H \ T).card : ℝ) * (H.card : ℝ)) ≤ Real.sqrt (α * (N : ℝ) ^ 2) :=
            Real.sqrt_le_sqrt hprod
          _ = Real.sqrt α * (N : ℝ) := by
            rw [Real.sqrt_mul hα₀, Real.sqrt_sq hN_pos.le]
      calc
        Real.sqrt (((H \ T).card : ℝ) * (H.card : ℝ)) / (T.card : ℝ)
          ≤ (Real.sqrt α * (N : ℝ)) / ((1 - 2 * α) * (N : ℝ)) :=
            div_le_div₀ (by positivity) hsqrt_le (mul_pos h12α_pos hN_pos) hT_card_real
        _ = Real.sqrt α / (1 - 2 * α) := by
            rw [mul_div_mul_right _ _ hN_pos.ne']
    have hΔ_S : ‖subsetVecMean r S - subsetVecMean r T‖ ≤
        (Real.sqrt α / (1 - 2 * α)) * σ := by
      rw [norm_sub_rev]
      exact hbound_S.trans (mul_le_mul_of_nonneg_right hcoef_S hσ)
    have hΔ_H : ‖subsetVecMean r T - subsetVecMean r H‖ ≤
        (Real.sqrt α / (1 - 2 * α)) * σ :=
      hbound_H.trans (mul_le_mul_of_nonneg_right hcoef_H hσ)
    calc
      ‖covTrimmedMean r α - subsetVecMean r H‖
        = ‖(subsetVecMean r S - subsetVecMean r T) +
            (subsetVecMean r T - subsetVecMean r H)‖ := by
          rw [covTrimmedMean_def]
          congr 1
          abel
      _ ≤ ‖subsetVecMean r S - subsetVecMean r T‖ +
            ‖subsetVecMean r T - subsetVecMean r H‖ := norm_add_le _ _
      _ ≤ (Real.sqrt α / (1 - 2 * α)) * σ + (Real.sqrt α / (1 - 2 * α)) * σ :=
          add_le_add hΔ_S hΔ_H
      _ = (2 * Real.sqrt α / (1 - 2 * α)) * σ := by ring
  · have hd0 : d = 0 := by omega
    subst hd0
    have hzero : covTrimmedMean r α - subsetVecMean r H = 0 := by
      ext j
      exact Fin.elim0 j
    rw [hzero, norm_zero]
    positivity

/-- **Quarter-fraction bounded-covariance corollary**: for `0 ≤ α < 1 / 4`, `0 ≤ σ`, and any
clean subset `H` with `(1 - α) * N ≤ H.card` and `λ_max(empCovMatrix r H) ≤ σ ^ 2`,
`‖covTrimmedMean r α - subsetVecMean r H‖ ≤ 4 * σ * √α`. -/
theorem norm_covTrimmedMean_sub_mean_le_four {N d : ℕ} [NeZero N]
    {r : Fin N → EuclideanSpace ℝ (Fin d)} {H : Finset (Fin N)} {α σ : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1 / 4) (hσ : 0 ≤ σ)
    (hHcard : (1 - α) * (N : ℝ) ≤ (H.card : ℝ))
    (hcov : ∀ hd : 0 < d,
      (isHermitian_empCovMatrix r H).eigenvalues₀ ⟨0, by simp [hd]⟩ ≤ σ ^ 2) :
    ‖covTrimmedMean r α - subsetVecMean r H‖ ≤ 4 * σ * Real.sqrt α := by
  have hmain := norm_covTrimmedMean_sub_mean_le hα₀ (by linarith) hσ hHcard hcov
  have hfac : 2 / (1 - 2 * α) ≤ 4 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hcomb : (2 * Real.sqrt α / (1 - 2 * α)) * σ ≤ 4 * σ * Real.sqrt α := by
    calc
      (2 * Real.sqrt α / (1 - 2 * α)) * σ = (2 / (1 - 2 * α)) * (σ * Real.sqrt α) := by ring
      _ ≤ 4 * (σ * Real.sqrt α) := mul_le_mul_of_nonneg_right hfac (by positivity)
      _ = 4 * σ * Real.sqrt α := by ring
  exact hmain.trans hcomb

end SpectralSubsetTrimming

section Witnesses

/-- Concrete `N = 5`, `d = 2` non-vacuity witness for `ProbabilityTheory.covTrimmedMean`: with
clean subset `H = {0, 1, 2, 3}`, `α = 1 / 5`, and a corrupted outlier `(100, 100)`,
`covTrimmedMean` satisfies `‖covTrimmedMean r (1 / 5) - subsetVecMean r H‖ ≤ 4 * 1 * √(1 / 5)`
with `λ_max(empCovMatrix r H) ≤ 1`. -/
theorem covTrimmedMean_witness :
    let x0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let x1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
    let x2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let x3 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -1]
    let x4 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![100, 100]
    let r : Fin 5 → EuclideanSpace ℝ (Fin 2) := ![x0, x1, x2, x3, x4]
    let H : Finset (Fin 5) := {0, 1, 2, 3}
    subsetVecMean r H = 0 ∧
      (isHermitian_empCovMatrix r H).eigenvalues₀ ⟨0, by decide⟩ ≤ 1 ∧
      ‖covTrimmedMean r (1 / 5) - subsetVecMean r H‖ ≤ 4 * 1 * Real.sqrt (1 / 5) := by
  intro x0 x1 x2 x3 x4 r H
  have hmean : subsetVecMean r H = 0 := by
    rw [subsetVecMean_def]
    have hsum : ∑ i ∈ H, r i = 0 := by
      have hH : ∑ i ∈ H, r i = r 0 + r 1 + r 2 + r 3 := by simp [H, add_assoc]
      rw [hH]
      ext j
      fin_cases j <;> simp [r, x0, x1, x2, x3]
    rw [hsum, smul_zero]
  have heig : (isHermitian_empCovMatrix r H).eigenvalues₀ ⟨0, by decide⟩ ≤ 1 := by
    have hle1 : ∀ i ∈ H, ‖r i - subsetVecMean r H‖ ≤ 1 := by
      intro i hi
      rw [hmean, sub_zero]
      fin_cases i
      · simp [r, x0, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      · simp [r, x1, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      · simp [r, x2, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      · simp [r, x3, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      · exact absurd hi (by decide)
    simpa using eigenvalues₀_zero_empCovMatrix_le_of_norm_sub_le (by decide : 0 < 2) hle1
  have hHcard : (1 - (1 / 5 : ℝ)) * (5 : ℝ) ≤ (H.card : ℝ) := by
    have hcard : H.card = 4 := by decide
    rw [hcard]
    norm_num
  have hbd := norm_covTrimmedMean_sub_mean_le_four (r := r) (H := H) (α := 1 / 5) (σ := 1)
    (by norm_num) (by norm_num) zero_le_one hHcard (fun _ ↦ by simpa using heig)
  exact ⟨hmean, heig, hbd⟩

/-- Breakdown sharpness at `α = 1 / 2`: for `N = 2` and any `M > 0`, no oblivious estimator
`f : (Fin 2 → EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 1)` can simultaneously stay within
distance `< M / 2` of both `H₀ = {0}` and `H₁ = {1}` on the sample `(0, M)` (both of which have
`(1 - 1 / 2) * 2 = 1 ≤ H.card` and zero empirical covariance `σ = 0`). -/
theorem covTrimmedMean_sharpness_half {M : ℝ} (hM : 0 < M)
    (f : (Fin 2 → EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 1)) :
    let z0 : EuclideanSpace ℝ (Fin 1) := 0
    let zM : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![M]
    let r : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![z0, zM]
    (isHermitian_empCovMatrix r ({0} : Finset (Fin 2))).eigenvalues₀ ⟨0, by decide⟩ ≤ 0 ∧
      (isHermitian_empCovMatrix r ({1} : Finset (Fin 2))).eigenvalues₀ ⟨0, by decide⟩ ≤ 0 ∧
      M / 2 ≤ max ‖f r - subsetVecMean r ({0} : Finset (Fin 2))‖
        ‖f r - subsetVecMean r ({1} : Finset (Fin 2))‖ := by
  intro z0 zM r
  have hmean0 : subsetVecMean r ({0} : Finset (Fin 2)) = z0 := by
    simp [subsetVecMean_def, r]
  have hmean1 : subsetVecMean r ({1} : Finset (Fin 2)) = zM := by
    simp [subsetVecMean_def, r]
  have heig0 : (isHermitian_empCovMatrix r ({0} : Finset (Fin 2))).eigenvalues₀ ⟨0, by decide⟩ ≤
      0 := by
    have h0 : ∀ i ∈ ({0} : Finset (Fin 2)),
        ‖r i - subsetVecMean r ({0} : Finset (Fin 2))‖ ≤ 0 := by
      intro i hi
      simp only [Finset.mem_singleton] at hi
      subst hi
      simp [hmean0, r, z0]
    simpa using eigenvalues₀_zero_empCovMatrix_le_of_norm_sub_le (by decide : 0 < 1) h0
  have heig1 : (isHermitian_empCovMatrix r ({1} : Finset (Fin 2))).eigenvalues₀ ⟨0, by decide⟩ ≤
      0 := by
    have h1 : ∀ i ∈ ({1} : Finset (Fin 2)),
        ‖r i - subsetVecMean r ({1} : Finset (Fin 2))‖ ≤ 0 := by
      intro i hi
      simp only [Finset.mem_singleton] at hi
      subst hi
      simp [hmean1, r]
    simpa using eigenvalues₀_zero_empCovMatrix_le_of_norm_sub_le (by decide : 0 < 1) h1
  have hdist : ‖zM - z0‖ = M := by
    simp [z0, zM, EuclideanSpace.norm_eq, Real.sqrt_sq hM.le]
  have htri : M ≤ ‖f r - z0‖ + ‖f r - zM‖ := by
    calc
      M = ‖zM - z0‖ := hdist.symm
      _ = ‖(f r - z0) - (f r - zM)‖ := by congr 1; abel
      _ ≤ ‖f r - z0‖ + ‖f r - zM‖ := norm_sub_le _ _
  have hmax : M / 2 ≤ max ‖f r - z0‖ ‖f r - zM‖ := by
    have hle1 : ‖f r - z0‖ ≤ max ‖f r - z0‖ ‖f r - zM‖ := le_max_left _ _
    have hle2 : ‖f r - zM‖ ≤ max ‖f r - z0‖ ‖f r - zM‖ := le_max_right _ _
    linarith
  rw [hmean0, hmean1]
  exact ⟨heig0, heig1, hmax⟩

end Witnesses

end ProbabilityTheory
