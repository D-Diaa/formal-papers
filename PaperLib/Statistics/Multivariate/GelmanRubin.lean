/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Matrix.Order

/-!
# Gelman–Rubin Potential Scale Reduction and Brooks–Gelman Multivariate Diagnostics

This module formalizes the univariate Gelman–Rubin Potential Scale Reduction Factor (PSRF) and the
Brooks–Gelman Multivariate Potential Scale Reduction Factor (MPSRF) for multi-chain arrays
`θ : Fin m → Fin l → (ι → ℝ)`:

1. **Multi-chain estimators and rank deficiency**: sample means `chainMean`, `grandMean`, zero-sum
   centering, empirical covariances `withinChainCov`, `betweenChainCov`, `pooledChainCov`, symmetry,
   positive (semi)definiteness, zero-between characterization, and structural singularity when
   `1 < m ≤ Fintype.card ι`.
2. **Generalized Rayleigh quotient, whitening, and MPSRF**: `psrf`, `genRayleighQuotient`,
   `maxGenRayleigh`, `mpsrf`, symmetric inverse square root `posDefInvSqrtMat`, whitened matrix
   `whitenedMatrix`, top-eigenvalue characterizations, affine shift-scale law, exact Brooks–Gelman
   decomposition, coordinatewise PSRF dominance, equal-mean reduction and `l → ∞` limit `1`, and
   invertible affine reparameterization invariance.
3. **Two-dimensional witnesses**: a concrete `m = 2, l = 3, ι = Fin 2` draw array witnessing strict
   `sup' psrf < mpsrf` (`√(20 / 3) < √(38 / 3)`) and non-positive-definiteness of
   `W⁻¹ * ((3 : ℝ)⁻¹ • B)`, together with positive-definite `2 × 2` matrices `W, B` satisfying
   `¬ (W⁻¹ * B).IsSymm`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `ProbabilityTheory.chainMean`, `ProbabilityTheory.grandMean`: per-chain and grand sample means.
* `ProbabilityTheory.withinChainCov`, `ProbabilityTheory.betweenChainCov`,
  `ProbabilityTheory.pooledChainCov`: within-chain, between-chain, and pooled covariance estimators.
* `ProbabilityTheory.psrf`, `ProbabilityTheory.genRayleighQuotient`,
  `ProbabilityTheory.maxGenRayleigh`, `ProbabilityTheory.mpsrf`: univariate PSRF, generalized
  Rayleigh quotient, its supremum, and Brooks–Gelman MPSRF.
* `ProbabilityTheory.posDefInvSqrtMat`, `ProbabilityTheory.whitenedMatrix`: symmetric inverse square
  root `W^(-1/2)` and symmetrically whitened matrix `W^(-1/2) * M * W^(-1/2)`.

## Main results

* `ProbabilityTheory.sum_sub_chainMean_eq_zero`,
  `ProbabilityTheory.sum_chainMean_sub_grandMean_eq_zero`,
  `ProbabilityTheory.posSemidef_withinChainCov`, `ProbabilityTheory.posSemidef_betweenChainCov`,
  `ProbabilityTheory.posSemidef_pooledChainCov`, `ProbabilityTheory.posDef_pooledChainCov`,
  `ProbabilityTheory.betweenChainCov_eq_zero_iff`,
  `ProbabilityTheory.exists_ne_zero_betweenChainCov_mulVec_eq_zero`,
  `ProbabilityTheory.det_betweenChainCov_eq_zero`,
  `ProbabilityTheory.not_posDef_inv_mul_smul_betweenChainCov`: centering, PSD/PD preservation,
  zero-between equivalence, and rank deficiency for `1 < m ≤ Fintype.card ι`.
* `ProbabilityTheory.maxGenRayleigh_eq_sup'_eigenvalues_whitenedMatrix`,
  `ProbabilityTheory.isGreatest_mulVec_inv_mul_maxGenRayleigh`,
  `ProbabilityTheory.maxGenRayleigh_smul_add_smul`,
  `ProbabilityTheory.maxGenRayleigh_withinChainCov_pooledChainCov`,
  `ProbabilityTheory.mpsrf_eq_sqrt`: whitened spectral characterization and exact Brooks–Gelman
  decomposition.
* `ProbabilityTheory.psrf_le_mpsrf`, `ProbabilityTheory.sup'_psrf_le_mpsrf`,
  `ProbabilityTheory.mpsrf_eq_sqrt_of_betweenChainCov_eq_zero`,
  `ProbabilityTheory.mpsrf_lt_one_of_betweenChainCov_eq_zero`,
  `ProbabilityTheory.tendsto_sqrt_sub_one_div_atTop`, `ProbabilityTheory.mpsrf_affine`:
  coordinatewise PSRF dominance, equal-chain-mean reduction and `l → ∞` asymptotics, and nonsingular
  affine invariance.
* `ProbabilityTheory.exists_fin2_gelmanRubin_mpsrf_witness`,
  `ProbabilityTheory.exists_fin2_posDef_not_isSymm_inv_mul`: bivariate strict-dominance and
  non-symmetry witnesses.

## References

* A. Gelman and D. B. Rubin, *Inference from Iterative Simulation Using Multiple Sequences*,
  Statist. Sci. **7** (1992), 457–472, `doi:10.1214/ss/1177011136`.
* S. P. Brooks and A. Gelman, *General Methods for Monitoring Convergence of Iterative Simulations*,
  J. Comput. Graph. Statist. **7** (1998), 434–455, `doi:10.1080/10618600.1998.10474787`.
* C. P. Robert and G. Casella, *Monte Carlo Statistical Methods*, 2nd ed., Springer, 2004,
  `doi:10.1007/978-1-4757-4145-2`.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  `doi:10.1017/cbo9781139020411`.
-/

public section

noncomputable section

open Matrix
open scoped Matrix

namespace ProbabilityTheory

/-! ### 1. Multi-Chain Sample Means, Covariance Estimators, and Rank Deficiency -/

section Estimators

variable {m l : ℕ} {ι : Type*}

/-- Empirical sample mean `(l : ℝ)⁻¹ • ∑ c : Fin l, θ j c` of the `j`-th Markov chain. -/
@[expose] def chainMean (θ : Fin m → Fin l → (ι → ℝ)) (j : Fin m) : ι → ℝ :=
  (l : ℝ)⁻¹ • ∑ c : Fin l, θ j c

/-- Definitional unfolding of `chainMean`. -/
theorem chainMean_def (θ : Fin m → Fin l → (ι → ℝ)) (j : Fin m) :
    chainMean θ j = (l : ℝ)⁻¹ • ∑ c : Fin l, θ j c := rfl

/-- Coordinatewise evaluation of `chainMean`. -/
@[simp, grind =] theorem chainMean_apply (θ : Fin m → Fin l → (ι → ℝ)) (j : Fin m) (i : ι) :
    chainMean θ j i = (l : ℝ)⁻¹ * ∑ c : Fin l, θ j c i := by
  simp [chainMean]

/-- Grand sample mean `(m : ℝ)⁻¹ • ∑ j : Fin m, chainMean θ j` across all `m` chains. -/
@[expose] def grandMean (θ : Fin m → Fin l → (ι → ℝ)) : ι → ℝ :=
  (m : ℝ)⁻¹ • ∑ j : Fin m, chainMean θ j

/-- Definitional unfolding of `grandMean`. -/
theorem grandMean_def (θ : Fin m → Fin l → (ι → ℝ)) :
    grandMean θ = (m : ℝ)⁻¹ • ∑ j : Fin m, chainMean θ j := rfl

/-- Coordinatewise evaluation of `grandMean`. -/
@[simp, grind =] theorem grandMean_apply (θ : Fin m → Fin l → (ι → ℝ)) (i : ι) :
    grandMean θ i = (m : ℝ)⁻¹ * ∑ j : Fin m, chainMean θ j i := by
  simp [grandMean]

/-- Within each chain of positive length `0 < l`, the centered draws sum to zero. -/
theorem sum_sub_chainMean_eq_zero (θ : Fin m → Fin l → (ι → ℝ)) (hl : 0 < l) (j : Fin m) :
    ∑ c : Fin l, (θ j c - chainMean θ j) = 0 := by
  ext i
  have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
  simp only [Finset.sum_apply, Pi.sub_apply, Pi.zero_apply, Finset.sum_sub_distrib,
    chainMean_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hl0, one_mul, sub_self]

/-- Across a positive number of chains `0 < m`, the centered chain means sum to zero. -/
theorem sum_chainMean_sub_grandMean_eq_zero (θ : Fin m → Fin l → (ι → ℝ)) (hm : 0 < m) :
    ∑ j : Fin m, (chainMean θ j - grandMean θ) = 0 := by
  ext i
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  simp only [Finset.sum_apply, Pi.sub_apply, Pi.zero_apply, Finset.sum_sub_distrib,
    grandMean_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hm0, one_mul, sub_self]

/-- Pooled within-chain empirical covariance matrix `W(θ)` across `m` chains of length `l`. -/
@[expose] def withinChainCov (θ : Fin m → Fin l → (ι → ℝ)) : Matrix ι ι ℝ :=
  ((m : ℝ) * ((l : ℝ) - 1))⁻¹ •
    ∑ j : Fin m, ∑ c : Fin l, Matrix.vecMulVec (θ j c - chainMean θ j) (θ j c - chainMean θ j)

/-- Definitional unfolding of `withinChainCov`. -/
theorem withinChainCov_def (θ : Fin m → Fin l → (ι → ℝ)) :
    withinChainCov θ = ((m : ℝ) * ((l : ℝ) - 1))⁻¹ • ∑ j : Fin m, ∑ c : Fin l,
      Matrix.vecMulVec (θ j c - chainMean θ j) (θ j c - chainMean θ j) := rfl

/-- Entrywise evaluation of `withinChainCov`. -/
@[simp, grind =] theorem withinChainCov_apply (θ : Fin m → Fin l → (ι → ℝ)) (i₁ i₂ : ι) :
    withinChainCov θ i₁ i₂ = ((m : ℝ) * ((l : ℝ) - 1))⁻¹ * ∑ j : Fin m, ∑ c : Fin l,
      (θ j c i₁ - chainMean θ j i₁) * (θ j c i₂ - chainMean θ j i₂) := by
  simp [withinChainCov, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Scaled between-chain covariance matrix `B(θ)` of the `m` chain sample means. -/
@[expose] def betweenChainCov (θ : Fin m → Fin l → (ι → ℝ)) : Matrix ι ι ℝ :=
  ((l : ℝ) / ((m : ℝ) - 1)) •
    ∑ j : Fin m, Matrix.vecMulVec (chainMean θ j - grandMean θ) (chainMean θ j - grandMean θ)

/-- Definitional unfolding of `betweenChainCov`. -/
theorem betweenChainCov_def (θ : Fin m → Fin l → (ι → ℝ)) :
    betweenChainCov θ = ((l : ℝ) / ((m : ℝ) - 1)) • ∑ j : Fin m,
      Matrix.vecMulVec (chainMean θ j - grandMean θ) (chainMean θ j - grandMean θ) := rfl

/-- Entrywise evaluation of `betweenChainCov`. -/
@[simp, grind =] theorem betweenChainCov_apply (θ : Fin m → Fin l → (ι → ℝ)) (i₁ i₂ : ι) :
    betweenChainCov θ i₁ i₂ = ((l : ℝ) / ((m : ℝ) - 1)) *
      ∑ j : Fin m, (chainMean θ j i₁ - grandMean θ i₁) * (chainMean θ j i₂ - grandMean θ i₂) := by
  simp [betweenChainCov, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Gelman–Rubin / Brooks–Gelman pooled posterior covariance estimator `V̂(θ)`. -/
@[expose] def pooledChainCov (θ : Fin m → Fin l → (ι → ℝ)) : Matrix ι ι ℝ :=
  (((l : ℝ) - 1) / (l : ℝ)) • withinChainCov θ + ((1 + 1 / (m : ℝ)) / (l : ℝ)) • betweenChainCov θ

/-- Definitional unfolding of `pooledChainCov`. -/
theorem pooledChainCov_def (θ : Fin m → Fin l → (ι → ℝ)) :
    pooledChainCov θ = (((l : ℝ) - 1) / (l : ℝ)) • withinChainCov θ +
      ((1 + 1 / (m : ℝ)) / (l : ℝ)) • betweenChainCov θ := rfl

/-- Entrywise evaluation of `pooledChainCov`. -/
@[simp, grind =] theorem pooledChainCov_apply (θ : Fin m → Fin l → (ι → ℝ)) (i₁ i₂ : ι) :
    pooledChainCov θ i₁ i₂ = (((l : ℝ) - 1) / (l : ℝ)) * withinChainCov θ i₁ i₂ +
      ((1 + 1 / (m : ℝ)) / (l : ℝ)) * betweenChainCov θ i₁ i₂ := by
  simp [pooledChainCov]

private lemma posSemidef_vecMulVec_self (u : ι → ℝ) : (Matrix.vecMulVec u u).PosSemidef := by
  simpa using Matrix.posSemidef_vecMulVec_self_star u

/-- The within-chain covariance matrix `withinChainCov θ` is symmetric. -/
theorem isSymm_withinChainCov (θ : Fin m → Fin l → (ι → ℝ)) : (withinChainCov θ).IsSymm := by
  ext i₁ i₂; simp [withinChainCov_apply, mul_comm]

/-- The within-chain covariance matrix `withinChainCov θ` is real Hermitian. -/
theorem isHermitian_withinChainCov (θ : Fin m → Fin l → (ι → ℝ)) :
    (withinChainCov θ).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_withinChainCov θ)

/-- The between-chain covariance matrix `betweenChainCov θ` is symmetric. -/
theorem isSymm_betweenChainCov (θ : Fin m → Fin l → (ι → ℝ)) : (betweenChainCov θ).IsSymm := by
  ext i₁ i₂; simp [betweenChainCov_apply, mul_comm]

/-- The between-chain covariance matrix `betweenChainCov θ` is real Hermitian. -/
theorem isHermitian_betweenChainCov (θ : Fin m → Fin l → (ι → ℝ)) :
    (betweenChainCov θ).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_betweenChainCov θ)

/-- The pooled covariance estimator `pooledChainCov θ` is symmetric. -/
theorem isSymm_pooledChainCov (θ : Fin m → Fin l → (ι → ℝ)) : (pooledChainCov θ).IsSymm :=
  ((isSymm_withinChainCov θ).smul _).add ((isSymm_betweenChainCov θ).smul _)

/-- The pooled covariance estimator `pooledChainCov θ` is real Hermitian. -/
theorem isHermitian_pooledChainCov (θ : Fin m → Fin l → (ι → ℝ)) :
    (pooledChainCov θ).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_pooledChainCov θ)

/-- For chain length `1 < l`, `withinChainCov θ` is positive semidefinite. -/
theorem posSemidef_withinChainCov (θ : Fin m → Fin l → (ι → ℝ)) (hl : 1 < l) :
    (withinChainCov θ).PosSemidef := by
  have hl1 : (0 : ℝ) < (l : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hl)
  exact (Matrix.posSemidef_sum _ fun _ _ ↦
    Matrix.posSemidef_sum _ fun _ _ ↦ posSemidef_vecMulVec_self _).smul (by positivity)

/-- For chain count `1 < m`, `betweenChainCov θ` is positive semidefinite. -/
theorem posSemidef_betweenChainCov (θ : Fin m → Fin l → (ι → ℝ)) (hm : 1 < m) :
    (betweenChainCov θ).PosSemidef := by
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hm)
  exact (Matrix.posSemidef_sum _ fun _ _ ↦ posSemidef_vecMulVec_self _).smul (by positivity)

/-- For `1 < m` and `1 < l`, `pooledChainCov θ` is positive semidefinite. -/
theorem posSemidef_pooledChainCov (θ : Fin m → Fin l → (ι → ℝ)) (hm : 1 < m) (hl : 1 < l) :
    (pooledChainCov θ).PosSemidef := by
  have hl1 : (0 : ℝ) < (l : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hl)
  exact ((posSemidef_withinChainCov θ hl).smul (by positivity)).add
    ((posSemidef_betweenChainCov θ hm).smul (by positivity))

/-- For `1 < m` and `1 < l`, `(withinChainCov θ).PosDef` implies `(pooledChainCov θ).PosDef`. -/
theorem posDef_pooledChainCov {θ : Fin m → Fin l → (ι → ℝ)} (hm : 1 < m) (hl : 1 < l)
    (hW : (withinChainCov θ).PosDef) : (pooledChainCov θ).PosDef := by
  have hl1 : (0 : ℝ) < (l : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hl)
  exact (hW.smul (by positivity)).add_posSemidef
    ((posSemidef_betweenChainCov θ hm).smul (by positivity))

/-- For `1 < m` and `0 < l`, `betweenChainCov θ = 0` holds iff all `m` chain means coincide. -/
theorem betweenChainCov_eq_zero_iff (θ : Fin m → Fin l → (ι → ℝ)) (hm : 1 < m) (hl : 0 < l) :
    betweenChainCov θ = 0 ↔ ∀ j₁ j₂ : Fin m, chainMean θ j₁ = chainMean θ j₂ := by
  have hpref : (0 : ℝ) < (l : ℝ) / ((m : ℝ) - 1) :=
    div_pos (Nat.cast_pos.mpr hl) (sub_pos.mpr (Nat.one_lt_cast.mpr hm))
  constructor
  · intro hB j₁ j₂; ext i
    have hdiag : betweenChainCov θ i i = 0 := by rw [hB, Matrix.zero_apply]
    rw [betweenChainCov_apply] at hdiag
    have hsum0 : ∑ j : Fin m, (chainMean θ j i - grandMean θ i) ^ 2 = 0 :=
      (mul_eq_zero.mp (by simpa [sq] using hdiag)).resolve_left hpref.ne'
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp (hall j₁ (Finset.mem_univ j₁)))).trans
      (sub_eq_zero.mp (sq_eq_zero_iff.mp (hall j₂ (Finset.mem_univ j₂)))).symm
  · intro heq; have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hgrand : ∀ j : Fin m, chainMean θ j - grandMean θ = 0 := fun j ↦ by
      ext i; have hconst : ∑ k : Fin m, chainMean θ k i = (m : ℝ) * chainMean θ j i := by
        rw [Finset.sum_congr rfl fun k _ ↦ congrFun (heq k j) i, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp only [Pi.sub_apply, Pi.zero_apply, grandMean_apply, hconst]
      rw [← mul_assoc, inv_mul_cancel₀ hm0, one_mul, sub_self]
    rw [betweenChainCov_def]; simp [hgrand]

end Estimators

section RankDeficiency

variable {m l : ℕ} {ι : Type*} [Fintype ι]

private lemma mulVec_ne_zero_of_left_inv [DecidableEq ι] {L R : Matrix ι ι ℝ} (hLR : L * R = 1)
    {v : ι → ℝ} (hv : v ≠ 0) : R *ᵥ v ≠ 0 := fun h0 ↦ hv <| by
  rw [← Matrix.one_mulVec v, ← hLR, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]

/-- Structural rank deficiency of `betweenChainCov θ`: when `1 < m` and `m ≤ Fintype.card ι`,
there exists a nonzero vector `v ≠ 0` satisfying `betweenChainCov θ *ᵥ v = 0`. -/
theorem exists_ne_zero_betweenChainCov_mulVec_eq_zero (θ : Fin m → Fin l → (ι → ℝ))
    (hm : 1 < m) (hcard : m ≤ Fintype.card ι) :
    ∃ v : ι → ℝ, v ≠ 0 ∧ betweenChainCov θ *ᵥ v = 0 := by
  -- Step 1: Build the linear map evaluating dot products against the first `m - 1` centered means.
  let d : Fin m → (ι → ℝ) := fun j ↦ chainMean θ j - grandMean θ
  let T : (ι → ℝ) →ₗ[ℝ] (Fin (m - 1) → ℝ) :=
    { toFun := fun v k ↦ dotProduct (d ⟨k.val, by omega⟩) v
      map_add' := fun _ _ ↦ by ext; simp [dotProduct_add]
      map_smul' := fun _ _ ↦ by ext; simp [dotProduct_smul] }
  have hlt : Module.finrank ℝ (Fin (m - 1) → ℝ) < Module.finrank ℝ (ι → ℝ) := by
    rw [Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card]; omega
  have hnot_inj : ¬ Function.Injective T := fun hinj ↦
    hlt.not_ge (LinearMap.finrank_le_finrank_of_injective hinj)
  obtain ⟨v₁, v₂, hTv, hv12⟩ : ∃ v₁ v₂, T v₁ = T v₂ ∧ v₁ ≠ v₂ := by
    by_contra! hall; exact hnot_inj fun x y hxy ↦ hall x y hxy
  -- Step 2: Use zero-sum centering so `v = v₁ - v₂` is orthogonal to every `d j`.
  let v : ι → ℝ := v₁ - v₂
  have hT0 : T v = 0 := by rw [map_sub, hTv, sub_self]
  have hsum_dot : ∑ j : Fin m, dotProduct (d j) v = 0 := by
    have h1 : ∑ j : Fin m, dotProduct (d j) v = dotProduct (∑ j : Fin m, d j) v := by
      simp only [dotProduct, Finset.sum_apply, Finset.sum_mul]; exact Finset.sum_comm
    rw [h1, sum_chainMean_sub_grandMean_eq_zero θ (by omega), zero_dotProduct]
  have hfirst : ∀ j : Fin m, j.val < m - 1 → dotProduct (d j) v = 0 := fun j hj ↦ by
    simpa [T] using congrFun hT0 ⟨j.val, hj⟩
  let jLast : Fin m := ⟨m - 1, by omega⟩
  have hlast : dotProduct (d jLast) v = 0 := by
    have hsplit := (Finset.add_sum_erase Finset.univ (fun j ↦ dotProduct (d j) v)
      (Finset.mem_univ jLast)).symm
    have herase : ∑ j ∈ Finset.univ.erase jLast, dotProduct (d j) v = 0 :=
      Finset.sum_eq_zero fun j hj ↦ hfirst j <| by
        have hjne : j.val ≠ m - 1 := fun hval ↦ (Finset.mem_erase.mp hj).1 (Fin.ext hval)
        omega
    linarith
  have hall_dot : ∀ j : Fin m, dotProduct (d j) v = 0 := fun j ↦ by
    by_cases hj : j.val < m - 1
    · exact hfirst j hj
    · rwa [show j = jLast from Fin.ext (by dsimp [jLast]; omega)]
  -- Step 3: Deduce `betweenChainCov θ *ᵥ v = 0`.
  refine ⟨v, sub_ne_zero.mpr hv12, ?_⟩
  have hterm : ∀ j : Fin m, Matrix.vecMulVec (d j) (d j) *ᵥ v = 0 := fun j ↦ by
    rw [Matrix.vecMulVec_mulVec, hall_dot j, MulOpposite.op_zero, zero_smul]
  simp [betweenChainCov_def, Matrix.smul_mulVec, Matrix.sum_mulVec, d, hterm]

section Decidable

variable [DecidableEq ι]

/-- When `1 < m` and `m ≤ Fintype.card ι`, `betweenChainCov θ` is singular (`det = 0`). -/
theorem det_betweenChainCov_eq_zero (θ : Fin m → Fin l → (ι → ℝ))
    (hm : 1 < m) (hcard : m ≤ Fintype.card ι) : (betweenChainCov θ).det = 0 := by
  by_contra hdet
  obtain ⟨v, hv_ne, hmul⟩ := exists_ne_zero_betweenChainCov_mulVec_eq_zero θ hm hcard
  exact (mulVec_ne_zero_of_left_inv (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)) hv_ne)
    hmul

/-- For every `W`, `W⁻¹ * ((l : ℝ)⁻¹ • betweenChainCov θ)` has `det = 0` when `1 < m ≤ card ι`. -/
theorem det_inv_mul_smul_betweenChainCov_eq_zero (θ : Fin m → Fin l → (ι → ℝ))
    (W : Matrix ι ι ℝ) (hm : 1 < m) (hcard : m ≤ Fintype.card ι) :
    (W⁻¹ * ((l : ℝ)⁻¹ • betweenChainCov θ)).det = 0 := by
  rw [Matrix.det_mul, Matrix.det_smul, det_betweenChainCov_eq_zero θ hm hcard, mul_zero, mul_zero]

/-- For every `W`, `¬ (W⁻¹ * ((l : ℝ)⁻¹ • betweenChainCov θ)).PosDef` when `1 < m ≤ card ι`. -/
theorem not_posDef_inv_mul_smul_betweenChainCov (θ : Fin m → Fin l → (ι → ℝ))
    (W : Matrix ι ι ℝ) (hm : 1 < m) (hcard : m ≤ Fintype.card ι) :
    ¬ (W⁻¹ * ((l : ℝ)⁻¹ • betweenChainCov θ)).PosDef := by
  intro hpd
  obtain ⟨v, hv_ne, hmul⟩ := exists_ne_zero_betweenChainCov_mulVec_eq_zero θ hm hcard
  have hpos := hpd.dotProduct_mulVec_pos hv_ne
  rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, hmul, smul_zero, Matrix.mulVec_zero,
    dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

end Decidable

end RankDeficiency

/-! ### 2. Generalized Rayleigh Quotient, PSRF, and Brooks–Gelman MPSRF -/

section PsrfAndRayleighDefs

variable {m l : ℕ} {ι : Type*}

/-- Univariate Gelman–Rubin Potential Scale Reduction Factor `√(V̂(θ)_{ii} / W(θ)_{ii})` at `i`. -/
@[expose] def psrf (θ : Fin m → Fin l → (ι → ℝ)) (i : ι) : ℝ :=
  √(pooledChainCov θ i i / withinChainCov θ i i)

/-- Definitional unfolding of `psrf`. -/
theorem psrf_def (θ : Fin m → Fin l → (ι → ℝ)) (i : ι) :
    psrf θ i = √(pooledChainCov θ i i / withinChainCov θ i i) := rfl

/-- Nonnegativity of `psrf θ i`. -/
theorem psrf_nonneg (θ : Fin m → Fin l → (ι → ℝ)) (i : ι) : 0 ≤ psrf θ i :=
  Real.sqrt_nonneg _

/-- Diagonal expansion of `psrf θ i` when `0 < withinChainCov θ i i`, `0 < m`, and `0 < l`. -/
theorem psrf_eq_sqrt {θ : Fin m → Fin l → (ι → ℝ)} {i : ι}
    (hW : 0 < withinChainCov θ i i) (hm : 0 < m) (hl : 0 < l) :
    psrf θ i = √(((l : ℝ) - 1) / (l : ℝ) + (((m : ℝ) + 1) / (m : ℝ)) *
      (((l : ℝ)⁻¹ * betweenChainCov θ i i) / withinChainCov θ i i)) := by
  have hW0 := hW.ne'
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
  rw [psrf_def, pooledChainCov_apply]
  congr 1
  field_simp

section FiniteIndex

variable [Fintype ι]

/-- Generalized Rayleigh quotient `(a ⬝ᵥ (M *ᵥ a)) / (a ⬝ᵥ (W *ᵥ a))` of `(W, M)` at `a`. -/
@[expose] def genRayleighQuotient (W M : Matrix ι ι ℝ) (a : ι → ℝ) : ℝ :=
  dotProduct a (M *ᵥ a) / dotProduct a (W *ᵥ a)

/-- Definitional unfolding of `genRayleighQuotient`. -/
theorem genRayleighQuotient_def (W M : Matrix ι ι ℝ) (a : ι → ℝ) :
    genRayleighQuotient W M a = dotProduct a (M *ᵥ a) / dotProduct a (W *ᵥ a) := rfl

/-- At the zero vector, `genRayleighQuotient W M 0 = 0`. -/
@[simp, grind =] theorem genRayleighQuotient_zero (W M : Matrix ι ι ℝ) :
    genRayleighQuotient W M 0 = 0 := by
  simp [genRayleighQuotient]

/-- Nonzero scalar homogeneity `genRayleighQuotient W M (c • a) = genRayleighQuotient W M a`. -/
theorem genRayleighQuotient_smul (W M : Matrix ι ι ℝ) (a : ι → ℝ) {c : ℝ} (hc : c ≠ 0) :
    genRayleighQuotient W M (c • a) = genRayleighQuotient W M a := by
  simp only [genRayleighQuotient_def, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, ← mul_assoc]
  exact mul_div_mul_left _ _ (mul_ne_zero hc hc)

/-- Supremum `sSup (genRayleighQuotient W M '' {a | a ≠ 0})` over nonzero `a : ι → ℝ`. -/
@[expose] def maxGenRayleigh (W M : Matrix ι ι ℝ) : ℝ :=
  sSup (genRayleighQuotient W M '' {a : ι → ℝ | a ≠ 0})

/-- Definitional unfolding of `maxGenRayleigh`. -/
theorem maxGenRayleigh_def (W M : Matrix ι ι ℝ) :
    maxGenRayleigh W M = sSup (genRayleighQuotient W M '' {a : ι → ℝ | a ≠ 0}) := rfl

/-- Brooks–Gelman Multivariate PSRF `√(maxGenRayleigh (withinChainCov θ) (pooledChainCov θ))`. -/
@[expose] def mpsrf (θ : Fin m → Fin l → (ι → ℝ)) : ℝ :=
  √(maxGenRayleigh (withinChainCov θ) (pooledChainCov θ))

/-- Definitional unfolding of `mpsrf`. -/
theorem mpsrf_def (θ : Fin m → Fin l → (ι → ℝ)) :
    mpsrf θ = √(maxGenRayleigh (withinChainCov θ) (pooledChainCov θ)) := rfl

/-- Nonnegativity of `mpsrf θ`. -/
theorem mpsrf_nonneg (θ : Fin m → Fin l → (ι → ℝ)) : 0 ≤ mpsrf θ :=
  Real.sqrt_nonneg _

/-- On nonempty `ι`, the nonzero generalized Rayleigh quotient set is nonempty. -/
theorem nonempty_image_genRayleighQuotient [Nonempty ι] (W M : Matrix ι ι ℝ) :
    (genRayleighQuotient W M '' {a : ι → ℝ | a ≠ 0}).Nonempty := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact ⟨genRayleighQuotient W M (fun _ ↦ 1), fun _ ↦ 1, fun h ↦ by simpa using congrFun h i₀, rfl⟩

private lemma dotProduct_mulVec_symm {A : Matrix ι ι ℝ} (hA : A.IsSymm) (x y : ι → ℝ) :
    dotProduct (A *ᵥ x) y = dotProduct x (A *ᵥ y) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq]

private lemma dotProduct_self_pos_of_ne_zero {u : ι → ℝ} (hu : u ≠ 0) : 0 < dotProduct u u := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu
  exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (u i))
    ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩

end FiniteIndex

end PsrfAndRayleighDefs

section WhitenedSpectralTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Symmetric inverse square root `W^(-1/2)` of a positive-definite real matrix `W`. -/
@[expose] def posDefInvSqrtMat {W : Matrix ι ι ℝ} (hW : W.PosDef) : Matrix ι ι ℝ :=
  (hW.1.eigenvectorUnitary : Matrix ι ι ℝ) * Matrix.diagonal (fun i ↦ (√(hW.1.eigenvalues i))⁻¹) *
    (hW.1.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ

/-- Definitional unfolding of `posDefInvSqrtMat`. -/
theorem posDefInvSqrtMat_def {W : Matrix ι ι ℝ} (hW : W.PosDef) :
    posDefInvSqrtMat hW = (hW.1.eigenvectorUnitary : Matrix ι ι ℝ) *
      Matrix.diagonal (fun i ↦ (√(hW.1.eigenvalues i))⁻¹) *
      (hW.1.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := rfl

/-- Entrywise spectral expansion of `posDefInvSqrtMat`. -/
@[simp, grind =] theorem posDefInvSqrtMat_apply {W : Matrix ι ι ℝ} (hW : W.PosDef) (i₁ i₂ : ι) :
    posDefInvSqrtMat hW i₁ i₂ = ∑ k : ι, (hW.1.eigenvectorUnitary : Matrix ι ι ℝ) i₁ k *
      (√(hW.1.eigenvalues k))⁻¹ * (hW.1.eigenvectorUnitary : Matrix ι ι ℝ) i₂ k := by
  rw [posDefInvSqrtMat_def, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [Matrix.mul_diagonal]

private abbrev spectralDiag {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (f : ι → ℝ) : Matrix ι ι ℝ :=
  (hA.eigenvectorUnitary : Matrix ι ι ℝ) * Matrix.diagonal f *
    (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ

private def posDefSqrtMat {W : Matrix ι ι ℝ} (hW : W.PosDef) : Matrix ι ι ℝ :=
  spectralDiag hW.1 (fun i ↦ √(hW.1.eigenvalues i))

private lemma eigenvectorUnitary_mul_transpose {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix ι ι ℝ) * (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hA.eigenvectorUnitary

private lemma transpose_mul_eigenvectorUnitary {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ * (hA.eigenvectorUnitary : Matrix ι ι ℝ) = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hA.eigenvectorUnitary

private lemma spectral_decomp_real {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    A = spectralDiag hA hA.eigenvalues := by
  simpa [spectralDiag, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Function.comp_def] using hA.spectral_theorem

private lemma spectralDiag_mul {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (f g : ι → ℝ) :
    spectralDiag hA f * spectralDiag hA g = spectralDiag hA (fun i ↦ f i * g i) := by
  let U : Matrix ι ι ℝ := (hA.eigenvectorUnitary : Matrix ι ι ℝ)
  calc (U * Matrix.diagonal f * Uᵀ) * (U * Matrix.diagonal g * Uᵀ)
    _ = U * (Matrix.diagonal f * (Uᵀ * U) * Matrix.diagonal g) * Uᵀ := by simp [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i ↦ f i * g i) * Uᵀ := by
          rw [transpose_mul_eigenvectorUnitary hA, mul_one, Matrix.diagonal_mul_diagonal]

/-- Symmetry of the inverse square root `posDefInvSqrtMat hW`. -/
theorem isSymm_posDefInvSqrtMat {W : Matrix ι ι ℝ} (hW : W.PosDef) :
    (posDefInvSqrtMat hW).IsSymm := by
  rw [Matrix.IsSymm, posDefInvSqrtMat_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- Real Hermitian property of `posDefInvSqrtMat hW`. -/
theorem isHermitian_posDefInvSqrtMat {W : Matrix ι ι ℝ} (hW : W.PosDef) :
    (posDefInvSqrtMat hW).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_posDefInvSqrtMat hW)

private lemma posDefSqrtMat_mul_self {W : Matrix ι ι ℝ} (hW : W.PosDef) :
    posDefSqrtMat hW * posDefSqrtMat hW = W := by
  rw [posDefSqrtMat, spectralDiag_mul hW.1]
  have hsq : (fun i ↦ √(hW.1.eigenvalues i) * √(hW.1.eigenvalues i)) = hW.1.eigenvalues :=
    funext fun i ↦ Real.mul_self_sqrt (hW.eigenvalues_pos i).le
  rw [hsq, ← spectral_decomp_real hW.1]

private lemma posDefSqrtMat_mul_invSqrt {W : Matrix ι ι ℝ} (hW : W.PosDef) :
    posDefSqrtMat hW * posDefInvSqrtMat hW = 1 := by
  rw [posDefSqrtMat, posDefInvSqrtMat_def, ← show spectralDiag hW.1 _ = _ from rfl,
    spectralDiag_mul hW.1]
  have hone : (fun i ↦ √(hW.1.eigenvalues i) * (√(hW.1.eigenvalues i))⁻¹) = fun _ ↦ (1 : ℝ) :=
    funext fun i ↦ mul_inv_cancel₀ (Real.sqrt_pos.mpr (hW.eigenvalues_pos i)).ne'
  rw [hone, spectralDiag, Matrix.diagonal_one, mul_one, eigenvectorUnitary_mul_transpose hW.1]

private lemma posDefInvSqrtMat_mul_sqrt {W : Matrix ι ι ℝ} (hW : W.PosDef) :
    posDefInvSqrtMat hW * posDefSqrtMat hW = 1 := by
  simpa [posDefSqrtMat, posDefInvSqrtMat_def, ← show spectralDiag hW.1 _ = _ from rfl,
    spectralDiag_mul, mul_comm] using posDefSqrtMat_mul_invSqrt hW

/-- Squaring `posDefInvSqrtMat hW` recovers the matrix inverse `W⁻¹`. -/
theorem posDefInvSqrtMat_mul_self {W : Matrix ι ι ℝ} (hW : W.PosDef) :
    posDefInvSqrtMat hW * posDefInvSqrtMat hW = W⁻¹ := by
  refine (Matrix.inv_eq_right_inv ?_).symm
  calc W * (posDefInvSqrtMat hW * posDefInvSqrtMat hW)
    _ = (posDefSqrtMat hW * posDefSqrtMat hW) * (posDefInvSqrtMat hW * posDefInvSqrtMat hW) := by
          rw [posDefSqrtMat_mul_self hW]
    _ = posDefSqrtMat hW * (posDefSqrtMat hW * posDefInvSqrtMat hW) * posDefInvSqrtMat hW := by
          simp [Matrix.mul_assoc]
    _ = 1 := by rw [posDefSqrtMat_mul_invSqrt hW, mul_one, posDefSqrtMat_mul_invSqrt hW]

private lemma posDefInvSqrtMat_mul_self_middle {W : Matrix ι ι ℝ} (hW : W.PosDef) :
    posDefInvSqrtMat hW * W * posDefInvSqrtMat hW = 1 := by
  calc posDefInvSqrtMat hW * W * posDefInvSqrtMat hW
    _ = posDefInvSqrtMat hW * (posDefSqrtMat hW * posDefSqrtMat hW) * posDefInvSqrtMat hW := by
          congr 2; exact (posDefSqrtMat_mul_self hW).symm
    _ = (posDefInvSqrtMat hW * posDefSqrtMat hW) * (posDefSqrtMat hW * posDefInvSqrtMat hW) := by
          simp [Matrix.mul_assoc]
    _ = 1 := by rw [posDefInvSqrtMat_mul_sqrt hW, posDefSqrtMat_mul_invSqrt hW, mul_one]

/-- The symmetrically whitened matrix `W^(-1/2) * M * W^(-1/2)` for `W.PosDef`. -/
@[expose] def whitenedMatrix {W : Matrix ι ι ℝ} (hW : W.PosDef) (M : Matrix ι ι ℝ) :
    Matrix ι ι ℝ :=
  posDefInvSqrtMat hW * M * posDefInvSqrtMat hW

/-- Definitional unfolding of `whitenedMatrix`. -/
theorem whitenedMatrix_def {W : Matrix ι ι ℝ} (hW : W.PosDef) (M : Matrix ι ι ℝ) :
    whitenedMatrix hW M = posDefInvSqrtMat hW * M * posDefInvSqrtMat hW := rfl

/-- Entrywise evaluation of `whitenedMatrix`. -/
@[simp, grind =] theorem whitenedMatrix_apply {W : Matrix ι ι ℝ} (hW : W.PosDef)
    (M : Matrix ι ι ℝ) (i₁ i₂ : ι) :
    whitenedMatrix hW M i₁ i₂ = (posDefInvSqrtMat hW * M * posDefInvSqrtMat hW) i₁ i₂ := rfl

/-- When `M` is symmetric, `whitenedMatrix hW M` is symmetric. -/
theorem isSymm_whitenedMatrix {W M : Matrix ι ι ℝ} (hW : W.PosDef) (hM : M.IsSymm) :
    (whitenedMatrix hW M).IsSymm := by
  rw [Matrix.IsSymm, whitenedMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
    (isSymm_posDefInvSqrtMat hW).eq, hM.eq, Matrix.mul_assoc]

/-- When `M` is symmetric, `whitenedMatrix hW M` is real Hermitian. -/
theorem isHermitian_whitenedMatrix {W M : Matrix ι ι ℝ} (hW : W.PosDef) (hM : M.IsSymm) :
    (whitenedMatrix hW M).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_whitenedMatrix hW hM)

/-- When `M` is positive semidefinite, `whitenedMatrix hW M` is positive semidefinite. -/
theorem posSemidef_whitenedMatrix {W M : Matrix ι ι ℝ} (hW : W.PosDef) (hM : M.PosSemidef) :
    (whitenedMatrix hW M).PosSemidef := by
  rw [whitenedMatrix_def]
  simpa only [(isHermitian_posDefInvSqrtMat hW).eq] using
    hM.conjTranspose_mul_mul_same (posDefInvSqrtMat hW)

private lemma genRayleighQuotient_eq_whitened {W M : Matrix ι ι ℝ} (hW : W.PosDef) (a : ι → ℝ) :
    genRayleighQuotient W M a =
      dotProduct (posDefSqrtMat hW *ᵥ a) (whitenedMatrix hW M *ᵥ (posDefSqrtMat hW *ᵥ a)) /
      dotProduct (posDefSqrtMat hW *ᵥ a) (posDefSqrtMat hW *ᵥ a) := by
  have ha : posDefInvSqrtMat hW *ᵥ (posDefSqrtMat hW *ᵥ a) = a := by
    rw [Matrix.mulVec_mulVec, posDefInvSqrtMat_mul_sqrt hW, Matrix.one_mulVec]
  have hnum : dotProduct a (M *ᵥ a) =
      dotProduct (posDefSqrtMat hW *ᵥ a) (whitenedMatrix hW M *ᵥ (posDefSqrtMat hW *ᵥ a)) := by
    conv_lhs => rw [← ha]
    rw [dotProduct_mulVec_symm (isSymm_posDefInvSqrtMat hW), whitenedMatrix_def,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hden : dotProduct a (W *ᵥ a) =
      dotProduct (posDefSqrtMat hW *ᵥ a) (posDefSqrtMat hW *ᵥ a) := by
    conv_lhs => rw [← ha]
    rw [dotProduct_mulVec_symm (isSymm_posDefInvSqrtMat hW), Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, posDefInvSqrtMat_mul_self_middle hW, Matrix.one_mulVec]
  rw [genRayleighQuotient_def, hnum, hden]

private lemma hermitian_rayleigh_le_sup'_eigenvalues [Nonempty ι] {S : Matrix ι ι ℝ}
    (hS : S.IsHermitian) {u : ι → ℝ} (hu : u ≠ 0) :
    dotProduct u (S *ᵥ u) / dotProduct u u ≤
      Finset.univ.sup' Finset.univ_nonempty hS.eigenvalues := by
  let U : Matrix ι ι ℝ := (hS.eigenvectorUnitary : Matrix ι ι ℝ)
  let c : ι → ℝ := Uᵀ *ᵥ u
  have hUtU : Uᵀ * U = 1 := transpose_mul_eigenvectorUnitary hS
  have huc : U *ᵥ c = u := by
    dsimp only [c]
    rw [Matrix.mulVec_mulVec, eigenvectorUnitary_mul_transpose hS, Matrix.one_mulVec]
  have hnorm : dotProduct u u = ∑ j : ι, c j * c j := by
    conv_lhs => rw [← huc]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      hUtU, Matrix.one_mulVec]; rfl
  have hquad : dotProduct u (S *ᵥ u) = ∑ j : ι, hS.eigenvalues j * (c j * c j) := by
    conv_lhs => rw [spectral_decomp_real hS]
    have hmul : spectralDiag hS hS.eigenvalues *ᵥ u = U *ᵥ (Matrix.diagonal hS.eigenvalues *ᵥ c) :=
      by dsimp only [spectralDiag, U, c]; rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [hmul, ← huc, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      hUtU, Matrix.one_mulVec]; simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  refine (div_le_iff₀ (dotProduct_self_pos_of_ne_zero hu)).mpr ?_
  rw [hquad, hnorm, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
    (Finset.le_sup' hS.eigenvalues (Finset.mem_univ j)) (mul_self_nonneg (c j))

private lemma exists_hermitian_eigenvector_sup' [Nonempty ι] {S : Matrix ι ι ℝ}
    (hS : S.IsHermitian) : ∃ u : ι → ℝ, u ≠ 0 ∧
      S *ᵥ u = (Finset.univ.sup' Finset.univ_nonempty hS.eigenvalues) • u := by
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty hS.eigenvalues
  let u₀ : ι → ℝ := ⇑(hS.eigenvectorBasis j₀)
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by
    have hsingle := hS.star_eigenvectorUnitary_mulVec j₀
    rw [show (⇑(hS.eigenvectorBasis j₀) : ι → ℝ) = 0 from h0, Matrix.mulVec_zero] at hsingle
    have h01 := congrFun hsingle j₀; simp at h01
  exact ⟨u₀, hu₀_ne, hj₀ ▸ hS.mulVec_eigenvectorBasis j₀⟩

/-- On nonempty `ι`, for `W.PosDef` and `M.IsSymm`, `maxGenRayleigh W M` equals the greatest
eigenvalue of `whitenedMatrix hW M`. -/
theorem maxGenRayleigh_eq_sup'_eigenvalues_whitenedMatrix [Nonempty ι] {W M : Matrix ι ι ℝ}
    (hW : W.PosDef) (hM : M.IsSymm) : maxGenRayleigh W M =
      Finset.univ.sup' Finset.univ_nonempty (isHermitian_whitenedMatrix hW hM).eigenvalues := by
  let hS := isHermitian_whitenedMatrix hW hM
  obtain ⟨u₀, hu₀_ne, hu₀_eig⟩ := exists_hermitian_eigenvector_sup' hS
  let a₀ : ι → ℝ := posDefInvSqrtMat hW *ᵥ u₀
  have hRa₀ : posDefSqrtMat hW *ᵥ a₀ = u₀ := by
    dsimp only [a₀]; rw [Matrix.mulVec_mulVec, posDefSqrtMat_mul_invSqrt hW, Matrix.one_mulVec]
  have ha₀_val : genRayleighQuotient W M a₀ =
      Finset.univ.sup' Finset.univ_nonempty hS.eigenvalues := by
    rw [genRayleighQuotient_eq_whitened hW a₀, hRa₀, hu₀_eig, dotProduct_smul, smul_eq_mul,
      mul_div_assoc, div_self (dotProduct_self_pos_of_ne_zero hu₀_ne).ne', mul_one]
  refine IsGreatest.csSup_eq
    ⟨⟨a₀, mulVec_ne_zero_of_left_inv (posDefSqrtMat_mul_invSqrt hW) hu₀_ne, ha₀_val⟩, ?_⟩
  rintro r ⟨a, ha, rfl⟩; rw [genRayleighQuotient_eq_whitened hW a]
  exact hermitian_rayleigh_le_sup'_eigenvalues hS
    (mulVec_ne_zero_of_left_inv (posDefInvSqrtMat_mul_sqrt hW) ha)

end WhitenedSpectralTheory

section BrooksGelmanTheory

variable {m l : ℕ} {ι : Type*} [Fintype ι]

/-- On nonempty `ι`, when `W.PosDef` and `M.IsSymm`, the nonzero generalized Rayleigh quotients of
`(W, M)` are bounded above. -/
theorem bddAbove_image_genRayleighQuotient [Nonempty ι] {W M : Matrix ι ι ℝ}
    (hW : W.PosDef) (hM : M.IsSymm) :
    BddAbove (genRayleighQuotient W M '' {a : ι → ℝ | a ≠ 0}) := by
  classical
  refine ⟨Finset.univ.sup' Finset.univ_nonempty (isHermitian_whitenedMatrix hW hM).eigenvalues, ?_⟩
  rintro r ⟨a, ha, rfl⟩
  rw [genRayleighQuotient_eq_whitened hW a]
  exact hermitian_rayleigh_le_sup'_eigenvalues (isHermitian_whitenedMatrix hW hM)
    (mulVec_ne_zero_of_left_inv (posDefInvSqrtMat_mul_sqrt hW) ha)

/-- On nonempty `ι`, for `W.PosDef` and `M.IsSymm`, `maxGenRayleigh W M` is the greatest real
eigenvalue of `W⁻¹ * M`. -/
theorem isGreatest_mulVec_inv_mul_maxGenRayleigh [DecidableEq ι] [Nonempty ι]
    {W M : Matrix ι ι ℝ} (hW : W.PosDef) (hM : M.IsSymm) :
    IsGreatest {μ : ℝ | ∃ v : ι → ℝ, v ≠ 0 ∧ (W⁻¹ * M) *ᵥ v = μ • v} (maxGenRayleigh W M) := by
  let hS := isHermitian_whitenedMatrix hW hM
  let μMax := Finset.univ.sup' Finset.univ_nonempty hS.eigenvalues
  constructor
  · obtain ⟨u₀, hu₀_ne, hu₀_eig⟩ := exists_hermitian_eigenvector_sup' hS
    refine ⟨posDefInvSqrtMat hW *ᵥ u₀,
      mulVec_ne_zero_of_left_inv (posDefSqrtMat_mul_invSqrt hW) hu₀_ne, ?_⟩
    rw [maxGenRayleigh_eq_sup'_eigenvalues_whitenedMatrix hW hM, ← posDefInvSqrtMat_mul_self hW]
    calc (posDefInvSqrtMat hW * posDefInvSqrtMat hW * M) *ᵥ (posDefInvSqrtMat hW *ᵥ u₀)
      _ = posDefInvSqrtMat hW *ᵥ (whitenedMatrix hW M *ᵥ u₀) := by
            simp [whitenedMatrix_def, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = μMax • (posDefInvSqrtMat hW *ᵥ u₀) := by rw [hu₀_eig, Matrix.mulVec_smul]
  · rintro μ ⟨v, hv_ne, hv_eig⟩
    have hWdet : IsUnit W.det := isUnit_iff_ne_zero.mpr hW.det_pos.ne'
    have hMv : M *ᵥ v = μ • (W *ᵥ v) := by
      calc M *ᵥ v = (W * W⁻¹ * M) *ᵥ v := by rw [Matrix.mul_nonsing_inv _ hWdet, one_mul]
        _ = W *ᵥ ((W⁻¹ * M) *ᵥ v) := by rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
        _ = μ • (W *ᵥ v) := by rw [hv_eig, Matrix.mulVec_smul]
    have hWpos : 0 < dotProduct v (W *ᵥ v) := by simpa using hW.dotProduct_mulVec_pos hv_ne
    have hray : genRayleighQuotient W M v = μ := by
      rw [genRayleighQuotient_def, hMv, dotProduct_smul, smul_eq_mul,
        mul_div_assoc, div_self hWpos.ne', mul_one]
    exact hray ▸ le_csSup (bddAbove_image_genRayleighQuotient hW hM) ⟨v, hv_ne, rfl⟩

/-- Nonnegativity of `maxGenRayleigh W M` when `W.PosDef` and `M.PosSemidef` on nonempty `ι`. -/
theorem maxGenRayleigh_nonneg [Nonempty ι] {W M : Matrix ι ι ℝ}
    (hW : W.PosDef) (hM : M.PosSemidef) : 0 ≤ maxGenRayleigh W M := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let a₀ : ι → ℝ := fun _ ↦ 1
  have ha₀ : a₀ ≠ 0 := fun h ↦ by simpa [a₀] using congrFun h i₀
  have hnum : 0 ≤ dotProduct a₀ (M *ᵥ a₀) := by simpa using hM.dotProduct_mulVec_nonneg a₀
  have hden : 0 < dotProduct a₀ (W *ᵥ a₀) := by simpa using hW.dotProduct_mulVec_pos ha₀
  exact (div_nonneg hnum hden.le).trans (le_csSup
    (bddAbove_image_genRayleighQuotient hW (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian))
    ⟨a₀, ha₀, rfl⟩)

/-- Affine shift-scale law `maxGenRayleigh W (c • W + d • B) = c + d * maxGenRayleigh W B` under
`W.PosDef`, `0 ≤ d`, and `BddAbove`. -/
theorem maxGenRayleigh_smul_add_smul_of_bddAbove [Nonempty ι] {W B : Matrix ι ι ℝ}
    (hW : W.PosDef) (c : ℝ) {d : ℝ} (hd : 0 ≤ d)
    (hbdd : BddAbove (genRayleighQuotient W B '' {a : ι → ℝ | a ≠ 0})) :
    maxGenRayleigh W (c • W + d • B) = c + d * maxGenRayleigh W B := by
  -- Step 1: Identify the shifted-scaled Rayleigh image as the affine image `(c + d * ·) '' SB`.
  set SB : Set ℝ := genRayleighQuotient W B '' {a : ι → ℝ | a ≠ 0}
  have hSB_ne : SB.Nonempty := nonempty_image_genRayleighQuotient W B
  have hpt : ∀ {a : ι → ℝ}, a ≠ 0 →
      genRayleighQuotient W (c • W + d • B) a = c + d * genRayleighQuotient W B a := fun {a} ha ↦ by
    have hden : 0 < dotProduct a (W *ᵥ a) := by simpa using hW.dotProduct_mulVec_pos ha
    simp only [genRayleighQuotient_def, Matrix.add_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
    rw [add_div, mul_div_assoc, div_self hden.ne', mul_one, mul_div_assoc]
  have himg : genRayleighQuotient W (c • W + d • B) '' {a : ι → ℝ | a ≠ 0} =
      (fun r ↦ c + d * r) '' SB := Set.ext fun y ↦
    ⟨by rintro ⟨a, ha, rfl⟩; exact ⟨genRayleighQuotient W B a, ⟨a, ha, rfl⟩, (hpt ha).symm⟩,
     by rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, hpt ha⟩⟩
  -- Step 2: Compare suprema using monotonicity of `r ↦ c + d * r` for `0 ≤ d`.
  rw [maxGenRayleigh_def, maxGenRayleigh_def, show genRayleighQuotient W B '' _ = SB from rfl, himg]
  have himg_bdd : BddAbove ((fun r ↦ c + d * r) '' SB) := ⟨c + d * sSup SB, by
    rintro _ ⟨r, hr, rfl⟩; linarith [mul_le_mul_of_nonneg_left (le_csSup hbdd hr) hd]⟩
  refine le_antisymm (csSup_le (hSB_ne.image _) ?_) ?_
  · rintro _ ⟨r, hr, rfl⟩; linarith [mul_le_mul_of_nonneg_left (le_csSup hbdd hr) hd]
  · rcases hd.eq_or_lt with rfl | hd_pos
    · obtain ⟨r₀, hr₀⟩ := hSB_ne; simpa using le_csSup himg_bdd ⟨r₀, hr₀, by simp⟩
    · set M := sSup ((fun r ↦ c + d * r) '' SB)
      have hsub : sSup SB ≤ (M - c) / d := csSup_le hSB_ne fun r hr ↦
        (le_div_iff₀ hd_pos).mpr (by linarith [le_csSup himg_bdd ⟨r, hr, rfl⟩])
      have hmul := mul_le_mul_of_nonneg_left hsub hd_pos.le
      rw [mul_div_cancel₀ _ hd_pos.ne'] at hmul; linarith

/-- Affine shift-scale law for `maxGenRayleigh` when `W.PosDef` and `B.IsSymm`. -/
theorem maxGenRayleigh_smul_add_smul [Nonempty ι] {W B : Matrix ι ι ℝ}
    (hW : W.PosDef) (hB : B.IsSymm) (c : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    maxGenRayleigh W (c • W + d • B) = c + d * maxGenRayleigh W B :=
  maxGenRayleigh_smul_add_smul_of_bddAbove hW c hd (bddAbove_image_genRayleighQuotient hW hB)

/-- Scaling identity `maxGenRayleigh W (c • W) = c` for positive-definite `W` on nonempty `ι`. -/
@[simp, grind =] theorem maxGenRayleigh_smul_self [Nonempty ι] {W : Matrix ι ι ℝ}
    (hW : W.PosDef) (c : ℝ) : maxGenRayleigh W (c • W) = c := by
  simpa using maxGenRayleigh_smul_add_smul hW Matrix.isSymm_zero c (le_refl (0 : ℝ))

/-- Exact Brooks–Gelman additive decomposition of `maxGenRayleigh (withinChainCov θ)
(pooledChainCov θ)`. -/
theorem maxGenRayleigh_withinChainCov_pooledChainCov [Nonempty ι]
    {θ : Fin m → Fin l → (ι → ℝ)} (hm : 1 < m) (hl : 1 < l) (hW : (withinChainCov θ).PosDef) :
    maxGenRayleigh (withinChainCov θ) (pooledChainCov θ) = ((l : ℝ) - 1) / (l : ℝ) +
      (((m : ℝ) + 1) / (m : ℝ)) *
        maxGenRayleigh (withinChainCov θ) ((l : ℝ)⁻¹ • betweenChainCov θ) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpool : pooledChainCov θ = (((l : ℝ) - 1) / (l : ℝ)) • withinChainCov θ +
      (((m : ℝ) + 1) / (m : ℝ)) • ((l : ℝ)⁻¹ • betweenChainCov θ) := by
    rw [pooledChainCov_def, smul_smul]; congr 2; field_simp
  rw [hpool]
  exact maxGenRayleigh_smul_add_smul hW ((isSymm_betweenChainCov θ).smul _) _ (by positivity)

/-- Exact Brooks–Gelman square-root identity for `mpsrf θ`. -/
theorem mpsrf_eq_sqrt [Nonempty ι] {θ : Fin m → Fin l → (ι → ℝ)}
    (hm : 1 < m) (hl : 1 < l) (hW : (withinChainCov θ).PosDef) :
    mpsrf θ = √(((l : ℝ) - 1) / (l : ℝ) + (((m : ℝ) + 1) / (m : ℝ)) *
      maxGenRayleigh (withinChainCov θ) ((l : ℝ)⁻¹ • betweenChainCov θ)) := by
  rw [mpsrf_def, maxGenRayleigh_withinChainCov_pooledChainCov hm hl hW]

/-- Spectral characterization of the between-to-within term as the greatest real eigenvalue of
`(withinChainCov θ)⁻¹ * ((l : ℝ)⁻¹ • betweenChainCov θ)`. -/
theorem isGreatest_mulVec_inv_withinChainCov_smul_betweenChainCov [DecidableEq ι] [Nonempty ι]
    {θ : Fin m → Fin l → (ι → ℝ)} (hW : (withinChainCov θ).PosDef) :
    IsGreatest {μ : ℝ | ∃ v : ι → ℝ, v ≠ 0 ∧
      ((withinChainCov θ)⁻¹ * ((l : ℝ)⁻¹ • betweenChainCov θ)) *ᵥ v = μ • v}
      (maxGenRayleigh (withinChainCov θ) ((l : ℝ)⁻¹ • betweenChainCov θ)) :=
  isGreatest_mulVec_inv_mul_maxGenRayleigh hW ((isSymm_betweenChainCov θ).smul _)

/-- Nonnegativity of `maxGenRayleigh (withinChainCov θ) ((l : ℝ)⁻¹ • betweenChainCov θ)`. -/
theorem maxGenRayleigh_withinChainCov_smul_betweenChainCov_nonneg [Nonempty ι]
    {θ : Fin m → Fin l → (ι → ℝ)} (hm : 1 < m) (hW : (withinChainCov θ).PosDef) :
    0 ≤ maxGenRayleigh (withinChainCov θ) ((l : ℝ)⁻¹ • betweenChainCov θ) :=
  maxGenRayleigh_nonneg hW ((posSemidef_betweenChainCov θ hm).smul (by positivity))

/-- Coordinatewise PSRF dominance `psrf θ i ≤ mpsrf θ` for `1 < m`, `1 < l`, and `W.PosDef`. -/
theorem psrf_le_mpsrf {θ : Fin m → Fin l → (ι → ℝ)} (hm : 1 < m) (hl : 1 < l)
    (hW : (withinChainCov θ).PosDef) (i : ι) : psrf θ i ≤ mpsrf θ := by
  classical
  have : Nonempty ι := ⟨i⟩
  rw [psrf_eq_sqrt hW.diag_pos (by omega) (by omega), mpsrf_eq_sqrt hm hl hW]
  refine Real.sqrt_le_sqrt ?_
  have hd : 0 ≤ ((m : ℝ) + 1) / (m : ℝ) := by positivity
  let e : ι → ℝ := Pi.single i 1
  have he_ne : e ≠ 0 := fun h0 ↦ by have h1 := congrFun h0 i; simp [e] at h1
  have hray_e : genRayleighQuotient (withinChainCov θ) ((l : ℝ)⁻¹ • betweenChainCov θ) e =
      ((l : ℝ)⁻¹ * betweenChainCov θ i i) / withinChainCov θ i i := by
    simp [genRayleighQuotient_def, e]
  have hle_ray : ((l : ℝ)⁻¹ * betweenChainCov θ i i) / withinChainCov θ i i ≤
      maxGenRayleigh (withinChainCov θ) ((l : ℝ)⁻¹ • betweenChainCov θ) :=
    hray_e ▸ le_csSup (bddAbove_image_genRayleighQuotient hW ((isSymm_betweenChainCov θ).smul _))
      ⟨e, he_ne, rfl⟩
  linarith [mul_le_mul_of_nonneg_left hle_ray hd]

/-- Uniform dominance of `mpsrf θ` over the maximum univariate PSRF across all coordinates. -/
theorem sup'_psrf_le_mpsrf [Nonempty ι] {θ : Fin m → Fin l → (ι → ℝ)}
    (hm : 1 < m) (hl : 1 < l) (hW : (withinChainCov θ).PosDef) :
    Finset.univ.sup' Finset.univ_nonempty (psrf θ) ≤ mpsrf θ :=
  Finset.sup'_le _ _ fun i _ ↦ psrf_le_mpsrf hm hl hW i

/-- When `betweenChainCov θ = 0` and `(withinChainCov θ).PosDef` on nonempty `ι`,
`mpsrf θ = √(((l : ℝ) - 1) / (l : ℝ))`. -/
theorem mpsrf_eq_sqrt_of_betweenChainCov_eq_zero [Nonempty ι] {θ : Fin m → Fin l → (ι → ℝ)}
    (hW : (withinChainCov θ).PosDef) (hB : betweenChainCov θ = 0) :
    mpsrf θ = √(((l : ℝ) - 1) / (l : ℝ)) := by
  rw [mpsrf_def, pooledChainCov_def, hB, smul_zero, add_zero, maxGenRayleigh_smul_self hW]

/-- When all chain sample means coincide (`1 < m`, `0 < l`) and `(withinChainCov θ).PosDef` on
nonempty `ι`, `mpsrf θ = √(((l : ℝ) - 1) / (l : ℝ))`. -/
theorem mpsrf_eq_sqrt_of_chainMean_eq [Nonempty ι] {θ : Fin m → Fin l → (ι → ℝ)}
    (hm : 1 < m) (hl : 0 < l) (hW : (withinChainCov θ).PosDef)
    (heq : ∀ j₁ j₂ : Fin m, chainMean θ j₁ = chainMean θ j₂) :
    mpsrf θ = √(((l : ℝ) - 1) / (l : ℝ)) :=
  mpsrf_eq_sqrt_of_betweenChainCov_eq_zero hW ((betweenChainCov_eq_zero_iff θ hm hl).mpr heq)

/-- When `betweenChainCov θ = 0`, `1 < l`, and `(withinChainCov θ).PosDef` on nonempty `ι`,
`mpsrf θ < 1`. -/
theorem mpsrf_lt_one_of_betweenChainCov_eq_zero [Nonempty ι] {θ : Fin m → Fin l → (ι → ℝ)}
    (hl : 1 < l) (hW : (withinChainCov θ).PosDef) (hB : betweenChainCov θ = 0) : mpsrf θ < 1 := by
  rw [mpsrf_eq_sqrt_of_betweenChainCov_eq_zero hW hB]
  have hl0 : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
  have hl1 : (0 : ℝ) < (l : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hl)
  exact (Real.sqrt_lt_sqrt (div_nonneg hl1.le hl0.le)
    ((div_lt_one hl0).mpr (by linarith))).trans_eq Real.sqrt_one

/-- Large-chain asymptotic limit `√(((l : ℝ) - 1) / (l : ℝ)) → 1` as `l → ∞`. -/
theorem tendsto_sqrt_sub_one_div_atTop :
    Filter.Tendsto (fun l : ℕ ↦ √(((l : ℝ) - 1) / (l : ℝ))) Filter.atTop (nhds 1) := by
  have hinner : Filter.Tendsto (fun l : ℕ ↦ ((l : ℝ) - 1) / (l : ℝ)) Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun l : ℕ ↦ 1 - (l : ℝ)⁻¹) Filter.atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with l hl
    have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  have hsqrt := (Real.continuous_sqrt.tendsto 1).comp hinner
  rwa [Real.sqrt_one] at hsqrt

private lemma vecMulVec_mulVec_self (A : Matrix ι ι ℝ) (u : ι → ℝ) :
    Matrix.vecMulVec (A *ᵥ u) (A *ᵥ u) = A * Matrix.vecMulVec u u * Aᵀ := by
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose,
    Matrix.transpose_transpose]

private lemma chainMean_affine_of_pos (θ : Fin m → Fin l → (ι → ℝ)) (A : Matrix ι ι ℝ)
    (b : ι → ℝ) (hl : 0 < l) (j : Fin m) :
    chainMean (fun j c ↦ A *ᵥ θ j c + b) j = A *ᵥ chainMean θ j + b := by
  have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
  rw [chainMean_def, chainMean_def, Finset.sum_add_distrib, ← Matrix.mulVec_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_add,
    ← Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hl0, one_smul]

private lemma grandMean_affine_of_pos (θ : Fin m → Fin l → (ι → ℝ)) (A : Matrix ι ι ℝ)
    (b : ι → ℝ) (hm : 0 < m) (hl : 0 < l) :
    grandMean (fun j c ↦ A *ᵥ θ j c + b) = A *ᵥ grandMean θ + b := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hsum : ∑ j : Fin m, chainMean (fun j c ↦ A *ᵥ θ j c + b) j =
      ∑ j : Fin m, (A *ᵥ chainMean θ j + b) :=
    Finset.sum_congr rfl fun j _ ↦ chainMean_affine_of_pos θ A b hl j
  rw [grandMean_def, grandMean_def, hsum, Finset.sum_add_distrib, ← Matrix.mulVec_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_add,
    ← Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hm0, one_smul]

/-- Congruence transformation of `withinChainCov` under `θ' j c = A *ᵥ θ j c + b`. -/
theorem withinChainCov_affine (θ : Fin m → Fin l → (ι → ℝ)) (A : Matrix ι ι ℝ) (b : ι → ℝ) :
    withinChainCov (fun j c ↦ A *ᵥ θ j c + b) = A * withinChainCov θ * Aᵀ := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp [withinChainCov_def]
  · have hcent : ∀ j c, (A *ᵥ θ j c + b) - chainMean (fun j c ↦ A *ᵥ θ j c + b) j =
        A *ᵥ (θ j c - chainMean θ j) := fun j c ↦ by
      rw [chainMean_affine_of_pos θ A b hl j, add_sub_add_right_eq_sub, ← Matrix.mulVec_sub]
    simp only [withinChainCov_def, hcent, vecMulVec_mulVec_self, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_sum, Matrix.sum_mul]

/-- Congruence transformation of `betweenChainCov` under `θ' j c = A *ᵥ θ j c + b`. -/
theorem betweenChainCov_affine (θ : Fin m → Fin l → (ι → ℝ)) (A : Matrix ι ι ℝ) (b : ι → ℝ) :
    betweenChainCov (fun j c ↦ A *ᵥ θ j c + b) = A * betweenChainCov θ * Aᵀ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [betweenChainCov_def]
  · rcases Nat.eq_zero_or_pos l with rfl | hl
    · simp [betweenChainCov_def]
    · have hcent : ∀ j, chainMean (fun j c ↦ A *ᵥ θ j c + b) j -
          grandMean (fun j c ↦ A *ᵥ θ j c + b) = A *ᵥ (chainMean θ j - grandMean θ) := fun j ↦ by
        rw [chainMean_affine_of_pos θ A b hl j, grandMean_affine_of_pos θ A b hm hl,
          add_sub_add_right_eq_sub, ← Matrix.mulVec_sub]
      simp only [betweenChainCov_def, hcent, vecMulVec_mulVec_self, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]

/-- Congruence transformation of `pooledChainCov` under `θ' j c = A *ᵥ θ j c + b`. -/
theorem pooledChainCov_affine (θ : Fin m → Fin l → (ι → ℝ)) (A : Matrix ι ι ℝ) (b : ι → ℝ) :
    pooledChainCov (fun j c ↦ A *ᵥ θ j c + b) = A * pooledChainCov θ * Aᵀ := by
  rw [pooledChainCov_def, pooledChainCov_def, withinChainCov_affine, betweenChainCov_affine,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul]

section AffineInvertible

variable [DecidableEq ι]

/-- Positive definiteness of `withinChainCov` is preserved under invertible `A` (`IsUnit A.det`). -/
theorem posDef_withinChainCov_affine {θ : Fin m → Fin l → (ι → ℝ)} {A : Matrix ι ι ℝ}
    (hA : IsUnit A.det) (b : ι → ℝ) (hW : (withinChainCov θ).PosDef) :
    (withinChainCov (fun j c ↦ A *ᵥ θ j c + b)).PosDef := by
  have hAu : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr hA
  rw [withinChainCov_affine, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    ← Matrix.star_eq_conjTranspose]
  exact (Matrix.IsUnit.posDef_star_right_conjugate_iff hAu).mpr hW

/-- Congruence invariance of `maxGenRayleigh` under invertible `A` (`IsUnit A.det`). -/
theorem maxGenRayleigh_conj_transpose (W M : Matrix ι ι ℝ) {A : Matrix ι ι ℝ}
    (hA : IsUnit A.det) : maxGenRayleigh (A * W * Aᵀ) (A * M * Aᵀ) = maxGenRayleigh W M := by
  have hAt : IsUnit Aᵀ.det := by simpa [Matrix.det_transpose] using hA
  have hpt : ∀ a : ι → ℝ,
      genRayleighQuotient (A * W * Aᵀ) (A * M * Aᵀ) a = genRayleighQuotient W M (Aᵀ *ᵥ a) := by
    intro a
    have hquad : ∀ Q : Matrix ι ι ℝ,
        dotProduct a ((A * Q * Aᵀ) *ᵥ a) = dotProduct (Aᵀ *ᵥ a) (Q *ᵥ (Aᵀ *ᵥ a)) := fun Q ↦ by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [genRayleighQuotient_def, genRayleighQuotient_def, hquad M, hquad W]
  have hset : genRayleighQuotient (A * W * Aᵀ) (A * M * Aᵀ) '' {a : ι → ℝ | a ≠ 0} =
      genRayleighQuotient W M '' {a : ι → ℝ | a ≠ 0} := Set.ext fun r ↦
    ⟨by rintro ⟨a, ha, rfl⟩
        exact ⟨Aᵀ *ᵥ a, mulVec_ne_zero_of_left_inv (Matrix.nonsing_inv_mul _ hAt) ha, (hpt a).symm⟩,
     by rintro ⟨u, hu, rfl⟩; let a : ι → ℝ := (Aᵀ)⁻¹ *ᵥ u
        have hAta : Aᵀ *ᵥ a = u := by
          dsimp only [a]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hAt, Matrix.one_mulVec]
        exact ⟨a, fun h0 ↦ hu (by rw [← hAta, h0, Matrix.mulVec_zero]), by rw [hpt a, hAta]⟩⟩
  rw [maxGenRayleigh_def, maxGenRayleigh_def, hset]

/-- Nonsingular affine reparameterization invariance of Brooks–Gelman's MPSRF (`IsUnit A.det`). -/
theorem mpsrf_affine (θ : Fin m → Fin l → (ι → ℝ)) {A : Matrix ι ι ℝ} (hA : IsUnit A.det)
    (b : ι → ℝ) : mpsrf (fun j c ↦ A *ᵥ θ j c + b) = mpsrf θ := by
  rw [mpsrf_def, mpsrf_def, withinChainCov_affine, pooledChainCov_affine,
    maxGenRayleigh_conj_transpose _ _ hA]

end AffineInvertible

end BrooksGelmanTheory

/-! ### 3. Domain-Authentic Two-Dimensional Witnesses -/

section Witnesses

/-- Concrete `m = 2, l = 3, ι = Fin 2` draw array witnessing `(withinChainCov θ).PosDef`,
`betweenChainCov θ ≠ 0`, `psrf θ i ≤ mpsrf θ`, strict `sup' psrf < mpsrf` (`√(20 / 3) < √(38 / 3)`),
and `¬ ((withinChainCov θ)⁻¹ * ((3 : ℝ)⁻¹ • betweenChainCov θ)).PosDef`. -/
theorem exists_fin2_gelmanRubin_mpsrf_witness :
    ∃ θ : Fin 2 → Fin 3 → (Fin 2 → ℝ),
      (withinChainCov θ).PosDef ∧ betweenChainCov θ ≠ 0 ∧
      (∀ i : Fin 2, psrf θ i ≤ mpsrf θ) ∧
      Finset.univ.sup' Finset.univ_nonempty (psrf θ) < mpsrf θ ∧
      ¬ ((withinChainCov θ)⁻¹ * ((3 : ℝ)⁻¹ • betweenChainCov θ)).PosDef := by
  -- Step 1: Define the two-chain bivariate draw array and compute sample means and covariances.
  let θ : Fin 2 → Fin 3 → (Fin 2 → ℝ) := fun j c ↦
    if j = 0 then if c = 0 then ![1, 0] else if c = 1 then ![-1, 0] else ![0, 0]
    else if c = 0 then ![2, 3] else if c = 1 then ![2, 1] else ![2, 2]
  have hcm0 : chainMean θ 0 = ![0, 0] := by
    ext i; fin_cases i <;> simp [chainMean_apply, Fin.sum_univ_three, θ]
  have hcm1 : chainMean θ 1 = ![2, 2] := by
    ext i; fin_cases i <;> norm_num [chainMean_apply, Fin.sum_univ_three, θ]
  have hgm : grandMean θ = ![1, 1] := by
    ext i; rw [grandMean_apply, Fin.sum_univ_two, hcm0, hcm1]; fin_cases i <;> simp
  have hW_eq : withinChainCov θ = ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    ext i₁ i₂; rw [withinChainCov_apply, Fin.sum_univ_two]
    fin_cases i₁ <;> fin_cases i₂ <;>
      norm_num [Fin.sum_univ_three, hcm0, hcm1, θ, Matrix.one_apply]
  have hB_eq : betweenChainCov θ = Matrix.of (fun _ _ : Fin 2 ↦ (6 : ℝ)) := by
    ext i₁ i₂; rw [betweenChainCov_apply, Fin.sum_univ_two, hcm0, hcm1, hgm]
    fin_cases i₁ <;> fin_cases i₂ <;> norm_num
  have hV_eq : pooledChainCov θ =
      Matrix.of (fun i₁ i₂ : Fin 2 ↦ if i₁ = i₂ then (10 / 3 : ℝ) else 3) := by
    ext i₁ i₂; rw [pooledChainCov_apply, hW_eq, hB_eq]
    fin_cases i₁ <;> fin_cases i₂ <;> norm_num [Matrix.one_apply]
  -- Step 2: Verify positive definiteness of `W`, nonzero `B`, and strict `sup' psrf < mpsrf`.
  have hW_pd : (withinChainCov θ).PosDef :=
    hW_eq ▸ (Matrix.PosDef.one (n := Fin 2) (R := ℝ)).smul (by norm_num)
  have hB_ne : betweenChainCov θ ≠ 0 := fun h0 ↦ by
    have h60 : betweenChainCov θ 0 0 = 0 := by rw [h0, Matrix.zero_apply]
    rw [hB_eq] at h60; norm_num at h60
  have hpsrf : ∀ i : Fin 2, psrf θ i = √(20 / 3) := fun i ↦ by
    rw [psrf_def, hV_eq, hW_eq]; congr 1; fin_cases i <;> norm_num
  have hsup_psrf : Finset.univ.sup' Finset.univ_nonempty (psrf θ) = √(20 / 3) :=
    le_antisymm (Finset.sup'_le _ _ fun i _ ↦ le_of_eq (hpsrf i)) (by simp [hpsrf 0])
  have hray_diag : genRayleighQuotient (withinChainCov θ) (pooledChainCov θ) ![1, 1] = 38 / 3 := by
    rw [genRayleighQuotient_def, hW_eq, hV_eq]
    norm_num [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have ha11 : (![(1 : ℝ), 1] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by have h1 := congrFun h0 0; simp at h1
  have h38_le : (38 / 3 : ℝ) ≤ maxGenRayleigh (withinChainCov θ) (pooledChainCov θ) :=
    hray_diag ▸ le_csSup (bddAbove_image_genRayleighQuotient hW_pd (isSymm_pooledChainCov θ))
      ⟨![1, 1], ha11, rfl⟩
  have hstrict : Finset.univ.sup' Finset.univ_nonempty (psrf θ) < mpsrf θ := by
    rw [hsup_psrf, mpsrf_def]
    exact lt_of_lt_of_le (Real.sqrt_lt_sqrt (by positivity) (by norm_num))
      (Real.sqrt_le_sqrt h38_le)
  -- Step 3: Assemble the witness together with rank-deficiency non-positive-definiteness.
  refine ⟨θ, hW_pd, hB_ne, fun i ↦ psrf_le_mpsrf (by decide) (by decide) hW_pd i, hstrict, ?_⟩
  exact not_posDef_inv_mul_smul_betweenChainCov (l := 3) θ (withinChainCov θ) (by decide) (by simp)

/-- Concrete positive-definite `2 × 2` real matrices `W, B` with `¬ (W⁻¹ * B).IsSymm`. -/
theorem exists_fin2_posDef_not_isSymm_inv_mul :
    ∃ W B : Matrix (Fin 2) (Fin 2) ℝ, W.PosDef ∧ B.PosDef ∧ ¬ (W⁻¹ * B).IsSymm := by
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (2 : ℝ) else 1
  have hW : W.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hBs : B.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  have hB : B.PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos hBs fun x hx ↦ by
    have hx01 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra hnot; push Not at hnot; apply hx; ext i; fin_cases i <;> simp [hnot.1, hnot.2]
    have hsq : 0 < x 0 ^ 2 + x 1 ^ 2 := hx01.elim
      (fun h0 ↦ add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _))
      (fun h1 ↦ add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1))
    have hquad : star x ⬝ᵥ (B *ᵥ x) = x 0 ^ 2 + x 1 ^ 2 + (x 0 + x 1) ^ 2 := by
      simp only [B, star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
        ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero]; ring
    rw [hquad]; nlinarith [sq_nonneg (x 0 + x 1)]
  have hWinv : W⁻¹ = Matrix.diagonal ![1, (1 / 2 : ℝ)] :=
    Matrix.inv_eq_right_inv <| by ext i j; fin_cases i <;> fin_cases j <;> simp [W]
  refine ⟨W, B, hW, hB, fun hsym ↦ ?_⟩
  have h01 := congrFun (congrFun hsym.eq 0) 1
  simp [hWinv, B, Matrix.mul_apply, Fin.sum_univ_two] at h01

end Witnesses

end ProbabilityTheory
