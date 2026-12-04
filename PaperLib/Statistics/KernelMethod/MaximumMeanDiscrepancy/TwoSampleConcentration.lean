/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.KernelMethod.MaximumMeanDiscrepancy.BoundedDifferencesMMD
public import PaperLib.Statistics.KernelMethod.MaximumMeanDiscrepancy.CharacteristicKernelMMD
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Analysis.PositiveDefinite.KernelMeanEmbedding
import PaperLib.MeasureTheory.OptimalTransport.IntegralProbabilityMetric.Basic
import PaperLib.NumericalAnalysis.Approximation.ExponentialKernel
import PaperLib.NumericalAnalysis.Approximation.Kernel
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov
import TauCeti.Analysis.PositiveDefinite.Kernel.MeanEmbedding
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Two-Sample MMD U- and V-Statistics, Bias, Variance, and Concentration

This module develops finite-sample two-sample MMD estimators and concentration bounds under
standard Lean axioms (`0` `sorry`, `0` custom axioms) in `namespace PaperLib.ProbabilityTheory`,
extending `PaperLib.ProbabilityTheory.populationMMDSq`, `PaperLib.ProbabilityTheory.mmd`,
`PaperLib.ProbabilityTheory.sampleFeatureMean`, and `MeasureTheory.rkhsUnitBall`, pairing 1-to-1:

1. **Two-sample U-statistic and V-statistic estimators**:
   Defines `twoSampleMMDUStat`, `twoSampleMMDVStat`, `twoSampleMMDVStatGen`,
   `twoSampleEmpiricalMMD`, and `twoSampleEmpiricalMMDGen`, together with Hilbert-space feature norm
   identities and sample-permutation/symmetry properties.
2. **Unbiasedness and V-statistic bias**:
   Proves exact unbiasedness of `twoSampleMMDUStat` (`twoSampleMMDUStat_unbiased`) and exact
   expectation plus `O(n⁻¹)` non-negative bias bounds for `twoSampleMMDVStat`
   (`twoSampleMMDVStat_expectation_eq`, `twoSampleMMDVStat_bias_le`).
3. **`O(n⁻¹)` variance bounds**:
   Proves bounded-differences variance bounds `twoSampleMMDUStat_variance_le` and
   `twoSampleMMDVStat_variance_le`.
4. **Rademacher complexity and McDiarmid finite-sample concentration**:
   Defines `sampleAbsRademacherComplexity` and `sampleRademacherComplexity`, proves RKHS
   unit-ball empirical Rademacher complexity bounds (`empiricalRademacherBound_rkhs`,
   `oneSidedEmpiricalRademacherBound_rkhs`), null expectation bounds
   (`twoSampleEmpiricalMMD_expectation_le_of_eq`), and McDiarmid exponential tail concentration
   (`empiricalMMD_concentration_bound`).
5. **Non-vacuity witness**:
   Internally verifies the Gaussian RBF sample expectation and null tail bound on standard normal
   samples.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal InnerProductSpace

namespace PaperLib.ProbabilityTheory

/-! ### 1. Two-Sample U-Statistic and V-Statistic Estimators -/

section TwoSampleEstimators

variable {X : Type*}

/-- Unbiased two-sample U-statistic estimator of squared MMD on paired samples `ξ, η : Fin n → X`.
-/
@[expose] noncomputable def twoSampleMMDUStat (k : X → X → ℝ) {n : ℕ} (ξ η : Fin n → X) : ℝ :=
  ((n * (n - 1) : ℕ) : ℝ)⁻¹ * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
    (k (ξ i) (ξ j) + k (η i) (η j) - k (ξ i) (η j) - k (ξ j) (η i))

/-- Unapplied definitional unfolding of `twoSampleMMDUStat`. -/
theorem twoSampleMMDUStat_def (k : X → X → ℝ) (n : ℕ) :
    twoSampleMMDUStat k (n := n) = fun ξ η ↦ ((n * (n - 1) : ℕ) : ℝ)⁻¹ *
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        (k (ξ i) (ξ j) + k (η i) (η j) - k (ξ i) (η j) - k (ξ j) (η i)) := rfl

/-- Pointwise evaluation formula for `twoSampleMMDUStat`. -/
@[grind =] theorem twoSampleMMDUStat_apply (k : X → X → ℝ) {n : ℕ} (ξ η : Fin n → X) :
    twoSampleMMDUStat k ξ η = ((n * (n - 1) : ℕ) : ℝ)⁻¹ *
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        (k (ξ i) (ξ j) + k (η i) (η j) - k (ξ i) (η j) - k (ξ j) (η i)) := rfl

/-- On empty samples (`n = 0`), `twoSampleMMDUStat` vanishes. -/
@[simp, grind =] theorem twoSampleMMDUStat_zero (k : X → X → ℝ) (ξ η : Fin 0 → X) :
    twoSampleMMDUStat k ξ η = 0 := by simp [twoSampleMMDUStat]

/-- On singleton samples (`n = 1`), `twoSampleMMDUStat` vanishes. -/
@[simp, grind =] theorem twoSampleMMDUStat_one (k : X → X → ℝ) (ξ η : Fin 1 → X) :
    twoSampleMMDUStat k ξ η = 0 := by simp [twoSampleMMDUStat]

private lemma sum_erase_cross_swap {n : ℕ} (f : Fin n → Fin n → ℝ) :
    (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, f i j) =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, f j i := by
  have h : ∀ g : Fin n → Fin n → ℝ, (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, g i j) =
      ∑ i : Fin n, ∑ j : Fin n, if i ≠ j then g i j else 0 := fun g ↦
    Finset.sum_congr rfl fun i _ ↦ by
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext j; simp [ne_comm]) fun _ _ ↦ rfl
  rw [h f, h (fun i j ↦ f j i), Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    by_cases hij : i = j <;> simp [hij, ne_comm]

/-- Symmetry of `twoSampleMMDUStat` in the two samples `ξ` and `η` when `k` is symmetric. -/
theorem twoSampleMMDUStat_symm {k : X → X → ℝ} (hsymm : ∀ x y, k x y = k y x)
    {n : ℕ} (ξ η : Fin n → X) : twoSampleMMDUStat k ξ η = twoSampleMMDUStat k η ξ := by
  rw [twoSampleMMDUStat_apply, twoSampleMMDUStat_apply]; congr 1
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, k (ξ i) (η j)) =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, k (η i) (ξ j) :=
    (sum_erase_cross_swap (fun i j ↦ k (ξ i) (η j))).trans
      (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hsymm (ξ j) (η i))
  have h2 : (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, k (ξ j) (η i)) =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, k (η j) (ξ i) :=
    (sum_erase_cross_swap (fun i j ↦ k (ξ j) (η i))).trans
      (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hsymm (ξ i) (η j))
  rw [h1, h2]; ring

/-- Biased two-sample V-statistic estimator of squared MMD on equal-size samples `ξ, η : Fin n → X`.
-/
@[expose] noncomputable def twoSampleMMDVStat (k : X → X → ℝ) {n : ℕ} (ξ η : Fin n → X) : ℝ :=
  ((n : ℝ) ^ 2)⁻¹ * ((∑ i : Fin n, ∑ j : Fin n, k (ξ i) (ξ j)) +
    (∑ i : Fin n, ∑ j : Fin n, k (η i) (η j)) - 2 * (∑ i : Fin n, ∑ j : Fin n, k (ξ i) (η j)))

/-- Unapplied definitional unfolding of `twoSampleMMDVStat`. -/
theorem twoSampleMMDVStat_def (k : X → X → ℝ) (n : ℕ) :
    twoSampleMMDVStat k (n := n) = fun ξ η ↦ ((n : ℝ) ^ 2)⁻¹ *
      ((∑ i : Fin n, ∑ j : Fin n, k (ξ i) (ξ j)) +
       (∑ i : Fin n, ∑ j : Fin n, k (η i) (η j)) -
       2 * (∑ i : Fin n, ∑ j : Fin n, k (ξ i) (η j))) := rfl

/-- Pointwise evaluation formula for `twoSampleMMDVStat`. -/
@[grind =] theorem twoSampleMMDVStat_apply (k : X → X → ℝ) {n : ℕ} (ξ η : Fin n → X) :
    twoSampleMMDVStat k ξ η = ((n : ℝ) ^ 2)⁻¹ *
      ((∑ i : Fin n, ∑ j : Fin n, k (ξ i) (ξ j)) +
       (∑ i : Fin n, ∑ j : Fin n, k (η i) (η j)) -
       2 * (∑ i : Fin n, ∑ j : Fin n, k (ξ i) (η j))) := rfl

/-- On empty samples (`n = 0`), `twoSampleMMDVStat` vanishes. -/
@[simp, grind =] theorem twoSampleMMDVStat_zero (k : X → X → ℝ) (ξ η : Fin 0 → X) :
    twoSampleMMDVStat k ξ η = 0 := by simp [twoSampleMMDVStat]

/-- Symmetry of `twoSampleMMDVStat` in `ξ` and `η` when `k` is symmetric. -/
theorem twoSampleMMDVStat_symm {k : X → X → ℝ} (hsymm : ∀ x y, k x y = k y x)
    {n : ℕ} (ξ η : Fin n → X) : twoSampleMMDVStat k ξ η = twoSampleMMDVStat k η ξ := by
  rw [twoSampleMMDVStat_apply, twoSampleMMDVStat_apply,
    Finset.sum_comm (f := fun i j ↦ k (ξ i) (η j))]
  simp_rw [hsymm]; ring

/-- General two-sample V-statistic estimator of squared MMD for unequal sample sizes `m` and `n`.
-/
@[expose] noncomputable def twoSampleMMDVStatGen (k : X → X → ℝ) {m n : ℕ}
    (ξ : Fin m → X) (η : Fin n → X) : ℝ :=
  ((m : ℝ) ^ 2)⁻¹ * (∑ i : Fin m, ∑ j : Fin m, k (ξ i) (ξ j)) +
    ((n : ℝ) ^ 2)⁻¹ * (∑ i : Fin n, ∑ j : Fin n, k (η i) (η j)) -
    2 * (((m : ℝ) * (n : ℝ))⁻¹ * (∑ i : Fin m, ∑ j : Fin n, k (ξ i) (η j)))

/-- Pointwise evaluation formula for `twoSampleMMDVStatGen`. -/
@[grind =] theorem twoSampleMMDVStatGen_apply (k : X → X → ℝ) {m n : ℕ}
    (ξ : Fin m → X) (η : Fin n → X) : twoSampleMMDVStatGen k ξ η =
      ((m : ℝ) ^ 2)⁻¹ * (∑ i : Fin m, ∑ j : Fin m, k (ξ i) (ξ j)) +
        ((n : ℝ) ^ 2)⁻¹ * (∑ i : Fin n, ∑ j : Fin n, k (η i) (η j)) -
        2 * (((m : ℝ) * (n : ℝ))⁻¹ * (∑ i : Fin m, ∑ j : Fin n, k (ξ i) (η j))) := rfl

/-- For equal sample sizes `m = n`, `twoSampleMMDVStatGen` coincides with `twoSampleMMDVStat`. -/
theorem twoSampleMMDVStatGen_eq_twoSampleMMDVStat (k : X → X → ℝ) {n : ℕ} (ξ η : Fin n → X) :
    twoSampleMMDVStatGen k ξ η = twoSampleMMDVStat k ξ η := by
  rw [twoSampleMMDVStatGen_apply, twoSampleMMDVStat_apply, ← sq]; ring

/-- **Hilbert-space norm identity for `twoSampleMMDVStatGen`**. -/
theorem twoSampleMMDVStatGen_eq_norm_sub_sq {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    {m n : ℕ} (ξ : Fin m → X) (η : Fin n → X) :
    twoSampleMMDVStatGen k ξ η = ‖sampleFeatureMean hk ξ - sampleFeatureMean hk η‖ ^ 2 := by
  have h := norm_smul_sampleFeatureMean_sub_sq hk 1 1 ξ η
  simp only [one_smul, one_pow, one_mul, mul_one] at h
  rw [twoSampleMMDVStatGen_apply, h]; ring

/-- **Hilbert-space norm identity for `twoSampleMMDVStat`**. -/
theorem twoSampleMMDVStat_eq_norm_sub_sq {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    {n : ℕ} (ξ η : Fin n → X) :
    twoSampleMMDVStat k ξ η = ‖sampleFeatureMean hk ξ - sampleFeatureMean hk η‖ ^ 2 := by
  rw [← twoSampleMMDVStatGen_eq_twoSampleMMDVStat, twoSampleMMDVStatGen_eq_norm_sub_sq hk]

/-- Nonnegativity of `twoSampleMMDVStatGen` for positive-semidefinite kernels. -/
theorem twoSampleMMDVStatGen_nonneg {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    {m n : ℕ} (ξ : Fin m → X) (η : Fin n → X) : 0 ≤ twoSampleMMDVStatGen k ξ η :=
  (twoSampleMMDVStatGen_eq_norm_sub_sq hk ξ η).symm ▸ sq_nonneg _

/-- Nonnegativity of `twoSampleMMDVStat` for positive-semidefinite kernels. -/
theorem twoSampleMMDVStat_nonneg {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    {n : ℕ} (ξ η : Fin n → X) : 0 ≤ twoSampleMMDVStat k ξ η :=
  (twoSampleMMDVStat_eq_norm_sub_sq hk ξ η).symm ▸ sq_nonneg _

/-- Algebraic decomposition relating `twoSampleMMDVStat` to `twoSampleMMDUStat` plus diagonal
terms. -/
theorem twoSampleMMDVStat_eq_twoSampleMMDUStat_add_diag (k : X → X → ℝ) {n : ℕ}
    (ξ η : Fin n → X) : (n : ℝ) ^ 2 * twoSampleMMDVStat k ξ η =
      ((n * (n - 1) : ℕ) : ℝ) * twoSampleMMDUStat k ξ η +
        ∑ i : Fin n, (k (ξ i) (ξ i) + k (η i) (η i) - 2 * k (ξ i) (η i)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [twoSampleMMDVStat_apply, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hn0), one_mul]
    rcases eq_or_ne n 1 with rfl | hn1
    · rw [twoSampleMMDUStat_one, mul_zero, zero_add]; simp_rw [Fin.sum_univ_one]
    · have hprod0 : (((n * (n - 1) : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr
        (mul_ne_zero hn.ne' (Nat.sub_ne_zero_of_lt (lt_of_le_of_ne hn hn1.symm)))
      rw [twoSampleMMDUStat_apply, ← mul_assoc, mul_inv_cancel₀ hprod0, one_mul]
      have hsplit (f : Fin n → Fin n → ℝ) : (∑ i, ∑ j, f i j) =
          (∑ i, ∑ j ∈ Finset.univ.erase i, f i j) + ∑ i, f i i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_erase_add Finset.univ (f i)
          (Finset.mem_univ i)).symm
      rw [hsplit (fun i j ↦ k (ξ i) (ξ j)), hsplit (fun i j ↦ k (η i) (η j)),
        hsplit (fun i j ↦ k (ξ i) (η j))]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        sum_erase_cross_swap (fun i j ↦ k (ξ i) (η j)), mul_add, ← Finset.mul_sum]
      ring

/-- Unsquared empirical two-sample MMD estimator `Real.sqrt (twoSampleMMDVStat k ξ η)`. -/
@[expose] noncomputable def twoSampleEmpiricalMMD (k : X → X → ℝ) {n : ℕ}
    (ξ η : Fin n → X) : ℝ := Real.sqrt (twoSampleMMDVStat k ξ η)

/-- Unapplied definitional unfolding of `twoSampleEmpiricalMMD`. -/
theorem twoSampleEmpiricalMMD_def (k : X → X → ℝ) (n : ℕ) :
    twoSampleEmpiricalMMD k (n := n) = fun ξ η ↦ Real.sqrt (twoSampleMMDVStat k ξ η) := rfl

/-- Pointwise evaluation formula for `twoSampleEmpiricalMMD`. -/
@[grind =] theorem twoSampleEmpiricalMMD_apply (k : X → X → ℝ) {n : ℕ} (ξ η : Fin n → X) :
    twoSampleEmpiricalMMD k ξ η = Real.sqrt (twoSampleMMDVStat k ξ η) := rfl

/-- Nonnegativity of `twoSampleEmpiricalMMD`. -/
theorem twoSampleEmpiricalMMD_nonneg (k : X → X → ℝ) {n : ℕ} (ξ η : Fin n → X) :
    0 ≤ twoSampleEmpiricalMMD k ξ η := Real.sqrt_nonneg _

/-- **Hilbert-space norm identity for `twoSampleEmpiricalMMD`**. -/
theorem twoSampleEmpiricalMMD_eq_norm_sub {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    {n : ℕ} (ξ η : Fin n → X) :
    twoSampleEmpiricalMMD k ξ η = ‖sampleFeatureMean hk ξ - sampleFeatureMean hk η‖ := by
  rw [twoSampleEmpiricalMMD_apply, twoSampleMMDVStat_eq_norm_sub_sq hk,
    Real.sqrt_sq (norm_nonneg _)]

/-- Empirical two-sample MMD satisfies the triangle inequality across samples. -/
theorem twoSampleEmpiricalMMD_triangle {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    {n : ℕ} (ξ η ζ : Fin n → X) :
    twoSampleEmpiricalMMD k ξ ζ ≤ twoSampleEmpiricalMMD k ξ η + twoSampleEmpiricalMMD k η ζ := by
  simp only [twoSampleEmpiricalMMD_eq_norm_sub hk]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

/-- General-sample-size unsquared empirical two-sample MMD estimator. -/
@[expose] noncomputable def twoSampleEmpiricalMMDGen (k : X → X → ℝ) {m n : ℕ}
    (ξ : Fin m → X) (η : Fin n → X) : ℝ := Real.sqrt (twoSampleMMDVStatGen k ξ η)

/-- Pointwise evaluation formula for `twoSampleEmpiricalMMDGen`. -/
@[grind =] theorem twoSampleEmpiricalMMDGen_apply (k : X → X → ℝ) {m n : ℕ}
    (ξ : Fin m → X) (η : Fin n → X) :
    twoSampleEmpiricalMMDGen k ξ η = Real.sqrt (twoSampleMMDVStatGen k ξ η) := rfl

/-- Nonnegativity of `twoSampleEmpiricalMMDGen`. -/
theorem twoSampleEmpiricalMMDGen_nonneg (k : X → X → ℝ) {m n : ℕ}
    (ξ : Fin m → X) (η : Fin n → X) : 0 ≤ twoSampleEmpiricalMMDGen k ξ η := Real.sqrt_nonneg _

/-- For equal sample sizes `m = n`, `twoSampleEmpiricalMMDGen` equals `twoSampleEmpiricalMMD`. -/
theorem twoSampleEmpiricalMMDGen_eq_twoSampleEmpiricalMMD (k : X → X → ℝ) {n : ℕ}
    (ξ η : Fin n → X) : twoSampleEmpiricalMMDGen k ξ η = twoSampleEmpiricalMMD k ξ η := by
  rw [twoSampleEmpiricalMMDGen_apply, twoSampleEmpiricalMMD_apply,
    twoSampleMMDVStatGen_eq_twoSampleMMDVStat]

/-- **Hilbert-space norm identity for `twoSampleEmpiricalMMDGen`**. -/
theorem twoSampleEmpiricalMMDGen_eq_norm_sub {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    {m n : ℕ} (ξ : Fin m → X) (η : Fin n → X) :
    twoSampleEmpiricalMMDGen k ξ η = ‖sampleFeatureMean hk ξ - sampleFeatureMean hk η‖ := by
  rw [twoSampleEmpiricalMMDGen_apply, twoSampleMMDVStatGen_eq_norm_sub_sq hk,
    Real.sqrt_sq (norm_nonneg _)]

end TwoSampleEstimators

/-! ### 2. Exact Unbiasedness and V-Statistic Bias Bounds -/

section UnbiasednessAndBias

variable {X : Type*} [MeasurableSpace X]

private lemma integrable_uncurry_of_bounded {k : X → X → ℝ}
    (hmeas : Measurable (Function.uncurry k)) {C : ℝ} (hbdd : ∀ x y, |k x y| ≤ C)
    (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    Integrable (Function.uncurry k) (P.prod Q) :=
  Integrable.of_bound hmeas.aestronglyMeasurable C (ae_of_all _ fun p ↦ hbdd p.1 p.2)

/-- **Exact unbiasedness of `twoSampleMMDUStat`**: for jointly measurable bounded `k`,
probability measures `P, Q`, and `n ≥ 2`,
`𝔼[twoSampleMMDUStat k ξ η] = PaperLib.ProbabilityTheory.populationMMDSq k P Q`. -/
theorem twoSampleMMDUStat_unbiased {k : X → X → ℝ}
    (hmeas : Measurable (Function.uncurry k)) {C : ℝ} (hbdd : ∀ x y, |k x y| ≤ C)
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {n : ℕ} (hn : 2 ≤ n) :
    (∫ p : (Fin n → X) × (Fin n → X), twoSampleMMDUStat k p.1 p.2
        ∂((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ Q))) =
      populationMMDSq k P Q := by
  set μ := (Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ Q)
  let term : Fin n → Fin n → (Fin n → X) × (Fin n → X) → ℝ :=
    fun i j p ↦ k (p.1 i) (p.1 j) + k (p.2 i) (p.2 j) - k (p.1 i) (p.2 j) - k (p.1 j) (p.2 i)
  have hterm_int : ∀ i j, Integrable (term i j) μ := fun i j ↦
    ((integrable_prod_pi_fst hmeas hbdd P Q n n i j).add
      (integrable_prod_pi_snd hmeas hbdd P Q n n i j)).sub
      (integrable_prod_pi_cross hmeas hbdd P Q n n i j) |>.sub
      (integrable_prod_pi_cross hmeas hbdd P Q n n j i)
  have hterm_eq : ∀ (i : Fin n) {j : Fin n}, j ∈ Finset.univ.erase i →
      (∫ p, term i j p ∂μ) = populationMMDSq k P Q := fun i j hj ↦ by
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    have h1 : (∫ p, k (p.1 i) (p.1 j) ∂μ) = ∫ x, ∫ x', k x x' ∂P ∂P := by
      rw [integral_prod _ (integrable_prod_pi_fst hmeas hbdd P Q n n i j)]
      simp_rw [integral_const, probReal_univ, one_smul]
      exact integral_pi_eval_of_ne hmeas hbdd P hij
    have h2 : (∫ p, k (p.2 i) (p.2 j) ∂μ) = ∫ y, ∫ y', k y y' ∂Q ∂Q := by
      rw [integral_prod_symm _ (integrable_prod_pi_snd hmeas hbdd P Q n n i j)]
      simp_rw [integral_const, probReal_univ, one_smul]
      exact integral_pi_eval_of_ne hmeas hbdd Q hij
    have h12 : Integrable (fun p ↦ k (p.1 i) (p.1 j) + k (p.2 i) (p.2 j)) μ :=
      (integrable_prod_pi_fst hmeas hbdd P Q n n i j).add
        (integrable_prod_pi_snd hmeas hbdd P Q n n i j)
    have h123 : Integrable (fun p ↦ k (p.1 i) (p.1 j) + k (p.2 i) (p.2 j) -
        k (p.1 i) (p.2 j)) μ := h12.sub (integrable_prod_pi_cross hmeas hbdd P Q n n i j)
    dsimp only [term]
    rw [integral_sub h123 (integrable_prod_pi_cross hmeas hbdd P Q n n j i),
      integral_sub h12 (integrable_prod_pi_cross hmeas hbdd P Q n n i j),
      integral_add (integrable_prod_pi_fst hmeas hbdd P Q n n i j)
        (integrable_prod_pi_snd hmeas hbdd P Q n n i j),
      h1, h2, integral_prod_pi_cross hmeas hbdd P Q n n i j,
      integral_prod_pi_cross hmeas hbdd P Q n n j i, populationMMDSq_apply]
    ring
  simp_rw [twoSampleMMDUStat_apply]
  rw [integral_const_mul, integral_finsetSum Finset.univ
    (fun i _ ↦ integrable_finsetSum (Finset.univ.erase i) fun j _ ↦ hterm_int i j)]
  have hsum_eq : (∑ i : Fin n, ∫ p, (∑ j ∈ Finset.univ.erase i, term i j p) ∂μ) =
      ((n * (n - 1) : ℕ) : ℝ) * populationMMDSq k P Q := by
    calc (∑ i : Fin n, ∫ p, (∑ j ∈ Finset.univ.erase i, term i j p) ∂μ)
        = ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ∫ p, term i j p ∂μ :=
          Finset.sum_congr rfl fun i _ ↦
            integral_finsetSum (Finset.univ.erase i) fun j _ ↦ hterm_int i j
      _ = ∑ i : Fin n, ∑ _j ∈ Finset.univ.erase i, populationMMDSq k P Q :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ hterm_eq i hj
      _ = ((n * (n - 1) : ℕ) : ℝ) * populationMMDSq k P Q := by
          simp [Finset.card_erase_of_mem (Finset.mem_univ _), mul_assoc]
  have hprod0 : (((n * (n - 1) : ℕ) : ℝ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mul_ne_zero (by omega) (by omega))
  rw [hsum_eq, ← mul_assoc, inv_mul_cancel₀ hprod0, one_mul]

/-- **Exact expectation formula for `twoSampleMMDVStatGen`**. -/
theorem twoSampleMMDVStatGen_expectation_eq {k : X → X → ℝ}
    (hmeas : Measurable (Function.uncurry k)) {C : ℝ} (hbdd : ∀ x y, |k x y| ≤ C)
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (∫ p : (Fin m → X) × (Fin n → X), twoSampleMMDVStatGen k p.1 p.2
        ∂((Measure.pi fun _ : Fin m ↦ P).prod (Measure.pi fun _ : Fin n ↦ Q))) =
      populationMMDSq k P Q +
        (m : ℝ)⁻¹ * ((∫ x, k x x ∂P) - (∫ x, ∫ x', k x x' ∂P ∂P)) +
        (n : ℝ)⁻¹ * ((∫ y, k y y ∂Q) - (∫ y, ∫ y', k y y' ∂Q ∂Q)) := by
  have hf_int := (integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ
    fun j _ ↦ integrable_prod_pi_fst hmeas hbdd P Q m n i j).const_mul ((m : ℝ) ^ 2)⁻¹
  have hs_int := (integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ
    fun j _ ↦ integrable_prod_pi_snd hmeas hbdd P Q m n i j).const_mul ((n : ℝ) ^ 2)⁻¹
  have hc_int := ((integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      integrable_prod_pi_cross hmeas hbdd P Q m n i j).const_mul ((m : ℝ) * (n : ℝ))⁻¹).const_mul 2
  have hadd_int : Integrable (fun p : (Fin m → X) × (Fin n → X) ↦
      ((m : ℝ) ^ 2)⁻¹ * (∑ i, ∑ j, k (p.1 i) (p.1 j)) +
        ((n : ℝ) ^ 2)⁻¹ * (∑ i, ∑ j, k (p.2 i) (p.2 j)))
      ((Measure.pi fun _ : Fin m ↦ P).prod (Measure.pi fun _ : Fin n ↦ Q)) :=
    hf_int.add hs_int
  simp_rw [twoSampleMMDVStatGen_apply]
  rw [integral_sub hadd_int hc_int, integral_add hf_int hs_int,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_prod_pi_fst_sum hmeas hbdd P Q hm, integral_prod_pi_snd_sum hmeas hbdd P Q hn,
    integral_prod_pi_cross_sum hmeas hbdd P Q hm hn, populationMMDSq_apply]
  ring

/-- **Exact expectation formula for `twoSampleMMDVStat`**. -/
theorem twoSampleMMDVStat_expectation_eq {k : X → X → ℝ}
    (hmeas : Measurable (Function.uncurry k)) {C : ℝ} (hbdd : ∀ x y, |k x y| ≤ C)
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {n : ℕ} (hn : 1 ≤ n) :
    (∫ p : (Fin n → X) × (Fin n → X), twoSampleMMDVStat k p.1 p.2
        ∂((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ Q))) =
      populationMMDSq k P Q +
        (n : ℝ)⁻¹ * (((∫ x, k x x ∂P) - (∫ x, ∫ x', k x x' ∂P ∂P)) +
          ((∫ y, k y y ∂Q) - (∫ y, ∫ y', k y y' ∂Q ∂Q))) := by
  simp_rw [← twoSampleMMDVStatGen_eq_twoSampleMMDVStat]
  rw [twoSampleMMDVStatGen_expectation_eq hmeas hbdd P Q hn hn]; ring

private lemma diag_sub_double_integral_nonneg {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    (hmeas : Measurable (Function.uncurry k)) {C : ℝ} (hbdd : ∀ x y, |k x y| ≤ C)
    (P : Measure X) [IsProbabilityMeasure P] :
    0 ≤ (∫ x, k x x ∂P) - (∫ x, ∫ x', k x x' ∂P ∂P) := by
  have hk_sq : ∀ x x', ‖hk.kolmogorovFeature x - hk.kolmogorovFeature x'‖ ^ 2 =
      k x x - 2 * k x x' + k x' x' := fun x x' ↦ by
    simpa only [RCLike.re_to_real] using hk.norm_kolmogorovFeature_sub_sq x x'
  have hpt : ∀ x x' : X, (0 : ℝ) ≤ k x x + k x' x' - 2 * k x x' := fun x x' ↦ by
    linarith [sq_nonneg ‖hk.kolmogorovFeature x - hk.kolmogorovFeature x'‖, hk_sq x x']
  have hdiag_ge : 0 ≤ ∫ x, ∫ x', (k x x + k x' x' - 2 * k x x') ∂P ∂P :=
    integral_nonneg fun x ↦ integral_nonneg fun x' ↦ hpt x x'
  have h1 : Integrable (fun x ↦ k x x) P := Integrable.of_bound
    (hmeas.comp (measurable_id'.prodMk measurable_id')).aestronglyMeasurable C
    (ae_of_all _ fun x ↦ hbdd x x)
  have hprod := integrable_uncurry_of_bounded hmeas hbdd P P
  have hinner : ∀ x : X, (∫ x', (k x x + k x' x' - 2 * k x x') ∂P) =
      k x x + (∫ x', k x' x' ∂P) - 2 * ∫ x', k x x' ∂P := fun x ↦ by
    have hr : Integrable (fun y ↦ k x y) P := Integrable.of_bound
      (hmeas.comp (measurable_const.prodMk measurable_id')).aestronglyMeasurable C
      (ae_of_all _ fun y ↦ hbdd x y)
    have hadd_in : Integrable (fun x' ↦ k x x + k x' x') P := (integrable_const (k x x)).add h1
    rw [integral_sub hadd_in (hr.const_mul 2),
      integral_add (integrable_const (k x x)) h1, integral_const, probReal_univ, one_smul,
      integral_const_mul]
  simp_rw [hinner] at hdiag_ge
  have hadd_out : Integrable (fun x ↦ k x x + ∫ x', k x' x' ∂P) P := h1.add (integrable_const _)
  have hprod2 : Integrable (fun x ↦ 2 * ∫ x', k x x' ∂P) P := hprod.integral_prod_left.const_mul 2
  rw [integral_sub hadd_out hprod2, integral_add h1 (integrable_const _), integral_const,
    probReal_univ, one_smul, integral_const_mul] at hdiag_ge
  linarith

/-- **Nonnegative bias of the two-sample V-statistic**. -/
theorem twoSampleMMDVStat_bias_nonneg {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    (hmeas : Measurable (Function.uncurry k)) {C : ℝ} (hbdd : ∀ x y, |k x y| ≤ C)
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ (∫ p : (Fin n → X) × (Fin n → X), twoSampleMMDVStat k p.1 p.2
        ∂((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ Q))) -
      populationMMDSq k P Q := by
  rw [twoSampleMMDVStat_expectation_eq hmeas hbdd P Q hn, add_sub_cancel_left]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (add_nonneg (diag_sub_double_integral_nonneg hk hmeas hbdd P)
      (diag_sub_double_integral_nonneg hk hmeas hbdd Q))

/-- **`O(n⁻¹)` bias bound for the two-sample V-statistic**. -/
theorem twoSampleMMDVStat_bias_le {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    (hmeas : Measurable (Function.uncurry k)) {K : ℝ} (hK : ∀ x, k x x ≤ K)
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {n : ℕ} (hn : 1 ≤ n) :
    |(∫ p : (Fin n → X) × (Fin n → X), twoSampleMMDVStat k p.1 p.2
        ∂((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ Q))) -
      populationMMDSq k P Q| ≤ 2 * K / n := by
  have hbdd : ∀ x y, |k x y| ≤ K := abs_apply_le_of_diag_le hk hK
  rw [abs_of_nonneg (twoSampleMMDVStat_bias_nonneg hk hmeas hbdd P Q hn),
    twoSampleMMDVStat_expectation_eq hmeas hbdd P Q hn, add_sub_cancel_left]
  have hP0 : 0 ≤ ∫ x, ∫ x', k x x' ∂P ∂P := by
    have h := populationMMDSq_nonneg_of_posSemidef hk hmeas hbdd P 0
    rw [populationMMDSq_apply] at h; simpa using h
  have hQ0 : 0 ≤ ∫ y, ∫ y', k y y' ∂Q ∂Q := by
    have h := populationMMDSq_nonneg_of_posSemidef hk hmeas hbdd Q 0
    rw [populationMMDSq_apply] at h; simpa using h
  have hdiag_int : ∀ μ : Measure X, [IsProbabilityMeasure μ] → Integrable (fun x ↦ k x x) μ :=
    fun μ _ ↦ Integrable.of_bound
      (hmeas.comp (measurable_id'.prodMk measurable_id')).aestronglyMeasurable K
      (ae_of_all _ fun x ↦ hbdd x x)
  have hPK : (∫ x, k x x ∂P) ≤ K := by
    simpa using integral_mono (hdiag_int P) (integrable_const K) hK
  have hQK : (∫ y, k y y ∂Q) ≤ K := by
    simpa using integral_mono (hdiag_int Q) (integrable_const K) hK
  calc (n : ℝ)⁻¹ * (((∫ x, k x x ∂P) - (∫ x, ∫ x', k x x' ∂P ∂P)) +
        ((∫ y, k y y ∂Q) - (∫ y, ∫ y', k y y' ∂Q ∂Q)))
      ≤ (n : ℝ)⁻¹ * (2 * K) :=
        mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ = 2 * K / n := by ring

end UnbiasednessAndBias

/-! ### 3. `O(n⁻¹)` Variance Bounds for Two-Sample U-Statistic and V-Statistic -/

section EstimatorVariance

private lemma measurable_twoSampleMMDUStat {X : Type*} [MeasurableSpace X]
    {k : X → X → ℝ} (hmeas : Measurable (Function.uncurry k)) (n : ℕ) :
    Measurable (fun p : (Fin n → X) × (Fin n → X) ↦ twoSampleMMDUStat k p.1 p.2) := by
  simp_rw [twoSampleMMDUStat_apply]
  refine Measurable.const_mul ?_ _
  refine Finset.measurable_sum Finset.univ fun i _ ↦
    Finset.measurable_sum (Finset.univ.erase i) fun j _ ↦ ?_
  have h1 : Measurable (fun p : (Fin n → X) × (Fin n → X) ↦ k (p.1 i) (p.1 j)) :=
    hmeas.comp (((measurable_pi_apply (X := fun _ : Fin n ↦ X) i).comp
      (measurable_fst (α := Fin n → X))).prodMk
      ((measurable_pi_apply (X := fun _ : Fin n ↦ X) j).comp (measurable_fst (α := Fin n → X))))
  have h2 : Measurable (fun p : (Fin n → X) × (Fin n → X) ↦ k (p.2 i) (p.2 j)) :=
    hmeas.comp (((measurable_pi_apply (X := fun _ : Fin n ↦ X) i).comp
      (measurable_snd (β := Fin n → X))).prodMk
      ((measurable_pi_apply (X := fun _ : Fin n ↦ X) j).comp (measurable_snd (β := Fin n → X))))
  have h3 : Measurable (fun p : (Fin n → X) × (Fin n → X) ↦ k (p.1 i) (p.2 j)) :=
    hmeas.comp (((measurable_pi_apply (X := fun _ : Fin n ↦ X) i).comp
      (measurable_fst (α := Fin n → X))).prodMk
      ((measurable_pi_apply (X := fun _ : Fin n ↦ X) j).comp (measurable_snd (β := Fin n → X))))
  have h4 : Measurable (fun p : (Fin n → X) × (Fin n → X) ↦ k (p.1 j) (p.2 i)) :=
    hmeas.comp (((measurable_pi_apply (X := fun _ : Fin n ↦ X) j).comp
      (measurable_fst (α := Fin n → X))).prodMk
      ((measurable_pi_apply (X := fun _ : Fin n ↦ X) i).comp (measurable_snd (β := Fin n → X))))
  exact ((h1.add h2).sub h3).sub h4

private lemma twoSampleMMDUStat_hasBoundedDifferences {X : Type*} {k : X → X → ℝ}
    {C : ℝ} (hC0 : 0 ≤ C) (hbdd : ∀ x y, |k x y| ≤ C) {n : ℕ} (hn : 2 ≤ n) :
    HasBoundedDifferencesMMD
      (fun z : Fin n ⊕ Fin n → X ↦
        twoSampleMMDUStat k (fun i ↦ z (.inl i)) (fun j ↦ z (.inr j)))
      (fun _ ↦ 8 * C / n) := by
  refine hasBoundedDifferencesMMD_iff.mpr fun r z z' hzz' ↦ ?_
  have hn0 : (0 : ℝ) < n := by positivity
  have hnm1 : (0 : ℝ) < (n - 1 : ℕ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hn)
  have hcoord : ∀ (g : X → X → ℝ), (∀ x y, |g x y| ≤ C) →
      ∀ (i₀ : Fin n) (ξ ξ' η : Fin n → X), (∀ i, i ≠ i₀ → ξ i = ξ' i) →
      |twoSampleMMDUStat g ξ' η - twoSampleMMDUStat g ξ η| ≤ 8 * C / n := by
    intro g hg i₀ ξ ξ' η hξ
    let Δ : Fin n → Fin n → ℝ := fun i j ↦
      (g (ξ' i) (ξ' j) + g (η i) (η j) - g (ξ' i) (η j) - g (ξ' j) (η i)) -
      (g (ξ i) (ξ j) + g (η i) (η j) - g (ξ i) (η j) - g (ξ j) (η i))
    have hΔ_bd : ∀ i j, i ≠ j → |Δ i j| ≤ 4 * C := fun i j hij ↦ by
      have h1 : |g (ξ' i) (ξ' j) - g (ξ i) (ξ j)| ≤ 2 * C :=
        (abs_sub _ _).trans ((add_le_add (hg _ _) (hg _ _)).trans_eq (by ring))
      have h2 : |g (ξ' i) (η j) - g (ξ i) (η j)| ≤ 2 * C :=
        (abs_sub _ _).trans ((add_le_add (hg _ _) (hg _ _)).trans_eq (by ring))
      have h3 : |g (ξ' j) (η i) - g (ξ j) (η i)| ≤ 2 * C :=
        (abs_sub _ _).trans ((add_le_add (hg _ _) (hg _ _)).trans_eq (by ring))
      by_cases hi : i = i₀ <;> by_cases hj : j = i₀
      · subst hi; subst hj; exact absurd rfl hij
      · have hsub : Δ i j = (g (ξ' i) (ξ' j) - g (ξ i) (ξ j)) -
            (g (ξ' i) (η j) - g (ξ i) (η j)) := by dsimp only [Δ]; rw [hξ j hj]; ring
        rw [hsub]; exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
      · have hsub : Δ i j = (g (ξ' i) (ξ' j) - g (ξ i) (ξ j)) -
            (g (ξ' j) (η i) - g (ξ j) (η i)) := by dsimp only [Δ]; rw [hξ i hi]; ring
        rw [hsub]; exact (abs_sub _ _).trans ((add_le_add h1 h3).trans_eq (by ring))
      · have h0 : Δ i j = 0 := by dsimp only [Δ]; rw [hξ i hi, hξ j hj]; ring
        rw [h0, abs_zero]; positivity
    have hsum_eq : twoSampleMMDUStat g ξ' η - twoSampleMMDUStat g ξ η =
        ((n * (n - 1) : ℕ) : ℝ)⁻¹ * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, Δ i j := by
      rw [twoSampleMMDUStat_apply, twoSampleMMDUStat_apply, ← mul_sub]
      congr 1; simp_rw [← Finset.sum_sub_distrib]; rfl
    have hsum_le : |∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, Δ i j| ≤
        2 * ((n - 1 : ℕ) : ℝ) * (4 * C) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      have hrow : |∑ j ∈ Finset.univ.erase i₀, Δ i₀ j| ≤ ((n - 1 : ℕ) : ℝ) * (4 * C) :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun j hj ↦ hΔ_bd i₀ j (Finset.mem_erase.mp hj).1.symm).trans_eq
            (by simp [Finset.card_erase_of_mem (Finset.mem_univ i₀)]))
      have hcol : |∑ i ∈ Finset.univ.erase i₀, ∑ j ∈ Finset.univ.erase i, Δ i j| ≤
          ((n - 1 : ℕ) : ℝ) * (4 * C) := by
        have hcongr : (∑ i ∈ Finset.univ.erase i₀, ∑ j ∈ Finset.univ.erase i, Δ i j) =
            ∑ i ∈ Finset.univ.erase i₀, Δ i i₀ := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hii₀ : i ≠ i₀ := (Finset.mem_erase.mp hi).1
          exact Finset.sum_eq_single i₀
            (fun j _ hji₀ ↦ by dsimp only [Δ]; rw [hξ i hii₀, hξ j hji₀]; ring)
            (fun hnot ↦ absurd (Finset.mem_erase.mpr ⟨hii₀.symm, Finset.mem_univ i₀⟩) hnot)
        rw [hcongr]
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun i hi ↦ hΔ_bd i i₀ (Finset.mem_erase.mp hi).1).trans_eq
            (by simp [Finset.card_erase_of_mem (Finset.mem_univ i₀)]))
      exact (abs_add_le _ _).trans (by linarith)
    rw [hsum_eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    refine (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq ?_
    rw [Nat.cast_mul]; field_simp [hn0.ne', hnm1.ne']; ring
  rcases r with i₀ | j₀
  · have hinr : (fun j ↦ z' (.inr j)) = (fun j ↦ z (.inr j)) :=
      funext fun j ↦ (hzz' (.inr j) Sum.inr_ne_inl).symm
    rw [hinr]
    exact hcoord k hbdd i₀ (fun i ↦ z' (.inl i)) (fun i ↦ z (.inl i)) (fun j ↦ z (.inr j))
      (fun i hi ↦ (hzz' (.inl i) (fun h ↦ hi (Sum.inl.inj h))).symm)
  · have hinl : (fun i ↦ z' (.inl i)) = (fun i ↦ z (.inl i)) :=
      funext fun i ↦ (hzz' (.inl i) Sum.inl_ne_inr).symm
    have hflip : ∀ ξ η : Fin n → X,
        twoSampleMMDUStat k ξ η = twoSampleMMDUStat (fun y x ↦ k x y) η ξ := fun ξ η ↦ by
      rw [twoSampleMMDUStat_apply, twoSampleMMDUStat_apply]; congr 1
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [sum_erase_cross_swap (fun i j ↦ k (ξ i) (η j)),
        sum_erase_cross_swap (fun i j ↦ k (ξ i) (ξ j)),
        sum_erase_cross_swap (fun i j ↦ k (η i) (η j))]
      ring
    rw [hinl, hflip, hflip]
    exact hcoord (fun y x ↦ k x y) (fun y x ↦ hbdd x y) j₀
      (fun j ↦ z' (.inr j)) (fun j ↦ z (.inr j)) (fun i ↦ z (.inl i))
      (fun j hj ↦ (hzz' (.inr j) (fun h ↦ hj (Sum.inr.inj h))).symm)

/-- **`O(n⁻¹)` variance bound for the unbiased two-sample U-statistic**:
`Var[twoSampleMMDUStat k ξ η] ≤ 32 * C ^ 2 / n` for `n ≥ 2`. -/
theorem twoSampleMMDUStat_variance_le {X : Type*} [MeasurableSpace X]
    {k : X → X → ℝ} (hmeas : Measurable (Function.uncurry k))
    {C : ℝ} (hbdd : ∀ x y, |k x y| ≤ C)
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {n : ℕ} (hn : 2 ≤ n) :
    Var[fun p : (Fin n → X) × (Fin n → X) ↦ twoSampleMMDUStat k p.1 p.2;
      (Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ Q)] ≤
      32 * C ^ 2 / n := by
  rcases isEmpty_or_nonempty X with _ | ⟨⟨x₀⟩⟩
  · exact absurd (Subsingleton.elim P 0) (IsProbabilityMeasure.ne_zero P)
  · have hn0 : (0 : ℝ) < n := by positivity
    have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hbdd x₀ x₀)
    refine (variance_prod_pi_le_of_boundedDifferencesMMD P Q (twoSampleMMDUStat k)
      (measurable_twoSampleMMDUStat hmeas n)
      (twoSampleMMDUStat_hasBoundedDifferences hC0 hbdd hn)).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add]
    field_simp [hn0.ne']; ring

private lemma measurable_twoSampleMMDVStat {X : Type*} [MeasurableSpace X]
    {k : X → X → ℝ} (hmeas : Measurable (Function.uncurry k)) (n : ℕ) :
    Measurable (fun p : (Fin n → X) × (Fin n → X) ↦ twoSampleMMDVStat k p.1 p.2) := by
  simp_rw [twoSampleMMDVStat_apply]
  rcases measurable_prod_pi_double_sum hmeas n n with ⟨m11, m22, m12⟩
  exact ((m11.add m22).sub (m12.const_mul 2)).const_mul _

private lemma twoSampleMMDVStat_hasBoundedDifferences {X : Type*} {k : X → X → ℝ}
    {C : ℝ} (hbdd : ∀ x y, |k x y| ≤ C) {n : ℕ} (hn : 1 ≤ n) :
    HasBoundedDifferencesMMD
      (fun z : Fin n ⊕ Fin n → X ↦
        twoSampleMMDVStat k (fun i ↦ z (.inl i)) (fun j ↦ z (.inr j)))
      (fun _ ↦ 8 * C / n) := by
  classical
  refine hasBoundedDifferencesMMD_iff.mpr fun r z z' hzz' ↦ ?_
  have hn0 : (0 : ℝ) < n := by positivity
  have hcoord : ∀ (g : X → X → ℝ), (∀ x y, |g x y| ≤ C) →
      ∀ (i₀ : Fin n) (x x' y : Fin n → X), (∀ i, i ≠ i₀ → x i = x' i) →
      |twoSampleMMDVStat g x' y - twoSampleMMDVStat g x y| ≤ 8 * C / n := by
    intro g hg i₀ x x' y hx
    have hself : |(∑ i : Fin n, ∑ j : Fin n, g (x' i) (x' j)) -
        (∑ i : Fin n, ∑ j : Fin n, g (x i) (x j))| ≤ 4 * (n : ℝ) * C := by
      simp_rw [← Finset.sum_sub_distrib]
      have hpt : ∀ i j : Fin n, |g (x' i) (x' j) - g (x i) (x j)| ≤
          (if i = i₀ then 2 * C else 0) + (if j = i₀ then 2 * C else 0) := fun i j ↦ by
        by_cases hi : i = i₀ <;> by_cases hj : j = i₀
        · rw [hi, hj]; simp only [↓reduceIte]
          have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hg (x i₀) (x i₀))
          have hsub := abs_sub_le (g (x' i₀) (x' i₀)) 0 (g (x i₀) (x i₀))
          simp only [sub_zero, zero_sub, abs_neg] at hsub
          linarith [hsub, hg (x' i₀) (x' i₀), hg (x i₀) (x i₀)]
        · rw [hi]; simp only [hj, ↓reduceIte, add_zero]
          linarith [abs_sub (g (x' i₀) (x' j)) (g (x i₀) (x j)),
            hg (x' i₀) (x' j), hg (x i₀) (x j)]
        · rw [hj]; simp only [hi, ↓reduceIte, zero_add]
          linarith [abs_sub (g (x' i) (x' i₀)) (g (x i) (x i₀)),
            hg (x' i) (x' i₀), hg (x i) (x i₀)]
        · simp only [hi, hj, ↓reduceIte, add_zero, hx i hi, hx j hj, sub_self, abs_zero, le_refl]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hpt i j)).trans_eq ?_)
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      ring
    have hcross : |(∑ i : Fin n, ∑ j : Fin n, g (x' i) (y j)) -
        (∑ i : Fin n, ∑ j : Fin n, g (x i) (y j))| ≤ 2 * (n : ℝ) * C := by
      simp_rw [← Finset.sum_sub_distrib]
      have hpt : ∀ i : Fin n, |∑ j : Fin n, (g (x' i) (y j) - g (x i) (y j))| ≤
          if i = i₀ then 2 * (n : ℝ) * C else 0 := fun i ↦ by
        by_cases hi : i = i₀
        · simp only [hi, ↓reduceIte]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦
            (abs_sub _ _).trans ((add_le_add (hg _ _) (hg _ _)).trans_eq
              (by ring : C + C = 2 * C))).trans_eq ?_)
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        · simp only [hi, ↓reduceIte, hx i hi, sub_self, Finset.sum_const_zero, abs_zero, le_refl]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ hpt i).trans_eq ?_)
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hsub : twoSampleMMDVStat g x' y - twoSampleMMDVStat g x y =
        ((n : ℝ) ^ 2)⁻¹ * (((∑ i, ∑ j, g (x' i) (x' j)) - (∑ i, ∑ j, g (x i) (x j))) -
          2 * ((∑ i, ∑ j, g (x' i) (y j)) - (∑ i, ∑ j, g (x i) (y j)))) := by
      rw [twoSampleMMDVStat_apply, twoSampleMMDVStat_apply]; ring
    rw [hsub, abs_mul, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
    have h2 : |2 * ((∑ i, ∑ j, g (x' i) (y j)) - (∑ i, ∑ j, g (x i) (y j)))| =
        2 * |(∑ i, ∑ j, g (x' i) (y j)) - (∑ i, ∑ j, g (x i) (y j))| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hnum : |((∑ i, ∑ j, g (x' i) (x' j)) - (∑ i, ∑ j, g (x i) (x j))) -
          2 * ((∑ i, ∑ j, g (x' i) (y j)) - (∑ i, ∑ j, g (x i) (y j)))| ≤ 8 * (n : ℝ) * C :=
      (abs_sub _ _).trans (by linarith)
    refine (mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr (sq_nonneg _))).trans_eq ?_
    field_simp [hn0.ne']
  rcases r with i₀ | j₀
  · have hinr : (fun j ↦ z' (.inr j)) = (fun j ↦ z (.inr j)) :=
      funext fun j ↦ (hzz' (.inr j) Sum.inr_ne_inl).symm
    rw [hinr]
    exact hcoord k hbdd i₀ (fun i ↦ z' (.inl i)) (fun i ↦ z (.inl i)) (fun j ↦ z (.inr j))
      (fun i hi ↦ (hzz' (.inl i) (fun h ↦ hi (Sum.inl.inj h))).symm)
  · have hinl : (fun i ↦ z' (.inl i)) = (fun i ↦ z (.inl i)) :=
      funext fun i ↦ (hzz' (.inl i) Sum.inl_ne_inr).symm
    have hflip : ∀ (ξ η : Fin n → X),
        twoSampleMMDVStat k ξ η = twoSampleMMDVStat (fun y x ↦ k x y) η ξ := fun ξ η ↦ by
      rw [twoSampleMMDVStat_apply, twoSampleMMDVStat_apply,
        Finset.sum_comm (f := fun i j ↦ k (ξ i) (ξ j)),
        Finset.sum_comm (f := fun i j ↦ k (η i) (η j)),
        Finset.sum_comm (f := fun i j ↦ k (ξ i) (η j))]
      ring
    rw [hinl, hflip, hflip]
    exact hcoord (fun y x ↦ k x y) (fun y x ↦ hbdd x y) j₀
      (fun j ↦ z' (.inr j)) (fun j ↦ z (.inr j)) (fun i ↦ z (.inl i))
      (fun j hj ↦ (hzz' (.inr j) (fun h ↦ hj (Sum.inr.inj h))).symm)

/-- **`O(n⁻¹)` variance bound for the two-sample V-statistic**:
`Var[twoSampleMMDVStat k ξ η] ≤ 32 * C ^ 2 / n` for `n ≥ 1`. -/
theorem twoSampleMMDVStat_variance_le {X : Type*} [MeasurableSpace X]
    {k : X → X → ℝ} (hmeas : Measurable (Function.uncurry k))
    {C : ℝ} (hbdd : ∀ x y, |k x y| ≤ C)
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {n : ℕ} (hn : 1 ≤ n) :
    Var[fun p : (Fin n → X) × (Fin n → X) ↦ twoSampleMMDVStat k p.1 p.2;
      (Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ Q)] ≤
      32 * C ^ 2 / n := by
  have hn0 : (0 : ℝ) < n := by positivity
  refine (variance_prod_pi_le_of_boundedDifferencesMMD P Q (twoSampleMMDVStat k)
    (measurable_twoSampleMMDVStat hmeas n)
    (twoSampleMMDVStat_hasBoundedDifferences hbdd hn)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add]
  field_simp [hn0.ne']; ring

end EstimatorVariance

/-! ### 4. Rademacher Complexity Bound, Null Expectation, and McDiarmid Concentration -/

section RademacherAndConcentration

/-- Absolute empirical Rademacher complexity of a function class `ℱ : Set (X → ℝ)` on sample
`ξ : Fin n → X`. -/
@[expose] noncomputable def sampleAbsRademacherComplexity {X : Type*} (ℱ : Set (X → ℝ)) {n : ℕ}
    (ξ : Fin n → X) : ℝ :=
  Finset.univ.expect fun ε : Fin n → ℤˣ ↦
    sSup ((fun f : X → ℝ ↦ |(n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f (ξ i)|) '' ℱ)

/-- Unapplied definitional unfolding of `sampleAbsRademacherComplexity`. -/
theorem sampleAbsRademacherComplexity_def {X : Type*} (ℱ : Set (X → ℝ)) (n : ℕ) :
    sampleAbsRademacherComplexity ℱ (n := n) = fun ξ ↦
      Finset.univ.expect fun ε : Fin n → ℤˣ ↦
        sSup ((fun f : X → ℝ ↦ |(n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f (ξ i)|) '' ℱ) :=
  rfl

/-- Pointwise evaluation formula for `sampleAbsRademacherComplexity`. -/
@[grind =] theorem sampleAbsRademacherComplexity_apply {X : Type*} (ℱ : Set (X → ℝ)) {n : ℕ}
    (ξ : Fin n → X) :
    sampleAbsRademacherComplexity ℱ ξ =
      Finset.univ.expect fun ε : Fin n → ℤˣ ↦
        sSup ((fun f : X → ℝ ↦ |(n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f (ξ i)|) '' ℱ) :=
  rfl

/-- One-sided empirical Rademacher complexity of a function class `ℱ : Set (X → ℝ)` on sample
`ξ : Fin n → X`. -/
@[expose] noncomputable def sampleRademacherComplexity {X : Type*} (ℱ : Set (X → ℝ)) {n : ℕ}
    (ξ : Fin n → X) : ℝ :=
  Finset.univ.expect fun ε : Fin n → ℤˣ ↦
    sSup ((fun f : X → ℝ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f (ξ i)) '' ℱ)

/-- Unapplied definitional unfolding of `sampleRademacherComplexity`. -/
theorem sampleRademacherComplexity_def {X : Type*} (ℱ : Set (X → ℝ)) (n : ℕ) :
    sampleRademacherComplexity ℱ (n := n) = fun ξ ↦
      Finset.univ.expect fun ε : Fin n → ℤˣ ↦
        sSup ((fun f : X → ℝ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f (ξ i)) '' ℱ) :=
  rfl

/-- Pointwise evaluation formula for `sampleRademacherComplexity`. -/
@[grind =] theorem sampleRademacherComplexity_apply {X : Type*} (ℱ : Set (X → ℝ)) {n : ℕ}
    (ξ : Fin n → X) :
    sampleRademacherComplexity ℱ ξ =
      Finset.univ.expect fun ε : Fin n → ℤˣ ↦
        sSup ((fun f : X → ℝ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f (ξ i)) '' ℱ) :=
  rfl

private lemma expect_rademacher_mul_self_eq_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (Finset.univ.expect fun ε : Fin n → ℤˣ ↦ ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)) = 0 := by
  let flip : Fin n → ℤˣ := fun m ↦ if m = i then -1 else 1
  have hswap : (Finset.univ.expect fun ε : Fin n → ℤˣ ↦ ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)) =
      -Finset.univ.expect fun ε : Fin n → ℤˣ ↦ ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ) := by
    rw [← Finset.expect_neg_distrib]
    refine Fintype.expect_equiv (Equiv.mulLeft flip) _ _ fun ε ↦ ?_
    have hi : ((flip * ε) i : ℤ) = -(ε i : ℤ) := by simp [flip]
    have hj : ((flip * ε) j : ℤ) = (ε j : ℤ) := by simp [flip, hij.symm]
    change ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ) =
      -((((flip * ε) i : ℤ) : ℝ) * (((flip * ε) j : ℤ) : ℝ))
    rw [hi, hj]; push_cast; ring
  linarith

private lemma expect_norm_rademacher_sum_sq_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n : ℕ} (φ : Fin n → H) {K : ℝ} (hK : ∀ i, ‖φ i‖ ^ 2 ≤ K) :
    (Finset.univ.expect fun ε : Fin n → ℤˣ ↦ ‖∑ i : Fin n, ((ε i : ℤ) : ℝ) • φ i‖ ^ 2) ≤
      (n : ℝ) * K := by
  have hexp : ∀ ε : Fin n → ℤˣ, ‖∑ i : Fin n, ((ε i : ℤ) : ℝ) • φ i‖ ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ) * ⟪φ i, φ j⟫_ℝ := fun ε ↦ by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring
  simp_rw [hexp]
  rw [Finset.expect_sum_comm]
  have hcomm2 : ∀ i : Fin n,
      (Finset.univ.expect fun ε : Fin n → ℤˣ ↦
        ∑ j : Fin n, ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ) * ⟪φ i, φ j⟫_ℝ) =
      ∑ j : Fin n, (Finset.univ.expect fun ε : Fin n → ℤˣ ↦
        ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)) * ⟪φ i, φ j⟫_ℝ := fun i ↦ by
    rw [Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.expect_mul]
  simp_rw [hcomm2]
  have hdiag : ∀ i : Fin n,
      (∑ j : Fin n,
        (Finset.univ.expect fun ε : Fin n → ℤˣ ↦ ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)) *
          ⟪φ i, φ j⟫_ℝ) =
        ‖φ i‖ ^ 2 := fun i ↦ by
    rw [Finset.sum_eq_single i
      (fun j _ hji ↦ by rw [expect_rademacher_mul_self_eq_zero hji.symm, zero_mul])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    have h1 : ∀ ε : Fin n → ℤˣ, ((ε i : ℤ) : ℝ) * ((ε i : ℤ) : ℝ) = 1 := fun ε ↦ by
      rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
    have hexp1 : (Finset.univ.expect fun ε : Fin n → ℤˣ ↦ ((ε i : ℤ) : ℝ) * ((ε i : ℤ) : ℝ)) =
        1 := by simp [h1]
    rw [hexp1, one_mul, real_inner_self_eq_norm_sq]
  simp_rw [hdiag]
  exact (Finset.sum_le_sum fun i _ ↦ hK i).trans_eq (by simp)

private lemma expect_sSup_rademacher_rkhs_le {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    {k : X → X → ℝ} (hker : ∀ x y, RKHS.kernel H x y 1 = k x y)
    {K : ℝ} (hK : ∀ x, k x x ≤ K) {n : ℕ} (hn : 1 ≤ n) (ξ : Fin n → X)
    (g : ℝ → ℝ) (hg : ∀ r, g r ≤ |r|) :
    (Finset.univ.expect fun ε : Fin n → ℤˣ ↦
      sSup ((fun f : X → ℝ ↦ g ((n : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * f (ξ i))) ''
        MeasureTheory.rkhsUnitBall (X := X) (H := H))) ≤ Real.sqrt (K / n) := by
  have hn0 : (0 : ℝ) < n := by positivity
  let Y : (Fin n → ℤˣ) → ℝ := fun ε ↦ ‖∑ i : Fin n, ((ε i : ℤ) : ℝ) • RKHS.featureMap H (ξ i)‖
  have hsup_le : ∀ ε : Fin n → ℤˣ,
      sSup ((fun f : X → ℝ ↦ g ((n : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * f (ξ i))) ''
        MeasureTheory.rkhsUnitBall (X := X) (H := H)) ≤ (n : ℝ)⁻¹ * Y ε := fun ε ↦ by
    have hne : ((fun f : X → ℝ ↦ g ((n : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * f (ξ i))) ''
        MeasureTheory.rkhsUnitBall (X := X) (H := H)).Nonempty :=
      ⟨_, ⟨⇑(0 : H), MeasureTheory.mem_rkhsUnitBall_iff.mpr ⟨0, by simp, rfl⟩, rfl⟩⟩
    refine csSup_le hne ?_
    rintro _ ⟨h, hh, rfl⟩
    obtain ⟨f, hf, rfl⟩ := MeasureTheory.mem_rkhsUnitBall_iff.mp hh
    dsimp only; refine (hg _).trans ?_
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hn0.le)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hn0.le)
    have hinner : (∑ i : Fin n, ((ε i : ℤ) : ℝ) * f (ξ i)) =
        ⟪f, ∑ i : Fin n, ((ε i : ℤ) : ℝ) • RKHS.featureMap H (ξ i)⟫_ℝ := by
      rw [inner_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_smul_right, RKHS.inner_featureMap]
    rw [hinner]
    exact (abs_real_inner_le_norm f _).trans
      ((mul_le_mul_of_nonneg_right hf (norm_nonneg _)).trans_eq (one_mul _))
  have hexp_le : (Finset.univ.expect fun ε : Fin n → ℤˣ ↦
      sSup ((fun f : X → ℝ ↦ g ((n : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * f (ξ i))) ''
        MeasureTheory.rkhsUnitBall (X := X) (H := H))) ≤
      (n : ℝ)⁻¹ * Finset.univ.expect fun ε : Fin n → ℤˣ ↦ Y ε := by
    rw [Finset.mul_expect]; exact Finset.expect_le_expect fun ε _ ↦ hsup_le ε
  have hcs : (Finset.univ.expect fun ε : Fin n → ℤˣ ↦ Y ε) ^ 2 ≤ (n : ℝ) * K := by
    let N : ℝ := Fintype.card (Fin n → ℤˣ)
    have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
    have hsq : (Finset.univ.expect fun ε : Fin n → ℤˣ ↦ Y ε) ^ 2 ≤
        Finset.univ.expect fun ε : Fin n → ℤˣ ↦ Y ε ^ 2 := by
      rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, div_pow,
        div_le_div_iff₀ (sq_pos_of_pos hN) hN]
      have hsum := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n → ℤˣ ↦ (1 : ℝ)) Y
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        at hsum
      calc (∑ ε : Fin n → ℤˣ, Y ε) ^ 2 * N
          ≤ (N * ∑ ε : Fin n → ℤˣ, Y ε ^ 2) * N := mul_le_mul_of_nonneg_right hsum hN.le
        _ = (∑ ε : Fin n → ℤˣ, Y ε ^ 2) * N ^ 2 := by ring
    exact hsq.trans (expect_norm_rademacher_sum_sq_le (fun i ↦ RKHS.featureMap H (ξ i))
      (fun i ↦ by rw [RKHS.norm_featureMap_sq, hker]; exact hK (ξ i)))
  refine hexp_le.trans ((mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hcs)
    (inv_nonneg.mpr hn0.le)).trans_eq ?_)
  rw [← Real.sqrt_sq (inv_nonneg.mpr hn0.le), ← Real.sqrt_mul (sq_nonneg _)]
  congr 1; field_simp [hn0.ne']

/-- **Empirical Rademacher complexity bound for the RKHS unit ball**:
`sampleAbsRademacherComplexity (MeasureTheory.rkhsUnitBall H) ξ ≤ Real.sqrt (K / n)`. -/
theorem empiricalRademacherBound_rkhs {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    {k : X → X → ℝ} (hker : ∀ x y, RKHS.kernel H x y 1 = k x y)
    {K : ℝ} (hK : ∀ x, k x x ≤ K) {n : ℕ} (hn : 1 ≤ n) (ξ : Fin n → X) :
    sampleAbsRademacherComplexity (MeasureTheory.rkhsUnitBall (X := X) (H := H)) ξ ≤
      Real.sqrt (K / n) := by
  rw [sampleAbsRademacherComplexity_apply]
  exact expect_sSup_rademacher_rkhs_le hker hK hn ξ abs (fun _ ↦ le_rfl)

/-- **One-sided empirical Rademacher complexity bound for the RKHS unit ball**:
`sampleRademacherComplexity (MeasureTheory.rkhsUnitBall H) ξ ≤ Real.sqrt (K / n)`. -/
theorem oneSidedEmpiricalRademacherBound_rkhs {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    {k : X → X → ℝ} (hker : ∀ x y, RKHS.kernel H x y 1 = k x y)
    {K : ℝ} (hK : ∀ x, k x x ≤ K) {n : ℕ} (hn : 1 ≤ n) (ξ : Fin n → X) :
    sampleRademacherComplexity (MeasureTheory.rkhsUnitBall (X := X) (H := H)) ξ ≤
      Real.sqrt (K / n) := by
  rw [sampleRademacherComplexity_apply]
  exact expect_sSup_rademacher_rkhs_le hker hK hn ξ id le_abs_self

/-- **General finite-sample expectation bound for empirical MMD**:
`E[twoSampleEmpiricalMMD k ξ η] ≤ Real.sqrt (populationMMDSq k P Q + 2 * K / n)`
for `n ≥ 1`. -/
theorem twoSampleEmpiricalMMD_expectation_le {X : Type*} [MeasurableSpace X]
    {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    (hmeas : Measurable (Function.uncurry k)) {K : ℝ} (hK : ∀ x, k x x ≤ K)
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {n : ℕ} (hn : 1 ≤ n) :
    (∫ p : (Fin n → X) × (Fin n → X), twoSampleEmpiricalMMD k p.1 p.2
        ∂((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ Q))) ≤
      Real.sqrt (populationMMDSq k P Q + 2 * K / n) := by
  set π := (Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ Q)
  have hf_meas : Measurable (fun p : (Fin n → X) × (Fin n → X) ↦
      twoSampleEmpiricalMMD k p.1 p.2) := by
    have heq : (fun p : (Fin n → X) × (Fin n → X) ↦ twoSampleEmpiricalMMD k p.1 p.2) =
        fun p ↦ ‖(1 : ℝ) • sampleFeatureMean hk p.1 - (1 : ℝ) • sampleFeatureMean hk p.2‖ := by
      ext p; rw [twoSampleEmpiricalMMD_eq_norm_sub hk, one_smul, one_smul]
    rw [heq]; exact measurable_norm_smul_sampleFeatureMean_sub hk hmeas 1 1 n n
  have hmem : MemLp (fun p : (Fin n → X) × (Fin n → X) ↦ twoSampleEmpiricalMMD k p.1 p.2)
      2 π := by
    refine MemLp.of_bound hf_meas.aestronglyMeasurable (2 * Real.sqrt K) (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (twoSampleEmpiricalMMD_nonneg k p.1 p.2),
      twoSampleEmpiricalMMD_eq_norm_sub hk]
    exact (norm_sub_le _ _).trans ((add_le_add
      (norm_sampleFeatureMean_le hk hK p.1)
      (norm_sampleFeatureMean_le hk hK p.2)).trans_eq (by ring))
  have hjensen : (∫ p, twoSampleEmpiricalMMD k p.1 p.2 ∂π) ^ 2 ≤
      ∫ p, twoSampleEmpiricalMMD k p.1 p.2 ^ 2 ∂π := by
    have hv := variance_eq_sub hmem; simp only [Pi.pow_apply] at hv
    linarith [variance_nonneg (fun p : (Fin n → X) × (Fin n → X) ↦
      twoSampleEmpiricalMMD k p.1 p.2) π]
  have hsq_eq : (fun p : (Fin n → X) × (Fin n → X) ↦ twoSampleEmpiricalMMD k p.1 p.2 ^ 2) =
      fun p ↦ twoSampleMMDVStat k p.1 p.2 := by
    ext p; rw [twoSampleEmpiricalMMD_apply, Real.sq_sqrt (twoSampleMMDVStat_nonneg hk p.1 p.2)]
  rw [hsq_eq] at hjensen
  have hexp_le : (∫ p, twoSampleMMDVStat k p.1 p.2 ∂π) ≤
      populationMMDSq k P Q + 2 * K / n := by
    have hbias := (le_abs_self _).trans (twoSampleMMDVStat_bias_le hk hmeas hK P Q hn)
    linarith
  exact Real.le_sqrt_of_sq_le (hjensen.trans hexp_le)

/-- **Null-hypothesis `√(2K/n)` expectation bound for empirical MMD**:
`E[twoSampleEmpiricalMMD k ξ η] ≤ Real.sqrt (2 * K / n)` when `P = Q`. -/
theorem twoSampleEmpiricalMMD_expectation_le_of_eq {X : Type*} [MeasurableSpace X]
    {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    (hmeas : Measurable (Function.uncurry k)) {K : ℝ} (hK : ∀ x, k x x ≤ K)
    (P : Measure X) [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n) :
    (∫ p : (Fin n → X) × (Fin n → X), twoSampleEmpiricalMMD k p.1 p.2
        ∂((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ P))) ≤
      Real.sqrt (2 * K / n) := by
  simpa only [populationMMDSq_self, zero_add] using
    twoSampleEmpiricalMMD_expectation_le hk hmeas hK P P hn

private lemma norm_kolmogorovFeature_sub_le_sqrt_two_mul {X : Type*} {k : X → X → ℝ}
    (hk : Matrix.PosSemidef k) {K : ℝ} (hnonneg : ∀ x y, 0 ≤ k x y) (hK : ∀ x, k x x ≤ K)
    (u v : X) :
    ‖hk.kolmogorovFeature u - hk.kolmogorovFeature v‖ ≤ Real.sqrt (2 * K) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [hk.norm_kolmogorovFeature_sub_sq]; simp only [RCLike.re_to_real]
  linarith [hK u, hK v, hnonneg u v]

/-- **General McDiarmid finite-sample concentration inequality for empirical MMD**:
`P(MMD_n - E[MMD_n] ≥ t) ≤ exp (-m * n * t^2 / (K * (m + n)))` for `K > 0`, `m, n ≥ 1`, and
`t ≥ 0`. -/
theorem empiricalMMD_concentration_bound_general {X : Type*} [MeasurableSpace X]
    {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    (hmeas : Measurable (Function.uncurry k)) {K : ℝ} (hKpos : 0 < K)
    (hnonneg : ∀ x y, 0 ≤ k x y) (hK : ∀ x, k x x ≤ K)
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    ((Measure.pi fun _ : Fin m ↦ P).prod (Measure.pi fun _ : Fin n ↦ Q)).real
        {p : (Fin m → X) × (Fin n → X) |
          t ≤ twoSampleEmpiricalMMDGen k p.1 p.2 -
            ∫ q : (Fin m → X) × (Fin n → X), twoSampleEmpiricalMMDGen k q.1 q.2
              ∂((Measure.pi fun _ : Fin m ↦ P).prod (Measure.pi fun _ : Fin n ↦ Q))} ≤
      Real.exp (-(m : ℝ) * (n : ℝ) * t ^ 2 / (K * ((m : ℝ) + (n : ℝ)))) := by
  have hm0 : (0 : ℝ) < m := by positivity
  have hn0 : (0 : ℝ) < n := by positivity
  let g : (Fin m → X) → (Fin n → X) → ℝ :=
    fun ξ η ↦ ‖(1 : ℝ) • sampleFeatureMean hk ξ - (1 : ℝ) • sampleFeatureMean hk η‖
  have hg_eq : ∀ (ξ : Fin m → X) (η : Fin n → X),
      twoSampleEmpiricalMMDGen k ξ η = g ξ η := fun ξ η ↦ by
    rw [twoSampleEmpiricalMMDGen_eq_norm_sub hk]; simp [g]
  simp_rw [hg_eq]
  have hg_meas : Measurable (fun p : (Fin m → X) × (Fin n → X) ↦ g p.1 p.2) :=
    measurable_norm_smul_sampleFeatureMean_sub hk hmeas 1 1 m n
  have hbd := hasBoundedDifferencesMMD_norm_smul_sampleFeatureMean_sub hk
    (norm_kolmogorovFeature_sub_le_sqrt_two_mul hk hnonneg hK) zero_le_one zero_le_one hm hn
  refine (measureReal_sub_integral_ge_prod_pi_le P Q g hg_meas hbd ht).trans_eq ?_
  congr 1
  simp only [one_mul, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2K : 0 ≤ 2 * K := by positivity
  rw [div_pow, div_pow, Real.sq_sqrt h2K]
  field_simp [hm0.ne', hn0.ne', hKpos.ne']; ring

/-- **McDiarmid finite-sample concentration inequality for equal-sample empirical MMD**:
`P(MMD_n - E[MMD_n] ≥ t) ≤ exp (-n * t^2 / (2 * K))` for `K > 0`, `n ≥ 1`, and `t ≥ 0`. -/
theorem empiricalMMD_concentration_bound {X : Type*} [MeasurableSpace X]
    {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    (hmeas : Measurable (Function.uncurry k)) {K : ℝ} (hKpos : 0 < K)
    (hnonneg : ∀ x y, 0 ≤ k x y) (hK : ∀ x, k x x ≤ K)
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ Q)).real
        {p : (Fin n → X) × (Fin n → X) |
          t ≤ twoSampleEmpiricalMMD k p.1 p.2 -
            ∫ q : (Fin n → X) × (Fin n → X), twoSampleEmpiricalMMD k q.1 q.2
              ∂((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ Q))} ≤
      Real.exp (-(n : ℝ) * t ^ 2 / (2 * K)) := by
  have hgen := empiricalMMD_concentration_bound_general hk hmeas hKpos hnonneg hK P Q hn hn ht
  simp_rw [twoSampleEmpiricalMMDGen_eq_twoSampleEmpiricalMMD] at hgen
  refine hgen.trans_eq ?_
  congr 1
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn0, hKpos.ne']; ring

/-- **Null-hypothesis finite-sample concentration bound for empirical MMD**:
`P(MMD_n ≥ t) ≤ exp (-n * (t - √(2K/n))^2 / (2 * K))` for `K > 0`, `P = Q`, and `t ≥ √(2K/n)`. -/
theorem empiricalMMD_concentration_bound_null {X : Type*} [MeasurableSpace X]
    {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    (hmeas : Measurable (Function.uncurry k)) {K : ℝ} (hKpos : 0 < K)
    (hnonneg : ∀ x y, 0 ≤ k x y) (hK : ∀ x, k x x ≤ K)
    (P : Measure X) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : Real.sqrt (2 * K / n) ≤ t) :
    ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)).real
        {p : (Fin n → X) × (Fin n → X) | t ≤ twoSampleEmpiricalMMD k p.1 p.2} ≤
      Real.exp (-(n : ℝ) * (t - Real.sqrt (2 * K / n)) ^ 2 / (2 * K)) := by
  set π := (Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)
  have hexp := twoSampleEmpiricalMMD_expectation_le_of_eq hk hmeas hK P hn
  have hsub : {p : (Fin n → X) × (Fin n → X) | t ≤ twoSampleEmpiricalMMD k p.1 p.2} ⊆
      {p : (Fin n → X) × (Fin n → X) |
        t - Real.sqrt (2 * K / n) ≤ twoSampleEmpiricalMMD k p.1 p.2 -
          ∫ q : (Fin n → X) × (Fin n → X), twoSampleEmpiricalMMD k q.1 q.2 ∂π} := fun p hp ↦ by
    dsimp only [Set.mem_ofPred_eq] at hp ⊢; linarith
  exact (measureReal_mono hsub).trans
    (empiricalMMD_concentration_bound hk hmeas hKpos hnonneg hK P P hn (sub_nonneg.mpr ht))

end RademacherAndConcentration

/-! ### 5. Non-Vacuity Witness -/

section Witnesses

/-- **Finite-sample concentration witness for Gaussian RBF on standard normal samples**. -/
private theorem gaussianRBF_gaussianReal_concentration_witness {n : ℕ} (hn : 1 ≤ n)
    {t : ℝ} (ht : Real.sqrt (2 / n) ≤ t) :
    let k : ℝ → ℝ → ℝ := fun x y ↦ Real.exp (-((x - y) ^ 2))
    let P : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
    (∫ p : (Fin n → ℝ) × (Fin n → ℝ), twoSampleEmpiricalMMD k p.1 p.2
        ∂((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ P))) ≤
      Real.sqrt (2 / n) ∧
    ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)).real
        {p : (Fin n → ℝ) × (Fin n → ℝ) | t ≤ twoSampleEmpiricalMMD k p.1 p.2} ≤
      Real.exp (-(n : ℝ) * (t - Real.sqrt (2 / n)) ^ 2 / 2) := by
  intro k P
  have hk : Matrix.PosSemidef k := by
    simpa using Matrix.posSemidef_rexp_neg_mul_sq_norm (V := ℝ) zero_le_one
  have hmeas : Measurable (Function.uncurry k) := by fun_prop
  have hnonneg : ∀ x y : ℝ, 0 ≤ k x y := fun x y ↦ (Real.exp_pos _).le
  have hK : ∀ x : ℝ, k x x ≤ 1 := fun x ↦ by simp [k]
  refine ⟨?_, ?_⟩
  · simpa using twoSampleEmpiricalMMD_expectation_le_of_eq hk hmeas hK P hn
  · simpa using empiricalMMD_concentration_bound_null hk hmeas zero_lt_one hnonneg hK P hn
      (by simpa using ht)

end Witnesses

end PaperLib.ProbabilityTheory
