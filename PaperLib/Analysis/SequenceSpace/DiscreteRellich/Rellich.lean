module

public import PaperLib.Analysis.SequenceSpace.DiscreteRellich.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Weighted Bi-Laplacians, Second-Order Rellich Factorizations, and Higher-Order Conjecture

Second-order discrete Rellich factorization theory, unconditional improved Keller–Pinchover–
Pogorzelski ($\alpha = 1$) and Gerhat–Krejčiřík–Štampach ($\alpha = 2$) inequalities, the
Gamma–binomial comparison to Knopp's inequality, and the canonical open higher-order discrete
Rellich conjecture on $\mathbb{N}_0 = \{0, 1, 2, \dots\}$.

## Main declarations

* `PaperLib.SequenceSpace.weightedDirichletBiLaplacian`,
  `PaperLib.SequenceSpace.weightedDirichletBiLaplacianLM`,
  `PaperLib.SequenceSpace.dirichletBiLaplacian`,
  `PaperLib.SequenceSpace.weightedDirichletBiLaplacian_zero`,
  `PaperLib.SequenceSpace.weightedDirichletBiLaplacian_one`,
  `PaperLib.SequenceSpace.weightedDirichletBiLaplacian_add_two`,
  `PaperLib.SequenceSpace.tsum_weightedDirichletBiLaplacian_mul_conj`.
* `PaperLib.SequenceSpace.rellichWeight2`, `PaperLib.SequenceSpace.rellichWeight2_eq_div`,
  `PaperLib.SequenceSpace.rellichGammaSq`, `PaperLib.SequenceSpace.rellichBeta`,
  `PaperLib.SequenceSpace.rellichRemainder2`,
  `PaperLib.SequenceSpace.tsum_weighted_rellich2_factorization`,
  `PaperLib.SequenceSpace.tsum_rellichWeight2_le`,
  `PaperLib.SequenceSpace.tsum_rellichWeight2_lt`.
* `PaperLib.SequenceSpace.kppWeight`, `PaperLib.SequenceSpace.kppWeight_eq_hardyWeight`,
  `PaperLib.SequenceSpace.kppWeight_gt`, `PaperLib.SequenceSpace.improved_discrete_hardy_kpp`,
  `PaperLib.SequenceSpace.improved_discrete_hardy_kpp_lt`,
  `PaperLib.SequenceSpace.isCriticalHardyWeight_kppWeight`,
  `PaperLib.SequenceSpace.gksRellichWeight2`,
  `PaperLib.SequenceSpace.gksRellichWeight2_eq_rellichWeight2`,
  `PaperLib.SequenceSpace.gks_rellichGammaSq_bounds`, `PaperLib.SequenceSpace.gksRellichWeight2_gt`,
  `PaperLib.SequenceSpace.improved_discrete_rellich_gks`,
  `PaperLib.SequenceSpace.improved_discrete_rellich_gks_lt`.
* `PaperLib.SequenceSpace.gamma_nat_add_half_eq_factorial`,
  `PaperLib.SequenceSpace.gamma_ratio_sq_div_choose_sq_le`,
  `PaperLib.SequenceSpace.gamma_ratio_sq_div_choose_sq_lt`.
* `PaperLib.SequenceSpace.higherOrderRellichWeight`,
  `PaperLib.SequenceSpace.higherOrderRellichConst`,
  `PaperLib.SequenceSpace.HigherOrderDiscreteRellichConjectureFor`,
  `PaperLib.SequenceSpace.HigherOrderDiscreteRellichConjecture`,
  `PaperLib.SequenceSpace.higherOrderDiscreteRellichConjectureFor_one`,
  `PaperLib.SequenceSpace.higherOrderDiscreteRellichConjectureFor_two`,
  `PaperLib.SequenceSpace.not_higherOrderDiscreteRellichConjectureFor_zero`,
  `PaperLib.SequenceSpace.not_higherOrderRellich_without_boundary`,
  `PaperLib.SequenceSpace.discreteRellich_gks_witness_single_two`.
-/

public section

open Filter Finset
open scoped BigOperators Nat

namespace PaperLib.SequenceSpace

/-! ### Section 1: Weighted Bi-Laplacians, Second-Order Weights, and Recurrence -/

/-- The weighted discrete bi-Laplacian `(-Δ_δ)^2 = (-Δ_δ) ∘ (-Δ_δ)`. -/
def weightedDirichletBiLaplacian (δ : ℕ → ℝ) (A : ℕ → ℂ) : ℕ → ℂ :=
  weightedDirichletLaplacian δ (weightedDirichletLaplacian δ A)

/-- Definitional characterization of `PaperLib.SequenceSpace.weightedDirichletBiLaplacian`. -/
theorem weightedDirichletBiLaplacian_def (δ : ℕ → ℝ) (A : ℕ → ℂ) :
    weightedDirichletBiLaplacian δ A =
      weightedDirichletLaplacian δ (weightedDirichletLaplacian δ A) := by rfl

@[simp] theorem weightedDirichletBiLaplacian_zero_seq (δ : ℕ → ℝ) :
    weightedDirichletBiLaplacian δ (0 : ℕ → ℂ) = 0 := by simp [weightedDirichletBiLaplacian_def]

theorem weightedDirichletBiLaplacian_add (δ : ℕ → ℝ) (A B : ℕ → ℂ) :
    weightedDirichletBiLaplacian δ (A + B) =
      weightedDirichletBiLaplacian δ A + weightedDirichletBiLaplacian δ B := by
  simp [weightedDirichletBiLaplacian_def, weightedDirichletLaplacian_add]

theorem weightedDirichletBiLaplacian_smul (δ : ℕ → ℝ) (c : ℂ) (A : ℕ → ℂ) :
    weightedDirichletBiLaplacian δ (c • A) = c • weightedDirichletBiLaplacian δ A := by
  simp [weightedDirichletBiLaplacian_def, weightedDirichletLaplacian_smul]

/-- Exact formula for `weightedDirichletBiLaplacian δ A 0`. -/
@[simp] theorem weightedDirichletBiLaplacian_zero (δ : ℕ → ℝ) (A : ℕ → ℂ) :
    weightedDirichletBiLaplacian δ A 0 = (((δ 0 + δ 1) ^ 2 + δ 1 ^ 2 : ℝ) : ℂ) * A 0 -
      ((δ 0 * δ 1 + 2 * δ 1 ^ 2 + δ 1 * δ 2 : ℝ) : ℂ) * A 1 + ((δ 1 * δ 2 : ℝ) : ℂ) * A 2 := by
  rw [weightedDirichletBiLaplacian_def, weightedDirichletLaplacian_zero,
    weightedDirichletLaplacian_zero, weightedDirichletLaplacian_succ]; push_cast; ring

/-- Exact formula for `weightedDirichletBiLaplacian δ A 1`. -/
@[simp] theorem weightedDirichletBiLaplacian_one (δ : ℕ → ℝ) (A : ℕ → ℂ) :
    weightedDirichletBiLaplacian δ A 1 =
      -((δ 0 * δ 1 + 2 * δ 1 ^ 2 + δ 1 * δ 2 : ℝ) : ℂ) * A 0 +
        (((δ 1 + δ 2) ^ 2 + δ 1 ^ 2 + δ 2 ^ 2 : ℝ) : ℂ) * A 1 -
        ((2 * δ 2 ^ 2 + δ 1 * δ 2 + δ 2 * δ 3 : ℝ) : ℂ) * A 2 +
        ((δ 2 * δ 3 : ℝ) : ℂ) * A 3 := by
  rw [weightedDirichletBiLaplacian_def, weightedDirichletLaplacian_succ,
    weightedDirichletLaplacian_zero, weightedDirichletLaplacian_succ,
    weightedDirichletLaplacian_succ]; push_cast; ring

/-- Exact five-point formula for `weightedDirichletBiLaplacian δ A (n + 2)`. -/
@[simp] theorem weightedDirichletBiLaplacian_add_two (δ : ℕ → ℝ) (A : ℕ → ℂ) (n : ℕ) :
    weightedDirichletBiLaplacian δ A (n + 2) =
      (((δ (n + 2) + δ (n + 3)) ^ 2 + δ (n + 2) ^ 2 + δ (n + 3) ^ 2 : ℝ) : ℂ) * A (n + 2) -
        ((2 * δ (n + 2) ^ 2 + δ (n + 1) * δ (n + 2) + δ (n + 2) * δ (n + 3) : ℝ) : ℂ) *
          A (n + 1) -
        ((2 * δ (n + 3) ^ 2 + δ (n + 2) * δ (n + 3) + δ (n + 3) * δ (n + 4) : ℝ) : ℂ) *
          A (n + 3) + ((δ (n + 1) * δ (n + 2) : ℝ) : ℂ) * A n +
        ((δ (n + 3) * δ (n + 4) : ℝ) : ℂ) * A (n + 4) := by
  rw [weightedDirichletBiLaplacian_def, weightedDirichletLaplacian_succ,
    weightedDirichletLaplacian_succ, weightedDirichletLaplacian_succ,
    weightedDirichletLaplacian_succ]; push_cast; ring

/-- The weighted discrete bi-Laplacian `weightedDirichletBiLaplacian δ` as a `ℂ`-linear map. -/
def weightedDirichletBiLaplacianLM (δ : ℕ → ℝ) : (ℕ → ℂ) →ₗ[ℂ] (ℕ → ℂ) where
  toFun := weightedDirichletBiLaplacian δ
  map_add' := weightedDirichletBiLaplacian_add δ
  map_smul' := weightedDirichletBiLaplacian_smul δ

@[simp] theorem weightedDirichletBiLaplacianLM_apply (δ : ℕ → ℝ) (A : ℕ → ℂ) :
    weightedDirichletBiLaplacianLM δ A = weightedDirichletBiLaplacian δ A := by rfl

/-- The unweighted discrete bi-Laplacian `(-Δ)^2 = (-Δ_1)^2`. -/
def dirichletBiLaplacian (A : ℕ → ℂ) : ℕ → ℂ := weightedDirichletBiLaplacian (fun _ ↦ 1) A

/-- Definitional characterization of `PaperLib.SequenceSpace.dirichletBiLaplacian`. -/
theorem dirichletBiLaplacian_def (A : ℕ → ℂ) :
    dirichletBiLaplacian A = weightedDirichletBiLaplacian (fun _ ↦ 1) A := by rfl

/-- Equivalence between `dirichletBiLaplacian` and `dirichletLaplacian^[2]`. -/
theorem dirichletBiLaplacian_eq_iterate_two (A : ℕ → ℂ) :
    dirichletBiLaplacian A = dirichletLaplacian^[2] A := by
  rw [dirichletBiLaplacian_def, weightedDirichletBiLaplacian_def, Function.iterate_succ_apply',
    Function.iterate_one, dirichletLaplacian_def, dirichletLaplacian_def]

@[simp] theorem dirichletBiLaplacian_zero_seq : dirichletBiLaplacian (0 : ℕ → ℂ) = 0 := by
  simp [dirichletBiLaplacian_def]

private lemma finsupp_eq_zero_of_sup_lt (A : ℕ →₀ ℂ) {n : ℕ} (hn : A.support.sup id < n) :
    A n = 0 := by
  by_contra hne
  exact absurd (by simpa using Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hne)) (by omega)

private lemma finite_support_finsupp (A : ℕ →₀ ℂ) : (Function.support (A : ℕ → ℂ)).Finite :=
  A.support.finite_toSet.subset fun _ hn ↦ Finsupp.mem_support_iff.mpr hn

private lemma summable_of_gt_zero {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    {f : ℕ → M} {N : ℕ} (hf : ∀ n ≥ N, f n = 0) : Summable f :=
  summable_of_ne_finset_zero (s := Finset.range N) fun n hn ↦
    hf n (not_lt.mp (Finset.mem_range.not.mp hn))

/-- Second-order discrete energy pairing on `ℕ →₀ ℂ` with `A 0 = 0` and `A 1 = 0`:
`(∑' n, (-Δ_δ)^2 A (n + 2) * star (A (n + 2))).re = ∑' n, ‖(-Δ_δ A) (n + 1)‖ ^ 2`. -/
theorem tsum_weightedDirichletBiLaplacian_mul_conj (δ : ℕ → ℝ) {A : ℕ →₀ ℂ}
    (hA0 : A 0 = 0) (hA1 : A 1 = 0) :
    (∑' n : ℕ, weightedDirichletBiLaplacian δ A (n + 2) * star (A (n + 2))).re =
      ∑' n : ℕ, ‖weightedDirichletLaplacian δ A (n + 1)‖ ^ 2 := by
  have hL0 : weightedDirichletLaplacian δ A 0 = 0 := by
    rw [weightedDirichletLaplacian_zero, hA0, hA1, mul_zero, mul_zero, sub_zero]
  have hL_symm := tsum_weightedDirichletLaplacian_mul_conj_symm δ
    (finite_support_weightedDirichletLaplacian_of_finsupp δ A) (finite_support_finsupp A)
  have hlhs_shift : ∑' n : ℕ, weightedDirichletBiLaplacian δ A (n + 2) * star (A (n + 2)) =
      ∑' n : ℕ, weightedDirichletBiLaplacian δ A n * star (A n) := by
    have hs : Summable fun n : ℕ ↦ weightedDirichletBiLaplacian δ A n * star (A n) :=
      summable_of_gt_zero (N := A.support.sup id + 1) fun n hn ↦ by
        simp [finsupp_eq_zero_of_sup_lt A (by omega : _ < n)]
    have hs1 : Summable fun n : ℕ ↦ weightedDirichletBiLaplacian δ A (n + 1) * star (A (n + 1)) :=
      summable_of_gt_zero (N := A.support.sup id + 1) fun n hn ↦ by
        simp [finsupp_eq_zero_of_sup_lt A (by omega : _ < n + 1)]
    rw [hs.tsum_eq_zero_add, hA0, star_zero, mul_zero, zero_add,
      hs1.tsum_eq_zero_add, hA1, star_zero, mul_zero, zero_add]
  have hL_van : ∀ n ≥ A.support.sup id + 2, weightedDirichletLaplacian δ A n = 0 := fun n hn ↦
    weightedDirichletLaplacian_eq_zero_of_gt δ
      (fun _ hk ↦ finsupp_eq_zero_of_sup_lt A hk) (by omega)
  let M : ℕ := A.support.sup id + 2
  have hs_mul : Summable fun n : ℕ ↦
      weightedDirichletLaplacian δ A n * star (weightedDirichletLaplacian δ A n) :=
    summable_of_gt_zero (N := M) fun n hn ↦ by rw [hL_van n hn, zero_mul]
  have hrhs_norm :
      ∑' n : ℕ, weightedDirichletLaplacian δ A n * star (weightedDirichletLaplacian δ A n) =
        ((∑' n : ℕ, ‖weightedDirichletLaplacian δ A (n + 1)‖ ^ 2 : ℝ) : ℂ) := by
    rw [hs_mul.tsum_eq_zero_add, hL0, zero_mul, zero_add,
      tsum_eq_sum (s := Finset.range M) fun n hn ↦ by
        rw [Finset.mem_range, not_lt] at hn; rw [hL_van (n + 1) (by omega), zero_mul],
      tsum_eq_sum (s := Finset.range M) fun n hn ↦ by
        rw [Finset.mem_range, not_lt] at hn; rw [hL_van (n + 1) (by omega)]; simp,
      Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hlhs_shift, weightedDirichletBiLaplacian_def, hL_symm, hrhs_norm, Complex.ofReal_re]

/-- The second-order induced Rellich weight `σ_n^{(2)}(δ, μ) = ((-Δ_δ)^2 μ)_n / μ_n`. -/
noncomputable def rellichWeight2 (δ μ : ℕ → ℝ) (n : ℕ) : ℝ :=
  (δ n + δ (n + 1)) ^ 2 + δ n ^ 2 + δ (n + 1) ^ 2 -
    μ (n - 1) / μ n * (2 * δ n ^ 2 + δ (n - 1) * δ n + δ n * δ (n + 1)) -
    μ (n + 1) / μ n * (2 * δ (n + 1) ^ 2 + δ n * δ (n + 1) + δ (n + 1) * δ (n + 2)) +
    μ (n - 2) / μ n * (δ (n - 1) * δ n) + μ (n + 2) / μ n * (δ (n + 1) * δ (n + 2))

/-- Definitional characterization of `PaperLib.SequenceSpace.rellichWeight2`. -/
theorem rellichWeight2_def (δ μ : ℕ → ℝ) (n : ℕ) :
    rellichWeight2 δ μ n = (δ n + δ (n + 1)) ^ 2 + δ n ^ 2 + δ (n + 1) ^ 2 -
      μ (n - 1) / μ n * (2 * δ n ^ 2 + δ (n - 1) * δ n + δ n * δ (n + 1)) -
      μ (n + 1) / μ n * (2 * δ (n + 1) ^ 2 + δ n * δ (n + 1) + δ (n + 1) * δ (n + 2)) +
      μ (n - 2) / μ n * (δ (n - 1) * δ n) + μ (n + 2) / μ n * (δ (n + 1) * δ (n + 2)) := by rfl

/-- Identification of `rellichWeight2 δ μ n` with `((-Δ_δ)^2 μ)_n / μ_n` for `2 ≤ n` and
`μ n ≠ 0`. -/
theorem rellichWeight2_eq_div (δ μ : ℕ → ℝ) {n : ℕ} (hn : 2 ≤ n) (hμn : μ n ≠ 0) :
    ((rellichWeight2 δ μ n : ℝ) : ℂ) =
      weightedDirichletBiLaplacian δ (fun k ↦ (μ k : ℂ)) n / (μ n : ℂ) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  rw [rellichWeight2_def, weightedDirichletBiLaplacian_add_two]
  simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
  push_cast; field_simp [Complex.ofReal_ne_zero.mpr hμn]

/-- The second-order Riccati factorization recurrence `(γ_n^2)_{n ≥ 0}`, with `0 ↦ 0` and
`n ≥ 1` matching the bi-Laplacian factorization recurrence. -/
noncomputable def rellichGammaSq (δ μ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => (μ 2 / μ 1) * (2 * (δ 2 / δ 3) + δ 1 / δ 3 + 1) - μ 3 / μ 1
  | n + 2 => (1 / (δ (n + 3) * δ (n + 4))) * (μ (n + 3) / μ (n + 2)) *
      (2 * δ (n + 3) ^ 2 + δ (n + 2) * δ (n + 3) + δ (n + 3) * δ (n + 4) -
        (μ (n + 4) / μ (n + 3)) * (δ (n + 3) * δ (n + 4)) -
        (μ (n + 1) / μ (n + 2)) * (δ (n + 2) * δ (n + 3)) -
        (μ (n + 3) / (μ (n + 2) * rellichGammaSq δ μ (n + 1))) * (δ (n + 2) * δ (n + 3)))

@[simp] theorem rellichGammaSq_zero (δ μ : ℕ → ℝ) : rellichGammaSq δ μ 0 = 0 := by rfl

@[simp] theorem rellichGammaSq_one (δ μ : ℕ → ℝ) :
    rellichGammaSq δ μ 1 = (μ 2 / μ 1) * (2 * (δ 2 / δ 3) + δ 1 / δ 3 + 1) - μ 3 / μ 1 := by rfl

@[simp] theorem rellichGammaSq_add_two (δ μ : ℕ → ℝ) (n : ℕ) :
    rellichGammaSq δ μ (n + 2) = (1 / (δ (n + 3) * δ (n + 4))) * (μ (n + 3) / μ (n + 2)) *
      (2 * δ (n + 3) ^ 2 + δ (n + 2) * δ (n + 3) + δ (n + 3) * δ (n + 4) -
        (μ (n + 4) / μ (n + 3)) * (δ (n + 3) * δ (n + 4)) -
        (μ (n + 1) / μ (n + 2)) * (δ (n + 2) * δ (n + 3)) -
        (μ (n + 3) / (μ (n + 2) * rellichGammaSq δ μ (n + 1))) * (δ (n + 2) * δ (n + 3))) := by
  rfl

/-- The second-order factorization coefficient `β_n` associated with `δ`, `μ`, and `γ`. -/
noncomputable def rellichBeta (δ μ γ : ℕ → ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (δ (n + 2)) * (γ n * (μ n / μ (n + 1)) + (1 / γ n) * (μ (n + 2) / μ (n + 1)))

/-- Definitional characterization of `PaperLib.SequenceSpace.rellichBeta`. -/
theorem rellichBeta_def (δ μ γ : ℕ → ℝ) (n : ℕ) : rellichBeta δ μ γ n =
    Real.sqrt (δ (n + 2)) * (γ n * (μ n / μ (n + 1)) + (1 / γ n) * (μ (n + 2) / μ (n + 1))) := by
  rfl

/-- The second-order three-term remainder operator `(R_δ^{(2)} A)_n`. -/
noncomputable def rellichRemainder2 (δ γ β : ℕ → ℝ) (A : ℕ → ℂ) (n : ℕ) : ℂ :=
  ((γ n * Real.sqrt (δ (n + 1) * δ (n + 2)) : ℝ) : ℂ) * A n -
    ((β n * Real.sqrt (δ (n + 1)) : ℝ) : ℂ) * A (n + 1) +
    ((Real.sqrt (δ (n + 1) * δ (n + 2)) / γ n : ℝ) : ℂ) * A (n + 2)

/-- Definitional characterization of `PaperLib.SequenceSpace.rellichRemainder2`. -/
theorem rellichRemainder2_def (δ γ β : ℕ → ℝ) (A : ℕ → ℂ) (n : ℕ) :
    rellichRemainder2 δ γ β A n = ((γ n * Real.sqrt (δ (n + 1) * δ (n + 2)) : ℝ) : ℂ) * A n -
      ((β n * Real.sqrt (δ (n + 1)) : ℝ) : ℂ) * A (n + 1) +
      ((Real.sqrt (δ (n + 1) * δ (n + 2)) / γ n : ℝ) : ℂ) * A (n + 2) := by rfl

@[simp] theorem rellichRemainder2_zero_seq (δ γ β : ℕ → ℝ) (n : ℕ) :
    rellichRemainder2 δ γ β (0 : ℕ → ℂ) n = 0 := by simp [rellichRemainder2_def]

/-- Annihilation property `(R_δ^{(2)} μ)_n = 0` for `β = rellichBeta δ μ γ`. -/
theorem rellichRemainder2_apply_self_eq_zero (δ μ γ : ℕ → ℝ) {n : ℕ}
    (hδ1 : 0 ≤ δ (n + 1)) (hμ1 : μ (n + 1) ≠ 0) (hγ : γ n ≠ 0) :
    rellichRemainder2 δ γ (rellichBeta δ μ γ) (fun k ↦ (μ k : ℂ)) n = 0 := by
  rw [rellichRemainder2_def, rellichBeta_def, Real.sqrt_mul hδ1]; push_cast
  field_simp [hμ1, hγ]; ring

/-! ### Section 2: Weighted Second-Order Bi-Laplacian Factorization Identity -/

private lemma norm_sq_three_real (a b c : ℝ) (z₁ z₂ z₃ : ℂ) :
    ‖(a : ℂ) * z₁ + (b : ℂ) * z₂ + (c : ℂ) * z₃‖ ^ 2 =
      a ^ 2 * ‖z₁‖ ^ 2 + b ^ 2 * ‖z₂‖ ^ 2 + c ^ 2 * ‖z₃‖ ^ 2 +
        2 * (a * b) * (z₁ * star z₂).re + 2 * (b * c) * (z₂ * star z₃).re +
        2 * (a * c) * (z₁ * star z₃).re := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  ring

private noncomputable def rellichP (δ μ : ℕ → ℝ) (n : ℕ) : ℝ :=
  δ (n + 1) * δ (n + 2) * (rellichGammaSq δ μ n * (μ n / μ (n + 1)) + μ (n + 2) / μ (n + 1))

private noncomputable def rellichQ (δ μ : ℕ → ℝ) (n : ℕ) : ℝ :=
  δ (n + 1) * δ (n + 2) * (μ n / μ (n + 1) + μ (n + 2) / (rellichGammaSq δ μ n * μ (n + 1)))

private lemma rellichP_one {δ μ : ℕ → ℝ} (hδ3 : δ 3 ≠ 0) (hμ1 : μ 1 ≠ 0) (hμ2 : μ 2 ≠ 0) :
    rellichP δ μ 1 = 2 * δ 2 ^ 2 + δ 1 * δ 2 + δ 2 * δ 3 := by
  simp only [rellichP, rellichGammaSq_one]; field_simp [hδ3, hμ1, hμ2]; ring

private lemma rellichP_add_rellichQ {δ μ : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hδ1 : δ (n + 1) ≠ 0) (hδ2 : δ (n + 2) ≠ 0) (hδ3 : δ (n + 3) ≠ 0)
    (hμ0 : μ n ≠ 0) (hμ1 : μ (n + 1) ≠ 0) (hμ2 : μ (n + 2) ≠ 0)
    (hγ : rellichGammaSq δ μ n ≠ 0) :
    rellichP δ μ (n + 1) + rellichQ δ μ n =
      2 * δ (n + 2) ^ 2 + δ (n + 1) * δ (n + 2) + δ (n + 2) * δ (n + 3) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [rellichP, rellichQ, rellichGammaSq_add_two]
  field_simp [hδ1, hδ2, hδ3, hμ0, hμ1, hμ2, hγ]; ring

private lemma beta_sq_mul_delta {δ μ : ℕ → ℝ} {m : ℕ} (hδ2 : 0 ≤ δ (m + 2))
    (hμ1 : μ (m + 1) ≠ 0) (hγ : 0 < rellichGammaSq δ μ m) :
    rellichBeta δ μ (fun k ↦ Real.sqrt (rellichGammaSq δ μ k)) m ^ 2 * δ (m + 1) =
      (rellichP δ μ m * μ m + rellichQ δ μ m * μ (m + 2)) / μ (m + 1) := by
  simp only [rellichBeta_def, rellichP, rellichQ]
  rw [mul_pow, Real.sq_sqrt hδ2]
  field_simp [(Real.sqrt_pos.mpr hγ).ne', hμ1, hγ.ne']
  rw [Real.sq_sqrt hγ.le]; ring

private lemma coeff_diag_zero {δ μ : ℕ → ℝ} (hδ : ∀ n ≥ 1, 0 < δ n)
    (hμ0 : μ 0 = 0) (hμ : ∀ n ≥ 1, 0 < μ n) (hγ : ∀ n ≥ 1, 0 < rellichGammaSq δ μ n) :
    rellichWeight2 δ μ 2 + rellichGammaSq δ μ 2 * δ 3 * δ 4 +
        rellichBeta δ μ (fun k ↦ Real.sqrt (rellichGammaSq δ μ k)) 1 ^ 2 * δ 2 =
      (δ 2 + δ 3) ^ 2 + δ 2 ^ 2 + δ 3 ^ 2 := by
  have h1 := beta_sq_mul_delta (hδ 3 (by omega)).le (hμ 2 (by omega)).ne' (hγ 1 (by omega))
  have hP1 := rellichP_one (hδ 3 (by omega)).ne' (hμ 1 (by omega)).ne' (hμ 2 (by omega)).ne'
  have hPQ := rellichP_add_rellichQ (δ := δ) (μ := μ) (n := 1) le_rfl (hδ 2 (by omega)).ne'
    (hδ 3 (by omega)).ne' (hδ 4 (by omega)).ne' (hμ 1 (by omega)).ne' (hμ 2 (by omega)).ne'
    (hμ 3 (by omega)).ne' (hγ 1 (by omega)).ne'
  have h2 : rellichGammaSq δ μ 2 * δ 3 * δ 4 =
      (rellichP δ μ 2 * μ 3 - δ 3 * δ 4 * μ 4) / μ 2 := by
    simp only [rellichP]; field_simp [(hμ 2 (by omega)).ne', (hμ 3 (by omega)).ne']; ring
  rw [h1, h2, rellichWeight2_def, hμ0]; simp only [Nat.reduceSub, Nat.reduceAdd, zero_div,
    zero_mul, add_zero]; field_simp [(hμ 2 (by omega)).ne']
  have hP1' : rellichP δ μ 1 * μ 1 + (rellichP δ μ 2 + rellichQ δ μ 1) * μ 3 =
      (2 * δ 2 ^ 2 + δ 1 * δ 2 + δ 2 * δ 3) * μ 1 +
        (2 * δ 3 ^ 2 + δ 2 * δ 3 + δ 3 * δ 4) * μ 3 := by rw [hP1, hPQ]
  linarith

private lemma coeff_diag_succ {δ μ : ℕ → ℝ} (hδ : ∀ n ≥ 1, 0 < δ n)
    (hμ : ∀ n ≥ 1, 0 < μ n) (hγ : ∀ n ≥ 1, 0 < rellichGammaSq δ μ n) (k : ℕ) :
    rellichWeight2 δ μ (k + 3) + rellichGammaSq δ μ (k + 3) * δ (k + 4) * δ (k + 5) +
        rellichBeta δ μ (fun j ↦ Real.sqrt (rellichGammaSq δ μ j)) (k + 2) ^ 2 * δ (k + 3) +
        δ (k + 2) * δ (k + 3) / rellichGammaSq δ μ (k + 1) =
      (δ (k + 3) + δ (k + 4)) ^ 2 + δ (k + 3) ^ 2 + δ (k + 4) ^ 2 := by
  have h1 := beta_sq_mul_delta (hδ (k + 4) (by omega)).le (hμ (k + 3) (by omega)).ne'
    (hγ (k + 2) (by omega))
  have h2 : rellichGammaSq δ μ (k + 3) * δ (k + 4) * δ (k + 5) =
      (rellichP δ μ (k + 3) * μ (k + 4) - δ (k + 4) * δ (k + 5) * μ (k + 5)) / μ (k + 3) := by
    simp only [rellichP]; field_simp [(hμ (k + 3) (by omega)).ne', (hμ (k + 4) (by omega)).ne']
    ring
  have h3 : δ (k + 2) * δ (k + 3) / rellichGammaSq δ μ (k + 1) =
      (rellichQ δ μ (k + 1) * μ (k + 2) - δ (k + 2) * δ (k + 3) * μ (k + 1)) / μ (k + 3) := by
    simp only [rellichQ]; field_simp [(hμ (k + 3) (by omega)).ne', (hμ (k + 2) (by omega)).ne',
      (hγ (k + 1) (by omega)).ne']; ring
  have hPQ1 := rellichP_add_rellichQ (δ := δ) (μ := μ) (n := k + 1) (by omega)
    (hδ (k + 2) (by omega)).ne' (hδ (k + 3) (by omega)).ne' (hδ (k + 4) (by omega)).ne'
    (hμ (k + 1) (by omega)).ne' (hμ (k + 2) (by omega)).ne' (hμ (k + 3) (by omega)).ne'
    (hγ (k + 1) (by omega)).ne'
  have hPQ2 := rellichP_add_rellichQ (δ := δ) (μ := μ) (n := k + 2) (by omega)
    (hδ (k + 3) (by omega)).ne' (hδ (k + 4) (by omega)).ne' (hδ (k + 5) (by omega)).ne'
    (hμ (k + 2) (by omega)).ne' (hμ (k + 3) (by omega)).ne' (hμ (k + 4) (by omega)).ne'
    (hγ (k + 2) (by omega)).ne'
  rw [h1, h2, h3, rellichWeight2_def]; simp only [show k + 3 - 1 = k + 2 by omega,
    show k + 3 - 2 = k + 1 by omega, show k + 3 + 1 = k + 4 by omega,
    show k + 3 + 2 = k + 5 by omega]; field_simp [(hμ (k + 3) (by omega)).ne']
  have hPQ : (rellichP δ μ (k + 2) + rellichQ δ μ (k + 1)) * μ (k + 2) +
        (rellichP δ μ (k + 3) + rellichQ δ μ (k + 2)) * μ (k + 4) =
      (2 * δ (k + 3) ^ 2 + δ (k + 2) * δ (k + 3) + δ (k + 3) * δ (k + 4)) * μ (k + 2) +
        (2 * δ (k + 4) ^ 2 + δ (k + 3) * δ (k + 4) + δ (k + 4) * δ (k + 5)) * μ (k + 4) := by
    rw [hPQ1, hPQ2]
  linarith

private lemma coeff_cross_succ {δ μ : ℕ → ℝ} (hδ : ∀ n ≥ 1, 0 < δ n)
    (hμ : ∀ n ≥ 1, 0 < μ n) (hγ : ∀ n ≥ 1, 0 < rellichGammaSq δ μ n) (k : ℕ) :
    Real.sqrt (rellichGammaSq δ μ (k + 2)) *
          rellichBeta δ μ (fun j ↦ Real.sqrt (rellichGammaSq δ μ j)) (k + 2) *
          δ (k + 3) * Real.sqrt (δ (k + 4)) +
        rellichBeta δ μ (fun j ↦ Real.sqrt (rellichGammaSq δ μ j)) (k + 1) /
          Real.sqrt (rellichGammaSq δ μ (k + 1)) * δ (k + 2) * Real.sqrt (δ (k + 3)) =
      2 * δ (k + 3) ^ 2 + δ (k + 2) * δ (k + 3) + δ (k + 3) * δ (k + 4) := by
  have hPQ := rellichP_add_rellichQ (δ := δ) (μ := μ) (n := k + 1) (by omega)
    (hδ (k + 2) (by omega)).ne' (hδ (k + 3) (by omega)).ne' (hδ (k + 4) (by omega)).ne'
    (hμ (k + 1) (by omega)).ne' (hμ (k + 2) (by omega)).ne' (hμ (k + 3) (by omega)).ne'
    (hγ (k + 1) (by omega)).ne'
  have hm1 : ∀ m : ℕ, 1 ≤ m → Real.sqrt (rellichGammaSq δ μ m) *
      rellichBeta δ μ (fun j ↦ Real.sqrt (rellichGammaSq δ μ j)) m = Real.sqrt (δ (m + 2)) *
      (rellichGammaSq δ μ m * (μ m / μ (m + 1)) + μ (m + 2) / μ (m + 1)) := fun m hm ↦ by
    rw [rellichBeta_def]; field_simp [(Real.sqrt_pos.mpr (hγ m hm)).ne']
    rw [Real.sq_sqrt (hγ m hm).le]; ring
  have hm2 : ∀ m : ℕ, 1 ≤ m → rellichBeta δ μ (fun j ↦ Real.sqrt (rellichGammaSq δ μ j)) m /
      Real.sqrt (rellichGammaSq δ μ m) = Real.sqrt (δ (m + 2)) * (μ m / μ (m + 1) +
        μ (m + 2) / (rellichGammaSq δ μ m * μ (m + 1))) := fun m hm ↦ by
    rw [rellichBeta_def]; field_simp [(Real.sqrt_pos.mpr (hγ m hm)).ne', (hγ m hm).ne',
      (hμ (m + 1) (by omega)).ne']; rw [Real.sq_sqrt (hγ m hm).le]; ring
  rw [hm1 (k + 2) (by omega), hm2 (k + 1) (by omega), ← hPQ, rellichP, rellichQ]
  have hs4 := Real.mul_self_sqrt (hδ (k + 4) (by omega)).le
  have hs3 := Real.mul_self_sqrt (hδ (k + 3) (by omega)).le
  rw [show Real.sqrt (δ (k + 4)) * (rellichGammaSq δ μ (k + 2) * (μ (k + 2) / μ (k + 3)) +
        μ (k + 4) / μ (k + 3)) * δ (k + 3) * Real.sqrt (δ (k + 4)) +
      Real.sqrt (δ (k + 3)) * (μ (k + 1) / μ (k + 2) +
        μ (k + 3) / (rellichGammaSq δ μ (k + 1) * μ (k + 2))) * δ (k + 2) * Real.sqrt (δ (k + 3)) =
    δ (k + 3) * (Real.sqrt (δ (k + 4)) * Real.sqrt (δ (k + 4))) *
        (rellichGammaSq δ μ (k + 2) * (μ (k + 2) / μ (k + 3)) + μ (k + 4) / μ (k + 3)) +
      δ (k + 2) * (Real.sqrt (δ (k + 3)) * Real.sqrt (δ (k + 3))) *
        (μ (k + 1) / μ (k + 2) + μ (k + 3) / (rellichGammaSq δ μ (k + 1) * μ (k + 2))) by ring,
    hs4, hs3]

private lemma norm_sq_weightedLaplacian_succ (δ : ℕ → ℝ) (A : ℕ → ℂ) (n : ℕ) :
    ‖weightedDirichletLaplacian δ A (n + 1)‖ ^ 2 = δ (n + 1) ^ 2 * ‖A n‖ ^ 2 +
      (δ (n + 1) + δ (n + 2)) ^ 2 * ‖A (n + 1)‖ ^ 2 + δ (n + 2) ^ 2 * ‖A (n + 2)‖ ^ 2 -
      2 * (δ (n + 1) * (δ (n + 1) + δ (n + 2))) * (A n * star (A (n + 1))).re -
      2 * ((δ (n + 1) + δ (n + 2)) * δ (n + 2)) * (A (n + 1) * star (A (n + 2))).re +
      2 * (δ (n + 1) * δ (n + 2)) * (A n * star (A (n + 2))).re := by
  rw [weightedDirichletLaplacian_succ,
    show ((δ (n + 1) + δ (n + 2) : ℝ) : ℂ) * A (n + 1) - (δ (n + 1) : ℂ) * A n -
        (δ (n + 2) : ℂ) * A (n + 2) =
      ((-δ (n + 1) : ℝ) : ℂ) * A n + ((δ (n + 1) + δ (n + 2) : ℝ) : ℂ) * A (n + 1) +
        ((-δ (n + 2) : ℝ) : ℂ) * A (n + 2) by push_cast; ring, norm_sq_three_real]; ring

private lemma norm_sq_rellichRemainder2_succ {δ γ β : ℕ → ℝ} (A : ℕ → ℂ) {n : ℕ}
    (hδ2 : 0 ≤ δ (n + 2)) (hδ3 : 0 ≤ δ (n + 3)) (hγ : γ (n + 1) ≠ 0) :
    ‖rellichRemainder2 δ γ β A (n + 1)‖ ^ 2 =
      γ (n + 1) ^ 2 * (δ (n + 2) * δ (n + 3)) * ‖A (n + 1)‖ ^ 2 +
        β (n + 1) ^ 2 * δ (n + 2) * ‖A (n + 2)‖ ^ 2 +
        (δ (n + 2) * δ (n + 3)) / γ (n + 1) ^ 2 * ‖A (n + 3)‖ ^ 2 -
        2 * (γ (n + 1) * β (n + 1) * δ (n + 2) * Real.sqrt (δ (n + 3))) *
          (A (n + 1) * star (A (n + 2))).re -
        2 * (β (n + 1) / γ (n + 1) * δ (n + 2) * Real.sqrt (δ (n + 3))) *
          (A (n + 2) * star (A (n + 3))).re +
        2 * (δ (n + 2) * δ (n + 3)) * (A (n + 1) * star (A (n + 3))).re := by
  rw [rellichRemainder2_def, Real.sqrt_mul hδ2,
    show ((γ (n + 1) * (Real.sqrt (δ (n + 2)) * Real.sqrt (δ (n + 3))) : ℝ) : ℂ) * A (n + 1) -
        ((β (n + 1) * Real.sqrt (δ (n + 2)) : ℝ) : ℂ) * A (n + 2) +
        ((Real.sqrt (δ (n + 2)) * Real.sqrt (δ (n + 3)) / γ (n + 1) : ℝ) : ℂ) * A (n + 3) =
      ((γ (n + 1) * (Real.sqrt (δ (n + 2)) * Real.sqrt (δ (n + 3))) : ℝ) : ℂ) * A (n + 1) +
        ((-(β (n + 1) * Real.sqrt (δ (n + 2))) : ℝ) : ℂ) * A (n + 2) +
        ((Real.sqrt (δ (n + 2)) * Real.sqrt (δ (n + 3)) / γ (n + 1) : ℝ) : ℂ) * A (n + 3) by
      push_cast; ring, norm_sq_three_real]
  field_simp [hγ]; rw [Real.sq_sqrt hδ2, Real.sq_sqrt hδ3]; ring

/-- **Weighted second-order bi-Laplacian factorization identity** on `ℕ →₀ ℂ` with `A 0 = 0` and
`A 1 = 0`. -/
theorem tsum_weighted_rellich2_factorization {δ μ : ℕ → ℝ} (hδ : ∀ n ≥ 1, 0 < δ n)
    (hμ0 : μ 0 = 0) (hμ : ∀ n ≥ 1, 0 < μ n) (hγ : ∀ n ≥ 1, 0 < rellichGammaSq δ μ n)
    {A : ℕ →₀ ℂ} (hA0 : A 0 = 0) (hA1 : A 1 = 0) :
    ∑' n : ℕ, ‖weightedDirichletLaplacian δ A (n + 1)‖ ^ 2 =
      ∑' n : ℕ, rellichWeight2 δ μ (n + 2) * ‖A (n + 2)‖ ^ 2 +
        ∑' n : ℕ, ‖rellichRemainder2 δ (fun k ↦ Real.sqrt (rellichGammaSq δ μ k))
          (rellichBeta δ μ (fun k ↦ Real.sqrt (rellichGammaSq δ μ k))) A (n + 1)‖ ^ 2 := by
  let γ : ℕ → ℝ := fun k ↦ Real.sqrt (rellichGammaSq δ μ k); let β : ℕ → ℝ := rellichBeta δ μ γ
  let N : ℕ := A.support.sup id + 1
  have hvan : ∀ n ≥ N, A n = 0 := fun _ hn ↦ finsupp_eq_zero_of_sup_lt A (by omega)
  let u : ℕ → ℝ := fun n ↦ ‖A n‖ ^ 2; let v : ℕ → ℝ := fun n ↦ (A n * star (A (n + 1))).re
  let w : ℕ → ℝ := fun n ↦ (A n * star (A (n + 2))).re
  let F : ℕ → ℝ := fun n ↦ -δ (n + 1) ^ 2 * u n -
    (δ (n + 2) ^ 2 + (δ (n + 1) + δ (n + 2)) ^ 2 - γ (n + 1) ^ 2 * δ (n + 2) * δ (n + 3)) *
      u (n + 1) - (if n = 0 then 0 else δ (n + 1) * δ (n + 2) / γ n ^ 2) * u (n + 2) +
    2 * (δ (n + 1) * (δ (n + 1) + δ (n + 2))) * v n +
    (if n = 0 then 0 else 2 * (β n / γ n * δ (n + 1) * Real.sqrt (δ (n + 2)))) * v (n + 1) -
    2 * (δ (n + 1) * δ (n + 2)) * w n
  have hdiff : ∀ n : ℕ, ‖weightedDirichletLaplacian δ A (n + 1)‖ ^ 2 -
      rellichWeight2 δ μ (n + 2) * ‖A (n + 2)‖ ^ 2 -
      ‖rellichRemainder2 δ γ β A (n + 1)‖ ^ 2 = F (n + 1) - F n := fun n ↦ by
    rw [norm_sq_weightedLaplacian_succ, norm_sq_rellichRemainder2_succ A (hδ (n + 2) (by omega)).le
      (hδ (n + 3) (by omega)).le (Real.sqrt_pos.mpr (hγ (n + 1) (by omega))).ne']
    change _ - rellichWeight2 δ μ (n + 2) * u (n + 2) - _ = _
    cases n with
    | zero =>
        have hd0 : δ 2 ^ 2 - rellichWeight2 δ μ 2 - β 1 ^ 2 * δ 2 =
            -(δ 3 ^ 2 + (δ 2 + δ 3) ^ 2 - rellichGammaSq δ μ 2 * δ 3 * δ 4) := by
          dsimp only [β, γ]; linarith [coeff_diag_zero hδ hμ0 hμ hγ]
        dsimp only [F, u, v, w]
        simp only [zero_add, Nat.succ_ne_zero, ↓reduceIte, hA0, hA1, norm_zero, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul, star_zero,
          Complex.zero_re, sub_zero, add_zero]
        rw [show γ 2 ^ 2 = rellichGammaSq δ μ 2 from Real.sq_sqrt (hγ 2 (by omega)).le]
        linear_combination ‖A 2‖ ^ 2 * hd0
    | succ k =>
        have hγ1 := Real.sq_sqrt (hγ (k + 1) (by omega)).le
        have hγ2 := Real.sq_sqrt (hγ (k + 2) (by omega)).le
        have hγ3 := Real.sq_sqrt (hγ (k + 3) (by omega)).le
        have hd_eq : δ (k + 3) ^ 2 - rellichWeight2 δ μ (k + 3) - β (k + 2) ^ 2 * δ (k + 3) =
            -(δ (k + 4) ^ 2 + (δ (k + 3) + δ (k + 4)) ^ 2 -
                rellichGammaSq δ μ (k + 3) * δ (k + 4) * δ (k + 5)) +
              δ (k + 2) * δ (k + 3) / rellichGammaSq δ μ (k + 1) := by
          dsimp only [β, γ]; linarith [coeff_diag_succ hδ hμ hγ k]
        have hc_eq : -2 * ((δ (k + 2) + δ (k + 3)) * δ (k + 3)) +
              2 * (γ (k + 2) * β (k + 2) * δ (k + 3) * Real.sqrt (δ (k + 4))) =
            2 * (δ (k + 3) * (δ (k + 3) + δ (k + 4))) -
              2 * (β (k + 1) / γ (k + 1) * δ (k + 2) * Real.sqrt (δ (k + 3))) := by
          dsimp only [β, γ]; linarith [coeff_cross_succ hδ hμ hγ k]
        dsimp only [F]
        simp only [Nat.succ_ne_zero, ↓reduceIte, show k + 1 + 1 = k + 2 by omega,
          show k + 1 + 2 = k + 3 by omega, show k + 1 + 3 = k + 4 by omega,
          show k + 2 + 3 = k + 5 by omega]
        change _ = _; rw [show γ (k + 1) ^ 2 = rellichGammaSq δ μ (k + 1) from hγ1,
          show γ (k + 2) ^ 2 = rellichGammaSq δ μ (k + 2) from hγ2,
          show γ (k + 3) ^ 2 = rellichGammaSq δ μ (k + 3) from hγ3]
        linear_combination u (k + 3) * hd_eq + v (k + 2) * hc_eq
  have hF0 : F 0 = 0 := by simp [F, u, v, w, hA0, hA1]
  have hFN : F N = 0 := by
    simp [F, u, v, w, hvan N le_rfl, hvan (N + 1) (by omega), hvan (N + 2) (by omega)]
  have hsum_zero : ∑ n ∈ Finset.range N, (‖weightedDirichletLaplacian δ A (n + 1)‖ ^ 2 -
      rellichWeight2 δ μ (n + 2) * ‖A (n + 2)‖ ^ 2 -
      ‖rellichRemainder2 δ γ β A (n + 1)‖ ^ 2) = 0 := by
    simp_rw [hdiff, Finset.sum_range_sub F N, hFN, hF0, sub_zero]
  rw [tsum_eq_sum (s := Finset.range N) fun n hn ↦ by
        rw [Finset.mem_range, not_lt] at hn
        rw [weightedDirichletLaplacian_eq_zero_of_gt δ (fun _ hk ↦ finsupp_eq_zero_of_sup_lt A hk)
          (by omega : n + 1 > A.support.sup id + 1)]; simp,
      tsum_eq_sum (s := Finset.range N) fun n hn ↦ by
        rw [Finset.mem_range, not_lt] at hn; simp [hvan (n + 2) (by omega)],
      tsum_eq_sum (s := Finset.range N) fun n hn ↦ by
        rw [Finset.mem_range, not_lt] at hn
        simp [rellichRemainder2_def, hvan (n + 1) (by omega), hvan (n + 2) (by omega),
          hvan (n + 3) (by omega)]]
  simp_rw [Finset.sum_sub_distrib] at hsum_zero; linarith

/-- **Weighted second-order Rellich inequality** on `ℕ →₀ ℂ` with `A 0 = 0` and `A 1 = 0`. -/
theorem tsum_rellichWeight2_le {δ μ : ℕ → ℝ} (hδ : ∀ n ≥ 1, 0 < δ n)
    (hμ0 : μ 0 = 0) (hμ : ∀ n ≥ 1, 0 < μ n) (hγ : ∀ n ≥ 1, 0 < rellichGammaSq δ μ n)
    {A : ℕ →₀ ℂ} (hA0 : A 0 = 0) (hA1 : A 1 = 0) :
    ∑' n : ℕ, rellichWeight2 δ μ (n + 2) * ‖A (n + 2)‖ ^ 2 ≤
      ∑' n : ℕ, ‖weightedDirichletLaplacian δ A (n + 1)‖ ^ 2 := by
  rw [tsum_weighted_rellich2_factorization hδ hμ0 hμ hγ hA0 hA1]
  exact le_add_of_nonneg_right (tsum_nonneg fun _ ↦ sq_nonneg _)

/-- **Strict weighted second-order Rellich inequality** on `ℕ →₀ ℂ` when `A ≠ 0`, `A 0 = 0`,
and `A 1 = 0`. -/
theorem tsum_rellichWeight2_lt {δ μ : ℕ → ℝ} (hδ : ∀ n ≥ 1, 0 < δ n)
    (hμ0 : μ 0 = 0) (hμ : ∀ n ≥ 1, 0 < μ n) (hγ : ∀ n ≥ 1, 0 < rellichGammaSq δ μ n)
    {A : ℕ →₀ ℂ} (hA0 : A 0 = 0) (hA1 : A 1 = 0) (hAne : A ≠ 0) :
    ∑' n : ℕ, rellichWeight2 δ μ (n + 2) * ‖A (n + 2)‖ ^ 2 <
      ∑' n : ℕ, ‖weightedDirichletLaplacian δ A (n + 1)‖ ^ 2 := by
  rw [tsum_weighted_rellich2_factorization hδ hμ0 hμ hγ hA0 hA1]; refine lt_add_of_pos_right _ ?_
  by_contra hle
  have hs : Summable fun n : ℕ ↦ ‖rellichRemainder2 δ (fun k ↦ Real.sqrt (rellichGammaSq δ μ k))
      (rellichBeta δ μ (fun k ↦ Real.sqrt (rellichGammaSq δ μ k))) A (n + 1)‖ ^ 2 :=
    summable_of_gt_zero (N := A.support.sup id + 1) fun n hn ↦ by
      simp [rellichRemainder2_def, finsupp_eq_zero_of_sup_lt A (by omega : _ < n + 1),
        finsupp_eq_zero_of_sup_lt A (by omega : _ < n + 2),
        finsupp_eq_zero_of_sup_lt A (by omega : _ < n + 3)]
  have hterm : ∀ n : ℕ, rellichRemainder2 δ (fun k ↦ Real.sqrt (rellichGammaSq δ μ k))
      (rellichBeta δ μ (fun k ↦ Real.sqrt (rellichGammaSq δ μ k))) A (n + 1) = 0 := fun n ↦ by
    have hsq : ‖rellichRemainder2 δ (fun k ↦ Real.sqrt (rellichGammaSq δ μ k))
        (rellichBeta δ μ (fun k ↦ Real.sqrt (rellichGammaSq δ μ k))) A (n + 1)‖ ^ 2 = 0 :=
      le_antisymm ((hs.le_tsum n fun _ _ ↦ sq_nonneg _).trans (not_lt.mp hle)) (sq_nonneg _)
    rwa [sq_eq_zero_iff, norm_eq_zero] at hsq
  let M : ℕ := A.support.sup id
  have hdown : ∀ k : ℕ, ∀ n ≥ M + 1 - k, A n = 0 := fun k ↦ by
    induction k with
    | zero => exact fun n hn ↦ finsupp_eq_zero_of_sup_lt A (by omega)
    | succ k ih =>
        intro n hn; by_cases hn0 : n = 0
        · rw [hn0, hA0]
        · have hR := hterm (n - 1)
          rw [Nat.sub_add_cancel (by omega : 1 ≤ n), rellichRemainder2_def,
            ih (n + 1) (by omega), ih (n + 2) (by omega), mul_zero, mul_zero, sub_zero,
            add_zero, mul_eq_zero] at hR
          exact hR.resolve_left (Complex.ofReal_ne_zero.mpr (mul_ne_zero
            (Real.sqrt_pos.mpr (hγ n (by omega))).ne'
            (Real.sqrt_pos.mpr (mul_pos (hδ (n + 1) (by omega)) (hδ (n + 2) (by omega)))).ne'))
  apply hAne; ext n; exact hdown (M + 1) n (by omega)

/-! ### Section 3: Unconditional KPP (α = 1) and GKS (α = 2) Inequalities -/

private lemma ring_choose_succ (r : ℝ) (k : ℕ) :
    Ring.choose r (k + 1) = Ring.choose r k * (r - k) / (k + 1) := by
  rw [Ring.choose_eq_smul, Ring.choose_eq_smul, descPochhammer_succ_right,
    Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast,
    pow_zero, pow_one, smul_eq_mul, smul_eq_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one]
  field_simp [Nat.cast_add_one_ne_zero k, (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]; ring

private lemma ring_choose_even_step (r : ℝ) (k : ℕ) : Ring.choose r (k + 2) =
    Ring.choose r k * ((r - k) * (r - (k + 1))) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
  rw [ring_choose_succ, ring_choose_succ]; push_cast
  field_simp [show (k : ℝ) + 1 ≠ 0 by positivity, show (k : ℝ) + 2 ≠ 0 by positivity]; ring

private lemma hasSum_one_add_rpow (a x : ℝ) (hx : |x| < 1) :
    HasSum (fun k : ℕ ↦ Ring.choose a k * x ^ k) ((1 + x) ^ a) := by
  have hx_eb : x ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hx
  have hps := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := a)).hasSum hx_eb
  simp only [zero_add, binomialSeries_apply, smul_eq_mul] at hps
  exact hps.congr_fun fun k ↦ by rw [List.ofFn_const, List.prod_replicate]

private lemma sum_even_rpow_sub_two (a x : ℝ) (hx : |x| < 1) :
    HasSum (fun k : ℕ ↦ Ring.choose a (k + 1) * (x ^ (k + 1) + (-x) ^ (k + 1)))
      ((1 + x) ^ a + (1 + -x) ^ a - 2) := by
  have hadd := (hasSum_one_add_rpow a x hx).add (hasSum_one_add_rpow a (-x) (by rwa [abs_neg]))
  have h0 : Ring.choose a 0 * x ^ 0 + Ring.choose a 0 * (-x) ^ 0 = 2 := by simp; norm_num
  have hs := (hasSum_nat_add_iff' 1).mpr hadd
  simp only [Finset.sum_range_one, h0] at hs
  exact hs.congr_fun fun k ↦ by ring

private lemma ring_choose_one_half_even_neg : ∀ m : ℕ, 1 ≤ m → Ring.choose (1 / 2 : ℝ) (2 * m) < 0
  | 0, h => absurd h (by omega)
  | 1, _ => by simp only [Nat.mul_one]; rw [ring_choose_succ, ring_choose_succ]; norm_num
  | m + 2, _ => by
      have ih := ring_choose_one_half_even_neg (m + 1) (by omega)
      rw [show 2 * (m + 2) = 2 * (m + 1) + 2 by omega, ring_choose_even_step]
      have h1 : (1 / 2 : ℝ) - (2 * (m + 1) : ℕ) < 0 := by push_cast; linarith
      have h2 : (1 / 2 : ℝ) - ((2 * (m + 1) : ℕ) + 1) < 0 := by push_cast; linarith
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ih (mul_pos_of_neg_of_neg h1 h2))
        (by positivity)

private lemma ring_choose_three_half_even_pos :
    ∀ m : ℕ, 2 ≤ m → 0 < Ring.choose (3 / 2 : ℝ) (2 * m)
  | 0, h => absurd h (by omega)
  | 1, h => absurd h (by omega)
  | 2, _ => by
      rw [show 2 * 2 = 4 by rfl, ring_choose_succ, ring_choose_succ, ring_choose_succ,
        ring_choose_succ]; norm_num
  | m + 3, _ => by
      have ih := ring_choose_three_half_even_pos (m + 2) (by omega)
      rw [show 2 * (m + 3) = 2 * (m + 2) + 2 by omega, ring_choose_even_step]
      have h1 : (3 / 2 : ℝ) - (2 * (m + 2) : ℕ) < 0 := by push_cast; linarith
      have h2 : (3 / 2 : ℝ) - ((2 * (m + 2) : ℕ) + 1) < 0 := by push_cast; linarith
      exact div_pos (mul_pos ih (mul_pos_of_neg_of_neg h1 h2)) (by positivity)

private lemma tsum_const_mul_div_le {A : ℕ →₀ ℂ} {w : ℕ → ℝ} {C : ℝ} {α k : ℕ}
    (hvan : ∀ n ≥ A.support.sup id + 1, A n = 0) (hpt : ∀ n : ℕ, C / ((n : ℝ) + α) ^ k ≤ w n) :
    C * ∑' n : ℕ, ‖A (n + α)‖ ^ 2 / ((n : ℝ) + α) ^ k ≤ ∑' n : ℕ, w n * ‖A (n + α)‖ ^ 2 := by
  rw [← tsum_mul_left]
  refine (summable_of_gt_zero (N := A.support.sup id + 1) fun n hn ↦ by
      simp [hvan (n + α) (by omega)]).tsum_le_tsum (fun n ↦ ?_)
    (summable_of_gt_zero (N := A.support.sup id + 1) fun n hn ↦ by
      simp [hvan (n + α) (by omega)])
  rw [show C * (‖A (n + α)‖ ^ 2 / ((n : ℝ) + α) ^ k) =
    (C / ((n : ℝ) + α) ^ k) * ‖A (n + α)‖ ^ 2 by ring]
  exact mul_le_mul_of_nonneg_right (hpt n) (sq_nonneg _)

private lemma tsum_const_mul_div_lt {A : ℕ →₀ ℂ} {w : ℕ → ℝ} {C : ℝ} {α k : ℕ}
    (hvan : ∀ n ≥ A.support.sup id + 1, A n = 0)
    (hpt : ∀ n : ℕ, C / ((n : ℝ) + α) ^ k < w n) (hex : ∃ m : ℕ, A (m + α) ≠ 0) :
    C * ∑' n : ℕ, ‖A (n + α)‖ ^ 2 / ((n : ℝ) + α) ^ k < ∑' n : ℕ, w n * ‖A (n + α)‖ ^ 2 := by
  obtain ⟨m, hm⟩ := hex; rw [← tsum_mul_left]
  refine (summable_of_gt_zero (N := A.support.sup id + 1) fun n hn ↦ by
      simp [hvan (n + α) (by omega)]).tsum_lt_tsum (fun n ↦ ?_) (i := m) ?_
    (summable_of_gt_zero (N := A.support.sup id + 1) fun n hn ↦ by
      simp [hvan (n + α) (by omega)])
  · rw [show C * (‖A (n + α)‖ ^ 2 / ((n : ℝ) + α) ^ k) =
      (C / ((n : ℝ) + α) ^ k) * ‖A (n + α)‖ ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right (hpt n).le (sq_nonneg _)
  · rw [show C * (‖A (m + α)‖ ^ 2 / ((m : ℝ) + α) ^ k) =
      (C / ((m : ℝ) + α) ^ k) * ‖A (m + α)‖ ^ 2 by ring]
    exact mul_lt_mul_of_pos_right (hpt m) (sq_pos_of_pos (norm_pos_iff.mpr hm))

/-- The Keller–Pinchover–Pogorzelski critical discrete Hardy weight
`w_n = 2 - √(1 - 1 / n) - √(1 + 1 / n)`. -/
noncomputable def kppWeight (n : ℕ) : ℝ :=
  2 - Real.sqrt (1 - 1 / (n : ℝ)) - Real.sqrt (1 + 1 / (n : ℝ))

/-- Definitional characterization of `PaperLib.SequenceSpace.kppWeight`. -/
theorem kppWeight_def (n : ℕ) :
    kppWeight n = 2 - Real.sqrt (1 - 1 / (n : ℝ)) - Real.sqrt (1 + 1 / (n : ℝ)) := by rfl

/-- Identification of `kppWeight n` with `hardyWeight (fun _ ↦ 1) (fun k ↦ Real.sqrt k) n` for
`1 ≤ n`. -/
theorem kppWeight_eq_hardyWeight {n : ℕ} (hn : 1 ≤ n) :
    kppWeight n = hardyWeight (fun _ ↦ 1) (fun k ↦ Real.sqrt k) n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [kppWeight_def, hardyWeight_def]; simp only [one_add_one_eq_two, one_mul]
  rw [← Real.sqrt_div (Nat.cast_nonneg _), ← Real.sqrt_div hn1, Nat.cast_sub hn, Nat.cast_one,
    Nat.cast_add, Nat.cast_one, sub_div, add_div, div_self hn_pos.ne']

/-- Pointwise strict improvement `1 / (4 * n^2) < kppWeight n` for every `1 ≤ n`. -/
theorem kppWeight_gt {n : ℕ} (hn : 1 ≤ n) : 1 / (4 * (n : ℝ) ^ 2) < kppWeight n := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [kppWeight_def]; norm_num
    linarith [(Real.sqrt_lt' (by norm_num : (0 : ℝ) < 7 / 4)).mpr (by norm_num : (2 : ℝ) < _)]
  · have hn_ge2 : 2 ≤ n := hn2; let x : ℝ := 1 / (n : ℝ)
    have hx_lt1 : |x| < 1 := by
      rw [abs_of_pos (by dsimp only [x]; positivity)]; dsimp only [x]
      rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : 1 < n)
    have hs := (sum_even_rpow_sub_two (1 / 2) x hx_lt1).neg
    let g : ℕ → ℝ := fun k ↦ -(Ring.choose (1 / 2 : ℝ) (k + 1) * (x ^ (k + 1) + (-x) ^ (k + 1)))
    have hg_nonneg : ∀ k : ℕ, 0 ≤ g k := fun k ↦ by
      rcases Nat.even_or_odd (k + 1) with ⟨m, hm_eq⟩ | ⟨m, hm_eq⟩
      · have hxp : x ^ (2 * m) + (-x) ^ (2 * m) = 2 * x ^ (2 * m) := by
          rw [neg_pow, Even.neg_one_pow ⟨m, two_mul m⟩, one_mul]; ring
        dsimp only [g]; rw [show k + 1 = 2 * m by omega, hxp]
        exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
          (ring_choose_one_half_even_neg m (by omega)).le (by positivity))
      · have hzero : x ^ (2 * m + 1) + (-x) ^ (2 * m + 1) = 0 := by
          rw [neg_pow, Odd.neg_one_pow ⟨m, rfl⟩]; ring
        dsimp only [g]; rw [hm_eq, hzero, mul_zero, neg_zero]
    have htsum_eq : kppWeight n = ∑' k : ℕ, g k := by
      rw [kppWeight_def, Real.sqrt_eq_rpow, show 1 - 1 / (n : ℝ) = 1 + -x by dsimp only [x]; ring,
        Real.sqrt_eq_rpow]; change 2 - (1 + -x) ^ (1 / 2 : ℝ) - (1 + x) ^ (1 / 2 : ℝ) = _
      rw [show 2 - (1 + -x) ^ (1 / 2 : ℝ) - (1 + x) ^ (1 / 2 : ℝ) =
        -((1 + x) ^ (1 / 2 : ℝ) + (1 + -x) ^ (1 / 2 : ℝ) - 2) by ring, ← hs.tsum_eq]
    have hg1 : g 1 = 1 / (4 * (n : ℝ) ^ 2) := by
      dsimp only [g, x]; rw [show (1 + 1 : ℕ) = 2 by rfl, ring_choose_succ, ring_choose_succ,
        Ring.choose_zero_right]; ring
    have hg3_pos : 0 < g 3 := by
      rw [show g 3 = (5 / 64 : ℝ) * (1 / (n : ℝ)) ^ 4 by
        dsimp only [g, x]; rw [show (3 + 1 : ℕ) = 4 by rfl, ring_choose_succ, ring_choose_succ,
          ring_choose_succ, ring_choose_succ, Ring.choose_zero_right]; norm_num; ring]; positivity
    have hsum4 := hs.summable.sum_le_tsum (Finset.range 4) fun k _ ↦ hg_nonneg k
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      show g 0 = 0 by dsimp only [g]; ring, hg1, show g 2 = 0 by dsimp only [g]; ring] at hsum4
    linarith [htsum_eq, hsum4, hg3_pos]

private lemma kpp_div_lt (n : ℕ) : (1 / 4 : ℝ) / ((n : ℝ) + (1 : ℕ)) ^ 2 < kppWeight (n + 1) := by
  have hgt := kppWeight_gt (n := n + 1) (by omega); push_cast at hgt
  rw [show (1 / 4 : ℝ) / ((n : ℝ) + (1 : ℕ)) ^ 2 = 1 / (4 * ((n : ℝ) + 1) ^ 2) by
    push_cast; field_simp]; exact hgt

/-- **Unconditional Keller–Pinchover–Pogorzelski improved discrete Hardy inequality** (`α = 1`) on
`ℕ →₀ ℂ` with `A 0 = 0`. -/
theorem improved_discrete_hardy_kpp {A : ℕ →₀ ℂ} (hA0 : A 0 = 0) :
    (1 / 4 : ℝ) * ∑' n : ℕ, ‖A (n + 1)‖ ^ 2 / ((n : ℝ) + 1) ^ 2 ≤
        ∑' n : ℕ, kppWeight (n + 1) * ‖A (n + 1)‖ ^ 2 ∧
      ∑' n : ℕ, kppWeight (n + 1) * ‖A (n + 1)‖ ^ 2 ≤ ∑' n : ℕ, ‖A (n + 1) - A n‖ ^ 2 := by
  have h2 := tsum_hardyWeight_le_of_finsupp (w := fun _ ↦ 1) (μ := fun k ↦ Real.sqrt k)
    (fun _ _ ↦ zero_le_one) (by simp) (fun n hn ↦ Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)) hA0
  simp only [one_mul, fun n ↦ (kppWeight_eq_hardyWeight (n := n + 1) (by omega)).symm] at h2
  refine ⟨?_, h2⟩; simpa using tsum_const_mul_div_le (k := 2) (α := 1)
    (fun _ hn ↦ finsupp_eq_zero_of_sup_lt A hn) fun n ↦ (kpp_div_lt n).le

/-- **Strict Keller–Pinchover–Pogorzelski improved discrete Hardy inequality** (`α = 1`) on
`ℕ →₀ ℂ` when `A ≠ 0` and `A 0 = 0`. -/
theorem improved_discrete_hardy_kpp_lt {A : ℕ →₀ ℂ} (hA0 : A 0 = 0) (hAne : A ≠ 0) :
    (1 / 4 : ℝ) * ∑' n : ℕ, ‖A (n + 1)‖ ^ 2 / ((n : ℝ) + 1) ^ 2 <
        ∑' n : ℕ, kppWeight (n + 1) * ‖A (n + 1)‖ ^ 2 ∧
      ∑' n : ℕ, kppWeight (n + 1) * ‖A (n + 1)‖ ^ 2 < ∑' n : ℕ, ‖A (n + 1) - A n‖ ^ 2 := by
  have hex : ∃ n : ℕ, A (n + 1) ≠ 0 := by
    by_contra hnone; push Not at hnone
    apply hAne; ext k; cases k with | zero => exact hA0 | succ m => exact hnone m
  have h2 := tsum_hardyWeight_lt_of_finsupp (w := fun _ ↦ 1) (μ := fun k ↦ Real.sqrt k)
    (fun _ _ ↦ zero_le_one) (fun _ _ ↦ zero_lt_one) (by simp)
    (fun n hn ↦ Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)) hA0 hAne
  simp only [one_mul, fun n ↦ (kppWeight_eq_hardyWeight (n := n + 1) (by omega)).symm] at h2
  refine ⟨?_, h2⟩; simpa using tsum_const_mul_div_lt (k := 2) (α := 1)
    (fun _ hn ↦ finsupp_eq_zero_of_sup_lt A hn) kpp_div_lt hex

/-- Criticality of `kppWeight` with respect to the unweighted discrete Dirichlet form. -/
theorem isCriticalHardyWeight_kppWeight : IsCriticalHardyWeight (fun _ ↦ 1) kppWeight := by
  have hcrit : IsCriticalHardyWeight (fun _ ↦ 1)
      (hardyWeight (fun _ ↦ 1) (fun k ↦ Real.sqrt k)) := by
    refine isCriticalHardyWeight_of_le_mul_nat 1 (fun _ _ ↦ zero_lt_one) (by simp)
      (fun n hn ↦ Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)) fun n _ ↦ ?_
    have hmul := mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.le_succ n))) (Real.sqrt_nonneg ((n + 1 : ℕ) : ℝ))
    have hle' : Real.sqrt (n : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 1 :=
      calc Real.sqrt (n : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) :=
            hmul.trans_eq (Real.mul_self_sqrt (Nat.cast_nonneg (n + 1)))
        _ = (n : ℝ) + 1 := by push_cast; rfl
    linarith
  rw [isCriticalHardyWeight_iff] at hcrit ⊢; intro V' hV'ge hV'ineq n hn
  exact (hcrit V' (fun k hk ↦ (kppWeight_eq_hardyWeight hk).symm ▸ hV'ge k hk) hV'ineq n hn).trans
    (kppWeight_eq_hardyWeight hn).symm

/-- The Gerhat–Krejčiřík–Štampach second-order induced discrete Rellich weight
`ρ_n^{(2)} = 6 - 4 (1 - 1/n)^{3/2} - 4 (1 + 1/n)^{3/2} + (1 - 2/n)^{3/2} + (1 + 2/n)^{3/2}`. -/
noncomputable def gksRellichWeight2 (n : ℕ) : ℝ :=
  6 - 4 * (1 - 1 / (n : ℝ)) ^ (3 / 2 : ℝ) - 4 * (1 + 1 / (n : ℝ)) ^ (3 / 2 : ℝ) +
    (1 - 2 / (n : ℝ)) ^ (3 / 2 : ℝ) + (1 + 2 / (n : ℝ)) ^ (3 / 2 : ℝ)

/-- Definitional characterization of `PaperLib.SequenceSpace.gksRellichWeight2`. -/
theorem gksRellichWeight2_def (n : ℕ) : gksRellichWeight2 n =
    6 - 4 * (1 - 1 / (n : ℝ)) ^ (3 / 2 : ℝ) - 4 * (1 + 1 / (n : ℝ)) ^ (3 / 2 : ℝ) +
      (1 - 2 / (n : ℝ)) ^ (3 / 2 : ℝ) + (1 + 2 / (n : ℝ)) ^ (3 / 2 : ℝ) := by rfl

/-- Identification of `gksRellichWeight2 n` with `rellichWeight2 (fun _ ↦ 1) (k ↦ k^{3/2}) n`
for every `2 ≤ n`. -/
theorem gksRellichWeight2_eq_rellichWeight2 {n : ℕ} (hn : 2 ≤ n) :
    gksRellichWeight2 n = rellichWeight2 (fun _ ↦ 1) (fun k ↦ (k : ℝ) ^ (3 / 2 : ℝ)) n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hdiv : ∀ k : ℕ, ((k : ℝ) ^ (3 / 2 : ℝ)) / (n : ℝ) ^ (3 / 2 : ℝ) =
      ((k : ℝ) / (n : ℝ)) ^ (3 / 2 : ℝ) := fun k ↦
    (Real.div_rpow (Nat.cast_nonneg k) hn_pos.le (3 / 2 : ℝ)).symm
  rw [gksRellichWeight2_def, rellichWeight2_def]; simp only [one_add_one_eq_two, one_pow, mul_one,
    hdiv]; rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub hn, Nat.cast_add, Nat.cast_add,
    Nat.cast_one, Nat.cast_ofNat,
    show ((n : ℝ) - 1) / (n : ℝ) = 1 - 1 / (n : ℝ) by field_simp [hn_pos.ne'],
    show ((n : ℝ) + 1) / (n : ℝ) = 1 + 1 / (n : ℝ) by field_simp [hn_pos.ne'],
    show ((n : ℝ) - 2) / (n : ℝ) = 1 - 2 / (n : ℝ) by field_simp [hn_pos.ne'],
    show ((n : ℝ) + 2) / (n : ℝ) = 1 + 2 / (n : ℝ) by field_simp [hn_pos.ne']]; ring

private lemma rpow_three_half_sq (c : ℝ) (hc : 0 ≤ c) : (c ^ (3 / 2 : ℝ)) ^ 2 = c ^ 3 := by
  rw [← Real.rpow_natCast (c ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hc,
    show (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private lemma rpow_three_half_lt_quad_add {x : ℝ} (hx : 0 < x) :
    (1 + x) ^ (3 / 2 : ℝ) < 1 + 3 / 2 * x + 1 / 2 * x ^ 2 := by
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  rw [rpow_three_half_sq (1 + x) (by positivity)]
  nlinarith [show (1 + 3 / 2 * x + 1 / 2 * x ^ 2) ^ 2 - (1 + x) ^ 3 = 1 / 4 * x ^ 2 * (1 + x) ^ 2
    by ring, show 0 < 1 / 4 * x ^ 2 * (1 + x) ^ 2 by positivity]

private lemma rpow_three_half_lt_quad_sub {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    (1 - y) ^ (3 / 2 : ℝ) < 1 - 3 / 2 * y + 1 / 2 * y ^ 2 := by
  have hpos : 0 < 1 - 3 / 2 * y + 1 / 2 * y ^ 2 := by
    nlinarith [show 1 - 3 / 2 * y + 1 / 2 * y ^ 2 = (1 - y) * (1 - y / 2) by ring]
  refine lt_of_pow_lt_pow_left₀ 2 hpos.le ?_; rw [rpow_three_half_sq (1 - y) (by linarith)]
  have h1y : 0 < 1 - y := by linarith
  nlinarith [show (1 - 3 / 2 * y + 1 / 2 * y ^ 2) ^ 2 - (1 - y) ^ 3 = 1 / 4 * y ^ 2 * (1 - y) ^ 2
    by ring, show 0 < 1 / 4 * y ^ 2 * (1 - y) ^ 2 by positivity]

private lemma quad_lt_rpow_three_half {t : ℝ} (ht_lo : -5 / 8 ≤ t) (ht_hi : t ≤ 2 / 3)
    (ht0 : t ≠ 0) : 1 + 3 / 2 * t + 1 / 4 * t ^ 2 < (1 + t) ^ (3 / 2 : ℝ) := by
  have h1t : 0 ≤ 1 + t := by linarith
  refine lt_of_pow_lt_pow_left₀ 2 (Real.rpow_nonneg h1t _) ?_; rw [rpow_three_half_sq (1 + t) h1t]
  have ht2 : t ^ 2 ≤ 4 / 9 := by nlinarith
  have hmid : 0 < 1 + t - 1 / 4 * t ^ 2 := by linarith
  nlinarith [show (1 + t) ^ 3 - (1 + 3 / 2 * t + 1 / 4 * t ^ 2) ^ 2 =
      1 / 4 * t ^ 2 * (1 + t - 1 / 4 * t ^ 2) by ring,
    mul_pos (mul_pos (by norm_num : (0 : ℝ) < 1 / 4) (sq_pos_of_ne_zero ht0)) hmid]

private lemma rpow_three_half_eq_mul_sqrt {c : ℝ} (hc : 0 ≤ c) :
    c ^ (3 / 2 : ℝ) = c * Real.sqrt c := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' hc (by norm_num),
    Real.rpow_one, Real.sqrt_eq_rpow]

private lemma gks_sum_upper_gt_four (m : ℕ) (hm : 2 ≤ m) :
    4 < (1 + 1 / ((m : ℝ) + 1)) ^ (3 / 2 : ℝ) + (1 - 1 / (m : ℝ)) ^ (3 / 2 : ℝ) +
      (1 - (2 * (m : ℝ) + 1) / ((m : ℝ) * ((m : ℝ) + 2))) ^ (3 / 2 : ℝ) +
      (1 + 2 / ((m : ℝ) + 1)) ^ (3 / 2 : ℝ) := by
  have hm_ge2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < m := by linarith
  let t1 : ℝ := 1 / ((m : ℝ) + 1); let t2 : ℝ := -(1 / (m : ℝ))
  let t3 : ℝ := -((2 * (m : ℝ) + 1) / ((m : ℝ) * ((m : ℝ) + 2))); let t4 : ℝ := 2 / ((m : ℝ) + 1)
  have h1 := quad_lt_rpow_three_half (t := t1)
    (by dsimp only [t1]; linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity])
    (by dsimp only [t1]; rw [div_le_iff₀ (by positivity)]; linarith)
    (by dsimp only [t1]; positivity)
  have h2 := quad_lt_rpow_three_half (t := t2)
    (by dsimp only [t2]; rw [show (-5 / 8 : ℝ) = -(5 / 8) by ring, neg_le_neg_iff,
      div_le_iff₀ hm_pos]; linarith)
    (by dsimp only [t2]; linarith [show (0 : ℝ) < 1 / (m : ℝ) by positivity])
    (by dsimp only [t2]; exact neg_ne_zero.mpr (by positivity))
  have h3 := quad_lt_rpow_three_half (t := t3)
    (by dsimp only [t3]; rw [show (-5 / 8 : ℝ) = -(5 / 8) by ring, neg_le_neg_iff,
      div_le_iff₀ (by positivity)]; nlinarith)
    (by dsimp only [t3]; linarith [show (0 : ℝ) < (2 * (m : ℝ) + 1) /
      ((m : ℝ) * ((m : ℝ) + 2)) by positivity])
    (by dsimp only [t3]; exact neg_ne_zero.mpr (by positivity))
  have h4 := quad_lt_rpow_three_half (t := t4)
    (by dsimp only [t4]; linarith [show (0 : ℝ) < 2 / ((m : ℝ) + 1) by positivity])
    (by dsimp only [t4]; rw [div_le_iff₀ (by positivity)]; linarith)
    (by dsimp only [t4]; positivity)
  have hsum_t : t1 + t2 + t3 + t4 = -(3 / ((m : ℝ) * ((m : ℝ) + 1) * ((m : ℝ) + 2))) := by
    dsimp only [t1, t2, t3, t4]; field_simp [hm_pos.ne']; ring
  have ht2_gt : 1 / ((m : ℝ) + 1) ^ 2 < t2 ^ 2 := by
    dsimp only [t2]; rw [neg_sq, one_div_pow]; exact one_div_lt_one_div_of_lt (by positivity)
      (by nlinarith)
  have ht3_gt : 1 / ((m : ℝ) + 1) ^ 2 < t3 ^ 2 := by
    dsimp only [t3]; rw [neg_sq, div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show ((m : ℝ) * ((m : ℝ) + 2)) ^ 2 < (2 * (m : ℝ) + 1) ^ 2 * ((m : ℝ) + 1) ^ 2 by
      nlinarith [hm_ge2]]
  have h14 : t1 ^ 2 + t4 ^ 2 = 5 / ((m : ℝ) + 1) ^ 2 := by dsimp only [t1, t4]; field_simp; ring
  have hsq_sum : 7 / ((m : ℝ) + 1) ^ 2 < t1 ^ 2 + t2 ^ 2 + t3 ^ 2 + t4 ^ 2 := by
    rw [show (7 : ℝ) / ((m : ℝ) + 1) ^ 2 =
      5 / ((m : ℝ) + 1) ^ 2 + 1 / ((m : ℝ) + 1) ^ 2 + 1 / ((m : ℝ) + 1) ^ 2 by ring]; linarith
  have hpos_r : 0 < 7 / (4 * ((m : ℝ) + 1) ^ 2) -
      9 / (2 * (m : ℝ) * ((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
    rw [show 7 / (4 * ((m : ℝ) + 1) ^ 2) - 9 / (2 * (m : ℝ) * ((m : ℝ) + 1) * ((m : ℝ) + 2)) =
        (((m : ℝ) - 2) * (7 * (m : ℝ) + 10) + 2) /
          (4 * (m : ℝ) * ((m : ℝ) + 1) ^ 2 * ((m : ℝ) + 2)) by field_simp [hm_pos.ne']; ring]
    exact div_pos (by nlinarith [hm_ge2]) (by positivity)
  have hquad : 4 < (1 + 3 / 2 * t1 + 1 / 4 * t1 ^ 2) + (1 + 3 / 2 * t2 + 1 / 4 * t2 ^ 2) +
      (1 + 3 / 2 * t3 + 1 / 4 * t3 ^ 2) + (1 + 3 / 2 * t4 + 1 / 4 * t4 ^ 2) := by
    have hcalc : (1 + 3 / 2 * t1 + 1 / 4 * t1 ^ 2) + (1 + 3 / 2 * t2 + 1 / 4 * t2 ^ 2) +
          (1 + 3 / 2 * t3 + 1 / 4 * t3 ^ 2) + (1 + 3 / 2 * t4 + 1 / 4 * t4 ^ 2) =
        4 + 3 / 2 * (t1 + t2 + t3 + t4) + 1 / 4 * (t1 ^ 2 + t2 ^ 2 + t3 ^ 2 + t4 ^ 2) := by ring
    have h1a : 3 / 2 * (t1 + t2 + t3 + t4) =
        -(9 / (2 * (m : ℝ) * ((m : ℝ) + 1) * ((m : ℝ) + 2))) := by
      rw [hsum_t]; field_simp [hm_pos.ne']; ring
    have h1b : 1 / 4 * (7 / ((m : ℝ) + 1) ^ 2) = 7 / (4 * ((m : ℝ) + 1) ^ 2) := by field_simp
    linarith [hcalc, h1a, h1b, hsq_sum, hpos_r]
  rw [show 1 + 1 / ((m : ℝ) + 1) = 1 + t1 by rfl, show 1 - 1 / (m : ℝ) = 1 + t2 by rfl,
    show 1 - (2 * (m : ℝ) + 1) / ((m : ℝ) * ((m : ℝ) + 2)) = 1 + t3 by rfl,
    show 1 + 2 / ((m : ℝ) + 1) = 1 + t4 by rfl]
  linarith [h1, h2, h3, h4, hquad]

private lemma gks_gammaSq_base :
    let p : ℕ → ℝ := fun k ↦ (((k : ℝ) + 1) / (k : ℝ)) ^ (3 / 2 : ℝ)
    p 1 * p 2 < rellichGammaSq (fun _ ↦ 1) (fun k ↦ (k : ℝ) ^ (3 / 2 : ℝ)) 1 ∧
      rellichGammaSq (fun _ ↦ 1) (fun k ↦ (k : ℝ) ^ (3 / 2 : ℝ)) 1 < p 1 * p 2 * p 3 := by
  intro p
  have hp12 : p 1 * p 2 = 3 * Real.sqrt 3 := by
    dsimp only [p]; rw [← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num [rpow_three_half_eq_mul_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hsq4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hp123 : p 1 * p 2 * p 3 = 8 := by
    dsimp only [p]; rw [← Real.mul_rpow (by norm_num) (by norm_num),
      ← Real.mul_rpow (by norm_num) (by norm_num),
      show (((1 : ℕ) : ℝ) + 1) / (1 : ℕ) * ((((2 : ℕ) : ℝ) + 1) / (2 : ℕ)) *
        ((((3 : ℕ) : ℝ) + 1) / (3 : ℕ)) = 4 by norm_num,
      rpow_three_half_eq_mul_sqrt (by norm_num), hsq4]; norm_num
  have hgam1 : rellichGammaSq (fun _ ↦ 1) (fun k ↦ (k : ℝ) ^ (3 / 2 : ℝ)) 1 =
      8 * Real.sqrt 2 - 3 * Real.sqrt 3 := by
    rw [rellichGammaSq_one]; norm_num [rpow_three_half_eq_mul_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      rpow_three_half_eq_mul_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hup_aux : 37 < 48 * Real.sqrt 3 := by nlinarith [hsq3, Real.sqrt_nonneg 3]
  rw [hp123, hp12, hgam1]
  exact ⟨by nlinarith [hsq2, hsq3, Real.sqrt_nonneg 2, Real.sqrt_nonneg 3],
    by nlinarith [hsq2, hsq3, Real.sqrt_nonneg 2, Real.sqrt_nonneg 3, hup_aux]⟩

/-- Strict two-sided bounds on the GKS second-order factorization recurrence
`p n * p (n + 1) < rellichGammaSq (fun _ ↦ 1) (fun k ↦ k^{3/2}) n < p n * p (n + 1) * p (n + 2)`
for every `1 ≤ n`, where `p k = ((k + 1) / k)^{3/2}`. -/
theorem gks_rellichGammaSq_bounds {n : ℕ} (hn : 1 ≤ n) :
    let p : ℕ → ℝ := fun k ↦ (((k : ℝ) + 1) / (k : ℝ)) ^ (3 / 2 : ℝ)
    p n * p (n + 1) < rellichGammaSq (fun _ ↦ 1) (fun k ↦ (k : ℝ) ^ (3 / 2 : ℝ)) n ∧
      rellichGammaSq (fun _ ↦ 1) (fun k ↦ (k : ℝ) ^ (3 / 2 : ℝ)) n <
        p n * p (n + 1) * p (n + 2) := by
  intro p; obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩; clear hn
  have hp_pos : ∀ k ≥ 1, 0 < p k := fun k hk ↦ by dsimp only [p]; positivity
  have hp_div : ∀ k ≥ 1, p k = ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) / (k : ℝ) ^ (3 / 2 : ℝ) :=
    fun k _ ↦ by dsimp only [p]; rw [Real.div_rpow (by positivity) (by positivity), Nat.cast_add,
      Nat.cast_one]
  induction m with
  | zero => simpa only [zero_add, show (1 + 2 : ℕ) = 3 by rfl] using gks_gammaSq_base
  | succ k ih =>
      obtain ⟨ih_lo, ih_hi⟩ := ih; let m : ℕ := k + 2
      change p m * p (m + 1) < rellichGammaSq (fun _ ↦ 1) (fun j ↦ (j : ℝ) ^ (3 / 2 : ℝ)) m ∧
        rellichGammaSq (fun _ ↦ 1) (fun j ↦ (j : ℝ) ^ (3 / 2 : ℝ)) m <
          p m * p (m + 1) * p (m + 2)
      have hrec : rellichGammaSq (fun _ ↦ 1) (fun j ↦ (j : ℝ) ^ (3 / 2 : ℝ)) m =
          p m * (4 - p (m + 1) - 1 / p (m - 1) -
            p m / rellichGammaSq (fun _ ↦ 1) (fun j ↦ (j : ℝ) ^ (3 / 2 : ℝ)) (m - 1)) := by
        change rellichGammaSq (fun _ ↦ 1) (fun j ↦ (j : ℝ) ^ (3 / 2 : ℝ)) (k + 2) = _
        rw [rellichGammaSq_add_two]
        simp only [m, show k + 2 + 1 = k + 3 by omega, show k + 2 - 1 = k + 1 by omega]
        rw [hp_div (k + 2) (by omega), hp_div (k + 3) (by omega), hp_div (k + 1) (by omega)]
        field_simp [show ((k + 2 : ℕ) : ℝ) ^ (3 / 2 : ℝ) ≠ 0 by positivity,
          show ((k + 3 : ℕ) : ℝ) ^ (3 / 2 : ℝ) ≠ 0 by positivity]; push_cast; ring
      have hgam_prev_pos : 0 < rellichGammaSq (fun _ ↦ 1) (fun j ↦ (j : ℝ) ^ (3 / 2 : ℝ))
          (m - 1) :=
        lt_trans (mul_pos (hp_pos (k + 1) (by omega)) (hp_pos (k + 2) (by omega))) ih_lo
      have hpm_pos : 0 < p m := hp_pos m (by omega)
      have hpm1_pos : 0 < p (m - 1) := hp_pos (m - 1) (by omega)
      have hp_succ_pos : 0 < p (m + 1) := hp_pos (m + 1) (by omega)
      have hm_ge2 : (2 : ℝ) ≤ m := by simp [m]
      have hm_pos : (0 : ℝ) < m := by linarith
      have hm1_eq : (((m - 1 : ℕ) : ℝ) + 1) = (m : ℝ) := by simp [m]; ring
      have hpx1 : p (m + 1) = (1 + 1 / ((m : ℝ) + 1)) ^ (3 / 2 : ℝ) := by
        dsimp only [p]; congr 1; push_cast; field_simp
      have hpy1 : 1 / p (m - 1) = (1 - 1 / (m : ℝ)) ^ (3 / 2 : ℝ) := by
        dsimp only [p]; rw [one_div, ← Real.inv_rpow (by positivity), inv_div, hm1_eq]
        congr 1; simp only [m, show k + 2 - 1 = k + 1 by omega]; push_cast
        field_simp [show (k : ℝ) + 2 ≠ 0 by positivity]; ring
      have hlo : p m * p (m + 1) <
          rellichGammaSq (fun _ ↦ 1) (fun j ↦ (j : ℝ) ^ (3 / 2 : ℝ)) m := by
        have hdiv_lt : p m / rellichGammaSq (fun _ ↦ 1) (fun j ↦ (j : ℝ) ^ (3 / 2 : ℝ)) (m - 1) <
            1 / p (m - 1) := by
          rw [div_lt_div_iff₀ hgam_prev_pos hpm1_pos, one_mul, mul_comm (p m) _]
          simpa only [m, show k + 2 - 1 = k + 1 by omega, show k + 1 + 1 = k + 2 by omega] using
            ih_lo
        have hx_bd := rpow_three_half_lt_quad_add (x := 1 / ((m : ℝ) + 1)) (by positivity)
        have hy_bd := rpow_three_half_lt_quad_sub (y := 1 / (m : ℝ)) (by positivity)
          (by rw [div_lt_one hm_pos]; exact_mod_cast (by omega : 1 < m))
        have hdiff : (2 : ℝ) - ((1 + 3 / 2 * (1 / ((m : ℝ) + 1)) +
              1 / 2 * (1 / ((m : ℝ) + 1)) ^ 2) +
            (1 - 3 / 2 * (1 / (m : ℝ)) + 1 / 2 * (1 / (m : ℝ)) ^ 2)) =
            ((m : ℝ) ^ 2 + m - 1) / (2 * (m : ℝ) ^ 2 * ((m : ℝ) + 1) ^ 2) := by
          field_simp [hm_pos.ne']; ring
        have hpos_gap : 0 < 2 - p (m + 1) - 1 / p (m - 1) := by
          have : 0 < ((m : ℝ) ^ 2 + m - 1) / (2 * (m : ℝ) ^ 2 * ((m : ℝ) + 1) ^ 2) :=
            div_pos (by nlinarith [hm_ge2]) (by positivity)
          linarith [hx_bd, hy_bd, hpx1, hpy1, hdiff]
        rw [hrec]; nlinarith [hpm_pos, hpos_gap, hdiv_lt]
      have hhi : rellichGammaSq (fun _ ↦ 1) (fun j ↦ (j : ℝ) ^ (3 / 2 : ℝ)) m <
          p m * p (m + 1) * p (m + 2) := by
        have hdiv_gt : 1 / (p (m - 1) * p (m + 1)) <
            p m / rellichGammaSq (fun _ ↦ 1) (fun j ↦ (j : ℝ) ^ (3 / 2 : ℝ)) (m - 1) := by
          rw [div_lt_div_iff₀ (mul_pos hpm1_pos hp_succ_pos) hgam_prev_pos, one_mul]
          have hmul : rellichGammaSq (fun _ ↦ 1) (fun j ↦ (j : ℝ) ^ (3 / 2 : ℝ)) (m - 1) <
              p (m - 1) * p m * p (m + 1) := by
            simpa only [m, show k + 2 - 1 = k + 1 by omega, show k + 1 + 1 = k + 2 by omega,
              show k + 1 + 2 = k + 3 by omega] using ih_hi
          nlinarith [mul_pos hpm1_pos (mul_pos hpm_pos hp_succ_pos)]
        have ht3_eq : 1 / (p (m - 1) * p (m + 1)) =
            (1 - (2 * (m : ℝ) + 1) / ((m : ℝ) * ((m : ℝ) + 2))) ^ (3 / 2 : ℝ) := by
          dsimp only [p]; rw [← Real.mul_rpow (by positivity) (by positivity), one_div,
            ← Real.inv_rpow (by positivity)]
          congr 1; simp only [m, show k + 2 - 1 = k + 1 by omega]; push_cast
          field_simp [show (k : ℝ) + 1 ≠ 0 by positivity, show (k : ℝ) + 2 ≠ 0 by positivity,
            show (k : ℝ) + 3 ≠ 0 by positivity, show (k : ℝ) + 4 ≠ 0 by positivity]; ring
        have ht4_eq : p (m + 1) * p (m + 2) = (1 + 2 / ((m : ℝ) + 1)) ^ (3 / 2 : ℝ) := by
          dsimp only [p]; rw [← Real.mul_rpow (by positivity) (by positivity)]
          congr 1; push_cast; field_simp; ring
        have hsum4 : 4 < p (m + 1) + 1 / p (m - 1) + 1 / (p (m - 1) * p (m + 1)) +
            p (m + 1) * p (m + 2) := by
          rw [ht3_eq, ht4_eq, hpx1, hpy1]; exact gks_sum_upper_gt_four m (by omega)
        rw [hrec]; nlinarith [hpm_pos, hdiv_gt, hsum4]
      exact ⟨hlo, hhi⟩

/-- Positivity of the GKS second-order factorization sequence `rellichGammaSq` for all `1 ≤ n`. -/
theorem gks_rellichGammaSq_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < rellichGammaSq (fun _ ↦ 1) (fun k ↦ (k : ℝ) ^ (3 / 2 : ℝ)) n :=
  lt_trans (mul_pos (by positivity) (by positivity)) (gks_rellichGammaSq_bounds hn).1

private lemma gksRellichWeight2_two :
    gksRellichWeight2 2 = 6 + Real.sqrt 2 - 3 * Real.sqrt 6 := by
  rw [gksRellichWeight2_def]
  have hs1 : (1 - 1 / (2 : ℝ)) ^ (3 / 2 : ℝ) = Real.sqrt 2 / 4 :=
    (sq_eq_sq₀ (by positivity) (by positivity)).mp (by
      rw [rpow_three_half_sq _ (by norm_num), div_pow, Real.sq_sqrt (by norm_num)]; norm_num)
  have hs2 : (1 + 1 / (2 : ℝ)) ^ (3 / 2 : ℝ) = 3 * Real.sqrt 6 / 4 :=
    (sq_eq_sq₀ (by positivity) (by positivity)).mp (by
      rw [rpow_three_half_sq _ (by norm_num), div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num)
  have hs3 : (1 - 2 / (2 : ℝ)) ^ (3 / 2 : ℝ) = 0 := by norm_num
  have hs4 : (1 + 2 / (2 : ℝ)) ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 := by
    rw [show 1 + 2 / (2 : ℝ) = 2 by norm_num, rpow_three_half_eq_mul_sqrt (by norm_num)]
  push_cast; rw [hs1, hs2, hs3, hs4]; ring

/-- Pointwise strict improvement `9 / (16 * n^4) < gksRellichWeight2 n` for every `2 ≤ n`. -/
theorem gksRellichWeight2_gt {n : ℕ} (hn : 2 ≤ n) :
    9 / (16 * (n : ℝ) ^ 4) < gksRellichWeight2 n := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · rw [gksRellichWeight2_two]
    linarith [Real.lt_sqrt_of_sq_lt (by norm_num : (7 / 5 : ℝ) ^ 2 < 2),
      (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 49 / 20)).mpr (by norm_num : (6 : ℝ) < _)]
  · have hn_ge3 : 3 ≤ n := hn3; let x : ℝ := 1 / (n : ℝ)
    have h2x_lt1 : |2 * x| < 1 := by
      rw [abs_of_pos (by dsimp only [x]; positivity)]; dsimp only [x]
      rw [mul_one_div, div_lt_one (by positivity)]; exact_mod_cast (by omega : 2 < n)
    have hx_lt1 : |x| < 1 := by
      rw [abs_of_pos (by dsimp only [x]; positivity)]
      linarith [abs_of_pos (by dsimp only [x]; positivity : 0 < 2 * x), h2x_lt1]
    have hs := (sum_even_rpow_sub_two (3 / 2) (2 * x) h2x_lt1).sub
      ((sum_even_rpow_sub_two (3 / 2) x hx_lt1).mul_left 4)
    let h : ℕ → ℝ := fun k ↦ Ring.choose (3 / 2 : ℝ) (k + 1) *
      ((2 * x) ^ (k + 1) + (-(2 * x)) ^ (k + 1) - 4 * (x ^ (k + 1) + (-x) ^ (k + 1)))
    have hs' : HasSum h (((1 + 2 * x) ^ (3 / 2 : ℝ) + (1 + -(2 * x)) ^ (3 / 2 : ℝ) - 2) -
        4 * ((1 + x) ^ (3 / 2 : ℝ) + (1 + -x) ^ (3 / 2 : ℝ) - 2)) :=
      hs.congr_fun fun k ↦ by dsimp only [h]; ring
    have hh_nonneg : ∀ k : ℕ, 0 ≤ h k := fun k ↦ by
      rcases Nat.even_or_odd (k + 1) with ⟨m, hm_eq⟩ | ⟨m, hm_eq⟩
      · by_cases hm1 : m ≤ 1
        · dsimp only [h]; rw [show k + 1 = 2 by omega]; ring_nf; exact le_rfl
        · have hx_even : (2 * x) ^ (2 * m) + (-(2 * x)) ^ (2 * m) -
              4 * (x ^ (2 * m) + (-x) ^ (2 * m)) = 2 * ((4 ^ m - 4) * x ^ (2 * m)) := by
            simp [mul_pow, show (2 : ℝ) ^ (2 * m) = 4 ^ m by rw [pow_mul]; norm_num]; ring
          have h4m : (4 : ℝ) ≤ 4 ^ m := by
            calc (4 : ℝ) = 4 ^ 1 := (pow_one 4).symm
              _ ≤ 4 ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
          dsimp only [h]; rw [show k + 1 = 2 * m by omega, hx_even]
          exact mul_nonneg (ring_choose_three_half_even_pos m (by omega)).le
            (mul_nonneg zero_le_two (mul_nonneg (sub_nonneg.mpr h4m) (by positivity)))
      · have hz1 : (2 * x) ^ (2 * m + 1) + (-(2 * x)) ^ (2 * m + 1) = 0 := by
          rw [neg_pow, Odd.neg_one_pow ⟨m, rfl⟩]; ring
        have hz2 : x ^ (2 * m + 1) + (-x) ^ (2 * m + 1) = 0 := by
          rw [neg_pow, Odd.neg_one_pow ⟨m, rfl⟩]; ring
        dsimp only [h]; rw [hm_eq, hz1, hz2, mul_zero, sub_zero, mul_zero]
    have htsum_eq : gksRellichWeight2 n = ∑' k : ℕ, h k := by
      rw [gksRellichWeight2_def,
        show 1 - 1 / (n : ℝ) = 1 + -x by dsimp only [x]; ring,
        show 1 + 1 / (n : ℝ) = 1 + x by rfl,
        show 1 - 2 / (n : ℝ) = 1 + -(2 * x) by dsimp only [x]; ring,
        show 1 + 2 / (n : ℝ) = 1 + 2 * x by dsimp only [x]; ring,
        show 6 - 4 * (1 + -x) ^ (3 / 2 : ℝ) - 4 * (1 + x) ^ (3 / 2 : ℝ) +
            (1 + -(2 * x)) ^ (3 / 2 : ℝ) + (1 + 2 * x) ^ (3 / 2 : ℝ) =
          ((1 + 2 * x) ^ (3 / 2 : ℝ) + (1 + -(2 * x)) ^ (3 / 2 : ℝ) - 2) -
            4 * ((1 + x) ^ (3 / 2 : ℝ) + (1 + -x) ^ (3 / 2 : ℝ) - 2) by ring, ← hs'.tsum_eq]
    have hh3 : h 3 = 9 / (16 * (n : ℝ) ^ 4) := by
      dsimp only [h, x]; rw [show (3 + 1 : ℕ) = 4 by rfl, ring_choose_succ, ring_choose_succ,
        ring_choose_succ, ring_choose_succ, Ring.choose_zero_right]; ring
    have hh5_pos : 0 < h 5 := by
      rw [show h 5 = (105 / 128 : ℝ) * (1 / (n : ℝ)) ^ 6 by
        dsimp only [h, x]; rw [show (5 + 1 : ℕ) = 6 by rfl, ring_choose_succ, ring_choose_succ,
          ring_choose_succ, ring_choose_succ, ring_choose_succ, ring_choose_succ,
          Ring.choose_zero_right]; norm_num; ring]; positivity
    have hsum6 := hs'.summable.sum_le_tsum (Finset.range 6) fun k _ ↦ hh_nonneg k
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      show h 0 = 0 by dsimp only [h]; ring, show h 1 = 0 by dsimp only [h]; ring,
      show h 2 = 0 by dsimp only [h]; ring, hh3, show h 4 = 0 by dsimp only [h]; ring] at hsum6
    linarith [htsum_eq, hsum6, hh5_pos]

private lemma gks_div_lt (n : ℕ) : (9 / 16 : ℝ) / ((n : ℝ) + (2 : ℕ)) ^ 4 <
    gksRellichWeight2 (n + 2) := by
  have hgt := gksRellichWeight2_gt (n := n + 2) (by omega); push_cast at hgt
  rw [show (9 / 16 : ℝ) / ((n : ℝ) + (2 : ℕ)) ^ 4 =
    9 / (16 * ((n : ℝ) + 2) ^ 4) by push_cast; field_simp]; exact hgt

/-- **Unconditional Gerhat–Krejčiřík–Štampach improved discrete Rellich inequality** (`α = 2`) on
`ℕ →₀ ℂ` with `A 0 = 0` and `A 1 = 0`. -/
theorem improved_discrete_rellich_gks {A : ℕ →₀ ℂ} (hA0 : A 0 = 0) (hA1 : A 1 = 0) :
    (9 / 16 : ℝ) * ∑' n : ℕ, ‖A (n + 2)‖ ^ 2 / ((n : ℝ) + 2) ^ 4 ≤
        ∑' n : ℕ, gksRellichWeight2 (n + 2) * ‖A (n + 2)‖ ^ 2 ∧
      ∑' n : ℕ, gksRellichWeight2 (n + 2) * ‖A (n + 2)‖ ^ 2 ≤
        ∑' n : ℕ, ‖dirichletLaplacian A (n + 1)‖ ^ 2 := by
  have h2 := tsum_rellichWeight2_le (δ := fun _ ↦ 1) (μ := fun k ↦ (k : ℝ) ^ (3 / 2 : ℝ))
    (fun _ _ ↦ zero_lt_one) (by simp) (fun n hn ↦ by positivity)
    (fun _ hn ↦ gks_rellichGammaSq_pos hn) hA0 hA1
  simp only [fun n ↦ (gksRellichWeight2_eq_rellichWeight2 (n := n + 2) (by omega)).symm,
    show (fun n : ℕ ↦ ‖weightedDirichletLaplacian (fun _ ↦ 1) A (n + 1)‖ ^ 2) =
      fun n ↦ ‖dirichletLaplacian A (n + 1)‖ ^ 2 by simp only [dirichletLaplacian_def]] at h2
  refine ⟨?_, h2⟩
  simpa using tsum_const_mul_div_le (k := 4) (α := 2)
    (fun _ hn ↦ finsupp_eq_zero_of_sup_lt A hn) fun n ↦ (gks_div_lt n).le

/-- **Strict Gerhat–Krejčiřík–Štampach improved discrete Rellich inequality** (`α = 2`) on
`ℕ →₀ ℂ` when `A ≠ 0`, `A 0 = 0`, and `A 1 = 0`. -/
theorem improved_discrete_rellich_gks_lt {A : ℕ →₀ ℂ} (hA0 : A 0 = 0) (hA1 : A 1 = 0)
    (hAne : A ≠ 0) :
    (9 / 16 : ℝ) * ∑' n : ℕ, ‖A (n + 2)‖ ^ 2 / ((n : ℝ) + 2) ^ 4 <
        ∑' n : ℕ, gksRellichWeight2 (n + 2) * ‖A (n + 2)‖ ^ 2 ∧
      ∑' n : ℕ, gksRellichWeight2 (n + 2) * ‖A (n + 2)‖ ^ 2 <
        ∑' n : ℕ, ‖dirichletLaplacian A (n + 1)‖ ^ 2 := by
  have hex : ∃ n : ℕ, A (n + 2) ≠ 0 := by
    by_contra hnone; push Not at hnone
    apply hAne; ext k; rcases k with _ | _ | m <;> [exact hA0; exact hA1; exact hnone m]
  have h2 := tsum_rellichWeight2_lt (δ := fun _ ↦ 1) (μ := fun k ↦ (k : ℝ) ^ (3 / 2 : ℝ))
    (fun _ _ ↦ zero_lt_one) (by simp) (fun n hn ↦ by positivity)
    (fun _ hn ↦ gks_rellichGammaSq_pos hn) hA0 hA1 hAne
  simp only [fun n ↦ (gksRellichWeight2_eq_rellichWeight2 (n := n + 2) (by omega)).symm,
    show (fun n : ℕ ↦ ‖weightedDirichletLaplacian (fun _ ↦ 1) A (n + 1)‖ ^ 2) =
      fun n ↦ ‖dirichletLaplacian A (n + 1)‖ ^ 2 by simp only [dirichletLaplacian_def]] at h2
  refine ⟨?_, h2⟩
  simpa using tsum_const_mul_div_lt (k := 4) (α := 2)
    (fun _ hn ↦ finsupp_eq_zero_of_sup_lt A hn) gks_div_lt hex

/-! ### Section 4: Gamma–Binomial Comparison -/

/-- Exact half-integer Gamma evaluation `Γ(α + 1/2) = ((2α)! / (4^α * α!)) * Γ(1/2)`. -/
theorem gamma_nat_add_half_eq_factorial (α : ℕ) : Real.Gamma ((α : ℝ) + 1 / 2) =
    ((Nat.factorial (2 * α) : ℝ) / ((4 : ℝ) ^ α * (Nat.factorial α : ℝ))) * Real.Gamma (1 / 2) := by
  rw [Real.Gamma_nat_add_half α, Real.Gamma_one_half_eq]; cases α with
  | zero => simp
  | succ k =>
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Nat.factorial_eq_mul_doubleFactorial _,
        show 2 * k + 1 + 1 = 2 * (k + 1) by omega, Nat.doubleFactorial_two_mul (k + 1),
        show 2 * (k + 1) - 1 = 2 * k + 1 by omega]; push_cast
      rw [show (4 : ℝ) ^ (k + 1) = 2 ^ (k + 1) * 2 ^ (k + 1) by rw [← mul_pow]; norm_num]
      field_simp [show (2 : ℝ) ^ (k + 1) ≠ 0 by positivity,
        show (Nat.factorial (k + 1) : ℝ) ≠ 0 by positivity]

private lemma choose_mul_factorial_eq_prod (m α : ℕ) :
    (Nat.choose (m + α) m : ℝ) * (Nat.factorial α : ℝ) =
      ∏ j ∈ Finset.range α, ((m : ℝ) + 1 + j) := by
  induction α with
  | zero => simp
  | succ α ih =>
      rw [Finset.prod_range_succ, ← ih, Nat.factorial_succ,
        Nat.choose_symm_add (a := m) (b := α + 1), Nat.choose_symm_add (a := m) (b := α),
        show m + (α + 1) = m + α + 1 by omega]
      have hsuccR : ((m : ℝ) + α + 1) * (Nat.choose (m + α) α : ℝ) =
          (Nat.choose (m + α + 1) (α + 1) : ℝ) * ((α : ℝ) + 1) := by
        exact_mod_cast Nat.add_one_mul_choose_eq (m + α) α
      push_cast; linear_combination -(Nat.factorial α : ℝ) * hsuccR

/-- Exact product identity relating the squared Gamma ratio and inverse squared binomial
coefficient to `∏_{j=0}^{α-1} (n + j)^{-2}` for `1 ≤ n`. -/
theorem gamma_ratio_sq_div_choose_sq_eq (α : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (Real.Gamma ((α : ℝ) + 1 / 2) / (Real.Gamma ((α : ℝ) + 1) * Real.Gamma (1 / 2))) ^ 2 /
        (Nat.choose (n - 1 + α) (n - 1) : ℝ) ^ 2 =
      ((Nat.factorial (2 * α) : ℝ) ^ 2 / ((16 : ℝ) ^ α * (Nat.factorial α : ℝ) ^ 2)) *
        ∏ j ∈ Finset.range α, (1 / ((n : ℝ) + j) ^ 2) := by
  have hg_pos : Real.Gamma (1 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hg_nat : Real.Gamma ((α : ℝ) + 1) = (Nat.factorial α : ℝ) := by
    simpa [add_comm] using Real.Gamma_nat_eq_factorial α
  have hprod : (Nat.choose (n - 1 + α) (n - 1) : ℝ) * (Nat.factorial α : ℝ) =
      ∏ j ∈ Finset.range α, ((n : ℝ) + j) := by
    have hp := choose_mul_factorial_eq_prod (n - 1) α; rwa [Nat.cast_sub hn, Nat.cast_one,
      sub_add_cancel] at hp
  have hprod_sq : (Nat.choose (n - 1 + α) (n - 1) : ℝ) ^ 2 * (Nat.factorial α : ℝ) ^ 2 =
      ∏ j ∈ Finset.range α, ((n : ℝ) + j) ^ 2 := by rw [← mul_pow, hprod, Finset.prod_pow]
  rw [gamma_nat_add_half_eq_factorial α, hg_nat, mul_div_mul_right _ _ hg_pos, div_pow, div_pow,
    mul_pow, show ((4 : ℝ) ^ α) ^ 2 = (16 : ℝ) ^ α by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
    Finset.prod_div_distrib, Finset.prod_const_one, one_div, ← hprod_sq]
  field_simp [show (16 : ℝ) ^ α ≠ 0 by positivity, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero α),
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne']

/-- Gamma–binomial upper bound for `α : ℕ` and `1 ≤ n`. -/
theorem gamma_ratio_sq_div_choose_sq_le (α : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (Real.Gamma ((α : ℝ) + 1 / 2) / (Real.Gamma ((α : ℝ) + 1) * Real.Gamma (1 / 2))) ^ 2 /
        (Nat.choose (n - 1 + α) (n - 1) : ℝ) ^ 2 ≤
      ((Nat.factorial (2 * α) : ℝ) ^ 2 / ((16 : ℝ) ^ α * (Nat.factorial α : ℝ) ^ 2)) /
        (n : ℝ) ^ (2 * α) := by
  rw [gamma_ratio_sq_div_choose_sq_eq α hn, div_eq_mul_inv]; refine mul_le_mul_of_nonneg_left ?_
    (by positivity)
  rw [show ((n : ℝ) ^ (2 * α))⁻¹ = ∏ _j ∈ Finset.range α, (1 / (n : ℝ) ^ 2) by
    rw [Finset.prod_const, Finset.card_range, one_div, inv_pow, ← pow_mul, mul_comm 2 α]]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ one_div_le_one_div_of_le
    (sq_pos_of_pos hn_pos) (pow_le_pow_left₀ hn_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) j]) 2)

/-- Strict Gamma–binomial inequality for every `2 ≤ α` and `1 ≤ n`. -/
theorem gamma_ratio_sq_div_choose_sq_lt {α n : ℕ} (hα : 2 ≤ α) (hn : 1 ≤ n) :
    (Real.Gamma ((α : ℝ) + 1 / 2) / (Real.Gamma ((α : ℝ) + 1) * Real.Gamma (1 / 2))) ^ 2 /
        (Nat.choose (n - 1 + α) (n - 1) : ℝ) ^ 2 <
      ((Nat.factorial (2 * α) : ℝ) ^ 2 / ((16 : ℝ) ^ α * (Nat.factorial α : ℝ) ^ 2)) /
        (n : ℝ) ^ (2 * α) := by
  rw [gamma_ratio_sq_div_choose_sq_eq α hn, div_eq_mul_inv]; refine mul_lt_mul_of_pos_left ?_
    (by positivity)
  rw [show ((n : ℝ) ^ (2 * α))⁻¹ = ∏ _j ∈ Finset.range α, (1 / (n : ℝ) ^ 2) by
    rw [Finset.prod_const, Finset.card_range, one_div, inv_pow, ← pow_mul, mul_comm 2 α]]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine Finset.prod_lt_prod₀ (fun _ _ ↦ by positivity)
    (fun j _ ↦ one_div_le_one_div_of_le (sq_pos_of_pos hn_pos)
      (pow_le_pow_left₀ hn_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) j]) 2))
    ⟨1, Finset.mem_range.mpr (by omega), one_div_lt_one_div_of_lt (sq_pos_of_pos hn_pos)
      (pow_lt_pow_left₀ (by push_cast; linarith) hn_pos.le (by omega))⟩

/-! ### Section 5: Canonical Higher-Order Discrete Rellich Conjecture and Sharpness -/

/-- The higher-order Rellich constant `((2 * α)!)^2 / (16^α * (α!)^2)`. -/
noncomputable def higherOrderRellichConst (α : ℕ) : ℝ :=
  (Nat.factorial (2 * α) : ℝ) ^ 2 / ((16 : ℝ) ^ α * (Nat.factorial α : ℝ) ^ 2)

/-- Definitional characterization of `PaperLib.SequenceSpace.higherOrderRellichConst`. -/
theorem higherOrderRellichConst_def (α : ℕ) : higherOrderRellichConst α =
    (Nat.factorial (2 * α) : ℝ) ^ 2 / ((16 : ℝ) ^ α * (Nat.factorial α : ℝ) ^ 2) := by rfl

@[simp] theorem higherOrderRellichConst_zero : higherOrderRellichConst 0 = 1 := by
  simp [higherOrderRellichConst_def]

@[simp] theorem higherOrderRellichConst_one : higherOrderRellichConst 1 = 1 / 4 := by
  rw [higherOrderRellichConst_def]; norm_num

@[simp] theorem higherOrderRellichConst_two : higherOrderRellichConst 2 = 9 / 16 := by
  rw [higherOrderRellichConst_def]; norm_num [Nat.factorial]

theorem higherOrderRellichConst_pos (α : ℕ) : 0 < higherOrderRellichConst α := by
  rw [higherOrderRellichConst_def]; positivity

/-- The higher-order Rellich induced weight
`ρ_n^{(α)} = ((-Δ)^α μ^{(α)})_n / μ_n^{(α)}` with `μ_k^{(α)} = k^{α - 1/2}`. -/
noncomputable def higherOrderRellichWeight (α n : ℕ) : ℝ :=
  (dirichletLaplacian^[α] (fun k : ℕ ↦ (((k : ℝ) ^ ((α : ℝ) - 1 / 2) : ℝ) : ℂ)) n).re /
    (n : ℝ) ^ ((α : ℝ) - 1 / 2)

/-- Definitional characterization of `PaperLib.SequenceSpace.higherOrderRellichWeight`. -/
theorem higherOrderRellichWeight_def (α n : ℕ) : higherOrderRellichWeight α n =
    (dirichletLaplacian^[α] (fun k : ℕ ↦ (((k : ℝ) ^ ((α : ℝ) - 1 / 2) : ℝ) : ℂ)) n).re /
      (n : ℝ) ^ ((α : ℝ) - 1 / 2) := by rfl

private lemma dirichletLaplacian_iterate_ofReal_im (r : ℕ) (f : ℕ → ℝ) (n : ℕ) :
    (dirichletLaplacian^[r] (fun k ↦ (f k : ℂ)) n).im = 0 := by
  induction r generalizing n with
  | zero => simp
  | succ r ih =>
      rw [Function.iterate_succ_apply']; cases n with
      | zero => simp [dirichletLaplacian_zero, ih 0, ih 1]
      | succ m => simp [dirichletLaplacian_succ, ih (m + 1), ih m, ih (m + 2)]

/-- Identification `higherOrderRellichWeight 1 n = kppWeight n` for `1 ≤ n`. -/
theorem higherOrderRellichWeight_one_eq_kppWeight {n : ℕ} (hn : 1 ≤ n) :
    higherOrderRellichWeight 1 n = kppWeight n := by
  rw [higherOrderRellichWeight_def, Function.iterate_one, Nat.cast_one]
  simp_rw [show ∀ k : ℕ, (k : ℝ) ^ ((1 : ℝ) - 1 / 2) = Real.sqrt k from fun k ↦ by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]]
  have hdiv := hardyWeight_eq_weightedDirichletLaplacian_div (fun _ ↦ 1) (fun k ↦ Real.sqrt k) hn
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'; rw [← dirichletLaplacian_def] at hdiv
  have him : (dirichletLaplacian (fun k ↦ (Real.sqrt k : ℂ)) n).im = 0 := by
    simpa only [Function.iterate_one] using
      dirichletLaplacian_iterate_ofReal_im 1 (fun k ↦ Real.sqrt k) n
  have hre : dirichletLaplacian (fun k ↦ (Real.sqrt k : ℂ)) n =
      ((dirichletLaplacian (fun k ↦ (Real.sqrt k : ℂ)) n).re : ℂ) := Complex.ext rfl him
  rw [hre, ← Complex.ofReal_div, Complex.ofReal_inj] at hdiv
  rw [← hdiv, kppWeight_eq_hardyWeight hn]

/-- Identification `higherOrderRellichWeight 2 n = gksRellichWeight2 n` for `2 ≤ n`. -/
theorem higherOrderRellichWeight_two_eq_gksRellichWeight2 {n : ℕ} (hn : 2 ≤ n) :
    higherOrderRellichWeight 2 n = gksRellichWeight2 n := by
  rw [higherOrderRellichWeight_def, ← dirichletBiLaplacian_eq_iterate_two, dirichletBiLaplacian_def,
    Nat.cast_ofNat, show (2 : ℝ) - 1 / 2 = 3 / 2 by norm_num]
  have hdiv := rellichWeight2_eq_div (fun _ ↦ 1) (fun k ↦ (k : ℝ) ^ (3 / 2 : ℝ)) hn
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _).ne'
  have him : (weightedDirichletBiLaplacian (fun _ ↦ 1)
      (fun k ↦ (((k : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ)) n).im = 0 := by
    rw [← dirichletBiLaplacian_def, dirichletBiLaplacian_eq_iterate_two]
    exact dirichletLaplacian_iterate_ofReal_im 2 _ n
  have hre : weightedDirichletBiLaplacian (fun _ ↦ 1)
      (fun k ↦ (((k : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ)) n =
      ((weightedDirichletBiLaplacian (fun _ ↦ 1)
        (fun k ↦ (((k : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ)) n).re : ℂ) := Complex.ext rfl him
  rw [hre, ← Complex.ofReal_div, Complex.ofReal_inj] at hdiv
  rw [← hdiv, gksRellichWeight2_eq_rellichWeight2 hn]

/-- **Gerhat–Krejčiřík–Štampach Higher-Order Discrete Rellich Conjecture at order `α : ℕ`**:
pointwise weight dominance `ρ_n^{(α)} > C_α / n^{2α}` for all `n ≥ α`, together with the
improved higher-order discrete Rellich inequality on `ℕ →₀ ℂ` vanishing below `α` (strict when
`A ≠ 0`). -/
def HigherOrderDiscreteRellichConjectureFor (α : ℕ) : Prop :=
  (∀ n ≥ α, higherOrderRellichConst α / (n : ℝ) ^ (2 * α) < higherOrderRellichWeight α n) ∧
    ∀ A : ℕ →₀ ℂ, (∀ k < α, A k = 0) →
      ∑' n : ℕ, higherOrderRellichWeight α (n + α) * ‖A (n + α)‖ ^ 2 ≤
        ∑' n : ℕ, ‖iteratedBackwardDiff α A (n + α)‖ ^ 2 ∧
      higherOrderRellichConst α * (∑' n : ℕ, ‖A (n + α)‖ ^ 2 / ((n : ℝ) + α) ^ (2 * α)) ≤
        ∑' n : ℕ, higherOrderRellichWeight α (n + α) * ‖A (n + α)‖ ^ 2 ∧
      (A ≠ 0 → higherOrderRellichConst α * (∑' n : ℕ, ‖A (n + α)‖ ^ 2 / ((n : ℝ) + α) ^ (2 * α)) <
        ∑' n : ℕ, higherOrderRellichWeight α (n + α) * ‖A (n + α)‖ ^ 2)

/-- Definitional characterization of
`PaperLib.SequenceSpace.HigherOrderDiscreteRellichConjectureFor`. -/
theorem higherOrderDiscreteRellichConjectureFor_def (α : ℕ) :
    HigherOrderDiscreteRellichConjectureFor α ↔
      (∀ n ≥ α, higherOrderRellichConst α / (n : ℝ) ^ (2 * α) < higherOrderRellichWeight α n) ∧
        ∀ A : ℕ →₀ ℂ, (∀ k < α, A k = 0) →
          ∑' n : ℕ, higherOrderRellichWeight α (n + α) * ‖A (n + α)‖ ^ 2 ≤
            ∑' n : ℕ, ‖iteratedBackwardDiff α A (n + α)‖ ^ 2 ∧
          higherOrderRellichConst α * (∑' n : ℕ, ‖A (n + α)‖ ^ 2 / ((n : ℝ) + α) ^ (2 * α)) ≤
            ∑' n : ℕ, higherOrderRellichWeight α (n + α) * ‖A (n + α)‖ ^ 2 ∧
          (A ≠ 0 → higherOrderRellichConst α *
              (∑' n : ℕ, ‖A (n + α)‖ ^ 2 / ((n : ℝ) + α) ^ (2 * α)) <
            ∑' n : ℕ, higherOrderRellichWeight α (n + α) * ‖A (n + α)‖ ^ 2) := Iff.rfl

theorem higherOrderDiscreteRellichConjectureFor_iff (α : ℕ) :
    HigherOrderDiscreteRellichConjectureFor α ↔
      (∀ n ≥ α, higherOrderRellichConst α / (n : ℝ) ^ (2 * α) < higherOrderRellichWeight α n) ∧
        ∀ A : ℕ →₀ ℂ, (∀ k < α, A k = 0) →
          ∑' n : ℕ, higherOrderRellichWeight α (n + α) * ‖A (n + α)‖ ^ 2 ≤
            ∑' n : ℕ, ‖iteratedBackwardDiff α A (n + α)‖ ^ 2 ∧
          higherOrderRellichConst α * (∑' n : ℕ, ‖A (n + α)‖ ^ 2 / ((n : ℝ) + α) ^ (2 * α)) ≤
            ∑' n : ℕ, higherOrderRellichWeight α (n + α) * ‖A (n + α)‖ ^ 2 ∧
          (A ≠ 0 → higherOrderRellichConst α *
              (∑' n : ℕ, ‖A (n + α)‖ ^ 2 / ((n : ℝ) + α) ^ (2 * α)) <
            ∑' n : ℕ, higherOrderRellichWeight α (n + α) * ‖A (n + α)‖ ^ 2) := Iff.rfl

/-- **Gerhat–Krejčiřík–Štampach Higher-Order Discrete Rellich Conjecture**:
`HigherOrderDiscreteRellichConjectureFor α` holds for every integer `α ≥ 1`. -/
def HigherOrderDiscreteRellichConjecture : Prop :=
  ∀ α : ℕ, 1 ≤ α → HigherOrderDiscreteRellichConjectureFor α

/-- Definitional characterization of
`PaperLib.SequenceSpace.HigherOrderDiscreteRellichConjecture`. -/
theorem higherOrderDiscreteRellichConjecture_def : HigherOrderDiscreteRellichConjecture ↔
    ∀ α : ℕ, 1 ≤ α → HigherOrderDiscreteRellichConjectureFor α := Iff.rfl

theorem higherOrderDiscreteRellichConjecture_iff : HigherOrderDiscreteRellichConjecture ↔
    ∀ α : ℕ, 1 ≤ α → HigherOrderDiscreteRellichConjectureFor α := Iff.rfl

/-- Unconditional resolution of `HigherOrderDiscreteRellichConjectureFor 1` via the KPP theorem. -/
theorem higherOrderDiscreteRellichConjectureFor_one :
    HigherOrderDiscreteRellichConjectureFor 1 := by
  rw [higherOrderDiscreteRellichConjectureFor_iff]; refine ⟨fun n hn ↦ ?_, fun A hA ↦ ?_⟩
  · rw [higherOrderRellichWeight_one_eq_kppWeight hn, higherOrderRellichConst_one, mul_one, div_div]
    simpa [mul_comm] using kppWeight_gt hn
  · have hA0 : A 0 = 0 := hA 0 Nat.zero_lt_one; have hkpp := improved_discrete_hardy_kpp hA0
    have hgrad : ∀ n : ℕ, ‖iteratedBackwardDiff 1 A (n + 1)‖ ^ 2 = ‖A (n + 1) - A n‖ ^ 2 :=
      fun n ↦ by rw [iteratedBackwardDiff_succ, iteratedBackwardDiff_zero, backwardDiff_succ]
    have hwt : ∀ n : ℕ, higherOrderRellichWeight 1 (n + 1) * ‖A (n + 1)‖ ^ 2 =
        kppWeight (n + 1) * ‖A (n + 1)‖ ^ 2 := fun n ↦ by
      rw [higherOrderRellichWeight_one_eq_kppWeight (by omega)]
    simp only [Nat.cast_one, show 2 * 1 = 2 by rfl]
    simp_rw [hgrad, hwt, higherOrderRellichConst_one]
    exact ⟨hkpp.2, hkpp.1, fun hAne ↦ (improved_discrete_hardy_kpp_lt hA0 hAne).1⟩

/-- Unconditional resolution of `HigherOrderDiscreteRellichConjectureFor 2` via the GKS theorem. -/
theorem higherOrderDiscreteRellichConjectureFor_two :
    HigherOrderDiscreteRellichConjectureFor 2 := by
  rw [higherOrderDiscreteRellichConjectureFor_iff]; refine ⟨fun n hn ↦ ?_, fun A hA ↦ ?_⟩
  · rw [higherOrderRellichWeight_two_eq_gksRellichWeight2 hn, higherOrderRellichConst_two,
      show 2 * 2 = 4 by rfl, div_div]; simpa [mul_comm] using gksRellichWeight2_gt hn
  · have hA0 : A 0 = 0 := hA 0 (by omega); have hA1 : A 1 = 0 := hA 1 (by omega)
    have hgks := improved_discrete_rellich_gks hA0 hA1
    have heven := tsum_norm_sq_iteratedBackwardDiff_even (m := 1) le_rfl
      (fun k hk ↦ hA k (by omega))
    simp only [Nat.mul_one, Function.iterate_one] at heven
    have hwt : ∀ n : ℕ, higherOrderRellichWeight 2 (n + 2) * ‖A (n + 2)‖ ^ 2 =
        gksRellichWeight2 (n + 2) * ‖A (n + 2)‖ ^ 2 := fun n ↦ by
      rw [higherOrderRellichWeight_two_eq_gksRellichWeight2 (by omega)]
    simp only [Nat.cast_ofNat, show 2 * 2 = 4 by rfl]
    simp_rw [hwt, heven, higherOrderRellichConst_two]
    exact ⟨hgks.2, hgks.1, fun hAne ↦ (improved_discrete_rellich_gks_lt hA0 hA1 hAne).1⟩

/-- Conditional Laplacian-pairing form of `HigherOrderDiscreteRellichConjectureFor α` for
`1 ≤ α`. -/
theorem HigherOrderDiscreteRellichConjectureFor.tsum_dirichletLaplacian_mul_conj_ge {α : ℕ}
    (hconj : HigherOrderDiscreteRellichConjectureFor α) (hα : 1 ≤ α) {A : ℕ →₀ ℂ}
    (hA : ∀ k < α, A k = 0) :
    ∑' n : ℕ, higherOrderRellichWeight α (n + α) * ‖A (n + α)‖ ^ 2 ≤
      (∑' n : ℕ, dirichletLaplacian^[α] A (n + α) * star (A (n + α))).re := by
  rw [← tsum_norm_sq_iteratedBackwardDiff_eq_dirichletLaplacian hα hA]
  exact ((higherOrderDiscreteRellichConjectureFor_iff α).mp hconj).2 A hA |>.1

/-- Conditional higher-order Knopp inequality deduced from
`HigherOrderDiscreteRellichConjectureFor α` for `1 ≤ α` and `A ≠ 0` with `∀ k < α, A k = 0`. -/
theorem knopp_inequality_of_higherOrderDiscreteRellichConjectureFor {α : ℕ}
    (hconj : HigherOrderDiscreteRellichConjectureFor α) (hα : 1 ≤ α) {A : ℕ →₀ ℂ}
    (hA : ∀ k < α, A k = 0) (hAne : A ≠ 0) :
    (Real.Gamma ((α : ℝ) + 1 / 2) / (Real.Gamma ((α : ℝ) + 1) * Real.Gamma (1 / 2))) ^ 2 *
        ∑' n : ℕ, ‖A (n + α)‖ ^ 2 / (Nat.choose (n + α - 1 + α) (n + α - 1) : ℝ) ^ 2 <
      ∑' n : ℕ, ‖iteratedBackwardDiff α A (n + α)‖ ^ 2 := by
  have hc := ((higherOrderDiscreteRellichConjectureFor_iff α).mp hconj).2 A hA
  have hstrict := (hc.2.2 hAne).trans_le hc.1
  have hle_knopp :
      (Real.Gamma ((α : ℝ) + 1 / 2) / (Real.Gamma ((α : ℝ) + 1) * Real.Gamma (1 / 2))) ^ 2 *
          ∑' n : ℕ, ‖A (n + α)‖ ^ 2 / (Nat.choose (n + α - 1 + α) (n + α - 1) : ℝ) ^ 2 ≤
        higherOrderRellichConst α * ∑' n : ℕ, ‖A (n + α)‖ ^ 2 / ((n : ℝ) + α) ^ (2 * α) := by
    rw [← tsum_mul_left, ← tsum_mul_left]
    refine (summable_of_gt_zero (N := A.support.sup id + 1) fun n hn ↦ by
        simp [finsupp_eq_zero_of_sup_lt A (by omega : _ < n + α)]).tsum_le_tsum (fun n ↦ ?_)
      (summable_of_gt_zero (N := A.support.sup id + 1) fun n hn ↦ by
        simp [finsupp_eq_zero_of_sup_lt A (by omega : _ < n + α)])
    have hgb := gamma_ratio_sq_div_choose_sq_le α (n := n + α) (by omega)
    rw [← higherOrderRellichConst_def] at hgb
    calc _ = ((Real.Gamma ((α : ℝ) + 1 / 2) / (Real.Gamma ((α : ℝ) + 1) * Real.Gamma (1 / 2))) ^ 2 /
          (Nat.choose (n + α - 1 + α) (n + α - 1) : ℝ) ^ 2) * ‖A (n + α)‖ ^ 2 := by ring
      _ ≤ (higherOrderRellichConst α / ((n + α : ℕ) : ℝ) ^ (2 * α)) * ‖A (n + α)‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hgb (sq_nonneg _)
      _ = _ := by push_cast; ring
  exact hle_knopp.trans_lt hstrict

/-- Sharpness witness: `HigherOrderDiscreteRellichConjectureFor 0` is false (`1 ≤ α` is
essential). -/
theorem not_higherOrderDiscreteRellichConjectureFor_zero :
    ¬ HigherOrderDiscreteRellichConjectureFor 0 := by
  intro h0; have h1 := ((higherOrderDiscreteRellichConjectureFor_iff 0).mp h0).1 1 (by omega)
  simp only [higherOrderRellichWeight_def, Function.iterate_zero, id_eq, Nat.cast_zero,
    zero_sub, Nat.cast_one, Real.one_rpow, div_one, higherOrderRellichConst_zero,
    Nat.mul_zero, pow_zero] at h1; norm_num at h1

/-- Sharpness witness: the Dirichlet boundary vanishing hypothesis `∀ k < α, A k = 0` cannot be
dropped from the higher-order discrete Rellich inequality (refuted at `α = 2` by the linear
ramp `A k = max(0, 8 - k)`). -/
theorem not_higherOrderRellich_without_boundary :
    ¬ ∀ α : ℕ, 1 ≤ α → ∀ A : ℕ →₀ ℂ,
      higherOrderRellichConst α * (∑' n : ℕ, ‖A (n + α)‖ ^ 2 / ((n : ℝ) + α) ^ (2 * α)) ≤
        ∑' n : ℕ, ‖iteratedBackwardDiff α A (n + α)‖ ^ 2 := by
  intro hall
  let A : ℕ →₀ ℂ := Finsupp.onFinset (Finset.range 8)
    (fun k ↦ if k < 8 then (((8 - k : ℕ) : ℝ) : ℂ) else 0)
    fun k hk ↦ by simp only [Finset.mem_range]; by_contra hnot; exact hk (by simp [hnot])
  have hA_eval : ∀ k : ℕ, A k = if k < 8 then (((8 - k : ℕ) : ℝ) : ℂ) else 0 := fun _ ↦ rfl
  have hA_le8 : ∀ k : ℕ, k ≤ 8 → A k = (((8 - k : ℕ) : ℝ) : ℂ) := fun k hk ↦ by
    simp only [hA_eval]; split_ifs with h
    · rfl
    · have hk8 : k = 8 := by omega
      rw [hk8]; simp
  have hdiff_eval : ∀ n : ℕ,
      iteratedBackwardDiff 2 A (n + 2) = if n = 7 then (1 : ℂ) else 0 := fun n ↦ by
    rw [iteratedBackwardDiff_succ, iteratedBackwardDiff_succ, iteratedBackwardDiff_zero,
      backwardDiff_succ, backwardDiff_succ, backwardDiff_succ]
    by_cases h6 : n ≤ 6
    · rw [hA_le8 (n + 2) (by omega), hA_le8 (n + 1) (by omega), hA_le8 n (by omega),
        Nat.cast_sub (by omega : n + 2 ≤ 8), Nat.cast_sub (by omega : n + 1 ≤ 8),
        Nat.cast_sub (by omega : n ≤ 8)]
      simp only [show n ≠ 7 by omega, ↓reduceIte]; push_cast; ring
    · by_cases heq : n = 7
      · subst heq; simp only [hA_eval]; norm_num
      · simp only [hA_eval, show ¬ n + 2 < 8 by omega, show ¬ n + 1 < 8 by omega,
          show ¬ n < 8 by omega, heq, ↓reduceIte]; ring
  have hlhs : ∑' n : ℕ, ‖iteratedBackwardDiff 2 A (n + 2)‖ ^ 2 = 1 := by
    rw [tsum_eq_single 7 fun n hn ↦ by simp [hdiff_eval n, hn]]; simp [hdiff_eval 7]
  have hrhs_ge : (81 / 64 : ℝ) ≤ higherOrderRellichConst 2 *
      (∑' n : ℕ, ‖A (n + 2)‖ ^ 2 / ((n : ℝ) + 2) ^ (2 * 2)) := by
    have hs : Summable fun n : ℕ ↦ ‖A (n + 2)‖ ^ 2 / ((n : ℝ) + 2) ^ (2 * 2) :=
      summable_of_gt_zero (N := 8) fun n hn ↦ by simp [hA_eval (n + 2), show ¬ n + 2 < 8 by omega]
    have h0 := hs.le_tsum 0 fun _ _ ↦ by positivity
    simp only [Nat.cast_zero, zero_add] at h0
    rw [show ‖A 2‖ ^ 2 / (2 : ℝ) ^ (2 * 2) = 9 / 4 by rw [hA_le8 2 (by omega)]; norm_num] at h0
    rw [higherOrderRellichConst_two]; linarith
  linarith [hlhs, hrhs_ge, hall 2 (by omega) A]

/-- Nontrivial second-order witness on `A = Finsupp.single 2 (1 : ℂ)`, verifying the
KPP/GKS strict chain `9 / 256 < 6 + √2 - 3 √6 < 6`. -/
theorem discreteRellich_gks_witness_single_two :
    let A : ℕ →₀ ℂ := Finsupp.single 2 (1 : ℂ)
    (∀ k < 2, A k = 0) ∧ A ≠ 0 ∧ ∑' n : ℕ, ‖dirichletLaplacian A (n + 1)‖ ^ 2 = 6 ∧
      ∑' n : ℕ, gksRellichWeight2 (n + 2) * ‖A (n + 2)‖ ^ 2 = 6 + Real.sqrt 2 - 3 * Real.sqrt 6 ∧
      higherOrderRellichConst 2 * (∑' n : ℕ, ‖A (n + 2)‖ ^ 2 / ((n : ℝ) + 2) ^ 4) = 9 / 256 ∧
      (9 / 256 : ℝ) < 6 + Real.sqrt 2 - 3 * Real.sqrt 6 ∧
      6 + Real.sqrt 2 - 3 * Real.sqrt 6 < 6 := by
  intro A; have hw := discreteRellich_witness_single_two; dsimp only at hw
  have hlt2 : ∀ k < 2, A k = 0 := hw.1
  have hAne : A ≠ 0 := by intro h0; have h2 := DFunLike.congr_fun h0 2; simp [A] at h2
  have hgt2 : ∀ k > 2, A k = 0 := fun k hk ↦ Finsupp.single_eq_of_ne (by omega : k ≠ 2)
  have h_lap : ∑' n : ℕ, ‖dirichletLaplacian A (n + 1)‖ ^ 2 = 6 := hw.2.2.1
  have h_gks : ∑' n : ℕ, gksRellichWeight2 (n + 2) * ‖A (n + 2)‖ ^ 2 =
      6 + Real.sqrt 2 - 3 * Real.sqrt 6 := by
    rw [tsum_eq_single 0 fun n hn ↦ by simp [hgt2 (n + 2) (by omega)]]
    simp [A, gksRellichWeight2_two]
  have h_const : higherOrderRellichConst 2 * (∑' n : ℕ, ‖A (n + 2)‖ ^ 2 / ((n : ℝ) + 2) ^ 4) =
      9 / 256 := by
    rw [tsum_eq_single 0 fun n hn ↦ by simp [hgt2 (n + 2) (by omega)]]
    simp [A, higherOrderRellichConst_two]; norm_num
  have h_lt := improved_discrete_rellich_gks_lt (hlt2 0 (by omega)) (hlt2 1 (by omega)) hAne
  have hstrict1 : (9 / 256 : ℝ) < 6 + Real.sqrt 2 - 3 * Real.sqrt 6 := by
    have hgt := gksRellichWeight2_gt (n := 2) le_rfl; rw [gksRellichWeight2_two] at hgt
    norm_num at hgt; exact hgt
  have hstrict2 : 6 + Real.sqrt 2 - 3 * Real.sqrt 6 < 6 := by
    have hlt' := h_lt.2; rw [h_gks, h_lap] at hlt'; exact hlt'
  exact ⟨hlt2, hAne, h_lap, h_gks, h_const, hstrict1, hstrict2⟩

end PaperLib.SequenceSpace
