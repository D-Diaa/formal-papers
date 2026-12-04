/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.VarianceReducedSGD.WeightedSampling
public import PaperLib.Probability.StochasticApproximation.VarianceReduction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Canonical Gradient Samplings and Exact Weighted AB Parameters

This module instantiates the Weighted `(A, B)` gradient sampling framework of
`PaperLib.Optimization.FirstOrder.VarianceReducedSGD.WeightedSampling` across the five canonical
gradient sampling schemes used in finite-sum and distributed stochastic optimization:

1. **Nice sampling (`τ`-Nice)**: uniform without-replacement mini-batch sampling over `τ`-element
   subsets `{S : Finset (Fin n) // S.card = τ}` (`1 ≤ τ ≤ n`), with exact parameters
   `A = B = niceSamplingParam n τ` (`(n - τ) / (τ * (n - 1))` for `n ≥ 2`, `0` for `n = 1`),
   uniform simplex weights `uniformSimplexWeights n`, and active-set cardinality `τ`.
2. **Importance sampling (`τ`-draw with replacement) & Uniform With Replacement**: i.i.d. draws
   `ξ : Fin τ → Fin n` from positive simplex weights `q` (`1 ≤ τ`), with exact parameters
   `A = B = (τ : ℝ)⁻¹`, weights `q`, active-set cardinality `≤ min τ n`, the single-draw `τ = 1`
   specialization (`A = B = 1`, cardinality `1`), and the uniform specialization
   `uniformWithReplacementSampling`.
3. **Independent (Bernoulli) sampling**: independent Bernoulli(`p i`) coordinate inclusion
   indicators `χ : Fin n → Bool` (`0 < p i ≤ 1`), with expected active-set cardinality `∑ i, p i`,
   exact variance `(n : ℝ)⁻¹ ^ 2 * ∑ i, ((1 - p i) / p i) * ‖a i‖ ^ 2`, exact Weighted `(A, 0)`
   attainment under variance-adapted simplex weights when `p i < 1`, and uniform-weight
   `Weighted (max_i (1 - p i) / p i, 0)` membership when `p i ≤ 1`.
4. **Extended Nice sampling**: uniform without-replacement `τ`-subset sampling over replicated
   index blocks `ExtendedNiceIndex l := (i : Fin n) × Fin (l i)` (`1 ≤ l i`, `N = ∑ i, l i`,
   `1 ≤ τ ≤ N`), attaining exact equality in `IsWeightedABSampling` with
   `A = B = niceSamplingParam (extendedNiceTotal l) τ`, weights `extendedNiceWeights l`, and
   active-set cardinality `≤ min τ n`.
5. **Non-vacuity and sharpness witnesses**: concrete instantiations on `EuclideanSpace ℝ (Fin 2)`
   verifying `IsWeightedABSampling` on nontrivial vectors and demonstrating strict
   finite-population, importance-weighted, variance-adapted Bernoulli, and Extended Nice variance
   behavior (`n = 2`, `l = ![2, 2]`, `N = 4`, `τ = 2` giving `1 / 3` versus
   `niceSamplingParam 2 2 = 0`).

## Main declarations

* **Nice sampling**: `PaperLib.Optimization.niceSamplingPMF`,
  `PaperLib.Optimization.niceSampling`, `PaperLib.Optimization.niceSamplingParam`,
  `PaperLib.Optimization.niceSamplingParam_nonneg`,
  `PaperLib.Optimization.niceSamplingParam_le_one`,
  `PaperLib.Optimization.isSamplingSupport_niceSampling`,
  `PaperLib.Optimization.samplingCardinality_niceSampling_eq`,
  `PaperLib.Optimization.integral_niceSampling_eq`,
  `PaperLib.Optimization.integral_norm_sub_niceSampling_sq_eq`,
  `PaperLib.Optimization.isWeightedABSampling_niceSampling`.
* **Importance & Uniform With Replacement**: `PaperLib.Optimization.importanceDrawPMF`,
  `PaperLib.Optimization.importanceSamplingMeasure`,
  `PaperLib.Optimization.importanceSampling`,
  `PaperLib.Optimization.importanceSamplingActiveSet`,
  `PaperLib.Optimization.isSamplingSupport_importanceSampling`,
  `PaperLib.Optimization.card_importanceSamplingActiveSet_le`,
  `PaperLib.Optimization.samplingCardinality_importanceSampling_le`,
  `PaperLib.Optimization.integral_importanceSampling_eq`,
  `PaperLib.Optimization.integral_norm_sub_importanceSampling_sq_eq`,
  `PaperLib.Optimization.isWeightedABSampling_importanceSampling`,
  `PaperLib.Optimization.card_importanceSamplingActiveSet_one`,
  `PaperLib.Optimization.samplingCardinality_importanceSampling_one`,
  `PaperLib.Optimization.integral_norm_sub_importanceSampling_one_sq_eq`,
  `PaperLib.Optimization.isWeightedABSampling_importanceSampling_one`,
  `PaperLib.Optimization.uniformWithReplacementSampling`,
  `PaperLib.Optimization.uniformWithReplacementMeasure`,
  `PaperLib.Optimization.uniformWithReplacementSampling_eq_importanceSampling`,
  `PaperLib.Optimization.isSamplingSupport_uniformWithReplacementSampling`,
  `PaperLib.Optimization.samplingCardinality_uniformWithReplacement_le`,
  `PaperLib.Optimization.integral_norm_sub_uniformWithReplacement_sq_eq`,
  `PaperLib.Optimization.isWeightedABSampling_uniformWithReplacementSampling`.
* **Independent (Bernoulli) sampling**: `PaperLib.Optimization.independentSamplingMeasure`,
  `PaperLib.Optimization.independentSampling`,
  `PaperLib.Optimization.independentSamplingActiveSet`,
  `PaperLib.Optimization.isSamplingSupport_independentSampling`,
  `PaperLib.Optimization.card_independentSamplingActiveSet_le`,
  `PaperLib.Optimization.samplingCardinality_independentSampling_eq`,
  `PaperLib.Optimization.integral_independentSampling_eq`,
  `PaperLib.Optimization.integral_norm_sub_independentSampling_sq_eq`,
  `PaperLib.Optimization.isWeightedABSampling_independentSampling`,
  `PaperLib.Optimization.isWeightedABSampling_independentSampling_uniform`.
* **Extended Nice sampling**: `PaperLib.Optimization.ExtendedNiceIndex`,
  `PaperLib.Optimization.extendedNiceTotal`, `PaperLib.Optimization.extendedNiceWeights`,
  `PaperLib.Optimization.extendedNiceSamplingPMF`,
  `PaperLib.Optimization.extendedNiceSampling`, `PaperLib.Optimization.extendedNiceActiveSet`,
  `PaperLib.Optimization.isPosSimplexWeights_extendedNiceWeights`,
  `PaperLib.Optimization.isSamplingSupport_extendedNiceSampling`,
  `PaperLib.Optimization.card_extendedNiceActiveSet_le`,
  `PaperLib.Optimization.samplingCardinality_extendedNiceSampling_le`,
  `PaperLib.Optimization.integral_extendedNiceSampling_eq`,
  `PaperLib.Optimization.integral_norm_sub_extendedNiceSampling_sq_eq`,
  `PaperLib.Optimization.isWeightedABSampling_extendedNiceSampling`.
* **Witnesses**: `PaperLib.Optimization.exists_nontrivial_niceSampling_strict_fpc`,
  `PaperLib.Optimization.exists_nontrivial_importanceSampling_strict`,
  `PaperLib.Optimization.exists_nontrivial_independentSampling_strict`,
  `PaperLib.Optimization.exists_nontrivial_extendedNiceSampling_two_by_two`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace PaperLib.Optimization

/-! ### Helper lemmas for uniform `PMF` over fixed-size subsets and finite product measures -/

private lemma integral_uniformSubsetPMF {α E : Type*} [Fintype α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (τ : ℕ) (μ : PMF {S : Finset α // S.card = τ})
    (hμ : ∀ S, μ S = (Nat.choose (Finset.univ : Finset α).card τ : ℝ≥0∞)⁻¹)
    (f : Finset α → E) :
    ∫ S : {S : Finset α // S.card = τ}, f S.1 ∂μ.toMeasure =
      (Nat.choose (Finset.univ : Finset α).card τ : ℝ)⁻¹ •
        ∑ B ∈ (Finset.univ : Finset α).powersetCard τ, f B := by
  classical
  rw [PMF.integral_eq_sum]
  have hterm : ∀ S : {S : Finset α // S.card = τ},
      (μ S).toReal • f S.1 =
        (Nat.choose (Finset.univ : Finset α).card τ : ℝ)⁻¹ • f S.1 := fun S ↦ by
    rw [hμ S, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp_rw [hterm, ← Finset.smul_sum]
  congr 1
  have hsub : ∑ S : {S : Finset α // S.card = τ}, f S.1 =
      ∑ B ∈ (Finset.univ : Finset (Finset α)).filter (fun B ↦ B.card = τ), f B :=
    (Finset.sum_subtype ((Finset.univ : Finset (Finset α)).filter (fun B ↦ B.card = τ))
      (fun B ↦ by simp) f).symm
  rw [hsub, Finset.univ_filter_card_eq]

/-! ### 1. Nice sampling (`τ`-Nice) -/

section NiceSampling

/-- Uniform probability mass function over `τ`-element subsets `{S : Finset (Fin n) // S.card = τ}`
for `1 ≤ τ ≤ n`. -/
def niceSamplingPMF (n τ : ℕ) (_hτ1 : 1 ≤ τ) (hτn : τ ≤ n) :
    PMF {S : Finset (Fin n) // S.card = τ} :=
  PMF.ofFintype (fun _ ↦ (Nat.choose n τ : ℝ≥0∞)⁻¹) <| by
    have hpos : 0 < Nat.choose n τ := Nat.choose_pos hτn
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset_len, Fintype.card_fin,
      nsmul_eq_mul, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 hpos.ne')
        (ENNReal.natCast_ne_top _)]

/-- Defining formula for `PaperLib.Optimization.niceSamplingPMF`. -/
theorem niceSamplingPMF_def (n τ : ℕ) (hτ1 : 1 ≤ τ) (hτn : τ ≤ n) :
    niceSamplingPMF n τ hτ1 hτn =
      PMF.ofFintype (fun _ ↦ (Nat.choose n τ : ℝ≥0∞)⁻¹) (by
        have hpos : 0 < Nat.choose n τ := Nat.choose_pos hτn
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset_len, Fintype.card_fin,
          nsmul_eq_mul, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 hpos.ne')
            (ENNReal.natCast_ne_top _)]) := by rfl

/-- Pointwise mass evaluation of `PaperLib.Optimization.niceSamplingPMF`. -/
@[simp, grind =]
theorem niceSamplingPMF_apply (n τ : ℕ) (hτ1 : 1 ≤ τ) (hτn : τ ≤ n)
    (B : {S : Finset (Fin n) // S.card = τ}) :
    niceSamplingPMF n τ hτ1 hτn B = (Nat.choose n τ : ℝ≥0∞)⁻¹ := by rfl

/-- `τ`-Nice mini-batch estimator `B ↦ ProbabilityTheory.miniBatchAvg a B.1`. -/
def niceSampling {H : Type*} [AddCommMonoid H] [Module ℝ H] (n τ : ℕ)
    (B : {S : Finset (Fin n) // S.card = τ}) (a : Fin n → H) : H :=
  ProbabilityTheory.miniBatchAvg a B.1

/-- Defining formula for `PaperLib.Optimization.niceSampling`. -/
theorem niceSampling_def {H : Type*} [AddCommMonoid H] [Module ℝ H] (n τ : ℕ) :
    niceSampling (H := H) n τ = fun B a ↦ ProbabilityTheory.miniBatchAvg a B.1 := by rfl

/-- Evaluation of `PaperLib.Optimization.niceSampling`. -/
@[simp, grind =]
theorem niceSampling_apply {H : Type*} [AddCommMonoid H] [Module ℝ H] (n τ : ℕ)
    (B : {S : Finset (Fin n) // S.card = τ}) (a : Fin n → H) :
    niceSampling n τ B a = ProbabilityTheory.miniBatchAvg a B.1 := by rfl

/-- Finite-population variance parameter `(n - τ) / (τ * (n - 1))` (and `0` for `n ≤ 1`) for
`τ`-Nice sampling. -/
def niceSamplingParam (n τ : ℕ) : ℝ :=
  if n ≤ 1 then 0 else ((n : ℝ) - (τ : ℝ)) / ((τ : ℝ) * ((n : ℝ) - 1))

/-- Defining formula for `PaperLib.Optimization.niceSamplingParam`. -/
theorem niceSamplingParam_def (n τ : ℕ) :
    niceSamplingParam n τ =
      if n ≤ 1 then 0 else ((n : ℝ) - (τ : ℝ)) / ((τ : ℝ) * ((n : ℝ) - 1)) := by rfl

/-- For `n ≤ 1`, `PaperLib.Optimization.niceSamplingParam n τ` vanishes. -/
@[simp, grind =]
theorem niceSamplingParam_of_le_one {n τ : ℕ} (hn : n ≤ 1) :
    niceSamplingParam n τ = 0 := by
  simp [niceSamplingParam_def, hn]

/-- For full-batch `τ = n`, `PaperLib.Optimization.niceSamplingParam n n` vanishes. -/
@[simp, grind =]
theorem niceSamplingParam_self (n : ℕ) :
    niceSamplingParam n n = 0 := by
  rw [niceSamplingParam_def]
  split_ifs <;> simp

/-- For `2 ≤ n`, `PaperLib.Optimization.niceSamplingParam n τ` equals
`((n : ℝ) - (τ : ℝ)) / ((τ : ℝ) * ((n : ℝ) - 1))`. -/
theorem niceSamplingParam_of_two_le {n τ : ℕ} (hn : 2 ≤ n) :
    niceSamplingParam n τ = ((n : ℝ) - (τ : ℝ)) / ((τ : ℝ) * ((n : ℝ) - 1)) := by
  rw [niceSamplingParam_def, ite_eq_right (by omega)]

/-- Nonnegativity of `PaperLib.Optimization.niceSamplingParam n τ` for `1 ≤ τ ≤ n`. -/
theorem niceSamplingParam_nonneg {n τ : ℕ} (hτ1 : 1 ≤ τ) (hτn : τ ≤ n) :
    0 ≤ niceSamplingParam n τ := by
  rw [niceSamplingParam_def]
  split_ifs with hn
  · exact le_rfl
  · have hnum : 0 ≤ (n : ℝ) - (τ : ℝ) := sub_nonneg.2 (Nat.cast_le.2 hτn)
    have hτ_pos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.2 hτ1
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
      linarith
    exact div_nonneg hnum (mul_pos hτ_pos hn1_pos).le

/-- Upper bound `PaperLib.Optimization.niceSamplingParam n τ ≤ 1` for `1 ≤ τ`. -/
theorem niceSamplingParam_le_one {n τ : ℕ} (hτ1 : 1 ≤ τ) :
    niceSamplingParam n τ ≤ 1 := by
  rw [niceSamplingParam_def]
  split_ifs with hn
  · exact zero_le_one
  · have hτ_pos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.2 hτ1
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
      linarith
    rw [div_le_one (mul_pos hτ_pos hn1_pos)]
    have hn_le : (n : ℝ) ≤ (τ : ℝ) * (n : ℝ) := by
      have h1 : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ1
      nlinarith
    linarith

/-- Support characterization for `PaperLib.Optimization.niceSampling`: `niceSampling n τ B a`
depends only on coordinates `i ∈ B.1`. -/
theorem isSamplingSupport_niceSampling {H : Type*} [AddCommMonoid H] [Module ℝ H] (n τ : ℕ) :
    IsSamplingSupport (niceSampling (H := H) n τ) Subtype.val := by
  rw [isSamplingSupport_iff]
  intro B a b hab
  simp only [niceSampling_apply, ProbabilityTheory.miniBatchAvg_def]
  exact congrArg _ (Finset.sum_congr rfl hab)

/-- Exact expected active-set cardinality `τ` for `PaperLib.Optimization.niceSampling`. -/
theorem samplingCardinality_niceSampling_eq (n τ : ℕ) (hτ1 : 1 ≤ τ) (hτn : τ ≤ n) :
    samplingCardinality (niceSamplingPMF n τ hτ1 hτn).toMeasure
      (Subtype.val : {S : Finset (Fin n) // S.card = τ} → Finset (Fin n)) = τ := by
  rw [samplingCardinality_def]
  have hpt : (fun B : {S : Finset (Fin n) // S.card = τ} ↦ ((B.1.card : ℕ) : ℝ)) =
      fun _ ↦ (τ : ℝ) := funext fun B ↦ by rw [B.2]
  rw [hpt, integral_const, probReal_univ, one_smul]

/-- Unbiasedness of `PaperLib.Optimization.niceSampling` under
`PaperLib.Optimization.niceSamplingPMF`. -/
theorem integral_niceSampling_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (n τ : ℕ) (hτ1 : 1 ≤ τ) (hτn : τ ≤ n) (a : Fin n → H) :
    ∫ B, niceSampling n τ B a ∂(niceSamplingPMF n τ hτ1 hτn).toMeasure =
      (n : ℝ)⁻¹ • ∑ i : Fin n, a i := by
  have h := integral_uniformSubsetPMF τ (niceSamplingPMF n τ hτ1 hτn)
    (fun B ↦ by simp) (ProbabilityTheory.miniBatchAvg a)
  simp only [niceSampling_apply] at h ⊢
  rw [h, ProbabilityTheory.miniBatchAvg_powersetCard_eq hτ1 (by simpa using hτn) a,
    ProbabilityTheory.miniBatchAvg_def, Finset.card_univ, Fintype.card_fin]

/-- Exact variance equality for `PaperLib.Optimization.niceSampling` under
`PaperLib.Optimization.niceSamplingPMF` with `A = B = niceSamplingParam n τ` and
`w = uniformSimplexWeights n`. -/
theorem integral_norm_sub_niceSampling_sq_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (n τ : ℕ) (hτ1 : 1 ≤ τ) (hτn : τ ≤ n)
    (a : Fin n → H) :
    ∫ B, ‖niceSampling n τ B a - (n : ℝ)⁻¹ • ∑ i : Fin n, a i‖ ^ 2
      ∂(niceSamplingPMF n τ hτ1 hτn).toMeasure =
      niceSamplingParam n τ *
        ((n : ℝ)⁻¹ * ∑ i : Fin n, ((n : ℝ) * uniformSimplexWeights n i)⁻¹ * ‖a i‖ ^ 2) -
      niceSamplingParam n τ * ‖(n : ℝ)⁻¹ • ∑ i : Fin n, a i‖ ^ 2 := by
  have hn : 0 < n := lt_of_lt_of_le hτ1 hτn
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hbar : ProbabilityTheory.miniBatchAvg a (Finset.univ : Finset (Fin n)) =
      (n : ℝ)⁻¹ • ∑ i : Fin n, a i := by
    rw [ProbabilityTheory.miniBatchAvg_def, Finset.card_univ, Fintype.card_fin]
  have h := integral_uniformSubsetPMF τ (niceSamplingPMF n τ hτ1 hτn)
    (fun B ↦ by simp)
    (fun B ↦ ‖ProbabilityTheory.miniBatchAvg a B - (n : ℝ)⁻¹ • ∑ i : Fin n, a i‖ ^ 2)
  simp only [niceSampling_apply, smul_eq_mul] at h ⊢
  rw [h]
  simp_rw [← hbar]
  rcases le_or_gt n 1 with hn1 | hn2
  · have hn_eq : n = 1 := by omega
    have hτ_eq : τ = 1 := by omega
    subst hn_eq hτ_eq
    have hsum0 : ∑ B ∈ (Finset.univ : Finset (Fin 1)).powersetCard 1,
        ‖ProbabilityTheory.miniBatchAvg a B -
          ProbabilityTheory.miniBatchAvg a Finset.univ‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun B hB ↦ ?_
      obtain ⟨hBsub, hBcard⟩ := Finset.mem_powersetCard.1 hB
      rw [Finset.eq_of_subset_of_card_le hBsub (by simp [hBcard]), sub_self, norm_zero,
        sq_eq_zero_iff.2 rfl]
    rw [hsum0, mul_zero, niceSamplingParam_of_le_one le_rfl, zero_mul, zero_mul, sub_zero]
  · rw [ProbabilityTheory.inv_choose_mul_sum_powersetCard_norm_miniBatchAvg_sub_sq_eq
      hτ1 (by simpa using hτn) (by simp; omega) a,
      ProbabilityTheory.sum_norm_sub_miniBatchAvg_sq_eq]
    simp only [Finset.card_univ, Fintype.card_fin]
    have hwt : ∀ i : Fin n, ((n : ℝ) * uniformSimplexWeights n i)⁻¹ = 1 := fun i ↦ by
      rw [uniformSimplexWeights_apply, mul_inv_cancel₀ hnR, inv_one]
    simp_rw [hwt, one_mul, hbar]
    rw [niceSamplingParam_of_two_le (by omega), mul_comm ((n : ℝ) - 1) (τ : ℝ)]
    have hsplit : (n : ℝ)⁻¹ * ((∑ i : Fin n, ‖a i‖ ^ 2) -
        (n : ℝ) * ‖(n : ℝ)⁻¹ • ∑ i : Fin n, a i‖ ^ 2) =
        (n : ℝ)⁻¹ * (∑ i : Fin n, ‖a i‖ ^ 2) - ‖(n : ℝ)⁻¹ • ∑ i : Fin n, a i‖ ^ 2 := by
      rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hnR, one_mul]
    rw [hsplit, mul_sub]

/-- `PaperLib.Optimization.niceSampling` is a Weighted `(A, B)` sampling with
`A = B = niceSamplingParam n τ` and `w = uniformSimplexWeights n`. -/
theorem isWeightedABSampling_niceSampling {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (n τ : ℕ) (hτ1 : 1 ≤ τ) (hτn : τ ≤ n) :
    IsWeightedABSampling (niceSamplingPMF n τ hτ1 hτn).toMeasure (niceSampling (H := H) n τ)
      (niceSamplingParam n τ) (niceSamplingParam n τ) (uniformSimplexWeights n) := by
  have hn : 0 < n := lt_of_lt_of_le hτ1 hτn
  rw [isWeightedABSampling_iff]
  refine ⟨niceSamplingParam_nonneg hτ1 hτn, niceSamplingParam_nonneg hτ1 hτn,
    isPosSimplexWeights_uniformSimplexWeights hn, ?_, fun _ ↦ MemLp.of_discrete,
    integral_niceSampling_eq n τ hτ1 hτn,
    fun a ↦ (integral_norm_sub_niceSampling_sq_eq n τ hτ1 hτn a).le⟩
  intro B
  rw [niceSampling_def]
  simp only [ProbabilityTheory.miniBatchAvg_def]
  fun_prop

end NiceSampling

/-! ### 2. Importance sampling (`τ`-draw with replacement) and Uniform With Replacement -/

section ImportanceSampling

/-- Single-draw probability mass function on `Fin n` for positive simplex weights `q`. -/
def importanceDrawPMF {n : ℕ} (q : Fin n → ℝ) (hq : IsPosSimplexWeights q) : PMF (Fin n) :=
  PMF.ofFintype (fun i ↦ ENNReal.ofReal (q i)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hq.nonneg i), hq.sum_eq, ENNReal.ofReal_one]

/-- Defining formula for `PaperLib.Optimization.importanceDrawPMF`. -/
theorem importanceDrawPMF_def {n : ℕ} (q : Fin n → ℝ) (hq : IsPosSimplexWeights q) :
    importanceDrawPMF q hq =
      PMF.ofFintype (fun i ↦ ENNReal.ofReal (q i)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hq.nonneg i), hq.sum_eq,
          ENNReal.ofReal_one]) := by rfl

/-- Pointwise mass evaluation of `PaperLib.Optimization.importanceDrawPMF`. -/
@[simp, grind =]
theorem importanceDrawPMF_apply {n : ℕ} (q : Fin n → ℝ) (hq : IsPosSimplexWeights q) (i : Fin n) :
    importanceDrawPMF q hq i = ENNReal.ofReal (q i) := by rfl

/-- Product probability measure on `Fin τ → Fin n` for `τ` i.i.d. draws from
`PaperLib.Optimization.importanceDrawPMF q hq`. -/
def importanceSamplingMeasure {n : ℕ} (τ : ℕ) (q : Fin n → ℝ) (hq : IsPosSimplexWeights q) :
    Measure (Fin τ → Fin n) :=
  Measure.pi (fun _ ↦ (importanceDrawPMF q hq).toMeasure)

/-- Defining formula for `PaperLib.Optimization.importanceSamplingMeasure`. -/
theorem importanceSamplingMeasure_def {n : ℕ} (τ : ℕ) (q : Fin n → ℝ)
    (hq : IsPosSimplexWeights q) :
    importanceSamplingMeasure τ q hq =
      Measure.pi (fun _ ↦ (importanceDrawPMF q hq).toMeasure) := by rfl

/-- `PaperLib.Optimization.importanceSamplingMeasure` is a probability measure. -/
instance instIsProbabilityMeasureImportanceSamplingMeasure {n : ℕ} (τ : ℕ) (q : Fin n → ℝ)
    (hq : IsPosSimplexWeights q) :
    IsProbabilityMeasure (importanceSamplingMeasure τ q hq) := by
  rw [importanceSamplingMeasure_def]
  infer_instance

/-- `τ`-draw importance sampling estimator with replacement. -/
def importanceSampling {H : Type*} [AddCommMonoid H] [Module ℝ H] {n τ : ℕ}
    (q : Fin n → ℝ) (ξ : Fin τ → Fin n) (a : Fin n → H) : H :=
  (τ : ℝ)⁻¹ • ∑ r : Fin τ, ((n : ℝ) * q (ξ r))⁻¹ • a (ξ r)

/-- Defining formula for `PaperLib.Optimization.importanceSampling`. -/
theorem importanceSampling_def {H : Type*} [AddCommMonoid H] [Module ℝ H] {n τ : ℕ}
    (q : Fin n → ℝ) :
    importanceSampling (H := H) (τ := τ) q =
      fun ξ a ↦ (τ : ℝ)⁻¹ • ∑ r : Fin τ, ((n : ℝ) * q (ξ r))⁻¹ • a (ξ r) := by rfl

/-- Evaluation of `PaperLib.Optimization.importanceSampling`. -/
@[simp, grind =]
theorem importanceSampling_apply {H : Type*} [AddCommMonoid H] [Module ℝ H] {n τ : ℕ}
    (q : Fin n → ℝ) (ξ : Fin τ → Fin n) (a : Fin n → H) :
    importanceSampling q ξ a =
      (τ : ℝ)⁻¹ • ∑ r : Fin τ, ((n : ℝ) * q (ξ r))⁻¹ • a (ξ r) := by rfl

/-- Active index set `{ξ 0, ..., ξ (τ - 1)}` queried by a `τ`-draw sample `ξ : Fin τ → Fin n`. -/
def importanceSamplingActiveSet {n τ : ℕ} (ξ : Fin τ → Fin n) : Finset (Fin n) :=
  Finset.univ.image ξ

/-- Defining formula for `PaperLib.Optimization.importanceSamplingActiveSet`. -/
theorem importanceSamplingActiveSet_def {n τ : ℕ} (ξ : Fin τ → Fin n) :
    importanceSamplingActiveSet ξ = Finset.univ.image ξ := by rfl

/-- Membership characterization for `PaperLib.Optimization.importanceSamplingActiveSet`. -/
@[grind =]
theorem mem_importanceSamplingActiveSet_iff {n τ : ℕ} (ξ : Fin τ → Fin n) (i : Fin n) :
    i ∈ importanceSamplingActiveSet ξ ↔ ∃ r : Fin τ, ξ r = i := by
  simp [importanceSamplingActiveSet_def]

/-- Support characterization for `PaperLib.Optimization.importanceSampling`:
`importanceSampling q ξ a` depends only on coordinates `i ∈ importanceSamplingActiveSet ξ`. -/
theorem isSamplingSupport_importanceSampling {H : Type*} [AddCommMonoid H] [Module ℝ H]
    {n τ : ℕ} (q : Fin n → ℝ) :
    IsSamplingSupport (importanceSampling (H := H) (τ := τ) q) importanceSamplingActiveSet := by
  rw [isSamplingSupport_iff]
  intro ξ a b hab
  simp only [importanceSampling_apply]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [hab (ξ r) ((mem_importanceSamplingActiveSet_iff ξ (ξ r)).2 ⟨r, rfl⟩)]

/-- Deterministic active-set cardinality bound `(importanceSamplingActiveSet ξ).card ≤ min τ n`. -/
theorem card_importanceSamplingActiveSet_le {n τ : ℕ} (ξ : Fin τ → Fin n) :
    (importanceSamplingActiveSet ξ).card ≤ min τ n := by
  rw [importanceSamplingActiveSet_def]
  exact le_min (Finset.card_image_le.trans_eq (by simp))
    ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))

/-- Expected active-set cardinality bound for `PaperLib.Optimization.importanceSampling`. -/
theorem samplingCardinality_importanceSampling_le {n : ℕ} (τ : ℕ) (q : Fin n → ℝ)
    (hq : IsPosSimplexWeights q) :
    samplingCardinality (importanceSamplingMeasure τ q hq) importanceSamplingActiveSet ≤
      min τ n := by
  refine samplingCardinality_le_of_ae (importanceSamplingMeasure τ q hq)
    importanceSamplingActiveSet (Eventually.of_forall fun ξ ↦ ?_)
  exact_mod_cast card_importanceSamplingActiveSet_le ξ

private lemma integral_importanceDraw_single {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {n : ℕ} (q : Fin n → ℝ)
    (hq : IsPosSimplexWeights q) (a : Fin n → H) :
    ∫ i : Fin n, ((n : ℝ) * q i)⁻¹ • a i ∂(importanceDrawPMF q hq).toMeasure =
      (n : ℝ)⁻¹ • ∑ i : Fin n, a i := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hq.pos_card
  rw [PMF.integral_eq_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hqi : 0 < q i := hq.pos i
  rw [importanceDrawPMF_apply, ENNReal.toReal_ofReal hqi.le, smul_smul]
  congr 1
  field_simp [hn_pos.ne', hqi.ne']

/-- Unbiasedness of `PaperLib.Optimization.importanceSampling` for `1 ≤ τ`. -/
theorem integral_importanceSampling_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {n τ : ℕ} (hτ : 1 ≤ τ) (q : Fin n → ℝ)
    (hq : IsPosSimplexWeights q) (a : Fin n → H) :
    ∫ ξ, importanceSampling q ξ a ∂(importanceSamplingMeasure τ q hq) =
      (n : ℝ)⁻¹ • ∑ i : Fin n, a i := by
  have hτ_pos : (0 : ℝ) < τ := Nat.cast_pos.2 hτ
  simp only [importanceSampling_apply]
  rw [integral_smul, integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  have heval : ∀ r : Fin τ,
      (∫ ξ : Fin τ → Fin n, ((n : ℝ) * q (ξ r))⁻¹ • a (ξ r)
        ∂(importanceSamplingMeasure τ q hq)) = (n : ℝ)⁻¹ • ∑ i : Fin n, a i := fun r ↦ by
    rw [importanceSamplingMeasure_def]
    exact (integral_comp_eval (X := fun _ : Fin τ ↦ Fin n)
      (f := fun i : Fin n ↦ ((n : ℝ) * q i)⁻¹ • a i)
      (MemLp.of_discrete (p := 2)).aestronglyMeasurable).trans
      (integral_importanceDraw_single q hq a)
  simp_rw [heval]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, inv_mul_cancel₀ hτ_pos.ne', one_smul]

/-- Exact variance equality for `PaperLib.Optimization.importanceSampling` for `1 ≤ τ` with
`A = B = (τ : ℝ)⁻¹` and `w = q`. -/
theorem integral_norm_sub_importanceSampling_sq_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {n τ : ℕ} (hτ : 1 ≤ τ) (q : Fin n → ℝ)
    (hq : IsPosSimplexWeights q) (a : Fin n → H) :
    ∫ ξ, ‖importanceSampling q ξ a - (n : ℝ)⁻¹ • ∑ i : Fin n, a i‖ ^ 2
      ∂(importanceSamplingMeasure τ q hq) =
      (τ : ℝ)⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n, ((n : ℝ) * q i)⁻¹ * ‖a i‖ ^ 2) -
        (τ : ℝ)⁻¹ * ‖(n : ℝ)⁻¹ • ∑ i : Fin n, a i‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hq.pos_card
  have hτ_pos : (0 : ℝ) < τ := Nat.cast_pos.2 hτ
  let ν : Measure (Fin n) := (importanceDrawPMF q hq).toMeasure
  let Z : Fin n → H := fun i ↦ ((n : ℝ) * q i)⁻¹ • a i
  let Y : Fin n → H := fun i ↦ Z i - (n : ℝ)⁻¹ • ∑ j : Fin n, a j
  have hZ_mem : MemLp Z 2 ν := MemLp.of_discrete
  have hZ_mean : ∫ i, Z i ∂ν = (n : ℝ)⁻¹ • ∑ j : Fin n, a j :=
    integral_importanceDraw_single q hq a
  have hY_zero : ∫ i, Y i ∂ν = 0 := by
    rw [integral_sub (hZ_mem.integrable one_le_two) (integrable_const _), hZ_mean,
      integral_const, probReal_univ, one_smul, sub_self]
  have hsub_pt : ∀ ξ : Fin τ → Fin n,
      importanceSampling q ξ a - (n : ℝ)⁻¹ • ∑ j : Fin n, a j =
        (τ : ℝ)⁻¹ • ∑ r : Fin τ, Y (ξ r) := fun ξ ↦ by
    have habar_sum : (τ : ℝ)⁻¹ • ∑ _r : Fin τ, (n : ℝ)⁻¹ • ∑ j : Fin n, a j =
        (n : ℝ)⁻¹ • ∑ j : Fin n, a j := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_smul, inv_mul_cancel₀ hτ_pos.ne', one_smul]
    simp only [importanceSampling_apply, Y, Z, Finset.sum_sub_distrib, smul_sub, habar_sum]
  simp_rw [hsub_pt]
  rw [importanceSamplingMeasure_def,
    PaperLib.ProbabilityTheory.integral_pi_smul_sum_norm_sq (fun _ : Fin τ ↦ ν) (τ : ℝ)⁻¹
      (fun _ ↦ MemLp.of_discrete) (fun _ ↦ hY_zero)]
  have hvar_single : ∫ i : Fin n, ‖Y i‖ ^ 2 ∂ν =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ((n : ℝ) * q i)⁻¹ * ‖a i‖ ^ 2 -
        ‖(n : ℝ)⁻¹ • ∑ j : Fin n, a j‖ ^ 2 := by
    have h2 := PaperLib.ProbabilityTheory.integral_norm_sq_eq_variance_add_norm_sq hZ_mem
    rw [hZ_mean] at h2
    have hZ_sq : ∫ i : Fin n, ‖Z i‖ ^ 2 ∂ν =
        (n : ℝ)⁻¹ * ∑ i : Fin n, ((n : ℝ) * q i)⁻¹ * ‖a i‖ ^ 2 := by
      rw [PMF.integral_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hqi : 0 < q i := hq.pos i
      rw [importanceDrawPMF_apply, ENNReal.toReal_ofReal hqi.le, smul_eq_mul]
      simp only [Z, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (mul_pos hn_pos hqi).le),
        mul_pow]
      field_simp [hn_pos.ne', hqi.ne']
    linarith
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hvar_single]
  field_simp [hτ_pos.ne']

/-- `PaperLib.Optimization.importanceSampling` is a Weighted `(A, B)` sampling with
`A = B = (τ : ℝ)⁻¹` and `w = q` whenever `1 ≤ τ`. -/
theorem isWeightedABSampling_importanceSampling {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {n τ : ℕ} (hτ : 1 ≤ τ) (q : Fin n → ℝ)
    (hq : IsPosSimplexWeights q) :
    IsWeightedABSampling (importanceSamplingMeasure τ q hq) (importanceSampling (H := H) q)
      (τ : ℝ)⁻¹ (τ : ℝ)⁻¹ q := by
  rw [isWeightedABSampling_iff]
  refine ⟨inv_nonneg.2 (Nat.cast_nonneg τ), inv_nonneg.2 (Nat.cast_nonneg τ), hq, ?_,
    fun _ ↦ MemLp.of_discrete, integral_importanceSampling_eq hτ q hq,
    fun a ↦ (integral_norm_sub_importanceSampling_sq_eq hτ q hq a).le⟩
  intro ξ
  rw [importanceSampling_def]
  fun_prop

/-- Single-draw (`τ = 1`) importance sampling has active-set cardinality `1` everywhere. -/
@[simp]
theorem card_importanceSamplingActiveSet_one {n : ℕ} (ξ : Fin 1 → Fin n) :
    (importanceSamplingActiveSet ξ).card = 1 := by
  rw [importanceSamplingActiveSet_def, show (Finset.univ : Finset (Fin 1)) = {0} from rfl,
    Finset.image_singleton, Finset.card_singleton]

/-- Expected active-set cardinality of single-draw (`τ = 1`) importance sampling equals `1`. -/
theorem samplingCardinality_importanceSampling_one {n : ℕ} (q : Fin n → ℝ)
    (hq : IsPosSimplexWeights q) :
    samplingCardinality (importanceSamplingMeasure 1 q hq) importanceSamplingActiveSet = 1 := by
  rw [samplingCardinality_def]
  simp_rw [card_importanceSamplingActiveSet_one, Nat.cast_one]
  rw [integral_const, probReal_univ, one_smul]

/-- Exact variance equality for single-draw (`τ = 1`) importance sampling. -/
theorem integral_norm_sub_importanceSampling_one_sq_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {n : ℕ} (q : Fin n → ℝ)
    (hq : IsPosSimplexWeights q) (a : Fin n → H) :
    ∫ ξ, ‖importanceSampling q ξ a - (n : ℝ)⁻¹ • ∑ i : Fin n, a i‖ ^ 2
      ∂(importanceSamplingMeasure 1 q hq) =
      ((n : ℝ)⁻¹ * ∑ i : Fin n, ((n : ℝ) * q i)⁻¹ * ‖a i‖ ^ 2) -
        ‖(n : ℝ)⁻¹ • ∑ i : Fin n, a i‖ ^ 2 := by
  simpa using integral_norm_sub_importanceSampling_sq_eq (τ := 1) le_rfl q hq a

/-- Single-draw (`τ = 1`) importance sampling belongs to `IsWeightedABSampling` with `A = B = 1`
and `w = q`. -/
theorem isWeightedABSampling_importanceSampling_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {n : ℕ} (q : Fin n → ℝ)
    (hq : IsPosSimplexWeights q) :
    IsWeightedABSampling (importanceSamplingMeasure 1 q hq) (importanceSampling (H := H) q)
      1 1 q := by
  simpa using isWeightedABSampling_importanceSampling (H := H) (τ := 1) le_rfl q hq

/-- Uniform-with-replacement `τ`-draw estimator `(τ : ℝ)⁻¹ • ∑ r : Fin τ, a (ξ r)`. -/
def uniformWithReplacementSampling {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (n τ : ℕ) (ξ : Fin τ → Fin n) (a : Fin n → H) : H :=
  (τ : ℝ)⁻¹ • ∑ r : Fin τ, a (ξ r)

/-- Defining formula for `PaperLib.Optimization.uniformWithReplacementSampling`. -/
theorem uniformWithReplacementSampling_def {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (n τ : ℕ) :
    uniformWithReplacementSampling (H := H) n τ =
      fun ξ a ↦ (τ : ℝ)⁻¹ • ∑ r : Fin τ, a (ξ r) := by rfl

/-- Evaluation of `PaperLib.Optimization.uniformWithReplacementSampling`. -/
@[simp, grind =]
theorem uniformWithReplacementSampling_apply {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (n τ : ℕ) (ξ : Fin τ → Fin n) (a : Fin n → H) :
    uniformWithReplacementSampling n τ ξ a = (τ : ℝ)⁻¹ • ∑ r : Fin τ, a (ξ r) := by rfl

/-- Product probability measure on `Fin τ → Fin n` for `τ` i.i.d. uniform draws on `Fin n`. -/
@[expose]
def uniformWithReplacementMeasure (n τ : ℕ) (hn : 0 < n) : Measure (Fin τ → Fin n) :=
  importanceSamplingMeasure τ (uniformSimplexWeights n)
    (isPosSimplexWeights_uniformSimplexWeights hn)

/-- Defining formula for `PaperLib.Optimization.uniformWithReplacementMeasure`. -/
theorem uniformWithReplacementMeasure_def (n τ : ℕ) (hn : 0 < n) :
    uniformWithReplacementMeasure n τ hn =
      importanceSamplingMeasure τ (uniformSimplexWeights n)
        (isPosSimplexWeights_uniformSimplexWeights hn) := by rfl

/-- For `0 < n`, `PaperLib.Optimization.uniformWithReplacementSampling` coincides pointwise with
`PaperLib.Optimization.importanceSampling (uniformSimplexWeights n)`. -/
theorem uniformWithReplacementSampling_eq_importanceSampling {H : Type*} [AddCommMonoid H]
    [Module ℝ H] {n τ : ℕ} (hn : 0 < n) (ξ : Fin τ → Fin n) (a : Fin n → H) :
    uniformWithReplacementSampling n τ ξ a =
      importanceSampling (uniformSimplexWeights n) ξ a := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  simp only [uniformWithReplacementSampling_apply, importanceSampling_apply,
    uniformSimplexWeights_apply, mul_inv_cancel₀ hnR, inv_one, one_smul]

/-- Support characterization for `PaperLib.Optimization.uniformWithReplacementSampling`. -/
theorem isSamplingSupport_uniformWithReplacementSampling {H : Type*} [AddCommMonoid H]
    [Module ℝ H] (n τ : ℕ) :
    IsSamplingSupport (uniformWithReplacementSampling (H := H) n τ)
      importanceSamplingActiveSet := by
  rw [isSamplingSupport_iff]
  intro ξ a b hab
  simp only [uniformWithReplacementSampling_apply]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [hab (ξ r) ((mem_importanceSamplingActiveSet_iff ξ (ξ r)).2 ⟨r, rfl⟩)]

/-- Expected active-set cardinality bound for
`PaperLib.Optimization.uniformWithReplacementSampling`. -/
theorem samplingCardinality_uniformWithReplacement_le (n τ : ℕ) (hn : 0 < n) :
    samplingCardinality (uniformWithReplacementMeasure n τ hn) importanceSamplingActiveSet ≤
      min τ n :=
  samplingCardinality_importanceSampling_le τ (uniformSimplexWeights n)
    (isPosSimplexWeights_uniformSimplexWeights hn)

/-- Exact variance equality for `PaperLib.Optimization.uniformWithReplacementSampling`
(`0 < n`, `1 ≤ τ`). -/
theorem integral_norm_sub_uniformWithReplacement_sq_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {n τ : ℕ} (hn : 0 < n) (hτ : 1 ≤ τ)
    (a : Fin n → H) :
    ∫ ξ, ‖uniformWithReplacementSampling n τ ξ a - (n : ℝ)⁻¹ • ∑ i : Fin n, a i‖ ^ 2
      ∂(uniformWithReplacementMeasure n τ hn) =
      (τ : ℝ)⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n,
        ((n : ℝ) * uniformSimplexWeights n i)⁻¹ * ‖a i‖ ^ 2) -
      (τ : ℝ)⁻¹ * ‖(n : ℝ)⁻¹ • ∑ i : Fin n, a i‖ ^ 2 := by
  simp_rw [uniformWithReplacementSampling_eq_importanceSampling hn]
  exact integral_norm_sub_importanceSampling_sq_eq hτ (uniformSimplexWeights n)
    (isPosSimplexWeights_uniformSimplexWeights hn) a

/-- `PaperLib.Optimization.uniformWithReplacementSampling` is a Weighted `(A, B)` sampling with
`A = B = (τ : ℝ)⁻¹` and `w = uniformSimplexWeights n` (`0 < n`, `1 ≤ τ`). -/
theorem isWeightedABSampling_uniformWithReplacementSampling {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {n τ : ℕ} (hn : 0 < n) (hτ : 1 ≤ τ) :
    IsWeightedABSampling (uniformWithReplacementMeasure n τ hn)
      (uniformWithReplacementSampling (H := H) n τ) (τ : ℝ)⁻¹ (τ : ℝ)⁻¹
      (uniformSimplexWeights n) := by
  have h := isWeightedABSampling_importanceSampling (H := H) hτ (uniformSimplexWeights n)
    (isPosSimplexWeights_uniformSimplexWeights hn)
  have hfn : (uniformWithReplacementSampling (H := H) n τ) =
      importanceSampling (uniformSimplexWeights n) := by
    ext ξ a
    exact uniformWithReplacementSampling_eq_importanceSampling hn ξ a
  rwa [hfn]

end ImportanceSampling

/-! ### 3. Independent (Bernoulli) sampling -/

section IndependentSampling

/-- Product Bernoulli measure on `Fin n → Bool` with coordinate inclusion probabilities `p i`. -/
def independentSamplingMeasure {n : ℕ} (p : Fin n → ℝ)
    (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i ≤ 1) : Measure (Fin n → Bool) :=
  Measure.pi (fun i ↦
    ProbabilityTheory.bernoulliMeasure true false ⟨p i, (hp0 i).le, hp1 i⟩)

/-- Defining formula for `PaperLib.Optimization.independentSamplingMeasure`. -/
theorem independentSamplingMeasure_def {n : ℕ} (p : Fin n → ℝ)
    (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i ≤ 1) :
    independentSamplingMeasure p hp0 hp1 =
      Measure.pi (fun i ↦
        ProbabilityTheory.bernoulliMeasure true false ⟨p i, (hp0 i).le, hp1 i⟩) := by rfl

/-- `PaperLib.Optimization.independentSamplingMeasure` is a probability measure. -/
instance instIsProbabilityMeasureIndependentSamplingMeasure {n : ℕ} (p : Fin n → ℝ)
    (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i ≤ 1) :
    IsProbabilityMeasure (independentSamplingMeasure p hp0 hp1) := by
  rw [independentSamplingMeasure_def]
  infer_instance

/-- Independent Bernoulli coordinate-inclusion gradient estimator. -/
def independentSampling {H : Type*} [AddCommMonoid H] [Module ℝ H] {n : ℕ}
    (p : Fin n → ℝ) (χ : Fin n → Bool) (a : Fin n → H) : H :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, (if χ i then (p i)⁻¹ else 0) • a i

/-- Defining formula for `PaperLib.Optimization.independentSampling`. -/
theorem independentSampling_def {H : Type*} [AddCommMonoid H] [Module ℝ H] {n : ℕ}
    (p : Fin n → ℝ) :
    independentSampling (H := H) p =
      fun χ a ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, (if χ i then (p i)⁻¹ else 0) • a i := by rfl

/-- Evaluation of `PaperLib.Optimization.independentSampling`. -/
@[simp, grind =]
theorem independentSampling_apply {H : Type*} [AddCommMonoid H] [Module ℝ H] {n : ℕ}
    (p : Fin n → ℝ) (χ : Fin n → Bool) (a : Fin n → H) :
    independentSampling p χ a =
      (n : ℝ)⁻¹ • ∑ i : Fin n, (if χ i then (p i)⁻¹ else 0) • a i := by rfl

/-- Active coordinate set `{i : Fin n | χ i = true}` for independent Bernoulli sampling. -/
def independentSamplingActiveSet {n : ℕ} (χ : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ χ i)

/-- Defining formula for `PaperLib.Optimization.independentSamplingActiveSet`. -/
theorem independentSamplingActiveSet_def {n : ℕ} (χ : Fin n → Bool) :
    independentSamplingActiveSet χ = Finset.univ.filter (fun i ↦ χ i) := by rfl

/-- Membership characterization for `PaperLib.Optimization.independentSamplingActiveSet`. -/
@[simp, grind =]
theorem mem_independentSamplingActiveSet_iff {n : ℕ} (χ : Fin n → Bool) (i : Fin n) :
    i ∈ independentSamplingActiveSet χ ↔ χ i = true := by
  simp [independentSamplingActiveSet_def]

/-- Support characterization for `PaperLib.Optimization.independentSampling`. -/
theorem isSamplingSupport_independentSampling {H : Type*} [AddCommMonoid H] [Module ℝ H]
    {n : ℕ} (p : Fin n → ℝ) :
    IsSamplingSupport (independentSampling (H := H) p) independentSamplingActiveSet := by
  rw [isSamplingSupport_iff]
  intro χ a b hab
  simp only [independentSampling_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : χ i = true
  · simp only [hi, ↓reduceIte]
    rw [hab i ((mem_independentSamplingActiveSet_iff χ i).2 hi)]
  · have hfalse : χ i = false := Bool.eq_false_iff.2 hi
    simp [hfalse]

/-- Deterministic active-set cardinality bound `(independentSamplingActiveSet χ).card ≤ n`. -/
theorem card_independentSamplingActiveSet_le {n : ℕ} (χ : Fin n → Bool) :
    (independentSamplingActiveSet χ).card ≤ n := by
  rw [independentSamplingActiveSet_def]
  exact (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin n)

/-- Exact expected active-set cardinality `∑ i, p i` for
`PaperLib.Optimization.independentSampling`. -/
theorem samplingCardinality_independentSampling_eq {n : ℕ} (p : Fin n → ℝ)
    (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i ≤ 1) :
    samplingCardinality (independentSamplingMeasure p hp0 hp1) independentSamplingActiveSet =
      ∑ i : Fin n, p i := by
  rw [samplingCardinality_def]
  have hcard : ∀ χ : Fin n → Bool,
      ((independentSamplingActiveSet χ).card : ℝ) =
        ∑ i : Fin n, if χ i then (1 : ℝ) else 0 := fun χ ↦ by
    rw [independentSamplingActiveSet_def, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  simp_rw [hcard]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [independentSamplingMeasure_def]
  refine (integral_comp_eval (X := fun _ : Fin n ↦ Bool)
    (f := fun b : Bool ↦ if b then (1 : ℝ) else 0)
    (MemLp.of_discrete (p := 2)).aestronglyMeasurable).trans ?_
  rw [ProbabilityTheory.integral_bernoulliMeasure]
  simp

/-- Unbiasedness of `PaperLib.Optimization.independentSampling` under
`PaperLib.Optimization.independentSamplingMeasure`. -/
theorem integral_independentSampling_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {n : ℕ} (p : Fin n → ℝ)
    (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i ≤ 1) (a : Fin n → H) :
    ∫ χ, independentSampling p χ a ∂(independentSamplingMeasure p hp0 hp1) =
      (n : ℝ)⁻¹ • ∑ i : Fin n, a i := by
  simp only [independentSampling_apply]
  rw [integral_smul, integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [independentSamplingMeasure_def]
  refine (integral_comp_eval (X := fun _ : Fin n ↦ Bool)
    (f := fun b : Bool ↦ (if b then (p i)⁻¹ else 0) • a i)
    (MemLp.of_discrete (p := 2)).aestronglyMeasurable).trans ?_
  rw [ProbabilityTheory.integral_bernoulliMeasure]
  simp only [↓reduceIte, Bool.false_eq_true, zero_smul, smul_zero, add_zero, smul_smul]
  rw [mul_inv_cancel₀ (hp0 i).ne', one_smul]

/-- Exact variance equality for `PaperLib.Optimization.independentSampling` under
`PaperLib.Optimization.independentSamplingMeasure`. -/
theorem integral_norm_sub_independentSampling_sq_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {n : ℕ} (p : Fin n → ℝ)
    (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i ≤ 1) (a : Fin n → H) :
    ∫ χ, ‖independentSampling p χ a - (n : ℝ)⁻¹ • ∑ i : Fin n, a i‖ ^ 2
      ∂(independentSamplingMeasure p hp0 hp1) =
      (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ((1 - p i) / p i) * ‖a i‖ ^ 2 := by
  let μi : Fin n → Measure Bool := fun i ↦
    ProbabilityTheory.bernoulliMeasure true false ⟨p i, (hp0 i).le, hp1 i⟩
  let Y : ∀ i : Fin n, Bool → H := fun i b ↦ ((if b then (p i)⁻¹ else 0) - 1) • a i
  have hY_zero : ∀ i : Fin n, ∫ b : Bool, Y i b ∂(μi i) = 0 := fun i ↦ by
    rw [ProbabilityTheory.integral_bernoulliMeasure]
    simp only [Y, ↓reduceIte, Bool.false_eq_true, zero_sub, smul_smul, ← add_smul]
    have hcoeff : p i * ((p i)⁻¹ - 1) + (1 - p i) * (-1) = 0 := by
      have hpi : p i ≠ 0 := (hp0 i).ne'
      field_simp [hpi]
      ring
    rw [hcoeff, zero_smul]
  have hsub_pt : ∀ χ : Fin n → Bool,
      independentSampling p χ a - (n : ℝ)⁻¹ • ∑ i : Fin n, a i =
        (n : ℝ)⁻¹ • ∑ i : Fin n, Y i (χ i) := fun χ ↦ by
    simp only [independentSampling_apply, Y, sub_smul, one_smul, Finset.sum_sub_distrib, smul_sub]
  simp_rw [hsub_pt]
  rw [independentSamplingMeasure_def,
    PaperLib.ProbabilityTheory.integral_pi_smul_sum_norm_sq μi (n : ℝ)⁻¹
      (fun _ ↦ MemLp.of_discrete) hY_zero]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have htrue : ‖Y i true‖ ^ 2 = ((p i)⁻¹ - 1) ^ 2 * ‖a i‖ ^ 2 := by
    simp [Y, norm_smul, Real.norm_eq_abs, mul_pow]
  have hfalse : ‖Y i false‖ ^ 2 = ‖a i‖ ^ 2 := by simp [Y]
  rw [ProbabilityTheory.integral_bernoulliMeasure, smul_eq_mul, smul_eq_mul, htrue, hfalse]
  have hpi : p i ≠ 0 := (hp0 i).ne'
  field_simp [hpi]
  ring

/-- `PaperLib.Optimization.independentSampling` belongs to `IsWeightedABSampling` with exact
equality under variance-adapted simplex weights when `0 < p i < 1` for all `i` (`0 < n`). -/
theorem isWeightedABSampling_independentSampling {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {n : ℕ} (hn : 0 < n) (p : Fin n → ℝ)
    (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1) :
    IsWeightedABSampling (independentSamplingMeasure p hp0 (fun i ↦ (hp1 i).le))
      (independentSampling (H := H) p) (∑ i : Fin n, p i / (1 - p i))⁻¹ 0
      (fun i ↦ (p i / (1 - p i)) / ∑ j : Fin n, p j / (1 - p j)) := by
  let S : ℝ := ∑ j : Fin n, p j / (1 - p j)
  have hterm_pos : ∀ i : Fin n, 0 < p i / (1 - p i) :=
    fun i ↦ div_pos (hp0 i) (sub_pos.2 (hp1 i))
  have hS_pos : 0 < S :=
    lt_of_lt_of_le (hterm_pos ⟨0, hn⟩)
      (Finset.single_le_sum (fun j _ ↦ (hterm_pos j).le) (Finset.mem_univ (⟨0, hn⟩ : Fin n)))
  have hw_pos : IsPosSimplexWeights (fun i ↦ (p i / (1 - p i)) / S) := by
    rw [isPosSimplexWeights_iff]
    refine ⟨fun i ↦ div_pos (hterm_pos i) hS_pos, ?_⟩
    rw [← Finset.sum_div]
    exact div_self hS_pos.ne'
  rw [isWeightedABSampling_iff]
  refine ⟨inv_nonneg.2 hS_pos.le, le_rfl, hw_pos, ?_, fun _ ↦ MemLp.of_discrete,
    integral_independentSampling_eq p hp0 (fun i ↦ (hp1 i).le), fun a ↦ ?_⟩
  · intro χ
    rw [independentSampling_def]
    fun_prop
  · rw [integral_norm_sub_independentSampling_sq_eq p hp0 (fun i ↦ (hp1 i).le) a,
      zero_mul, sub_zero, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    have hpi : p i ≠ 0 := (hp0 i).ne'
    have h1pi : 1 - p i ≠ 0 := (sub_pos.2 (hp1 i)).ne'
    change (n : ℝ)⁻¹ ^ 2 * (((1 - p i) / p i) * ‖a i‖ ^ 2) =
      S⁻¹ * ((n : ℝ)⁻¹ * (((n : ℝ) * ((p i / (1 - p i)) / S))⁻¹ * ‖a i‖ ^ 2))
    field_simp [hnR, hS_pos.ne', hpi, h1pi]

/-- `PaperLib.Optimization.independentSampling` belongs to `IsWeightedABSampling` with uniform
simplex weights `uniformSimplexWeights n`, `A = Finset.univ.sup' _ (fun i ↦ (1 - p i) / p i)`, and
`B = 0` whenever `0 < p i ≤ 1` for all `i` (`0 < n`). -/
theorem isWeightedABSampling_independentSampling_uniform {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {n : ℕ} (hn : 0 < n) (p : Fin n → ℝ)
    (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i ≤ 1) :
    IsWeightedABSampling (independentSamplingMeasure p hp0 hp1)
      (independentSampling (H := H) p)
      (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ (1 - p i) / p i))
      0 (uniformSimplexWeights n) := by
  let A : ℝ := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ (1 - p i) / p i)
  have hA_nonneg : 0 ≤ A :=
    (div_nonneg (sub_nonneg.2 (hp1 ⟨0, hn⟩)) (hp0 ⟨0, hn⟩).le).trans
      (Finset.le_sup' (fun i : Fin n ↦ (1 - p i) / p i) (Finset.mem_univ ⟨0, hn⟩))
  rw [isWeightedABSampling_iff]
  refine ⟨hA_nonneg, le_rfl, isPosSimplexWeights_uniformSimplexWeights hn, ?_,
    fun _ ↦ MemLp.of_discrete, integral_independentSampling_eq p hp0 hp1, fun a ↦ ?_⟩
  · intro χ
    rw [independentSampling_def]
    fun_prop
  · rw [integral_norm_sub_independentSampling_sq_eq p hp0 hp1 a, zero_mul, sub_zero]
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    have hsum_le : ∑ i : Fin n, ((1 - p i) / p i) * ‖a i‖ ^ 2 ≤
        A * ∑ i : Fin n, ‖a i‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
        (Finset.le_sup' (fun j : Fin n ↦ (1 - p j) / p j) (Finset.mem_univ i)) (sq_nonneg _)
    have hwt : ∀ i : Fin n, ((n : ℝ) * uniformSimplexWeights n i)⁻¹ = 1 := fun i ↦ by
      rw [uniformSimplexWeights_apply, mul_inv_cancel₀ hnR, inv_one]
    simp_rw [hwt, one_mul]
    have hinv_le : (n : ℝ)⁻¹ ^ 2 ≤ (n : ℝ)⁻¹ := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hpos : (0 : ℝ) < (n : ℝ) := by positivity
      rw [sq]
      exact mul_le_of_le_one_right (inv_nonneg.2 hpos.le) (inv_le_one_of_one_le₀ hn1)
    have hRHS_nn : 0 ≤ A * ∑ i : Fin n, ‖a i‖ ^ 2 :=
      mul_nonneg hA_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    calc (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ((1 - p i) / p i) * ‖a i‖ ^ 2
        ≤ (n : ℝ)⁻¹ ^ 2 * (A * ∑ i : Fin n, ‖a i‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
      _ ≤ (n : ℝ)⁻¹ * (A * ∑ i : Fin n, ‖a i‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hinv_le hRHS_nn
      _ = A * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖a i‖ ^ 2) := by ring

end IndependentSampling

/-! ### 4. Extended Nice sampling -/

section ExtendedNiceSampling

/-- Replicated index type `(i : Fin n) × Fin (l i)` partitioning `N = ∑ i, l i` items into `n`
blocks of respective sizes `l i`. -/
abbrev ExtendedNiceIndex {n : ℕ} (l : Fin n → ℕ) : Type :=
  (i : Fin n) × Fin (l i)

/-- Total replicated population size `N = ∑ i : Fin n, l i` for Extended Nice sampling. -/
def extendedNiceTotal {n : ℕ} (l : Fin n → ℕ) : ℕ :=
  ∑ i : Fin n, l i

/-- Defining formula for `PaperLib.Optimization.extendedNiceTotal`. -/
theorem extendedNiceTotal_def {n : ℕ} (l : Fin n → ℕ) :
    extendedNiceTotal l = ∑ i : Fin n, l i := by rfl

/-- Cardinality of `PaperLib.Optimization.ExtendedNiceIndex l` equals
`PaperLib.Optimization.extendedNiceTotal l`. -/
theorem card_extendedNiceIndex {n : ℕ} (l : Fin n → ℕ) :
    Fintype.card (ExtendedNiceIndex l) = extendedNiceTotal l := by
  simp [extendedNiceTotal_def]

/-- Block-proportional simplex weights `i ↦ (l i : ℝ) / (extendedNiceTotal l : ℝ)` for Extended
Nice sampling. -/
def extendedNiceWeights {n : ℕ} (l : Fin n → ℕ) (i : Fin n) : ℝ :=
  (l i : ℝ) / (extendedNiceTotal l : ℝ)

/-- Defining formula for `PaperLib.Optimization.extendedNiceWeights`. -/
theorem extendedNiceWeights_def {n : ℕ} (l : Fin n → ℕ) :
    extendedNiceWeights l = fun i ↦ (l i : ℝ) / (extendedNiceTotal l : ℝ) := by rfl

/-- Evaluation of `PaperLib.Optimization.extendedNiceWeights`. -/
@[simp, grind =]
theorem extendedNiceWeights_apply {n : ℕ} (l : Fin n → ℕ) (i : Fin n) :
    extendedNiceWeights l i = (l i : ℝ) / (extendedNiceTotal l : ℝ) := by rfl

/-- Block-proportional weights `PaperLib.Optimization.extendedNiceWeights l` form positive simplex
weights whenever `0 < n` and `∀ i, 1 ≤ l i`. -/
theorem isPosSimplexWeights_extendedNiceWeights {n : ℕ} (hn : 0 < n)
    {l : Fin n → ℕ} (hl : ∀ i, 1 ≤ l i) :
    IsPosSimplexWeights (extendedNiceWeights l) := by
  have hN_pos : 0 < extendedNiceTotal l :=
    lt_of_lt_of_le (hl ⟨0, hn⟩)
      (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (l j)) (Finset.mem_univ (⟨0, hn⟩ : Fin n)))
  have hN_posR : (0 : ℝ) < (extendedNiceTotal l : ℝ) := Nat.cast_pos.2 hN_pos
  rw [isPosSimplexWeights_iff]
  refine ⟨fun i ↦ div_pos (Nat.cast_pos.2 (hl i)) hN_posR, ?_⟩
  simp_rw [extendedNiceWeights_apply, ← Finset.sum_div, ← Nat.cast_sum, ← extendedNiceTotal_def]
  exact div_self hN_posR.ne'

/-- Uniform probability mass function over `τ`-element subsets of
`PaperLib.Optimization.ExtendedNiceIndex l` for `1 ≤ τ ≤ extendedNiceTotal l`. -/
def extendedNiceSamplingPMF {n : ℕ} (l : Fin n → ℕ) (τ : ℕ)
    (_hτ1 : 1 ≤ τ) (hτN : τ ≤ extendedNiceTotal l) :
    PMF {S : Finset (ExtendedNiceIndex l) // S.card = τ} :=
  PMF.ofFintype (fun _ ↦ (Nat.choose (extendedNiceTotal l) τ : ℝ≥0∞)⁻¹) <| by
    have hpos : 0 < Nat.choose (extendedNiceTotal l) τ := Nat.choose_pos hτN
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset_len, card_extendedNiceIndex,
      nsmul_eq_mul, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 hpos.ne')
        (ENNReal.natCast_ne_top _)]

/-- Defining formula for `PaperLib.Optimization.extendedNiceSamplingPMF`. -/
theorem extendedNiceSamplingPMF_def {n : ℕ} (l : Fin n → ℕ) (τ : ℕ)
    (hτ1 : 1 ≤ τ) (hτN : τ ≤ extendedNiceTotal l) :
    extendedNiceSamplingPMF l τ hτ1 hτN =
      PMF.ofFintype (fun _ ↦ (Nat.choose (extendedNiceTotal l) τ : ℝ≥0∞)⁻¹) (by
        have hpos : 0 < Nat.choose (extendedNiceTotal l) τ := Nat.choose_pos hτN
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset_len, card_extendedNiceIndex,
          nsmul_eq_mul, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 hpos.ne')
            (ENNReal.natCast_ne_top _)]) := by rfl

/-- Pointwise mass evaluation of `PaperLib.Optimization.extendedNiceSamplingPMF`. -/
@[simp, grind =]
theorem extendedNiceSamplingPMF_apply {n : ℕ} (l : Fin n → ℕ) (τ : ℕ)
    (hτ1 : 1 ≤ τ) (hτN : τ ≤ extendedNiceTotal l)
    (S : {S : Finset (ExtendedNiceIndex l) // S.card = τ}) :
    extendedNiceSamplingPMF l τ hτ1 hτN S =
      (Nat.choose (extendedNiceTotal l) τ : ℝ≥0∞)⁻¹ := by rfl

/-- Extended Nice gradient estimator on `{S : Finset (ExtendedNiceIndex l) // S.card = τ}`. -/
def extendedNiceSampling {H : Type*} [AddCommMonoid H] [Module ℝ H] {n : ℕ}
    (l : Fin n → ℕ) (τ : ℕ) (S : {S : Finset (ExtendedNiceIndex l) // S.card = τ})
    (a : Fin n → H) : H :=
  (n : ℝ)⁻¹ • ∑ i : Fin n,
    ((extendedNiceTotal l : ℝ) / ((τ : ℝ) * (l i : ℝ)) *
      ((S.1.filter (fun e ↦ e.1 = i)).card : ℝ)) • a i

/-- Defining formula for `PaperLib.Optimization.extendedNiceSampling`. -/
theorem extendedNiceSampling_def {H : Type*} [AddCommMonoid H] [Module ℝ H] {n : ℕ}
    (l : Fin n → ℕ) (τ : ℕ) :
    extendedNiceSampling (H := H) l τ = fun S a ↦
      (n : ℝ)⁻¹ • ∑ i : Fin n,
        ((extendedNiceTotal l : ℝ) / ((τ : ℝ) * (l i : ℝ)) *
          ((S.1.filter (fun e ↦ e.1 = i)).card : ℝ)) • a i := by rfl

/-- Evaluation of `PaperLib.Optimization.extendedNiceSampling`. -/
@[simp, grind =]
theorem extendedNiceSampling_apply {H : Type*} [AddCommMonoid H] [Module ℝ H] {n : ℕ}
    (l : Fin n → ℕ) (τ : ℕ) (S : {S : Finset (ExtendedNiceIndex l) // S.card = τ})
    (a : Fin n → H) :
    extendedNiceSampling l τ S a =
      (n : ℝ)⁻¹ • ∑ i : Fin n,
        ((extendedNiceTotal l : ℝ) / ((τ : ℝ) * (l i : ℝ)) *
          ((S.1.filter (fun e ↦ e.1 = i)).card : ℝ)) • a i := by rfl

/-- Active outer index set `{i : Fin n | ∃ e ∈ S.1, e.1 = i}` for Extended Nice sampling. -/
def extendedNiceActiveSet {n τ : ℕ} {l : Fin n → ℕ}
    (S : {S : Finset (ExtendedNiceIndex l) // S.card = τ}) : Finset (Fin n) :=
  S.1.image Sigma.fst

/-- Defining formula for `PaperLib.Optimization.extendedNiceActiveSet`. -/
theorem extendedNiceActiveSet_def {n τ : ℕ} {l : Fin n → ℕ}
    (S : {S : Finset (ExtendedNiceIndex l) // S.card = τ}) :
    extendedNiceActiveSet S = S.1.image Sigma.fst := by rfl

/-- Membership characterization for `PaperLib.Optimization.extendedNiceActiveSet`. -/
@[simp, grind =]
theorem mem_extendedNiceActiveSet_iff {n τ : ℕ} {l : Fin n → ℕ}
    (S : {S : Finset (ExtendedNiceIndex l) // S.card = τ}) (i : Fin n) :
    i ∈ extendedNiceActiveSet S ↔ 0 < (S.1.filter (fun e ↦ e.1 = i)).card := by
  simp [extendedNiceActiveSet_def, Finset.card_pos, Finset.Nonempty]

/-- Support characterization for `PaperLib.Optimization.extendedNiceSampling`:
`extendedNiceSampling l τ S a` depends only on coordinates `i ∈ extendedNiceActiveSet S`. -/
theorem isSamplingSupport_extendedNiceSampling {H : Type*} [AddCommMonoid H] [Module ℝ H]
    {n : ℕ} (l : Fin n → ℕ) (τ : ℕ) :
    IsSamplingSupport (extendedNiceSampling (H := H) l τ) extendedNiceActiveSet := by
  rw [isSamplingSupport_iff]
  intro S a b hab
  simp only [extendedNiceSampling_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hpos : 0 < (S.1.filter (fun e ↦ e.1 = i)).card
  · rw [hab i ((mem_extendedNiceActiveSet_iff S i).2 hpos)]
  · have hzero : (S.1.filter (fun e ↦ e.1 = i)).card = 0 := Nat.eq_zero_of_not_pos hpos
    simp [hzero]

/-- Deterministic active-set cardinality bound `(extendedNiceActiveSet S).card ≤ min τ n`. -/
theorem card_extendedNiceActiveSet_le {n τ : ℕ} {l : Fin n → ℕ}
    (S : {S : Finset (ExtendedNiceIndex l) // S.card = τ}) :
    (extendedNiceActiveSet S).card ≤ min τ n := by
  rw [extendedNiceActiveSet_def]
  exact le_min (Finset.card_image_le.trans_eq S.2)
    ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))

/-- Expected active-set cardinality bound for `PaperLib.Optimization.extendedNiceSampling`. -/
theorem samplingCardinality_extendedNiceSampling_le {n : ℕ} (l : Fin n → ℕ) (τ : ℕ)
    (hτ1 : 1 ≤ τ) (hτN : τ ≤ extendedNiceTotal l) :
    samplingCardinality (extendedNiceSamplingPMF l τ hτ1 hτN).toMeasure extendedNiceActiveSet ≤
      min τ n := by
  refine samplingCardinality_le_of_ae (extendedNiceSamplingPMF l τ hτ1 hτN).toMeasure
    extendedNiceActiveSet (Eventually.of_forall fun S ↦ ?_)
  exact_mod_cast card_extendedNiceActiveSet_le S

private def extendedNiceLift {H : Type*} [AddCommMonoid H] [Module ℝ H] {n : ℕ}
    (l : Fin n → ℕ) (a : Fin n → H) (e : ExtendedNiceIndex l) : H :=
  ((extendedNiceTotal l : ℝ) / ((n : ℝ) * (l e.1 : ℝ))) • a e.1

private lemma extendedNiceLift_miniBatchAvg_eq {H : Type*} [AddCommMonoid H] [Module ℝ H]
    {n : ℕ} (hn : 0 < n) (l : Fin n → ℕ) (hl : ∀ i, 1 ≤ l i) (τ : ℕ) (hτ1 : 1 ≤ τ)
    (S : {S : Finset (ExtendedNiceIndex l) // S.card = τ}) (a : Fin n → H) :
    ProbabilityTheory.miniBatchAvg (extendedNiceLift l a) S.1 =
      extendedNiceSampling l τ S a := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hτR : (τ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [ProbabilityTheory.miniBatchAvg_def, S.2, extendedNiceSampling_apply]
  have hpart : ∑ e ∈ S.1, extendedNiceLift l a e =
      ∑ i : Fin n, ∑ e ∈ S.1.filter (fun e ↦ e.1 = i), extendedNiceLift l a e :=
    (Finset.sum_fiberwise_of_maps_to (g := Sigma.fst)
      (fun e _ ↦ Finset.mem_univ e.1) (extendedNiceLift l a)).symm
  rw [hpart, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hli : 1 ≤ l i := hl i
  have hliR : (l i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hconst : ∑ e ∈ S.1.filter (fun e ↦ e.1 = i), extendedNiceLift l a e =
      ((S.1.filter (fun e ↦ e.1 = i)).card : ℝ) •
        (((extendedNiceTotal l : ℝ) / ((n : ℝ) * (l i : ℝ))) • a i) := by
    have hpt : ∀ e ∈ S.1.filter (fun e ↦ e.1 = i),
        extendedNiceLift l a e =
          ((extendedNiceTotal l : ℝ) / ((n : ℝ) * (l i : ℝ))) • a i := fun e he ↦ by
      have hei : e.1 = i := (Finset.mem_filter.1 he).2
      simp [extendedNiceLift, hei]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
  rw [hconst, smul_smul, smul_smul, smul_smul]
  congr 1
  field_simp [hnR, hτR, hliR]

private lemma extendedNiceLift_miniBatchAvg_univ {H : Type*} [AddCommMonoid H] [Module ℝ H]
    {n : ℕ} (hn : 0 < n) (l : Fin n → ℕ) (hl : ∀ i, 1 ≤ l i) (a : Fin n → H) :
    ProbabilityTheory.miniBatchAvg (extendedNiceLift l a)
      (Finset.univ : Finset (ExtendedNiceIndex l)) = (n : ℝ)⁻¹ • ∑ i : Fin n, a i := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hN_pos : 0 < extendedNiceTotal l :=
    lt_of_lt_of_le (hl ⟨0, hn⟩)
      (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (l j)) (Finset.mem_univ (⟨0, hn⟩ : Fin n)))
  have hNR : (extendedNiceTotal l : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN_pos.ne'
  rw [ProbabilityTheory.miniBatchAvg_def, Finset.card_univ, card_extendedNiceIndex]
  have hsigma : ∑ e : ExtendedNiceIndex l, extendedNiceLift l a e =
      ∑ i : Fin n, ∑ _j : Fin (l i),
        ((extendedNiceTotal l : ℝ) / ((n : ℝ) * (l i : ℝ))) • a i :=
    Fintype.sum_sigma _
  rw [hsigma, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hli : 1 ≤ l i := hl i
  have hliR : (l i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, smul_smul]
  congr 1
  field_simp [hnR, hNR, hliR]

/-- Unbiasedness of `PaperLib.Optimization.extendedNiceSampling` under
`PaperLib.Optimization.extendedNiceSamplingPMF`. -/
theorem integral_extendedNiceSampling_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {n : ℕ} (hn : 0 < n) (l : Fin n → ℕ)
    (hl : ∀ i, 1 ≤ l i) (τ : ℕ) (hτ1 : 1 ≤ τ) (hτN : τ ≤ extendedNiceTotal l)
    (a : Fin n → H) :
    ∫ S, extendedNiceSampling l τ S a ∂(extendedNiceSamplingPMF l τ hτ1 hτN).toMeasure =
      (n : ℝ)⁻¹ • ∑ i : Fin n, a i := by
  have hpt : ∀ S : {S : Finset (ExtendedNiceIndex l) // S.card = τ},
      extendedNiceSampling l τ S a =
        ProbabilityTheory.miniBatchAvg (extendedNiceLift l a) S.1 :=
    fun S ↦ (extendedNiceLift_miniBatchAvg_eq hn l hl τ hτ1 S a).symm
  simp_rw [hpt]
  have h := integral_uniformSubsetPMF τ (extendedNiceSamplingPMF l τ hτ1 hτN)
    (fun B ↦ by simp [extendedNiceTotal_def])
    (ProbabilityTheory.miniBatchAvg (extendedNiceLift l a))
  have hcard : (Finset.univ : Finset (ExtendedNiceIndex l)).card = extendedNiceTotal l := by
    simp [extendedNiceTotal_def]
  rw [h, ProbabilityTheory.miniBatchAvg_powersetCard_eq hτ1 (hcard ▸ hτN)
    (extendedNiceLift l a), extendedNiceLift_miniBatchAvg_univ hn l hl a]

/-- Exact variance equality for `PaperLib.Optimization.extendedNiceSampling` under
`PaperLib.Optimization.extendedNiceSamplingPMF` with
`A = B = niceSamplingParam (extendedNiceTotal l) τ` and `w = extendedNiceWeights l`. -/
theorem integral_norm_sub_extendedNiceSampling_sq_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n : ℕ} (hn : 0 < n) (l : Fin n → ℕ)
    (hl : ∀ i, 1 ≤ l i) (τ : ℕ) (hτ1 : 1 ≤ τ) (hτN : τ ≤ extendedNiceTotal l)
    (a : Fin n → H) :
    ∫ S, ‖extendedNiceSampling l τ S a - (n : ℝ)⁻¹ • ∑ i : Fin n, a i‖ ^ 2
      ∂(extendedNiceSamplingPMF l τ hτ1 hτN).toMeasure =
      niceSamplingParam (extendedNiceTotal l) τ *
        ((n : ℝ)⁻¹ * ∑ i : Fin n,
          ((n : ℝ) * extendedNiceWeights l i)⁻¹ * ‖a i‖ ^ 2) -
      niceSamplingParam (extendedNiceTotal l) τ * ‖(n : ℝ)⁻¹ • ∑ i : Fin n, a i‖ ^ 2 := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  set N : ℕ := extendedNiceTotal l
  have hN_pos : 0 < N :=
    lt_of_lt_of_le (hl ⟨0, hn⟩)
      (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (l j)) (Finset.mem_univ (⟨0, hn⟩ : Fin n)))
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN_pos.ne'
  have hbar : ProbabilityTheory.miniBatchAvg (extendedNiceLift l a)
      (Finset.univ : Finset (ExtendedNiceIndex l)) = (n : ℝ)⁻¹ • ∑ i : Fin n, a i :=
    extendedNiceLift_miniBatchAvg_univ hn l hl a
  have hpt : ∀ S : {S : Finset (ExtendedNiceIndex l) // S.card = τ},
      ‖extendedNiceSampling l τ S a - (n : ℝ)⁻¹ • ∑ i : Fin n, a i‖ ^ 2 =
        ‖ProbabilityTheory.miniBatchAvg (extendedNiceLift l a) S.1 -
          ProbabilityTheory.miniBatchAvg (extendedNiceLift l a) Finset.univ‖ ^ 2 := fun S ↦ by
    rw [extendedNiceLift_miniBatchAvg_eq hn l hl τ hτ1 S a, hbar]
  simp_rw [hpt]
  have h := integral_uniformSubsetPMF τ (extendedNiceSamplingPMF l τ hτ1 hτN)
    (fun B ↦ by simp [extendedNiceTotal_def])
    (fun B ↦ ‖ProbabilityTheory.miniBatchAvg (extendedNiceLift l a) B -
      ProbabilityTheory.miniBatchAvg (extendedNiceLift l a) Finset.univ‖ ^ 2)
  have hcard : (Finset.univ : Finset (ExtendedNiceIndex l)).card = N := by
    simp [N, extendedNiceTotal_def]
  simp only [smul_eq_mul, hcard] at h ⊢
  rw [h]
  rcases le_or_gt N 1 with hN1 | hN2
  · have hN_eq : N = 1 := by omega
    have hτ_eq : τ = 1 := by omega
    have hcard1 : (Finset.univ : Finset (ExtendedNiceIndex l)).card = 1 := hcard.trans hN_eq
    have hsum0 : ∑ B ∈ (Finset.univ : Finset (ExtendedNiceIndex l)).powersetCard τ,
        ‖ProbabilityTheory.miniBatchAvg (extendedNiceLift l a) B -
          ProbabilityTheory.miniBatchAvg (extendedNiceLift l a) Finset.univ‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun B hB ↦ ?_
      obtain ⟨hBsub, hBcard⟩ := Finset.mem_powersetCard.1 hB
      rw [Finset.eq_of_subset_of_card_le hBsub (by omega), sub_self, norm_zero,
        sq_eq_zero_iff.2 rfl]
    rw [hsum0, mul_zero, niceSamplingParam_of_le_one hN1, zero_mul, zero_mul, sub_zero]
  · rw [← hcard]
    rw [ProbabilityTheory.inv_choose_mul_sum_powersetCard_norm_miniBatchAvg_sub_sq_eq
      hτ1 (by rw [hcard]; exact hτN) (by rw [hcard]; omega) (extendedNiceLift l a),
      ProbabilityTheory.sum_norm_sub_miniBatchAvg_sq_eq, hcard]
    have hsum_sq : (N : ℝ)⁻¹ * ∑ e : ExtendedNiceIndex l, ‖extendedNiceLift l a e‖ ^ 2 =
        (n : ℝ)⁻¹ * ∑ i : Fin n, ((n : ℝ) * extendedNiceWeights l i)⁻¹ * ‖a i‖ ^ 2 := by
      have hsigma : ∑ e : ExtendedNiceIndex l, ‖extendedNiceLift l a e‖ ^ 2 =
          ∑ i : Fin n, ∑ _j : Fin (l i),
            ‖((N : ℝ) / ((n : ℝ) * (l i : ℝ))) • a i‖ ^ 2 :=
        Fintype.sum_sigma _
      rw [hsigma, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hli : 1 ≤ l i := hl i
      have hliR : (l i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, norm_smul,
        Real.norm_of_nonneg (by positivity), mul_pow, extendedNiceWeights_apply]
      change (N : ℝ)⁻¹ * ((l i : ℝ) * (((N : ℝ) / ((n : ℝ) * (l i : ℝ))) ^ 2 * ‖a i‖ ^ 2)) =
        (n : ℝ)⁻¹ * (((n : ℝ) * ((l i : ℝ) / (N : ℝ)))⁻¹ * ‖a i‖ ^ 2)
      field_simp [hnR, hNR, hliR]
    have hsplit : (N : ℝ)⁻¹ * ((∑ e : ExtendedNiceIndex l, ‖extendedNiceLift l a e‖ ^ 2) -
        (N : ℝ) * ‖ProbabilityTheory.miniBatchAvg (extendedNiceLift l a) Finset.univ‖ ^ 2) =
        (N : ℝ)⁻¹ * (∑ e : ExtendedNiceIndex l, ‖extendedNiceLift l a e‖ ^ 2) -
          ‖ProbabilityTheory.miniBatchAvg (extendedNiceLift l a) Finset.univ‖ ^ 2 := by
      rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hNR, one_mul]
    rw [hsplit, hsum_sq, hbar, niceSamplingParam_of_two_le (by omega),
      mul_comm ((N : ℝ) - 1) (τ : ℝ), mul_sub]

/-- `PaperLib.Optimization.extendedNiceSampling` is a Weighted `(A, B)` sampling with
`A = B = niceSamplingParam (extendedNiceTotal l) τ` and `w = extendedNiceWeights l`. -/
theorem isWeightedABSampling_extendedNiceSampling {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {n : ℕ} (hn : 0 < n) (l : Fin n → ℕ)
    (hl : ∀ i, 1 ≤ l i) (τ : ℕ) (hτ1 : 1 ≤ τ) (hτN : τ ≤ extendedNiceTotal l) :
    IsWeightedABSampling (extendedNiceSamplingPMF l τ hτ1 hτN).toMeasure
      (extendedNiceSampling (H := H) l τ) (niceSamplingParam (extendedNiceTotal l) τ)
      (niceSamplingParam (extendedNiceTotal l) τ) (extendedNiceWeights l) := by
  rw [isWeightedABSampling_iff]
  refine ⟨niceSamplingParam_nonneg hτ1 hτN, niceSamplingParam_nonneg hτ1 hτN,
    isPosSimplexWeights_extendedNiceWeights hn hl, ?_, fun _ ↦ MemLp.of_discrete,
    integral_extendedNiceSampling_eq hn l hl τ hτ1 hτN,
    fun a ↦ (integral_norm_sub_extendedNiceSampling_sq_eq hn l hl τ hτ1 hτN a).le⟩
  intro S
  rw [extendedNiceSampling_def]
  fun_prop

end ExtendedNiceSampling

/-! ### 5. Non-vacuity and sharpness witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private def planeVec (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]

private lemma norm_sq_planeVec (x y : ℝ) : ‖planeVec x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [planeVec, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma planeVec_add (x₁ y₁ x₂ y₂ : ℝ) :
    planeVec x₁ y₁ + planeVec x₂ y₂ = planeVec (x₁ + x₂) (y₁ + y₂) := by
  ext i; fin_cases i <;> simp [planeVec]

private lemma planeVec_smul (c x y : ℝ) :
    c • planeVec x y = planeVec (c * x) (c * y) := by
  ext i; fin_cases i <;> simp [planeVec]

/-- Nontrivial witness on `EuclideanSpace ℝ (Fin 2)` for Nice sampling (`n = 3, τ = 2`):
`IsWeightedABSampling` holds with `A = B = 1 / 4`, expected active-set cardinality `2`, and
strictly smaller variance parameter `1 / 4 < 1 / 2` than `2`-draw uniform sampling with
replacement. -/
theorem exists_nontrivial_niceSampling_strict_fpc :
    ∃ a : Fin 3 → EuclideanSpace ℝ (Fin 2),
      IsWeightedABSampling (niceSamplingPMF 3 2 (by omega) (by omega)).toMeasure
        (niceSampling (H := EuclideanSpace ℝ (Fin 2)) 3 2) (niceSamplingParam 3 2)
        (niceSamplingParam 3 2) (uniformSimplexWeights 3) ∧
      niceSamplingParam 3 2 = 1 / 4 ∧
      samplingCardinality (niceSamplingPMF 3 2 (by omega) (by omega)).toMeasure
        (Subtype.val : {S : Finset (Fin 3) // S.card = 2} → Finset (Fin 3)) = 2 ∧
      niceSamplingParam 3 2 < (2 : ℝ)⁻¹ ∧
      ∫ B, ‖niceSampling 3 2 B a - (3 : ℝ)⁻¹ • ∑ i : Fin 3, a i‖ ^ 2
        ∂(niceSamplingPMF 3 2 (by omega) (by omega)).toMeasure = 1 := by
  let a : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![planeVec 3 0, planeVec 0 3, planeVec 0 0]
  have hparam : niceSamplingParam 3 2 = 1 / 4 := by
    rw [niceSamplingParam_of_two_le (by omega)]; norm_num
  have havg : (3 : ℝ)⁻¹ • ∑ i : Fin 3, a i = planeVec 1 1 := by
    rw [Fin.sum_univ_three]; dsimp [a]; rw [planeVec_add, planeVec_add, planeVec_smul]; norm_num
  have hvar : ∫ B, ‖niceSampling 3 2 B a - (3 : ℝ)⁻¹ • ∑ i : Fin 3, a i‖ ^ 2
      ∂(niceSamplingPMF 3 2 (by omega) (by omega)).toMeasure = 1 := by
    have h0 := integral_norm_sub_niceSampling_sq_eq 3 2 (by omega) (by omega) a
    simp only [Nat.cast_ofNat] at h0
    rw [h0, hparam, havg, Fin.sum_univ_three]; dsimp [a]
    simp only [norm_sq_planeVec]; norm_num
  refine ⟨a, isWeightedABSampling_niceSampling 3 2 (by omega) (by omega), hparam, ?_, ?_, hvar⟩
  · simpa using samplingCardinality_niceSampling_eq 3 2 (by omega) (by omega)
  · rw [hparam]; norm_num

/-- Nontrivial witness on `EuclideanSpace ℝ (Fin 2)` comparing single-draw (`τ = 1`) importance
sampling with optimal weights `q = ![3 / 7, 4 / 7]` against uniform sampling with replacement on
`a = ![planeVec 3 0, planeVec 0 4]`: importance sampling attains exact variance `6`, strictly less
than the uniform-with-replacement variance `25 / 4`. -/
theorem exists_nontrivial_importanceSampling_strict :
    ∃ (q : Fin 2 → ℝ) (hq : IsPosSimplexWeights q) (a : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      IsWeightedABSampling (importanceSamplingMeasure 1 q hq)
        (importanceSampling (H := EuclideanSpace ℝ (Fin 2)) q) 1 1 q ∧
      IsWeightedABSampling (uniformWithReplacementMeasure 2 1 (by omega))
        (uniformWithReplacementSampling (H := EuclideanSpace ℝ (Fin 2)) 2 1) 1 1
        (uniformSimplexWeights 2) ∧
      samplingCardinality (importanceSamplingMeasure 1 q hq) importanceSamplingActiveSet = 1 ∧
      (∫ ξ, ‖importanceSampling q ξ a - (2 : ℝ)⁻¹ • ∑ i : Fin 2, a i‖ ^ 2
        ∂(importanceSamplingMeasure 1 q hq)) = 6 ∧
      (∫ ξ, ‖uniformWithReplacementSampling 2 1 ξ a - (2 : ℝ)⁻¹ • ∑ i : Fin 2, a i‖ ^ 2
        ∂(uniformWithReplacementMeasure 2 1 (by omega))) = 25 / 4 ∧
      (∫ ξ, ‖importanceSampling q ξ a - (2 : ℝ)⁻¹ • ∑ i : Fin 2, a i‖ ^ 2
        ∂(importanceSamplingMeasure 1 q hq)) <
        ∫ ξ, ‖uniformWithReplacementSampling 2 1 ξ a - (2 : ℝ)⁻¹ • ∑ i : Fin 2, a i‖ ^ 2
          ∂(uniformWithReplacementMeasure 2 1 (by omega)) := by
  let q : Fin 2 → ℝ := ![3 / 7, 4 / 7]
  have hq : IsPosSimplexWeights q := isPosSimplexWeights_iff.2
    ⟨fun i ↦ by fin_cases i <;> norm_num [q], by rw [Fin.sum_univ_two]; norm_num [q]⟩
  let a : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![planeVec 3 0, planeVec 0 4]
  have havg : (2 : ℝ)⁻¹ • ∑ i : Fin 2, a i = planeVec (3 / 2) 2 := by
    rw [Fin.sum_univ_two]; dsimp [a]; rw [planeVec_add, planeVec_smul]; norm_num
  have himp_var : ∫ ξ, ‖importanceSampling q ξ a - (2 : ℝ)⁻¹ • ∑ i : Fin 2, a i‖ ^ 2
      ∂(importanceSamplingMeasure 1 q hq) = 6 := by
    have h0 := integral_norm_sub_importanceSampling_one_sq_eq q hq a
    simp only [Nat.cast_ofNat] at h0
    rw [h0, havg, Fin.sum_univ_two]; dsimp [a, q]; simp only [norm_sq_planeVec]; norm_num
  have huwr_var :
      ∫ ξ, ‖uniformWithReplacementSampling 2 1 ξ a - (2 : ℝ)⁻¹ • ∑ i : Fin 2, a i‖ ^ 2
        ∂(uniformWithReplacementMeasure 2 1 (by omega)) = 25 / 4 := by
    have h0 :=
      integral_norm_sub_uniformWithReplacement_sq_eq (n := 2) (τ := 1) (by omega) le_rfl a
    simp only [Nat.cast_ofNat] at h0
    rw [h0, havg, Fin.sum_univ_two]; dsimp [a]
    simp only [norm_sq_planeVec]; norm_num
  have huwr_ab : IsWeightedABSampling (uniformWithReplacementMeasure 2 1 (by omega))
      (uniformWithReplacementSampling (H := EuclideanSpace ℝ (Fin 2)) 2 1) 1 1
      (uniformSimplexWeights 2) := by
    simpa using isWeightedABSampling_uniformWithReplacementSampling
      (H := EuclideanSpace ℝ (Fin 2)) (n := 2) (τ := 1) (by omega) le_rfl
  refine ⟨q, hq, a, isWeightedABSampling_importanceSampling_one q hq, huwr_ab,
    samplingCardinality_importanceSampling_one q hq, himp_var, huwr_var, ?_⟩
  rw [himp_var, huwr_var]; norm_num

/-- Nontrivial witness on `EuclideanSpace ℝ (Fin 2)` for Independent (Bernoulli) sampling with
`p = ![1 / 2, 2 / 3]` and `a = ![planeVec 3 0, planeVec 0 4]`: expected active-set cardinality is
`7 / 6`, exact variance is `17 / 4`, and the variance-adapted Weighted `(A, 0)` parameterization
(`A = 1 / 3`) strictly improves upon the uniform-weight bound (`A_unif = 1`, bound `25 / 2`). -/
theorem exists_nontrivial_independentSampling_strict :
    ∃ (p : Fin 2 → ℝ) (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1)
      (a : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      IsWeightedABSampling (independentSamplingMeasure p hp0 (fun i ↦ (hp1 i).le))
        (independentSampling (H := EuclideanSpace ℝ (Fin 2)) p)
        (∑ i : Fin 2, p i / (1 - p i))⁻¹ 0
        (fun i ↦ (p i / (1 - p i)) / ∑ j : Fin 2, p j / (1 - p j)) ∧
      IsWeightedABSampling (independentSamplingMeasure p hp0 (fun i ↦ (hp1 i).le))
        (independentSampling (H := EuclideanSpace ℝ (Fin 2)) p)
        (Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i ↦ (1 - p i) / p i))
        0 (uniformSimplexWeights 2) ∧
      samplingCardinality (independentSamplingMeasure p hp0 (fun i ↦ (hp1 i).le))
        independentSamplingActiveSet = 7 / 6 ∧
      (∑ i : Fin 2, p i / (1 - p i))⁻¹ = 1 / 3 ∧
      Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i ↦ (1 - p i) / p i) = 1 ∧
      (∫ χ, ‖independentSampling p χ a - (2 : ℝ)⁻¹ • ∑ i : Fin 2, a i‖ ^ 2
        ∂(independentSamplingMeasure p hp0 (fun i ↦ (hp1 i).le))) = 17 / 4 := by
  let p : Fin 2 → ℝ := ![1 / 2, 2 / 3]
  have hp0 : ∀ i, 0 < p i := fun i ↦ by fin_cases i <;> norm_num [p]
  have hp1 : ∀ i, p i < 1 := fun i ↦ by fin_cases i <;> norm_num [p]
  let a : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![planeVec 3 0, planeVec 0 4]
  have hcard : samplingCardinality (independentSamplingMeasure p hp0 (fun i ↦ (hp1 i).le))
      independentSamplingActiveSet = 7 / 6 := by
    rw [samplingCardinality_independentSampling_eq, Fin.sum_univ_two]; norm_num [p]
  have hA : (∑ i : Fin 2, p i / (1 - p i))⁻¹ = 1 / 3 := by
    rw [Fin.sum_univ_two]; norm_num [p]
  have hsup : Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (fun i ↦ (1 - p i) / p i) = 1 := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_; fin_cases i <;> norm_num [p]
    · have h0 : (1 - p 0) / p 0 ≤ Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          (fun i ↦ (1 - p i) / p i) :=
        Finset.le_sup' (fun i : Fin 2 ↦ (1 - p i) / p i) (Finset.mem_univ 0)
      norm_num [p] at h0; exact h0
  have hvar : ∫ χ, ‖independentSampling p χ a - (2 : ℝ)⁻¹ • ∑ i : Fin 2, a i‖ ^ 2
      ∂(independentSamplingMeasure p hp0 (fun i ↦ (hp1 i).le)) = 17 / 4 := by
    have h0 := integral_norm_sub_independentSampling_sq_eq p hp0 (fun i ↦ (hp1 i).le) a
    simp only [Nat.cast_ofNat] at h0
    rw [h0, Fin.sum_univ_two]; dsimp [a, p]; simp only [norm_sq_planeVec]; norm_num
  exact ⟨p, hp0, hp1, a,
    isWeightedABSampling_independentSampling (by omega) p hp0 hp1,
    isWeightedABSampling_independentSampling_uniform (by omega) p hp0 (fun i ↦ (hp1 i).le),
    hcard, hA, hsup, hvar⟩

/-- Nontrivial witness on `EuclideanSpace ℝ (Fin 2)` for Extended Nice sampling with `n = 2`,
`l = ![2, 2]`, `N = 4`, `τ = 2`: verifies `IsWeightedABSampling`, shows the Extended Nice
variance parameter equals `niceSamplingParam 4 2 = 1 / 3` rather than `niceSamplingParam 2 2 = 0`,
bounds expected active-set cardinality by `2`, and evaluates exact variance `25 / 12 > 0` on
`a = ![planeVec 3 0, planeVec 0 4]`. -/
theorem exists_nontrivial_extendedNiceSampling_two_by_two :
    ∃ (l : Fin 2 → ℕ) (hl : ∀ i, 1 ≤ l i) (hτN : 2 ≤ extendedNiceTotal l)
      (a : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      extendedNiceTotal l = 4 ∧
      niceSamplingParam (extendedNiceTotal l) 2 = 1 / 3 ∧
      niceSamplingParam 2 2 = 0 ∧
      niceSamplingParam 2 2 < niceSamplingParam (extendedNiceTotal l) 2 ∧
      IsWeightedABSampling (extendedNiceSamplingPMF l 2 (by omega) hτN).toMeasure
        (extendedNiceSampling (H := EuclideanSpace ℝ (Fin 2)) l 2)
        (niceSamplingParam (extendedNiceTotal l) 2)
        (niceSamplingParam (extendedNiceTotal l) 2) (extendedNiceWeights l) ∧
      samplingCardinality (extendedNiceSamplingPMF l 2 (by omega) hτN).toMeasure
        extendedNiceActiveSet ≤ 2 ∧
      (∫ S, ‖extendedNiceSampling l 2 S a - (2 : ℝ)⁻¹ • ∑ i : Fin 2, a i‖ ^ 2
        ∂(extendedNiceSamplingPMF l 2 (by omega) hτN).toMeasure) = 25 / 12 := by
  let l : Fin 2 → ℕ := ![2, 2]
  have hl : ∀ i, 1 ≤ l i := fun i ↦ by fin_cases i <;> decide
  have hN : extendedNiceTotal l = 4 := by
    rw [extendedNiceTotal_def, Fin.sum_univ_two]; decide
  have hτN : 2 ≤ extendedNiceTotal l := by omega
  have hparam_ext : niceSamplingParam (extendedNiceTotal l) 2 = 1 / 3 := by
    rw [hN, niceSamplingParam_of_two_le (by omega)]; norm_num
  have hparam_nice : niceSamplingParam 2 2 = 0 := niceSamplingParam_self 2
  let a : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![planeVec 3 0, planeVec 0 4]
  have havg : (2 : ℝ)⁻¹ • ∑ i : Fin 2, a i = planeVec (3 / 2) 2 := by
    rw [Fin.sum_univ_two]; dsimp [a]; rw [planeVec_add, planeVec_smul]; norm_num
  have hvar : ∫ S, ‖extendedNiceSampling l 2 S a - (2 : ℝ)⁻¹ • ∑ i : Fin 2, a i‖ ^ 2
      ∂(extendedNiceSamplingPMF l 2 (by omega) hτN).toMeasure = 25 / 12 := by
    have h0 := integral_norm_sub_extendedNiceSampling_sq_eq (by omega) l hl 2 (by omega) hτN a
    simp only [Nat.cast_ofNat] at h0
    rw [h0, hparam_ext, havg, Fin.sum_univ_two]; dsimp [a]
    simp only [extendedNiceWeights_apply, hN, l, Matrix.cons_val_zero, Matrix.cons_val_one,
      norm_sq_planeVec]
    norm_num
  refine ⟨l, hl, hτN, a, hN, hparam_ext, hparam_nice, ?_,
    isWeightedABSampling_extendedNiceSampling (by omega) l hl 2 (by omega) hτN, ?_, hvar⟩
  · rw [hparam_ext, hparam_nice]; norm_num
  · simpa using samplingCardinality_extendedNiceSampling_le l 2 (by omega) hτN

end Witnesses

end PaperLib.Optimization

end
