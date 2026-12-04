/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Conformal.Basic

import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Localized Conformal Prediction: Weighted Plausibility and Gaussian Kernel Weights

This module develops weighted leave-one-out conformal plausibility contours and normalized
Gaussian-kernel localization weights on top of `PaperLib.Statistics.Conformal.Basic`. All results
are proved unconditionally under standard Lean axioms:

1. **Weighted conformal plausibility contours (`weightedConformalPlausibility`)**:
   normalized weighted upper-tail rank plausibility with totalized inversion (`0⁻¹ = 0`) when the
   weight sum vanishes, together with nonnegativity, unit upper bound, strict positivity under
   positive test weight, specialization to unweighted `conformalPlausibility` under unit weights,
   and invariance under strictly increasing score transformations.
2. **Normalized Gaussian-kernel localization weights (`gaussianKernelWeight`)**:
   exponentially decaying distance weights on `Fin (n + 1)` (totalized to uniform weights
   `((n + 1 : ℕ) : ℝ)⁻¹` at bandwidth `η = 0`), with strict positivity, unit upper bound, simplex
   normalization (`sum_gaussianKernelWeight_eq_one`), pairwise and single-coordinate distance
   antitonicity, and large-bandwidth convergence (`η → atTop`) to uniform weights and unweighted
   conformal plausibility.

## Main definitions

- `PaperLib.Statistics.Conformal.weightedConformalPlausibility`: weighted leave-one-out conformal
  plausibility contour.
- `PaperLib.Statistics.Conformal.gaussianKernelWeight`: normalized Gaussian-kernel localization
  weight vector on `Fin (n + 1)`.

## Main results

- `PaperLib.Statistics.Conformal.weightedConformalPlausibility_def`,
  `PaperLib.Statistics.Conformal.weightedConformalPlausibility_nonneg`,
  `PaperLib.Statistics.Conformal.weightedConformalPlausibility_le_one`,
  `PaperLib.Statistics.Conformal.weightedConformalPlausibility_pos`,
  `PaperLib.Statistics.Conformal.weightedConformalPlausibility_one`,
  `PaperLib.Statistics.Conformal.weightedConformalPlausibility_comp_strictMono`.
- `PaperLib.Statistics.Conformal.gaussianKernelWeight_def`,
  `PaperLib.Statistics.Conformal.gaussianKernelWeight_pos`,
  `PaperLib.Statistics.Conformal.gaussianKernelWeight_le_one`,
  `PaperLib.Statistics.Conformal.sum_gaussianKernelWeight_eq_one`,
  `PaperLib.Statistics.Conformal.gaussianKernelWeight_antitone_dist`,
  `PaperLib.Statistics.Conformal.gaussianKernelWeight_antitone_update`.
- `PaperLib.Statistics.Conformal.tendsto_gaussianKernelWeight_atTop`,
  `PaperLib.Statistics.Conformal.tendsto_weightedConformalPlausibility_gaussianKernelWeight_atTop`.

## References

- R. F. Barber, E. J. Candès, A. Ramdas, and R. J. Tibshirani, *Conformal prediction beyond
  exchangeability*, Ann. Statist. 51 (2023), no. 2, 816–845, doi:10.1214/23-aos2276.
- V. Vovk, A. Gammerman, and G. Shafer, *Algorithmic Learning in a Random World*, 2nd ed.,
  Springer, 2022, doi:10.1007/978-3-031-06649-8.

## Tags

conformal prediction, weighted conformal prediction, localized conformal prediction, Gaussian kernel
weights, plausibility contour
-/

public section

open Filter Topology

namespace PaperLib.Statistics.Conformal

/-! ### Weighted Conformal Plausibility Contours -/

section WeightedConformal

variable {α : Type*} {n : ℕ}

/-- Weighted conformal plausibility contour (p-value) with observation weights
`w : Fin (n + 1) → ℝ`, normalized by their total sum (totalized to `0` via `0⁻¹ = 0` when
`∑ i, w i = 0`). -/
noncomputable def weightedConformalPlausibility {α : Type*} {n : ℕ} (w : Fin (n + 1) → ℝ)
    (Δ : Multiset α → α → ℝ) (y : Fin n → α) (yNew : α) : ℝ :=
  (∑ i : Fin (n + 1), w i)⁻¹ *
    ∑ i : Fin (n + 1), if conformalScore Δ (Fin.snoc y yNew) (Fin.last n) ≤
      conformalScore Δ (Fin.snoc y yNew) i then w i else 0

/-- Definitional unfolding of `PaperLib.Statistics.Conformal.weightedConformalPlausibility`. -/
lemma weightedConformalPlausibility_def (w : Fin (n + 1) → ℝ) (Δ : Multiset α → α → ℝ)
    (y : Fin n → α) (yNew : α) :
    weightedConformalPlausibility w Δ y yNew =
      (∑ i : Fin (n + 1), w i)⁻¹ *
        ∑ i : Fin (n + 1), if conformalScore Δ (Fin.snoc y yNew) (Fin.last n) ≤
          conformalScore Δ (Fin.snoc y yNew) i then w i else 0 := by
  rfl

/-- Nonnegativity of `PaperLib.Statistics.Conformal.weightedConformalPlausibility` for nonnegative
weights (including the totalized boundary `∑ i, w i = 0`). -/
theorem weightedConformalPlausibility_nonneg {w : Fin (n + 1) → ℝ} (hw : ∀ i, 0 ≤ w i)
    (Δ : Multiset α → α → ℝ) (y : Fin n → α) (yNew : α) :
    0 ≤ weightedConformalPlausibility w Δ y yNew := by
  rw [weightedConformalPlausibility_def]
  refine mul_nonneg (inv_nonneg.mpr (Finset.sum_nonneg fun i _ ↦ hw i))
    (Finset.sum_nonneg fun i _ ↦ ?_)
  split_ifs
  · exact hw i
  · exact le_rfl

/-- Unit upper bound `weightedConformalPlausibility w Δ y yNew ≤ 1` for nonnegative weights
(including the totalized boundary `∑ i, w i = 0`). -/
theorem weightedConformalPlausibility_le_one {w : Fin (n + 1) → ℝ} (hw : ∀ i, 0 ≤ w i)
    (Δ : Multiset α → α → ℝ) (y : Fin n → α) (yNew : α) :
    weightedConformalPlausibility w Δ y yNew ≤ 1 := by
  rw [weightedConformalPlausibility_def]
  have h_sum_le : (∑ i : Fin (n + 1), if conformalScore Δ (Fin.snoc y yNew) (Fin.last n) ≤
      conformalScore Δ (Fin.snoc y yNew) i then w i else 0) ≤ ∑ i : Fin (n + 1), w i := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    split_ifs
    · exact le_rfl
    · exact hw i
  have h_tot_nonneg : 0 ≤ ∑ i : Fin (n + 1), w i := Finset.sum_nonneg fun i _ ↦ hw i
  rcases eq_or_lt_of_le h_tot_nonneg with h_zero | h_pos
  · rw [← h_zero, inv_zero, zero_mul]
    exact zero_le_one
  · calc (∑ i : Fin (n + 1), w i)⁻¹ * (∑ i : Fin (n + 1),
            if conformalScore Δ (Fin.snoc y yNew) (Fin.last n) ≤
              conformalScore Δ (Fin.snoc y yNew) i then w i else 0)
        ≤ (∑ i : Fin (n + 1), w i)⁻¹ * ∑ i : Fin (n + 1), w i :=
          mul_le_mul_of_nonneg_left h_sum_le (inv_nonneg.mpr h_tot_nonneg)
      _ = 1 := inv_mul_cancel₀ h_pos.ne'

/-- Strict positivity of `PaperLib.Statistics.Conformal.weightedConformalPlausibility` when all
weights are nonnegative and the test weight `w (Fin.last n)` is strictly positive. -/
theorem weightedConformalPlausibility_pos {w : Fin (n + 1) → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hw_last : 0 < w (Fin.last n)) (Δ : Multiset α → α → ℝ) (y : Fin n → α) (yNew : α) :
    0 < weightedConformalPlausibility w Δ y yNew := by
  rw [weightedConformalPlausibility_def]
  have h_tot_pos : 0 < ∑ i : Fin (n + 1), w i :=
    lt_of_lt_of_le hw_last (Finset.single_le_sum (fun i _ ↦ hw i) (Finset.mem_univ (Fin.last n)))
  have h_num_pos : 0 < ∑ i : Fin (n + 1),
      if conformalScore Δ (Fin.snoc y yNew) (Fin.last n) ≤
        conformalScore Δ (Fin.snoc y yNew) i then w i else 0 := by
    have h_le := Finset.single_le_sum
      (f := fun i ↦ if conformalScore Δ (Fin.snoc y yNew) (Fin.last n) ≤
        conformalScore Δ (Fin.snoc y yNew) i then w i else 0)
      (fun i _ ↦ by
        split_ifs
        · exact hw i
        · exact le_rfl)
      (Finset.mem_univ (Fin.last n))
    simp only [le_rfl, ↓reduceIte] at h_le
    exact lt_of_lt_of_le hw_last h_le
  exact mul_pos (inv_pos.mpr h_tot_pos) h_num_pos

/-- Uniform unit weights `w = fun _ ↦ 1` specialize
`PaperLib.Statistics.Conformal.weightedConformalPlausibility` to
`PaperLib.Statistics.Conformal.conformalPlausibility`. -/
@[grind =]
lemma weightedConformalPlausibility_one (Δ : Multiset α → α → ℝ) (y : Fin n → α) (yNew : α) :
    weightedConformalPlausibility (fun _ : Fin (n + 1) ↦ (1 : ℝ)) Δ y yNew =
      conformalPlausibility Δ y yNew := by
  rw [weightedConformalPlausibility_def, conformalPlausibility_def]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Strictly increasing post-composition of the nonconformity score leaves
`PaperLib.Statistics.Conformal.weightedConformalPlausibility` invariant. -/
theorem weightedConformalPlausibility_comp_strictMono (w : Fin (n + 1) → ℝ)
    {f : ℝ → ℝ} (hf : StrictMono f) (Δ : Multiset α → α → ℝ) (y : Fin n → α) (yNew : α) :
    weightedConformalPlausibility w (fun s a ↦ f (Δ s a)) y yNew =
      weightedConformalPlausibility w Δ y yNew := by
  rw [weightedConformalPlausibility_def, weightedConformalPlausibility_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : conformalScore Δ (Fin.snoc y yNew) (Fin.last n) ≤
      conformalScore Δ (Fin.snoc y yNew) i
  · have hf_le : conformalScore (fun s a ↦ f (Δ s a)) (Fin.snoc y yNew) (Fin.last n) ≤
        conformalScore (fun s a ↦ f (Δ s a)) (Fin.snoc y yNew) i := by
      rw [conformalScore_def, conformalScore_def]
      exact hf.le_iff_le.mpr (by rwa [conformalScore_def, conformalScore_def] at h)
    simp only [hf_le, h, ↓reduceIte]
  · have hf_nle : ¬ (conformalScore (fun s a ↦ f (Δ s a)) (Fin.snoc y yNew) (Fin.last n) ≤
        conformalScore (fun s a ↦ f (Δ s a)) (Fin.snoc y yNew) i) := by
      rw [conformalScore_def, conformalScore_def, hf.le_iff_le]
      rwa [conformalScore_def, conformalScore_def] at h
    simp only [hf_nle, h, ↓reduceIte]

end WeightedConformal

/-! ### Normalized Gaussian-Kernel Localization Weights -/

section GaussianKernelWeights

/-- Normalized Gaussian-kernel localization weight
`exp(-d_i^2 / (2 * η^2)) / ∑ j, exp(-d_j^2 / (2 * η^2))` indexed by `i : Fin (n + 1)` for distance
vector `d : Fin (n + 1) → ℝ` and bandwidth `η : ℝ` (totalized at `η = 0` via `-(d j)^2 / 0 = 0`,
which yields uniform weights `((n + 1 : ℕ) : ℝ)⁻¹`). -/
noncomputable def gaussianKernelWeight {n : ℕ} (d : Fin (n + 1) → ℝ) (η : ℝ)
    (i : Fin (n + 1)) : ℝ :=
  Real.exp (-(d i) ^ 2 / (2 * η ^ 2)) /
    ∑ j : Fin (n + 1), Real.exp (-(d j) ^ 2 / (2 * η ^ 2))

/-- Definitional unfolding of `PaperLib.Statistics.Conformal.gaussianKernelWeight`. -/
lemma gaussianKernelWeight_def {n : ℕ} (d : Fin (n + 1) → ℝ) (η : ℝ) (i : Fin (n + 1)) :
    gaussianKernelWeight d η i =
      Real.exp (-(d i) ^ 2 / (2 * η ^ 2)) /
        ∑ j : Fin (n + 1), Real.exp (-(d j) ^ 2 / (2 * η ^ 2)) := by
  rfl

private lemma sum_exp_gaussian_pos {n : ℕ} (d : Fin (n + 1) → ℝ) (η : ℝ) :
    0 < ∑ j : Fin (n + 1), Real.exp (-(d j) ^ 2 / (2 * η ^ 2)) :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨0, Finset.mem_univ 0⟩

/-- Strict positivity of `PaperLib.Statistics.Conformal.gaussianKernelWeight`. -/
theorem gaussianKernelWeight_pos {n : ℕ} (d : Fin (n + 1) → ℝ) (η : ℝ) (i : Fin (n + 1)) :
    0 < gaussianKernelWeight d η i :=
  div_pos (Real.exp_pos _) (sum_exp_gaussian_pos d η)

/-- Unit upper bound `gaussianKernelWeight d η i ≤ 1`. -/
theorem gaussianKernelWeight_le_one {n : ℕ} (d : Fin (n + 1) → ℝ) (η : ℝ) (i : Fin (n + 1)) :
    gaussianKernelWeight d η i ≤ 1 := by
  rw [gaussianKernelWeight_def]
  have h_le : Real.exp (-(d i) ^ 2 / (2 * η ^ 2)) ≤
      ∑ j : Fin (n + 1), Real.exp (-(d j) ^ 2 / (2 * η ^ 2)) :=
    Finset.single_le_sum (f := fun j ↦ Real.exp (-(d j) ^ 2 / (2 * η ^ 2)))
      (fun j _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i)
  exact (div_le_one (sum_exp_gaussian_pos d η)).mpr h_le

/-- Simplex normalization: the weights `PaperLib.Statistics.Conformal.gaussianKernelWeight d η`
sum to `1` over `Fin (n + 1)`. -/
@[grind =]
theorem sum_gaussianKernelWeight_eq_one {n : ℕ} (d : Fin (n + 1) → ℝ) (η : ℝ) :
    ∑ i : Fin (n + 1), gaussianKernelWeight d η i = 1 := by
  simp only [gaussianKernelWeight_def, ← Finset.sum_div]
  exact div_self (sum_exp_gaussian_pos d η).ne'

/-- Pairwise distance antitonicity: if `0 ≤ d i` and `d i ≤ d j`, then
`gaussianKernelWeight d η j ≤ gaussianKernelWeight d η i`. -/
theorem gaussianKernelWeight_antitone_dist {n : ℕ} {d : Fin (n + 1) → ℝ} (η : ℝ)
    {i j : Fin (n + 1)} (hi : 0 ≤ d i) (hij : d i ≤ d j) :
    gaussianKernelWeight d η j ≤ gaussianKernelWeight d η i := by
  rw [gaussianKernelWeight_def, gaussianKernelWeight_def]
  refine div_le_div_of_nonneg_right ?_ (sum_exp_gaussian_pos d η).le
  rw [Real.exp_le_exp]
  have h_sq : (d i) ^ 2 ≤ (d j) ^ 2 := sq_le_sq' (by linarith) hij
  have h_den : 0 ≤ 2 * η ^ 2 := by positivity
  exact div_le_div_of_nonneg_right (neg_le_neg h_sq) h_den

/-- Single-coordinate distance antitonicity: increasing `d i` from `r₁ ≥ 0` to `r₂ ≥ r₁` while
holding all other coordinates fixed decreases `gaussianKernelWeight d η i`. -/
theorem gaussianKernelWeight_antitone_update {n : ℕ} (d : Fin (n + 1) → ℝ) (η : ℝ)
    (i : Fin (n + 1)) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hrr : r₁ ≤ r₂) :
    gaussianKernelWeight (Function.update d i r₂) η i ≤
      gaussianKernelWeight (Function.update d i r₁) η i := by
  rw [gaussianKernelWeight_def, gaussianKernelWeight_def]
  let a₁ : ℝ := Real.exp (-r₁ ^ 2 / (2 * η ^ 2))
  let a₂ : ℝ := Real.exp (-r₂ ^ 2 / (2 * η ^ 2))
  let R : ℝ := ∑ j ∈ Finset.univ.erase i, Real.exp (-(d j) ^ 2 / (2 * η ^ 2))
  have ha₁_pos : 0 < a₁ := Real.exp_pos _
  have ha₂_pos : 0 < a₂ := Real.exp_pos _
  have hR_nonneg : 0 ≤ R := Finset.sum_nonneg fun j _ ↦ (Real.exp_pos _).le
  have ha_le : a₂ ≤ a₁ := by
    rw [Real.exp_le_exp]
    have h_sq : r₁ ^ 2 ≤ r₂ ^ 2 := sq_le_sq' (by linarith) hrr
    exact div_le_div_of_nonneg_right (neg_le_neg h_sq) (by positivity)
  have h_sum_eq : ∀ r : ℝ,
      (∑ j : Fin (n + 1), Real.exp (-(Function.update d i r j) ^ 2 / (2 * η ^ 2))) =
        Real.exp (-r ^ 2 / (2 * η ^ 2)) + R := by
    intro r
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).left]
  rw [Function.update_self, Function.update_self, h_sum_eq r₁, h_sum_eq r₂]
  change a₂ / (a₂ + R) ≤ a₁ / (a₁ + R)
  rw [div_le_div_iff₀ (add_pos_of_pos_of_nonneg ha₂_pos hR_nonneg)
    (add_pos_of_pos_of_nonneg ha₁_pos hR_nonneg)]
  nlinarith

/-- Large-bandwidth limit: as `η → atTop`, `gaussianKernelWeight d η i` converges to the uniform
weight `((n + 1 : ℕ) : ℝ)⁻¹`. -/
theorem tendsto_gaussianKernelWeight_atTop {n : ℕ} (d : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    Tendsto (fun η ↦ gaussianKernelWeight d η i) atTop (𝓝 (((n + 1 : ℕ) : ℝ)⁻¹)) := by
  have h_term : ∀ j : Fin (n + 1),
      Tendsto (fun η : ℝ ↦ Real.exp (-(d j) ^ 2 / (2 * η ^ 2))) atTop (𝓝 1) := by
    intro j
    have h_sq : Tendsto (fun η : ℝ ↦ η ^ 2) atTop atTop :=
      tendsto_pow_atTop (by norm_num : 2 ≠ 0)
    have h_den : Tendsto (fun η : ℝ ↦ 2 * η ^ 2) atTop atTop :=
      tendsto_const_nhds.pos_mul_atTop two_pos h_sq
    have h_arg : Tendsto (fun η : ℝ ↦ -(d j) ^ 2 / (2 * η ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop h_den
    simpa only [Function.comp_def, Real.exp_zero] using
      Real.continuous_exp.continuousAt.tendsto.comp h_arg
  have h_sum : Tendsto (fun η : ℝ ↦ ∑ j : Fin (n + 1), Real.exp (-(d j) ^ 2 / (2 * η ^ 2)))
      atTop (𝓝 ((n + 1 : ℕ) : ℝ)) := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] using
      tendsto_finsetSum Finset.univ fun j _ ↦ h_term j
  have h_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have h_div : Tendsto (fun η : ℝ ↦ Real.exp (-(d i) ^ 2 / (2 * η ^ 2)) /
      ∑ j : Fin (n + 1), Real.exp (-(d j) ^ 2 / (2 * η ^ 2)))
      atTop (𝓝 (1 / ((n + 1 : ℕ) : ℝ))) :=
    (h_term i).div h_sum h_ne
  simpa only [gaussianKernelWeight_def, one_div] using h_div

/-- Large-bandwidth convergence of Gaussian-kernel weighted conformal plausibility to unweighted
`PaperLib.Statistics.Conformal.conformalPlausibility`. -/
theorem tendsto_weightedConformalPlausibility_gaussianKernelWeight_atTop
    {α : Type*} {n : ℕ} (d : Fin (n + 1) → ℝ) (Δ : Multiset α → α → ℝ)
    (y : Fin n → α) (yNew : α) :
    Tendsto (fun η ↦ weightedConformalPlausibility (gaussianKernelWeight d η) Δ y yNew)
      atTop (𝓝 (conformalPlausibility Δ y yNew)) := by
  have h_eq : (fun η ↦ weightedConformalPlausibility (gaussianKernelWeight d η) Δ y yNew) =
      fun η ↦ ∑ i : Fin (n + 1), if conformalScore Δ (Fin.snoc y yNew) (Fin.last n) ≤
        conformalScore Δ (Fin.snoc y yNew) i then gaussianKernelWeight d η i else 0 := by
    ext η
    simp_rw [weightedConformalPlausibility_def, sum_gaussianKernelWeight_eq_one, inv_one, one_mul]
  rw [h_eq]
  have h_lim : conformalPlausibility Δ y yNew = ∑ i : Fin (n + 1),
      if conformalScore Δ (Fin.snoc y yNew) (Fin.last n) ≤
        conformalScore Δ (Fin.snoc y yNew) i then ((n + 1 : ℕ) : ℝ)⁻¹ else 0 := by
    rw [conformalPlausibility_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  rw [h_lim]
  refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
  split_ifs
  · exact tendsto_gaussianKernelWeight_atTop d i
  · exact tendsto_const_nhds

end GaussianKernelWeights

/-! ### Concrete Non-Vacuity Witness -/

section Witness

/-- Concrete witness demonstrating strict Gaussian-kernel distance decay at `d = ![0, 1]`, `η = 1`,
and strict positivity (and nontriviality below `1`) of Gaussian-weighted conformal plausibility. -/
private theorem exists_gaussianKernelWeight_strict_decay_witness :
    gaussianKernelWeight (![0, 1] : Fin 2 → ℝ) 1 1 <
      gaussianKernelWeight (![0, 1] : Fin 2 → ℝ) 1 0 ∧
    0 < weightedConformalPlausibility (gaussianKernelWeight (![0, 1] : Fin 2 → ℝ) 1)
      (fun _ x ↦ |x|) (![0] : Fin 1 → ℝ) (1 : ℝ) ∧
    weightedConformalPlausibility (gaussianKernelWeight (![0, 1] : Fin 2 → ℝ) 1)
      (fun _ x ↦ |x|) (![0] : Fin 1 → ℝ) (1 : ℝ) < 1 := by
  have h_decay : gaussianKernelWeight (![0, 1] : Fin 2 → ℝ) 1 1 <
      gaussianKernelWeight (![0, 1] : Fin 2 → ℝ) 1 0 := by
    rw [gaussianKernelWeight_def, gaussianKernelWeight_def]
    refine div_lt_div_of_pos_right ?_ (sum_exp_gaussian_pos (![0, 1] : Fin 2 → ℝ) 1)
    rw [Real.exp_lt_exp]
    norm_num
  have h_pos : 0 < weightedConformalPlausibility (gaussianKernelWeight (![0, 1] : Fin 2 → ℝ) 1)
      (fun _ x ↦ |x|) (![0] : Fin 1 → ℝ) (1 : ℝ) :=
    weightedConformalPlausibility_pos
      (fun i ↦ (gaussianKernelWeight_pos (![0, 1] : Fin 2 → ℝ) 1 i).le)
      (gaussianKernelWeight_pos (![0, 1] : Fin 2 → ℝ) 1 (Fin.last 1))
      (fun _ x ↦ |x|) (![0] : Fin 1 → ℝ) (1 : ℝ)
  have h_lt_one : weightedConformalPlausibility (gaussianKernelWeight (![0, 1] : Fin 2 → ℝ) 1)
      (fun _ x ↦ |x|) (![0] : Fin 1 → ℝ) (1 : ℝ) < 1 := by
    have h_eval : weightedConformalPlausibility (gaussianKernelWeight (![0, 1] : Fin 2 → ℝ) 1)
        (fun _ x ↦ |x|) (![0] : Fin 1 → ℝ) (1 : ℝ) =
        gaussianKernelWeight (![0, 1] : Fin 2 → ℝ) 1 1 := by
      rw [weightedConformalPlausibility_def, sum_gaussianKernelWeight_eq_one, inv_one, one_mul,
        Fin.sum_univ_two]
      have h0 : (Fin.snoc (α := fun _ ↦ ℝ) (![0] : Fin 1 → ℝ) (1 : ℝ)) (0 : Fin 2) = 0 := by
        simp
      have h1 : (Fin.snoc (α := fun _ ↦ ℝ) (![0] : Fin 1 → ℝ) (1 : ℝ)) (1 : Fin 2) = 1 := by
        simp
      have hlast : (Fin.last 1 : Fin 2) = 1 := rfl
      simp only [conformalScore_def, hlast, h0, h1]
      norm_num
    rw [h_eval]
    have h_sum := sum_gaussianKernelWeight_eq_one (![0, 1] : Fin 2 → ℝ) 1
    rw [Fin.sum_univ_two] at h_sum
    have h0_pos := gaussianKernelWeight_pos (![0, 1] : Fin 2 → ℝ) 1 0
    linarith
  exact ⟨h_decay, h_pos, h_lt_one⟩

end Witness

end PaperLib.Statistics.Conformal
