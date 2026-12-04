/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Probability.JumpDirichletHeatKernel.BombieriGiusti
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Giaquinta Absorption and Iteration Lemma

Formalizes Giaquinta's absorption / iteration lemma (M. Giaquinta, *Multiple Integrals in the
Calculus of Variations and Nonlinear Elliptic Systems*, Princeton Univ. Press, 1983, Ch. V,
Lemma 3.1, p. 161), both in generalized multi-term finite-sum form and in its classical
single-term form.

## Main declarations

* `EllipticPDE.giaquinta_iteration_sum`: multi-term absorption lemma on `[r₀, r₁]` for a finite sum
  `∑ i : ι, (A i / (t - s) ^ α i + B i)` with `0 ≤ θ₀ < 1`.
* `EllipticPDE.giaquinta_iteration_one`: classical single-term specialization for
  `A / (t - s) ^ α + B`.
-/

public section

noncomputable section

namespace EllipticPDE

open Filter Real Set
open scoped Topology

/-! ### Private iteration parameters and geometric-grid helpers -/

private def maxExponent {ι : Type*} [Fintype ι] (α : ι → ℝ) : ℝ :=
  let s : NNReal := Finset.univ.sup fun i : ι ↦ ⟨max 0 (α i), le_max_left 0 (α i)⟩
  (s : ℝ)

private lemma maxExponent_nonneg {ι : Type*} [Fintype ι] (α : ι → ℝ) :
    0 ≤ maxExponent α :=
  NNReal.coe_nonneg _

private lemma le_maxExponent {ι : Type*} [Fintype ι] (α : ι → ℝ) (i : ι) :
    α i ≤ maxExponent α := by
  have hle :
      (⟨max 0 (α i), le_max_left 0 (α i)⟩ : NNReal) ≤
        Finset.univ.sup fun j : ι ↦ (⟨max 0 (α j), le_max_left 0 (α j)⟩ : NNReal) :=
    Finset.le_sup (f := fun j : ι ↦ (⟨max 0 (α j), le_max_left 0 (α j)⟩ : NNReal))
      (Finset.mem_univ i)
  exact le_trans (le_max_right 0 (α i)) hle

private lemma exists_tau_param {θ₀ αmax : ℝ}
    (hθ₀_pos : 0 < θ₀) (hθ₀_lt : θ₀ < 1) (hαmax : 0 ≤ αmax) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ θ₀ * τ ^ (-αmax) < 1 := by
  set a : ℝ := αmax + 1
  have ha_pos : 0 < a := by dsimp [a]; linarith
  set τ₀ : ℝ := θ₀ ^ (1 / a)
  have hτ₀_pos : 0 < τ₀ := rpow_pos_of_pos hθ₀_pos _
  have hτ₀_lt_one : τ₀ < 1 := rpow_lt_one hθ₀_pos.le hθ₀_lt (by positivity)
  refine ⟨(1 + τ₀) / 2, by linarith, by linarith, ?_⟩
  set τ : ℝ := (1 + τ₀) / 2
  have hτ_pos : 0 < τ := by dsimp [τ]; linarith
  have hτ_lt_one : τ < 1 := by dsimp [τ]; linarith
  have hτ₀_lt_τ : τ₀ < τ := by dsimp [τ]; linarith
  have hθ₀_eq : τ₀ ^ a = θ₀ := by
    simp only [τ₀]
    rw [← rpow_mul hθ₀_pos.le, one_div_mul_cancel ha_pos.ne', rpow_one]
  have hθ₀_lt_τa : θ₀ < τ ^ a := by
    rw [← hθ₀_eq]
    exact rpow_lt_rpow hτ₀_pos.le hτ₀_lt_τ ha_pos
  have hτa_le : τ ^ a ≤ τ ^ αmax :=
    rpow_le_rpow_of_exponent_ge hτ_pos hτ_lt_one.le (by dsimp [a]; linarith)
  have hθ₀_lt_τmax : θ₀ < τ ^ αmax := lt_of_lt_of_le hθ₀_lt_τa hτa_le
  have hτmax_pos : 0 < τ ^ αmax := rpow_pos_of_pos hτ_pos αmax
  rw [rpow_neg hτ_pos.le, ← div_eq_mul_inv, div_lt_one hτmax_pos]
  exact hθ₀_lt_τmax

private def geomGrid (s t τ : ℝ) (k : ℕ) : ℝ :=
  s + (1 - τ ^ k) * (t - s)

private lemma geomGrid_zero (s t τ : ℝ) :
    geomGrid s t τ 0 = s := by
  simp [geomGrid]

private lemma geomGrid_succ_sub (s t τ : ℝ) (k : ℕ) :
    geomGrid s t τ (k + 1) - geomGrid s t τ k = (1 - τ) * τ ^ k * (t - s) := by
  simp only [geomGrid]
  ring

private lemma geomGrid_lt_succ {s t τ : ℝ} (hst : s < t) (hτ_pos : 0 < τ) (hτ_lt : τ < 1) (k : ℕ) :
    geomGrid s t τ k < geomGrid s t τ (k + 1) := by
  rw [← sub_pos, geomGrid_succ_sub]
  have h1 : 0 < 1 - τ := sub_pos.mpr hτ_lt
  have h2 : 0 < τ ^ k := pow_pos hτ_pos k
  have h3 : 0 < t - s := sub_pos.mpr hst
  positivity

private lemma left_le_geomGrid {r₀ s t τ : ℝ}
    (hs : r₀ ≤ s) (hst : s < t) (hτ_pos : 0 < τ) (hτ_lt : τ < 1) (k : ℕ) :
    r₀ ≤ geomGrid s t τ k := by
  have hτk_le : τ ^ k ≤ 1 := pow_le_one₀ hτ_pos.le hτ_lt.le
  have h1 : 0 ≤ 1 - τ ^ k := sub_nonneg.mpr hτk_le
  have h2 : 0 ≤ t - s := (sub_pos.mpr hst).le
  have h3 : 0 ≤ (1 - τ ^ k) * (t - s) := mul_nonneg h1 h2
  simp only [geomGrid]
  linarith

private lemma geomGrid_le_right {r₁ s t τ : ℝ}
    (hst : s < t) (ht : t ≤ r₁) (hτ_pos : 0 < τ) (k : ℕ) :
    geomGrid s t τ k ≤ r₁ := by
  have hτk_pos : 0 < τ ^ k := pow_pos hτ_pos k
  have hts_pos : 0 < t - s := sub_pos.mpr hst
  have h1 : (1 - τ ^ k) * (t - s) < 1 * (t - s) :=
    mul_lt_mul_of_pos_right (sub_lt_self 1 hτk_pos) hts_pos
  simp only [geomGrid]
  linarith

private lemma geomGrid_mem_Icc {r₀ r₁ s t τ : ℝ}
    (hs : r₀ ≤ s) (hst : s < t) (ht : t ≤ r₁) (hτ_pos : 0 < τ) (hτ_lt : τ < 1) (k : ℕ) :
    geomGrid s t τ k ∈ Set.Icc r₀ r₁ :=
  ⟨left_le_geomGrid hs hst hτ_pos hτ_lt k, geomGrid_le_right hst ht hτ_pos k⟩

private lemma rpow_pow_natCast {τ : ℝ} (hτ : 0 ≤ τ) (α : ℝ) (k : ℕ) :
    (τ ^ k) ^ α = (τ ^ α) ^ k := by
  rw [← rpow_natCast τ k, ← rpow_mul hτ, mul_comm, rpow_mul hτ, rpow_natCast]

private lemma step_term_le {s t τ Ai Bi αi αmax : ℝ}
    (hst : s < t) (hτ_pos : 0 < τ) (hτ_lt : τ < 1)
    (hAi : 0 ≤ Ai) (hBi : 0 ≤ Bi) (hαi : 0 ≤ αi) (hαi_le : αi ≤ αmax) (k : ℕ) :
    Ai / (geomGrid s t τ (k + 1) - geomGrid s t τ k) ^ αi + Bi ≤
      ((1 - τ) ^ (-αmax) * ((τ ^ αmax) ^ k)⁻¹) * (Ai / (t - s) ^ αi + Bi) := by
  have h1τ_pos : 0 < 1 - τ := sub_pos.mpr hτ_lt
  have h1τ_lt : 1 - τ < 1 := sub_lt_self 1 hτ_pos
  have hts_pos : 0 < t - s := sub_pos.mpr hst
  have hαmax_nonneg : 0 ≤ αmax := le_trans hαi hαi_le
  have hdiff_eq :
      (geomGrid s t τ (k + 1) - geomGrid s t τ k) ^ αi =
        (1 - τ) ^ αi * (τ ^ αi) ^ k * (t - s) ^ αi := by
    rw [geomGrid_succ_sub, mul_rpow (mul_nonneg h1τ_pos.le (pow_nonneg hτ_pos.le k)) hts_pos.le,
      mul_rpow h1τ_pos.le (pow_nonneg hτ_pos.le k), rpow_pow_natCast hτ_pos.le]
  have h1τ_pow_le : (1 - τ) ^ αmax ≤ (1 - τ) ^ αi :=
    rpow_le_rpow_of_exponent_ge h1τ_pos h1τ_lt.le hαi_le
  have hτ_pow_le : (τ ^ αmax) ^ k ≤ (τ ^ αi) ^ k :=
    pow_le_pow_left₀ (rpow_nonneg hτ_pos.le αmax)
      (rpow_le_rpow_of_exponent_ge hτ_pos hτ_lt.le hαi_le) k
  have h1τmax_pos : 0 < (1 - τ) ^ αmax := rpow_pos_of_pos h1τ_pos αmax
  have hτmax_k_pos : 0 < (τ ^ αmax) ^ k := pow_pos (rpow_pos_of_pos hτ_pos αmax) k
  have hts_pow_pos : 0 < (t - s) ^ αi := rpow_pos_of_pos hts_pos αi
  have hden_pos : 0 < (1 - τ) ^ αmax * (τ ^ αmax) ^ k * (t - s) ^ αi := by positivity
  have hden_le :
      (1 - τ) ^ αmax * (τ ^ αmax) ^ k * (t - s) ^ αi ≤
        (geomGrid s t τ (k + 1) - geomGrid s t τ k) ^ αi := by
    rw [hdiff_eq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul h1τ_pow_le hτ_pow_le (pow_nonneg (rpow_nonneg hτ_pos.le αmax) k)
        (rpow_nonneg h1τ_pos.le αi)) hts_pow_pos.le
  have hA_bound :
      Ai / (geomGrid s t τ (k + 1) - geomGrid s t τ k) ^ αi ≤
        ((1 - τ) ^ (-αmax) * ((τ ^ αmax) ^ k)⁻¹) * (Ai / (t - s) ^ αi) := by
    calc
      Ai / (geomGrid s t τ (k + 1) - geomGrid s t τ k) ^ αi
        ≤ Ai / ((1 - τ) ^ αmax * (τ ^ αmax) ^ k * (t - s) ^ αi) :=
          div_le_div_of_nonneg_left hAi hden_pos hden_le
      _ = (((1 - τ) ^ αmax)⁻¹ * ((τ ^ αmax) ^ k)⁻¹) * (Ai / (t - s) ^ αi) := by
          field_simp
      _ = ((1 - τ) ^ (-αmax) * ((τ ^ αmax) ^ k)⁻¹) * (Ai / (t - s) ^ αi) := by
          rw [rpow_neg h1τ_pos.le]
  have h1τ_inv_ge : 1 ≤ (1 - τ) ^ (-αmax) := by
    rw [rpow_neg h1τ_pos.le]
    exact (one_le_inv₀ h1τmax_pos).mpr (rpow_le_one h1τ_pos.le h1τ_lt.le hαmax_nonneg)
  have hτ_inv_ge : 1 ≤ ((τ ^ αmax) ^ k)⁻¹ :=
    (one_le_inv₀ hτmax_k_pos).mpr
      (pow_le_one₀ (rpow_nonneg hτ_pos.le αmax) (rpow_le_one hτ_pos.le hτ_lt.le hαmax_nonneg))
  have hB_bound : Bi ≤ ((1 - τ) ^ (-αmax) * ((τ ^ αmax) ^ k)⁻¹) * Bi :=
    le_mul_of_one_le_left hBi (one_le_mul_of_one_le_of_one_le h1τ_inv_ge hτ_inv_ge)
  linarith

private lemma step_sum_le {ι : Type*} [Fintype ι]
    {s t θ₀ τ αmax : ℝ} {A B α : ι → ℝ}
    (hst : s < t) (hθ₀ : 0 ≤ θ₀) (hτ_pos : 0 < τ) (hτ_lt : τ < 1)
    (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i) (hα : ∀ i, 0 ≤ α i) (hα_le : ∀ i, α i ≤ αmax)
    (k : ℕ) :
    θ₀ ^ k * ∑ i : ι, (A i / (geomGrid s t τ (k + 1) - geomGrid s t τ k) ^ α i + B i) ≤
      ((1 - τ) ^ (-αmax) * ∑ i : ι, (A i / (t - s) ^ α i + B i)) *
        (θ₀ * τ ^ (-αmax)) ^ k := by
  have hsum :
      ∑ i : ι, (A i / (geomGrid s t τ (k + 1) - geomGrid s t τ k) ^ α i + B i) ≤
        ((1 - τ) ^ (-αmax) * ((τ ^ αmax) ^ k)⁻¹) *
          ∑ i : ι, (A i / (t - s) ^ α i + B i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      step_term_le hst hτ_pos hτ_lt (hA i) (hB i) (hα i) (hα_le i) k
  have hmul := mul_le_mul_of_nonneg_left hsum (pow_nonneg hθ₀ k)
  have halg :
      θ₀ ^ k * (((1 - τ) ^ (-αmax) * ((τ ^ αmax) ^ k)⁻¹) *
          ∑ i : ι, (A i / (t - s) ^ α i + B i)) =
        ((1 - τ) ^ (-αmax) * ∑ i : ι, (A i / (t - s) ^ α i + B i)) *
          (θ₀ * τ ^ (-αmax)) ^ k := by
    rw [rpow_neg hτ_pos.le, mul_pow, inv_pow]
    ring
  linarith

private lemma iter_induction {ι : Type*} [Fintype ι]
    {r₀ r₁ θ₀ τ αmax : ℝ} {A B α : ι → ℝ} {f : ℝ → ℝ}
    (hθ₀ : 0 ≤ θ₀) (hτ_pos : 0 < τ) (hτ_lt : τ < 1)
    (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i) (hα : ∀ i, 0 ≤ α i) (hα_le : ∀ i, α i ≤ αmax)
    (hiter : ∀ s t, r₀ ≤ s → s < t → t ≤ r₁ →
      f s ≤ θ₀ * f t + ∑ i : ι, (A i / (t - s) ^ α i + B i))
    {s t : ℝ} (hs : r₀ ≤ s) (hst : s < t) (ht : t ≤ r₁) (n : ℕ) :
    f s ≤ θ₀ ^ n * f (geomGrid s t τ n) +
      ((1 - τ) ^ (-αmax) * ∑ i : ι, (A i / (t - s) ^ α i + B i)) *
        ∑ k ∈ Finset.range n, (θ₀ * τ ^ (-αmax)) ^ k := by
  induction n with
  | zero =>
    simp [geomGrid_zero]
  | succ n ih =>
    have hstep := hiter (geomGrid s t τ n) (geomGrid s t τ (n + 1))
      (left_le_geomGrid hs hst hτ_pos hτ_lt n)
      (geomGrid_lt_succ hst hτ_pos hτ_lt n)
      (geomGrid_le_right hst ht hτ_pos (n + 1))
    have hmul := mul_le_mul_of_nonneg_left hstep (pow_nonneg hθ₀ n)
    have hterm := step_sum_le (A := A) (B := B) hst hθ₀ hτ_pos hτ_lt hA hB hα hα_le n
    rw [Finset.sum_range_succ, mul_add, pow_succ, mul_assoc]
    linarith

private lemma geom_sum_le_inv {ρ : ℝ} (hρ_nonneg : 0 ≤ ρ) (hρ_lt : ρ < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, ρ ^ k ≤ (1 - ρ)⁻¹ := by
  have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ_lt
  rw [geom_sum_eq hρ_lt.ne n, ← neg_div_neg_eq, neg_sub, neg_sub, inv_eq_one_div]
  exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hρ_nonneg n)) h1ρ_pos.le

/-! ### Public iteration theorems -/

/-- Multi-term Giaquinta absorption / iteration lemma: if `f` is bounded on `[r₀, r₁]` and
`f s ≤ θ₀ * f t + ∑ i, (A i / (t - s) ^ α i + B i)` for all `r₀ ≤ s < t ≤ r₁` with
`0 ≤ θ₀ < 1`, `A i ≥ 0`, `B i ≥ 0`, and `α i ≥ 0`, then `θ₀ * f t` can be absorbed into a
universal constant `C > 0` depending only on `θ₀` and `α`. -/
theorem giaquinta_iteration_sum {ι : Type*} [Fintype ι]
    {θ₀ : ℝ} {α : ι → ℝ}
    (hθ₀_nonneg : 0 ≤ θ₀) (hθ₀_lt : θ₀ < 1) (hα : ∀ i, 0 ≤ α i) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {r₀ r₁ M : ℝ} {A B : ι → ℝ} {f : ℝ → ℝ},
        (∀ i, 0 ≤ A i) → (∀ i, 0 ≤ B i) →
        (∀ t ∈ Set.Icc r₀ r₁, 0 ≤ f t) →
        (∀ t ∈ Set.Icc r₀ r₁, f t ≤ M) →
        (∀ s t, r₀ ≤ s → s < t → t ≤ r₁ →
          f s ≤ θ₀ * f t + ∑ i : ι, (A i / (t - s) ^ α i + B i)) →
        ∀ s t, r₀ ≤ s → s < t → t ≤ r₁ →
          f s ≤ C * ∑ i : ι, (A i / (t - s) ^ α i + B i) := by
  by_cases hθ₀_zero : θ₀ = 0
  · refine ⟨1, zero_lt_one, fun {r₀ r₁ M A B f} _ _ _ _ hiter s t hs hst ht ↦ ?_⟩
    have h := hiter s t hs hst ht
    simpa [hθ₀_zero] using h
  · have hθ₀_pos : 0 < θ₀ := lt_of_le_of_ne hθ₀_nonneg (Ne.symm hθ₀_zero)
    set αmax : ℝ := maxExponent α
    obtain ⟨τ, hτ_pos, hτ_lt, hρ_lt⟩ :=
      exists_tau_param hθ₀_pos hθ₀_lt (maxExponent_nonneg α)
    set ρ : ℝ := θ₀ * τ ^ (-αmax)
    have hρ_nonneg : 0 ≤ ρ := mul_nonneg hθ₀_nonneg (rpow_nonneg hτ_pos.le _)
    have h1τ_pos : 0 < 1 - τ := sub_pos.mpr hτ_lt
    have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ_lt
    refine ⟨(1 - ρ)⁻¹ * (1 - τ) ^ (-αmax),
      mul_pos (inv_pos.mpr h1ρ_pos) (rpow_pos_of_pos h1τ_pos _), ?_⟩
    intro r₀ r₁ M A B f hA hB hf_nonneg hf_bdd hiter s t hs hst ht
    set S : ℝ := ∑ i : ι, (A i / (t - s) ^ α i + B i)
    have hts_pos : 0 < t - s := sub_pos.mpr hst
    have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun i _ ↦
      add_nonneg (div_nonneg (hA i) (rpow_nonneg hts_pos.le _)) (hB i)
    have hcoeff_nonneg : 0 ≤ (1 - τ) ^ (-αmax) * S :=
      mul_nonneg (rpow_nonneg h1τ_pos.le _) hS_nonneg
    have hbound : ∀ n : ℕ, f s ≤ θ₀ ^ n * M + ((1 - ρ)⁻¹ * (1 - τ) ^ (-αmax)) * S := by
      intro n
      have h1 := iter_induction hθ₀_nonneg hτ_pos hτ_lt hA hB hα (le_maxExponent α)
        hiter hs hst ht n
      have h2 : θ₀ ^ n * f (geomGrid s t τ n) ≤ θ₀ ^ n * M :=
        mul_le_mul_of_nonneg_left
          (hf_bdd _ (geomGrid_mem_Icc hs hst ht hτ_pos hτ_lt n))
          (pow_nonneg hθ₀_nonneg n)
      have h3 :
          ((1 - τ) ^ (-αmax) * S) * ∑ k ∈ Finset.range n, ρ ^ k ≤
            ((1 - ρ)⁻¹ * (1 - τ) ^ (-αmax)) * S := by
        calc
          ((1 - τ) ^ (-αmax) * S) * ∑ k ∈ Finset.range n, ρ ^ k
            ≤ ((1 - τ) ^ (-αmax) * S) * (1 - ρ)⁻¹ :=
              mul_le_mul_of_nonneg_left (geom_sum_le_inv hρ_nonneg hρ_lt n) hcoeff_nonneg
          _ = ((1 - ρ)⁻¹ * (1 - τ) ^ (-αmax)) * S := by ring
      linarith
    have htend :
        Tendsto (fun n : ℕ ↦ θ₀ ^ n * M + ((1 - ρ)⁻¹ * (1 - τ) ^ (-αmax)) * S)
          atTop (nhds (((1 - ρ)⁻¹ * (1 - τ) ^ (-αmax)) * S)) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hθ₀_nonneg hθ₀_lt).mul_const M).add_const
        (((1 - ρ)⁻¹ * (1 - τ) ^ (-αmax)) * S)
    have hfs_nonneg : 0 ≤ f s := hf_nonneg s ⟨hs, le_trans hst.le ht⟩
    have hfs_upper : f s ≤ ((1 - ρ)⁻¹ * (1 - τ) ^ (-αmax)) * S :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds htend hbound
    exact (⟨hfs_nonneg, hfs_upper⟩ :
      0 ≤ f s ∧ f s ≤ ((1 - ρ)⁻¹ * (1 - τ) ^ (-αmax)) * S).2

/-- Classical single-term Giaquinta absorption / iteration lemma on `[r₀, r₁]` with universal
constant `C > 0` depending only on `θ₀` and `α` (derived from
`ProbabilityTheory.exists_giaquinta_absorption`). -/
theorem giaquinta_iteration_one {θ₀ α : ℝ}
    (hθ₀_nonneg : 0 ≤ θ₀) (hθ₀_lt : θ₀ < 1) (hα : 0 ≤ α) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {r₀ r₁ M A B : ℝ} {f : ℝ → ℝ},
        0 ≤ A → 0 ≤ B →
        (∀ t ∈ Set.Icc r₀ r₁, 0 ≤ f t) →
        (∀ t ∈ Set.Icc r₀ r₁, f t ≤ M) →
        (∀ s t, r₀ ≤ s → s < t → t ≤ r₁ →
          f s ≤ θ₀ * f t + (A / (t - s) ^ α + B)) →
        ∀ s t, r₀ ≤ s → s < t → t ≤ r₁ →
          f s ≤ C * (A / (t - s) ^ α + B) := by
  by_cases hα_pos : 0 < α
  · obtain ⟨C_G, hC_G, hG⟩ :=
      ProbabilityTheory.exists_giaquinta_absorption hθ₀_nonneg hθ₀_lt hα_pos
    refine ⟨max C_G (1 - θ₀)⁻¹, lt_of_lt_of_le hC_G (le_max_left _ _), ?_⟩
    intro r₀ r₁ M A B f hA hB hf_nonneg hf_bdd hiter s t hs hst ht
    have hM : 0 ≤ M :=
      le_trans (hf_nonneg s ⟨hs, le_trans hst.le ht⟩) (hf_bdd s ⟨hs, le_trans hst.le ht⟩)
    have hiter' : ∀ s' t', r₀ ≤ s' → s' < t' → t' ≤ r₁ →
        f s' ≤ θ₀ * f t' + A / (t' - s') ^ α + B := fun s' t' hs' hst' ht' ↦ by
      linarith [hiter s' t' hs' hst' ht']
    have hres := hG hA hB hM hf_bdd hiter' s t hs hst ht
    have hts_pos : 0 < t - s := sub_pos.mpr hst
    have hterm_nn : 0 ≤ A / (t - s) ^ α := div_nonneg hA (rpow_nonneg hts_pos.le α)
    have h1 : C_G * A / (t - s) ^ α ≤ max C_G (1 - θ₀)⁻¹ * (A / (t - s) ^ α) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hterm_nn
    have h2 : (1 - θ₀)⁻¹ * B ≤ max C_G (1 - θ₀)⁻¹ * B :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hB
    linarith
  · have hα0 : α = 0 := le_antisymm (not_lt.mp hα_pos) hα
    subst hα0
    obtain ⟨_C_G, _hC_G, hG⟩ :=
      ProbabilityTheory.exists_giaquinta_absorption hθ₀_nonneg hθ₀_lt zero_lt_one
    have h1θ_pos : 0 < (1 - θ₀)⁻¹ := inv_pos.mpr (sub_pos.mpr hθ₀_lt)
    refine ⟨(1 - θ₀)⁻¹, h1θ_pos, ?_⟩
    intro r₀ r₁ M A B f hA hB hf_nonneg hf_bdd hiter s t hs hst ht
    have hM : 0 ≤ M :=
      le_trans (hf_nonneg s ⟨hs, le_trans hst.le ht⟩) (hf_bdd s ⟨hs, le_trans hst.le ht⟩)
    have hiter' : ∀ s' t', r₀ ≤ s' → s' < t' → t' ≤ r₁ →
        f s' ≤ θ₀ * f t' + 0 / (t' - s') ^ (1 : ℝ) + (A + B) := fun s' t' hs' hst' ht' ↦ by
      have h := hiter s' t' hs' hst' ht'
      simp only [rpow_zero, div_one, zero_div, add_zero] at h ⊢
      linarith
    have hres := hG le_rfl (add_nonneg hA hB) hM hf_bdd hiter' s t hs hst ht
    simp only [mul_zero, zero_div, zero_add, rpow_zero, div_one] at hres ⊢
    exact hres

end EllipticPDE
