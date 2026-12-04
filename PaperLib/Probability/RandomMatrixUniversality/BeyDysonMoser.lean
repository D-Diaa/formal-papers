/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.DysonBump

/-!
# Dyson Brownian Motion Moser, Smooth-Bump Drift, and De Giorgi Iteration Estimates

This file establishes the localized singular-drift, Moser logarithmic Poincaré, and two-phase
De Giorgi iteration estimates for discrete Dyson Brownian motion:
1. Singular-drift + OU + Itô estimates for localized truncations and the Moser logarithmic test
   function (`smoothBump_drift_trunc_le`, `smoothBump_drift_moser_le`).
2. Reverse-Markov and Moser logarithmic Poincaré bad-set bounds
   (`card_ge_of_sum_ge_and_le_one`, `moser_poincare_bad_card_le`).
3. Two-phase De Giorgi iteration (`degiorgiExp`, `degiorgi_two_phase_decay`) handling both the
   doubly-exponential nonlinear phase and the sub-`R_min` linear phase.
-/

open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability
open scoped ENNReal NNReal BigOperators Matrix ComplexConjugate

@[expose] public section

noncomputable section

namespace ProbabilityTheory

/-! ### Section 1: Smooth-bump singular drift bounds and Moser logarithmic Poincaré -/

section SmoothBumpDriftMoser

/-- Combined singular Dyson drift, OU drift, and Itô Laplacian bound for `(smoothBump)^2 * q^2`
in De Giorgi iterations, absorbing near singular drift into half the Dirichlet form with zero
edge error. -/
theorem smoothBump_drift_trunc_le {κ' : ℝ} (hκ' : κ' ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∃ C_tr > (0 : ℝ), ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (N : ℕ), N₀ ≤ N →
      ∀ (z : Fin N → ℝ), StrictMono z → (∀ a : Fin N, |z a| ≤ 5) →
      ∀ (δ r₁ r₂ : ℝ), 0 ≤ δ → δ ≤ κ' / 32 → 0 < r₁ → r₁ < r₂ →
      r₂ + (r₂ - r₁) ≤ κ' / 16 → 1 ≤ (N : ℝ) * (r₂ - r₁) →
      8 * δ ≤ r₂ - r₁ →
      (∀ a : Fin N, (κ' / 4) * (N : ℝ) ≤ (a.val : ℝ) + 1 →
        (a.val : ℝ) + 1 ≤ (1 - κ' / 4) * (N : ℝ) →
        |z a - semicircleClassicalLocation N a.rev| ≤ δ) →
      ∀ (i : Fin N), κ' * (N : ℝ) ≤ (i.val : ℝ) + 1 →
        (i.val : ℝ) + 1 ≤ (1 - κ') * (N : ℝ) →
      ∀ (q : Fin N → ℝ), (∀ a, 0 ≤ q a) →
        let z₀ := semicircleClassicalLocation N i.rev
        let φ := smoothBump z₀ r₁ r₂
        let φ' := smoothBumpDeriv z₀ r₁ r₂
        let φ'' := smoothBumpDeriv2 z₀ r₁ r₂
        let S₃ := Finset.univ.filter (fun x : Fin N ↦ |z x - z₀| ≤ r₂ + (r₂ - r₁))
        ∑ x : Fin N,
          ((-(1 / 2 : ℝ) * z x +
              (N : ℝ)⁻¹ * ∑ y ∈ Finset.univ.erase x, (z x - z y)⁻¹) *
              (2 * φ (z x) * φ' (z x)) * q x ^ 2 +
            (1 / (2 * (N : ℝ))) *
              (2 * φ' (z x) ^ 2 + 2 * φ (z x) * φ'' (z x)) * q x ^ 2) ≤
          (1 / 2 : ℝ) * ∑ x : Fin N, ∑ y : Fin N,
              dysonRate z x y * (φ (z x) * q x - φ (z y) * q y) ^ 2 +
            (C_tr / (r₂ - r₁)) * ∑ x ∈ S₃, q x ^ 2 := by
  have hκ'_pos : 0 < κ' := hκ'.1
  have hκ2_mem : κ' / 2 ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by linarith, by linarith [hκ'.2]⟩
  obtain ⟨C_pv, hCpv_pos, N_pv, hNpv, hpv⟩ := abs_principal_value_sum_le_of_rigidity hκ2_mem
  set C_card : ℝ := 3 + 8 / κ'
  set C_tr : ℝ := 29 + 28 * C_card + 4 * (C_pv + 3 + 8 / κ')
  have hCtr_pos : 0 < C_tr := by dsimp only [C_tr, C_card]; positivity
  refine ⟨C_tr, hCtr_pos, max N_pv (Nat.ceil (32 / κ') + 1),
    le_trans hNpv (le_max_left _ _), fun N hN z hz_sm hedge δ r₁ r₂ hδ0 hδκ hr1 hr hr3κ
      hNw hδw hrig i hi1 hi2 q hq0 ↦ ?_⟩
  dsimp only
  have hN_pv : N_pv ≤ N := le_trans (le_max_left _ _) hN
  have hκN32 : 32 ≤ κ' * (N : ℝ) := by
    have h1 : (Nat.ceil (32 / κ') : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast Nat.le_of_succ_le (le_trans (le_max_right _ _) hN)
    linarith only [(div_le_iff₀ hκ'_pos).mp (le_trans (Nat.le_ceil _) h1)]
  have hN_pos : (0 : ℝ) < N := by nlinarith [hκ'_pos, hκN32]
  set w : ℝ := r₂ - r₁
  have hw : 0 < w := by dsimp only [w]; linarith
  set z₀ : ℝ := semicircleClassicalLocation N i.rev; set φ := smoothBump z₀ r₁ r₂
  set φ' := smoothBumpDeriv z₀ r₁ r₂; set φ'' := smoothBumpDeriv2 z₀ r₁ r₂
  obtain ⟨_, _, hf1_bd, hf2_bd, _⟩ := smoothBump_sq_c21 (z₀ := z₀) hr1 hr
  have hrig2 : ∀ a : Fin N, ((κ' / 2) / 2) * (N : ℝ) ≤ (a.val : ℝ) + 1 →
      (a.val : ℝ) + 1 ≤ (1 - (κ' / 2) / 2) * (N : ℝ) →
      |z a - semicircleClassicalLocation N a.rev| ≤ δ := fun a ha1 ha2 ↦
    hrig a (by linarith) (by linarith)
  let S₂ := Finset.univ.filter (fun x : Fin N ↦ |z x - z₀| ≤ r₂)
  let S₃ := Finset.univ.filter (fun x : Fin N ↦ |z x - z₀| ≤ r₂ + w)
  have hS2_sub : S₂ ⊆ S₃ := fun x hx ↦ by
    simp only [S₂, S₃, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; linarith
  have hout_van : ∀ x, x ∉ S₂ →
      φ (z x) = 0 ∧ φ' (z x) = 0 ∧ φ'' (z x) = 0 := fun x hx ↦ by
    simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hx
    exact ⟨smoothBump_of_le_abs hr hx.le, smoothBumpDeriv_of_le_abs hr hx.le,
      smoothBumpDeriv2_of_le_abs hr hx.le⟩
  have hou_ito : ∑ x : Fin N, (-(1 / 2 : ℝ) * z x * (2 * φ (z x) * φ' (z x)) * q x ^ 2 +
        (1 / (2 * (N : ℝ))) * (2 * φ' (z x) ^ 2 + 2 * φ (z x) * φ'' (z x)) * q x ^ 2) ≤
      (29 / w) * ∑ x ∈ S₃, q x ^ 2 := by
    have hpt : ∀ x : Fin N,
        -(1 / 2 : ℝ) * z x * (2 * φ (z x) * φ' (z x)) * q x ^ 2 +
          (1 / (2 * (N : ℝ))) * (2 * φ' (z x) ^ 2 + 2 * φ (z x) * φ'' (z x)) * q x ^ 2 ≤
        if x ∈ S₃ then (29 / w) * q x ^ 2 else 0 := fun x ↦ by
      by_cases hx : x ∈ S₂
      · have hx3 : x ∈ S₃ := hS2_sub hx
        simp only [hx3, ↓reduceIte]
        have h1 : |-(1 / 2 : ℝ) * z x * (2 * φ (z x) * φ' (z x))| ≤ 10 / w := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          calc (1 / 2 : ℝ) * |z x| * |2 * φ (z x) * φ' (z x)|
              ≤ (1 / 2 : ℝ) * 5 * (4 / w) :=
                mul_le_mul (mul_le_mul_of_nonneg_left (hedge x) (by norm_num))
                  (hf1_bd (z x)) (abs_nonneg _) (by norm_num)
            _ = 10 / w := by ring
        have h2 : |(1 / (2 * (N : ℝ))) * (2 * φ' (z x) ^ 2 + 2 * φ (z x) * φ'' (z x))| ≤
            19 / w := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * (N : ℝ)))]
          calc 1 / (2 * (N : ℝ)) * |2 * φ' (z x) ^ 2 + 2 * φ (z x) * φ'' (z x)|
              ≤ 1 / (2 * (N : ℝ)) * (38 / w ^ 2) :=
                mul_le_mul_of_nonneg_left (hf2_bd (z x)) (by positivity)
            _ = (19 / w) / ((N : ℝ) * w) := by field_simp [hN_pos.ne', hw.ne']; ring
            _ ≤ 19 / w := div_le_self (by positivity) hNw
        have hsum := add_le_add ((le_abs_self _).trans h1) ((le_abs_self _).trans h2)
        have hlin : -(1 / 2 : ℝ) * z x * (2 * φ (z x) * φ' (z x)) +
            (1 / (2 * (N : ℝ))) * (2 * φ' (z x) ^ 2 + 2 * φ (z x) * φ'' (z x)) ≤ 29 / w := by
          linarith only [hsum, show (10 : ℝ) / w + 19 / w = 29 / w by ring]
        calc _ = (-(1 / 2 : ℝ) * z x * (2 * φ (z x) * φ' (z x)) +
              (1 / (2 * (N : ℝ))) * (2 * φ' (z x) ^ 2 + 2 * φ (z x) * φ'' (z x))) *
              q x ^ 2 := by ring
          _ ≤ (29 / w) * q x ^ 2 := mul_le_mul_of_nonneg_right hlin (sq_nonneg _)
      · obtain ⟨h0, h1, h2⟩ := hout_van x hx
        rw [h0, h1, h2]; simp only [mul_zero, zero_mul, zero_pow (by norm_num : 2 ≠ 0), add_zero]
        split_ifs <;> positivity
    calc ∑ x : Fin N, _ ≤ ∑ x : Fin N, (if x ∈ S₃ then (29 / w) * q x ^ 2 else 0) :=
          Finset.sum_le_sum fun x _ ↦ hpt x
      _ = (29 / w) * ∑ x ∈ S₃, q x ^ 2 := by
          rw [← Finset.sum_filter, Finset.mul_sum]
          have hfe : Finset.univ.filter (fun x ↦ x ∈ S₃) = S₃ := by ext x; simp
          rw [hfe]
  let isSpNear : Fin N → Fin N → Prop := fun x y ↦ x ≠ y ∧ |z x - z y| ≤ w
  let isSpFar : Fin N → Fin N → Prop := fun x y ↦ x ≠ y ∧ w < |z x - z y|
  have hisNear_symm : ∀ x y : Fin N, isSpNear y x ↔ isSpNear x y := fun x y ↦ by
    dsimp only [isSpNear]; rw [ne_comm, abs_sub_comm]
  have hnear_drift : ∑ x : Fin N, (N : ℝ)⁻¹ *
        (∑ y ∈ Finset.univ.filter (fun y ↦ isSpNear x y), (z x - z y)⁻¹) *
        (2 * φ (z x) * φ' (z x)) * q x ^ 2 ≤
      (1 / 2 : ℝ) * (∑ x : Fin N, ∑ y : Fin N,
          dysonRate z x y * (φ (z x) * q x - φ (z y) * q y) ^ 2) +
        (28 * C_card / w) * ∑ x ∈ S₃, q x ^ 2 := by
    have hsymm_eq : ∑ x : Fin N, (N : ℝ)⁻¹ *
          (∑ y ∈ Finset.univ.filter (fun y ↦ isSpNear x y), (z x - z y)⁻¹) *
          (2 * φ (z x) * φ' (z x)) * q x ^ 2 =
        ∑ x : Fin N, ∑ y : Fin N, if isSpNear x y then
          (N : ℝ)⁻¹ * ((φ (z x) * φ' (z x) * q x ^ 2 -
            φ (z y) * φ' (z y) * q y ^ 2) / (z x - z y)) else 0 := by
      have hA : ∀ x : Fin N, (N : ℝ)⁻¹ *
            (∑ y ∈ Finset.univ.filter (fun y ↦ isSpNear x y), (z x - z y)⁻¹) *
            (2 * φ (z x) * φ' (z x)) * q x ^ 2 =
          2 * ∑ y : Fin N, if isSpNear x y then
            (N : ℝ)⁻¹ * (φ (z x) * φ' (z x) * q x ^ 2 / (z x - z y)) else 0 := fun x ↦ by
        rw [← Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hswap : ∑ x : Fin N, ∑ y : Fin N, (if isSpNear x y then
            (N : ℝ)⁻¹ * (φ (z y) * φ' (z y) * q y ^ 2 / (z x - z y)) else 0) =
          -(∑ x : Fin N, ∑ y : Fin N, if isSpNear x y then
            (N : ℝ)⁻¹ * (φ (z x) * φ' (z x) * q x ^ 2 / (z x - z y)) else 0) := by
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hxy : isSpNear x y
        · simp only [hxy, (hisNear_symm x y).mpr hxy, ↓reduceIte]
          rw [show z y - z x = -(z x - z y) by ring, div_neg, mul_neg]
        · simp only [hxy, (hisNear_symm x y).not.mpr hxy, ↓reduceIte, neg_zero]
      have hsub : ∑ x : Fin N, ∑ y : Fin N, (if isSpNear x y then
            (N : ℝ)⁻¹ * ((φ (z x) * φ' (z x) * q x ^ 2 -
              φ (z y) * φ' (z y) * q y ^ 2) / (z x - z y)) else 0) =
          (∑ x : Fin N, ∑ y : Fin N, if isSpNear x y then
            (N : ℝ)⁻¹ * (φ (z x) * φ' (z x) * q x ^ 2 / (z x - z y)) else 0) -
          (∑ x : Fin N, ∑ y : Fin N, if isSpNear x y then
            (N : ℝ)⁻¹ * (φ (z y) * φ' (z y) * q y ^ 2 / (z x - z y)) else 0) := by
        simp_rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hxy : isSpNear x y <;> simp only [hxy, ↓reduceIte, sub_self]; ring
      simp_rw [hA, ← Finset.mul_sum]; linarith only [hswap, hsub]
    rw [hsymm_eq]
    have hpt_pair : ∀ x y : Fin N,
        (if isSpNear x y then
          (N : ℝ)⁻¹ * ((φ (z x) * φ' (z x) * q x ^ 2 -
            φ (z y) * φ' (z y) * q y ^ 2) / (z x - z y)) else 0) ≤
        (1 / 2 : ℝ) * (dysonRate z x y * (φ (z x) * q x - φ (z y) * q y) ^ 2) +
          (if isSpNear x y ∧ x ∈ S₃ ∧ y ∈ S₃ then
            (14 / ((N : ℝ) * w ^ 2)) * (q x ^ 2 + q y ^ 2) else 0) := fun x y ↦ by
      have hdir_nn : 0 ≤ (1 / 2 : ℝ) *
          (dysonRate z x y * (φ (z x) * q x - φ (z y) * q y) ^ 2) :=
        mul_nonneg (by norm_num) (mul_nonneg (dysonRate_nonneg z x y) (sq_nonneg _))
      by_cases hxy : isSpNear x y
      · by_cases hsupp : x ∈ S₂ ∨ y ∈ S₂
        · have hmem : x ∈ S₃ ∧ y ∈ S₃ := by
            rcases hsupp with hx2 | hy2
            · have hx' : |z x - z₀| ≤ r₂ := (Finset.mem_filter.mp hx2).2
              have hy' : |z y - z₀| ≤ r₂ + w := by
                have heq : z y - z₀ = (z y - z x) + (z x - z₀) := by ring
                rw [heq]; linarith only [abs_add_le (z y - z x) (z x - z₀),
                  abs_sub_comm (z y) (z x), hx', hxy.2]
              exact ⟨hS2_sub hx2, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy'⟩⟩
            · have hy' : |z y - z₀| ≤ r₂ := (Finset.mem_filter.mp hy2).2
              have hx' : |z x - z₀| ≤ r₂ + w := by
                have heq : z x - z₀ = (z x - z y) + (z y - z₀) := by ring
                rw [heq]; linarith only [abs_add_le (z x - z y) (z y - z₀), hy', hxy.2]
              exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx'⟩, hS2_sub hy2⟩
          simp only [hxy, hmem.1, hmem.2, and_self, ↓reduceIte]
          exact smoothBump_near_trunc_pair_le hN_pos hz_sm hr1 hr hq0 hxy.1
        · push Not at hsupp
          obtain ⟨hx0, hx1', _⟩ := hout_van x hsupp.1
          obtain ⟨hy0, hy1', _⟩ := hout_van y hsupp.2
          simp only [hxy, ↓reduceIte, hx0, hx1', hy0, hy1', mul_zero, zero_mul,
            sub_self, zero_div, zero_pow two_ne_zero, zero_add]
          split_ifs <;> positivity
      · simp only [hxy, false_and, ↓reduceIte, add_zero]; exact hdir_nn
    have hsum_14 : ∑ x : Fin N, ∑ y : Fin N,
          (if isSpNear x y ∧ x ∈ S₃ ∧ y ∈ S₃ then
            (14 / ((N : ℝ) * w ^ 2)) * (q x ^ 2 + q y ^ 2) else 0) ≤
        (28 * C_card / w) * ∑ x ∈ S₃, q x ^ 2 := by
      have hsymm_q : ∑ x : Fin N, ∑ y : Fin N,
            (if isSpNear x y ∧ x ∈ S₃ ∧ y ∈ S₃ then
              (14 / ((N : ℝ) * w ^ 2)) * (q x ^ 2 + q y ^ 2) else 0) ≤
          ∑ x ∈ S₃, (28 / ((N : ℝ) * w ^ 2)) *
            ((Finset.univ.filter (fun y ↦ isSpNear x y)).card : ℝ) * q x ^ 2 := by
        have h1 : ∑ x : Fin N, ∑ y : Fin N,
              (if isSpNear x y ∧ x ∈ S₃ ∧ y ∈ S₃ then
                (14 / ((N : ℝ) * w ^ 2)) * (q x ^ 2 + q y ^ 2) else 0) =
            2 * ∑ x : Fin N, ∑ y : Fin N,
              if isSpNear x y ∧ x ∈ S₃ ∧ y ∈ S₃ then
                (14 / ((N : ℝ) * w ^ 2)) * q x ^ 2 else 0 := by
          have hsp : ∑ x : Fin N, ∑ y : Fin N,
                (if isSpNear x y ∧ x ∈ S₃ ∧ y ∈ S₃ then
                  (14 / ((N : ℝ) * w ^ 2)) * (q x ^ 2 + q y ^ 2) else 0) =
              (∑ x : Fin N, ∑ y : Fin N, if isSpNear x y ∧ x ∈ S₃ ∧ y ∈ S₃ then
                (14 / ((N : ℝ) * w ^ 2)) * q x ^ 2 else 0) +
              (∑ x : Fin N, ∑ y : Fin N, if isSpNear x y ∧ x ∈ S₃ ∧ y ∈ S₃ then
                (14 / ((N : ℝ) * w ^ 2)) * q y ^ 2 else 0) := by
            simp_rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
            split_ifs
            · ring
            · rw [add_zero]
          have hsw : ∑ x : Fin N, ∑ y : Fin N,
                (if isSpNear x y ∧ x ∈ S₃ ∧ y ∈ S₃ then
                  (14 / ((N : ℝ) * w ^ 2)) * q y ^ 2 else 0) =
              ∑ x : Fin N, ∑ y : Fin N, if isSpNear x y ∧ x ∈ S₃ ∧ y ∈ S₃ then
                (14 / ((N : ℝ) * w ^ 2)) * q x ^ 2 else 0 := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
              have heq : (isSpNear y x ∧ y ∈ S₃ ∧ x ∈ S₃) ↔
                  (isSpNear x y ∧ x ∈ S₃ ∧ y ∈ S₃) := by
                rw [hisNear_symm, and_comm (a := y ∈ S₃)]
              simp only [heq]
          rw [hsp, hsw, ← two_mul]
        rw [h1, Finset.mul_sum]
        calc ∑ x : Fin N, 2 * ∑ y : Fin N,
              (if isSpNear x y ∧ x ∈ S₃ ∧ y ∈ S₃ then
                (14 / ((N : ℝ) * w ^ 2)) * q x ^ 2 else 0)
            ≤ ∑ x : Fin N, if x ∈ S₃ then 2 * ∑ y : Fin N,
                (if isSpNear x y then (14 / ((N : ℝ) * w ^ 2)) * q x ^ 2 else 0) else 0 := by
              refine Finset.sum_le_sum fun x _ ↦ ?_
              by_cases hx : x ∈ S₃
              · simp only [hx, ↓reduceIte]
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦ ?_) (by norm_num)
                by_cases hxy : isSpNear x y
                · by_cases hy : y ∈ S₃ <;> simp only [hxy, hy, and_self, and_false,
                    ↓reduceIte, le_rfl]
                  positivity
                · simp only [hxy, false_and, ↓reduceIte, le_rfl]
              · simp only [hx, false_and, and_false, ↓reduceIte, Finset.sum_const_zero, mul_zero,
                  le_rfl]
          _ = ∑ x ∈ S₃, (28 / ((N : ℝ) * w ^ 2)) *
                ((Finset.univ.filter (fun y ↦ isSpNear x y)).card : ℝ) * q x ^ 2 := by
              rw [← Finset.sum_filter]
              have hfe : Finset.univ.filter (fun x ↦ x ∈ S₃) = S₃ := by ext x; simp
              rw [hfe]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
      refine hsymm_q.trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x hx ↦ ?_
      have hbx := smoothBump_mem_bulk hκ' (by linarith : 16 ≤ κ' * N) hz_sm.monotone hδκ hr3κ
        hrig hi1 hi2 (Finset.mem_filter.mp hx).2
      have hc := bulk_card_spNear_le hκ' hκN32 hz_sm.monotone hδκ hw hNw hδw hrig hbx.1 hbx.2
      calc (28 / ((N : ℝ) * w ^ 2)) *
            ((Finset.univ.filter (fun y ↦ isSpNear x y)).card : ℝ) * q x ^ 2
          ≤ (28 / ((N : ℝ) * w ^ 2)) * (C_card * (N : ℝ) * w) * q x ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hc (by positivity)) (sq_nonneg _)
        _ = (28 * C_card / w) * q x ^ 2 := by field_simp [hN_pos.ne', hw.ne']
    calc ∑ x : Fin N, ∑ y : Fin N, _
        ≤ ∑ x : Fin N, ∑ y : Fin N,
            ((1 / 2 : ℝ) * (dysonRate z x y * (φ (z x) * q x - φ (z y) * q y) ^ 2) +
              if isSpNear x y ∧ x ∈ S₃ ∧ y ∈ S₃ then
                (14 / ((N : ℝ) * w ^ 2)) * (q x ^ 2 + q y ^ 2) else 0) :=
          Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ hpt_pair x y
      _ = (1 / 2 : ℝ) * (∑ x : Fin N, ∑ y : Fin N,
            dysonRate z x y * (φ (z x) * q x - φ (z y) * q y) ^ 2) +
          ∑ x : Fin N, ∑ y : Fin N,
            (if isSpNear x y ∧ x ∈ S₃ ∧ y ∈ S₃ then
              (14 / ((N : ℝ) * w ^ 2)) * (q x ^ 2 + q y ^ 2) else 0) := by
          simp_rw [Finset.sum_add_distrib]; rw [Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ _ := add_le_add le_rfl hsum_14
  have hfar_drift : ∑ x : Fin N, (N : ℝ)⁻¹ *
        (∑ y ∈ Finset.univ.filter (fun y ↦ isSpFar x y), (z x - z y)⁻¹) *
        (2 * φ (z x) * φ' (z x)) * q x ^ 2 ≤
      (4 * (C_pv + 3 + 8 / κ') / w) * ∑ x ∈ S₃, q x ^ 2 := by
    let L : ℕ := Nat.floor ((N : ℝ) * w)
    have hL_pos : 1 ≤ L := Nat.le_floor (by exact_mod_cast hNw)
    have hLδ : (N : ℝ) * δ ≤ (L : ℝ) / 4 := by
      have h1 : (1 : ℝ) ≤ L := by exact_mod_cast hL_pos
      nlinarith [Nat.lt_floor_add_one ((N : ℝ) * w), h1, hδw, hN_pos]
    have hpt : ∀ x : Fin N, (N : ℝ)⁻¹ *
          (∑ y ∈ Finset.univ.filter (fun y ↦ isSpFar x y), (z x - z y)⁻¹) *
          (2 * φ (z x) * φ' (z x)) * q x ^ 2 ≤
        if x ∈ S₃ then (4 * (C_pv + 3 + 8 / κ') / w) * q x ^ 2 else 0 := fun x ↦ by
      by_cases hx : x ∈ S₂
      · have hx3 : x ∈ S₃ := hS2_sub hx
        simp only [hx3, ↓reduceIte]
        have hbx := smoothBump_mem_bulk hκ' (by linarith : 16 ≤ κ' * N) hz_sm.monotone hδκ
          (by linarith : r₂ ≤ κ' / 16) hrig hi1 hi2 (Finset.mem_filter.mp hx).2
        have hpv_x := hpv N hN_pv z hz_sm.monotone δ hδ0 (by linarith : δ ≤ (κ' / 2) / 16)
          hrig2 L hL_pos hLδ x hbx.1 hbx.2
        have hfar_pv := bulk_pv_spFar_le hκ' hκN32 hz_sm.monotone hδκ hw hNw hδw hrig
          hbx.1 hbx.2 hpv_x
        calc _ ≤ |(N : ℝ)⁻¹ *
            (∑ y ∈ Finset.univ.filter (fun y ↦ isSpFar x y), (z x - z y)⁻¹) *
              (2 * φ (z x) * φ' (z x)) * q x ^ 2| := le_abs_self _
          _ = |(N : ℝ)⁻¹ *
              ∑ y ∈ Finset.univ.filter (fun y ↦ isSpFar x y), (z x - z y)⁻¹| *
              |2 * φ (z x) * φ' (z x)| * q x ^ 2 := by
              rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (q x))]
          _ ≤ (C_pv + 3 + 8 / κ') * (4 / w) * q x ^ 2 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul hfar_pv (hf1_bd (z x)) (abs_nonneg _) (by positivity)) (sq_nonneg _)
          _ = (4 * (C_pv + 3 + 8 / κ') / w) * q x ^ 2 := by ring
      · obtain ⟨h0, h1, _⟩ := hout_van x hx
        rw [h0, h1]; simp only [mul_zero, zero_mul]
        split_ifs <;> positivity
    calc ∑ x : Fin N, _ ≤ ∑ x : Fin N,
          (if x ∈ S₃ then (4 * (C_pv + 3 + 8 / κ') / w) * q x ^ 2 else 0) :=
          Finset.sum_le_sum fun x _ ↦ hpt x
      _ = (4 * (C_pv + 3 + 8 / κ') / w) * ∑ x ∈ S₃, q x ^ 2 := by
          rw [← Finset.sum_filter, Finset.mul_sum]
          have hfe : Finset.univ.filter (fun x ↦ x ∈ S₃) = S₃ := by ext x; simp
          rw [hfe]
  have hsplit_tot : ∑ x : Fin N,
        ((-(1 / 2 : ℝ) * z x +
            (N : ℝ)⁻¹ * ∑ y ∈ Finset.univ.erase x, (z x - z y)⁻¹) *
            (2 * φ (z x) * φ' (z x)) * q x ^ 2 +
          (1 / (2 * (N : ℝ))) *
            (2 * φ' (z x) ^ 2 + 2 * φ (z x) * φ'' (z x)) * q x ^ 2) =
      (∑ x : Fin N, (-(1 / 2 : ℝ) * z x * (2 * φ (z x) * φ' (z x)) * q x ^ 2 +
        (1 / (2 * (N : ℝ))) * (2 * φ' (z x) ^ 2 + 2 * φ (z x) * φ'' (z x)) * q x ^ 2)) +
      (∑ x : Fin N, (N : ℝ)⁻¹ *
        (∑ y ∈ Finset.univ.filter (fun y ↦ isSpNear x y), (z x - z y)⁻¹) *
        (2 * φ (z x) * φ' (z x)) * q x ^ 2) +
      (∑ x : Fin N, (N : ℝ)⁻¹ *
        (∑ y ∈ Finset.univ.filter (fun y ↦ isSpFar x y), (z x - z y)⁻¹) *
        (2 * φ (z x) * φ' (z x)) * q x ^ 2) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have herase : ∑ y ∈ Finset.univ.erase x, (z x - z y)⁻¹ =
        (∑ y ∈ Finset.univ.filter (fun y ↦ isSpNear x y), (z x - z y)⁻¹) +
        (∑ y ∈ Finset.univ.filter (fun y ↦ isSpFar x y), (z x - z y)⁻¹) := by
      have h1 : Finset.univ.filter (fun y ↦ isSpNear x y) =
          (Finset.univ.erase x).filter (fun y ↦ |z x - z y| ≤ w) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_erase, true_and,
          and_true, isSpNear]
        exact ⟨fun ⟨hne, h⟩ ↦ ⟨hne.symm, h⟩, fun ⟨hne, h⟩ ↦ ⟨hne.symm, h⟩⟩
      have h2 : Finset.univ.filter (fun y ↦ isSpFar x y) =
          (Finset.univ.erase x).filter (fun y ↦ ¬ |z x - z y| ≤ w) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_erase, true_and,
          and_true, isSpFar, not_le]
        exact ⟨fun ⟨hne, h⟩ ↦ ⟨hne.symm, h⟩, fun ⟨hne, h⟩ ↦ ⟨hne.symm, h⟩⟩
      rw [h1, h2, Finset.sum_filter_add_sum_filter_not]
    rw [herase]; ring
  rw [hsplit_tot]
  have hC : C_tr / w = 29 / w + 28 * C_card / w + 4 * (C_pv + 3 + 8 / κ') / w := by
    dsimp only [C_tr]; ring
  have hCmul : (C_tr / w) * ∑ x ∈ S₃, q x ^ 2 =
      (29 / w) * ∑ x ∈ S₃, q x ^ 2 + (28 * C_card / w) * ∑ x ∈ S₃, q x ^ 2 +
      (4 * (C_pv + 3 + 8 / κ') / w) * ∑ x ∈ S₃, q x ^ 2 := by rw [hC]; ring
  linarith only [hou_ito, hnear_drift, hfar_drift, hCmul]

private theorem smoothBump_near_moser_pair_le {N : ℕ} (hN_pos : (0 : ℝ) < N)
    {z : Fin N → ℝ} (hz_sm : StrictMono z) {z₀ r₁ r₂ : ℝ}
    (hr1 : 0 < r₁) (hr : r₁ < r₂)
    {u : Fin N → ℝ} (hu0 : ∀ a, 0 ≤ u a) (hu1 : ∀ a, u a ≤ 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {x y : Fin N} (hne : x ≠ y) :
    let φ := smoothBump z₀ r₁ r₂
    let φ' := smoothBumpDeriv z₀ r₁ r₂
    let w := r₂ - r₁
    let g : Fin N → ℝ := fun a ↦ -Real.log (u a + ε) + Real.log (1 + ε)
    (N : ℝ)⁻¹ * ((φ (z x) * φ' (z x) * g x - φ (z y) * φ' (z y) * g y) / (z x - z y)) ≤
      (1 / 4 : ℝ) * (dysonRate z x y *
          (φ (z x) * Real.sqrt ((u y + ε) / (u x + ε)) -
            φ (z y) * Real.sqrt ((u x + ε) / (u y + ε))) ^ 2) +
        (24 / ((N : ℝ) * w ^ 2)) * (1 + Real.log (2 / ε)) := by
  intro φ φ' w g
  have hw : 0 < w := by dsimp only [w]; linarith
  have hzne : z x ≠ z y := hz_sm.injective.ne hne
  have hz_abs : 0 < |z x - z y| := abs_pos.mpr (sub_ne_zero.mpr hzne)
  obtain ⟨_, _, hb1, _, _⟩ := smoothBump_c21 (z₀ := z₀) hr1 hr
  have hmx := smoothBump_mem_Icc z₀ r₁ r₂ (z x)
  have hmy := smoothBump_mem_Icc z₀ r₁ r₂ (z y)
  have hM_pos : 0 ≤ Real.log (2 / ε) := Real.log_nonneg (by rw [one_le_div hε0]; linarith)
  have hg_bounds : ∀ a, 0 ≤ g a ∧ g a ≤ Real.log (2 / ε) := fun a ↦ by
    have ha_pos : 0 < u a + ε := by linarith [hu0 a]
    have h1 : Real.log (u a + ε) ≤ Real.log (1 + ε) :=
      Real.log_le_log ha_pos (by linarith [hu1 a])
    have h2 : g a = Real.log ((1 + ε) / (u a + ε)) := by
      dsimp only [g]; rw [Real.log_div (by linarith) ha_pos.ne']; ring
    have h3 : (1 + ε) / (u a + ε) ≤ 2 / ε := by
      rw [div_le_div_iff₀ ha_pos hε0]; nlinarith [hu0 a, hε1]
    exact ⟨by dsimp only [g]; linarith,
      by rw [h2]; exact Real.log_le_log (div_pos (by linarith) ha_pos) h3⟩
  have hg_diff_eq : g x - g y = Real.log ((u y + ε) / (u x + ε)) := by
    have hx_pos : 0 < u x + ε := by linarith [hu0 x]
    have hy_pos : 0 < u y + ε := by linarith [hu0 y]
    dsimp only [g]
    rw [Real.log_div hy_pos.ne' hx_pos.ne']; ring
  have hg_diff_abs : |g x - g y| ≤ Real.log (2 / ε) := by
    have hx := hg_bounds x; have hy := hg_bounds y
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hg_avg : |(g x + g y) / 2| ≤ Real.log (2 / ε) := by
    have hx := hg_bounds x; have hy := hg_bounds y
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hφ_lip : |φ (z x) - φ (z y)| ≤ (2 / w) * |z x - z y| :=
    smoothBump_lip (z₀ := z₀) hr1 hr (z x) (z y)
  have hφ'_lip : |φ' (z x) - φ' (z y)| ≤ (15 / w ^ 2) * |z x - z y| :=
    smoothBumpDeriv_lip (z₀ := z₀) hr1 hr (z x) (z y)
  have ha_diff : |(φ (z x) * φ' (z x) - φ (z y) * φ' (z y)) / (z x - z y)| ≤ 19 / w ^ 2 := by
    rw [abs_div, div_le_iff₀ hz_abs]
    have hsp : φ (z x) * φ' (z x) - φ (z y) * φ' (z y) =
        (φ (z x) - φ (z y)) * φ' (z x) + φ (z y) * (φ' (z x) - φ' (z y)) := by ring
    rw [hsp]
    calc |(φ (z x) - φ (z y)) * φ' (z x) + φ (z y) * (φ' (z x) - φ' (z y))|
        ≤ |φ (z x) - φ (z y)| * |φ' (z x)| + |φ (z y)| * |φ' (z x) - φ' (z y)| :=
          (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
      _ ≤ ((2 / w) * |z x - z y|) * (2 / w) + 1 * ((15 / w ^ 2) * |z x - z y|) :=
          add_le_add (mul_le_mul hφ_lip (hb1 (z x)) (abs_nonneg _) (by positivity))
            (mul_le_mul (by rw [abs_of_nonneg hmy.1]; exact hmy.2) hφ'_lip (abs_nonneg _)
              zero_le_one)
      _ = 19 / w ^ 2 * |z x - z y| := by field_simp [hw.ne']; ring
  have ha_avg : |(φ (z x) * φ' (z x) + φ (z y) * φ' (z y)) / 2| ≤
      (2 / w) * min (φ (z x)) (φ (z y)) + (2 / w ^ 2) * |z x - z y| := by
    rw [abs_div, show |(2 : ℝ)| = 2 by norm_num, div_le_iff₀ two_pos]
    have htri : |φ (z x) * φ' (z x) + φ (z y) * φ' (z y)| ≤
        (2 / w) * (φ (z x) + φ (z y)) := by
      calc |φ (z x) * φ' (z x) + φ (z y) * φ' (z y)|
          ≤ |φ (z x)| * |φ' (z x)| + |φ (z y)| * |φ' (z y)| :=
            (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
        _ ≤ φ (z x) * (2 / w) + φ (z y) * (2 / w) := by
            rw [abs_of_nonneg hmx.1, abs_of_nonneg hmy.1]
            exact add_le_add (mul_le_mul_of_nonneg_left (hb1 (z x)) hmx.1)
              (mul_le_mul_of_nonneg_left (hb1 (z y)) hmy.1)
        _ = (2 / w) * (φ (z x) + φ (z y)) := by ring
    have hmin : φ (z x) + φ (z y) ≤ 2 * min (φ (z x)) (φ (z y)) + |φ (z x) - φ (z y)| := by
      rcases le_total (φ (z x)) (φ (z y)) with hle | hle
      · rw [min_eq_left hle, abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
      · rw [min_eq_right hle, abs_of_nonneg (by linarith)]; linarith
    calc |φ (z x) * φ' (z x) + φ (z y) * φ' (z y)|
        ≤ (2 / w) * (2 * min (φ (z x)) (φ (z y)) + |φ (z x) - φ (z y)|) :=
          htri.trans (mul_le_mul_of_nonneg_left hmin (by positivity))
      _ ≤ (2 / w) * (2 * min (φ (z x)) (φ (z y)) + (2 / w) * |z x - z y|) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl hφ_lip) (by positivity)
      _ = ((2 / w) * min (φ (z x)) (φ (z y)) + (2 / w ^ 2) * |z x - z y|) * 2 := by
          field_simp [hw.ne']
  set D_xy : ℝ := |φ (z x) * Real.sqrt ((u y + ε) / (u x + ε)) -
    φ (z y) * Real.sqrt ((u x + ε) / (u y + ε))|
  have hmos := moser_log_abs_le (a := u x + ε) (b := u y + ε)
    hmx.1 hmy.1 (by linarith [hu0 x]) (by linarith [hu0 y])
  have hpart1 : (N : ℝ)⁻¹ * (((φ (z x) * φ' (z x) + φ (z y) * φ' (z y)) / 2) *
        ((g x - g y) / (z x - z y))) ≤
      (1 / 4 : ℝ) * (dysonRate z x y *
          (φ (z x) * Real.sqrt ((u y + ε) / (u x + ε)) -
            φ (z y) * Real.sqrt ((u x + ε) / (u y + ε))) ^ 2) +
        (24 / ((N : ℝ) * w ^ 2)) + (2 / ((N : ℝ) * w ^ 2)) * Real.log (2 / ε) := by
    have hyoung : (4 / ((N : ℝ) * w)) * (D_xy / |z x - z y|) ≤
        (1 / 4 : ℝ) * (dysonRate z x y *
          (φ (z x) * Real.sqrt ((u y + ε) / (u x + ε)) -
            φ (z y) * Real.sqrt ((u x + ε) / (u y + ε))) ^ 2) +
        16 / ((N : ℝ) * w ^ 2) := by
      rw [dysonRate_of_ne z hne]
      have hDsq : (φ (z x) * Real.sqrt ((u y + ε) / (u x + ε)) -
          φ (z y) * Real.sqrt ((u x + ε) / (u y + ε))) ^ 2 = D_xy ^ 2 := (sq_abs _).symm
      rw [hDsq]
      have hsq : 0 ≤ (D_xy / (2 * |z x - z y|) - 4 / w) ^ 2 := sq_nonneg _
      have hexp : (4 / w) * (D_xy / |z x - z y|) ≤
          (1 / 4 : ℝ) * (D_xy ^ 2 / (z x - z y) ^ 2) + 16 / w ^ 2 := by
        have h1 : (D_xy / (2 * |z x - z y|)) ^ 2 =
            (1 / 4 : ℝ) * (D_xy ^ 2 / (z x - z y) ^ 2) := by
          rw [div_pow, mul_pow, sq_abs (z x - z y)]
          field_simp [sub_ne_zero.mpr hzne]; ring
        have h2 : 2 * (D_xy / (2 * |z x - z y|)) * (4 / w) = (4 / w) * (D_xy / |z x - z y|) := by
          ring
        have h3 : (4 / w) ^ 2 = 16 / w ^ 2 := by rw [div_pow]; norm_num
        nlinarith only [hsq, h1, h2, h3]
      have hmul := mul_le_mul_of_nonneg_left hexp (inv_pos.mpr hN_pos).le
      have hl : (N : ℝ)⁻¹ * ((4 / w) * (D_xy / |z x - z y|)) =
          (4 / ((N : ℝ) * w)) * (D_xy / |z x - z y|) := by field_simp [hN_pos.ne', hw.ne']
      have hr' : (N : ℝ)⁻¹ * ((1 / 4 : ℝ) * (D_xy ^ 2 / (z x - z y) ^ 2) + 16 / w ^ 2) =
          (1 / 4 : ℝ) * (((N : ℝ) * (z x - z y) ^ 2)⁻¹ * D_xy ^ 2) +
            16 / ((N : ℝ) * w ^ 2) := by
        field_simp [hN_pos.ne', hw.ne', sub_ne_zero.mpr hzne]
      linarith only [hmul, hl, hr']
    calc (N : ℝ)⁻¹ * (((φ (z x) * φ' (z x) + φ (z y) * φ' (z y)) / 2) *
          ((g x - g y) / (z x - z y)))
        ≤ |(N : ℝ)⁻¹ * (((φ (z x) * φ' (z x) + φ (z y) * φ' (z y)) / 2) *
          ((g x - g y) / (z x - z y)))| := le_abs_self _
      _ = (N : ℝ)⁻¹ * (|(φ (z x) * φ' (z x) + φ (z y) * φ' (z y)) / 2| *
          (|g x - g y| / |z x - z y|)) := by
          rw [abs_mul, abs_mul, abs_div (g x - g y), abs_of_pos (inv_pos.mpr hN_pos)]
      _ ≤ (N : ℝ)⁻¹ * (((2 / w) * min (φ (z x)) (φ (z y)) + (2 / w ^ 2) * |z x - z y|) *
          (|g x - g y| / |z x - z y|)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right ha_avg (by positivity)) (by positivity)
      _ = (2 / ((N : ℝ) * w)) * ((min (φ (z x)) (φ (z y)) * |g x - g y|) / |z x - z y|) +
          (2 / ((N : ℝ) * w ^ 2)) * |g x - g y| := by
          field_simp [hN_pos.ne', hw.ne', hz_abs.ne']
      _ ≤ (2 / ((N : ℝ) * w)) * ((2 * D_xy + 2 * |φ (z x) - φ (z y)|) / |z x - z y|) +
          (2 / ((N : ℝ) * w ^ 2)) * Real.log (2 / ε) :=
          add_le_add (mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (by rw [hg_diff_eq]; exact hmos) hz_abs.le) (by positivity))
            (mul_le_mul_of_nonneg_left hg_diff_abs (by positivity))
      _ = (4 / ((N : ℝ) * w)) * (D_xy / |z x - z y|) +
          (4 / ((N : ℝ) * w)) * (|φ (z x) - φ (z y)| / |z x - z y|) +
          (2 / ((N : ℝ) * w ^ 2)) * Real.log (2 / ε) := by ring
      _ ≤ ((1 / 4 : ℝ) * (dysonRate z x y *
            (φ (z x) * Real.sqrt ((u y + ε) / (u x + ε)) -
              φ (z y) * Real.sqrt ((u x + ε) / (u y + ε))) ^ 2) +
            16 / ((N : ℝ) * w ^ 2)) +
          (4 / ((N : ℝ) * w)) * (2 / w) +
          (2 / ((N : ℝ) * w ^ 2)) * Real.log (2 / ε) := by
          refine add_le_add (add_le_add hyoung ?_) le_rfl
          exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hz_abs).mpr hφ_lip) (by positivity)
      _ = (1 / 4 : ℝ) * (dysonRate z x y *
            (φ (z x) * Real.sqrt ((u y + ε) / (u x + ε)) -
              φ (z y) * Real.sqrt ((u x + ε) / (u y + ε))) ^ 2) +
          24 / ((N : ℝ) * w ^ 2) + (2 / ((N : ℝ) * w ^ 2)) * Real.log (2 / ε) := by
          field_simp [hN_pos.ne', hw.ne']; ring
  have hpart2 : (N : ℝ)⁻¹ * (((φ (z x) * φ' (z x) - φ (z y) * φ' (z y)) / (z x - z y)) *
        ((g x + g y) / 2)) ≤ (19 / ((N : ℝ) * w ^ 2)) * Real.log (2 / ε) := by
    calc _ ≤ |(N : ℝ)⁻¹ * (((φ (z x) * φ' (z x) - φ (z y) * φ' (z y)) / (z x - z y)) *
          ((g x + g y) / 2))| := le_abs_self _
      _ = (N : ℝ)⁻¹ * (|(φ (z x) * φ' (z x) - φ (z y) * φ' (z y)) / (z x - z y)| *
          |(g x + g y) / 2|) := by rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
      _ ≤ (N : ℝ)⁻¹ * ((19 / w ^ 2) * Real.log (2 / ε)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul ha_diff hg_avg (abs_nonneg _) (by positivity)) (by positivity)
      _ = (19 / ((N : ℝ) * w ^ 2)) * Real.log (2 / ε) := by field_simp [hN_pos.ne', hw.ne']
  rw [moser_log_drift_pair_eq hzne, mul_add]
  have h24 : (24 / ((N : ℝ) * w ^ 2)) * (1 + Real.log (2 / ε)) =
      24 / ((N : ℝ) * w ^ 2) + (2 / ((N : ℝ) * w ^ 2)) * Real.log (2 / ε) +
      (19 / ((N : ℝ) * w ^ 2)) * Real.log (2 / ε) +
      (3 / ((N : ℝ) * w ^ 2)) * Real.log (2 / ε) := by ring
  linarith only [hpart1, hpart2, h24,
    show 0 ≤ (3 / ((N : ℝ) * w ^ 2)) * Real.log (2 / ε) by positivity]

/-- Combined singular Dyson drift, OU drift, and Itô Laplacian bound for the Moser logarithmic
test function `g x = -log (u x + ε) + log (1 + ε)` weighted by `(smoothBump)^2`, absorbing the
near singular drift into one quarter of the logarithmic Dirichlet form. -/
theorem smoothBump_drift_moser_le {κ' : ℝ} (hκ' : κ' ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∃ C_m > (0 : ℝ), ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (N : ℕ), N₀ ≤ N →
      ∀ (z : Fin N → ℝ), StrictMono z → (∀ a : Fin N, |z a| ≤ 5) →
      ∀ (δ r₁ r₂ : ℝ), 0 ≤ δ → δ ≤ κ' / 32 → 0 < r₁ → r₁ < r₂ →
      r₂ + (r₂ - r₁) ≤ κ' / 16 → 1 ≤ (N : ℝ) * (r₂ - r₁) →
      8 * δ ≤ r₂ - r₁ →
      (∀ a : Fin N, (κ' / 4) * (N : ℝ) ≤ (a.val : ℝ) + 1 →
        (a.val : ℝ) + 1 ≤ (1 - κ' / 4) * (N : ℝ) →
        |z a - semicircleClassicalLocation N a.rev| ≤ δ) →
      ∀ (i : Fin N), κ' * (N : ℝ) ≤ (i.val : ℝ) + 1 →
        (i.val : ℝ) + 1 ≤ (1 - κ') * (N : ℝ) →
      ∀ (u : Fin N → ℝ) (ε : ℝ), (∀ a, 0 ≤ u a) → (∀ a, u a ≤ 1) →
        0 < ε → ε ≤ 1 →
        let z₀ := semicircleClassicalLocation N i.rev
        let φ := smoothBump z₀ r₁ r₂
        let φ' := smoothBumpDeriv z₀ r₁ r₂
        let φ'' := smoothBumpDeriv2 z₀ r₁ r₂
        let g : Fin N → ℝ := fun a ↦ -Real.log (u a + ε) + Real.log (1 + ε)
        ∑ x : Fin N,
          ((-(1 / 2 : ℝ) * z x +
              (N : ℝ)⁻¹ * ∑ y ∈ Finset.univ.erase x, (z x - z y)⁻¹) *
              (2 * φ (z x) * φ' (z x)) * g x +
            (1 / (2 * (N : ℝ))) *
              (2 * φ' (z x) ^ 2 + 2 * φ (z x) * φ'' (z x)) * g x) ≤
          (1 / 4 : ℝ) * ∑ x : Fin N, ∑ y : Fin N,
              dysonRate z x y *
                (φ (z x) * Real.sqrt ((u y + ε) / (u x + ε)) -
                  φ (z y) * Real.sqrt ((u x + ε) / (u y + ε))) ^ 2 +
            C_m * ((N : ℝ) * r₂ / (r₂ - r₁)) * (1 + Real.log (2 / ε)) := by
  have hκ'_pos : 0 < κ' := hκ'.1
  have hκ2_mem : κ' / 2 ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by linarith, by linarith [hκ'.2]⟩
  obtain ⟨C_pv, hCpv_pos, N_pv, hNpv, hpv⟩ := abs_principal_value_sum_le_of_rigidity hκ2_mem
  set C_card : ℝ := 3 + 8 / κ'
  set C_m : ℝ := 145 + 240 * C_card + 20 * (C_pv + 3 + 8 / κ')
  have hCm_pos : 0 < C_m := by dsimp only [C_m, C_card]; positivity
  refine ⟨C_m, hCm_pos, max N_pv (Nat.ceil (32 / κ') + 1),
    le_trans hNpv (le_max_left _ _), fun N hN z hz_sm hedge δ r₁ r₂ hδ0 hδκ hr1 hr hr3κ
      hNw hδw hrig i hi1 hi2 u ε hu0 hu1 hε0 hε1 ↦ ?_⟩
  dsimp only
  have hN_pv : N_pv ≤ N := le_trans (le_max_left _ _) hN
  have hκN32 : 32 ≤ κ' * (N : ℝ) := by
    have h1 : (Nat.ceil (32 / κ') : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast Nat.le_of_succ_le (le_trans (le_max_right _ _) hN)
    linarith only [(div_le_iff₀ hκ'_pos).mp (le_trans (Nat.le_ceil _) h1)]
  have hN_pos : (0 : ℝ) < N := by nlinarith [hκ'_pos, hκN32]
  set w : ℝ := r₂ - r₁
  have hw : 0 < w := by dsimp only [w]; linarith
  set z₀ : ℝ := semicircleClassicalLocation N i.rev; set φ := smoothBump z₀ r₁ r₂
  set φ' := smoothBumpDeriv z₀ r₁ r₂; set φ'' := smoothBumpDeriv2 z₀ r₁ r₂
  set g : Fin N → ℝ := fun a ↦ -Real.log (u a + ε) + Real.log (1 + ε)
  obtain ⟨_, _, hf1_bd, hf2_bd, _⟩ := smoothBump_sq_c21 (z₀ := z₀) hr1 hr
  have hrig2 : ∀ a : Fin N, ((κ' / 2) / 2) * (N : ℝ) ≤ (a.val : ℝ) + 1 →
      (a.val : ℝ) + 1 ≤ (1 - (κ' / 2) / 2) * (N : ℝ) →
      |z a - semicircleClassicalLocation N a.rev| ≤ δ := fun a ha1 ha2 ↦
    hrig a (by linarith) (by linarith)
  have hM_nn : 0 ≤ Real.log (2 / ε) := Real.log_nonneg (by rw [one_le_div hε0]; linarith)
  have hg_bd : ∀ a, 0 ≤ g a ∧ g a ≤ Real.log (2 / ε) := fun a ↦ by
    have ha_pos : 0 < u a + ε := by linarith [hu0 a]
    have h1 : Real.log (u a + ε) ≤ Real.log (1 + ε) :=
      Real.log_le_log ha_pos (by linarith [hu1 a])
    have h2 : g a = Real.log ((1 + ε) / (u a + ε)) := by
      dsimp only [g]; rw [Real.log_div (by linarith) ha_pos.ne']; ring
    have h3 : (1 + ε) / (u a + ε) ≤ 2 / ε := by
      rw [div_le_div_iff₀ ha_pos hε0]; nlinarith [hu0 a, hε1]
    exact ⟨by dsimp only [g]; linarith,
      by rw [h2]; exact Real.log_le_log (div_pos (by linarith) ha_pos) h3⟩
  let S₂ := Finset.univ.filter (fun x : Fin N ↦ |z x - z₀| ≤ r₂)
  let S₃ := Finset.univ.filter (fun x : Fin N ↦ |z x - z₀| ≤ r₂ + w)
  have hS2_sub : S₂ ⊆ S₃ := fun x hx ↦ by
    simp only [S₂, S₃, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; linarith
  have hS2_card : (S₂.card : ℝ) ≤ 5 * (N : ℝ) * r₂ :=
    smoothBump_support_card_le hκ' hκN32 hz_sm.monotone hδκ (by linarith) (by linarith)
      (by nlinarith [hNw, hr1, hN_pos]) hrig hi1 hi2
  have hS3_card : (S₃.card : ℝ) ≤ 10 * (N : ℝ) * r₂ := by
    have h := smoothBump_support_card_le hκ' hκN32 hz_sm.monotone hδκ hr3κ (by linarith)
      (by nlinarith [hNw, hr1, hN_pos]) hrig hi1 hi2
    have hle : r₂ + w ≤ 2 * r₂ := by dsimp only [w]; linarith
    exact h.trans (by nlinarith [hN_pos])
  have hout_van : ∀ x, x ∉ S₂ →
      φ (z x) = 0 ∧ φ' (z x) = 0 ∧ φ'' (z x) = 0 := fun x hx ↦ by
    simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hx
    exact ⟨smoothBump_of_le_abs hr hx.le, smoothBumpDeriv_of_le_abs hr hx.le,
      smoothBumpDeriv2_of_le_abs hr hx.le⟩
  have hou_ito : ∑ x : Fin N, (-(1 / 2 : ℝ) * z x * (2 * φ (z x) * φ' (z x)) * g x +
        (1 / (2 * (N : ℝ))) * (2 * φ' (z x) ^ 2 + 2 * φ (z x) * φ'' (z x)) * g x) ≤
      145 * ((N : ℝ) * r₂ / w) * (1 + Real.log (2 / ε)) := by
    have hpt : ∀ x : Fin N,
        -(1 / 2 : ℝ) * z x * (2 * φ (z x) * φ' (z x)) * g x +
          (1 / (2 * (N : ℝ))) * (2 * φ' (z x) ^ 2 + 2 * φ (z x) * φ'' (z x)) * g x ≤
        if x ∈ S₂ then (29 / w) * (1 + Real.log (2 / ε)) else 0 := fun x ↦ by
      by_cases hx : x ∈ S₂
      · simp only [hx, ↓reduceIte]
        have h1 : |-(1 / 2 : ℝ) * z x * (2 * φ (z x) * φ' (z x))| ≤ 10 / w := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          calc (1 / 2 : ℝ) * |z x| * |2 * φ (z x) * φ' (z x)|
              ≤ (1 / 2 : ℝ) * 5 * (4 / w) :=
                mul_le_mul (mul_le_mul_of_nonneg_left (hedge x) (by norm_num))
                  (hf1_bd (z x)) (abs_nonneg _) (by norm_num)
            _ = 10 / w := by ring
        have h2 : |(1 / (2 * (N : ℝ))) * (2 * φ' (z x) ^ 2 + 2 * φ (z x) * φ'' (z x))| ≤
            19 / w := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * (N : ℝ)))]
          calc 1 / (2 * (N : ℝ)) * |2 * φ' (z x) ^ 2 + 2 * φ (z x) * φ'' (z x)|
              ≤ 1 / (2 * (N : ℝ)) * (38 / w ^ 2) :=
                mul_le_mul_of_nonneg_left (hf2_bd (z x)) (by positivity)
            _ = (19 / w) / ((N : ℝ) * w) := by field_simp [hN_pos.ne', hw.ne']; ring
            _ ≤ 19 / w := div_le_self (by positivity) hNw
        have hlin : -(1 / 2 : ℝ) * z x * (2 * φ (z x) * φ' (z x)) +
            (1 / (2 * (N : ℝ))) * (2 * φ' (z x) ^ 2 + 2 * φ (z x) * φ'' (z x)) ≤ 29 / w := by
          linarith only [add_le_add ((le_abs_self _).trans h1) ((le_abs_self _).trans h2),
            show (10 : ℝ) / w + 19 / w = 29 / w by ring]
        calc _ = (-(1 / 2 : ℝ) * z x * (2 * φ (z x) * φ' (z x)) +
              (1 / (2 * (N : ℝ))) *
              (2 * φ' (z x) ^ 2 + 2 * φ (z x) * φ'' (z x))) * g x := by ring
          _ ≤ (29 / w) * (1 + Real.log (2 / ε)) :=
              mul_le_mul hlin (by linarith [(hg_bd x).2]) (hg_bd x).1 (by positivity)
      · obtain ⟨h0, h1, h2⟩ := hout_van x hx
        simp only [hx, ↓reduceIte, h0, h1, h2, mul_zero, zero_mul,
          zero_pow (by norm_num : 2 ≠ 0), add_zero, le_rfl]
    calc ∑ x : Fin N, _ ≤
        ∑ x : Fin N, (if x ∈ S₂ then (29 / w) * (1 + Real.log (2 / ε)) else 0) :=
          Finset.sum_le_sum fun x _ ↦ hpt x
      _ = (S₂.card : ℝ) * ((29 / w) * (1 + Real.log (2 / ε))) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hfe : Finset.univ.filter (fun x ↦ x ∈ S₂) = S₂ := by ext x; simp
          rw [hfe]
      _ ≤ (5 * (N : ℝ) * r₂) * ((29 / w) * (1 + Real.log (2 / ε))) :=
          mul_le_mul_of_nonneg_right hS2_card (by positivity)
      _ = 145 * ((N : ℝ) * r₂ / w) * (1 + Real.log (2 / ε)) := by ring
  let isSpNear : Fin N → Fin N → Prop := fun x y ↦ x ≠ y ∧ |z x - z y| ≤ w
  let isSpFar : Fin N → Fin N → Prop := fun x y ↦ x ≠ y ∧ w < |z x - z y|
  have hisNear_symm : ∀ x y : Fin N, isSpNear y x ↔ isSpNear x y := fun x y ↦ by
    dsimp only [isSpNear]; rw [ne_comm, abs_sub_comm]
  have hnear_drift : ∑ x : Fin N, (N : ℝ)⁻¹ *
        (∑ y ∈ Finset.univ.filter (fun y ↦ isSpNear x y), (z x - z y)⁻¹) *
        (2 * φ (z x) * φ' (z x)) * g x ≤
      (1 / 4 : ℝ) * (∑ x : Fin N, ∑ y : Fin N,
          dysonRate z x y *
            (φ (z x) * Real.sqrt ((u y + ε) / (u x + ε)) -
              φ (z y) * Real.sqrt ((u x + ε) / (u y + ε))) ^ 2) +
        240 * C_card * ((N : ℝ) * r₂ / w) * (1 + Real.log (2 / ε)) := by
    have hsymm_eq : ∑ x : Fin N, (N : ℝ)⁻¹ *
          (∑ y ∈ Finset.univ.filter (fun y ↦ isSpNear x y), (z x - z y)⁻¹) *
          (2 * φ (z x) * φ' (z x)) * g x =
        ∑ x : Fin N, ∑ y : Fin N, if isSpNear x y then
          (N : ℝ)⁻¹ * ((φ (z x) * φ' (z x) * g x -
            φ (z y) * φ' (z y) * g y) / (z x - z y)) else 0 := by
      have hA : ∀ x : Fin N, (N : ℝ)⁻¹ *
            (∑ y ∈ Finset.univ.filter (fun y ↦ isSpNear x y), (z x - z y)⁻¹) *
            (2 * φ (z x) * φ' (z x)) * g x =
          2 * ∑ y : Fin N, if isSpNear x y then
            (N : ℝ)⁻¹ * (φ (z x) * φ' (z x) * g x / (z x - z y)) else 0 := fun x ↦ by
        rw [← Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hswap : ∑ x : Fin N, ∑ y : Fin N, (if isSpNear x y then
            (N : ℝ)⁻¹ * (φ (z y) * φ' (z y) * g y / (z x - z y)) else 0) =
          -(∑ x : Fin N, ∑ y : Fin N, if isSpNear x y then
            (N : ℝ)⁻¹ * (φ (z x) * φ' (z x) * g x / (z x - z y)) else 0) := by
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hxy : isSpNear x y
        · simp only [hxy, (hisNear_symm x y).mpr hxy, ↓reduceIte]
          rw [show z y - z x = -(z x - z y) by ring, div_neg, mul_neg]
        · simp only [hxy, (hisNear_symm x y).not.mpr hxy, ↓reduceIte, neg_zero]
      have hsub : ∑ x : Fin N, ∑ y : Fin N, (if isSpNear x y then
            (N : ℝ)⁻¹ * ((φ (z x) * φ' (z x) * g x -
              φ (z y) * φ' (z y) * g y) / (z x - z y)) else 0) =
          (∑ x : Fin N, ∑ y : Fin N, if isSpNear x y then
            (N : ℝ)⁻¹ * (φ (z x) * φ' (z x) * g x / (z x - z y)) else 0) -
          (∑ x : Fin N, ∑ y : Fin N, if isSpNear x y then
            (N : ℝ)⁻¹ * (φ (z y) * φ' (z y) * g y / (z x - z y)) else 0) := by
        simp_rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hxy : isSpNear x y <;> simp only [hxy, ↓reduceIte, sub_self]; ring
      simp_rw [hA, ← Finset.mul_sum]; linarith only [hswap, hsub]
    rw [hsymm_eq]
    have hpt_pair : ∀ x y : Fin N,
        (if isSpNear x y then
          (N : ℝ)⁻¹ * ((φ (z x) * φ' (z x) * g x -
            φ (z y) * φ' (z y) * g y) / (z x - z y)) else 0) ≤
        (1 / 4 : ℝ) * (dysonRate z x y *
            (φ (z x) * Real.sqrt ((u y + ε) / (u x + ε)) -
              φ (z y) * Real.sqrt ((u x + ε) / (u y + ε))) ^ 2) +
          (if isSpNear x y ∧ x ∈ S₃ then
            (24 / ((N : ℝ) * w ^ 2)) * (1 + Real.log (2 / ε)) else 0) := fun x y ↦ by
      have hdir_nn : 0 ≤ (1 / 4 : ℝ) * (dysonRate z x y *
          (φ (z x) * Real.sqrt ((u y + ε) / (u x + ε)) -
            φ (z y) * Real.sqrt ((u x + ε) / (u y + ε))) ^ 2) :=
        mul_nonneg (by norm_num) (mul_nonneg (dysonRate_nonneg z x y) (sq_nonneg _))
      by_cases hxy : isSpNear x y
      · by_cases hsupp : x ∈ S₂ ∨ y ∈ S₂
        · have hx3 : x ∈ S₃ := by
            rcases hsupp with hx2 | hy2
            · exact hS2_sub hx2
            · have hy' : |z y - z₀| ≤ r₂ := (Finset.mem_filter.mp hy2).2
              have hx' : |z x - z₀| ≤ r₂ + w := by
                have heq : z x - z₀ = (z x - z y) + (z y - z₀) := by ring
                rw [heq]; linarith only [abs_add_le (z x - z y) (z y - z₀), hy', hxy.2]
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx'⟩
          simp only [hxy, hx3, and_self, ↓reduceIte]
          exact smoothBump_near_moser_pair_le hN_pos hz_sm hr1 hr hu0 hu1 hε0 hε1 hxy.1
        · push Not at hsupp
          obtain ⟨hx0, hx1', _⟩ := hout_van x hsupp.1
          obtain ⟨hy0, hy1', _⟩ := hout_van y hsupp.2
          simp only [hxy, ↓reduceIte, hx0, hx1', hy0, hy1', mul_zero, zero_mul,
            sub_self, zero_div, zero_pow two_ne_zero, zero_add]
          split_ifs
          · have hlog_nn : 0 ≤ Real.log (2 / ε) :=
              Real.log_nonneg ((one_le_div hε0).mpr (by linarith))
            exact mul_nonneg (by positivity) (by linarith)
          · exact le_rfl
      · simp only [hxy, false_and, ↓reduceIte, add_zero]; exact hdir_nn
    have hsum_24 : ∑ x : Fin N, ∑ y : Fin N,
          (if isSpNear x y ∧ x ∈ S₃ then
            (24 / ((N : ℝ) * w ^ 2)) * (1 + Real.log (2 / ε)) else 0) ≤
        240 * C_card * ((N : ℝ) * r₂ / w) * (1 + Real.log (2 / ε)) := by
      have hrew : ∑ x : Fin N, ∑ y : Fin N,
            (if isSpNear x y ∧ x ∈ S₃ then
              (24 / ((N : ℝ) * w ^ 2)) * (1 + Real.log (2 / ε)) else 0) =
          ∑ x ∈ S₃, ((Finset.univ.filter (fun y ↦ isSpNear x y)).card : ℝ) *
            ((24 / ((N : ℝ) * w ^ 2)) * (1 + Real.log (2 / ε))) := by
        have h1 : ∀ x : Fin N, ∑ y : Fin N,
              (if isSpNear x y ∧ x ∈ S₃ then
                (24 / ((N : ℝ) * w ^ 2)) * (1 + Real.log (2 / ε)) else 0) =
            if x ∈ S₃ then ((Finset.univ.filter (fun y ↦ isSpNear x y)).card : ℝ) *
              ((24 / ((N : ℝ) * w ^ 2)) * (1 + Real.log (2 / ε))) else 0 := fun x ↦ by
          by_cases hx : x ∈ S₃
          · simp only [hx, and_true, ↓reduceIte, ← Finset.sum_filter, Finset.sum_const,
              nsmul_eq_mul]
          · simp only [hx, and_false, ↓reduceIte, Finset.sum_const_zero]
        simp_rw [h1, ← Finset.sum_filter]
        have hfe : Finset.univ.filter (fun x ↦ x ∈ S₃) = S₃ := by ext x; simp
        rw [hfe]
      rw [hrew]
      calc ∑ x ∈ S₃, ((Finset.univ.filter (fun y ↦ isSpNear x y)).card : ℝ) *
              ((24 / ((N : ℝ) * w ^ 2)) * (1 + Real.log (2 / ε)))
          ≤ ∑ _x ∈ S₃, (C_card * (N : ℝ) * w) *
              ((24 / ((N : ℝ) * w ^ 2)) * (1 + Real.log (2 / ε))) := by
            refine Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hbx := smoothBump_mem_bulk hκ' (by linarith : 16 ≤ κ' * N)
              hz_sm.monotone hδκ hr3κ
              hrig hi1 hi2 (Finset.mem_filter.mp hx).2
            exact bulk_card_spNear_le hκ' hκN32 hz_sm.monotone hδκ hw hNw hδw hrig hbx.1 hbx.2
        _ = (S₃.card : ℝ) * ((C_card * (N : ℝ) * w) *
              ((24 / ((N : ℝ) * w ^ 2)) * (1 + Real.log (2 / ε)))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (10 * (N : ℝ) * r₂) * ((C_card * (N : ℝ) * w) *
              ((24 / ((N : ℝ) * w ^ 2)) * (1 + Real.log (2 / ε)))) :=
            mul_le_mul_of_nonneg_right hS3_card (by positivity)
        _ = 240 * C_card * ((N : ℝ) * r₂ / w) * (1 + Real.log (2 / ε)) := by
            field_simp [hN_pos.ne', hw.ne']; ring
    calc ∑ x : Fin N, ∑ y : Fin N, _
        ≤ ∑ x : Fin N, ∑ y : Fin N,
            ((1 / 4 : ℝ) * (dysonRate z x y *
              (φ (z x) * Real.sqrt ((u y + ε) / (u x + ε)) -
                φ (z y) * Real.sqrt ((u x + ε) / (u y + ε))) ^ 2) +
              if isSpNear x y ∧ x ∈ S₃ then
                (24 / ((N : ℝ) * w ^ 2)) * (1 + Real.log (2 / ε)) else 0) :=
          Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ hpt_pair x y
      _ = (1 / 4 : ℝ) * (∑ x : Fin N, ∑ y : Fin N,
            dysonRate z x y *
              (φ (z x) * Real.sqrt ((u y + ε) / (u x + ε)) -
                φ (z y) * Real.sqrt ((u x + ε) / (u y + ε))) ^ 2) +
          ∑ x : Fin N, ∑ y : Fin N,
            (if isSpNear x y ∧ x ∈ S₃ then
              (24 / ((N : ℝ) * w ^ 2)) * (1 + Real.log (2 / ε)) else 0) := by
          simp_rw [Finset.sum_add_distrib]; rw [Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ _ := add_le_add le_rfl hsum_24
  have hfar_drift : ∑ x : Fin N, (N : ℝ)⁻¹ *
        (∑ y ∈ Finset.univ.filter (fun y ↦ isSpFar x y), (z x - z y)⁻¹) *
        (2 * φ (z x) * φ' (z x)) * g x ≤
      20 * (C_pv + 3 + 8 / κ') * ((N : ℝ) * r₂ / w) * (1 + Real.log (2 / ε)) := by
    let L : ℕ := Nat.floor ((N : ℝ) * w)
    have hL_pos : 1 ≤ L := Nat.le_floor (by exact_mod_cast hNw)
    have hLδ : (N : ℝ) * δ ≤ (L : ℝ) / 4 := by
      have h1 : (1 : ℝ) ≤ L := by exact_mod_cast hL_pos
      nlinarith [Nat.lt_floor_add_one ((N : ℝ) * w), h1, hδw, hN_pos]
    have hpt : ∀ x : Fin N, (N : ℝ)⁻¹ *
          (∑ y ∈ Finset.univ.filter (fun y ↦ isSpFar x y), (z x - z y)⁻¹) *
          (2 * φ (z x) * φ' (z x)) * g x ≤
        if x ∈ S₂ then (4 * (C_pv + 3 + 8 / κ') / w) * (1 + Real.log (2 / ε))
        else 0 := fun x ↦ by
      by_cases hx : x ∈ S₂
      · simp only [hx, ↓reduceIte]
        have hbx := smoothBump_mem_bulk hκ' (by linarith : 16 ≤ κ' * N) hz_sm.monotone hδκ
          (by linarith : r₂ ≤ κ' / 16) hrig hi1 hi2 (Finset.mem_filter.mp hx).2
        have hpv_x := hpv N hN_pv z hz_sm.monotone δ hδ0 (by linarith : δ ≤ (κ' / 2) / 16)
          hrig2 L hL_pos hLδ x hbx.1 hbx.2
        have hfar_pv := bulk_pv_spFar_le hκ' hκN32 hz_sm.monotone hδκ hw hNw hδw hrig
          hbx.1 hbx.2 hpv_x
        calc _ ≤ |(N : ℝ)⁻¹ *
            (∑ y ∈ Finset.univ.filter (fun y ↦ isSpFar x y), (z x - z y)⁻¹) *
              (2 * φ (z x) * φ' (z x)) * g x| := le_abs_self _
          _ = |(N : ℝ)⁻¹ *
              ∑ y ∈ Finset.univ.filter (fun y ↦ isSpFar x y), (z x - z y)⁻¹| *
              |2 * φ (z x) * φ' (z x)| * g x := by
              rw [abs_mul, abs_mul, abs_of_nonneg (hg_bd x).1]
          _ ≤ (C_pv + 3 + 8 / κ') * (4 / w) * (1 + Real.log (2 / ε)) :=
              mul_le_mul (mul_le_mul hfar_pv (hf1_bd (z x)) (abs_nonneg _) (by positivity))
                (by linarith [(hg_bd x).2]) (hg_bd x).1 (by positivity)
          _ = (4 * (C_pv + 3 + 8 / κ') / w) * (1 + Real.log (2 / ε)) := by ring
      · obtain ⟨h0, h1, _⟩ := hout_van x hx
        simp only [hx, ↓reduceIte, h0, h1, mul_zero, zero_mul, le_rfl]
    calc ∑ x : Fin N, _ ≤ ∑ x : Fin N,
          (if x ∈ S₂ then (4 * (C_pv + 3 + 8 / κ') / w) * (1 + Real.log (2 / ε)) else 0) :=
          Finset.sum_le_sum fun x _ ↦ hpt x
      _ = (S₂.card : ℝ) * ((4 * (C_pv + 3 + 8 / κ') / w) * (1 + Real.log (2 / ε))) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hfe : Finset.univ.filter (fun x ↦ x ∈ S₂) = S₂ := by ext x; simp
          rw [hfe]
      _ ≤ (5 * (N : ℝ) * r₂) * ((4 * (C_pv + 3 + 8 / κ') / w) * (1 + Real.log (2 / ε))) :=
          mul_le_mul_of_nonneg_right hS2_card (by positivity)
      _ = 20 * (C_pv + 3 + 8 / κ') * ((N : ℝ) * r₂ / w) * (1 + Real.log (2 / ε)) := by ring
  have hsplit_tot : ∑ x : Fin N,
        ((-(1 / 2 : ℝ) * z x +
            (N : ℝ)⁻¹ * ∑ y ∈ Finset.univ.erase x, (z x - z y)⁻¹) *
            (2 * φ (z x) * φ' (z x)) * g x +
          (1 / (2 * (N : ℝ))) *
            (2 * φ' (z x) ^ 2 + 2 * φ (z x) * φ'' (z x)) * g x) =
      (∑ x : Fin N, (-(1 / 2 : ℝ) * z x * (2 * φ (z x) * φ' (z x)) * g x +
        (1 / (2 * (N : ℝ))) * (2 * φ' (z x) ^ 2 + 2 * φ (z x) * φ'' (z x)) * g x)) +
      (∑ x : Fin N, (N : ℝ)⁻¹ *
        (∑ y ∈ Finset.univ.filter (fun y ↦ isSpNear x y), (z x - z y)⁻¹) *
        (2 * φ (z x) * φ' (z x)) * g x) +
      (∑ x : Fin N, (N : ℝ)⁻¹ *
        (∑ y ∈ Finset.univ.filter (fun y ↦ isSpFar x y), (z x - z y)⁻¹) *
        (2 * φ (z x) * φ' (z x)) * g x) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have herase : ∑ y ∈ Finset.univ.erase x, (z x - z y)⁻¹ =
        (∑ y ∈ Finset.univ.filter (fun y ↦ isSpNear x y), (z x - z y)⁻¹) +
        (∑ y ∈ Finset.univ.filter (fun y ↦ isSpFar x y), (z x - z y)⁻¹) := by
      have h1 : Finset.univ.filter (fun y ↦ isSpNear x y) =
          (Finset.univ.erase x).filter (fun y ↦ |z x - z y| ≤ w) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_erase, true_and,
          and_true, isSpNear]
        exact ⟨fun ⟨hne, h⟩ ↦ ⟨hne.symm, h⟩, fun ⟨hne, h⟩ ↦ ⟨hne.symm, h⟩⟩
      have h2 : Finset.univ.filter (fun y ↦ isSpFar x y) =
          (Finset.univ.erase x).filter (fun y ↦ ¬ |z x - z y| ≤ w) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_erase, true_and,
          and_true, isSpFar, not_le]
        exact ⟨fun ⟨hne, h⟩ ↦ ⟨hne.symm, h⟩, fun ⟨hne, h⟩ ↦ ⟨hne.symm, h⟩⟩
      rw [h1, h2, Finset.sum_filter_add_sum_filter_not]
    rw [herase]; ring
  rw [hsplit_tot]
  have hC : C_m * ((N : ℝ) * r₂ / w) * (1 + Real.log (2 / ε)) =
      145 * ((N : ℝ) * r₂ / w) * (1 + Real.log (2 / ε)) +
      240 * C_card * ((N : ℝ) * r₂ / w) * (1 + Real.log (2 / ε)) +
      20 * (C_pv + 3 + 8 / κ') * ((N : ℝ) * r₂ / w) * (1 + Real.log (2 / ε)) := by
    dsimp only [C_m]; ring
  linarith only [hou_ito, hnear_drift, hfar_drift, hC]

/-- Elementary reverse-Markov cardinality lower bound: if `0 ≤ u ≤ 1` on `S`,
`|S| ≤ 3 * R`, and
`∑_{x ∈ S} u x ≥ c₁ * R`, then `|{x ∈ S | c₁ / 6 ≤ u x}| ≥ (c₁ / 2) * R`. -/
theorem card_ge_of_sum_ge_and_le_one {α : Type*} {S : Finset α}
    {u : α → ℝ} {c₁ R : ℝ} (hc₁ : 0 ≤ c₁)
    (hu1 : ∀ x ∈ S, u x ≤ 1) (hS_card : (S.card : ℝ) ≤ 3 * R)
    (hsum : c₁ * R ≤ ∑ x ∈ S, u x) :
    (c₁ / 2) * R ≤ ((S.filter (fun x ↦ c₁ / 6 ≤ u x)).card : ℝ) := by
  let G := S.filter (fun x ↦ c₁ / 6 ≤ u x)
  have hsp := (Finset.sum_filter_add_sum_filter_not S (fun x ↦ c₁ / 6 ≤ u x) u).symm
  have h1 : ∑ x ∈ G, u x ≤ (G.card : ℝ) :=
    (Finset.sum_le_sum fun x hx ↦ hu1 x (Finset.mem_filter.mp hx).1).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_one])
  have h2 : ∑ x ∈ S.filter (fun x ↦ ¬ c₁ / 6 ≤ u x), u x ≤
      (S.card : ℝ) * (c₁ / 6) := by
    calc ∑ x ∈ S.filter (fun x ↦ ¬ c₁ / 6 ≤ u x), u x
        ≤ ∑ _x ∈ S.filter (fun x ↦ ¬ c₁ / 6 ≤ u x), (c₁ / 6) :=
          Finset.sum_le_sum fun x hx ↦ (not_le.mp (Finset.mem_filter.mp hx).2).le
      _ = ((S.filter (fun x ↦ ¬ c₁ / 6 ≤ u x)).card : ℝ) * (c₁ / 6) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (S.card : ℝ) * (c₁ / 6) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) (by positivity)
  have h3 : (S.card : ℝ) * (c₁ / 6) ≤ (c₁ / 2) * R := by nlinarith only [hS_card, hc₁]
  dsimp only [G] at h1; linarith only [hsum, hsp, h1, h2, h3]

/-- Moser logarithmic Poincaré bad-set bound: if a nonnegative function `u` has at least `c₀ * R`
sites in `idxBall i R` with `u x ≥ c_g > 2 * ε`, then the cardinality of
`{y ∈ idxBall i R | u y ≤ ε}`
is controlled by the Moser logarithmic Dirichlet form divided by `N * (log (c_g / (2 * ε)))^2`. -/
theorem moser_poincare_bad_card_le {N : ℕ} (hN : 0 < N) {i : Fin N}
    {R R_min c_N c₀ c_g ε : ℝ} (hR : 0 < R) (hR_min0 : 0 ≤ R_min) (hR_min : R_min ≤ R)
    (hc_N : 0 < c_N) (hc₀ : 0 < c₀) (hε : 0 < ε) (hεg : 2 * ε < c_g)
    {rates : Fin N → Fin N → ℝ} (hB_nn : ∀ x y, 0 ≤ rates x y)
    (hB_low : ∀ x ∈ idxBall i R, ∀ y ∈ idxBall i R, x ≠ y →
      (N : ℝ) * c_N / (idxDist x y ^ 2 + R_min ^ 2) ≤ rates x y)
    {φ u : Fin N → ℝ} (hφ1 : ∀ x ∈ idxBall i R, φ x = 1) (hu0 : ∀ x, 0 ≤ u x)
    (hG_card : c₀ * R ≤ (((idxBall i R).filter (fun x ↦ c_g ≤ u x)).card : ℝ)) :
    (((idxBall i R).filter (fun y ↦ u y ≤ ε)).card : ℝ) ≤
      (20 * R / (c₀ * c_N * (N : ℝ) * (Real.log (c_g / (2 * ε))) ^ 2)) *
        ∑ x : Fin N, ∑ y : Fin N, rates x y *
          (φ x * Real.sqrt ((u y + ε) / (u x + ε)) -
            φ y * Real.sqrt ((u x + ε) / (u y + ε))) ^ 2 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let G := (idxBall i R).filter (fun x ↦ c_g ≤ u x)
  let B := (idxBall i R).filter (fun y ↦ u y ≤ ε)
  have hlog_pos : 0 < Real.log (c_g / (2 * ε)) :=
    Real.log_pos ((one_lt_div (by positivity)).mpr hεg)
  set f : Fin N → Fin N → ℝ := fun x y ↦ rates x y *
    (φ x * Real.sqrt ((u y + ε) / (u x + ε)) - φ y * Real.sqrt ((u x + ε) / (u y + ε))) ^ 2
  have hf_nn : ∀ x y, 0 ≤ f x y := fun x y ↦ mul_nonneg (hB_nn x y) (sq_nonneg _)
  have hpt : ∀ x ∈ G, ∀ y ∈ B,
      ((N : ℝ) * c_N / (20 * R ^ 2)) * (Real.log (c_g / (2 * ε))) ^ 2 ≤
        f x y := fun x hx y hy ↦ by
    have hxB : x ∈ idxBall i R := (Finset.mem_filter.mp hx).1
    have hux : c_g ≤ u x := (Finset.mem_filter.mp hx).2
    have hyB : y ∈ idxBall i R := (Finset.mem_filter.mp hy).1
    have huy : u y ≤ ε := (Finset.mem_filter.mp hy).2
    have hxy : x ≠ y := fun h ↦ by subst h; linarith
    have hdist : idxDist x y ≤ 2 * R := by
      have h1 : idxDist x i ≤ R := mem_idxBall.mp hxB
      have h2 : idxDist i y ≤ R := by rw [idxDist_comm]; exact mem_idxBall.mp hyB
      linarith only [idxDist_triangle x i y, h1, h2]
    have hden : idxDist x y ^ 2 + R_min ^ 2 ≤ 5 * R ^ 2 := by
      have h1 : idxDist x y ^ 2 ≤ (2 * R) ^ 2 :=
        pow_le_pow_left₀ (idxDist_nonneg x y) hdist 2
      have h2 : R_min ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hR_min0 hR_min 2
      nlinarith only [h1, h2]
    have hden_pos : 0 < idxDist x y ^ 2 + R_min ^ 2 := by
      have hne : idxDist x y ≠ 0 := by
        rw [idxDist_def]; exact abs_ne_zero.mpr (sub_ne_zero.mpr
          (Nat.cast_injective.ne (Fin.val_injective.ne hxy)))
      positivity
    have hrate : (N : ℝ) * c_N / (5 * R ^ 2) ≤ rates x y :=
      (div_le_div_of_nonneg_left (by positivity) hden_pos hden).trans (hB_low x hxB y hyB hxy)
    have hmos := moser_log_abs_le (φ_x := φ x) (φ_y := φ y)
      (a := u x + ε) (b := u y + ε) (by rw [hφ1 x hxB]; norm_num) (by rw [hφ1 y hyB]; norm_num)
      (by linarith [hu0 x]) (by linarith [hu0 y])
    rw [hφ1 x hxB, hφ1 y hyB, min_self, one_mul, sub_self, abs_zero, mul_zero, add_zero] at hmos
    have hlog_ge : Real.log (c_g / (2 * ε)) ≤ |Real.log ((u y + ε) / (u x + ε))| := by
      rw [show Real.log ((u y + ε) / (u x + ε)) = -Real.log ((u x + ε) / (u y + ε)) by
        rw [← Real.log_inv, inv_div], abs_neg]
      have hrat : c_g / (2 * ε) ≤ (u x + ε) / (u y + ε) := by
        rw [div_le_div_iff₀ (by positivity) (by linarith [hu0 y])]
        nlinarith [hu0 x, hu0 y, hux, huy, hε]
      exact (Real.log_le_log (div_pos (by linarith) (by positivity)) hrat).trans (le_abs_self _)
    have hsq : (1 / 4 : ℝ) * (Real.log (c_g / (2 * ε))) ^ 2 ≤
        (φ x * Real.sqrt ((u y + ε) / (u x + ε)) -
          φ y * Real.sqrt ((u x + ε) / (u y + ε))) ^ 2 := by
      rw [hφ1 x hxB, hφ1 y hyB]
      have h2 := pow_le_pow_left₀ hlog_pos.le (hlog_ge.trans hmos) 2
      rw [mul_pow, sq_abs] at h2; linarith only [h2]
    calc ((N : ℝ) * c_N / (20 * R ^ 2)) * (Real.log (c_g / (2 * ε))) ^ 2
        = ((N : ℝ) * c_N / (5 * R ^ 2)) *
          ((1 / 4 : ℝ) * (Real.log (c_g / (2 * ε))) ^ 2) := by ring
      _ ≤ f x y := mul_le_mul hrate hsq (by positivity) (hB_nn x y)
  have hdouble : (G.card : ℝ) * (B.card : ℝ) *
        (((N : ℝ) * c_N / (20 * R ^ 2)) * (Real.log (c_g / (2 * ε))) ^ 2) ≤
      ∑ x : Fin N, ∑ y : Fin N, f x y := by
    calc (G.card : ℝ) * (B.card : ℝ) *
          (((N : ℝ) * c_N / (20 * R ^ 2)) * (Real.log (c_g / (2 * ε))) ^ 2)
        = ∑ _x ∈ G, ∑ _y ∈ B,
            ((N : ℝ) * c_N / (20 * R ^ 2)) * (Real.log (c_g / (2 * ε))) ^ 2 := by
          simp only [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ x ∈ G, ∑ y ∈ B, f x y :=
          Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦ hpt x hx y hy
      _ ≤ ∑ x ∈ G, ∑ y : Fin N, f x y :=
          Finset.sum_le_sum fun x _ ↦ Finset.sum_le_univ_sum_of_nonneg fun y ↦ hf_nn x y
      _ ≤ ∑ x : Fin N, ∑ y : Fin N, f x y :=
          Finset.sum_le_univ_sum_of_nonneg fun x ↦ Finset.sum_nonneg fun y _ ↦ hf_nn x y
  have hprod_ge : (c₀ * R) * (B.card : ℝ) *
        (((N : ℝ) * c_N / (20 * R ^ 2)) * (Real.log (c_g / (2 * ε))) ^ 2) ≤
      ∑ x : Fin N, ∑ y : Fin N, f x y :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hG_card (Nat.cast_nonneg _))
      (by positivity)).trans hdouble
  have hden_pos : 0 < c₀ * c_N * (N : ℝ) * (Real.log (c_g / (2 * ε))) ^ 2 := by positivity
  rw [show (20 * R / (c₀ * c_N * (N : ℝ) * (Real.log (c_g / (2 * ε))) ^ 2)) *
        ∑ x : Fin N, ∑ y : Fin N, f x y =
      (20 * R * ∑ x : Fin N, ∑ y : Fin N, f x y) /
        (c₀ * c_N * (N : ℝ) * (Real.log (c_g / (2 * ε))) ^ 2) by ring,
    le_div_iff₀ hden_pos]
  have hrew : (c₀ * R) * (B.card : ℝ) *
        (((N : ℝ) * c_N / (20 * R ^ 2)) * (Real.log (c_g / (2 * ε))) ^ 2) =
      ((B.card : ℝ) * (c₀ * c_N * (N : ℝ) * (Real.log (c_g / (2 * ε))) ^ 2)) / (20 * R) := by
    field_simp [hR.ne']
  rw [hrew, div_le_iff₀ (by positivity)] at hprod_ge
  linarith only [hprod_ge]

end SmoothBumpDriftMoser

/-! ### Section 2: Two-phase De Giorgi iteration -/

section DeGiorgiIteration

/-- Doubly-exponential De Giorgi Phase-1 exponent `(3 / 2)^k`. -/
def degiorgiExp : ℕ → ℝ
  | 0 => 1
  | k + 1 => (3 / 2 : ℝ) * degiorgiExp k

@[simp] theorem degiorgiExp_zero : degiorgiExp 0 = 1 := rfl

@[simp] theorem degiorgiExp_succ (k : ℕ) :
    degiorgiExp (k + 1) = (3 / 2 : ℝ) * degiorgiExp k := rfl

/-- Closed form `degiorgiExp k = (3 / 2)^k`. -/
theorem degiorgiExp_eq_pow (k : ℕ) : degiorgiExp k = (3 / 2 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ m ih => rw [degiorgiExp_succ, ih, pow_succ']

/-- Positivity of `degiorgiExp k`. -/
theorem degiorgiExp_pos (k : ℕ) : 0 < degiorgiExp k := by
  rw [degiorgiExp_eq_pow]; positivity

/-- **Two-phase De Giorgi decay**: if a nonnegative sequence `V` satisfies
`V (k + 1) ≤ C₁ * B^k * V k * √(V k) + C₁ * B^k * ρ * V k + η` for `k < K₁ + K₂`, with
`V 0 ≤ (1 / (9 * C₁^2 * B^4)) * (1 / 2)`, Phase-1 endpoint `M K₁ ≤ ρ^2`, and small linear
factor `3 * C₁ * B^(K₁ + K₂) * ρ ≤ 1`, then after `K₂` additional linear steps
`V (K₁ + K₂) ≤ max ((3 * C₁ * B^(K₁ + K₂) * ρ)^K₂ * ρ^2) (3 * η)`. -/
theorem degiorgi_two_phase_decay {V : ℕ → ℝ} {C₁ B ρ η : ℝ} {K₁ K₂ : ℕ}
    (hV0 : ∀ k, 0 ≤ V k) (hC₁ : 1 ≤ C₁) (hB : 2 ≤ B) (hρ : 0 < ρ) (hη : 0 ≤ η)
    (hS_lin : 3 * C₁ * B ^ (K₁ + K₂) * ρ ≤ 1)
    (hS_err : (3 * C₁ * B ^ (K₁ + K₂)) ^ 2 * (3 * η) ≤ 1)
    (hinit : V 0 ≤ (1 / (9 * C₁ ^ 2 * B ^ 4)) * (1 / 2 : ℝ))
    (hK₁ : (1 / (9 * C₁ ^ 2 * B ^ 4)) * (1 / B ^ 2) ^ K₁ *
      (1 / 2 : ℝ) ^ (degiorgiExp K₁) ≤ ρ ^ 2)
    (hstep : ∀ k < K₁ + K₂,
      V (k + 1) ≤ C₁ * B ^ k * V k * Real.sqrt (V k) + C₁ * B ^ k * ρ * V k + η) :
    V (K₁ + K₂) ≤ max ((3 * C₁ * B ^ (K₁ + K₂) * ρ) ^ K₂ * ρ ^ 2) (3 * η) := by
  set S_K : ℝ := 3 * C₁ * B ^ (K₁ + K₂)
  have hC₁_pos : 0 < C₁ := by linarith
  have hB_pos : 0 < B := by linarith
  have hSK_pos : 0 < S_K := by dsimp only [S_K]; positivity
  have hCB_le : ∀ k < K₁ + K₂, C₁ * B ^ k ≤ S_K / 3 := fun k hk ↦ by
    dsimp only [S_K]
    have hpow : B ^ k ≤ B ^ (K₁ + K₂) := pow_le_pow_right₀ (by linarith) hk.le
    linarith [mul_le_mul_of_nonneg_left hpow hC₁_pos.le]
  set γ : ℝ := 1 / (9 * C₁ ^ 2 * B ^ 4)
  have hγ_pos : 0 < γ := by dsimp only [γ]; positivity
  let M : ℕ → ℝ := fun k ↦ γ * (1 / B ^ 2) ^ k * (1 / 2 : ℝ) ^ (degiorgiExp k)
  have hM_pos : ∀ k, 0 < M k := fun k ↦ by
    dsimp only [M]; exact mul_pos (mul_pos hγ_pos (by positivity))
      (Real.rpow_pos_of_pos (by norm_num) _)
  have hM_step : ∀ k,
      C₁ * B ^ k * M k * Real.sqrt (M k) = (1 / 3 : ℝ) * M (k + 1) := fun k ↦ by
    have hsq_γ : Real.sqrt γ = 1 / (3 * C₁ * B ^ 2) := by
      dsimp only [γ]
      rw [show 1 / (9 * C₁ ^ 2 * B ^ 4) = (1 / (3 * C₁ * B ^ 2)) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    have hsq_B : Real.sqrt ((1 / B ^ 2) ^ k) = (1 / B) ^ k := by
      rw [show (1 / B ^ 2) ^ k = ((1 / B) ^ k) ^ 2 by
        rw [← pow_mul, mul_comm, pow_mul]; congr 1; ring, Real.sqrt_sq (by positivity)]
    have hsq_y : Real.sqrt ((1 / 2 : ℝ) ^ (degiorgiExp k)) =
        (1 / 2 : ℝ) ^ ((1 / 2 : ℝ) * degiorgiExp k) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]; congr 1; ring
    have hsqrt_M : Real.sqrt (M k) =
        (1 / (3 * C₁ * B ^ 2)) * (1 / B) ^ k *
          (1 / 2 : ℝ) ^ ((1 / 2 : ℝ) * degiorgiExp k) := by
      dsimp only [M]
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hγ_pos.le, hsq_γ, hsq_B, hsq_y]
    have hrpow_mul : (1 / 2 : ℝ) ^ (degiorgiExp k) *
        (1 / 2 : ℝ) ^ ((1 / 2 : ℝ) * degiorgiExp k) =
        (1 / 2 : ℝ) ^ (degiorgiExp (k + 1)) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2), degiorgiExp_succ]; congr 1; ring
    have hB_cancel : B ^ k * (1 / B) ^ k = 1 := by
      rw [← mul_pow, mul_one_div_cancel hB_pos.ne', one_pow]
    dsimp only [M]
    rw [hsqrt_M]
    calc C₁ * B ^ k * (γ * (1 / B ^ 2) ^ k * (1 / 2 : ℝ) ^ (degiorgiExp k)) *
          (1 / (3 * C₁ * B ^ 2) * (1 / B) ^ k * (1 / 2 : ℝ) ^ ((1 / 2 : ℝ) * degiorgiExp k))
        = (1 / 3 : ℝ) * γ * (B ^ k * (1 / B) ^ k) * ((1 / B ^ 2) * (1 / B ^ 2) ^ k) *
          ((1 / 2 : ℝ) ^ (degiorgiExp k) * (1 / 2 : ℝ) ^ ((1 / 2 : ℝ) * degiorgiExp k)) := by
          field_simp [hC₁_pos.ne', hB_pos.ne']
      _ = (1 / 3 : ℝ) * (γ * (1 / B ^ 2) ^ (k + 1) * (1 / 2 : ℝ) ^ (degiorgiExp (k + 1))) := by
          rw [hB_cancel, hrpow_mul, ← pow_succ']; ring
  -- Phase 1: `k = 0, ..., K₁`
  set F₁ : ℝ := max (ρ ^ 2) (3 * η)
  have hF₁_nn : 0 ≤ F₁ := le_trans (by positivity) (le_max_left _ _)
  have hSF₁ : S_K * Real.sqrt F₁ ≤ 1 := by
    have hsq : (S_K * Real.sqrt F₁) ^ 2 ≤ 1 := by
      rw [mul_pow, Real.sq_sqrt hF₁_nn]
      dsimp only [F₁]
      rcases max_cases (ρ ^ 2) (3 * η) with ⟨hmax, _⟩ | ⟨hmax, _⟩
      · rw [hmax, ← mul_pow]
        have : S_K * ρ ≤ 1 := hS_lin
        nlinarith [mul_nonneg hSK_pos.le hρ.le]
      · rw [hmax]; exact hS_err
    nlinarith [mul_nonneg hSK_pos.le (Real.sqrt_nonneg F₁)]
  have hphase1 : ∀ k ≤ K₁, V k ≤ max (M k) F₁ := by
    intro k hk
    induction k with
    | zero =>
      refine hinit.trans (le_trans ?_ (le_max_left _ _))
      dsimp only [M, γ]; simp
    | succ m ih =>
      have hm_lt : m < K₁ + K₂ := by omega
      have hVm : V m ≤ max (M m) F₁ := ih (Nat.le_of_succ_le hk)
      have hst := hstep m hm_lt
      have hCB := hCB_le m hm_lt
      rcases le_total (M m) F₁ with hMF | hFM
      · rw [max_eq_right hMF] at hVm
        have h1 : C₁ * B ^ m * V m * Real.sqrt (V m) ≤ (1 / 3 : ℝ) * F₁ := by
          have hsq := Real.sqrt_le_sqrt hVm
          calc C₁ * B ^ m * V m * Real.sqrt (V m)
              ≤ (S_K / 3) * F₁ * Real.sqrt F₁ :=
                mul_le_mul (mul_le_mul hCB hVm (hV0 m) (by positivity))
                  hsq (Real.sqrt_nonneg _) (by positivity)
            _ = (1 / 3 : ℝ) * (S_K * Real.sqrt F₁) * F₁ := by ring
            _ ≤ (1 / 3 : ℝ) * 1 * F₁ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hSF₁ (by norm_num)) hF₁_nn
            _ = (1 / 3 : ℝ) * F₁ := by ring
        have h2 : C₁ * B ^ m * ρ * V m ≤ (1 / 3 : ℝ) * F₁ := by
          calc C₁ * B ^ m * ρ * V m ≤ (S_K / 3) * ρ * F₁ :=
                mul_le_mul (mul_le_mul_of_nonneg_right hCB hρ.le) hVm (hV0 m) (by positivity)
            _ = (1 / 3 : ℝ) * (S_K * ρ) * F₁ := by ring
            _ ≤ (1 / 3 : ℝ) * 1 * F₁ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hS_lin (by norm_num)) hF₁_nn
            _ = (1 / 3 : ℝ) * F₁ := by ring
        have h3 : η ≤ (1 / 3 : ℝ) * F₁ := by
          have : 3 * η ≤ F₁ := le_max_right _ _
          linarith only [this]
        exact (hst.trans (by linarith only [h1, h2, h3])).trans (le_max_right _ _)
      · rw [max_eq_left hFM] at hVm
        have hρ_le : ρ ≤ Real.sqrt (M m) := by
          rw [← Real.sqrt_sq hρ.le]; exact Real.sqrt_le_sqrt ((le_max_left _ _).trans hFM)
        have h1 : C₁ * B ^ m * V m * Real.sqrt (V m) ≤ (1 / 3 : ℝ) * M (m + 1) := by
          calc C₁ * B ^ m * V m * Real.sqrt (V m)
              ≤ C₁ * B ^ m * M m * Real.sqrt (M m) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hVm (by positivity))
                  (Real.sqrt_le_sqrt hVm) (Real.sqrt_nonneg _) (by positivity)
            _ = (1 / 3 : ℝ) * M (m + 1) := hM_step m
        have h2 : C₁ * B ^ m * ρ * V m ≤ (1 / 3 : ℝ) * M (m + 1) := by
          calc C₁ * B ^ m * ρ * V m ≤ C₁ * B ^ m * Real.sqrt (M m) * M m :=
                mul_le_mul (mul_le_mul_of_nonneg_left hρ_le (by positivity))
                  hVm (hV0 m) (by positivity)
            _ = C₁ * B ^ m * M m * Real.sqrt (M m) := by ring
            _ = (1 / 3 : ℝ) * M (m + 1) := hM_step m
        have h3 : η ≤ (1 / 3 : ℝ) * F₁ := by
          have : 3 * η ≤ F₁ := le_max_right _ _
          linarith only [this]
        have hmax1 : M (m + 1) ≤ max (M (m + 1)) F₁ := le_max_left _ _
        have hmax2 : F₁ ≤ max (M (m + 1)) F₁ := le_max_right _ _
        linarith only [hst, h1, h2, h3, hmax1, hmax2]
  -- Phase 2: `j = 0, ..., K₂`
  set q : ℝ := S_K * ρ
  have hq_nn : 0 ≤ q := mul_nonneg hSK_pos.le hρ.le
  have hq_le1 : q ≤ 1 := hS_lin
  have hS3η : S_K * Real.sqrt (3 * η) ≤ 1 := by
    have hsq : (S_K * Real.sqrt (3 * η)) ^ 2 ≤ 1 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]; exact hS_err
    nlinarith [mul_nonneg hSK_pos.le (Real.sqrt_nonneg (3 * η))]
  have hphase2 : ∀ j ≤ K₂, V (K₁ + j) ≤ max (q ^ j * ρ ^ 2) (3 * η) := by
    intro j hj
    induction j with
    | zero =>
      simp only [Nat.add_zero, pow_zero, one_mul]
      have h1 := hphase1 K₁ le_rfl
      have hM_le : M K₁ ≤ ρ ^ 2 := hK₁
      exact h1.trans (max_le (le_trans hM_le (le_max_left _ _)) (le_rfl))
    | succ m ih =>
      have hm_lt : K₁ + m < K₁ + K₂ := by omega
      have hVm : V (K₁ + m) ≤ max (q ^ m * ρ ^ 2) (3 * η) := ih (Nat.le_of_succ_le hj)
      have hst := hstep (K₁ + m) hm_lt
      have hCB := hCB_le (K₁ + m) hm_lt
      set U := q ^ m * ρ ^ 2
      have hU_nn : 0 ≤ U := by dsimp only [U]; positivity
      have hU_le : U ≤ ρ ^ 2 := by
        dsimp only [U]
        exact (mul_le_mul_of_nonneg_right (pow_le_one₀ hq_nn hq_le1) (sq_nonneg ρ)).trans_eq
          (one_mul _)
      have hsqrt_U : Real.sqrt U ≤ ρ := by
        rw [← Real.sqrt_sq hρ.le]; exact Real.sqrt_le_sqrt hU_le
      rcases le_total U (3 * η) with hUη | hηU
      · rw [max_eq_right hUη] at hVm
        have h1 : C₁ * B ^ (K₁ + m) * V (K₁ + m) * Real.sqrt (V (K₁ + m)) ≤ η := by
          calc C₁ * B ^ (K₁ + m) * V (K₁ + m) * Real.sqrt (V (K₁ + m))
              ≤ (S_K / 3) * (3 * η) * Real.sqrt (3 * η) :=
                mul_le_mul (mul_le_mul hCB hVm (hV0 _) (by positivity))
                  (Real.sqrt_le_sqrt hVm) (Real.sqrt_nonneg _) (by positivity)
            _ = (S_K * Real.sqrt (3 * η)) * η := by ring
            _ ≤ 1 * η := mul_le_mul_of_nonneg_right hS3η hη
            _ = η := one_mul _
        have h2 : C₁ * B ^ (K₁ + m) * ρ * V (K₁ + m) ≤ η := by
          calc C₁ * B ^ (K₁ + m) * ρ * V (K₁ + m)
              ≤ (S_K / 3) * ρ * (3 * η) :=
                mul_le_mul (mul_le_mul_of_nonneg_right hCB hρ.le) hVm (hV0 _) (by positivity)
            _ = (S_K * ρ) * η := by ring
            _ ≤ 1 * η := mul_le_mul_of_nonneg_right hS_lin hη
            _ = η := one_mul _
        rw [← Nat.add_assoc]
        exact (hst.trans (by linarith only [h1, h2])).trans (le_max_right _ _)
      · rw [max_eq_left hηU] at hVm
        have hUnext : q ^ (m + 1) * ρ ^ 2 = q * U := by dsimp only [U]; rw [pow_succ']; ring
        have h1 : C₁ * B ^ (K₁ + m) * V (K₁ + m) * Real.sqrt (V (K₁ + m)) ≤
            (1 / 3 : ℝ) * (q * U) := by
          calc C₁ * B ^ (K₁ + m) * V (K₁ + m) * Real.sqrt (V (K₁ + m))
              ≤ (S_K / 3) * U * ρ :=
                mul_le_mul (mul_le_mul hCB hVm (hV0 _) (by positivity))
                  ((Real.sqrt_le_sqrt hVm).trans hsqrt_U) (Real.sqrt_nonneg _) (by positivity)
            _ = (1 / 3 : ℝ) * (q * U) := by dsimp only [q]; ring
        have h2 : C₁ * B ^ (K₁ + m) * ρ * V (K₁ + m) ≤ (1 / 3 : ℝ) * (q * U) := by
          calc C₁ * B ^ (K₁ + m) * ρ * V (K₁ + m)
              ≤ (S_K / 3) * ρ * U :=
                mul_le_mul (mul_le_mul_of_nonneg_right hCB hρ.le) hVm (hV0 _) (by positivity)
            _ = (1 / 3 : ℝ) * (q * U) := by dsimp only [q]; ring
        rw [← Nat.add_assoc, hUnext]
        have hmax1 : q * U ≤ max (q * U) (3 * η) := le_max_left _ _
        have hmax2 : 3 * η ≤ max (q * U) (3 * η) := le_max_right _ _
        linarith only [hst, h1, h2, hmax1, hmax2]
  exact hphase2 K₂ le_rfl

end DeGiorgiIteration

end ProbabilityTheory

end
