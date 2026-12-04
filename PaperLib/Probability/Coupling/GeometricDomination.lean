/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Hazard-Rate Geometric Domination, Conditional Intersections, and Anti-Correlated Indicators

This module develops discrete hazard-rate geometric tail and exponential moment bounds for
`ℕ`-valued random variables and adapted `0`-`1`-increment counting processes on finite probability
spaces (`PMF`), expected intersection bounds for independent and conditionally resampled random
finite sets, variance and Chebyshev lower-tail concentration for sums of pairwise negatively
correlated indicators, and negative correlation of distinct-symbol multiplicity thresholds under
independent draws, all proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main results

* `ProbabilityTheory.prob_ge_le_pow_of_prob_ge_succ_le`,
  `ProbabilityTheory.exp_mul_le_one_div_of_prob_ge_succ_le`,
  `ProbabilityTheory.exp_mul_le_of_prob_ge_succ_le`: hazard-rate geometric tail and exponential
  moment bounds for `ℕ`-valued random variables.
* `ProbabilityTheory.prob_ge_succ_le_prob_ge_terminal_of_adapted_condExp`,
  `ProbabilityTheory.prob_ge_succ_le_of_adapted_condExp`,
  `ProbabilityTheory.exp_mul_le_one_div_of_adapted_condExp`,
  `ProbabilityTheory.exp_mul_le_of_adapted_condExp`: optional-stopping hazard-rate domination and
  exponential moment bounds for adapted `0`-`1`-increment processes.
* `ProbabilityTheory.expected_card_inter_independent_le`,
  `ProbabilityTheory.expected_card_inter_cond_eq_sum_pos_fibers`,
  `ProbabilityTheory.expected_card_inter_le_cond`: expected intersection cardinality bounds for
  independent and conditioned random finite sets.
* `ProbabilityTheory.variance_sum_indicator_le_of_pairwise_neg_corr`,
  `ProbabilityTheory.prob_abs_sum_indicator_sub_ge_le_of_pairwise_neg_corr`,
  `ProbabilityTheory.prob_sum_indicator_ge_half_of_pairwise_neg_corr`,
  `ProbabilityTheory.prob_inter_le_mul_of_disjoint`,
  `ProbabilityTheory.prob_count_ge_inter_le_mul`: variance domination, Chebyshev and
  half-expectation concentration for pairwise anti-correlated indicators, and negative correlation
  of distinct-symbol multiplicity thresholds.
* `ProbabilityTheory.exists_adapted_condExp_witness_fin_two_bool`,
  `ProbabilityTheory.exists_prob_ge_succ_gt_of_adapted_condExp_le`,
  `ProbabilityTheory.exists_strict_expected_card_inter_witnesses`,
  `ProbabilityTheory.exists_neg_corr_multiplicity_witness`: concrete non-vacuity, strict
  separation, and hypothesis-sharpness witnesses.

## References

* S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory of
  Independence*, Oxford University Press, 2013, doi:10.1093/acprof:oso/9780199535255.001.0001,
  ISBN 978-0-19-953525-5.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Probability Theory and Stochastic
  Modelling 99, Springer, 2021, doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61871-1.
* D. A. Levin, Y. Peres, and E. L. Wilmer, *Markov Chains and Mixing Times*, 2nd ed., American
  Mathematical Society, Providence, RI, 2017, doi:10.1090/mbk/107, ISBN 978-1-4704-2962-1,
  MR3726904.

## Tags

geometric domination, hazard rate, optional stopping, conditional intersection, negative
correlation, Chebyshev inequality, finite probability
-/

public section

open scoped BigOperators ENNReal

namespace ProbabilityTheory

/-! ### 1. Hazard-rate geometric tail and exponential moment bounds -/

section HazardDomination

variable {Ω : Type*} [Fintype Ω]

/-- If `Y : Ω → ℕ` under `μ : PMF Ω` satisfies `P[Y ≥ j + 1] ≤ γ * P[Y ≥ j]` for every `j : ℕ`,
then `P[Y ≥ j] ≤ γ ^ j` for every `j : ℕ`. -/
theorem prob_ge_le_pow_of_prob_ge_succ_le (μ : PMF Ω) (Y : Ω → ℕ) {γ : ℝ}
    (h_step : ∀ j : ℕ,
      (∑ ω with Y ω ≥ j + 1, (μ ω).toReal) ≤ γ * ∑ ω with Y ω ≥ j, (μ ω).toReal)
    (j : ℕ) : (∑ ω with Y ω ≥ j, (μ ω).toReal) ≤ γ ^ j := by
  have hγ : 0 ≤ γ := by
    have hstep0 := h_step 0; rw [zero_add, show (∑ ω with Y ω ≥ 0, (μ ω).toReal) = 1 by simp,
      mul_one] at hstep0
    exact (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg).trans hstep0
  induction j with
  | zero => simp
  | succ j ih =>
    exact (h_step j).trans ((mul_le_mul_of_nonneg_left ih hγ).trans_eq (pow_succ' γ j).symm)

/-- If `Y : Ω → ℕ` satisfies `P[Y ≥ j + 1] ≤ γ * P[Y ≥ j]` for all `j : ℕ` and
`Real.exp t * γ < 1`, then `E[exp (t * Y)] ≤ 1 / (1 - Real.exp t * γ)`. -/
theorem exp_mul_le_one_div_of_prob_ge_succ_le (μ : PMF Ω) (Y : Ω → ℕ) {γ t : ℝ}
    (h_step : ∀ j : ℕ,
      (∑ ω with Y ω ≥ j + 1, (μ ω).toReal) ≤ γ * ∑ ω with Y ω ≥ j, (μ ω).toReal)
    (htγ : Real.exp t * γ < 1) :
    ∑ ω : Ω, (μ ω).toReal * Real.exp (t * (Y ω : ℝ)) ≤ 1 / (1 - Real.exp t * γ) := by
  have h_pow := prob_ge_le_pow_of_prob_ge_succ_le μ Y h_step
  have hγ : 0 ≤ γ := by
    simpa using (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg).trans (h_pow 1)
  have hden : 0 < 1 - Real.exp t * γ := sub_pos.mpr htγ
  have hx0 : 0 ≤ Real.exp t * γ := mul_nonneg (Real.exp_pos t).le hγ
  by_cases ht : 0 ≤ t
  · let M : ℕ := Finset.univ.sup Y
    have hexp (ω : Ω) : Real.exp (t * (Y ω : ℝ)) =
        1 + (Real.exp t - 1) * ∑ j ∈ Finset.range M, if Y ω ≥ j + 1 then Real.exp t ^ j else 0 := by
      have h_geom := geom_sum_mul (Real.exp t) (Y ω)
      have h_range : (∑ j ∈ Finset.range (Y ω), Real.exp t ^ j) =
          ∑ j ∈ Finset.range M, if Y ω ≥ j + 1 then Real.exp t ^ j else 0 := by
        rw [← Finset.sum_filter]; congr 1; ext j
        simp only [Finset.mem_range, Finset.mem_filter, ge_iff_le]
        have hYω : Y ω ≤ M := Finset.le_sup (Finset.mem_univ ω); omega
      rw [mul_comm, Real.exp_nat_mul, ← h_range]; linarith
    have h_sum_eq : ∑ ω : Ω, (μ ω).toReal * Real.exp (t * (Y ω : ℝ)) =
        1 + (Real.exp t - 1) *
          ∑ j ∈ Finset.range M, Real.exp t ^ j * ∑ ω with Y ω ≥ j + 1, (μ ω).toReal := by
      calc ∑ ω : Ω, (μ ω).toReal * Real.exp (t * (Y ω : ℝ))
          = ∑ ω : Ω, ((μ ω).toReal + (Real.exp t - 1) * ∑ j ∈ Finset.range M,
              if Y ω ≥ j + 1 then (μ ω).toReal * Real.exp t ^ j else 0) :=
            Finset.sum_congr rfl fun ω _ ↦ by
              rw [hexp ω, mul_add, mul_one, ← mul_assoc, mul_comm (μ ω).toReal, mul_assoc,
                Finset.mul_sum]
              congr 2; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
        _ = _ := by
            rw [Finset.sum_add_distrib, PMF.sum_toReal_eq_one, ← Finset.mul_sum, Finset.sum_comm]
            congr 2; exact Finset.sum_congr rfl fun _ _ ↦ by
              rw [← Finset.sum_filter, ← Finset.sum_mul, mul_comm]
    have h_inner : ∑ j ∈ Finset.range M, Real.exp t ^ j * (∑ ω with Y ω ≥ j + 1, (μ ω).toReal) ≤
        γ * ∑ j ∈ Finset.range M, (Real.exp t * γ) ^ j := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
      exact (mul_le_mul_of_nonneg_left (h_pow (j + 1))
        (pow_nonneg (Real.exp_pos t).le j)).trans_eq (by rw [pow_succ', mul_pow]; ring)
    have het1 : 0 ≤ Real.exp t - 1 := sub_nonneg.mpr (Real.one_le_exp ht)
    have h_geom_x : (∑ j ∈ Finset.range M, (Real.exp t * γ) ^ j) * (1 - Real.exp t * γ) ≤ 1 := by
      rw [geom_sum_mul_neg]; linarith [pow_nonneg hx0 M]
    rw [le_div_iff₀ hden, h_sum_eq]
    linarith [mul_le_mul_of_nonneg_right
      (add_le_add_left (mul_le_mul_of_nonneg_left h_inner het1) 1) hden.le,
      mul_le_mul_of_nonneg_left h_geom_x (mul_nonneg het1 hγ)]
  · exact (μ.sum_toReal_mul_le Finset.univ zero_le_one fun ω _ ↦ Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ht) (Nat.cast_nonneg _))).trans
      (one_le_one_div hden (by linarith))

/-- Linearized discrete geometric-domination moment bound: if `P[Y ≥ j + 1] ≤ γ * P[Y ≥ j]` for all
`j : ℕ` and `Real.exp t * γ ≤ 1 / 2` (in particular whenever `Real.exp t * γ ≤ 1 / 10`), then
`E[exp (t * Y)] ≤ 1 + 2 * Real.exp t * γ`. -/
theorem exp_mul_le_of_prob_ge_succ_le (μ : PMF Ω) (Y : Ω → ℕ) {γ t : ℝ}
    (h_step : ∀ j : ℕ,
      (∑ ω with Y ω ≥ j + 1, (μ ω).toReal) ≤ γ * ∑ ω with Y ω ≥ j, (μ ω).toReal)
    (htγ : Real.exp t * γ ≤ 1 / 2) :
    ∑ ω : Ω, (μ ω).toReal * Real.exp (t * (Y ω : ℝ)) ≤ 1 + 2 * Real.exp t * γ := by
  have hγ : 0 ≤ γ := by
    simpa using (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg).trans
      (prob_ge_le_pow_of_prob_ge_succ_le μ Y h_step 1)
  have hx0 : 0 ≤ Real.exp t * γ := mul_nonneg (Real.exp_pos t).le hγ
  refine (exp_mul_le_one_div_of_prob_ge_succ_le μ Y h_step (by linarith)).trans ?_
  rw [div_le_iff₀ (by linarith)]; nlinarith

end HazardDomination

/-! ### 2. Optional stopping for adapted unit-increment exploration processes -/

section AdaptedRemainingJump

variable {Ω : Type*} [Fintype Ω] {α : ℕ → Type*} [∀ i, DecidableEq (α i)]

/-- Optional-stopping tail bound for an adapted `0`-`1`-increment counting process `C`: if `C`
starts at `0`, increases by `0` or `1` at each step `< N`, is adapted to nested prefix projections
`proj`, dominates `Y` at time `N` (`Y ω ≤ C N ω`), and satisfies `E[Y - C i | proj i] ≤ γ` for
every `i ≤ N`, then `P[Y ≥ j + 1] ≤ γ * P[C N ≥ j]` for every `j : ℕ`. -/
theorem prob_ge_succ_le_prob_ge_terminal_of_adapted_condExp (μ : PMF Ω) (N : ℕ)
    (proj : (i : ℕ) → Ω → α i) (C : ℕ → Ω → ℕ) (Y : Ω → ℕ) {γ : ℝ}
    (hproj : ∀ i < N, ∀ ω₁ ω₂, proj (i + 1) ω₁ = proj (i + 1) ω₂ → proj i ω₁ = proj i ω₂)
    (hC₀ : ∀ ω, C 0 ω = 0)
    (hC_step : ∀ i < N, ∀ ω, C i ω ≤ C (i + 1) ω ∧ C (i + 1) ω ≤ C i ω + 1)
    (hC_adapt : ∀ i ≤ N, ∀ ω₁ ω₂, proj i ω₁ = proj i ω₂ → C i ω₁ = C i ω₂)
    (hY : ∀ ω, Y ω ≤ C N ω)
    (h_cond : ∀ i ≤ N, ∀ ω₀ : Ω,
      (∑ ω with proj i ω = proj i ω₀, (μ ω).toReal * ((Y ω - C i ω : ℕ) : ℝ)) ≤
        γ * ∑ ω with proj i ω = proj i ω₀, (μ ω).toReal)
    (j : ℕ) : (∑ ω with Y ω ≥ j + 1, (μ ω).toReal) ≤ γ * ∑ ω with C N ω ≥ j, (μ ω).toReal := by
  -- Step 1: monotonicity of `C` and prefix-projection refinement across `k ≤ i ≤ N`
  have hC_mono (ω : Ω) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ N) : C a ω ≤ C b ω := by
    induction b with
    | zero => obtain rfl := Nat.eq_zero_of_le_zero hab; exact le_rfl
    | succ b ih =>
      exact (eq_or_lt_of_le hab).elim (fun h ↦ h ▸ le_rfl) fun hlt ↦
        (ih (Nat.lt_succ_iff.mp hlt) (by omega)).trans (hC_step b (by omega) ω).1
  have hproj_le {k i : ℕ} (hki : k ≤ i) (hi : i ≤ N) {ω₁ ω₂ : Ω}
      (heq : proj i ω₁ = proj i ω₂) : proj k ω₁ = proj k ω₂ := by
    induction i with
    | zero => obtain rfl := Nat.eq_zero_of_le_zero hki; exact heq
    | succ i ih =>
      exact (eq_or_lt_of_le hki).elim (fun h ↦ h ▸ heq) fun hlt ↦
        ih (Nat.lt_succ_iff.mp hlt) (by omega) (hproj i (by omega) ω₁ ω₂ heq)
  -- Step 2: partition `{C N ≥ j}` and `{Y ≥ j + 1}` by the first hitting time `τ` of level `j`
  let S (ω : Ω) : Finset ℕ := (Finset.range (N + 1)).filter (fun k ↦ j ≤ C k ω)
  let τ (ω : Ω) : ℕ := if h : (S ω).Nonempty then (S ω).min' h else 0
  have hτ_mem (ω : Ω) : τ ω ∈ Finset.range (N + 1) := by
    dsimp only [τ]; split_ifs with h
    · exact (Finset.mem_filter.mp (Finset.min'_mem (S ω) h)).1
    · simp
  let hit (i : ℕ) (ω : Ω) : Prop := (∀ k ∈ Finset.range i, C k ω < j) ∧ j ≤ C i ω
  have hτ_iff {i : ℕ} (hi : i ≤ N) (ω : Ω) : (C N ω ≥ j ∧ τ ω = i) ↔ hit i ω := by
    refine ⟨fun ⟨hCN, hτi⟩ ↦ ?_, fun ⟨hprev, hge⟩ ↦ ⟨hge.trans (hC_mono ω hi le_rfl), ?_⟩⟩
    · have hne : (S ω).Nonempty := ⟨N, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hCN⟩⟩
      have hmin : (S ω).min' hne = i := by simpa [τ, hne] using hτi
      refine ⟨fun k hk ↦ ?_, hmin ▸ (Finset.mem_filter.mp (Finset.min'_mem (S ω) hne)).2⟩
      rw [Finset.mem_range] at hk
      have hk_not : k ∉ S ω := fun hm ↦ not_le.mpr (hmin ▸ hk) (Finset.min'_le (S ω) k hm)
      simpa [S, Finset.mem_filter, Finset.mem_range, show k < N + 1 by omega] using hk_not
    · have hiS : i ∈ S ω := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hge⟩
      have hne : (S ω).Nonempty := ⟨i, hiS⟩
      rw [show τ ω = (S ω).min' hne by simp [τ, hne]]
      refine le_antisymm (Finset.min'_le (S ω) i hiS) (Finset.le_min' (S ω) hne i fun k hk ↦ ?_)
      by_contra hlt
      exact absurd (Finset.mem_filter.mp hk).2
        (not_le.mpr (hprev k (Finset.mem_range.mpr (not_le.mp hlt))))
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (fun ω : Ω ↦ Y ω ≥ j + 1))
      (g := τ) (t := Finset.range (N + 1)) (fun ω _ ↦ hτ_mem ω),
    ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (fun ω : Ω ↦ C N ω ≥ j))
      (g := τ) (t := Finset.range (N + 1)) (fun ω _ ↦ hτ_mem ω), Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi_mem ↦ ?_
  -- Step 3: show `C i = j` on `hit i` and measurability of `hit i` under `proj i`
  have hi : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_mem)
  have hhit_eq {ω : Ω} : hit i ω → C i ω = j := by
    rintro ⟨hprev, hge⟩; rcases i with _ | m
    · have := hC₀ ω; omega
    · have := hprev m (Finset.mem_range.mpr (Nat.lt_succ_self m))
      have := (hC_step m (by omega) ω).2; omega
  have hhit_adapt {ω₁ ω₂ : Ω} (heq : proj i ω₁ = proj i ω₂) : hit i ω₁ ↔ hit i ω₂ := by
    have hCi := hC_adapt i hi ω₁ ω₂ heq
    have hCk : ∀ k ∈ Finset.range i, C k ω₁ = C k ω₂ := fun k hk ↦
      hC_adapt k (by simp only [Finset.mem_range] at hk; omega) ω₁ ω₂
        (hproj_le (by simp only [Finset.mem_range] at hk; omega) hi heq)
    exact ⟨fun ⟨hp, hg⟩ ↦ ⟨fun k hk ↦ hCk k hk ▸ hp k hk, hCi ▸ hg⟩,
      fun ⟨hp, hg⟩ ↦ ⟨fun k hk ↦ (hCk k hk).symm ▸ hp k hk, hCi.symm ▸ hg⟩⟩
  -- Step 4: fiberwise conditional remaining-jump bound over `proj i` fibers of `hit i`
  let Ei := Finset.univ.filter (fun ω : Ω ↦ hit i ω)
  rw [show (Finset.univ.filter (fun ω : Ω ↦ C N ω ≥ j)).filter (fun ω ↦ τ ω = i) = Ei by
      ext ω; simp [Ei, Finset.mem_filter, hτ_iff hi ω],
    show (Finset.univ.filter (fun ω : Ω ↦ Y ω ≥ j + 1)).filter (fun ω ↦ τ ω = i) =
        Ei.filter (fun ω ↦ Y ω ≥ j + 1) by
      ext ω; simp only [Ei, Finset.mem_filter, Finset.mem_univ, true_and, ← hτ_iff hi ω]
      exact ⟨fun ⟨hYω, hτi⟩ ↦ ⟨⟨by have := hY ω; omega, hτi⟩, hYω⟩,
        fun ⟨⟨_, hτi⟩, hYω⟩ ↦ ⟨hYω, hτi⟩⟩,
    ← Finset.sum_fiberwise_of_maps_to (s := Ei.filter (fun ω ↦ Y ω ≥ j + 1)) (g := proj i)
      (t := Ei.image (proj i))
      (fun ω hω ↦ Finset.mem_image_of_mem (proj i) (Finset.mem_filter.mp hω).1),
    ← Finset.sum_fiberwise_of_maps_to (s := Ei) (g := proj i) (t := Ei.image (proj i))
      (fun ω hω ↦ Finset.mem_image_of_mem (proj i) hω), Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha ↦ ?_
  rcases Finset.mem_image.mp ha with ⟨ω₀, hω₀_Ei, rfl⟩
  have hhit₀ : hit i ω₀ := (Finset.mem_filter.mp hω₀_Ei).2
  rw [Finset.filter_comm, show Ei.filter (fun ω ↦ proj i ω = proj i ω₀) =
      Finset.univ.filter (fun ω : Ω ↦ proj i ω = proj i ω₀) by
    ext ω; simp only [Ei, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    exact fun heq ↦ (hhit_adapt heq).mpr hhit₀, Finset.sum_filter]
  refine le_trans (Finset.sum_le_sum fun ω hω ↦ ?_) (h_cond i hi ω₀)
  have hCi : C i ω = j := hhit_eq ((hhit_adapt (Finset.mem_filter.mp hω).2).mpr hhit₀)
  split_ifs with hYω
  · exact le_mul_of_one_le_right ENNReal.toReal_nonneg
      (by exact_mod_cast (show 1 ≤ Y ω - C i ω by omega))
  · exact mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)

/-- If `C` is an adapted `0`-`1`-increment counting process along nested prefix projections `proj`,
`Y` equals `C N` pointwise, and the fiberwise conditional remaining-jump expectation is bounded by
`γ` at every step `i ≤ N`, then `P[Y ≥ j + 1] ≤ γ * P[Y ≥ j]` for every `j : ℕ`. -/
theorem prob_ge_succ_le_of_adapted_condExp (μ : PMF Ω) (N : ℕ) (proj : (i : ℕ) → Ω → α i)
    (C : ℕ → Ω → ℕ) (Y : Ω → ℕ) {γ : ℝ}
    (hproj : ∀ i < N, ∀ ω₁ ω₂, proj (i + 1) ω₁ = proj (i + 1) ω₂ → proj i ω₁ = proj i ω₂)
    (hC₀ : ∀ ω, C 0 ω = 0)
    (hC_step : ∀ i < N, ∀ ω, C i ω ≤ C (i + 1) ω ∧ C (i + 1) ω ≤ C i ω + 1)
    (hC_adapt : ∀ i ≤ N, ∀ ω₁ ω₂, proj i ω₁ = proj i ω₂ → C i ω₁ = C i ω₂)
    (hY : ∀ ω, Y ω = C N ω)
    (h_cond : ∀ i ≤ N, ∀ ω₀ : Ω,
      (∑ ω with proj i ω = proj i ω₀, (μ ω).toReal * ((Y ω - C i ω : ℕ) : ℝ)) ≤
        γ * ∑ ω with proj i ω = proj i ω₀, (μ ω).toReal)
    (j : ℕ) : (∑ ω with Y ω ≥ j + 1, (μ ω).toReal) ≤ γ * ∑ ω with Y ω ≥ j, (μ ω).toReal := by
  simpa only [← hY] using prob_ge_succ_le_prob_ge_terminal_of_adapted_condExp μ N proj C Y
    hproj hC₀ hC_step hC_adapt (fun ω ↦ (hY ω).le) h_cond j

/-- Rational exponential moment bound `E[exp (t * Y)] ≤ 1 / (1 - Real.exp t * γ)` for the terminal
count `Y = C N` of an adapted `0`-`1`-increment counting process whenever `Real.exp t * γ < 1`. -/
theorem exp_mul_le_one_div_of_adapted_condExp (μ : PMF Ω) (N : ℕ) (proj : (i : ℕ) → Ω → α i)
    (C : ℕ → Ω → ℕ) (Y : Ω → ℕ) {γ t : ℝ}
    (hproj : ∀ i < N, ∀ ω₁ ω₂, proj (i + 1) ω₁ = proj (i + 1) ω₂ → proj i ω₁ = proj i ω₂)
    (hC₀ : ∀ ω, C 0 ω = 0)
    (hC_step : ∀ i < N, ∀ ω, C i ω ≤ C (i + 1) ω ∧ C (i + 1) ω ≤ C i ω + 1)
    (hC_adapt : ∀ i ≤ N, ∀ ω₁ ω₂, proj i ω₁ = proj i ω₂ → C i ω₁ = C i ω₂)
    (hY : ∀ ω, Y ω = C N ω)
    (h_cond : ∀ i ≤ N, ∀ ω₀ : Ω,
      (∑ ω with proj i ω = proj i ω₀, (μ ω).toReal * ((Y ω - C i ω : ℕ) : ℝ)) ≤
        γ * ∑ ω with proj i ω = proj i ω₀, (μ ω).toReal)
    (htγ : Real.exp t * γ < 1) :
    ∑ ω : Ω, (μ ω).toReal * Real.exp (t * (Y ω : ℝ)) ≤ 1 / (1 - Real.exp t * γ) :=
  exp_mul_le_one_div_of_prob_ge_succ_le μ Y
    (prob_ge_succ_le_of_adapted_condExp μ N proj C Y hproj hC₀ hC_step hC_adapt hY h_cond) htγ

/-- Linearized exponential moment bound `E[exp (t * Y)] ≤ 1 + 2 * Real.exp t * γ` for the terminal
count `Y = C N` of an adapted `0`-`1`-increment process whenever `Real.exp t * γ ≤ 1 / 2`. -/
theorem exp_mul_le_of_adapted_condExp (μ : PMF Ω) (N : ℕ) (proj : (i : ℕ) → Ω → α i)
    (C : ℕ → Ω → ℕ) (Y : Ω → ℕ) {γ t : ℝ}
    (hproj : ∀ i < N, ∀ ω₁ ω₂, proj (i + 1) ω₁ = proj (i + 1) ω₂ → proj i ω₁ = proj i ω₂)
    (hC₀ : ∀ ω, C 0 ω = 0)
    (hC_step : ∀ i < N, ∀ ω, C i ω ≤ C (i + 1) ω ∧ C (i + 1) ω ≤ C i ω + 1)
    (hC_adapt : ∀ i ≤ N, ∀ ω₁ ω₂, proj i ω₁ = proj i ω₂ → C i ω₁ = C i ω₂)
    (hY : ∀ ω, Y ω = C N ω)
    (h_cond : ∀ i ≤ N, ∀ ω₀ : Ω,
      (∑ ω with proj i ω = proj i ω₀, (μ ω).toReal * ((Y ω - C i ω : ℕ) : ℝ)) ≤
        γ * ∑ ω with proj i ω = proj i ω₀, (μ ω).toReal)
    (htγ : Real.exp t * γ ≤ 1 / 2) :
    ∑ ω : Ω, (μ ω).toReal * Real.exp (t * (Y ω : ℝ)) ≤ 1 + 2 * Real.exp t * γ :=
  exp_mul_le_of_prob_ge_succ_le μ Y
    (prob_ge_succ_le_of_adapted_condExp μ N proj C Y hproj hC₀ hC_step hC_adapt hY h_cond) htγ

end AdaptedRemainingJump

/-! ### 3. Independent and conditional finite-set intersection bounds -/

section SetIntersectionBounds

private lemma sum_mul_card_inter_eq {Ω₁ Ω₂ α : Type*} [Fintype Ω₁] [Fintype Ω₂] [DecidableEq α]
    (p : Ω₁ → ℝ) (q : Ω₂ → ℝ) (A : Ω₁ → Finset α) (B : Ω₂ → Finset α) (U : Finset α)
    (hA : ∀ ω₁, A ω₁ ⊆ U) :
    ∑ ω₁, ∑ ω₂, p ω₁ * q ω₂ * ((A ω₁ ∩ B ω₂).card : ℝ) =
      ∑ a ∈ U, (∑ ω₁ with a ∈ A ω₁, p ω₁) * (∑ ω₂ with a ∈ B ω₂, q ω₂) := by
  have hcard (ω₁ : Ω₁) (ω₂ : Ω₂) : ((A ω₁ ∩ B ω₂).card : ℝ) =
      ∑ a ∈ U, (if a ∈ A ω₁ then (1 : ℝ) else 0) * (if a ∈ B ω₂ then 1 else 0) := by
    have hfilt : U.filter (fun a ↦ a ∈ A ω₁ ∧ a ∈ B ω₂) = A ω₁ ∩ B ω₂ := by
      ext a; simp only [Finset.mem_filter, Finset.mem_inter, and_iff_right_iff_imp]
      exact fun h ↦ hA ω₁ h.1
    rw [← hfilt, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
    exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp_all
  simp_rw [hcard]; conv_lhs => arg 2; ext ω₁; arg 2; ext ω₂; rw [Finset.mul_sum]
  rw [Finset.sum_comm]; conv_lhs => arg 2; ext ω₂; rw [Finset.sum_comm]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  calc ∑ ω₂, ∑ ω₁, p ω₁ * q ω₂ * ((if a ∈ A ω₁ then (1 : ℝ) else 0) * if a ∈ B ω₂ then 1 else 0)
      = ∑ ω₂, (if a ∈ B ω₂ then q ω₂ else 0) * ∑ ω₁, (if a ∈ A ω₁ then p ω₁ else 0) :=
        Finset.sum_congr rfl fun ω₂ _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    _ = (∑ ω₁ with a ∈ A ω₁, p ω₁) * (∑ ω₂ with a ∈ B ω₂, q ω₂) := by
        rw [← Finset.sum_mul, ← Finset.sum_filter, ← Finset.sum_filter]; exact mul_comm _ _

/-- For independent random finite sets `A : Ω₁ → Finset α` (`μA : PMF Ω₁`) and `B : Ω₂ → Finset α`
(`μB : PMF Ω₂`), `E[|A ∩ B|] ≤ (E[|A ∩ A'|] + E[|B ∩ B'|]) / 2`. -/
theorem expected_card_inter_independent_le {Ω₁ Ω₂ α : Type*} [Fintype Ω₁] [Fintype Ω₂]
    [DecidableEq α] (μA : PMF Ω₁) (μB : PMF Ω₂) (A : Ω₁ → Finset α) (B : Ω₂ → Finset α) :
    ∑ ω₁, ∑ ω₂, (μA ω₁).toReal * (μB ω₂).toReal * ((A ω₁ ∩ B ω₂).card : ℝ) ≤
      (∑ ω₁, ∑ ω₁', (μA ω₁).toReal * (μA ω₁').toReal * ((A ω₁ ∩ A ω₁').card : ℝ) +
        ∑ ω₂, ∑ ω₂', (μB ω₂).toReal * (μB ω₂').toReal * ((B ω₂ ∩ B ω₂').card : ℝ)) / 2 := by
  let U : Finset α := Finset.univ.biUnion A ∪ Finset.univ.biUnion B
  have hAU (ω₁ : Ω₁) : A ω₁ ⊆ U :=
    (Finset.subset_biUnion_of_mem A (Finset.mem_univ ω₁)).trans Finset.subset_union_left
  have hBU (ω₂ : Ω₂) : B ω₂ ⊆ U :=
    (Finset.subset_biUnion_of_mem B (Finset.mem_univ ω₂)).trans Finset.subset_union_right
  rw [sum_mul_card_inter_eq _ _ A B U hAU, sum_mul_card_inter_eq _ _ A A U hAU,
    sum_mul_card_inter_eq _ _ B B U hBU, ← Finset.sum_add_distrib, Finset.sum_div]
  exact Finset.sum_le_sum fun a _ ↦ by
    linarith [sq_nonneg ((∑ ω₁ with a ∈ A ω₁, (μA ω₁).toReal) - ∑ ω₂ with a ∈ B ω₂, (μB ω₂).toReal)]

private lemma sum_pos_fibers_eq {Ω β : Type*} [Fintype Ω] [DecidableEq β] (μ : PMF Ω)
    (F : Ω → β) (g : Ω → ℝ) (hg : ∀ ω, (μ ω).toReal = 0 → g ω = 0) :
    (∑ ω : Ω, g ω) =
      ∑ b ∈ (Finset.univ.image F).filter (fun b ↦ 0 < ∑ ω with F ω = b, (μ ω).toReal),
        ∑ ω with F ω = b, g ω := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (g := F) (t := Finset.univ.image F)
    (fun ω _ ↦ Finset.mem_image_of_mem F (Finset.mem_univ ω)), Finset.sum_filter]
  refine Finset.sum_congr rfl fun b _ ↦ ?_; split_ifs with hb
  · rfl
  · exact Finset.sum_eq_zero fun ω hω ↦ hg ω (le_antisymm
      ((Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) hω).trans (not_lt.mp hb))
      ENNReal.toReal_nonneg)

/-- Decomposition of the conditional independent-copy self-intersection expectation over strictly
positive-mass fibers of `F : Ω → β`, confirming that zero-mass fibers contribute `0` independently
of totalized `0⁻¹ = 0`. -/
theorem expected_card_inter_cond_eq_sum_pos_fibers {Ω α β : Type*} [Fintype Ω] [DecidableEq α]
    [DecidableEq β] (μ : PMF Ω) (A : Ω → Finset α) (F : Ω → β) :
    (∑ ω₁, ∑ ω₂ with F ω₁ = F ω₂,
        (μ ω₁).toReal * (μ ω₂).toReal * (∑ ω with F ω = F ω₁, (μ ω).toReal)⁻¹ *
          ((A ω₁ ∩ A ω₂).card : ℝ)) =
      ∑ b ∈ (Finset.univ.image F).filter (fun b ↦ 0 < ∑ ω with F ω = b, (μ ω).toReal),
        (∑ ω with F ω = b, (μ ω).toReal)⁻¹ *
          ∑ ω₁ with F ω₁ = b, ∑ ω₂ with F ω₂ = b,
            (μ ω₁).toReal * (μ ω₂).toReal * ((A ω₁ ∩ A ω₂).card : ℝ) := by
  rw [sum_pos_fibers_eq μ F _ (fun ω₁ h0 ↦ by simp [h0])]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω₁ hω₁ ↦ ?_
  have hF₁ : F ω₁ = b := (Finset.mem_filter.mp hω₁).2
  rw [Finset.mul_sum, show Finset.univ.filter (fun ω₂ ↦ F ω₁ = F ω₂) =
      Finset.univ.filter (fun ω₂ ↦ F ω₂ = b) by ext ω₂; simp [hF₁, eq_comm]]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [hF₁]; ring

/-- Monotonicity of expected self-intersection cardinality under conditioning: for any `μ : PMF Ω`,
`A : Ω → Finset α`, and `F : Ω → β`, `E[|A ∩ A'|] ≤ E[|A_F ∩ A'_F|]`. -/
theorem expected_card_inter_le_cond {Ω α β : Type*} [Fintype Ω] [DecidableEq α] [DecidableEq β]
    (μ : PMF Ω) (A : Ω → Finset α) (F : Ω → β) :
    ∑ ω₁, ∑ ω₂, (μ ω₁).toReal * (μ ω₂).toReal * ((A ω₁ ∩ A ω₂).card : ℝ) ≤
      ∑ ω₁, ∑ ω₂ with F ω₁ = F ω₂,
        (μ ω₁).toReal * (μ ω₂).toReal * (∑ ω with F ω = F ω₁, (μ ω).toReal)⁻¹ *
          ((A ω₁ ∩ A ω₂).card : ℝ) := by
  let U : Finset α := Finset.univ.biUnion A
  have hAU (ω : Ω) : A ω ⊆ U := Finset.subset_biUnion_of_mem A (Finset.mem_univ ω)
  let Bpos : Finset β := (Finset.univ.image F).filter (fun b ↦ 0 < ∑ ω with F ω = b, (μ ω).toReal)
  have h_mass_sum : ∑ b ∈ Bpos, (∑ ω with F ω = b, (μ ω).toReal) = 1 := by
    simpa [PMF.sum_toReal_eq_one] using (sum_pos_fibers_eq μ F _ fun _ h ↦ h).symm
  rw [sum_mul_card_inter_eq _ _ A A U hAU, expected_card_inter_cond_eq_sum_pos_fibers μ A F]
  have hfib_eq (b : β) : (∑ ω₁ with F ω₁ = b, ∑ ω₂ with F ω₂ = b,
        (μ ω₁).toReal * (μ ω₂).toReal * ((A ω₁ ∩ A ω₂).card : ℝ)) =
      ∑ a ∈ U, (∑ ω with F ω = b ∧ a ∈ A ω, (μ ω).toReal) ^ 2 := by
    let pb : Ω → ℝ := fun ω ↦ if F ω = b then (μ ω).toReal else 0
    have h1 : (∑ ω₁ with F ω₁ = b, ∑ ω₂ with F ω₂ = b,
          (μ ω₁).toReal * (μ ω₂).toReal * ((A ω₁ ∩ A ω₂).card : ℝ)) =
        ∑ ω₁, ∑ ω₂, pb ω₁ * pb ω₂ * ((A ω₁ ∩ A ω₂).card : ℝ) := by
      simp_rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun ω₁ _ ↦ ?_
      split_ifs with h₁
      · refine Finset.sum_congr rfl fun ω₂ _ ↦ ?_; split_ifs with h₂ <;> simp [pb, h₁, h₂]
      · symm; exact Finset.sum_eq_zero fun ω₂ _ ↦ by simp [pb, h₁]
    rw [h1, sum_mul_card_inter_eq pb pb A A U hAU]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [show (∑ ω with a ∈ A ω, pb ω) = ∑ ω with F ω = b ∧ a ∈ A ω, (μ ω).toReal by
      simp only [pb, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_filter]
      congr 1; ext ω; simp [and_comm], sq]
  simp_rw [hfib_eq, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  set Pa : ℝ := ∑ ω with a ∈ A ω, (μ ω).toReal
  have hPa_eq : Pa = ∑ b ∈ Bpos, ∑ ω with F ω = b ∧ a ∈ A ω, (μ ω).toReal := by
    rw [show Pa = ∑ ω, if a ∈ A ω then (μ ω).toReal else 0 by
        dsimp only [Pa]; rw [Finset.sum_filter],
      sum_pos_fibers_eq μ F _ (fun _ h0 ↦ by simp [h0])]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [← Finset.sum_filter, Finset.filter_filter]
  have hvar : 0 ≤ ∑ b ∈ Bpos, (∑ ω with F ω = b, (μ ω).toReal) *
      ((∑ ω with F ω = b ∧ a ∈ A ω, (μ ω).toReal) * (∑ ω with F ω = b, (μ ω).toReal)⁻¹ - Pa) ^ 2 :=
    Finset.sum_nonneg fun b hb ↦ mul_nonneg (Finset.mem_filter.mp hb).2.le (sq_nonneg _)
  have hexpand : ∀ b ∈ Bpos, (∑ ω with F ω = b, (μ ω).toReal) *
        ((∑ ω with F ω = b ∧ a ∈ A ω, (μ ω).toReal) *
          (∑ ω with F ω = b, (μ ω).toReal)⁻¹ - Pa) ^ 2 =
      (∑ ω with F ω = b, (μ ω).toReal)⁻¹ * (∑ ω with F ω = b ∧ a ∈ A ω, (μ ω).toReal) ^ 2 -
      2 * Pa * (∑ ω with F ω = b ∧ a ∈ A ω, (μ ω).toReal) +
      (∑ ω with F ω = b, (μ ω).toReal) * Pa ^ 2 := fun b hb ↦ by
    have hmb := (Finset.mem_filter.mp hb).2.ne'; field_simp [hmb]; ring
  rw [Finset.sum_congr rfl hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, ← hPa_eq, h_mass_sum] at hvar
  rw [← Finset.mul_sum, show (∑ i with a ∈ A i, (μ i).toReal) = Pa from rfl, ← sq]; linarith

end SetIntersectionBounds

/-! ### 4. Anti-correlated indicator sums and multinomial multiplicity thresholds -/

section AntiCorrelatedIndicators

/-- **Variance bound for pairwise negatively correlated indicators**: for `μ : PMF Ω`,
`S : Finset ι`, and predicates `P : ι → Ω → Prop` (`[∀ i, DecidablePred (P i)]`) satisfying
`P[P i ∧ P j] ≤ P[P i] * P[P j]` for distinct `i, j ∈ S`, the centered second moment of
`Z(ω) = #{i ∈ S | P i ω}` is at most `∑ i ∈ S, P[P i] * (1 - P[P i]) ≤ ∑ i ∈ S, P[P i]`. -/
theorem variance_sum_indicator_le_of_pairwise_neg_corr {Ω ι : Type*} [Fintype Ω] (μ : PMF Ω)
    (S : Finset ι) (P : ι → Ω → Prop) [∀ i, DecidablePred (P i)]
    (h_neg : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      (∑ ω with P i ω ∧ P j ω, (μ ω).toReal) ≤
        (∑ ω with P i ω, (μ ω).toReal) * (∑ ω with P j ω, (μ ω).toReal)) :
    (∑ ω : Ω, (μ ω).toReal * (((S.filter (fun i ↦ P i ω)).card : ℝ) -
        ∑ i ∈ S, ∑ ω' with P i ω', (μ ω').toReal) ^ 2) ≤
      ∑ i ∈ S, (∑ ω with P i ω, (μ ω).toReal) * (1 - ∑ ω with P i ω, (μ ω).toReal) ∧
    (∑ i ∈ S, (∑ ω with P i ω, (μ ω).toReal) * (1 - ∑ ω with P i ω, (μ ω).toReal)) ≤
      ∑ i ∈ S, ∑ ω with P i ω, (μ ω).toReal := by
  classical
  let p : ι → ℝ := fun i ↦ ∑ ω with P i ω, (μ ω).toReal
  let ind : ι → Ω → ℝ := fun i ω ↦ if P i ω then 1 else 0
  have hp_eq (i : ι) : ∑ ω : Ω, (μ ω).toReal * ind i ω = p i := by
    simp only [ind, p, mul_boole, Finset.sum_filter]
  refine ⟨?_, Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_right
    (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
    (sub_le_self 1 (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg))⟩
  have hZ (ω : Ω) : ((S.filter (fun i ↦ P i ω)).card : ℝ) - ∑ i ∈ S, p i =
      ∑ i ∈ S, (ind i ω - p i) := by
    rw [Finset.sum_sub_distrib, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one,
      Finset.sum_filter]
  have hexpand : (∑ ω : Ω, (μ ω).toReal * (((S.filter (fun i ↦ P i ω)).card : ℝ) -
        ∑ i ∈ S, p i) ^ 2) =
      ∑ i ∈ S, ∑ j ∈ S, ∑ ω : Ω, (μ ω).toReal * ((ind i ω - p i) * (ind j ω - p j)) := by
    calc _ = ∑ ω : Ω, ∑ i ∈ S, ∑ j ∈ S, (μ ω).toReal * ((ind i ω - p i) * (ind j ω - p j)) :=
          Finset.sum_congr rfl fun ω _ ↦ by
            rw [hZ ω, sq, Finset.sum_mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
      _ = _ := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hexpand, show (∑ i ∈ S, p i * (1 - p i)) =
      ∑ i ∈ S, ∑ j ∈ S, if i = j then p i * (1 - p i) else 0 by
    refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.sum_ite_eq]; simp [hi]]
  refine Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ ?_
  have hcov : (∑ ω : Ω, (μ ω).toReal * ((ind i ω - p i) * (ind j ω - p j))) =
      (∑ ω with P i ω ∧ P j ω, (μ ω).toReal) - p i * p j := by
    have hprod (ω : Ω) : (μ ω).toReal * ((ind i ω - p i) * (ind j ω - p j)) =
        (if P i ω ∧ P j ω then (μ ω).toReal else 0) - p j * ((μ ω).toReal * ind i ω) -
          p i * ((μ ω).toReal * ind j ω) + (μ ω).toReal * (p i * p j) := by
      dsimp only [ind]; split_ifs <;> simp_all <;> ring
    simp_rw [hprod, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, PMF.sum_toReal_eq_one, hp_eq, ← Finset.sum_filter]; ring
  rw [hcov]; by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, and_self]; change p i - p i * p i ≤ _; linarith
  · simp only [hij, ↓reduceIte]; linarith [h_neg i hi j hj hij]

/-- **Chebyshev two-sided deviation bound for pairwise negatively correlated indicators**: if
`P[P i ∧ P j] ≤ P[P i] * P[P j]` for distinct `i, j ∈ S` and `0 < ε`, then
`P[|#{i ∈ S | P i ω} - ∑ i ∈ S, P[P i]| ≥ ε] ≤ (∑ i ∈ S, P[P i]) / ε ^ 2`. -/
theorem prob_abs_sum_indicator_sub_ge_le_of_pairwise_neg_corr {Ω ι : Type*} [Fintype Ω]
    (μ : PMF Ω) (S : Finset ι) (P : ι → Ω → Prop) [∀ i, DecidablePred (P i)] {ε : ℝ}
    (h_neg : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      (∑ ω with P i ω ∧ P j ω, (μ ω).toReal) ≤
        (∑ ω with P i ω, (μ ω).toReal) * (∑ ω with P j ω, (μ ω).toReal))
    (hε : 0 < ε) :
    (∑ ω with ε ≤ |((S.filter (fun i ↦ P i ω)).card : ℝ) -
        ∑ i ∈ S, ∑ ω' with P i ω', (μ ω').toReal|, (μ ω).toReal) ≤
      (∑ i ∈ S, ∑ ω with P i ω, (μ ω).toReal) / ε ^ 2 := by
  have hvar_pair := variance_sum_indicator_le_of_pairwise_neg_corr μ S P h_neg
  have hvar := hvar_pair.1.trans hvar_pair.2
  rw [le_div_iff₀ (pow_pos hε 2), Finset.sum_mul, Finset.sum_filter]
  refine (Finset.sum_le_sum fun ω _ ↦ ?_).trans hvar
  split_ifs with hω
  · exact mul_le_mul_of_nonneg_left (by simpa [sq_abs] using pow_le_pow_left₀ hε.le hω 2)
      ENNReal.toReal_nonneg
  · exact mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

/-- **Half-expectation lower-tail concentration for pairwise negatively correlated indicators**: if
`P[P i ∧ P j] ≤ P[P i] * P[P j]` for distinct `i, j ∈ S` and `0 < ∑ i ∈ S, P[P i]`, then
`1 - 4 / (∑ i ∈ S, P[P i]) ≤ P[#{i ∈ S | P i ω} ≥ (∑ i ∈ S, P[P i]) / 2]`. -/
theorem prob_sum_indicator_ge_half_of_pairwise_neg_corr {Ω ι : Type*} [Fintype Ω]
    (μ : PMF Ω) (S : Finset ι) (P : ι → Ω → Prop) [∀ i, DecidablePred (P i)]
    (h_neg : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      (∑ ω with P i ω ∧ P j ω, (μ ω).toReal) ≤
        (∑ ω with P i ω, (μ ω).toReal) * (∑ ω with P j ω, (μ ω).toReal))
    (h_pos : 0 < ∑ i ∈ S, ∑ ω with P i ω, (μ ω).toReal) :
    1 - 4 / (∑ i ∈ S, ∑ ω with P i ω, (μ ω).toReal) ≤
      ∑ ω with (∑ i ∈ S, ∑ ω' with P i ω', (μ ω').toReal) / 2 ≤
        ((S.filter (fun i ↦ P i ω)).card : ℝ), (μ ω).toReal := by
  set m : ℝ := ∑ i ∈ S, ∑ ω with P i ω, (μ ω).toReal
  have hcheb := prob_abs_sum_indicator_sub_ge_le_of_pairwise_neg_corr μ S P h_neg (half_pos h_pos)
  rw [show m / (m / 2) ^ 2 = 4 / m by field_simp [h_pos.ne']; ring] at hcheb
  have hcomp : 1 ≤ (∑ ω with m / 2 ≤ ((S.filter (fun i ↦ P i ω)).card : ℝ), (μ ω).toReal) +
      ∑ ω with m / 2 ≤ |((S.filter (fun i ↦ P i ω)).card : ℝ) - m|, (μ ω).toReal := by
    rw [← PMF.sum_toReal_eq_one μ, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ω _ ↦ ?_
    by_cases hge : m / 2 ≤ ((S.filter (fun i ↦ P i ω)).card : ℝ)
    · simp only [hge, ↓reduceIte]; split_ifs <;> linarith [ENNReal.toReal_nonneg (a := μ ω)]
    · have habs : m / 2 ≤ |((S.filter (fun i ↦ P i ω)).card : ℝ) - m| :=
        le_abs.mpr (Or.inr (by linarith))
      simp only [hge, habs, ↓reduceIte, zero_add, le_rfl]
  linarith

/-- Mutually exclusive events (`∀ ω, ¬ (P₁ ω ∧ P₂ ω)`) under `μ : PMF Ω` are negatively
correlated: `P[P₁ ∧ P₂] ≤ P[P₁] * P[P₂]`. -/
theorem prob_inter_le_mul_of_disjoint {Ω : Type*} [Fintype Ω] (μ : PMF Ω)
    {P₁ P₂ : Ω → Prop} [DecidablePred P₁] [DecidablePred P₂] (hdisj : ∀ ω, ¬ (P₁ ω ∧ P₂ ω)) :
    (∑ ω with P₁ ω ∧ P₂ ω, (μ ω).toReal) ≤
      (∑ ω with P₁ ω, (μ ω).toReal) * (∑ ω with P₂ ω, (μ ω).toReal) := by
  rw [Finset.sum_filter, Finset.sum_eq_zero fun ω _ ↦ by simp [hdisj ω]]
  exact mul_nonneg (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
    (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)

/-- **Negative correlation of distinct-symbol multiplicity thresholds under independent draws**:
let `q : Fin N → α → ℝ` be coordinatewise probability laws (`0 ≤ q t z`, `∑ z, q t z = 1`) on a
finite alphabet `α`. Under the product weights `∏ t, q t (ω t)` on `Fin N → α`, for any distinct
symbols `x ≠ y` in `α` and any multiplicity thresholds `a, b : ℕ`, the exceedance events
`{ω | a ≤ #{t | ω t = x}}` and `{ω | b ≤ #{t | ω t = y}}` are negatively correlated. -/
theorem prob_count_ge_inter_le_mul {α : Type*} [Fintype α] [DecidableEq α] (N : ℕ)
    (q : Fin N → α → ℝ) (hq_nn : ∀ t z, 0 ≤ q t z) (hq_sum : ∀ t, ∑ z, q t z = 1)
    {x y : α} (hxy : x ≠ y) (a b : ℕ) :
    (∑ ω : Fin N → α with
        a ≤ (Finset.univ.filter (fun t ↦ ω t = x)).card ∧
        b ≤ (Finset.univ.filter (fun t ↦ ω t = y)).card, ∏ t, q t (ω t)) ≤
      (∑ ω : Fin N → α with a ≤ (Finset.univ.filter (fun t ↦ ω t = x)).card, ∏ t, q t (ω t)) *
        (∑ ω : Fin N → α with b ≤ (Finset.univ.filter (fun t ↦ ω t = y)).card, ∏ t, q t (ω t)) := by
  induction N generalizing a b with
  | zero =>
    simp only [show ∀ (ω : Fin 0 → α) (z : α),
      (Finset.univ.filter (fun t ↦ ω t = z)).card = 0 by simp, Finset.sum_filter]
    by_cases ha : a ≤ 0 <;> by_cases hb : b ≤ 0 <;> simp [ha, hb]
  | succ n ih =>
    let cnt {m : ℕ} (w : α) (ω : Fin m → α) : ℕ := (Finset.univ.filter (fun t ↦ ω t = w)).card
    let px (c : ℕ) : ℝ := ∑ ω : Fin n → α with c ≤ cnt x ω, ∏ t, q t.succ (ω t)
    let py (d : ℕ) : ℝ := ∑ ω : Fin n → α with d ≤ cnt y ω, ∏ t, q t.succ (ω t)
    have hsplit (P : (Fin (n + 1) → α) → Prop) [DecidablePred P] :
        (∑ ω : Fin (n + 1) → α with P ω, ∏ t, q t (ω t)) =
          ∑ z : α, q 0 z * ∑ ω' : Fin n → α with P (Fin.cons z ω'), ∏ t, q t.succ (ω' t) := by
      simp_rw [Finset.sum_filter, ← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ α)).sum_comp,
        Fintype.sum_prod_type, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero,
        Fin.cons_succ]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    have hge_iff (z w : α) (c : ℕ) (ω' : Fin n → α) :
        (c ≤ cnt w (@Fin.cons n (fun _ ↦ α) z ω')) ↔
          (c - (if z = w then 1 else 0) ≤ cnt w ω') := by
      rw [show cnt w (@Fin.cons n (fun _ ↦ α) z ω') = (if z = w then 1 else 0) + cnt w ω' by
        dsimp only [cnt]; rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_succ,
          Finset.card_eq_sum_ones, Finset.sum_filter, Fin.cons_zero]; simp only [Fin.cons_succ]]
      split_ifs <;> omega
    change (∑ ω : Fin (n + 1) → α with a ≤ cnt x ω ∧ b ≤ cnt y ω, ∏ t, q t (ω t)) ≤
      (∑ ω : Fin (n + 1) → α with a ≤ cnt x ω, ∏ t, q t (ω t)) *
        (∑ ω : Fin (n + 1) → α with b ≤ cnt y ω, ∏ t, q t (ω t))
    rw [show (∑ ω : Fin (n + 1) → α with a ≤ cnt x ω, ∏ t, q t (ω t)) =
          ∑ z : α, q 0 z * px (a - if z = x then 1 else 0) by
        rw [hsplit]; exact Finset.sum_congr rfl fun _ _ ↦ by simp only [px, hge_iff],
      show (∑ ω : Fin (n + 1) → α with b ≤ cnt y ω, ∏ t, q t (ω t)) =
          ∑ z : α, q 0 z * py (b - if z = y then 1 else 0) by
        rw [hsplit]; exact Finset.sum_congr rfl fun _ _ ↦ by simp only [py, hge_iff]]
    refine (by
      rw [hsplit]; refine Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left ?_ (hq_nn 0 z)
      simpa only [px, py, hge_iff] using
        ih (fun t w ↦ q t.succ w) (fun t w ↦ hq_nn t.succ w) (fun t ↦ hq_sum t.succ)
          (a - if z = x then 1 else 0) (b - if z = y then 1 else 0) :
      _ ≤ ∑ z : α, q 0 z *
        (px (a - if z = x then 1 else 0) * py (b - if z = y then 1 else 0))).trans ?_
    have hpx : 0 ≤ px (a - 1) - px a := sub_nonneg.mpr (Finset.sum_le_sum_of_subset_of_nonneg
      (fun ω hω ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢; omega)
      fun ω _ _ ↦ Finset.prod_nonneg fun t _ ↦ hq_nn t.succ (ω t))
    have hpy : 0 ≤ py (b - 1) - py b := sub_nonneg.mpr (Finset.sum_le_sum_of_subset_of_nonneg
      (fun ω hω ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢; omega)
      fun ω _ _ ↦ Finset.prod_nonneg fun t _ ↦ hq_nn t.succ (ω t))
    have hpart (h : α → ℝ) : (∑ z : α, q 0 z * h z) =
        q 0 x * h x + (∑ z with z ≠ x ∧ z ≠ y, q 0 z * h z) + q 0 y * h y := by
      conv_lhs => rw [show (Finset.univ : Finset α) =
          insert x (insert y (Finset.univ.filter (fun z ↦ z ≠ x ∧ z ≠ y))) by
        ext z; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
        exact if hzx : z = x then Or.inl hzx else
          if hzy : z = y then Or.inr (Or.inl hzy) else Or.inr (Or.inr ⟨hzx, hzy⟩)]
      rw [Finset.sum_insert (by simp [hxy]), Finset.sum_insert (by simp), add_assoc]; ring
    have hcoll (c : ℝ) (h : α → ℝ) (hh : ∀ z, z ≠ x → z ≠ y → h z = c) :
        (∑ z with z ≠ x ∧ z ≠ y, q 0 z * h z) = (∑ z with z ≠ x ∧ z ≠ y, q 0 z) * c := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun z hz ↦ by
        rw [hh z (Finset.mem_filter.mp hz).2.1 (Finset.mem_filter.mp hz).2.2]
    set w₀ : ℝ := ∑ z with z ≠ x ∧ z ≠ y, q 0 z
    have hw1 : q 0 x + w₀ + q 0 y = 1 := by
      simpa [w₀, mul_one] using (hpart fun _ ↦ 1).symm.trans (by simpa using hq_sum 0)
    rw [show (∑ z : α, q 0 z *
          (px (a - if z = x then 1 else 0) * py (b - if z = y then 1 else 0))) =
        q 0 x * (px (a - 1) * py b) + w₀ * (px a * py b) + q 0 y * (px a * py (b - 1)) by
        rw [hpart, hcoll (px a * py b) _ fun z hzx hzy ↦ by simp [hzx, hzy]]
        simp [w₀, hxy, hxy.symm],
      show (∑ z : α, q 0 z * px (a - if z = x then 1 else 0)) =
          q 0 x * px (a - 1) + (w₀ + q 0 y) * px a by
        rw [hpart, hcoll (px a) _ fun z hzx _ ↦ by simp [hzx]]; simp [w₀, hxy.symm]; ring,
      show (∑ z : α, q 0 z * py (b - if z = y then 1 else 0)) =
          (q 0 x + w₀) * py b + q 0 y * py (b - 1) by
        rw [hpart, hcoll (py b) _ fun z _ hzy ↦ by simp [hzy]]; simp [w₀, hxy]; ring]
    have hprod_nn : 0 ≤ q 0 x * q 0 y * (px (a - 1) - px a) * (py (b - 1) - py b) :=
      mul_nonneg (mul_nonneg (mul_nonneg (hq_nn 0 x) (hq_nn 0 y)) hpx) hpy
    have hid : ((q 0 x * px (a - 1) + (w₀ + q 0 y) * px a) *
          ((q 0 x + w₀) * py b + q 0 y * py (b - 1))) -
        (q 0 x + w₀ + q 0 y) * (q 0 x * (px (a - 1) * py b) + w₀ * (px a * py b) +
          q 0 y * (px a * py (b - 1))) =
        q 0 x * q 0 y * (px (a - 1) - px a) * (py (b - 1) - py b) := by ring
    rw [hw1, one_mul] at hid; linarith

end AntiCorrelatedIndicators

/-! ### 5. Concrete nontrivial active and sharpness witnesses -/

section Witnesses

private lemma sum_fin_two_bool {M : Type*} [AddCommMonoid M] (f : (Fin 2 → Bool) → M) :
    (∑ ω : Fin 2 → Bool, f ω) =
      f ![false, false] + (f ![false, true] + (f ![true, false] + f ![true, true])) := by
  rw [show (Finset.univ : Finset (Fin 2 → Bool)) =
      {![false, false], ![false, true], ![true, false], ![true, true]} by
    ext ω; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases Bool.dichotomy (ω 0) with h0 | h0 <;> rcases Bool.dichotomy (ω 1) with h1 | h1
    · exact Or.inl (by ext k; fin_cases k <;> simp [h0, h1])
    · exact Or.inr (Or.inl (by ext k; fin_cases k <;> simp [h0, h1]))
    · exact Or.inr (Or.inr (Or.inl (by ext k; fin_cases k <;> simp [h0, h1])))
    · exact Or.inr (Or.inr (Or.inr (by ext k; fin_cases k <;> simp [h0, h1])))]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]

private noncomputable def pmfFinTwoBool (w : (Fin 2 → Bool) → ℝ)
    (hw_nn : ∀ ω, 0 ≤ w ω) (hw_sum : ∑ ω, w ω = 1) : PMF (Fin 2 → Bool) :=
  PMF.ofFintype (fun ω ↦ ENNReal.ofReal (w ω)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun ω _ ↦ hw_nn ω, hw_sum, ENNReal.ofReal_one])

private lemma toReal_pmfFinTwoBool (w : (Fin 2 → Bool) → ℝ)
    (hw_nn : ∀ ω, 0 ≤ w ω) (hw_sum : ∑ ω, w ω = 1) (ω : Fin 2 → Bool) :
    (pmfFinTwoBool w hw_nn hw_sum ω).toReal = w ω := by
  simp [pmfFinTwoBool, ENNReal.toReal_ofReal (hw_nn ω)]

private noncomputable def unifFinTwoBool : PMF (Fin 2 → Bool) :=
  pmfFinTwoBool (fun _ ↦ 1 / 4) (fun _ ↦ by norm_num) (by rw [sum_fin_two_bool]; norm_num)

private lemma toReal_unifFinTwoBool (ω : Fin 2 → Bool) : (unifFinTwoBool ω).toReal = 1 / 4 :=
  toReal_pmfFinTwoBool _ _ _ ω

/-- Active witness on `Fin 2 → Bool` satisfying all hypotheses of `exp_mul_le_of_adapted_condExp`
with `N = 2`, non-constant terminal count taking values `0` and `2`, `0 < t`, `0 < γ`,
`Real.exp t * γ ≤ 1 / 10`, and `1 < E[exp (t * Y)] ≤ 1 + 2 * Real.exp t * γ`. -/
theorem exists_adapted_condExp_witness_fin_two_bool :
    Nontrivial (Fin 2 → Bool) ∧
    ∃ (μ : PMF (Fin 2 → Bool)) (proj : (i : ℕ) → (Fin 2 → Bool) → (Fin 2 → Bool))
      (C : ℕ → (Fin 2 → Bool) → ℕ) (γ t : ℝ),
      0 < t ∧ 0 < γ ∧ Real.exp t * γ ≤ 1 / 10 ∧ (∃ ω, C 2 ω = 0) ∧ (∃ ω, C 2 ω = 2) ∧
      (∀ i < 2, ∀ ω₁ ω₂, proj (i + 1) ω₁ = proj (i + 1) ω₂ → proj i ω₁ = proj i ω₂) ∧
      (∀ ω, C 0 ω = 0) ∧
      (∀ i < 2, ∀ ω, C i ω ≤ C (i + 1) ω ∧ C (i + 1) ω ≤ C i ω + 1) ∧
      (∀ i ≤ 2, ∀ ω₁ ω₂, proj i ω₁ = proj i ω₂ → C i ω₁ = C i ω₂) ∧
      (∀ i ≤ 2, ∀ ω₀, (∑ ω with proj i ω = proj i ω₀, (μ ω).toReal * ((C 2 ω - C i ω : ℕ) : ℝ)) ≤
        γ * ∑ ω with proj i ω = proj i ω₀, (μ ω).toReal) ∧
      1 < ∑ ω, (μ ω).toReal * Real.exp (t * (C 2 ω : ℝ)) ∧
      ∑ ω, (μ ω).toReal * Real.exp (t * (C 2 ω : ℝ)) ≤ 1 + 2 * Real.exp t * γ := by
  refine ⟨⟨fun _ ↦ false, fun _ ↦ true, fun h ↦ Bool.false_ne_true (congr_fun h 0)⟩, ?_⟩
  let wR : (Fin 2 → Bool) → ℝ := fun ω ↦
    (if ω 0 then (1 / 25 : ℝ) else 24 / 25) * (if ω 1 then (1 / 25 : ℝ) else 24 / 25)
  have hwR_nn (ω : Fin 2 → Bool) : 0 ≤ wR ω := by dsimp [wR]; split_ifs <;> norm_num
  have hwR_sum : ∑ ω, wR ω = 1 := by
    simp only [sum_fin_two_bool, wR, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  let μ : PMF (Fin 2 → Bool) := pmfFinTwoBool wR hwR_nn hwR_sum
  have hμ (ω : Fin 2 → Bool) : (μ ω).toReal = wR ω := toReal_pmfFinTwoBool wR hwR_nn hwR_sum ω
  let proj : ℕ → (Fin 2 → Bool) → (Fin 2 → Bool)
    | 0, _ => fun _ ↦ false | 1, ω => fun k ↦ if k = 0 then ω 0 else false | _ + 2, ω => ω
  let C : ℕ → (Fin 2 → Bool) → ℕ
    | 0, _ => 0 | 1, ω => if ω 0 then 1 else 0
    | _ + 2, ω => (if ω 0 then 1 else 0) + (if ω 1 then 1 else 0)
  let γ : ℝ := 2 / 25; let t : ℝ := Real.log (5 / 4)
  have ht_pos : 0 < t := Real.log_pos (by norm_num)
  have hexp_t : Real.exp t = 5 / 4 := Real.exp_log (by norm_num)
  have hproj : ∀ i < 2, ∀ ω₁ ω₂, proj (i + 1) ω₁ = proj (i + 1) ω₂ → proj i ω₁ = proj i ω₂ := by
    intro i hi _ _ heq; interval_cases i
    · rfl
    · ext k; fin_cases k
      · simpa [proj] using congr_fun heq 0
      · rfl
  have hC_step : ∀ i < 2, ∀ ω, C i ω ≤ C (i + 1) ω ∧ C (i + 1) ω ≤ C i ω + 1 := by
    intro i hi ω; interval_cases i <;> dsimp [C] <;> split_ifs <;> omega
  have hC_adapt : ∀ i ≤ 2, ∀ ω₁ ω₂, proj i ω₁ = proj i ω₂ → C i ω₁ = C i ω₂ := by
    intro i hi _ _ heq; interval_cases i
    · rfl
    · simp [C, show _ = _ by simpa [proj] using congr_fun heq 0]
    · dsimp [proj] at heq; subst heq; rfl
  have h_cond : ∀ i ≤ 2, ∀ ω₀,
      (∑ ω with proj i ω = proj i ω₀, (μ ω).toReal * ((C 2 ω - C i ω : ℕ) : ℝ)) ≤
        γ * ∑ ω with proj i ω = proj i ω₀, (μ ω).toReal := by
    intro i hi ω₀
    have hproj1_iff (ω : Fin 2 → Bool) : proj 1 ω = proj 1 ω₀ ↔ ω 0 = ω₀ 0 :=
      ⟨fun h ↦ by simpa [proj] using congr_fun h 0,
        fun h ↦ by ext k; fin_cases k <;> simp [proj, h]⟩
    interval_cases i
    · simp only [proj, Finset.filter_true, sum_fin_two_bool, hμ, wR, C,
        Matrix.cons_val_zero, Matrix.cons_val_one, γ]; norm_num
    · simp only [hproj1_iff]; rcases Bool.dichotomy (ω₀ 0) with h0 | h0 <;>
      · simp only [h0, Finset.sum_filter, sum_fin_two_bool, hμ, wR, C,
          Matrix.cons_val_zero, Matrix.cons_val_one, γ]; norm_num
    · simp only [proj, C, tsub_self, CharP.cast_eq_zero, mul_zero, Finset.sum_const_zero]
      exact mul_nonneg (by norm_num [γ]) (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
  refine ⟨μ, proj, C, γ, t, ht_pos, by norm_num, by rw [hexp_t]; norm_num [γ],
    ⟨![false, false], rfl⟩, ⟨![true, true], rfl⟩, hproj, fun _ ↦ rfl, hC_step, hC_adapt, h_cond,
    ?_, exp_mul_le_of_adapted_condExp μ 2 proj C (C 2) hproj (fun _ ↦ rfl) hC_step hC_adapt
      (fun _ ↦ rfl) h_cond (by rw [hexp_t]; norm_num [γ])⟩
  exact (PMF.sum_toReal_eq_one μ).symm.trans_lt (Finset.sum_lt_sum
    (fun ω _ ↦ le_mul_of_one_le_right ENNReal.toReal_nonneg
      (Real.one_le_exp (mul_nonneg ht_pos.le (Nat.cast_nonneg _))))
    ⟨![true, true], Finset.mem_univ _, lt_mul_of_one_lt_right (by simp [hμ, wR])
      (Real.one_lt_exp_iff.mpr (by simp [C, ht_pos]))⟩)

/-- Sharpness counterexample on `Fin 2 → Bool`: weakening `Y = C N` to `Y ≤ C N` in
`prob_ge_succ_le_of_adapted_condExp` and `exp_mul_le_of_adapted_condExp` allows
`P[Y ≥ 2] > γ * P[Y ≥ 1]`, `P[Y ≥ 2] > γ ^ 2`, and `E[exp (t * Y)] > 1 + 2 * Real.exp t * γ` even
with `0 < t` and `Real.exp t * γ ≤ 1 / 10`. -/
theorem exists_prob_ge_succ_gt_of_adapted_condExp_le :
    ∃ (μ : PMF (Fin 2 → Bool)) (proj : (i : ℕ) → (Fin 2 → Bool) → (Fin 2 → Bool))
      (C : ℕ → (Fin 2 → Bool) → ℕ) (Y : (Fin 2 → Bool) → ℕ) (γ t : ℝ),
      0 < γ ∧ 0 < t ∧ Real.exp t * γ ≤ 1 / 10 ∧
      (∀ i < 2, ∀ ω₁ ω₂, proj (i + 1) ω₁ = proj (i + 1) ω₂ → proj i ω₁ = proj i ω₂) ∧
      (∀ ω, C 0 ω = 0) ∧
      (∀ i < 2, ∀ ω, C i ω ≤ C (i + 1) ω ∧ C (i + 1) ω ≤ C i ω + 1) ∧
      (∀ i ≤ 2, ∀ ω₁ ω₂, proj i ω₁ = proj i ω₂ → C i ω₁ = C i ω₂) ∧
      (∀ ω, Y ω ≤ C 2 ω) ∧
      (∀ i ≤ 2, ∀ ω₀, (∑ ω with proj i ω = proj i ω₀, (μ ω).toReal * ((Y ω - C i ω : ℕ) : ℝ)) ≤
        γ * ∑ ω with proj i ω = proj i ω₀, (μ ω).toReal) ∧
      γ * (∑ ω with Y ω ≥ 1, (μ ω).toReal) < ∑ ω with Y ω ≥ 2, (μ ω).toReal ∧
      γ ^ 2 < ∑ ω with Y ω ≥ 2, (μ ω).toReal ∧
      1 + 2 * Real.exp t * γ < ∑ ω, (μ ω).toReal * Real.exp (t * (Y ω : ℝ)) := by
  let wR : (Fin 2 → Bool) → ℝ := fun ω ↦ if ω 0 && ω 1 then 1 / 100 else 33 / 100
  have hwR_nn (ω : Fin 2 → Bool) : 0 ≤ wR ω := by dsimp [wR]; split_ifs <;> norm_num
  have hwR_sum : ∑ ω, wR ω = 1 := by
    simp only [sum_fin_two_bool, wR, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  let μ : PMF (Fin 2 → Bool) := pmfFinTwoBool wR hwR_nn hwR_sum
  have hμ (ω : Fin 2 → Bool) : (μ ω).toReal = wR ω := toReal_pmfFinTwoBool wR hwR_nn hwR_sum ω
  let proj : ℕ → (Fin 2 → Bool) → (Fin 2 → Bool)
    | 0, _ => fun _ ↦ false | 1, _ => fun _ ↦ false | _ + 2, ω => ω
  let C : ℕ → (Fin 2 → Bool) → ℕ
    | 0, _ => 0 | 1, _ => 1 | _ + 2, ω => if ω 0 && ω 1 then 2 else 1
  let Y : (Fin 2 → Bool) → ℕ := fun ω ↦ if ω 0 && ω 1 then 2 else 0
  let t : ℝ := Real.log 5
  have hexp_t : Real.exp t = 5 := Real.exp_log (by norm_num)
  have hexp_two : Real.exp (t * (2 : ℝ)) = 25 := by
    rw [show t * (2 : ℝ) = ((2 : ℕ) : ℝ) * t by ring, Real.exp_nat_mul, hexp_t]; norm_num
  refine ⟨μ, proj, C, Y, 1 / 50, t, by norm_num, Real.log_pos (by norm_num),
    by rw [hexp_t]; norm_num, fun i hi _ _ _ ↦ by interval_cases i <;> rfl, fun _ ↦ rfl,
    fun i hi ω ↦ by interval_cases i <;> dsimp [C] <;> (try split_ifs) <;> omega,
    fun i hi _ _ heq ↦ by
      interval_cases i <;> first | rfl | (dsimp [proj] at heq; subst heq; rfl),
    fun ω ↦ by dsimp [Y, C]; split_ifs <;> omega, ?_, ?_, ?_, ?_⟩
  · intro i hi ω₀; interval_cases i
    · simp only [proj, Finset.filter_true, sum_fin_two_bool, hμ, wR, Y, C,
        Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
    · simp only [proj, Finset.filter_true, sum_fin_two_bool, hμ, wR, Y, C,
        Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
    · simp only [proj, Finset.sum_filter, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        hμ, wR, Y, C]; split_ifs <;> norm_num
  · simp only [Finset.sum_filter, sum_fin_two_bool, hμ, wR, Y,
      Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  · simp only [Finset.sum_filter, sum_fin_two_bool, hμ, wR, Y,
      Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  · simp only [sum_fin_two_bool, hμ, wR, Y, Matrix.cons_val_zero, Matrix.cons_val_one,
      Bool.false_and, Bool.true_and, ↓reduceIte, Nat.cast_ofNat, hexp_two, hexp_t]; norm_num

/-- Concrete strict-separation witnesses on `Fin 2 → Bool` and `Finset (Fin 3)` demonstrating
strict inequality in both `expected_card_inter_independent_le` (`1 / 2 < 5 / 4`) and
`expected_card_inter_le_cond` (`3 / 2 < 2`). -/
theorem exists_strict_expected_card_inter_witnesses :
    Nontrivial (Fin 2 → Bool) ∧ Nontrivial (Finset (Fin 3)) ∧
    ∃ (μ : PMF (Fin 2 → Bool)) (A B D : (Fin 2 → Bool) → Finset (Fin 3))
      (F : (Fin 2 → Bool) → Bool),
      0 < ∑ ω₁, ∑ ω₂, (μ ω₁).toReal * (μ ω₂).toReal * ((A ω₁ ∩ B ω₂).card : ℝ) ∧
      (∑ ω₁, ∑ ω₂, (μ ω₁).toReal * (μ ω₂).toReal * ((A ω₁ ∩ B ω₂).card : ℝ)) <
        (∑ ω₁, ∑ ω₁', (μ ω₁).toReal * (μ ω₁').toReal * ((A ω₁ ∩ A ω₁').card : ℝ) +
          ∑ ω₂, ∑ ω₂', (μ ω₂).toReal * (μ ω₂').toReal * ((B ω₂ ∩ B ω₂').card : ℝ)) / 2 ∧
      0 < ∑ ω₁, ∑ ω₂, (μ ω₁).toReal * (μ ω₂).toReal * ((D ω₁ ∩ D ω₂).card : ℝ) ∧
      (∑ ω₁, ∑ ω₂, (μ ω₁).toReal * (μ ω₂).toReal * ((D ω₁ ∩ D ω₂).card : ℝ)) <
        ∑ ω₁, ∑ ω₂ with F ω₁ = F ω₂,
          (μ ω₁).toReal * (μ ω₂).toReal * (∑ ω with F ω = F ω₁, (μ ω).toReal)⁻¹ *
            ((D ω₁ ∩ D ω₂).card : ℝ) := by
  refine ⟨⟨fun _ ↦ false, fun _ ↦ true, fun h ↦ Bool.false_ne_true (congr_fun h 0)⟩,
    ⟨∅, {0}, Finset.Nonempty.ne_empty (Finset.singleton_nonempty 0) |>.symm⟩,
    unifFinTwoBool, fun ω ↦ if ω 0 then {0, 1} else {1}, fun ω ↦ if ω 1 then {1, 2} else {2},
    fun ω ↦ if ω 0 then {0, 1} else {1, 2}, fun ω ↦ ω 0, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [Finset.sum_filter, sum_fin_two_bool, toReal_unifFinTwoBool, Matrix.cons_val_zero,
      Matrix.cons_val_one]; norm_num

/-- Concrete `[Nontrivial]` witness on `Fin 2 → Bool` demonstrating strict negative correlation
(`1 / 2 < 9 / 16`) for distinct-symbol multiplicity thresholds `{#{t | ω t = b} ≥ 1}` and strict
variance reduction (`1 / 4 < 3 / 8 < 3 / 2`) in `variance_sum_indicator_le_of_pairwise_neg_corr`. -/
theorem exists_neg_corr_multiplicity_witness :
    Nontrivial (Fin 2 → Bool) ∧
    ∃ (μ : PMF (Fin 2 → Bool)),
      let P : Bool → (Fin 2 → Bool) → Prop := fun b ω ↦
        1 ≤ (Finset.univ.filter (fun t ↦ ω t = b)).card
      0 < (∑ ω with P false ω ∧ P true ω, (μ ω).toReal) ∧
      (∑ ω with P false ω ∧ P true ω, (μ ω).toReal) <
        (∑ ω with P false ω, (μ ω).toReal) * (∑ ω with P true ω, (μ ω).toReal) ∧
      (∑ ω : Fin 2 → Bool, (μ ω).toReal *
          (((Finset.univ.filter (fun b : Bool ↦ P b ω)).card : ℝ) -
            ∑ b : Bool, ∑ ω' with P b ω', (μ ω').toReal) ^ 2) <
        ∑ b : Bool, (∑ ω with P b ω, (μ ω).toReal) * (1 - ∑ ω with P b ω, (μ ω).toReal) := by
  refine ⟨⟨fun _ ↦ false, fun _ ↦ true, fun h ↦ Bool.false_ne_true (congr_fun h 0)⟩,
    unifFinTwoBool, ?_⟩
  dsimp only
  have hcard (ω : Fin 2 → Bool) (b : Bool) :
      (Finset.univ.filter (fun t : Fin 2 ↦ ω t = b)).card =
        (if ω 0 = b then 1 else 0) + (if ω 1 = b then 1 else 0) := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_two]
  have hcnt_bool (ω : Fin 2 → Bool) :
      ((Finset.univ.filter (fun b : Bool ↦
          1 ≤ (Finset.univ.filter (fun t : Fin 2 ↦ ω t = b)).card)).card : ℝ) =
        (if 1 ≤ (if ω 0 = true then 1 else 0) + (if ω 1 = true then 1 else 0) then 1 else 0) +
        (if 1 ≤ (if ω 0 = false then 1 else 0) + (if ω 1 = false then 1 else 0) then 1 else 0) := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_bool]
    simp only [hcard]; push_cast; rfl
  refine ⟨?_, ?_, ?_⟩ <;> (try simp_rw [hcnt_bool]) <;>
  · simp only [Fintype.sum_bool, Finset.sum_filter, hcard, sum_fin_two_bool,
      toReal_unifFinTwoBool, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

end Witnesses

end ProbabilityTheory
