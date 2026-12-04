/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.AugmentedLagrangian.TwoLevelAdmm.InnerComplexity
public import PaperLib.Optimization.AugmentedLagrangian.TwoLevelAdmm.DualBounds
import PaperLib.Optimization.AugmentedLagrangian.SlackFormulation

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Outer Complexity of Two-Level Bi-Level ADMM

Universe-polymorphic Hilbert-space complexity theorems for the outer loop of two-level
Alternating Direction Method of Multipliers (ADMM) with slack variables, verified under
standard Lean axioms:

- `AugmentedLagrangian.biLevelAdmm_complexity_projected`: $O(1/\varepsilon^4)$ total inner
  ADMM steps under safeguarded outer dual multipliers $\|w_k\| \le W$.
- `AugmentedLagrangian.biLevelAdmm_complexity_bounded_duals`: $O(1/\varepsilon^3)$ total inner
  ADMM steps under bounded unprojected duals $\|w_k + \theta_k u_{\mathrm{out},k+1}\| \le W$.

## Main declarations

- `AugmentedLagrangian.biLevelAdmm_complexity_projected`,
  `AugmentedLagrangian.biLevelAdmm_complexity_bounded_duals`.

## Formalization notes

None.
-/

public section

noncomputable section

open scoped RealInnerProductSpace Topology

namespace AugmentedLagrangian

/-! ### Bi-Level ADMM Total Inner Complexity Theorems -/

section OuterComplexity

private lemma level_mono {H : Type*} [NormedAddCommGroup H] {u_out : ℕ → H}
    {level : ℕ → ℕ} {ω : ℝ}
    (hlevel : ∀ k, level (k + 1) =
      if ‖u_out (k + 1)‖ ≤ ω * ‖u_out k‖ then level k else level k + 1) :
    Monotone level := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rw [hlevel k]
  split_ifs <;> omega

private lemma level_succ_le {H : Type*} [NormedAddCommGroup H] {u_out : ℕ → H}
    {level : ℕ → ℕ} {ω : ℝ}
    (hlevel : ∀ k, level (k + 1) =
      if ‖u_out (k + 1)‖ ≤ ω * ‖u_out k‖ then level k else level k + 1)
    (k : ℕ) :
    level (k + 1) ≤ level k + 1 := by
  rw [hlevel k]
  split_ifs <;> omega

private lemma norm_u_out_plateau_le {H : Type*} [NormedAddCommGroup H] {u_out : ℕ → H}
    {level : ℕ → ℕ} {ω : ℝ} (hω_pos : 0 < ω)
    (hlevel : ∀ k, level (k + 1) =
      if ‖u_out (k + 1)‖ ≤ ω * ‖u_out k‖ then level k else level k + 1)
    {k₀ : ℕ} :
    ∀ p : ℕ, level (k₀ + p) = level k₀ → ‖u_out (k₀ + p)‖ ≤ ω ^ p * ‖u_out k₀‖
  | 0, _ => by simp
  | p + 1, hflat => by
    have hmono := level_mono hlevel
    have hprev_eq : level (k₀ + p) = level k₀ :=
      le_antisymm (hflat ▸ hmono (Nat.le_succ _)) (hmono (Nat.le_add_right _ _))
    have hprev := norm_u_out_plateau_le hω_pos hlevel p hprev_eq
    have hstep_eq : level (k₀ + p + 1) = level (k₀ + p) := by
      rw [← add_assoc] at hflat
      rw [hflat, hprev_eq]
    have hstep_le : ‖u_out (k₀ + p + 1)‖ ≤ ω * ‖u_out (k₀ + p)‖ := by
      have hspec := hlevel (k₀ + p)
      rw [hstep_eq] at hspec
      split_ifs at hspec with hle
      · exact hle
      · omega
    rw [← add_assoc, pow_succ']
    exact hstep_le.trans ((mul_le_mul_of_nonneg_left hprev hω_pos.le).trans_eq (by ring))

private lemma exists_pow_ge {γ : ℝ} (hγ : 1 < γ) (T : ℝ) : ∃ n : ℕ, T ≤ γ ^ n := by
  have hlt : 0 < γ - 1 := sub_pos.2 hγ
  obtain ⟨n, hn⟩ := exists_nat_gt ((T - 1) / (γ - 1))
  refine ⟨n, ?_⟩
  have hbernoulli : 1 + (n : ℝ) * (γ - 1) ≤ γ ^ n := by
    have h1 : (-2 : ℝ) ≤ γ - 1 := by linarith
    have h := one_add_mul_le_pow h1 n
    simpa [add_sub_cancel] using h
  have hmul : T - 1 < (n : ℝ) * (γ - 1) := (div_lt_iff₀ hlt).1 hn
  linarith

private lemma threeBlockAugLag_inner_nonincreasing
    {Ex Ey H : Type*}
    [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex]
    [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C : Ex → ℝ) (A : Ex →L[ℝ] H) (B : Ey →L[ℝ] H)
    {w : H} {θ ρ : ℝ} (hθ : 0 < θ) (hρ : ρ = 2 * θ)
    (x : ℕ → Ex) (y : ℕ → Ey) (u v : ℕ → H)
    (hinv0 : w + θ • u 0 + v 0 = 0)
    (hu_step : ∀ r, u (r + 1) = uUpdate A B w θ ρ (x (r + 1)) (y (r + 1)) (v r))
    (hv_step : ∀ r, v (r + 1) = vUpdate A B ρ (x (r + 1)) (y (r + 1)) (u (r + 1)) (v r))
    (hdesc_xy : ∀ r,
      threeBlockAugLag C A B w θ ρ (x r) (y r) (u r) (v r) -
        threeBlockAugLag C A B w θ ρ (x (r + 1)) (y (r + 1)) (u r) (v r) ≥
      (ρ / 4) * ‖B (y (r + 1)) - B (y r)‖ ^ 2) :
    ∀ r : ℕ,
      threeBlockAugLag C A B w θ ρ (x r) (y r) (u r) (v r) ≤
        threeBlockAugLag C A B w θ ρ (x 0) (y 0) (u 0) (v 0) := by
  have hρθ : ρ + θ ≠ 0 := by linarith
  have hρ_pos : 0 < ρ := by linarith
  have hinv_all : ∀ r, w + θ • u r + v r = 0 := by
    intro r
    induction r with
    | zero => exact hinv0
    | succ r _ =>
      rw [hv_step r, hu_step r]
      exact add_smul_uUpdate_add_vUpdate A B hρθ _ _ _
  intro r
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
    have h1 := hdesc_xy r
    have h2 := threeBlockAugLag_uv_descent_eq_of_eq_two_mul C A B hθ hρ
      (x (r + 1)) (y (r + 1)) (hinv_all r)
    rw [← hu_step r, ← hv_step r] at h2
    have h1_nn : 0 ≤ (ρ / 4) * ‖B (y (r + 1)) - B (y r)‖ ^ 2 := by positivity
    have h2_nn : 0 ≤ θ * ‖u (r + 1) - u r‖ ^ 2 := by positivity
    linarith

private lemma inner_step_budget_of_admm_linear
    {Ex Ey H : Type*}
    [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex] [CompleteSpace Ex]
    [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey] [CompleteSpace Ey]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (C : Ex → ℝ) (A : Ex →L[ℝ] H) (B : Ey →L[ℝ] H) (X : Set Ex) (Y : Set Ey)
    {w : H} {θ₀ θ W C_min L_upper ε : ℝ}
    (hθ₀ : 0 < θ₀) (hθ : θ₀ ≤ θ) (hw : ‖w‖ ≤ W) (hC_min : ∀ x ∈ X, C_min ≤ C x)
    (hε : 0 < ε)
    (x_in : ℕ → Ex) (y_in : ℕ → Ey) (u_in v_in : ℕ → H) (gC_in : ℕ → Ex)
    (r_stop : ℕ)
    (hinv0 : w + θ • u_in 0 + v_in 0 = 0)
    (hx_in0 : x_in 0 ∈ X)
    (hx_mem : ∀ r, x_in (r + 1) ∈ X) (hy_mem : ∀ r, y_in (r + 1) ∈ Y)
    (hgC : ∀ r, HasGradientAt C (gC_in (r + 1)) (x_in (r + 1)))
    (hopt_x : ∀ r,
      -(gC_in (r + 1) + ContinuousLinearMap.adjoint A
        (v_in r + (2 * θ) • (A (x_in (r + 1)) + B (y_in r) + u_in r))) ∈
        VariationalAnalysis.innerLimitingNormalCone X (x_in (r + 1)))
    (hopt_y : ∀ r,
      -(ContinuousLinearMap.adjoint B
        (v_in r + (2 * θ) • (A (x_in (r + 1)) + B (y_in (r + 1)) + u_in r))) ∈
        VariationalAnalysis.innerLimitingNormalCone Y (y_in (r + 1)))
    (hu_step : ∀ r,
      u_in (r + 1) = uUpdate A B w θ (2 * θ) (x_in (r + 1)) (y_in (r + 1)) (v_in r))
    (hv_step : ∀ r,
      v_in (r + 1) = vUpdate A B (2 * θ) (x_in (r + 1)) (y_in (r + 1)) (u_in (r + 1)) (v_in r))
    (hdesc_xy : ∀ r,
      threeBlockAugLag C A B w θ (2 * θ) (x_in r) (y_in r) (u_in r) (v_in r) -
        threeBlockAugLag C A B w θ (2 * θ) (x_in (r + 1)) (y_in (r + 1)) (u_in r) (v_in r) ≥
      ((2 * θ) / 4) * ‖B (y_in (r + 1)) - B (y_in r)‖ ^ 2)
    (hL0 : threeBlockAugLag C A B w θ (2 * θ) (x_in 0) (y_in 0) (u_in 0) (v_in 0) ≤ L_upper)
    (hstop_min : ∀ r < r_stop, ¬ IsThreeBlockAugLagEpsStationary C A B X Y w θ (ε / 2)
      (x_in (r + 1)) (y_in (r + 1)) (u_in (r + 1)) (v_in (r + 1))) :
    let C_in : ℝ := 1 / (2 * θ₀ ^ 2) + 8 * max (‖B‖ ^ 2) (2 * ‖A‖ ^ 2)
    let L_min : ℝ := C_min - W ^ 2 / (2 * θ₀)
    (r_stop + 1 : ℝ) ≤
      C_in * θ * max (L_upper - L_min) 0 / (ε / 2) ^ 2 + 2 ∧
    threeBlockAugLag C A B w θ (2 * θ)
      (x_in (r_stop + 1)) (y_in (r_stop + 1)) (u_in (r_stop + 1)) (v_in (r_stop + 1)) ≤
      L_upper := by
  intro C_in L_min
  have hθ_pos : 0 < θ := lt_of_lt_of_le hθ₀ hθ
  have hρθ : (2 * θ) + θ ≠ 0 := by linarith
  have hinv_all : ∀ r, w + θ • u_in r + v_in r = 0 := by
    intro r
    induction r with
    | zero => exact hinv0
    | succ r _ =>
      rw [hv_step r, hu_step r]
      exact add_smul_uUpdate_add_vUpdate A B hρθ _ _ _
  have hL_min_all : ∀ r,
      L_min ≤ threeBlockAugLag C A B w θ (2 * θ) (x_in r) (y_in r) (u_in r) (v_in r) := by
    intro r
    have hxr : x_in r ∈ X := by
      cases r with
      | zero => exact hx_in0
      | succ r => exact hx_mem r
    exact threeBlockAugLag_ge_sub_sq_div C A B hθ₀ hθ rfl (y_in r) (hinv_all r)
      (hC_min _ hxr) hw
  have hL_end : threeBlockAugLag C A B w θ (2 * θ)
      (x_in (r_stop + 1)) (y_in (r_stop + 1)) (u_in (r_stop + 1)) (v_in (r_stop + 1)) ≤
      L_upper :=
    (threeBlockAugLag_inner_nonincreasing C A B hθ_pos rfl x_in y_in u_in v_in hinv0 hu_step
      hv_step hdesc_xy (r_stop + 1)).trans hL0
  obtain ⟨r, hrR, hstat⟩ := exists_isThreeBlockAugLagEpsStationary_of_admm_linear C A B X Y
    hθ₀ hθ rfl x_in y_in u_in v_in gC_in hinv0 hx_mem hy_mem hgC hopt_x hopt_y hu_step hv_step
    hdesc_xy (half_pos hε) hL_min_all
  have hr_ge : r_stop ≤ r := by
    by_contra hlt
    exact hstop_min r (Nat.lt_of_not_ge hlt) hstat
  have hstop_lt : r_stop < Nat.ceil (C_in * θ *
      max (threeBlockAugLag C A B w θ (2 * θ) (x_in 0) (y_in 0) (u_in 0) (v_in 0) - L_min) 0 /
      (ε / 2) ^ 2) + 1 := lt_of_le_of_lt hr_ge hrR
  have hdiff_le : max (threeBlockAugLag C A B w θ (2 * θ)
      (x_in 0) (y_in 0) (u_in 0) (v_in 0) - L_min) 0 ≤ max (L_upper - L_min) 0 :=
    max_le_max_right 0 (sub_le_sub_right hL0 L_min)
  have hC_in_nn : 0 ≤ C_in := by dsimp only [C_in]; positivity
  have harg_le : C_in * θ * max (threeBlockAugLag C A B w θ (2 * θ)
      (x_in 0) (y_in 0) (u_in 0) (v_in 0) - L_min) 0 / (ε / 2) ^ 2 ≤
      C_in * θ * max (L_upper - L_min) 0 / (ε / 2) ^ 2 :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hdiff_le (mul_nonneg hC_in_nn hθ_pos.le)) (sq_nonneg _)
  have hceil_lt : (r_stop + 1 : ℕ) ≤
      Nat.ceil (C_in * θ * max (L_upper - L_min) 0 / (ε / 2) ^ 2) + 1 :=
    Nat.succ_le_of_lt (lt_of_lt_of_le hstop_lt (Nat.add_le_add_right (Nat.ceil_mono harg_le) 1))
  have hcast : ((r_stop + 1 : ℕ) : ℝ) ≤
      (Nat.ceil (C_in * θ * max (L_upper - L_min) 0 / (ε / 2) ^ 2) : ℝ) + 1 := by
    exact_mod_cast hceil_lt
  have harg_nn : 0 ≤ C_in * θ * max (L_upper - L_min) 0 / (ε / 2) ^ 2 :=
    div_nonneg (mul_nonneg (mul_nonneg hC_in_nn hθ_pos.le) (le_max_right _ _)) (sq_nonneg _)
  have hceil_bound : (Nat.ceil (C_in * θ * max (L_upper - L_min) 0 / (ε / 2) ^ 2) : ℝ) <
      C_in * θ * max (L_upper - L_min) 0 / (ε / 2) ^ 2 + 1 :=
    Nat.ceil_lt_add_one harg_nn
  refine ⟨?_, hL_end⟩
  push_cast at hcast
  linarith

private lemma exists_outer_stop_of_bound {H : Type*} [NormedAddCommGroup H]
    (u_out : ℕ → H) (level : ℕ → ℕ) {ω ε : ℝ} (hω_pos : 0 < ω) (hω_lt : ω < 1)
    (hε : 0 < ε)
    (hlevel : ∀ k, level (k + 1) =
      if ‖u_out (k + 1)‖ ≤ ω * ‖u_out k‖ then level k else level k + 1)
    (J : ℕ) (hJ : ∀ k, J ≤ level k → ‖u_out (k + 1)‖ ≤ ε / 2) :
    ∃ k : ℕ, ‖u_out (k + 1)‖ ≤ ε / 2 := by
  by_contra hnone
  push Not at hnone
  have hlt_J : ∀ k, level k < J := by
    intro k
    by_contra hge
    exact absurd (hJ k (Nat.le_of_not_lt hge)) (not_le_of_gt (hnone k))
  have hmono := level_mono hlevel
  have hrange : Set.Nonempty (Set.range level) := ⟨level 0, 0, rfl⟩
  have hbdd : BddAbove (Set.range level) := ⟨J, by rintro _ ⟨k, rfl⟩; exact (hlt_J k).le⟩
  let M := sSup (Set.range level)
  have hM_mem : M ∈ Set.range level := Nat.sSup_mem hrange hbdd
  rcases hM_mem with ⟨k₀, hk₀⟩
  have hconst : ∀ p, level (k₀ + p) = level k₀ := by
    intro p
    have hle : level (k₀ + p) ≤ M := le_csSup hbdd ⟨k₀ + p, rfl⟩
    have hge : level k₀ ≤ level (k₀ + p) := hmono (Nat.le_add_right k₀ p)
    linarith [hk₀]
  have hdec : ∀ p, ‖u_out (k₀ + p)‖ ≤ ω ^ p * ‖u_out k₀‖ :=
    fun p ↦ norm_u_out_plateau_le hω_pos hlevel p (hconst p)
  have htend : Filter.Tendsto (fun p : ℕ ↦ ω ^ p * ‖u_out k₀‖) Filter.atTop (𝓝 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hω_pos.le hω_lt
    simpa using hpow.mul_const ‖u_out k₀‖
  have hev : ∀ᶠ p in Filter.atTop, ω ^ p * ‖u_out k₀‖ < ε / 2 :=
    htend.eventually (gt_mem_nhds (half_pos hε))
  rcases Filter.eventually_atTop.1 hev with ⟨P, hP⟩
  have hP1 : ω ^ (P + 1) * ‖u_out k₀‖ < ε / 2 := hP (P + 1) (Nat.le_succ P)
  have hbad := hnone (k₀ + P)
  have hle : ‖u_out (k₀ + P + 1)‖ ≤ ω ^ (P + 1) * ‖u_out k₀‖ := by
    simpa [add_assoc] using hdec (P + 1)
  linarith

private lemma card_level_zero_le {H : Type*} [NormedAddCommGroup H]
    (u_out : ℕ → H) (level : ℕ → ℕ) {ω ε : ℝ} (hω_pos : 0 < ω) (hω_lt : ω < 1)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (hlevel0 : level 0 = 0)
    (hlevel : ∀ k, level (k + 1) =
      if ‖u_out (k + 1)‖ ≤ ω * ‖u_out k‖ then level k else level k + 1)
    {K : ℕ} (hK_min : ∀ k < K, ε / 2 < ‖u_out (k + 1)‖) :
    (((Finset.range (K + 1)).filter (fun k ↦ level k = 0)).card : ℝ) ≤
      (1 + (Real.log (max (2 * ‖u_out 0‖) 1) + 1) / Real.log (1 / ω)) / ε := by
  set S₀ := (Finset.range (K + 1)).filter (fun k ↦ level k = 0)
  have hinv_pos : 1 < 1 / ω := one_lt_one_div hω_pos hω_lt
  have hlogω_pos : 0 < Real.log (1 / ω) := Real.log_pos hinv_pos
  have hM0_ge : 1 ≤ max (2 * ‖u_out 0‖) 1 := le_max_right _ _
  have hlogM_nn : 0 ≤ Real.log (max (2 * ‖u_out 0‖) 1) := Real.log_nonneg hM0_ge
  have hB0_ge : 1 ≤ 1 + (Real.log (max (2 * ‖u_out 0‖) 1) + 1) / Real.log (1 / ω) := by
    have : 0 ≤ (Real.log (max (2 * ‖u_out 0‖) 1) + 1) / Real.log (1 / ω) := by positivity
    linarith
  have h1_eps : (1 : ℝ) ≤ 1 / ε := (one_le_div hε_pos).2 hε_le
  by_cases hcard : S₀.card ≤ 1
  · have hcast : (S₀.card : ℝ) ≤ 1 := by exact_mod_cast hcard
    calc (S₀.card : ℝ) ≤ 1 := hcast
      _ ≤ 1 + (Real.log (max (2 * ‖u_out 0‖) 1) + 1) / Real.log (1 / ω) := hB0_ge
      _ = (1 + (Real.log (max (2 * ‖u_out 0‖) 1) + 1) / Real.log (1 / ω)) * 1 :=
          (mul_one _).symm
      _ ≤ (1 + (Real.log (max (2 * ‖u_out 0‖) 1) + 1) / Real.log (1 / ω)) * (1 / ε) :=
          mul_le_mul_of_nonneg_left h1_eps (by linarith)
      _ = (1 + (Real.log (max (2 * ‖u_out 0‖) 1) + 1) / Real.log (1 / ω)) / ε :=
          mul_one_div _ _
  · have hcard_gt : 1 < S₀.card := Nat.lt_of_not_ge hcard
    have hmono := level_mono hlevel
    have hsub_range : S₀ ⊆ Finset.range S₀.card := by
      intro k hk
      rw [Finset.mem_range]
      by_contra hk_ge
      have hge : S₀.card ≤ k := Nat.le_of_not_lt hk_ge
      have hk_mem := Finset.mem_filter.1 hk
      have hkK : k < K + 1 := Finset.mem_range.1 hk_mem.1
      have hsubset : Finset.range (k + 1) ⊆ S₀ := by
        intro j hj
        rw [Finset.mem_filter, Finset.mem_range]
        have hjk : j < k + 1 := Finset.mem_range.1 hj
        refine ⟨lt_of_lt_of_le hjk hkK, ?_⟩
        exact Nat.eq_zero_of_le_zero ((hmono (Nat.lt_succ_iff.1 hjk)).trans hk_mem.2.le)
      have hle_card := Finset.card_le_card hsubset
      rw [Finset.card_range] at hle_card
      omega
    have hp0_mem : S₀.card - 1 ∈ S₀ := by
      by_contra hnot
      have hsub2 : S₀ ⊆ Finset.range (S₀.card - 1) := by
        intro k hk
        rw [Finset.mem_range]
        have hk1 : k < S₀.card := Finset.mem_range.1 (hsub_range hk)
        rcases eq_or_lt_of_le (Nat.le_pred_of_lt hk1) with rfl | hlt
        · exact absurd hk hnot
        · exact hlt
      have hle2 := Finset.card_le_card hsub2
      rw [Finset.card_range] at hle2
      omega
    set p : ℕ := S₀.card - 1
    have hp_pos : 0 < p := Nat.sub_pos_of_lt hcard_gt
    have hp_filt := Finset.mem_filter.1 hp0_mem
    have hpK : p ≤ K := Nat.lt_succ_iff.1 (Finset.mem_range.1 hp_filt.1)
    have hpred_lt : p - 1 < K := Nat.lt_of_lt_of_le (Nat.sub_lt hp_pos zero_lt_one) hpK
    have hε_lt := hK_min (p - 1) hpred_lt
    have hp_eq : (p - 1) + 1 = p := Nat.sub_add_cancel hp_pos
    rw [hp_eq] at hε_lt
    have hflat : level (0 + p) = level 0 := by rw [zero_add, hp_filt.2, hlevel0]
    have hdec := norm_u_out_plateau_le hω_pos hlevel p hflat
    rw [zero_add] at hdec
    have hlt_pow : ε / 2 < ω ^ p * ‖u_out 0‖ := lt_of_lt_of_le hε_lt hdec
    have hu0_pos : 0 < ‖u_out 0‖ := by
      by_contra hle0
      have h0 : ‖u_out 0‖ = 0 := le_antisymm (le_of_not_gt hle0) (norm_nonneg _)
      rw [h0, mul_zero] at hlt_pow
      linarith [half_pos hε_pos]
    have hpow_lt : (1 / ω) ^ p < max (2 * ‖u_out 0‖) 1 / ε := by
      have h1 : (1 / ω) ^ p < 2 * ‖u_out 0‖ / ε := by
        rw [one_div, inv_pow, inv_lt_iff_one_lt_mul₀ (pow_pos hω_pos p)]
        have hpos : 0 < ε / 2 := half_pos hε_pos
        have hgt1 : 1 < ω ^ p * ‖u_out 0‖ / (ε / 2) := (one_lt_div hpos).2 (by linarith)
        have hmul_eq : ω ^ p * ‖u_out 0‖ / (ε / 2) = ω ^ p * (2 * ‖u_out 0‖ / ε) := by ring
        linarith
      exact h1.trans_le (div_le_div_of_nonneg_right (le_max_left _ _) hε_pos.le)
    have hlog_lt : Real.log ((1 / ω) ^ p) < Real.log (max (2 * ‖u_out 0‖) 1 / ε) :=
      Real.log_lt_log (pow_pos (by positivity) p) hpow_lt
    rw [Real.log_pow, Real.log_div (by positivity) hε_pos.ne'] at hlog_lt
    have hlog_inv : Real.log (1 / ε) ≤ 1 / ε := by
      have h := Real.log_le_sub_one_of_pos (one_div_pos.2 hε_pos)
      linarith
    have hlog_eps : -Real.log ε ≤ 1 / ε := by rwa [← Real.log_inv, ← one_div]
    have hp_real :
        (p : ℝ) ≤ (Real.log (max (2 * ‖u_out 0‖) 1) + 1) / Real.log (1 / ω) / ε := by
      have h1 : (p : ℝ) * Real.log (1 / ω) ≤ Real.log (max (2 * ‖u_out 0‖) 1) + 1 / ε := by
        linarith
      have h2 : Real.log (max (2 * ‖u_out 0‖) 1) + 1 / ε ≤
          (Real.log (max (2 * ‖u_out 0‖) 1) + 1) / ε := by
        have hle : Real.log (max (2 * ‖u_out 0‖) 1) ≤
            Real.log (max (2 * ‖u_out 0‖) 1) * (1 / ε) :=
          le_mul_of_one_le_right hlogM_nn h1_eps
        have hsum : Real.log (max (2 * ‖u_out 0‖) 1) + 1 / ε ≤
            Real.log (max (2 * ‖u_out 0‖) 1) * (1 / ε) + 1 * (1 / ε) := by
          linarith
        linarith [show Real.log (max (2 * ‖u_out 0‖) 1) * (1 / ε) + 1 * (1 / ε) =
          (Real.log (max (2 * ‖u_out 0‖) 1) + 1) / ε by ring]
      have h12 : (p : ℝ) * Real.log (1 / ω) ≤ (Real.log (max (2 * ‖u_out 0‖) 1) + 1) / ε :=
        h1.trans h2
      have h3 := (le_div_iff₀ hlogω_pos).2 h12
      exact h3.trans_eq (by ring)
    have hcard_eq : (S₀.card : ℝ) = (p : ℝ) + 1 := by
      have hS : S₀.card = p + 1 := by omega
      exact_mod_cast hS
    calc (S₀.card : ℝ) = (p : ℝ) + 1 := hcard_eq
      _ ≤ (Real.log (max (2 * ‖u_out 0‖) 1) + 1) / Real.log (1 / ω) / ε + 1 / ε :=
          add_le_add hp_real h1_eps
      _ = (1 + (Real.log (max (2 * ‖u_out 0‖) 1) + 1) / Real.log (1 / ω)) / ε := by ring

private lemma plateau_card_le_of_enter_bound {H : Type*} [NormedAddCommGroup H]
    (u_out : ℕ → H) (level : ℕ → ℕ) {ω ε γ : ℝ} (hω_pos : 0 < ω) (hω_lt : ω < 1)
    (hε_pos : 0 < ε) (hγ : 1 < γ) (hlevel0 : level 0 = 0)
    (hlevel : ∀ k, level (k + 1) =
      if ‖u_out (k + 1)‖ ≤ ω * ‖u_out k‖ then level k else level k + 1)
    {K J m : ℕ} (hm1 : 1 ≤ m)
    (hK_min : ∀ k < K, ε / 2 < ‖u_out (k + 1)‖)
    {scale : ℝ} (hscale : 0 < scale)
    (henter : ∀ k, level k = m - 1 → ‖u_out (k + 1)‖ ≤
      (ε / 2) * γ ^ (((J - m + 1 : ℕ) : ℝ) / scale)) :
    (((Finset.range (K + 1)).filter (fun k ↦ level k = m)).card : ℝ) ≤
      1 + Real.log γ / (scale * Real.log (1 / ω)) +
        Real.log γ / (scale * Real.log (1 / ω)) * ((J - m : ℕ) : ℝ) := by
  set Sm := (Finset.range (K + 1)).filter (fun k ↦ level k = m)
  have hinv_pos : 1 < 1 / ω := one_lt_one_div hω_pos hω_lt
  have hlogω_pos : 0 < Real.log (1 / ω) := Real.log_pos hinv_pos
  have hlogγ_pos : 0 < Real.log γ := Real.log_pos hγ
  have hc_nn : 0 ≤ Real.log γ / (scale * Real.log (1 / ω)) := by positivity
  by_cases hne : Sm.Nonempty
  · set k_min := Sm.min' hne
    set k_max := Sm.max' hne
    have hkmin_le_max : k_min ≤ k_max := Sm.min'_le k_max (Sm.max'_mem hne)
    have hkmin_mem := Finset.mem_filter.1 (Sm.min'_mem hne)
    have hkmax_mem := Finset.mem_filter.1 (Sm.max'_mem hne)
    have hkmin_pos : 0 < k_min := by
      by_contra h0
      have hk0 : k_min = 0 := Nat.eq_zero_of_not_pos h0
      have h0_eq : level k_min = 0 := by rw [hk0, hlevel0]
      rw [hkmin_mem.2] at h0_eq
      omega
    have hcard_le : Sm.card ≤ k_max - k_min + 1 := by
      have hsub : Sm ⊆ Finset.Icc k_min k_max := fun k hk ↦
        Finset.mem_Icc.2 ⟨Sm.min'_le k hk, Sm.le_max' k hk⟩
      have hcard_icc : (Finset.Icc k_min k_max).card = k_max - k_min + 1 := by
        rw [Nat.card_Icc]; omega
      exact (Finset.card_le_card hsub).trans_eq hcard_icc
    by_cases hp0 : k_max - k_min = 0
    · have hcard1 : (Sm.card : ℝ) ≤ 1 := by
        have : Sm.card ≤ 1 := by omega
        exact_mod_cast this
      have hJm_nn : (0 : ℝ) ≤ ((J - m : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith [mul_nonneg hc_nn hJm_nn]
    · set p : ℕ := k_max - k_min
      have hp_pos : 0 < p := Nat.pos_of_ne_zero hp0
      have hkq : k_min + p = k_max := Nat.add_sub_cancel' hkmin_le_max
      have hkmax_le_K : k_max ≤ K := Nat.lt_succ_iff.1 (Finset.mem_range.1 hkmax_mem.1)
      have hpred_lt : k_max - 1 < K := by omega
      have hε_lt := hK_min (k_max - 1) hpred_lt
      have hkmax_eq : (k_max - 1) + 1 = k_max := by omega
      rw [hkmax_eq] at hε_lt
      have hflat : level (k_min + p) = level k_min := by
        rw [hkq, hkmax_mem.2, hkmin_mem.2]
      have hdec := norm_u_out_plateau_le hω_pos hlevel p hflat
      rw [hkq] at hdec
      have hprev_eq : level (k_min - 1) = m - 1 := by
        have hlt_m : level (k_min - 1) < m := by
          by_contra hge
          have hmono := level_mono hlevel
          have hle_m : level (k_min - 1) ≤ m :=
            (hmono (Nat.sub_le k_min 1)).trans hkmin_mem.2.le
          have heq_m : level (k_min - 1) = m := le_antisymm hle_m (Nat.le_of_not_lt hge)
          have hmem_prev : k_min - 1 ∈ Sm := by
            rw [Finset.mem_filter, Finset.mem_range]
            have hkmin_K : k_min < K + 1 := Finset.mem_range.1 hkmin_mem.1
            exact ⟨by omega, heq_m⟩
          have hle_min := Sm.min'_le (k_min - 1) hmem_prev
          omega
        have hsucc := level_succ_le hlevel (k_min - 1)
        rw [Nat.sub_add_cancel hkmin_pos, hkmin_mem.2] at hsucc
        omega
      have henter_min := henter (k_min - 1) hprev_eq
      rw [Nat.sub_add_cancel hkmin_pos] at henter_min
      have hlt_chain : ε / 2 < ω ^ p * ((ε / 2) * γ ^ (((J - m + 1 : ℕ) : ℝ) / scale)) :=
        lt_of_lt_of_le hε_lt (hdec.trans (mul_le_mul_of_nonneg_left henter_min
          (pow_nonneg hω_pos.le p)))
      have hγ_pos : 0 < γ := by linarith
      have hpow_lt : (1 / ω) ^ p < γ ^ (((J - m + 1 : ℕ) : ℝ) / scale) := by
        rw [one_div, inv_pow, inv_lt_iff_one_lt_mul₀ (pow_pos hω_pos p)]
        have hhalf : 0 < ε / 2 := half_pos hε_pos
        have hgt1 : 1 < ω ^ p * ((ε / 2) * γ ^ (((J - m + 1 : ℕ) : ℝ) / scale)) / (ε / 2) :=
          (one_lt_div hhalf).2 (by linarith)
        have hmul_eq : ω ^ p * ((ε / 2) * γ ^ (((J - m + 1 : ℕ) : ℝ) / scale)) / (ε / 2) =
            ω ^ p * γ ^ (((J - m + 1 : ℕ) : ℝ) / scale) := by
          field_simp [hhalf.ne']
        linarith
      have hlog_lt : Real.log ((1 / ω) ^ p) <
          Real.log (γ ^ (((J - m + 1 : ℕ) : ℝ) / scale)) :=
        Real.log_lt_log (pow_pos (by positivity) p) hpow_lt
      rw [Real.log_pow, Real.log_rpow hγ_pos] at hlog_lt
      have hp_le :
          (p : ℝ) ≤ (((J - m + 1 : ℕ) : ℝ) / scale) * Real.log γ / Real.log (1 / ω) :=
        (le_div_iff₀ hlogω_pos).2 hlog_lt.le
      have hp_expand : (((J - m + 1 : ℕ) : ℝ) / scale) * Real.log γ / Real.log (1 / ω) =
          Real.log γ / (scale * Real.log (1 / ω)) +
            Real.log γ / (scale * Real.log (1 / ω)) * ((J - m : ℕ) : ℝ) := by
        have hcast : ((J - m + 1 : ℕ) : ℝ) = ((J - m : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        ring
      have hcard_real : (Sm.card : ℝ) ≤ (p : ℝ) + 1 := by exact_mod_cast hcard_le
      linarith
  · have h0 : Sm.card = 0 := Finset.card_eq_zero.2 (Finset.not_nonempty_iff_eq_empty.1 hne)
    rw [h0]
    simp only [Nat.cast_zero]
    have hJm_nn : (0 : ℝ) ≤ ((J - m : ℕ) : ℝ) := Nat.cast_nonneg _
    have h1 := mul_nonneg hc_nn hJm_nn
    linarith

private lemma sum_outer_pow_le {H : Type*} [NormedAddCommGroup H]
    (u_out : ℕ → H) (level : ℕ → ℕ) {ε γ b c B_0 : ℝ}
    (hγ : 1 < γ) (hb : 0 ≤ b) (hc : 0 ≤ c)
    {K J : ℕ} (hJ_pos : 1 ≤ J)
    (hK_min : ∀ k < K, ε / 2 < ‖u_out (k + 1)‖)
    (hK_level : ∀ k ≤ K, level k ≤ J)
    (hN0 : (((Finset.range (K + 1)).filter (fun k ↦ level k = 0)).card : ℝ) ≤ B_0 / ε)
    (hNm : ∀ m, 1 ≤ m → m < J →
      (((Finset.range (K + 1)).filter (fun k ↦ level k = m)).card : ℝ) ≤
        b + c * ((J - m : ℕ) : ℝ))
    (hJ_stop : ∀ k, J ≤ level k → ‖u_out (k + 1)‖ ≤ ε / 2) :
    ∑ k ∈ Finset.range (K + 1), γ ^ level k ≤
      B_0 / ε + (b / (γ - 1) + c * γ / (γ - 1) ^ 2 + 1) * γ ^ J := by
  have hγ_pos : 0 < γ := by linarith
  have hfib : ∑ k ∈ Finset.range (K + 1), γ ^ level k =
      ∑ m ∈ Finset.range (J + 1),
        (((Finset.range (K + 1)).filter (fun k ↦ level k = m)).card : ℝ) * γ ^ m := by
    have hmaps : ∀ k ∈ Finset.range (K + 1), level k ∈ Finset.range (J + 1) := fun k hk ↦
      Finset.mem_range.2 (Nat.lt_succ_of_le (hK_level k
        (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))))
    rw [← Finset.sum_fiberwise_of_maps_to (f := fun k ↦ γ ^ level k) (g := level)
      (t := Finset.range (J + 1)) hmaps]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hconst : ∑ k ∈ (Finset.range (K + 1)).filter (fun k ↦ level k = m), γ ^ level k =
        ∑ _k ∈ (Finset.range (K + 1)).filter (fun k ↦ level k = m), γ ^ m :=
      Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.1 hk).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
  have hsplit : ∑ m ∈ Finset.range (J + 1),
      (((Finset.range (K + 1)).filter (fun k ↦ level k = m)).card : ℝ) * γ ^ m =
      (((Finset.range (K + 1)).filter (fun k ↦ level k = 0)).card : ℝ) * γ ^ 0 +
        (∑ m ∈ Finset.Ico 1 J,
          (((Finset.range (K + 1)).filter (fun k ↦ level k = m)).card : ℝ) * γ ^ m) +
        (((Finset.range (K + 1)).filter (fun k ↦ level k = J)).card : ℝ) * γ ^ J := by
    rw [Finset.sum_range_succ]
    have hsplit0 : Finset.range J = insert 0 (Finset.Ico 1 J) := by
      ext m
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    have hnot0 : (0 : ℕ) ∉ Finset.Ico 1 J := by simp
    rw [hsplit0, Finset.sum_insert hnot0]
  have hmid : ∑ m ∈ Finset.Ico 1 J,
      (((Finset.range (K + 1)).filter (fun k ↦ level k = m)).card : ℝ) * γ ^ m ≤
      γ ^ J * (b / (γ - 1) + c * γ / (γ - 1) ^ 2) := by
    have hle1 : ∑ m ∈ Finset.Ico 1 J,
        (((Finset.range (K + 1)).filter (fun k ↦ level k = m)).card : ℝ) * γ ^ m ≤
        ∑ m ∈ Finset.Ico 1 J, (b + c * ((J - m : ℕ) : ℝ)) * γ ^ m := by
      refine Finset.sum_le_sum fun m hm ↦ ?_
      have hm_ico := Finset.mem_Ico.1 hm
      exact mul_le_mul_of_nonneg_right (hNm m hm_ico.1 hm_ico.2) (pow_nonneg hγ_pos.le m)
    have hle2 : ∑ m ∈ Finset.Ico 1 J, (b + c * ((J - m : ℕ) : ℝ)) * γ ^ m ≤
        ∑ m ∈ Finset.range J, (b + c * ((J - m : ℕ) : ℝ)) * γ ^ m := by
      refine Finset.sum_le_sum_of_subset_of_nonneg
        (fun m hm ↦ Finset.mem_range.2 (Finset.mem_Ico.1 hm).2) fun m _ _ ↦ ?_
      positivity
    exact hle1.trans (hle2.trans (sum_linear_plateau_mul_pow_le hγ hb hc J))
  have hNJ_le : (((Finset.range (K + 1)).filter (fun k ↦ level k = J)).card : ℝ) ≤ 1 := by
    set SJ := (Finset.range (K + 1)).filter (fun k ↦ level k = J)
    have hcard : SJ.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b' hb'
      have ha_f := Finset.mem_filter.1 ha
      have hb_f := Finset.mem_filter.1 hb'
      have ha_ge : K ≤ a := by
        by_contra hlt
        exact absurd (hJ_stop a ha_f.2.ge) (not_le_of_gt (hK_min a (Nat.lt_of_not_ge hlt)))
      have hb_ge : K ≤ b' := by
        by_contra hlt
        exact absurd (hJ_stop b' hb_f.2.ge) (not_le_of_gt (hK_min b' (Nat.lt_of_not_ge hlt)))
      have ha_K : a ≤ K := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha_f.1)
      have hb_K : b' ≤ K := Nat.lt_succ_iff.1 (Finset.mem_range.1 hb_f.1)
      omega
    exact_mod_cast hcard
  have h0_term : (((Finset.range (K + 1)).filter (fun k ↦ level k = 0)).card : ℝ) * γ ^ 0 ≤
      B_0 / ε := by
    simpa [pow_zero, mul_one] using hN0
  have hJ_term : (((Finset.range (K + 1)).filter (fun k ↦ level k = J)).card : ℝ) * γ ^ J ≤
      1 * γ ^ J := mul_le_mul_of_nonneg_right hNJ_le (pow_nonneg hγ_pos.le J)
  linarith [hfib, hsplit, h0_term, hmid, hJ_term]

private lemma bilevel_core_complexity
    {Ex Ey H : Type*}
    [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex] [CompleteSpace Ex]
    [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey] [CompleteSpace Ey]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (C : Ex → ℝ) (A : Ex →L[ℝ] H) (B : Ey →L[ℝ] H) (X : Set Ex) (Y : Set Ey)
    {θ₀ γ ω W C_min L_upper ε : ℝ}
    (hθ₀ : 0 < θ₀) (hγ : 1 < γ) (hω_pos : 0 < ω) (hω_lt : ω < 1)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (x_out : ℕ → Ex) (y_out : ℕ → Ey) (u_out v_out w : ℕ → H) (level : ℕ → ℕ) (θ : ℕ → ℝ)
    (x_in : ℕ → ℕ → Ex) (y_in : ℕ → ℕ → Ey) (u_in v_in : ℕ → ℕ → H) (gC_in : ℕ → ℕ → Ex)
    (r_stop : ℕ → ℕ)
    (hlevel0 : level 0 = 0)
    (hlevel_step : ∀ k, level (k + 1) =
      if ‖u_out (k + 1)‖ ≤ ω * ‖u_out k‖ then level k else level k + 1)
    (hθ_def : ∀ k, θ k = θ₀ * γ ^ level k)
    (hw : ∀ k, ‖w k‖ ≤ W) (hC_min : ∀ x ∈ X, C_min ≤ C x)
    (hinv0 : ∀ k, w k + θ k • u_in k 0 + v_in k 0 = 0)
    (hx_in0 : ∀ k, x_in k 0 ∈ X)
    (hx_mem : ∀ k r, x_in k (r + 1) ∈ X) (hy_mem : ∀ k r, y_in k (r + 1) ∈ Y)
    (hgC : ∀ k r, HasGradientAt C (gC_in k (r + 1)) (x_in k (r + 1)))
    (hopt_x : ∀ k r,
      -(gC_in k (r + 1) + ContinuousLinearMap.adjoint A
        (v_in k r + (2 * θ k) • (A (x_in k (r + 1)) + B (y_in k r) + u_in k r))) ∈
        VariationalAnalysis.innerLimitingNormalCone X (x_in k (r + 1)))
    (hopt_y : ∀ k r,
      -(ContinuousLinearMap.adjoint B
        (v_in k r + (2 * θ k) • (A (x_in k (r + 1)) + B (y_in k (r + 1)) + u_in k r))) ∈
        VariationalAnalysis.innerLimitingNormalCone Y (y_in k (r + 1)))
    (hu_step : ∀ k r,
      u_in k (r + 1) = uUpdate A B (w k) (θ k) (2 * θ k) (x_in k (r + 1)) (y_in k (r + 1))
        (v_in k r))
    (hv_step : ∀ k r,
      v_in k (r + 1) = vUpdate A B (2 * θ k) (x_in k (r + 1)) (y_in k (r + 1))
        (u_in k (r + 1)) (v_in k r))
    (hdesc_xy : ∀ k r,
      threeBlockAugLag C A B (w k) (θ k) (2 * θ k) (x_in k r) (y_in k r) (u_in k r) (v_in k r) -
        threeBlockAugLag C A B (w k) (θ k) (2 * θ k)
          (x_in k (r + 1)) (y_in k (r + 1)) (u_in k r) (v_in k r) ≥
      ((2 * θ k) / 4) * ‖B (y_in k (r + 1)) - B (y_in k r)‖ ^ 2)
    (hL0 : ∀ k,
      threeBlockAugLag C A B (w k) (θ k) (2 * θ k)
        (x_in k 0) (y_in k 0) (u_in k 0) (v_in k 0) ≤ L_upper)
    (hstop_sat : ∀ k, IsThreeBlockAugLagEpsStationary C A B X Y (w k) (θ k) (ε / 2)
      (x_out (k + 1)) (y_out (k + 1)) (u_out (k + 1)) (v_out (k + 1)))
    (hstop_min : ∀ k r, r < r_stop k → ¬ IsThreeBlockAugLagEpsStationary C A B X Y (w k) (θ k)
      (ε / 2) (x_in k (r + 1)) (y_in k (r + 1)) (u_in k (r + 1)) (v_in k (r + 1)))
    {scale T : ℝ} (hscale : 0 < scale) (hT_nn : 0 ≤ T)
    (hu_bound : ∀ k, ‖u_out (k + 1)‖ ≤
      (ε / 2) * (T / γ ^ level k) ^ (1 / scale)) :
    let C_in : ℝ := 1 / (2 * θ₀ ^ 2) + 8 * max (‖B‖ ^ 2) (2 * ‖A‖ ^ 2)
    let L_min : ℝ := C_min - W ^ 2 / (2 * θ₀)
    let K_step : ℝ := 2 + 4 * C_in * θ₀ * max (L_upper - L_min) 0
    let B_0 : ℝ := 1 + (Real.log (max (2 * ‖u_out 0‖) 1) + 1) / Real.log (1 / ω)
    let b : ℝ := 1 + Real.log γ / (scale * Real.log (1 / ω))
    let c : ℝ := Real.log γ / (scale * Real.log (1 / ω))
    let P_tot : ℝ := b / (γ - 1) + c * γ / (γ - 1) ^ 2 + 1
    ∃ K : ℕ,
      IsTwoBlockEpsStationary C A B X Y ε (x_out (K + 1)) (y_out (K + 1)) (v_out (K + 1)) ∧
      (∑ k ∈ Finset.range (K + 1), (r_stop k + 1 : ℝ)) ≤
        K_step * (B_0 / ε ^ 3 + P_tot * max (γ * T) 1 / ε ^ 2) := by
  intro C_in L_min K_step B_0 b c P_tot
  classical
  have hγ_pos : 0 < γ := by linarith
  have hθ_ge : ∀ k, θ₀ ≤ θ k := fun k ↦ by
    rw [hθ_def k]
    exact le_mul_of_one_le_right hθ₀.le (one_le_pow₀ hγ.le)
  have hinner_budget : ∀ k, (r_stop k + 1 : ℝ) ≤ K_step / ε ^ 2 * γ ^ level k := by
    intro k
    have hb := (inner_step_budget_of_admm_linear C A B X Y hθ₀ (hθ_ge k) (hw k) hC_min hε_pos
      (x_in k) (y_in k) (u_in k) (v_in k) (gC_in k) (r_stop k) (hinv0 k) (hx_in0 k)
      (hx_mem k) (hy_mem k) (hgC k) (hopt_x k) (hopt_y k) (hu_step k) (hv_step k)
      (hdesc_xy k) (hL0 k) (hstop_min k)).1
    have hpow_ge : 1 ≤ γ ^ level k := one_le_pow₀ hγ.le
    have h1_eps2 : 1 ≤ 1 / ε ^ 2 := by
      rw [one_le_div (sq_pos_of_pos hε_pos)]
      nlinarith
    have hmain : C_in * θ k * max (L_upper - L_min) 0 / (ε / 2) ^ 2 =
        (4 * C_in * θ₀ * max (L_upper - L_min) 0 / ε ^ 2) * γ ^ level k := by
      rw [hθ_def k]
      ring
    rw [hmain] at hb
    have h2_le : 2 ≤ (2 / ε ^ 2) * γ ^ level k := by
      calc (2 : ℝ) ≤ 2 * (1 / ε ^ 2) := by linarith
        _ = 2 / ε ^ 2 := by ring
        _ ≤ (2 / ε ^ 2) * γ ^ level k := le_mul_of_one_le_right (by positivity) hpow_ge
    calc (r_stop k + 1 : ℝ)
        ≤ (4 * C_in * θ₀ * max (L_upper - L_min) 0 / ε ^ 2) * γ ^ level k + 2 := hb
      _ ≤ (4 * C_in * θ₀ * max (L_upper - L_min) 0 / ε ^ 2) * γ ^ level k +
          (2 / ε ^ 2) * γ ^ level k := by linarith
      _ = K_step / ε ^ 2 * γ ^ level k := by dsimp only [K_step]; ring
  obtain ⟨J0, hJ0⟩ := exists_pow_ge hγ T
  let J : ℕ := Nat.find (⟨J0, hJ0⟩ : ∃ n : ℕ, T ≤ γ ^ n)
  have hJ_spec : T ≤ γ ^ J := Nat.find_spec (⟨J0, hJ0⟩ : ∃ n : ℕ, T ≤ γ ^ n)
  have hJ_stop : ∀ k, J ≤ level k → ‖u_out (k + 1)‖ ≤ ε / 2 := by
    intro k hkJ
    have hpow_le : T ≤ γ ^ level k := hJ_spec.trans (pow_le_pow_right₀ hγ.le hkJ)
    have hdiv_le : T / γ ^ level k ≤ 1 := (div_le_one (pow_pos hγ_pos _)).2 hpow_le
    have hrpow_le : (T / γ ^ level k) ^ (1 / scale) ≤ 1 :=
      Real.rpow_le_one (div_nonneg hT_nn (pow_nonneg hγ_pos.le _)) hdiv_le (by positivity)
    exact (hu_bound k).trans (by
      calc (ε / 2) * (T / γ ^ level k) ^ (1 / scale) ≤ (ε / 2) * 1 :=
            mul_le_mul_of_nonneg_left hrpow_le (half_pos hε_pos).le
        _ = ε / 2 := mul_one _)
  obtain ⟨K0, hK0⟩ := exists_outer_stop_of_bound u_out level hω_pos hω_lt hε_pos hlevel_step J
    hJ_stop
  let K : ℕ := Nat.find (⟨K0, hK0⟩ : ∃ k : ℕ, ‖u_out (k + 1)‖ ≤ ε / 2)
  have hK_sat : ‖u_out (K + 1)‖ ≤ ε / 2 :=
    Nat.find_spec (⟨K0, hK0⟩ : ∃ k : ℕ, ‖u_out (k + 1)‖ ≤ ε / 2)
  have hK_min : ∀ k < K, ε / 2 < ‖u_out (k + 1)‖ := fun k hk ↦
    lt_of_not_ge (Nat.find_min (⟨K0, hK0⟩ : ∃ k : ℕ, ‖u_out (k + 1)‖ ≤ ε / 2) hk)
  have htwo : IsTwoBlockEpsStationary C A B X Y ε
      (x_out (K + 1)) (y_out (K + 1)) (v_out (K + 1)) :=
    isTwoBlockEpsStationary_of_threeBlock_half hε_pos.le (hstop_sat K) hK_sat
  refine ⟨K, htwo, ?_⟩
  have hsum_step : ∑ k ∈ Finset.range (K + 1), (r_stop k + 1 : ℝ) ≤
      (K_step / ε ^ 2) * ∑ k ∈ Finset.range (K + 1), γ ^ level k := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦ hinner_budget k
  have hK_level : ∀ k ≤ K, level k ≤ J := by
    intro k hk
    by_contra hgt
    have hge : J ≤ level k := Nat.le_of_lt (Nat.lt_of_not_ge hgt)
    have hstop_k := hJ_stop k hge
    have hk_lt : k < K := lt_of_le_of_ne hk fun heq ↦ by
      subst heq
      rcases Nat.eq_zero_or_pos K with hk0 | hk_pos
      · have h0_lt : J < level 0 := by simpa [hk0] using Nat.lt_of_not_ge hgt
        rw [hlevel0] at h0_lt
        omega
      · have hprev_lt : level (K - 1) < J := by
          by_contra hge_p
          exact absurd (hJ_stop (K - 1) (Nat.le_of_not_lt hge_p))
            (not_le_of_gt (hK_min (K - 1) (Nat.sub_lt hk_pos zero_lt_one)))
        have hsucc := level_succ_le hlevel_step (K - 1)
        rw [Nat.sub_add_cancel hk_pos] at hsucc
        omega
    exact absurd hstop_k (not_le_of_gt (hK_min k hk_lt))
  have hK_step_nn : 0 ≤ K_step := by dsimp only [K_step]; positivity
  by_cases hJ0_eq : J = 0
  · have hlevel_zero : ∀ k ≤ K, level k = 0 := fun k hk ↦
      Nat.eq_zero_of_le_zero ((hK_level k hk).trans hJ0_eq.le)
    have hK_zero : K = 0 := by
      by_contra hK_pos
      have h0_lt : 0 < K := Nat.pos_of_ne_zero hK_pos
      exact absurd (hJ_stop 0 (by omega)) (not_le_of_gt (hK_min 0 h0_lt))
    have hsum0 : ∑ k ∈ Finset.range (K + 1), γ ^ level k = 1 := by simp [hK_zero, hlevel0]
    have hinv_pos : 1 < 1 / ω := one_lt_one_div hω_pos hω_lt
    have hlogω_pos : 0 < Real.log (1 / ω) := Real.log_pos hinv_pos
    have hlogM_nn : 0 ≤ Real.log (max (2 * ‖u_out 0‖) 1) := Real.log_nonneg (le_max_right _ _)
    have hB0_ge : 1 ≤ B_0 := by
      dsimp only [B_0]
      have : 0 ≤ (Real.log (max (2 * ‖u_out 0‖) 1) + 1) / Real.log (1 / ω) := by positivity
      linarith
    have hP_nn : 0 ≤ P_tot * max (γ * T) 1 / ε ^ 2 := by
      have hlogγ_pos : 0 < Real.log γ := Real.log_pos hγ
      have hb_nn : 0 ≤ b := by dsimp only [b]; positivity
      have hc_nn : 0 ≤ c := by dsimp only [c]; positivity
      have hPtot_nn : 0 ≤ P_tot := by dsimp only [P_tot]; positivity
      positivity
    calc ∑ k ∈ Finset.range (K + 1), (r_stop k + 1 : ℝ)
        ≤ (K_step / ε ^ 2) * ∑ k ∈ Finset.range (K + 1), γ ^ level k := hsum_step
      _ = K_step / ε ^ 2 := by rw [hsum0, mul_one]
      _ ≤ K_step * (B_0 / ε ^ 3 + P_tot * max (γ * T) 1 / ε ^ 2) := by
          have h1_eps : 1 ≤ B_0 / ε :=
            ((one_le_div hε_pos).2 hε_le).trans (div_le_div_of_nonneg_right hB0_ge hε_pos.le)
          have h12 : 1 / ε ^ 2 ≤ B_0 / ε ^ 3 := by
            calc 1 / ε ^ 2 = (1 / ε ^ 2) * 1 := (mul_one _).symm
              _ ≤ (1 / ε ^ 2) * (B_0 / ε) := mul_le_mul_of_nonneg_left h1_eps (by positivity)
              _ = B_0 / ε ^ 3 := by ring
          calc K_step / ε ^ 2 = K_step * (1 / ε ^ 2) := by ring
            _ ≤ K_step * (B_0 / ε ^ 3 + P_tot * max (γ * T) 1 / ε ^ 2) :=
                mul_le_mul_of_nonneg_left (by linarith) hK_step_nn
  · have hJ_pos : 1 ≤ J := Nat.pos_of_ne_zero hJ0_eq
    have hN0 := card_level_zero_le u_out level hω_pos hω_lt hε_pos hε_le hlevel0 hlevel_step
      hK_min
    have hNm : ∀ m, 1 ≤ m → m < J →
        (((Finset.range (K + 1)).filter (fun k ↦ level k = m)).card : ℝ) ≤
          b + c * ((J - m : ℕ) : ℝ) := by
      intro m hm1 hmJ
      refine plateau_card_le_of_enter_bound u_out level hω_pos hω_lt hε_pos hγ hlevel0
        hlevel_step hm1 hK_min hscale fun k hk_eq ↦ ?_
      have hmono_k := hu_bound k
      rw [hk_eq] at hmono_k
      have hT_le : T / γ ^ (m - 1) ≤ γ ^ ((J - m + 1 : ℕ) : ℝ) := by
        rw [div_le_iff₀ (pow_pos hγ_pos (m - 1))]
        have hr1 : γ ^ ((J - m + 1 : ℕ) : ℝ) = γ ^ (J - m + 1) := Real.rpow_natCast γ _
        rw [hr1, ← pow_add, show J - m + 1 + (m - 1) = J by omega]
        exact hJ_spec
      have hrpow_le : (T / γ ^ (m - 1)) ^ (1 / scale) ≤
          γ ^ (((J - m + 1 : ℕ) : ℝ) / scale) := by
        have h1 := Real.rpow_le_rpow (div_nonneg hT_nn (pow_nonneg hγ_pos.le _)) hT_le
          (one_div_pos.2 hscale).le
        rw [← Real.rpow_mul hγ_pos.le, mul_one_div] at h1
        exact h1
      exact hmono_k.trans (mul_le_mul_of_nonneg_left hrpow_le (half_pos hε_pos).le)
    have hinv_pos : 1 < 1 / ω := one_lt_one_div hω_pos hω_lt
    have hlogω_pos : 0 < Real.log (1 / ω) := Real.log_pos hinv_pos
    have hlogγ_pos : 0 < Real.log γ := Real.log_pos hγ
    have hb_nn : 0 ≤ b := by dsimp only [b]; positivity
    have hc_nn : 0 ≤ c := by dsimp only [c]; positivity
    have hpow_outer := sum_outer_pow_le u_out level hγ hb_nn hc_nn hJ_pos
      hK_min hK_level hN0 hNm hJ_stop
    have hγJ_lt : γ ^ J < γ * T := by
      have hprev_lt : γ ^ (J - 1) < T :=
        lt_of_not_ge (Nat.find_min (⟨J0, hJ0⟩ : ∃ n : ℕ, T ≤ γ ^ n)
          (Nat.sub_lt hJ_pos zero_lt_one))
      have hpow_eq : γ ^ J = γ * γ ^ (J - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hJ_pos, pow_succ']
      rw [hpow_eq]
      exact mul_lt_mul_of_pos_left hprev_lt hγ_pos
    have hγJ_le : γ ^ J ≤ max (γ * T) 1 := hγJ_lt.le.trans (le_max_left _ _)
    have hPtot_nn : 0 ≤ P_tot := by dsimp only [P_tot]; positivity
    have houter_le : ∑ k ∈ Finset.range (K + 1), γ ^ level k ≤
        B_0 / ε + P_tot * max (γ * T) 1 := by
      have htmp : B_0 / ε + P_tot * γ ^ J ≤ B_0 / ε + P_tot * max (γ * T) 1 :=
        add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hγJ_le hPtot_nn)
      exact hpow_outer.trans htmp
    calc ∑ k ∈ Finset.range (K + 1), (r_stop k + 1 : ℝ)
        ≤ (K_step / ε ^ 2) * ∑ k ∈ Finset.range (K + 1), γ ^ level k := hsum_step
      _ ≤ (K_step / ε ^ 2) * (B_0 / ε + P_tot * max (γ * T) 1) :=
          mul_le_mul_of_nonneg_left houter_le (by positivity)
      _ = K_step * (B_0 / ε ^ 3 + P_tot * max (γ * T) 1 / ε ^ 2) := by ring

/-- Total inner iteration complexity $O(1/\varepsilon^4)$ of two-level ADMM under safeguarded
outer dual multipliers $\|w_k\| \le W$: for every $\varepsilon \in (0, 1]$, the adaptive outer
loop reaches a two-block $\varepsilon$-stationary point `(x_out (K + 1), y_out (K + 1),
v_out (K + 1))` within at most $C_{\mathrm{proj}} / \varepsilon^4$ total inner ADMM steps,
where $C_{\mathrm{proj}}$ is independent of $\varepsilon$. -/
theorem biLevelAdmm_complexity_projected
    {Ex Ey H : Type*}
    [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex] [CompleteSpace Ex]
    [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey] [CompleteSpace Ey]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (C : Ex → ℝ) (A : Ex →L[ℝ] H) (B : Ey →L[ℝ] H) (X : Set Ex) (Y : Set Ey)
    {θ₀ γ ω W C_min L_upper ε : ℝ}
    (hθ₀ : 0 < θ₀) (hγ : 1 < γ) (hω_pos : 0 < ω) (hω_lt : ω < 1)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (x_out : ℕ → Ex) (y_out : ℕ → Ey) (u_out v_out w : ℕ → H) (level : ℕ → ℕ) (θ : ℕ → ℝ)
    (x_in : ℕ → ℕ → Ex) (y_in : ℕ → ℕ → Ey) (u_in v_in : ℕ → ℕ → H) (gC_in : ℕ → ℕ → Ex)
    (r_stop : ℕ → ℕ)
    (hlevel0 : level 0 = 0)
    (hlevel_step : ∀ k, level (k + 1) =
      if ‖u_out (k + 1)‖ ≤ ω * ‖u_out k‖ then level k else level k + 1)
    (hθ_def : ∀ k, θ k = θ₀ * γ ^ level k)
    (hw : ∀ k, ‖w k‖ ≤ W) (hC_min : ∀ x ∈ X, C_min ≤ C x)
    (hinv0 : ∀ k, w k + θ k • u_in k 0 + v_in k 0 = 0)
    (hx_in0 : ∀ k, x_in k 0 ∈ X)
    (hx_mem : ∀ k r, x_in k (r + 1) ∈ X) (hy_mem : ∀ k r, y_in k (r + 1) ∈ Y)
    (hgC : ∀ k r, HasGradientAt C (gC_in k (r + 1)) (x_in k (r + 1)))
    (hopt_x : ∀ k r,
      -(gC_in k (r + 1) + ContinuousLinearMap.adjoint A
        (v_in k r + (2 * θ k) • (A (x_in k (r + 1)) + B (y_in k r) + u_in k r))) ∈
        VariationalAnalysis.innerLimitingNormalCone X (x_in k (r + 1)))
    (hopt_y : ∀ k r,
      -(ContinuousLinearMap.adjoint B
        (v_in k r + (2 * θ k) • (A (x_in k (r + 1)) + B (y_in k (r + 1)) + u_in k r))) ∈
        VariationalAnalysis.innerLimitingNormalCone Y (y_in k (r + 1)))
    (hu_step : ∀ k r,
      u_in k (r + 1) = uUpdate A B (w k) (θ k) (2 * θ k) (x_in k (r + 1)) (y_in k (r + 1))
        (v_in k r))
    (hv_step : ∀ k r,
      v_in k (r + 1) = vUpdate A B (2 * θ k) (x_in k (r + 1)) (y_in k (r + 1))
        (u_in k (r + 1)) (v_in k r))
    (hdesc_xy : ∀ k r,
      threeBlockAugLag C A B (w k) (θ k) (2 * θ k) (x_in k r) (y_in k r) (u_in k r) (v_in k r) -
        threeBlockAugLag C A B (w k) (θ k) (2 * θ k)
          (x_in k (r + 1)) (y_in k (r + 1)) (u_in k r) (v_in k r) ≥
      ((2 * θ k) / 4) * ‖B (y_in k (r + 1)) - B (y_in k r)‖ ^ 2)
    (hL0 : ∀ k,
      threeBlockAugLag C A B (w k) (θ k) (2 * θ k)
        (x_in k 0) (y_in k 0) (u_in k 0) (v_in k 0) ≤ L_upper)
    (hout_eq : ∀ k,
      x_out (k + 1) = x_in k (r_stop k + 1) ∧
      y_out (k + 1) = y_in k (r_stop k + 1) ∧
      u_out (k + 1) = u_in k (r_stop k + 1) ∧
      v_out (k + 1) = v_in k (r_stop k + 1))
    (hstop_sat : ∀ k, IsThreeBlockAugLagEpsStationary C A B X Y (w k) (θ k) (ε / 2)
      (x_out (k + 1)) (y_out (k + 1)) (u_out (k + 1)) (v_out (k + 1)))
    (hstop_min : ∀ k r, r < r_stop k → ¬ IsThreeBlockAugLagEpsStationary C A B X Y (w k) (θ k)
      (ε / 2) (x_in k (r + 1)) (y_in k (r + 1)) (u_in k (r + 1)) (v_in k (r + 1))) :
    let C_in : ℝ := 1 / (2 * θ₀ ^ 2) + 8 * max (‖B‖ ^ 2) (2 * ‖A‖ ^ 2)
    let L_min : ℝ := C_min - W ^ 2 / (2 * θ₀)
    let K_step : ℝ := 2 + 4 * C_in * θ₀ * max (L_upper - L_min) 0
    let C_u : ℝ :=
      Real.sqrt (4 * max (L_upper - C_min) 0 + 2 * W ^ 2 / θ₀) + W / Real.sqrt θ₀
    let B_0 : ℝ := 1 + (Real.log (max (2 * ‖u_out 0‖) 1) + 1) / Real.log (1 / ω)
    let b : ℝ := 1 + Real.log γ / (2 * Real.log (1 / ω))
    let c : ℝ := Real.log γ / (2 * Real.log (1 / ω))
    let P_tot : ℝ := b / (γ - 1) + c * γ / (γ - 1) ^ 2 + 1
    let C_proj : ℝ := K_step * (B_0 + P_tot * max (4 * γ * C_u ^ 2 / θ₀) 1)
    ∃ K : ℕ,
      IsTwoBlockEpsStationary C A B X Y ε (x_out (K + 1)) (y_out (K + 1)) (v_out (K + 1)) ∧
      (∑ k ∈ Finset.range (K + 1), (r_stop k + 1 : ℝ)) ≤ C_proj / ε ^ 4 := by
  intro C_in L_min K_step C_u B_0 b c P_tot C_proj
  have hγ_pos : 0 < γ := by linarith
  have hW_nn : 0 ≤ W := (norm_nonneg (w 0)).trans (hw 0)
  have hCu_nn : 0 ≤ C_u := by dsimp only [C_u]; positivity
  set T : ℝ := 4 * C_u ^ 2 / (θ₀ * ε ^ 2)
  have hT_nn : 0 ≤ T := by positivity
  have hθ_ge : ∀ k, θ₀ ≤ θ k := fun k ↦ by
    rw [hθ_def k]
    exact le_mul_of_one_le_right hθ₀.le (one_le_pow₀ hγ.le)
  have hu_bound : ∀ k, ‖u_out (k + 1)‖ ≤ (ε / 2) * (T / γ ^ level k) ^ (1 / (2 : ℝ)) := by
    intro k
    have hstat := hstop_sat k
    rw [isThreeBlockAugLagEpsStationary_iff] at hstat
    rcases hstat with ⟨hx_mem_k, _, _, hinv_k, _⟩
    have hL_end := (inner_step_budget_of_admm_linear C A B X Y hθ₀ (hθ_ge k) (hw k) hC_min hε_pos
      (x_in k) (y_in k) (u_in k) (v_in k) (gC_in k) (r_stop k) (hinv0 k) (hx_in0 k)
      (hx_mem k) (hy_mem k) (hgC k) (hopt_x k) (hopt_y k) (hu_step k) (hv_step k)
      (hdesc_xy k) (hL0 k) (hstop_min k)).2
    have hleq_out := hout_eq k
    rw [← hleq_out.1, ← hleq_out.2.1, ← hleq_out.2.2.1, ← hleq_out.2.2.2] at hL_end
    have hnu := norm_u_le_inv_sqrt_of_le C A B hθ₀ (hθ_ge k) rfl hinv_k hL_end
      (hC_min _ hx_mem_k) (hw k)
    have hrpow : (T / γ ^ level k) ^ (1 / (2 : ℝ)) =
        (2 * C_u / ε) / Real.sqrt (θ₀ * γ ^ level k) := by
      rw [← Real.sqrt_eq_rpow]
      have harg : T / γ ^ level k = (2 * C_u / ε) ^ 2 / (θ₀ * γ ^ level k) := by
        dsimp only [T]; ring
      rw [harg, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity)]
    rw [hrpow, ← hθ_def k]
    calc ‖u_out (k + 1)‖ ≤ C_u / Real.sqrt (θ k) := hnu
      _ = (ε / 2) * ((2 * C_u / ε) / Real.sqrt (θ k)) := by field_simp [hε_pos.ne']
  obtain ⟨K, htwo, hsum⟩ := bilevel_core_complexity C A B X Y hθ₀ hγ hω_pos hω_lt hε_pos hε_le
    x_out y_out u_out v_out w level θ x_in y_in u_in v_in gC_in r_stop hlevel0 hlevel_step
    hθ_def hw hC_min hinv0 hx_in0 hx_mem hy_mem hgC hopt_x hopt_y hu_step hv_step hdesc_xy hL0
    hstop_sat hstop_min (by norm_num : (0 : ℝ) < 2) hT_nn hu_bound
  refine ⟨K, htwo, ?_⟩
  have hK_step_nn : 0 ≤ K_step := by dsimp only [K_step]; positivity
  have hinv_pos : 1 < 1 / ω := one_lt_one_div hω_pos hω_lt
  have hlogω_pos : 0 < Real.log (1 / ω) := Real.log_pos hinv_pos
  have hlogγ_pos : 0 < Real.log γ := Real.log_pos hγ
  have hlogM_nn : 0 ≤ Real.log (max (2 * ‖u_out 0‖) 1) := Real.log_nonneg (le_max_right _ _)
  have hb_nn : 0 ≤ b := by dsimp only [b]; positivity
  have hc_nn : 0 ≤ c := by dsimp only [c]; positivity
  have hPtot_nn : 0 ≤ P_tot := by dsimp only [P_tot]; positivity
  have h1_eps2 : 1 ≤ 1 / ε ^ 2 := by
    rw [one_le_div (sq_pos_of_pos hε_pos)]
    nlinarith
  have hmax_le : max (γ * T) 1 / ε ^ 2 ≤ max (4 * γ * C_u ^ 2 / θ₀) 1 / ε ^ 4 := by
    have hγT_eq : γ * T = (4 * γ * C_u ^ 2 / θ₀) / ε ^ 2 := by dsimp only [T]; ring
    have h1 : γ * T ≤ max (4 * γ * C_u ^ 2 / θ₀) 1 / ε ^ 2 := by
      rw [hγT_eq]
      exact div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    have h2 : 1 ≤ max (4 * γ * C_u ^ 2 / θ₀) 1 / ε ^ 2 :=
      h1_eps2.trans (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
    have hnum : max (γ * T) 1 ≤ max (4 * γ * C_u ^ 2 / θ₀) 1 / ε ^ 2 := max_le h1 h2
    calc max (γ * T) 1 / ε ^ 2
        ≤ (max (4 * γ * C_u ^ 2 / θ₀) 1 / ε ^ 2) / ε ^ 2 :=
          div_le_div_of_nonneg_right hnum (sq_nonneg _)
      _ = max (4 * γ * C_u ^ 2 / θ₀) 1 / ε ^ 4 := by ring
  have hB0_le : B_0 / ε ^ 3 ≤ B_0 / ε ^ 4 := by
    have h1_eps : 1 ≤ 1 / ε := (one_le_div hε_pos).2 hε_le
    have hB0_nn : 0 ≤ B_0 := by dsimp only [B_0]; positivity
    calc B_0 / ε ^ 3 = (B_0 / ε ^ 3) * 1 := (mul_one _).symm
      _ ≤ (B_0 / ε ^ 3) * (1 / ε) := mul_le_mul_of_nonneg_left h1_eps (by positivity)
      _ = B_0 / ε ^ 4 := by ring
  calc (∑ k ∈ Finset.range (K + 1), (r_stop k + 1 : ℝ))
      ≤ K_step * (B_0 / ε ^ 3 + P_tot * max (γ * T) 1 / ε ^ 2) := hsum
    _ ≤ K_step * (B_0 / ε ^ 4 + P_tot * (max (4 * γ * C_u ^ 2 / θ₀) 1 / ε ^ 4)) := by
        apply mul_le_mul_of_nonneg_left _ hK_step_nn
        refine add_le_add hB0_le ?_
        have heq : P_tot * max (γ * T) 1 / ε ^ 2 = P_tot * (max (γ * T) 1 / ε ^ 2) := by ring
        rw [heq]
        exact mul_le_mul_of_nonneg_left hmax_le hPtot_nn
    _ = C_proj / ε ^ 4 := by dsimp only [C_proj]; ring

/-- Improved total inner iteration complexity $O(1/\varepsilon^3)$ of two-level ADMM under
bounded unprojected outer dual multipliers $\|w_k + \theta_k u_{\mathrm{out},k+1}\| \le W$: for
every $\varepsilon \in (0, 1]$, the adaptive outer loop reaches a two-block
$\varepsilon$-stationary point `(x_out (K + 1), y_out (K + 1), v_out (K + 1))` within at most
$C_{\mathrm{bd}} / \varepsilon^3$ total inner ADMM steps, where $C_{\mathrm{bd}}$ is
independent of $\varepsilon$. -/
theorem biLevelAdmm_complexity_bounded_duals
    {Ex Ey H : Type*}
    [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex] [CompleteSpace Ex]
    [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey] [CompleteSpace Ey]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (C : Ex → ℝ) (A : Ex →L[ℝ] H) (B : Ey →L[ℝ] H) (X : Set Ex) (Y : Set Ey)
    {θ₀ γ ω W C_min L_upper ε : ℝ}
    (hθ₀ : 0 < θ₀) (hγ : 1 < γ) (hω_pos : 0 < ω) (hω_lt : ω < 1)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (x_out : ℕ → Ex) (y_out : ℕ → Ey) (u_out v_out w : ℕ → H) (level : ℕ → ℕ) (θ : ℕ → ℝ)
    (x_in : ℕ → ℕ → Ex) (y_in : ℕ → ℕ → Ey) (u_in v_in : ℕ → ℕ → H) (gC_in : ℕ → ℕ → Ex)
    (r_stop : ℕ → ℕ)
    (hlevel0 : level 0 = 0)
    (hlevel_step : ∀ k, level (k + 1) =
      if ‖u_out (k + 1)‖ ≤ ω * ‖u_out k‖ then level k else level k + 1)
    (hθ_def : ∀ k, θ k = θ₀ * γ ^ level k)
    (hw : ∀ k, ‖w k‖ ≤ W) (hbounded : ∀ k, ‖w k + θ k • u_out (k + 1)‖ ≤ W)
    (hC_min : ∀ x ∈ X, C_min ≤ C x)
    (hinv0 : ∀ k, w k + θ k • u_in k 0 + v_in k 0 = 0)
    (hx_in0 : ∀ k, x_in k 0 ∈ X)
    (hx_mem : ∀ k r, x_in k (r + 1) ∈ X) (hy_mem : ∀ k r, y_in k (r + 1) ∈ Y)
    (hgC : ∀ k r, HasGradientAt C (gC_in k (r + 1)) (x_in k (r + 1)))
    (hopt_x : ∀ k r,
      -(gC_in k (r + 1) + ContinuousLinearMap.adjoint A
        (v_in k r + (2 * θ k) • (A (x_in k (r + 1)) + B (y_in k r) + u_in k r))) ∈
        VariationalAnalysis.innerLimitingNormalCone X (x_in k (r + 1)))
    (hopt_y : ∀ k r,
      -(ContinuousLinearMap.adjoint B
        (v_in k r + (2 * θ k) • (A (x_in k (r + 1)) + B (y_in k (r + 1)) + u_in k r))) ∈
        VariationalAnalysis.innerLimitingNormalCone Y (y_in k (r + 1)))
    (hu_step : ∀ k r,
      u_in k (r + 1) = uUpdate A B (w k) (θ k) (2 * θ k) (x_in k (r + 1)) (y_in k (r + 1))
        (v_in k r))
    (hv_step : ∀ k r,
      v_in k (r + 1) = vUpdate A B (2 * θ k) (x_in k (r + 1)) (y_in k (r + 1))
        (u_in k (r + 1)) (v_in k r))
    (hdesc_xy : ∀ k r,
      threeBlockAugLag C A B (w k) (θ k) (2 * θ k) (x_in k r) (y_in k r) (u_in k r) (v_in k r) -
        threeBlockAugLag C A B (w k) (θ k) (2 * θ k)
          (x_in k (r + 1)) (y_in k (r + 1)) (u_in k r) (v_in k r) ≥
      ((2 * θ k) / 4) * ‖B (y_in k (r + 1)) - B (y_in k r)‖ ^ 2)
    (hL0 : ∀ k,
      threeBlockAugLag C A B (w k) (θ k) (2 * θ k)
        (x_in k 0) (y_in k 0) (u_in k 0) (v_in k 0) ≤ L_upper)
    (hstop_sat : ∀ k, IsThreeBlockAugLagEpsStationary C A B X Y (w k) (θ k) (ε / 2)
      (x_out (k + 1)) (y_out (k + 1)) (u_out (k + 1)) (v_out (k + 1)))
    (hstop_min : ∀ k r, r < r_stop k → ¬ IsThreeBlockAugLagEpsStationary C A B X Y (w k) (θ k)
      (ε / 2) (x_in k (r + 1)) (y_in k (r + 1)) (u_in k (r + 1)) (v_in k (r + 1))) :
    let C_in : ℝ := 1 / (2 * θ₀ ^ 2) + 8 * max (‖B‖ ^ 2) (2 * ‖A‖ ^ 2)
    let L_min : ℝ := C_min - W ^ 2 / (2 * θ₀)
    let K_step : ℝ := 2 + 4 * C_in * θ₀ * max (L_upper - L_min) 0
    let B_0 : ℝ := 1 + (Real.log (max (2 * ‖u_out 0‖) 1) + 1) / Real.log (1 / ω)
    let b : ℝ := 1 + Real.log γ / Real.log (1 / ω)
    let c : ℝ := Real.log γ / Real.log (1 / ω)
    let P_tot : ℝ := b / (γ - 1) + c * γ / (γ - 1) ^ 2 + 1
    let C_bd : ℝ := K_step * (B_0 + P_tot * max (4 * γ * W / θ₀) 1)
    ∃ K : ℕ,
      IsTwoBlockEpsStationary C A B X Y ε (x_out (K + 1)) (y_out (K + 1)) (v_out (K + 1)) ∧
      (∑ k ∈ Finset.range (K + 1), (r_stop k + 1 : ℝ)) ≤ C_bd / ε ^ 3 := by
  intro C_in L_min K_step B_0 b c P_tot C_bd
  have hγ_pos : 0 < γ := by linarith
  have hW_nn : 0 ≤ W := (norm_nonneg (w 0)).trans (hw 0)
  set T : ℝ := 4 * W / (θ₀ * ε)
  have hT_nn : 0 ≤ T := by positivity
  have hu_bound : ∀ k, ‖u_out (k + 1)‖ ≤ (ε / 2) * (T / γ ^ level k) ^ (1 / (1 : ℝ)) := by
    intro k
    have hθ_k : 0 < θ k := by rw [hθ_def k]; positivity
    have hnu := norm_u_le_of_bounded_unprojected_dual hθ_k (hbounded k) (hw k)
    rw [hθ_def k] at hnu
    rw [div_one, Real.rpow_one]
    calc ‖u_out (k + 1)‖ ≤ 2 * W / (θ₀ * γ ^ level k) := hnu
      _ = (ε / 2) * (T / γ ^ level k) := by
          dsimp only [T]; field_simp [hε_pos.ne']; ring
  obtain ⟨K, htwo, hsum⟩ := bilevel_core_complexity C A B X Y hθ₀ hγ hω_pos hω_lt hε_pos hε_le
    x_out y_out u_out v_out w level θ x_in y_in u_in v_in gC_in r_stop hlevel0 hlevel_step
    hθ_def hw hC_min hinv0 hx_in0 hx_mem hy_mem hgC hopt_x hopt_y hu_step hv_step hdesc_xy hL0
    hstop_sat hstop_min (by norm_num : (0 : ℝ) < 1) hT_nn hu_bound
  refine ⟨K, htwo, ?_⟩
  have hK_step_nn : 0 ≤ K_step := by dsimp only [K_step]; positivity
  have hinv_pos : 1 < 1 / ω := one_lt_one_div hω_pos hω_lt
  have hlogω_pos : 0 < Real.log (1 / ω) := Real.log_pos hinv_pos
  have hlogγ_pos : 0 < Real.log γ := Real.log_pos hγ
  have hb_nn : 0 ≤ b := by dsimp only [b]; positivity
  have hc_nn : 0 ≤ c := by dsimp only [c]; positivity
  have hPtot_nn : 0 ≤ P_tot := by dsimp only [P_tot]; positivity
  have h1_eps : 1 ≤ 1 / ε := (one_le_div hε_pos).2 hε_le
  have hmax_le : max (γ * T) 1 / ε ^ 2 ≤ max (4 * γ * W / θ₀) 1 / ε ^ 3 := by
    have hγT_eq : γ * T = (4 * γ * W / θ₀) / ε := by dsimp only [T]; ring
    have h1 : γ * T ≤ max (4 * γ * W / θ₀) 1 / ε := by
      rw [hγT_eq]
      exact div_le_div_of_nonneg_right (le_max_left _ _) hε_pos.le
    have h2 : 1 ≤ max (4 * γ * W / θ₀) 1 / ε :=
      h1_eps.trans (div_le_div_of_nonneg_right (le_max_right _ _) hε_pos.le)
    have hnum : max (γ * T) 1 ≤ max (4 * γ * W / θ₀) 1 / ε := max_le h1 h2
    calc max (γ * T) 1 / ε ^ 2
        ≤ (max (4 * γ * W / θ₀) 1 / ε) / ε ^ 2 :=
          div_le_div_of_nonneg_right hnum (sq_nonneg _)
      _ = max (4 * γ * W / θ₀) 1 / ε ^ 3 := by ring
  have hsum' : ∑ k ∈ Finset.range (K + 1), (r_stop k + 1 : ℝ) ≤
      K_step * (B_0 / ε ^ 3 + P_tot * max (γ * T) 1 / ε ^ 2) := by
    dsimp only [C_in, L_min, K_step, B_0, b, c, P_tot]
    simpa only [one_mul] using hsum
  calc (∑ k ∈ Finset.range (K + 1), (r_stop k + 1 : ℝ))
      ≤ K_step * (B_0 / ε ^ 3 + P_tot * max (γ * T) 1 / ε ^ 2) := hsum'
    _ ≤ K_step * (B_0 / ε ^ 3 + P_tot * (max (4 * γ * W / θ₀) 1 / ε ^ 3)) := by
        apply mul_le_mul_of_nonneg_left _ hK_step_nn
        refine add_le_add (le_refl _) ?_
        have heq : P_tot * max (γ * T) 1 / ε ^ 2 = P_tot * (max (γ * T) 1 / ε ^ 2) := by ring
        rw [heq]
        exact mul_le_mul_of_nonneg_left hmax_le hPtot_nn
    _ = C_bd / ε ^ 3 := by dsimp only [C_bd]; ring

end OuterComplexity

end AugmentedLagrangian

end
