module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dimension and Box-Side Optimization for Behrend-Ruzsa Sphere Shells

This module develops the unconditional elementary dimension and integer box-side optimization
underlying the Behrend (1946) and Ruzsa (1993, §2) convex-shell constructions. Given an ambient
interval bound `N ≥ 1` and a base-expansion digit-separation multiplier `K ≥ 3` (such as
`K = 2 * L + 1` for linear relations of total weight `L`), a `d`-dimensional integer box
`{0, 1, ..., m - 1} ^ d` embeds without carry into `{1, ..., N}` in base `K * m` whenever
`(K * m) ^ d ≤ N`, and its Euclidean norm-squared shells partition the `m ^ d` grid points into at
most `d * (m - 1) ^ 2 + 1` level sets. Balancing `(2 * K) ^ d` against `N ^ (2 / d)` selects an
integer dimension `d` of order `√(log N / log K)` and maximal feasible side length
`m = maxFeasibleSide N K d`, yielding explicit bounds of order `N * exp(-7 * √(log N * log K))`
and `(N / L) * exp(-14 * √(log N * log L))`.

## Main declarations

* Dimension selector: `optShellDim`, `optShellDim_def`, `two_le_optShellDim`,
  `one_le_optShellDim`, `optShellDim_pos`, `optShellDim_zero_left`, `optShellDim_one_left`,
  `optShellDim_zero_right`, `optShellDim_one_right`, `optShellDim_mono_left`,
  `optShellDim_anti_right`, `optShellDim_pow_sq`, `optShellDim_three_pow_sixteen`,
  `optShellDim_five_pow_twentyfive`, `optShellDim_four_pow_nine`, `optShellDim_unbounded_of_two_le`.
* Feasible box sides: `feasibleSides`, `feasibleSides_def`, `mem_feasibleSides`,
  `feasibleSides_subset_Icc`, `zero_mem_feasibleSides`, `feasibleSides_nonempty`,
  `feasibleSides_four_two_two`, `feasibleSides_ten_three_two`, `maxFeasibleSide`,
  `maxFeasibleSide_def`, `maxFeasibleSide_zero_left`, `maxFeasibleSide_le`,
  `maxFeasibleSide_mem_feasibleSides`, `pow_mul_maxFeasibleSide_le`,
  `le_maxFeasibleSide_of_pow_mul_le`, `le_maxFeasibleSide_iff`, `lt_pow_mul_succ_maxFeasibleSide`,
  `maxFeasibleSide_eq_iff`, `maxFeasibleSide_mono_left`, `maxFeasibleSide_anti_right`,
  `maxFeasibleSide_hundred_three_two`, `maxFeasibleSide_thousand_five_two`,
  `maxFeasibleSide_thousand_three_three`.
* Shell counts & exponential factors: `shellNormSqCount`, `shellNormSqCount_def`,
  `one_le_shellNormSqCount`, `shellNormSqCount_pos_real`, `shellNormSqCount_one_right`,
  `shellNormSqCount_zero_left`, `shellNormSqCount_two_three`, `shellNormSqCount_four_six`,
  `shellNormSqCount_le_mul_sq`, `shellNormSqCount_real_le_mul_sq`, `shellPigeonholeQuot`,
  `shellPigeonholeQuot_def`, `shellPigeonholeQuot_eq_div_shellNormSqCount`,
  `shellPigeonholeQuot_nonneg`, `shellPigeonholeQuot_zero_left`, `shellPigeonholeQuot_one_right`,
  `shellPigeonholeQuot_two_three`, `shellPigeonholeQuot_three_three`,
  `pow_sub_two_div_le_shellPigeonholeQuot`, `behrendRuzsaExpFactor`, `behrendRuzsaExpFactor_def`,
  `behrendRuzsaExpFactor_pos`, `behrendRuzsaExpFactor_one_left`, `behrendRuzsaExpFactor_one_right`,
  `behrendRuzsaExpFactor_zero_const`, `behrendRuzsaExpFactor_anti_const`,
  `behrendRuzsaExpFactor_anti_right`, `behrendRuzsaExpFactor_one_eightyone_three`,
  `behrendRuzsaExpFactor_two_sixteen_two`.
* Two-regime quantitative bounds: `one_lt_log_three`, `one_lt_log_of_three_le`, `log_two_lt_one`,
  `two_mul_le_sq_of_two_le`, `small_regime_singleton_bound`, `small_regime_exp_le_one_of_four_le`,
  `small_regime_seven_singleton_bound`, `small_regime_fourteen_singleton_bound`,
  `large_regime_four_lt_sqrt_div`, `large_regime_optShellDim_bounds`,
  `large_regime_log_div_optShellDim_bounds`, `large_regime_maxFeasibleSide_lower_bounds`,
  `large_regime_shell_quotient_bound`, `two_regime_behrend_ruzsa_bound`,
  `exists_shell_dim_side_behrend_ruzsa`.
* Odd-multiplier bridges & power-saving asymptotics: `two_mul_add_one_le_sq_two_mul`,
  `log_two_mul_add_one_le_two_log_two_mul`, `exp_fourteen_two_mul_le_exp_seven_odd`,
  `two_mul_add_one_le_cube`, `log_two_mul_add_one_le_three_log`, `exp_fourteen_le_exp_seven_odd`,
  `div_mul_exp_fourteen_le_exp_seven_odd`, `behrend_ruzsa_weight_multiplier_bound`,
  `powerSavingThreshold`, `powerSavingThreshold_def`, `one_le_powerSavingThreshold`,
  `powerSavingThreshold_one_right`, `powerSavingThreshold_one_two_two`,
  `powerSavingThreshold_one_two_three`, `rpow_one_sub_le_div_mul_exp`,
  `exists_threshold_rpow_one_sub_le_div_mul_exp`.
* Sharpness obstructions: `pow_pred_maxFeasibleSide_le_rpow`, `fixed_dim_pow_pred_lt_rpow`,
  `maxFeasibleSide_dim_two_le_sqrt`, `maxFeasibleSide_dim_two_lt_rpow_three_quarters`,
  `fixed_dim_shellPigeonholeQuot_lt_rpow`, `deg_base_one_log_div_zero_and_const_dim`.
-/

@[expose] public section

namespace Additive.ConvexShell.DimensionBalance

/-! ### Section 1: Explicit Integer Dimension Selector -/

/-- Explicit integer dimension selector `max 2 ⌊√(log N / log K)⌋₊` balancing per-coordinate
discretization error against base-expansion carry loss in Behrend-Ruzsa sphere constructions. -/
noncomputable def optShellDim (N K : ℕ) : ℕ :=
  max 2 (Nat.floor (Real.sqrt (Real.log (N : ℝ) / Real.log (K : ℝ))))

/-- Definitional unfolding of `optShellDim`. -/
lemma optShellDim_def (N K : ℕ) :
    optShellDim N K = max 2 (Nat.floor (Real.sqrt (Real.log (N : ℝ) / Real.log (K : ℝ)))) :=
  rfl

/-- `optShellDim N K` is always at least `2`. -/
lemma two_le_optShellDim (N K : ℕ) : 2 ≤ optShellDim N K :=
  le_max_left 2 _

/-- `optShellDim N K` is always at least `1`. -/
lemma one_le_optShellDim (N K : ℕ) : 1 ≤ optShellDim N K := by
  have h2 : 2 ≤ optShellDim N K := two_le_optShellDim N K
  omega

/-- `optShellDim N K` is strictly positive for all `N` and `K`. -/
lemma optShellDim_pos (N K : ℕ) : 0 < optShellDim N K := by
  have h2 : 2 ≤ optShellDim N K := two_le_optShellDim N K
  omega

/-- At `N = 0`, `optShellDim 0 K` evaluates to the floor guard `2`. -/
@[scoped simp]
lemma optShellDim_zero_left (K : ℕ) : optShellDim 0 K = 2 := by
  rw [optShellDim_def]
  simp only [Nat.cast_zero, Real.log_zero, zero_div, Real.sqrt_zero, Nat.floor_zero]
  omega

/-- At `N = 1`, `Real.log 1 = 0`, so `optShellDim 1 K` evaluates to `2`. -/
@[scoped simp]
lemma optShellDim_one_left (K : ℕ) : optShellDim 1 K = 2 := by
  rw [optShellDim_def]
  simp only [Nat.cast_one, Real.log_one, zero_div, Real.sqrt_zero, Nat.floor_zero]
  omega

/-- At `K = 0`, `Real.log 0 = 0`, so `optShellDim N 0` evaluates to `2`. -/
@[scoped simp]
lemma optShellDim_zero_right (N : ℕ) : optShellDim N 0 = 2 := by
  rw [optShellDim_def]
  simp only [Nat.cast_zero, Real.log_zero, div_zero, Real.sqrt_zero, Nat.floor_zero]
  omega

/-- At `K = 1`, `Real.log 1 = 0`, so `optShellDim N 1` collapses to `2` for every `N`. -/
@[scoped simp]
lemma optShellDim_one_right (N : ℕ) : optShellDim N 1 = 2 := by
  rw [optShellDim_def]
  simp only [Nat.cast_one, Real.log_one, div_zero, Real.sqrt_zero, Nat.floor_zero]
  omega

/-- `optShellDim N K` is monotone in the ambient interval size `N` for every `K : ℕ`. -/
lemma optShellDim_mono_left {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) (K : ℕ) :
    optShellDim N₁ K ≤ optShellDim N₂ K := by
  rcases eq_or_ne N₁ 0 with rfl | hN₁_ne
  · rw [optShellDim_zero_left]
    exact two_le_optShellDim N₂ K
  · rcases lt_trichotomy K 1 with hK0 | rfl | hK2
    · have hK_eq : K = 0 := by omega
      rw [hK_eq, optShellDim_zero_right, optShellDim_zero_right]
    · rw [optShellDim_one_right, optShellDim_one_right]
    · have hN₁_pos : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN₁_ne
      have hN_cast : (N₁ : ℝ) ≤ (N₂ : ℝ) := by exact_mod_cast hN
      have hK_gt : (1 : ℝ) < (K : ℝ) := by exact_mod_cast hK2
      have hlogK_pos : 0 < Real.log (K : ℝ) := Real.log_pos hK_gt
      have hdiv_le :
          Real.log (N₁ : ℝ) / Real.log (K : ℝ) ≤ Real.log (N₂ : ℝ) / Real.log (K : ℝ) :=
        div_le_div_of_nonneg_right (Real.log_le_log hN₁_pos hN_cast) (le_of_lt hlogK_pos)
      exact max_le_max_left 2 (Nat.floor_mono (Real.sqrt_le_sqrt hdiv_le))

/-- `optShellDim N K` is antitone in the multiplier `K` across `2 ≤ K₁ ≤ K₂`. -/
lemma optShellDim_anti_right {K₁ K₂ : ℕ} (hK₁ : 2 ≤ K₁) (hK : K₁ ≤ K₂) (N : ℕ) :
    optShellDim N K₂ ≤ optShellDim N K₁ := by
  rcases le_or_gt N 1 with hN1 | hN2
  · rcases eq_or_ne N 0 with rfl | hN_ne
    · rw [optShellDim_zero_left, optShellDim_zero_left]
    · have hN_eq : N = 1 := by omega
      rw [hN_eq, optShellDim_one_left, optShellDim_one_left]
  · have hN_gt : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN2
    have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) := le_of_lt (Real.log_pos hN_gt)
    have hK₁_gt : (1 : ℝ) < (K₁ : ℝ) := by
      have h2 : (2 : ℝ) ≤ (K₁ : ℝ) := by exact_mod_cast hK₁
      linarith
    have hlogK₁_pos : 0 < Real.log (K₁ : ℝ) := Real.log_pos hK₁_gt
    have hK_cast : (K₁ : ℝ) ≤ (K₂ : ℝ) := by exact_mod_cast hK
    have hlogK_le : Real.log (K₁ : ℝ) ≤ Real.log (K₂ : ℝ) :=
      Real.log_le_log (by positivity) hK_cast
    have hdiv_le :
        Real.log (N : ℝ) / Real.log (K₂ : ℝ) ≤ Real.log (N : ℝ) / Real.log (K₁ : ℝ) :=
      div_le_div_of_nonneg_left hlogN_nonneg hlogK₁_pos hlogK_le
    exact max_le_max_left 2 (Nat.floor_mono (Real.sqrt_le_sqrt hdiv_le))

/-- Exact evaluation of `optShellDim` on square-exponent powers `K ^ (r ^ 2)` for `K ≥ 2`. -/
theorem optShellDim_pow_sq {K : ℕ} (hK : 2 ≤ K) (r : ℕ) :
    optShellDim (K ^ (r ^ 2)) K = max 2 r := by
  have hK_gt : (1 : ℝ) < (K : ℝ) := by
    have h2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  have hlogK_ne : Real.log (K : ℝ) ≠ 0 := ne_of_gt (Real.log_pos hK_gt)
  rw [optShellDim_def]
  have hcast : ((K ^ (r ^ 2) : ℕ) : ℝ) = (K : ℝ) ^ (r ^ 2) := Nat.cast_pow K (r ^ 2)
  have hdiv : Real.log ((K ^ (r ^ 2) : ℕ) : ℝ) / Real.log (K : ℝ) = (r : ℝ) ^ 2 := by
    rw [hcast, Real.log_pow, mul_div_cancel_right₀ _ hlogK_ne]
    push_cast
    ring
  rw [hdiv, Real.sqrt_sq (Nat.cast_nonneg r), Nat.floor_natCast]

/-- Concrete evaluation `optShellDim (3 ^ 16) 3 = 4`. -/
theorem optShellDim_three_pow_sixteen : optShellDim (3 ^ 16) 3 = 4 := by
  have h16 : (16 : ℕ) = 4 ^ 2 := by norm_num
  rw [h16, optShellDim_pow_sq (by norm_num) 4]
  omega

/-- Concrete evaluation `optShellDim (5 ^ 25) 5 = 5`. -/
theorem optShellDim_five_pow_twentyfive : optShellDim (5 ^ 25) 5 = 5 := by
  have h25 : (25 : ℕ) = 5 ^ 2 := by norm_num
  rw [h25, optShellDim_pow_sq (by norm_num) 5]
  omega

/-- Concrete evaluation `optShellDim (4 ^ 9) 4 = 3`. -/
theorem optShellDim_four_pow_nine : optShellDim (4 ^ 9) 4 = 3 := by
  have h9 : (9 : ℕ) = 3 ^ 2 := by norm_num
  rw [h9, optShellDim_pow_sq (by norm_num) 3]
  omega

/-- For every base multiplier `K ≥ 2`, `optShellDim N K` grows without bound as `N → ∞`. -/
theorem optShellDim_unbounded_of_two_le {K : ℕ} (hK : 2 ≤ K) (B : ℕ) :
    ∃ N : ℕ, B ≤ optShellDim N K := by
  refine ⟨K ^ (B ^ 2), ?_⟩
  rw [optShellDim_pow_sq hK B]
  exact le_max_right 2 B

/-! ### Section 2: Feasible Box Sides and Maximal Feasible Side Selector -/

/-- Finite set of non-negative integer box side lengths `m ≤ N` satisfying `(K * m) ^ d ≤ N`. -/
def feasibleSides (N K d : ℕ) : Finset ℕ :=
  (Finset.Icc 0 N).filter fun m ↦ (K * m) ^ d ≤ N

/-- Definitional unfolding of `feasibleSides`. -/
lemma feasibleSides_def (N K d : ℕ) :
    feasibleSides N K d = (Finset.Icc 0 N).filter fun m ↦ (K * m) ^ d ≤ N :=
  rfl

/-- Membership in `feasibleSides N K d` holds iff `m ≤ N` and `(K * m) ^ d ≤ N`. -/
@[scoped simp]
lemma mem_feasibleSides {N K d m : ℕ} :
    m ∈ feasibleSides N K d ↔ m ≤ N ∧ (K * m) ^ d ≤ N := by
  rw [feasibleSides_def, Finset.mem_filter, Finset.mem_Icc]
  omega

/-- Every element of `feasibleSides N K d` lies in `Finset.Icc 0 N`. -/
lemma feasibleSides_subset_Icc (N K d : ℕ) : feasibleSides N K d ⊆ Finset.Icc 0 N :=
  Finset.filter_subset _ _

/-- For `1 ≤ d` and `1 ≤ N`, `0` belongs to `feasibleSides N K d` since `(K * 0) ^ d = 0 ≤ N`. -/
lemma zero_mem_feasibleSides {N K d : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) :
    0 ∈ feasibleSides N K d := by
  rw [mem_feasibleSides]
  have hd_ne : d ≠ 0 := by omega
  have hzero_pow : (K * 0) ^ d = 0 := by
    rw [mul_zero, zero_pow hd_ne]
  rw [hzero_pow]
  omega

/-- For `1 ≤ d` and `1 ≤ N`, `feasibleSides N K d` is nonempty. -/
lemma feasibleSides_nonempty {N K d : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) :
    (feasibleSides N K d).Nonempty :=
  ⟨0, zero_mem_feasibleSides hd hN⟩

/-- Concrete evaluation `feasibleSides 4 2 2 = {0, 1}`. -/
theorem feasibleSides_four_two_two : feasibleSides 4 2 2 = {0, 1} := by
  ext m
  rw [mem_feasibleSides]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hpow⟩
    have hm_lt : m < 2 := by
      by_contra hge
      have hge2 : 2 ≤ m := not_lt.mp hge
      have h2m : 4 ≤ 2 * m := by omega
      have hsq : 16 ≤ (2 * m) ^ 2 := by nlinarith
      omega
    omega
  · rintro (rfl | rfl)
    · norm_num
    · norm_num

/-- Concrete evaluation `feasibleSides 10 3 2 = {0, 1}`. -/
theorem feasibleSides_ten_three_two : feasibleSides 10 3 2 = {0, 1} := by
  ext m
  rw [mem_feasibleSides]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hpow⟩
    have hm_lt : m < 2 := by
      by_contra hge
      have hge2 : 2 ≤ m := not_lt.mp hge
      have h3m : 6 ≤ 3 * m := by omega
      have hsq : 36 ≤ (3 * m) ^ 2 := by nlinarith
      omega
    omega
  · rintro (rfl | rfl)
    · norm_num
    · norm_num

/-- Maximal integer box side length `m` satisfying `(K * m) ^ d ≤ N`, defined unconditionally via
`Finset.sup id` over `feasibleSides N K d` (with `⊥ = 0` on `ℕ`). -/
def maxFeasibleSide (N K d : ℕ) : ℕ :=
  (feasibleSides N K d).sup id

/-- Definitional unfolding of `maxFeasibleSide`. -/
lemma maxFeasibleSide_def (N K d : ℕ) :
    maxFeasibleSide N K d = (feasibleSides N K d).sup id :=
  rfl

/-- At `N = 0`, `maxFeasibleSide 0 K d = 0`. -/
@[scoped simp]
lemma maxFeasibleSide_zero_left (K d : ℕ) : maxFeasibleSide 0 K d = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [maxFeasibleSide_def]
  refine Finset.sup_le fun m hm ↦ ?_
  exact (mem_feasibleSides.mp hm).1

/-- `maxFeasibleSide N K d` never exceeds `N`. -/
lemma maxFeasibleSide_le (N K d : ℕ) : maxFeasibleSide N K d ≤ N := by
  rw [maxFeasibleSide_def]
  refine Finset.sup_le fun m hm ↦ ?_
  exact (mem_feasibleSides.mp hm).1

/-- When `1 ≤ d` and `1 ≤ N`, the supremum `maxFeasibleSide N K d` is attained in
`feasibleSides N K d`. -/
lemma maxFeasibleSide_mem_feasibleSides {N K d : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) :
    maxFeasibleSide N K d ∈ feasibleSides N K d := by
  obtain ⟨m, hm_mem, hm_eq⟩ :=
    Finset.exists_mem_eq_sup (feasibleSides N K d) (feasibleSides_nonempty hd hN) id
  rw [maxFeasibleSide_def, hm_eq]
  exact hm_mem

/-- **Exact Integer Feasibility**: for `1 ≤ d` and `1 ≤ N`,
`(K * maxFeasibleSide N K d) ^ d ≤ N`. -/
theorem pow_mul_maxFeasibleSide_le {N K d : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) :
    (K * maxFeasibleSide N K d) ^ d ≤ N :=
  (mem_feasibleSides.mp (maxFeasibleSide_mem_feasibleSides hd hN)).2

/-- Any integer `m` with `(K * m) ^ d ≤ N` (under `1 ≤ d` and `1 ≤ K`) satisfies
`m ≤ maxFeasibleSide N K d`. -/
lemma le_maxFeasibleSide_of_pow_mul_le {N K d m : ℕ}
    (hd : 1 ≤ d) (hK : 1 ≤ K) (hpow : (K * m) ^ d ≤ N) :
    m ≤ maxFeasibleSide N K d := by
  have hd_ne : d ≠ 0 := by omega
  have hm_le_Km : m ≤ K * m := Nat.le_mul_of_pos_left m (by omega)
  have hm_le_N : m ≤ N := le_trans hm_le_Km (le_trans (Nat.le_self_pow hd_ne (K * m)) hpow)
  rw [maxFeasibleSide_def]
  exact Finset.le_sup (f := id) (mem_feasibleSides.mpr ⟨hm_le_N, hpow⟩)

/-- Order characterization of `maxFeasibleSide`: for `1 ≤ d`, `1 ≤ K`, and `1 ≤ N`,
`m ≤ maxFeasibleSide N K d ↔ (K * m) ^ d ≤ N`. -/
theorem le_maxFeasibleSide_iff {N K d m : ℕ}
    (hd : 1 ≤ d) (hK : 1 ≤ K) (hN : 1 ≤ N) :
    m ≤ maxFeasibleSide N K d ↔ (K * m) ^ d ≤ N := by
  constructor
  · intro hm
    have hpow : (K * m) ^ d ≤ (K * maxFeasibleSide N K d) ^ d :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left K hm) d
    exact le_trans hpow (pow_mul_maxFeasibleSide_le hd hN)
  · exact le_maxFeasibleSide_of_pow_mul_le hd hK

/-- **Exact Integer Maximality**: for `1 ≤ d`, `1 ≤ K`, and `1 ≤ N`, incrementing
`maxFeasibleSide N K d` by `1` strictly exceeds the capacity bound `N`. -/
theorem lt_pow_mul_succ_maxFeasibleSide {N K d : ℕ}
    (hd : 1 ≤ d) (hK : 1 ≤ K) (hN : 1 ≤ N) :
    N < (K * (maxFeasibleSide N K d + 1)) ^ d := by
  by_contra hle
  have hle' : (K * (maxFeasibleSide N K d + 1)) ^ d ≤ N := not_lt.mp hle
  have hsucc_le : maxFeasibleSide N K d + 1 ≤ maxFeasibleSide N K d :=
    (le_maxFeasibleSide_iff hd hK hN).mpr hle'
  omega

/-- Uniqueness characterization of `maxFeasibleSide N K d` by two-sided integer power brackets. -/
theorem maxFeasibleSide_eq_iff {N K d m : ℕ}
    (hd : 1 ≤ d) (hK : 1 ≤ K) (hN : 1 ≤ N) :
    maxFeasibleSide N K d = m ↔ (K * m) ^ d ≤ N ∧ N < (K * (m + 1)) ^ d := by
  constructor
  · rintro rfl
    exact ⟨pow_mul_maxFeasibleSide_le hd hN, lt_pow_mul_succ_maxFeasibleSide hd hK hN⟩
  · rintro ⟨hlow, hhigh⟩
    have hm_le : m ≤ maxFeasibleSide N K d := le_maxFeasibleSide_of_pow_mul_le hd hK hlow
    have hlt_succ : maxFeasibleSide N K d < m + 1 := by
      by_contra hge
      have hge' : m + 1 ≤ maxFeasibleSide N K d := not_lt.mp hge
      have hpow_le : (K * (m + 1)) ^ d ≤ N := (le_maxFeasibleSide_iff hd hK hN).mp hge'
      omega
    omega

/-- `maxFeasibleSide N K d` is monotone in `N` for `1 ≤ d`, `1 ≤ K`, and `1 ≤ N₁ ≤ N₂`. -/
lemma maxFeasibleSide_mono_left {N₁ N₂ K d : ℕ}
    (hd : 1 ≤ d) (hK : 1 ≤ K) (hN₁ : 1 ≤ N₁) (hN : N₁ ≤ N₂) :
    maxFeasibleSide N₁ K d ≤ maxFeasibleSide N₂ K d :=
  le_maxFeasibleSide_of_pow_mul_le hd hK (le_trans (pow_mul_maxFeasibleSide_le hd hN₁) hN)

/-- `maxFeasibleSide N K d` is antitone in `K` for `1 ≤ d`, `1 ≤ K₁ ≤ K₂`, and `1 ≤ N`. -/
lemma maxFeasibleSide_anti_right {N K₁ K₂ d : ℕ}
    (hd : 1 ≤ d) (hK₁ : 1 ≤ K₁) (hK : K₁ ≤ K₂) (hN : 1 ≤ N) :
    maxFeasibleSide N K₂ d ≤ maxFeasibleSide N K₁ d := by
  apply le_maxFeasibleSide_of_pow_mul_le hd hK₁
  have hmul : K₁ * maxFeasibleSide N K₂ d ≤ K₂ * maxFeasibleSide N K₂ d :=
    Nat.mul_le_mul_right _ hK
  exact le_trans (Nat.pow_le_pow_left hmul d) (pow_mul_maxFeasibleSide_le hd hN)

/-- Concrete evaluation `maxFeasibleSide 100 3 2 = 3` since `(3 * 3) ^ 2 = 81 ≤ 100 < 144`. -/
theorem maxFeasibleSide_hundred_three_two : maxFeasibleSide 100 3 2 = 3 := by
  rw [maxFeasibleSide_eq_iff (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- Concrete evaluation `maxFeasibleSide 1000 5 2 = 6` since `(5 * 6) ^ 2 = 900 ≤ 1000 < 1225`. -/
theorem maxFeasibleSide_thousand_five_two : maxFeasibleSide 1000 5 2 = 6 := by
  rw [maxFeasibleSide_eq_iff (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- Concrete evaluation `maxFeasibleSide 1000 3 3 = 3` since `(3 * 3) ^ 3 = 729 ≤ 1000 < 1728`. -/
theorem maxFeasibleSide_thousand_three_three : maxFeasibleSide 1000 3 3 = 3 := by
  rw [maxFeasibleSide_eq_iff (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-! ### Section 3: Euclidean Shell Count, Pigeonhole Quotient, and Exponential Factor -/

/-- Exact integer count `d * (m - 1) ^ 2 + 1` of possible squared Euclidean norms `∑ i, x_i ^ 2`
attained on `{0, 1, ..., m - 1} ^ d`. -/
def shellNormSqCount (d m : ℕ) : ℕ :=
  d * (m - 1) ^ 2 + 1

/-- Definitional unfolding of `shellNormSqCount`. -/
lemma shellNormSqCount_def (d m : ℕ) : shellNormSqCount d m = d * (m - 1) ^ 2 + 1 := rfl

/-- `shellNormSqCount d m` is always at least `1`. -/
lemma one_le_shellNormSqCount (d m : ℕ) : 1 ≤ shellNormSqCount d m := by
  rw [shellNormSqCount_def]
  omega

/-- `(shellNormSqCount d m : ℝ)` is strictly positive for all `d` and `m`. -/
lemma shellNormSqCount_pos_real (d m : ℕ) : (0 : ℝ) < (shellNormSqCount d m : ℝ) := by
  have h1 : 1 ≤ shellNormSqCount d m := one_le_shellNormSqCount d m
  exact_mod_cast (by omega : 0 < shellNormSqCount d m)

/-- At `m = 1`, the box `{0} ^ d` has only `1` possible squared Euclidean norm. -/
@[scoped simp]
lemma shellNormSqCount_one_right (d : ℕ) : shellNormSqCount d 1 = 1 := by
  rw [shellNormSqCount_def]
  norm_num

/-- In dimension `d = 0`, `shellNormSqCount 0 m = 1`. -/
@[scoped simp]
lemma shellNormSqCount_zero_left (m : ℕ) : shellNormSqCount 0 m = 1 := by
  rw [shellNormSqCount_def]
  norm_num

/-- Concrete evaluation `shellNormSqCount 2 3 = 9`. -/
theorem shellNormSqCount_two_three : shellNormSqCount 2 3 = 9 := by
  rw [shellNormSqCount_def]
  norm_num

/-- Concrete evaluation `shellNormSqCount 4 6 = 101`. -/
theorem shellNormSqCount_four_six : shellNormSqCount 4 6 = 101 := by
  rw [shellNormSqCount_def]
  norm_num

/-- For `1 ≤ d` and `1 ≤ m`, `shellNormSqCount d m ≤ d * m ^ 2`. -/
lemma shellNormSqCount_le_mul_sq {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) :
    shellNormSqCount d m ≤ d * m ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [shellNormSqCount_def]
  have hsub : k + 1 - 1 = k := by omega
  rw [hsub]
  nlinarith

/-- Real-cast shell-count upper bound: for `1 ≤ d` and `1 ≤ m`,
`(d : ℝ) * ((m - 1 : ℕ) : ℝ) ^ 2 + 1 ≤ (d : ℝ) * (m : ℝ) ^ 2`. -/
lemma shellNormSqCount_real_le_mul_sq {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) :
    (d : ℝ) * ((m - 1 : ℕ) : ℝ) ^ 2 + 1 ≤ (d : ℝ) * (m : ℝ) ^ 2 := by
  have hreal : (shellNormSqCount d m : ℝ) ≤ ((d * m ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast shellNormSqCount_le_mul_sq hd hm
  rw [shellNormSqCount_def] at hreal
  push_cast at hreal
  exact hreal

/-- Pigeonhole lower-bound quotient `m ^ d / (d * (m - 1) ^ 2 + 1)` for the largest constant
squared-norm sphere shell inside `{0, 1, ..., m - 1} ^ d`. -/
noncomputable def shellPigeonholeQuot (d m : ℕ) : ℝ :=
  (m : ℝ) ^ d / ((d : ℝ) * ((m - 1 : ℕ) : ℝ) ^ 2 + 1)

/-- Definitional unfolding of `shellPigeonholeQuot`. -/
lemma shellPigeonholeQuot_def (d m : ℕ) :
    shellPigeonholeQuot d m = (m : ℝ) ^ d / ((d : ℝ) * ((m - 1 : ℕ) : ℝ) ^ 2 + 1) :=
  rfl

/-- `shellPigeonholeQuot d m` equals `(m : ℝ) ^ d / (shellNormSqCount d m : ℝ)`. -/
lemma shellPigeonholeQuot_eq_div_shellNormSqCount (d m : ℕ) :
    shellPigeonholeQuot d m = (m : ℝ) ^ d / (shellNormSqCount d m : ℝ) := by
  rw [shellPigeonholeQuot_def, shellNormSqCount_def]
  push_cast
  rfl

/-- `shellPigeonholeQuot d m` is always non-negative. -/
lemma shellPigeonholeQuot_nonneg (d m : ℕ) : 0 ≤ shellPigeonholeQuot d m := by
  rw [shellPigeonholeQuot_def]
  positivity

/-- In dimension `d = 0`, `shellPigeonholeQuot 0 m = 1`. -/
@[scoped simp]
lemma shellPigeonholeQuot_zero_left (m : ℕ) : shellPigeonholeQuot 0 m = 1 := by
  rw [shellPigeonholeQuot_def]
  norm_num

/-- For side length `m = 1`, `shellPigeonholeQuot d 1 = 1`. -/
@[scoped simp]
lemma shellPigeonholeQuot_one_right (d : ℕ) : shellPigeonholeQuot d 1 = 1 := by
  rw [shellPigeonholeQuot_def]
  norm_num

/-- Concrete evaluation `shellPigeonholeQuot 2 3 = 1`. -/
theorem shellPigeonholeQuot_two_three : shellPigeonholeQuot 2 3 = 1 := by
  rw [shellPigeonholeQuot_def]
  norm_num

/-- Concrete evaluation `shellPigeonholeQuot 3 3 = 27 / 13`. -/
theorem shellPigeonholeQuot_three_three : shellPigeonholeQuot 3 3 = 27 / 13 := by
  rw [shellPigeonholeQuot_def]
  norm_num

/-- For `2 ≤ d` and `1 ≤ m`, `(m : ℝ) ^ (d - 2) / (d : ℝ) ≤ shellPigeonholeQuot d m`. -/
lemma pow_sub_two_div_le_shellPigeonholeQuot {d m : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m) :
    (m : ℝ) ^ (d - 2) / (d : ℝ) ≤ shellPigeonholeQuot d m := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hden_le : (d : ℝ) * ((m - 1 : ℕ) : ℝ) ^ 2 + 1 ≤ (d : ℝ) * (m : ℝ) ^ 2 :=
    shellNormSqCount_real_le_mul_sq (by omega) hm
  have hpow_split : (m : ℝ) ^ d = (m : ℝ) ^ (d - 2) * (m : ℝ) ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel hd]
  have hquot_eq : (m : ℝ) ^ (d - 2) / (d : ℝ) = (m : ℝ) ^ d / ((d : ℝ) * (m : ℝ) ^ 2) := by
    rw [hpow_split]
    have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
    have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
    field_simp [hd_ne, hm_ne]
  rw [hquot_eq, shellPigeonholeQuot_def]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le

/-- Subexponential Behrend-Ruzsa density factor `exp(-c * √(log N * log M))`. -/
noncomputable def behrendRuzsaExpFactor (c : ℝ) (N M : ℕ) : ℝ :=
  Real.exp (-c * Real.sqrt (Real.log (N : ℝ) * Real.log (M : ℝ)))

/-- Definitional unfolding of `behrendRuzsaExpFactor`. -/
lemma behrendRuzsaExpFactor_def (c : ℝ) (N M : ℕ) :
    behrendRuzsaExpFactor c N M =
      Real.exp (-c * Real.sqrt (Real.log (N : ℝ) * Real.log (M : ℝ))) :=
  rfl

/-- `behrendRuzsaExpFactor c N M` is strictly positive for all parameters. -/
lemma behrendRuzsaExpFactor_pos (c : ℝ) (N M : ℕ) : 0 < behrendRuzsaExpFactor c N M :=
  Real.exp_pos _

/-- At `N = 1`, `behrendRuzsaExpFactor c 1 M = 1`. -/
@[scoped simp]
lemma behrendRuzsaExpFactor_one_left (c : ℝ) (M : ℕ) : behrendRuzsaExpFactor c 1 M = 1 := by
  rw [behrendRuzsaExpFactor_def]
  simp only [Nat.cast_one, Real.log_one, zero_mul, Real.sqrt_zero, mul_zero, Real.exp_zero]

/-- At `M = 1`, `behrendRuzsaExpFactor c N 1 = 1`. -/
@[scoped simp]
lemma behrendRuzsaExpFactor_one_right (c : ℝ) (N : ℕ) : behrendRuzsaExpFactor c N 1 = 1 := by
  rw [behrendRuzsaExpFactor_def]
  simp only [Nat.cast_one, Real.log_one, mul_zero, Real.sqrt_zero, Real.exp_zero]

/-- At exponent multiplier `c = 0`, `behrendRuzsaExpFactor 0 N M = 1`. -/
@[scoped simp]
lemma behrendRuzsaExpFactor_zero_const (N M : ℕ) : behrendRuzsaExpFactor 0 N M = 1 := by
  rw [behrendRuzsaExpFactor_def]
  simp only [neg_zero, zero_mul, Real.exp_zero]

/-- `behrendRuzsaExpFactor c N M` is antitone in the constant `c`. -/
lemma behrendRuzsaExpFactor_anti_const {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) (N M : ℕ) :
    behrendRuzsaExpFactor c₂ N M ≤ behrendRuzsaExpFactor c₁ N M := by
  rw [behrendRuzsaExpFactor_def, behrendRuzsaExpFactor_def]
  apply Real.exp_le_exp.mpr
  have hsqrt : 0 ≤ Real.sqrt (Real.log (N : ℝ) * Real.log (M : ℝ)) := Real.sqrt_nonneg _
  nlinarith

/-- `behrendRuzsaExpFactor c N M` is antitone in `M` for `0 ≤ c`, `1 ≤ N`, and `1 ≤ M₁ ≤ M₂`. -/
lemma behrendRuzsaExpFactor_anti_right {c : ℝ} {N M₁ M₂ : ℕ}
    (hc : 0 ≤ c) (hN : 1 ≤ N) (hM₁ : 1 ≤ M₁) (hM : M₁ ≤ M₂) :
    behrendRuzsaExpFactor c N M₂ ≤ behrendRuzsaExpFactor c N M₁ := by
  rw [behrendRuzsaExpFactor_def, behrendRuzsaExpFactor_def]
  apply Real.exp_le_exp.mpr
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hM1_pos : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (by omega : 0 < M₁)
  have hM_cast : (M₁ : ℝ) ≤ (M₂ : ℝ) := by exact_mod_cast hM
  have hprod :
      Real.log (N : ℝ) * Real.log (M₁ : ℝ) ≤ Real.log (N : ℝ) * Real.log (M₂ : ℝ) :=
    mul_le_mul_of_nonneg_left (Real.log_le_log hM1_pos hM_cast) hlogN
  have hsqrt := Real.sqrt_le_sqrt hprod
  nlinarith

/-- Algebraic evaluation of `behrendRuzsaExpFactor k (M ^ 4) M` for `2 ≤ M` and integer `k`. -/
private lemma behrendRuzsaExpFactor_pow_four {M : ℕ} (hM : 2 ≤ M) (k : ℕ) :
    behrendRuzsaExpFactor (k : ℝ) (M ^ 4) M = ((M : ℝ) ^ (2 * k))⁻¹ := by
  rw [behrendRuzsaExpFactor_def]
  have hM_gt1 : (1 : ℝ) < (M : ℝ) := by
    have h2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (M : ℝ) := Real.log_pos hM_gt1
  rw [Nat.cast_pow, Real.log_pow]
  have hsq :
      ((4 : ℕ) : ℝ) * Real.log (M : ℝ) * Real.log (M : ℝ) = (2 * Real.log (M : ℝ)) ^ 2 := by
    push_cast
    ring
  rw [hsq, Real.sqrt_sq (by positivity)]
  have hexp_arg : -(k : ℝ) * (2 * Real.log (M : ℝ)) = -(((2 * k : ℕ) : ℝ) * Real.log (M : ℝ)) := by
    push_cast
    ring
  rw [hexp_arg, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hM_pos]

/-- Concrete exact rational evaluation `behrendRuzsaExpFactor 1 81 3 = 1 / 9`. -/
theorem behrendRuzsaExpFactor_one_eightyone_three :
    behrendRuzsaExpFactor 1 81 3 = 1 / 9 := by
  have h := behrendRuzsaExpFactor_pow_four (M := 3) (by norm_num) 1
  norm_num at h ⊢
  exact h

/-- Concrete exact rational evaluation `behrendRuzsaExpFactor 2 16 2 = 1 / 16`. -/
theorem behrendRuzsaExpFactor_two_sixteen_two :
    behrendRuzsaExpFactor 2 16 2 = 1 / 16 := by
  have h := behrendRuzsaExpFactor_pow_four (M := 2) (by norm_num) 2
  norm_num at h ⊢
  exact h

/-! ### Section 4: Elementary Two-Regime Quantitative Lower Bound -/

/-- Since `exp 1 < 2.7182818286 < 3`, `1 < Real.log 3`. -/
theorem one_lt_log_three : (1 : ℝ) < Real.log (3 : ℝ) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 3)]
  linarith [Real.exp_one_lt_d9]

/-- For every integer `K ≥ 3`, `(1 : ℝ) < Real.log (K : ℝ)`. -/
theorem one_lt_log_of_three_le {K : ℕ} (hK : 3 ≤ K) : (1 : ℝ) < Real.log (K : ℝ) := by
  have h3_le : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  exact lt_of_lt_of_le one_lt_log_three (Real.log_le_log (by norm_num : (0 : ℝ) < 3) h3_le)

/-- Contrast at `K = 2`: `Real.log (2 : ℝ) < 1` because `2 = 1 + 1 < exp 1`, showing that `3 ≤ K`
is the sharp integer threshold for `1 < Real.log (K : ℝ)`. -/
theorem log_two_lt_one : Real.log (2 : ℝ) < 1 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 2)]
  have hlt : (1 : ℝ) + 1 < Real.exp 1 := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
  linarith

/-- Quadratic dominance `2 * (K : ℝ) ≤ (K : ℝ) ^ 2` for every integer `K ≥ 2`. -/
lemma two_mul_le_sq_of_two_le {K : ℕ} (hK : 2 ≤ K) : 2 * (K : ℝ) ≤ (K : ℝ) ^ 2 := by
  have hK_real : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  nlinarith

/-- **Small-`N` Singleton Bound**: if `1 ≤ N`, `3 ≤ K`, and `Real.log N ≤ 16 * Real.log K`, then
`(N : ℝ) * Real.exp (-4 * Real.sqrt (Real.log N * Real.log K)) ≤ 1`. -/
theorem small_regime_singleton_bound {N K : ℕ}
    (hN : 1 ≤ N) (hK : 3 ≤ K) (hlog : Real.log (N : ℝ) ≤ 16 * Real.log (K : ℝ)) :
    (N : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (N : ℝ) * Real.log (K : ℝ))) ≤ 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hlogK_pos : 0 < Real.log (K : ℝ) := lt_trans zero_lt_one (one_lt_log_of_three_le hK)
  have hsq_le : (Real.log (N : ℝ)) ^ 2 ≤ (4 : ℝ) ^ 2 * (Real.log (N : ℝ) * Real.log (K : ℝ)) := by
    nlinarith
  have hsqrt_le : Real.log (N : ℝ) ≤ 4 * Real.sqrt (Real.log (N : ℝ) * Real.log (K : ℝ)) := by
    calc
      Real.log (N : ℝ) = Real.sqrt ((Real.log (N : ℝ)) ^ 2) := (Real.sqrt_sq hlogN_nonneg).symm
      _ ≤ Real.sqrt ((4 : ℝ) ^ 2 * (Real.log (N : ℝ) * Real.log (K : ℝ))) :=
        Real.sqrt_le_sqrt hsq_le
      _ = Real.sqrt ((4 : ℝ) ^ 2) * Real.sqrt (Real.log (N : ℝ) * Real.log (K : ℝ)) :=
        Real.sqrt_mul (by norm_num) _
      _ = 4 * Real.sqrt (Real.log (N : ℝ) * Real.log (K : ℝ)) := by
        rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
  have hexp_le :
      Real.exp (Real.log (N : ℝ) + (-4 * Real.sqrt (Real.log (N : ℝ) * Real.log (K : ℝ)))) ≤
        Real.exp 0 :=
    Real.exp_le_exp.mpr (by linarith)
  rw [Real.exp_add, Real.exp_log hN_pos, Real.exp_zero] at hexp_le
  exact hexp_le

/-- Monotonicity extension of `small_regime_singleton_bound` to any exponent multiplier `c ≥ 4`. -/
theorem small_regime_exp_le_one_of_four_le (c : ℝ) {N K : ℕ}
    (hc : 4 ≤ c) (hN : 1 ≤ N) (hK : 3 ≤ K)
    (hlog : Real.log (N : ℝ) ≤ 16 * Real.log (K : ℝ)) :
    (N : ℝ) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ) * Real.log (K : ℝ))) ≤ 1 := by
  have hfac : behrendRuzsaExpFactor c N K ≤ behrendRuzsaExpFactor 4 N K :=
    behrendRuzsaExpFactor_anti_const hc N K
  rw [behrendRuzsaExpFactor_def, behrendRuzsaExpFactor_def] at hfac
  exact le_trans (mul_le_mul_of_nonneg_left hfac (Nat.cast_nonneg N))
    (small_regime_singleton_bound hN hK hlog)

/-- Small-`N` singleton bound at exponent constant `-7`. -/
theorem small_regime_seven_singleton_bound {N K : ℕ}
    (hN : 1 ≤ N) (hK : 3 ≤ K) (hlog : Real.log (N : ℝ) ≤ 16 * Real.log (K : ℝ)) :
    (N : ℝ) * Real.exp (-7 * Real.sqrt (Real.log (N : ℝ) * Real.log (K : ℝ))) ≤ 1 :=
  small_regime_exp_le_one_of_four_le 7 (by norm_num) hN hK hlog

/-- Small-`N` singleton bound at exponent constant `-14`. -/
theorem small_regime_fourteen_singleton_bound {N K : ℕ}
    (hN : 1 ≤ N) (hK : 3 ≤ K) (hlog : Real.log (N : ℝ) ≤ 16 * Real.log (K : ℝ)) :
    (N : ℝ) * Real.exp (-14 * Real.sqrt (Real.log (N : ℝ) * Real.log (K : ℝ)) ) ≤ 1 :=
  small_regime_exp_le_one_of_four_le 14 (by norm_num) hN hK hlog

/-- In the large-`N` regime `16 * Real.log K < Real.log N` with `3 ≤ K`, the continuous optimal
dimension parameter `t = √(log N / log K)` strictly exceeds `4`. -/
theorem large_regime_four_lt_sqrt_div {N K : ℕ}
    (hK : 3 ≤ K) (hlarge : 16 * Real.log (K : ℝ) < Real.log (N : ℝ)) :
    (4 : ℝ) < Real.sqrt (Real.log (N : ℝ) / Real.log (K : ℝ)) := by
  have hlogK_pos : 0 < Real.log (K : ℝ) := lt_trans zero_lt_one (one_lt_log_of_three_le hK)
  have hdiv_gt : (16 : ℝ) < Real.log (N : ℝ) / Real.log (K : ℝ) :=
    (lt_div_iff₀ hlogK_pos).mpr hlarge
  have h4_eq : (4 : ℝ) = Real.sqrt 16 := by
    have h16 : (16 : ℝ) = (4 : ℝ) ^ 2 := by norm_num
    rw [h16, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
  rw [h4_eq]
  exact Real.sqrt_lt_sqrt (by norm_num) hdiv_gt

/-- **Large-`N` Optimal Dimension Brackets**: when `3 ≤ K` and `16 * Real.log K < Real.log N`,
`d = optShellDim N K` satisfies `4 ≤ d`, `(d : ℝ) ≤ t < (d : ℝ) + 1`, and `t / 2 < (d : ℝ)` for
`t = √(log N / log K)`. -/
theorem large_regime_optShellDim_bounds {N K : ℕ}
    (hK : 3 ≤ K) (hlarge : 16 * Real.log (K : ℝ) < Real.log (N : ℝ)) :
    4 ≤ optShellDim N K ∧
      (optShellDim N K : ℝ) ≤ Real.sqrt (Real.log (N : ℝ) / Real.log (K : ℝ)) ∧
      Real.sqrt (Real.log (N : ℝ) / Real.log (K : ℝ)) < (optShellDim N K : ℝ) + 1 ∧
      Real.sqrt (Real.log (N : ℝ) / Real.log (K : ℝ)) / 2 < (optShellDim N K : ℝ) := by
  set t : ℝ := Real.sqrt (Real.log (N : ℝ) / Real.log (K : ℝ))
  have ht4 : (4 : ℝ) < t := large_regime_four_lt_sqrt_div hK hlarge
  have ht_nonneg : 0 ≤ t := by positivity
  have hfloor4 : 4 ≤ Nat.floor t := (Nat.le_floor_iff ht_nonneg).mpr (le_of_lt ht4)
  have hd_eq : optShellDim N K = Nat.floor t := by
    rw [optShellDim_def]
    exact max_eq_right (by omega : 2 ≤ Nat.floor t)
  have hd4 : 4 ≤ optShellDim N K := by omega
  have hd_le_t : (optShellDim N K : ℝ) ≤ t := hd_eq ▸ Nat.floor_le ht_nonneg
  have ht_lt_succ : t < (optShellDim N K : ℝ) + 1 := hd_eq ▸ Nat.lt_floor_add_one t
  have hd4_real : (4 : ℝ) ≤ (optShellDim N K : ℝ) := by exact_mod_cast hd4
  exact ⟨hd4, hd_le_t, ht_lt_succ, by linarith⟩

/-- Algebraic identity relating `√(log N / log K)` and `√(log N * log K)` for positive logs. -/
private lemma sqrt_div_log_identities {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (a / b) * b = Real.sqrt (a * b) ∧
      a / Real.sqrt (a / b) = Real.sqrt (a * b) := by
  have hb_ne : b ≠ 0 := ne_of_gt hb
  have hprod1 : Real.sqrt (a / b) * b = Real.sqrt (a * b) := by
    have hb_sq : b = Real.sqrt (b ^ 2) := (Real.sqrt_sq (le_of_lt hb)).symm
    calc
      Real.sqrt (a / b) * b = Real.sqrt (a / b) * Real.sqrt (b ^ 2) := by rw [← hb_sq]
      _ = Real.sqrt ((a / b) * b ^ 2) := (Real.sqrt_mul (by positivity) (b ^ 2)).symm
      _ = Real.sqrt (a * b) := by
        congr 1
        field_simp [hb_ne]
  have hprod2 : Real.sqrt (a / b) * Real.sqrt (a * b) = a := by
    calc
      Real.sqrt (a / b) * Real.sqrt (a * b) = Real.sqrt ((a / b) * (a * b)) :=
        (Real.sqrt_mul (by positivity) (a * b)).symm
      _ = Real.sqrt (a ^ 2) := by
        congr 1
        field_simp [hb_ne]
      _ = a := Real.sqrt_sq (le_of_lt ha)
  have ht_pos : 0 < Real.sqrt (a / b) := Real.sqrt_pos.mpr (div_pos ha hb)
  have hdiv : a / Real.sqrt (a / b) = Real.sqrt (a * b) := by
    rw [div_eq_iff (ne_of_gt ht_pos)]
    linarith [hprod2]
  exact ⟨hprod1, hdiv⟩

/-- **Large-`N` Log-Per-Coordinate Bounds**: when `3 ≤ K` and `16 * Real.log K < Real.log N`,
`Real.log N / d` lies between `√(log N * log K)` (strictly above `4 * Real.log K`) and
`2 * √(log N * log K)`. -/
theorem large_regime_log_div_optShellDim_bounds {N K : ℕ}
    (hK : 3 ≤ K) (hlarge : 16 * Real.log (K : ℝ) < Real.log (N : ℝ)) :
    Real.sqrt (Real.log (N : ℝ) * Real.log (K : ℝ)) ≤
        Real.log (N : ℝ) / (optShellDim N K : ℝ) ∧
      4 * Real.log (K : ℝ) < Real.log (N : ℝ) / (optShellDim N K : ℝ) ∧
      Real.log (N : ℝ) / (optShellDim N K : ℝ) <
        2 * Real.sqrt (Real.log (N : ℝ) * Real.log (K : ℝ)) := by
  have hlogK_pos : 0 < Real.log (K : ℝ) := lt_trans zero_lt_one (one_lt_log_of_three_le hK)
  have hlogN_pos : 0 < Real.log (N : ℝ) := lt_trans (by positivity) hlarge
  obtain ⟨hd4, hd_le_t, _, ht_half⟩ := large_regime_optShellDim_bounds hK hlarge
  obtain ⟨ht_mul_b, ha_div_t⟩ := sqrt_div_log_identities hlogN_pos hlogK_pos
  have ht4 : (4 : ℝ) < Real.sqrt (Real.log (N : ℝ) / Real.log (K : ℝ)) :=
    large_regime_four_lt_sqrt_div hK hlarge
  have hd_pos : (0 : ℝ) < (optShellDim N K : ℝ) := by
    exact_mod_cast (by omega : 0 < optShellDim N K)
  have hlow :
      Real.sqrt (Real.log (N : ℝ) * Real.log (K : ℝ)) ≤
        Real.log (N : ℝ) / (optShellDim N K : ℝ) := by
    rw [← ha_div_t]
    exact div_le_div_of_nonneg_left (le_of_lt hlogN_pos) hd_pos hd_le_t
  have h4b_lt_S : 4 * Real.log (K : ℝ) < Real.sqrt (Real.log (N : ℝ) * Real.log (K : ℝ)) := by
    rw [← ht_mul_b]
    exact mul_lt_mul_of_pos_right ht4 hlogK_pos
  have hhigh :
      Real.log (N : ℝ) / (optShellDim N K : ℝ) <
        2 * Real.sqrt (Real.log (N : ℝ) * Real.log (K : ℝ)) := by
    have hstep :=
      div_lt_div_of_pos_left hlogN_pos (by positivity) ht_half
    have hdiv_half :
        Real.log (N : ℝ) / (Real.sqrt (Real.log (N : ℝ) / Real.log (K : ℝ)) / 2) =
          2 * (Real.log (N : ℝ) / Real.sqrt (Real.log (N : ℝ) / Real.log (K : ℝ))) := by
      ring
    rw [hdiv_half, ha_div_t] at hstep
    exact hstep
  exact ⟨hlow, lt_of_lt_of_le h4b_lt_S hlow, hhigh⟩

/-- **Large-`N` Maximal Box-Side Lower Bounds**: for `1 ≤ N`, `3 ≤ K`, and
`16 * Real.log K < Real.log N`, setting `d = optShellDim N K` and `m = maxFeasibleSide N K d`
yields `27 ≤ m` (in particular `2 ≤ m`) and `exp(log N / d) / (2 * K) < m`. -/
theorem large_regime_maxFeasibleSide_lower_bounds {N K : ℕ}
    (hN : 1 ≤ N) (hK : 3 ≤ K) (hlarge : 16 * Real.log (K : ℝ) < Real.log (N : ℝ)) :
    27 ≤ maxFeasibleSide N K (optShellDim N K) ∧
      Real.exp (Real.log (N : ℝ) / (optShellDim N K : ℝ)) / (2 * (K : ℝ)) <
        (maxFeasibleSide N K (optShellDim N K) : ℝ) := by
  set d : ℕ := optShellDim N K
  set m : ℕ := maxFeasibleSide N K d
  obtain ⟨hd4, _, _, _⟩ := large_regime_optShellDim_bounds hK hlarge
  obtain ⟨_, h4logK, _⟩ := large_regime_log_div_optShellDim_bounds hK hlarge
  change 4 ≤ d at hd4
  change 4 * Real.log (K : ℝ) < Real.log (N : ℝ) / (d : ℝ) at h4logK
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast (by omega : 0 < d))
  have hmax_real : (N : ℝ) < ((K : ℝ) * ((m : ℝ) + 1)) ^ d := by
    exact_mod_cast lt_pow_mul_succ_maxFeasibleSide (by omega : 1 ≤ d) (by omega : 1 ≤ K) hN
  have hexp_pow : (Real.exp (Real.log (N : ℝ) / (d : ℝ))) ^ d = (N : ℝ) := by
    rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hd_ne, Real.exp_log hN_pos]
  have hexp_lt_Km1 : Real.exp (Real.log (N : ℝ) / (d : ℝ)) < (K : ℝ) * ((m : ℝ) + 1) := by
    rw [← hexp_pow] at hmax_real
    by_contra hge
    have hge' : (K : ℝ) * ((m : ℝ) + 1) ≤ Real.exp (Real.log (N : ℝ) / (d : ℝ)) := not_lt.mp hge
    have hpow_ge := pow_le_pow_left₀ (by positivity) hge' d
    linarith
  have hK4_lt : (K : ℝ) ^ (4 : ℕ) < Real.exp (Real.log (N : ℝ) / (d : ℝ)) := by
    have hexp_K4 : Real.exp (4 * Real.log (K : ℝ)) = (K : ℝ) ^ (4 : ℕ) := by
      have h4_eq : 4 * Real.log (K : ℝ) = ((4 : ℕ) : ℝ) * Real.log (K : ℝ) := by norm_num
      rw [h4_eq, Real.exp_nat_mul, Real.exp_log hK_pos]
    rw [← hexp_K4]
    exact Real.exp_lt_exp.mpr h4logK
  have hK3_ge : (27 : ℝ) ≤ (K : ℝ) ^ (3 : ℕ) := by
    have hK3 : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have h27 : (27 : ℝ) = (3 : ℝ) ^ (3 : ℕ) := by norm_num
    exact h27 ▸ pow_le_pow_left₀ (by norm_num) hK3 3
  have h27_lt_m1_real : (27 : ℝ) < ((m + 1 : ℕ) : ℝ) := by
    have h27K_lt : 27 * (K : ℝ) < (K : ℝ) * ((m : ℝ) + 1) :=
      lt_of_le_of_lt (by nlinarith) (lt_trans hK4_lt hexp_lt_Km1)
    push_cast
    nlinarith
  have h27_lt_m1 : 27 < m + 1 := by exact_mod_cast h27_lt_m1_real
  have hm27 : 27 ≤ m := by omega
  have hm1_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hdiv_lt_m : Real.exp (Real.log (N : ℝ) / (d : ℝ)) / (2 * (K : ℝ)) < (m : ℝ) :=
    (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
  exact ⟨hm27, hdiv_lt_m⟩

/-- **Large-`N` Behrend-Ruzsa Shell Quotient Bound**: for `1 ≤ N`, `3 ≤ K`, and
`16 * Real.log K < Real.log N`, setting `d = optShellDim N K` and `m = maxFeasibleSide N K d`
yields `m ^ d / (d * (m - 1) ^ 2 + 1) ≥ N * exp(-7 * √(log N * log K))`. -/
theorem large_regime_shell_quotient_bound {N K : ℕ}
    (hN : 1 ≤ N) (hK : 3 ≤ K) (hlarge : 16 * Real.log (K : ℝ) < Real.log (N : ℝ)) :
    (N : ℝ) * Real.exp (-7 * Real.sqrt (Real.log (N : ℝ) * Real.log (K : ℝ))) ≤
      ((maxFeasibleSide N K (optShellDim N K) : ℝ) ^ optShellDim N K) /
        ((optShellDim N K : ℝ) *
          ((maxFeasibleSide N K (optShellDim N K) - 1 : ℕ) : ℝ) ^ 2 + 1) := by
  set d : ℕ := optShellDim N K
  set m : ℕ := maxFeasibleSide N K d
  set S : ℝ := Real.sqrt (Real.log (N : ℝ) * Real.log (K : ℝ))
  set E : ℝ := Real.exp (Real.log (N : ℝ) / (d : ℝ))
  obtain ⟨hd4, hd_le_t, _, _⟩ := large_regime_optShellDim_bounds hK hlarge
  obtain ⟨_, _, hlog_div_lt_2S⟩ := large_regime_log_div_optShellDim_bounds hK hlarge
  obtain ⟨hm27, hE_div_lt_m⟩ := large_regime_maxFeasibleSide_lower_bounds hN hK hlarge
  change 4 ≤ d at hd4
  change (d : ℝ) ≤ Real.sqrt (Real.log (N : ℝ) / Real.log (K : ℝ)) at hd_le_t
  change Real.log (N : ℝ) / (d : ℝ) < 2 * S at hlog_div_lt_2S
  change 27 ≤ m at hm27
  change E / (2 * (K : ℝ)) < (m : ℝ) at hE_div_lt_m
  have hlogK_gt1 : (1 : ℝ) < Real.log (K : ℝ) := one_lt_log_of_three_le hK
  have hlogK_pos : 0 < Real.log (K : ℝ) := lt_trans zero_lt_one hlogK_gt1
  have hlogN_pos : 0 < Real.log (N : ℝ) := lt_trans (by positivity) hlarge
  obtain ⟨ht_mul_b, _⟩ := sqrt_div_log_identities hlogN_pos hlogK_pos
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
  have hd2 : 2 ≤ d := by omega
  have hm1 : 1 ≤ m := by omega
  have hd_logK : (d : ℝ) * Real.log (K : ℝ) ≤ S := by
    dsimp only [S]
    rw [← ht_mul_b]
    exact mul_le_mul_of_nonneg_right hd_le_t (le_of_lt hlogK_pos)
  -- Step 1: Bound `E ^ 2 ≤ exp (4 * S)` via `log N / d < 2 * S`.
  have hE2_le : E ^ 2 ≤ Real.exp (4 * S) := by
    rw [(Real.exp_nat_mul _ 2).symm]
    apply Real.exp_le_exp.mpr
    push_cast
    linarith
  -- Step 2: Bound `(2 * K) ^ (d - 2) ≤ exp (2 * S)` via `2 * K ≤ K ^ 2` and `d ≤ t`.
  have h2K_pow_le : (2 * (K : ℝ)) ^ (d - 2) ≤ Real.exp (2 * S) := by
    have h2K_sq : 2 * (K : ℝ) ≤ (K : ℝ) ^ 2 := two_mul_le_sq_of_two_le (by omega)
    have h1_le_K : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
    have hpow1 : (2 * (K : ℝ)) ^ (d - 2) ≤ ((K : ℝ) ^ 2) ^ (d - 2) :=
      pow_le_pow_left₀ (by positivity) h2K_sq (d - 2)
    have hpow2 : ((K : ℝ) ^ 2) ^ (d - 2) = (K : ℝ) ^ (2 * (d - 2)) :=
      (pow_mul (K : ℝ) 2 (d - 2)).symm
    have hpow3 : (K : ℝ) ^ (2 * (d - 2)) ≤ (K : ℝ) ^ (2 * d) :=
      pow_le_pow_right₀ h1_le_K (by omega : 2 * (d - 2) ≤ 2 * d)
    have hK2d_exp : (K : ℝ) ^ (2 * d) = Real.exp (((2 * d : ℕ) : ℝ) * Real.log (K : ℝ)) := by
      rw [Real.exp_nat_mul, Real.exp_log hK_pos]
    have h2d_logK_le : ((2 * d : ℕ) : ℝ) * Real.log (K : ℝ) ≤ 2 * S := by
      push_cast
      linarith
    have hexp_le := Real.exp_le_exp.mpr h2d_logK_le
    exact le_trans hpow1 (le_trans (hpow2 ▸ hpow3) (hK2d_exp ▸ hexp_le))
  -- Step 3: Bound `(d : ℝ) ≤ exp S` via `d ≤ exp d` and `1 < log K`.
  have hd_le_expS : (d : ℝ) ≤ Real.exp S := by
    have hd_le_expd : (d : ℝ) ≤ Real.exp (d : ℝ) := by linarith [Real.add_one_le_exp (d : ℝ)]
    have hd_le_S : (d : ℝ) ≤ S := le_trans (by nlinarith) hd_logK
    exact le_trans hd_le_expd (Real.exp_le_exp.mpr hd_le_S)
  -- Step 4: Multiply the three denominator upper bounds into `exp (7 * S)`.
  have hden_prod_le : E ^ 2 * (2 * (K : ℝ)) ^ (d - 2) * (d : ℝ) ≤ Real.exp (7 * S) := by
    have h12 := mul_le_mul hE2_le h2K_pow_le (by positivity) (by positivity)
    have h123 := mul_le_mul h12 hd_le_expS (by positivity) (by positivity)
    have hexp7 : Real.exp (4 * S) * Real.exp (2 * S) * Real.exp S = Real.exp (7 * S) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rwa [hexp7] at h123
  -- Step 5: Assemble the lower bound from `E ^ d = N` and `pow_sub_two_div_le_shellPigeonholeQuot`.
  have hEd_eq_N : E ^ d = (N : ℝ) := by
    rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hd_ne, Real.exp_log hN_pos]
  have hEd_split : E ^ d = E ^ (d - 2) * E ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel hd2]
  have hquot_id :
      (N : ℝ) / (E ^ 2 * (2 * (K : ℝ)) ^ (d - 2) * (d : ℝ)) =
        (E / (2 * (K : ℝ))) ^ (d - 2) / (d : ℝ) := by
    rw [← hEd_eq_N, hEd_split, div_pow]
    have hE_ne : E ≠ 0 := ne_of_gt (Real.exp_pos _)
    have h2K_ne : (2 * (K : ℝ)) ^ (d - 2) ≠ 0 := by positivity
    field_simp [hE_ne, h2K_ne, hd_ne]
  have hexp_neg_eq : (N : ℝ) * Real.exp (-7 * S) = (N : ℝ) / Real.exp (7 * S) := by
    have hneg : -7 * S = -(7 * S) := by ring
    rw [hneg, Real.exp_neg, div_eq_mul_inv]
  have hstep1 := div_le_div_of_nonneg_left (le_of_lt hN_pos) (by positivity) hden_prod_le
  have hstep2 : (E / (2 * (K : ℝ))) ^ (d - 2) / (d : ℝ) ≤ (m : ℝ) ^ (d - 2) / (d : ℝ) :=
    div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (le_of_lt hE_div_lt_m) (d - 2)) (le_of_lt hd_pos)
  rw [← shellPigeonholeQuot_def d m, hexp_neg_eq]
  have hstep23 := le_trans hstep2 (pow_sub_two_div_le_shellPigeonholeQuot hd2 hm1)
  exact le_trans hstep1 (hquot_id ▸ hstep23)

/-- **Unified Two-Regime Behrend-Ruzsa Bound**: unconditionally for every `1 ≤ N` and `3 ≤ K`,
`max 1 (shellPigeonholeQuot d m)` (with `d = optShellDim N K` and `m = maxFeasibleSide N K d`) is
at least `(N : ℝ) * behrendRuzsaExpFactor 7 N K`. -/
theorem two_regime_behrend_ruzsa_bound {N K : ℕ} (hN : 1 ≤ N) (hK : 3 ≤ K) :
    (N : ℝ) * behrendRuzsaExpFactor 7 N K ≤
      max 1 (shellPigeonholeQuot (optShellDim N K) (maxFeasibleSide N K (optShellDim N K))) := by
  rw [behrendRuzsaExpFactor_def]
  rcases le_or_gt (Real.log (N : ℝ)) (16 * Real.log (K : ℝ)) with hsmall | hlarge
  · exact le_trans (small_regime_seven_singleton_bound hN hK hsmall) (le_max_left 1 _)
  · have hq := large_regime_shell_quotient_bound hN hK hlarge
    rw [← shellPigeonholeQuot_def] at hq
    exact le_trans hq (le_max_right 1 _)

/-- Explicit disjunction form of the two-regime Behrend-Ruzsa dimension and box-side balance:
either the singleton bound `1` already dominates `N * exp(-7 * √(log N * log K))`, or
`d = optShellDim N K ≥ 4` and `m = maxFeasibleSide N K d ≥ 27` satisfy both `(K * m) ^ d ≤ N` and
`N * exp(-7 * √(log N * log K)) ≤ shellPigeonholeQuot d m`. -/
theorem exists_shell_dim_side_behrend_ruzsa {N K : ℕ} (hN : 1 ≤ N) (hK : 3 ≤ K) :
    (N : ℝ) * Real.exp (-7 * Real.sqrt (Real.log (N : ℝ) * Real.log (K : ℝ))) ≤ 1 ∨
      (4 ≤ optShellDim N K ∧
        27 ≤ maxFeasibleSide N K (optShellDim N K) ∧
        (K * maxFeasibleSide N K (optShellDim N K)) ^ optShellDim N K ≤ N ∧
        (N : ℝ) * Real.exp (-7 * Real.sqrt (Real.log (N : ℝ) * Real.log (K : ℝ))) ≤
          shellPigeonholeQuot (optShellDim N K) (maxFeasibleSide N K (optShellDim N K))) := by
  rcases le_or_gt (Real.log (N : ℝ)) (16 * Real.log (K : ℝ)) with hsmall | hlarge
  · exact Or.inl (small_regime_seven_singleton_bound hN hK hsmall)
  · right
    obtain ⟨hd4, _, _, _⟩ := large_regime_optShellDim_bounds hK hlarge
    obtain ⟨hm27, _⟩ := large_regime_maxFeasibleSide_lower_bounds hN hK hlarge
    have hfeas := pow_mul_maxFeasibleSide_le (K := K) (one_le_optShellDim N K) hN
    have hquot := large_regime_shell_quotient_bound hN hK hlarge
    rw [← shellPigeonholeQuot_def] at hquot
    exact ⟨hd4, hm27, hfeas, hquot⟩

/-! ### Section 5: Odd-Multiplier Log Bridges (`K = 2 * L + 1`) and Power-Saving Asymptotics -/

/-- Shared helper converting `log A ≤ 4 * log B` into
`-14 * √(log N * log B) ≤ -7 * √(log N * log A)`. -/
private lemma mul_exp_fourteen_le_seven_of_log_le {N A B : ℕ}
    (hN : 1 ≤ N) (hB : 1 ≤ B)
    (hlog_le : Real.log (A : ℝ) ≤ 4 * Real.log (B : ℝ)) :
    (N : ℝ) * Real.exp (-14 * Real.sqrt (Real.log (N : ℝ) * Real.log (B : ℝ))) ≤
      (N : ℝ) * Real.exp (-7 * Real.sqrt (Real.log (N : ℝ) * Real.log (A : ℝ))) := by
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
  apply Real.exp_le_exp.mpr
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hlogB : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg hB1
  have hprod :
      Real.log (N : ℝ) * Real.log (A : ℝ) ≤
        (2 : ℝ) ^ 2 * (Real.log (N : ℝ) * Real.log (B : ℝ)) := by
    nlinarith
  have hsqrt :
      Real.sqrt (Real.log (N : ℝ) * Real.log (A : ℝ)) ≤
        2 * Real.sqrt (Real.log (N : ℝ) * Real.log (B : ℝ)) := by
    calc
      Real.sqrt (Real.log (N : ℝ) * Real.log (A : ℝ))
          ≤ Real.sqrt ((2 : ℝ) ^ 2 * (Real.log (N : ℝ) * Real.log (B : ℝ))) :=
        Real.sqrt_le_sqrt hprod
      _ = Real.sqrt ((2 : ℝ) ^ 2) * Real.sqrt (Real.log (N : ℝ) * Real.log (B : ℝ)) :=
        Real.sqrt_mul (by norm_num) _
      _ = 2 * Real.sqrt (Real.log (N : ℝ) * Real.log (B : ℝ)) := by
        rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  linarith

/-- For every integer `L ≥ 1`, `2 * L + 1 ≤ (2 * L) ^ 2`. -/
lemma two_mul_add_one_le_sq_two_mul {L : ℕ} (hL : 1 ≤ L) : 2 * L + 1 ≤ (2 * L) ^ 2 := by
  nlinarith

/-- Logarithm bridge for `L ≥ 1`: `Real.log (2 * L + 1) ≤ 2 * Real.log (2 * L)`. -/
theorem log_two_mul_add_one_le_two_log_two_mul {L : ℕ} (hL : 1 ≤ L) :
    Real.log ((2 * L + 1 : ℕ) : ℝ) ≤ 2 * Real.log ((2 * L : ℕ) : ℝ) := by
  have hpos : (0 : ℝ) < ((2 * L + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * L + 1)
  have hle_real : ((2 * L + 1 : ℕ) : ℝ) ≤ (((2 * L) ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast two_mul_add_one_le_sq_two_mul hL
  have hlog := Real.log_le_log hpos hle_real
  have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  rw [Nat.cast_pow (2 * L) 2, Real.log_pow, h2] at hlog
  exact hlog

/-- Odd-multiplier exponential bridge for `1 ≤ N` and `1 ≤ L`:
`N * exp(-14 * √(log N * log (2 * L))) ≤ N * exp(-7 * √(log N * log (2 * L + 1)))`. -/
theorem exp_fourteen_two_mul_le_exp_seven_odd {N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L) :
    (N : ℝ) * Real.exp (-14 * Real.sqrt (Real.log (N : ℝ) * Real.log ((2 * L : ℕ) : ℝ))) ≤
      (N : ℝ) * Real.exp (-7 * Real.sqrt (Real.log (N : ℝ) * Real.log ((2 * L + 1 : ℕ) : ℝ))) := by
  have h2L1 : (1 : ℝ) ≤ ((2 * L : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * L)
  have hlog2L : 0 ≤ Real.log ((2 * L : ℕ) : ℝ) := Real.log_nonneg h2L1
  have h4 : Real.log ((2 * L + 1 : ℕ) : ℝ) ≤ 4 * Real.log ((2 * L : ℕ) : ℝ) := by
    linarith [log_two_mul_add_one_le_two_log_two_mul hL]
  exact mul_exp_fourteen_le_seven_of_log_le hN (by omega : 1 ≤ 2 * L) h4

/-- For every integer `L ≥ 2`, `2 * L + 1 ≤ L ^ 3`. -/
lemma two_mul_add_one_le_cube {L : ℕ} (hL : 2 ≤ L) : 2 * L + 1 ≤ L ^ 3 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hL
  have hcube : (k + 2) ^ 3 = k ^ 3 + 6 * k ^ 2 + 12 * k + 8 := by ring
  omega

/-- Logarithm bridge for `L ≥ 2`: `Real.log (2 * L + 1) ≤ 3 * Real.log L`. -/
theorem log_two_mul_add_one_le_three_log {L : ℕ} (hL : 2 ≤ L) :
    Real.log ((2 * L + 1 : ℕ) : ℝ) ≤ 3 * Real.log (L : ℝ) := by
  have hpos : (0 : ℝ) < ((2 * L + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * L + 1)
  have hle_real : ((2 * L + 1 : ℕ) : ℝ) ≤ ((L ^ 3 : ℕ) : ℝ) := by
    exact_mod_cast two_mul_add_one_le_cube hL
  have hlog := Real.log_le_log hpos hle_real
  have h3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
  rw [Nat.cast_pow L 3, Real.log_pow, h3] at hlog
  exact hlog

/-- Odd-multiplier exponential bridge for `1 ≤ N` and `2 ≤ L`:
`N * exp(-14 * √(log N * log L)) ≤ N * exp(-7 * √(log N * log (2 * L + 1)))`. -/
theorem exp_fourteen_le_exp_seven_odd {N L : ℕ} (hN : 1 ≤ N) (hL : 2 ≤ L) :
    (N : ℝ) * Real.exp (-14 * Real.sqrt (Real.log (N : ℝ) * Real.log (L : ℝ))) ≤
      (N : ℝ) * Real.exp (-7 * Real.sqrt (Real.log (N : ℝ) * Real.log ((2 * L + 1 : ℕ) : ℝ))) := by
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
  have hlogL : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg hL1
  have h4 : Real.log ((2 * L + 1 : ℕ) : ℝ) ≤ 4 * Real.log (L : ℝ) := by
    linarith [log_two_mul_add_one_le_three_log hL]
  exact mul_exp_fourteen_le_seven_of_log_le hN (by omega : 1 ≤ L) h4

/-- Dividing by `L ≥ 2` preserves the odd-multiplier lower bound:
`(N / L) * exp(-14 * √(log N * log L)) ≤ N * exp(-7 * √(log N * log (2 * L + 1)))`. -/
theorem div_mul_exp_fourteen_le_exp_seven_odd {N L : ℕ} (hN : 1 ≤ N) (hL : 2 ≤ L) :
    ((N : ℝ) / (L : ℝ)) * Real.exp (-14 * Real.sqrt (Real.log (N : ℝ) * Real.log (L : ℝ))) ≤
      (N : ℝ) * Real.exp (-7 * Real.sqrt (Real.log (N : ℝ) * Real.log ((2 * L + 1 : ℕ) : ℝ))) := by
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
  have hdiv_le : (N : ℝ) / (L : ℝ) ≤ (N : ℝ) := div_le_self (Nat.cast_nonneg N) hL1
  exact le_trans (mul_le_mul_of_nonneg_right hdiv_le (by positivity))
    (exp_fourteen_le_exp_seven_odd hN hL)

/-- **Behrend-Ruzsa Weight-`L` Dimension-Balance Theorem**: for every `1 ≤ N` and `2 ≤ L`,
evaluating the optimal shell parameters at `K = 2 * L + 1 ≥ 5` yields
`(N / L) * behrendRuzsaExpFactor 14 N L ≤ max 1 (shellPigeonholeQuot ...)`. -/
theorem behrend_ruzsa_weight_multiplier_bound {N L : ℕ} (hN : 1 ≤ N) (hL : 2 ≤ L) :
    ((N : ℝ) / (L : ℝ)) * behrendRuzsaExpFactor 14 N L ≤
      max 1
        (shellPigeonholeQuot
          (optShellDim N (2 * L + 1))
          (maxFeasibleSide N (2 * L + 1) (optShellDim N (2 * L + 1)))) := by
  have hmain := two_regime_behrend_ruzsa_bound hN (by omega : 3 ≤ 2 * L + 1)
  rw [behrendRuzsaExpFactor_def] at hmain ⊢
  exact le_trans (div_mul_exp_fourteen_le_exp_seven_odd hN hL) hmain

/-- Explicit threshold `N₀` above which `(N / M) * exp(-C * √(log N * log M))` dominates
`N ^ (1 - ε)`. -/
noncomputable def powerSavingThreshold (C ε : ℝ) (M : ℕ) : ℕ :=
  max 1 (Nat.ceil (Real.exp ((2 * Real.log (M : ℝ)) / ε + (4 * C ^ 2 * Real.log (M : ℝ)) / ε ^ 2)))

/-- Definitional unfolding of `powerSavingThreshold`. -/
lemma powerSavingThreshold_def (C ε : ℝ) (M : ℕ) :
    powerSavingThreshold C ε M =
      max 1
        (Nat.ceil
          (Real.exp ((2 * Real.log (M : ℝ)) / ε + (4 * C ^ 2 * Real.log (M : ℝ)) / ε ^ 2))) :=
  rfl

/-- `powerSavingThreshold C ε M` is always at least `1`. -/
lemma one_le_powerSavingThreshold (C ε : ℝ) (M : ℕ) : 1 ≤ powerSavingThreshold C ε M :=
  le_max_left 1 _

/-- At `M = 1`, `powerSavingThreshold C ε 1 = 1`. -/
@[scoped simp]
lemma powerSavingThreshold_one_right (C ε : ℝ) : powerSavingThreshold C ε 1 = 1 := by
  rw [powerSavingThreshold_def]
  simp only [Nat.cast_one, Real.log_one, mul_zero, zero_div, add_zero, Real.exp_zero, Nat.ceil_one,
    max_self]

/-- Helper evaluation `powerSavingThreshold 1 2 M = M ^ 2` for `M ≥ 1`. -/
private lemma powerSavingThreshold_one_two_eq_sq {M : ℕ} (hM : 1 ≤ M) :
    powerSavingThreshold 1 2 M = M ^ 2 := by
  rw [powerSavingThreshold_def]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hexp_arg :
      (2 * Real.log (M : ℝ)) / 2 + (4 * (1 : ℝ) ^ 2 * Real.log (M : ℝ)) / (2 : ℝ) ^ 2 =
        ((2 : ℕ) : ℝ) * Real.log (M : ℝ) := by
    push_cast
    ring
  rw [hexp_arg, Real.exp_nat_mul, Real.exp_log hM_pos, ← Nat.cast_pow, Nat.ceil_natCast]
  have hsq1 : 1 ≤ M ^ 2 := by nlinarith
  exact max_eq_right hsq1

/-- Concrete non-degenerate evaluation `powerSavingThreshold 1 2 2 = 4`. -/
theorem powerSavingThreshold_one_two_two : powerSavingThreshold 1 2 2 = 4 := by
  rw [powerSavingThreshold_one_two_eq_sq (by norm_num)]
  norm_num

/-- Concrete non-degenerate evaluation `powerSavingThreshold 1 2 3 = 9`. -/
theorem powerSavingThreshold_one_two_three : powerSavingThreshold 1 2 3 = 9 := by
  rw [powerSavingThreshold_one_two_eq_sq (by norm_num)]
  norm_num

/-- **Explicit Subpolynomial / Power-Saving Dominance**: for all `C > 0`, `M ≥ 2`, `ε > 0`, and
every `N ≥ powerSavingThreshold C ε M`,
`(N : ℝ) ^ (1 - ε) ≤ ((N : ℝ) / (M : ℝ)) * Real.exp (-C * √(log N * log M))`. -/
theorem rpow_one_sub_le_div_mul_exp (C ε : ℝ) {N M : ℕ}
    (hC : 0 < C) (hM : 2 ≤ M) (hε : 0 < ε) (hN : powerSavingThreshold C ε M ≤ N) :
    (N : ℝ) ^ (1 - ε) ≤
      ((N : ℝ) / (M : ℝ)) * Real.exp (-C * Real.sqrt (Real.log (N : ℝ) * Real.log (M : ℝ))) := by
  have hN1 : 1 ≤ N := le_trans (one_le_powerSavingThreshold C ε M) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM_gt1 : (1 : ℝ) < (M : ℝ) := by
    have h2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  set b : ℝ := Real.log (M : ℝ)
  set u : ℝ := Real.log (N : ℝ)
  set U₀ : ℝ := (2 * b) / ε + (4 * C ^ 2 * b) / ε ^ 2
  have hb_pos : 0 < b := Real.log_pos hM_gt1
  have hexpU_le : Real.exp U₀ ≤ (N : ℝ) := (Nat.ceil_le).mp (le_trans (le_max_right 1 _) hN)
  have hU_le_u : U₀ ≤ u := by
    have hlog_le := Real.log_le_log (Real.exp_pos U₀) hexpU_le
    rwa [Real.log_exp] at hlog_le
  have hu_nonneg : 0 ≤ u := le_trans (by positivity) hU_le_u
  have hb_le_half : b ≤ (ε / 2) * u := by
    have hterm2_nonneg : 0 ≤ (4 * C ^ 2 * b) / ε ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left (by linarith : (2 * b) / ε ≤ u) (le_of_lt hε)
    have hcancel : ε * ((2 * b) / ε) = 2 * b := mul_div_cancel₀ _ (ne_of_gt hε)
    linarith
  have hsqrt_le_half : C * Real.sqrt (u * b) ≤ (ε / 2) * u := by
    have hterm1_nonneg : 0 ≤ (2 * b) / ε := by positivity
    have hmul : ε ^ 2 * ((4 * C ^ 2 * b) / ε ^ 2) ≤ ε ^ 2 * u :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hcancel : ε ^ 2 * ((4 * C ^ 2 * b) / ε ^ 2) = 4 * C ^ 2 * b :=
      mul_div_cancel₀ _ (pow_ne_zero 2 (ne_of_gt hε))
    have hsq_le : (C * Real.sqrt (u * b)) ^ 2 ≤ ((ε / 2) * u) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith
    have hsqrt_sq := Real.sqrt_le_sqrt hsq_le
    rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hsqrt_sq
    exact hsqrt_sq
  have hlhs_eq : (N : ℝ) ^ (1 - ε) = Real.exp (u * (1 - ε)) := Real.rpow_def_of_pos hN_pos (1 - ε)
  have hrhs_eq :
      ((N : ℝ) / (M : ℝ)) * Real.exp (-C * Real.sqrt (u * b)) =
        Real.exp (u - b - C * Real.sqrt (u * b)) := by
    have hNM : (N : ℝ) / (M : ℝ) = Real.exp (u - b) := by
      rw [Real.exp_sub, Real.exp_log hN_pos, Real.exp_log hM_pos]
    rw [hNM, ← Real.exp_add]
    congr 1
    ring
  rw [hlhs_eq, hrhs_eq]
  exact Real.exp_le_exp.mpr (by linarith)

/-- Existential subpolynomial / power-saving asymptotic packaging `powerSavingThreshold`. -/
theorem exists_threshold_rpow_one_sub_le_div_mul_exp (C ε : ℝ) (M : ℕ)
    (hC : 0 < C) (hM : 2 ≤ M) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      (N : ℝ) ^ (1 - ε) ≤
        ((N : ℝ) / (M : ℝ)) * behrendRuzsaExpFactor C N M := by
  refine ⟨powerSavingThreshold C ε M, one_le_powerSavingThreshold C ε M, fun N hN ↦ ?_⟩
  rw [behrendRuzsaExpFactor_def]
  exact rpow_one_sub_le_div_mul_exp C ε hC hM hε hN

/-! ### Section 6: Sharpness Counterexamples (Fixed Dimension & `K = 1` Degeneracy) -/

/-- **Sharpness Obstruction 1a (Fixed-Dimension Polynomial Shell Cap)**: for any fixed dimension
`d ≥ 1`, multiplier `K ≥ 2`, and `N ≥ 1`, any single sphere shell in `{0, ..., m - 1} ^ d` has
cardinality at most `m ^ (d - 1) ≤ N ^ ((d - 1) / d)`. -/
theorem pow_pred_maxFeasibleSide_le_rpow {N K d : ℕ}
    (hd : 1 ≤ d) (hK : 2 ≤ K) (hN : 1 ≤ N) :
    (maxFeasibleSide N K d : ℝ) ^ (d - 1) ≤ (N : ℝ) ^ (((d - 1 : ℕ) : ℝ) / (d : ℝ)) := by
  set m : ℕ := maxFeasibleSide N K d
  rcases eq_or_ne m 0 with hm0 | hm_ne
  · rw [hm0]
    rcases eq_or_lt_of_le hd with rfl | hd_gt1
    · norm_num
    · have hsub_ne : d - 1 ≠ 0 := by omega
      rw [Nat.cast_zero, zero_pow hsub_ne]
      exact Real.rpow_nonneg (Nat.cast_nonneg N) _
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm_ne
    have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast (by omega : 0 < d))
    have hK_mul : m ≤ K * m := Nat.le_mul_of_pos_left m (by omega)
    have hmd_le_N : (m : ℝ) ^ d ≤ (N : ℝ) := by
      exact_mod_cast le_trans (Nat.pow_le_pow_left hK_mul d) (pow_mul_maxFeasibleSide_le hd hN)
    have hrpow_le := Real.rpow_le_rpow (by positivity) hmd_le_N
      (by positivity : 0 ≤ ((d - 1 : ℕ) : ℝ) / (d : ℝ))
    have hlhs : ((m : ℝ) ^ d) ^ (((d - 1 : ℕ) : ℝ) / (d : ℝ)) = (m : ℝ) ^ (d - 1) := by
      rw [← Real.rpow_natCast (m : ℝ) d, ← Real.rpow_mul (le_of_lt hm_pos),
        mul_div_cancel₀ _ hd_ne, Real.rpow_natCast]
    rwa [hlhs] at hrpow_le

/-- **Sharpness Obstruction 1b (Strict Failure of Subpolynomial Loss at Fixed Dimension `d`)**:
for any fixed `d ≥ 1`, `K ≥ 2`, and every `N ≥ 2`, setting `ε = 1 / (2 * d) > 0` gives
`m ^ (d - 1) < N ^ (1 - 1 / (2 * d))`, so no fixed dimension can achieve `N ^ (1 - ε)` across all
`ε > 0`. -/
theorem fixed_dim_pow_pred_lt_rpow {N K d : ℕ}
    (hd : 1 ≤ d) (hK : 2 ≤ K) (hN : 2 ≤ N) :
    (maxFeasibleSide N K d : ℝ) ^ (d - 1) < (N : ℝ) ^ (1 - 1 / (2 * (d : ℝ))) := by
  have hle := pow_pred_maxFeasibleSide_le_rpow hd hK (by omega : 1 ≤ N)
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
  have hexp_lt : ((d - 1 : ℕ) : ℝ) / (d : ℝ) < 1 - 1 / (2 * (d : ℝ)) := by
    rw [Nat.cast_sub hd]
    push_cast
    have hdiff : (1 - 1 / (2 * (d : ℝ))) - (((d : ℝ) - 1) / (d : ℝ)) = 1 / (2 * (d : ℝ)) := by
      field_simp [hd_ne]
      ring
    have hpos : 0 < 1 / (2 * (d : ℝ)) := by positivity
    linarith
  exact lt_of_le_of_lt hle (Real.rpow_lt_rpow_of_exponent_lt hN_gt1 hexp_lt)

/-- Dimension `d = 2` upper bound: for `2 ≤ K` and `1 ≤ N`, `maxFeasibleSide N K 2 ≤ √N`. -/
theorem maxFeasibleSide_dim_two_le_sqrt {N K : ℕ} (hK : 2 ≤ K) (hN : 1 ≤ N) :
    (maxFeasibleSide N K 2 : ℝ) ≤ Real.sqrt (N : ℝ) := by
  set m : ℕ := maxFeasibleSide N K 2
  have hm_le_Km : m ≤ K * m := Nat.le_mul_of_pos_left m (by omega)
  have hsq_real : (m : ℝ) ^ 2 ≤ (N : ℝ) := by
    exact_mod_cast le_trans (Nat.pow_le_pow_left hm_le_Km 2)
      (pow_mul_maxFeasibleSide_le (by norm_num) hN)
  have hsqrt := Real.sqrt_le_sqrt hsq_real
  rwa [Real.sqrt_sq (Nat.cast_nonneg m)] at hsqrt

/-- Dimension `d = 2` concrete polynomial gap: for `2 ≤ K` and `16 ≤ N`,
`maxFeasibleSide N K 2 ≤ √N < N ^ (3 / 4)`. -/
theorem maxFeasibleSide_dim_two_lt_rpow_three_quarters {N K : ℕ}
    (hK : 2 ≤ K) (hN : 16 ≤ N) :
    (maxFeasibleSide N K 2 : ℝ) < (N : ℝ) ^ ((3 : ℝ) / 4) := by
  have hlt := fixed_dim_pow_pred_lt_rpow (d := 2) (by norm_num) hK (by omega : 2 ≤ N)
  have hpow1 : (maxFeasibleSide N K 2 : ℝ) ^ (2 - 1) = (maxFeasibleSide N K 2 : ℝ) := by norm_num
  have hexp : (1 : ℝ) - 1 / (2 * ((2 : ℕ) : ℝ)) = (3 : ℝ) / 4 := by norm_num
  rwa [hpow1, hexp] at hlt

/-- Fixed-dimension barrier on `shellPigeonholeQuot`: for any fixed `d ≥ 2`, `K ≥ 2`, and `N ≥ 2`,
`shellPigeonholeQuot d (maxFeasibleSide N K d) < N ^ (1 - 1 / (2 * d))`. -/
theorem fixed_dim_shellPigeonholeQuot_lt_rpow {N K d : ℕ}
    (hd : 2 ≤ d) (hK : 2 ≤ K) (hN : 2 ≤ N) :
    shellPigeonholeQuot d (maxFeasibleSide N K d) < (N : ℝ) ^ (1 - 1 / (2 * (d : ℝ))) := by
  set m : ℕ := maxFeasibleSide N K d
  have hq_le_pow : shellPigeonholeQuot d m ≤ (m : ℝ) ^ (d - 1) := by
    rcases eq_or_ne m 0 with hm0 | hm_ne
    · rw [hm0, shellPigeonholeQuot_def]
      have hd_ne : d ≠ 0 := by omega
      rw [Nat.cast_zero, zero_pow hd_ne, zero_div]
      positivity
    · rcases eq_or_ne m 1 with hm1 | hm_ne1
      · rw [hm1, shellPigeonholeQuot_one_right]
        norm_num
      · have hm2 : 2 ≤ m := by omega
        have hm1_le : 1 ≤ m := by omega
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        have hm2_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
        have hden_ge_m : (m : ℝ) ≤ (d : ℝ) * ((m - 1 : ℕ) : ℝ) ^ 2 + 1 := by
          rw [Nat.cast_sub hm1_le]
          push_cast
          have h2_le : 2 * ((m : ℝ) - 1) ^ 2 + 1 ≤ (d : ℝ) * ((m : ℝ) - 1) ^ 2 + 1 := by
            nlinarith [sq_nonneg ((m : ℝ) - 1)]
          nlinarith
        have hpow_split : (m : ℝ) ^ d = (m : ℝ) ^ (d - 1) * (m : ℝ) := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
        have hdiv_m : (m : ℝ) ^ d / (m : ℝ) = (m : ℝ) ^ (d - 1) := by
          rw [hpow_split, mul_div_cancel_right₀ _ (ne_of_gt hm_pos)]
        rw [shellPigeonholeQuot_def, ← hdiv_m]
        exact div_le_div_of_nonneg_left (by positivity) hm_pos hden_ge_m
  exact lt_of_le_of_lt hq_le_pow (fixed_dim_pow_pred_lt_rpow (by omega) hK hN)

/-- **Sharpness Obstruction 2 (`K = 1` Degeneracy)**: at `K = 1`, `Real.log (1 : ℝ) = 0`, so
`Real.log N / Real.log 1 = 0` and `optShellDim N 1 = 2` remains bounded for all `N`. -/
theorem deg_base_one_log_div_zero_and_const_dim (N : ℕ) :
    Real.log (N : ℝ) / Real.log (1 : ℝ) = 0 ∧ optShellDim N 1 = 2 := by
  refine ⟨?_, optShellDim_one_right N⟩
  rw [Real.log_one, div_zero]

end Additive.ConvexShell.DimensionBalance
