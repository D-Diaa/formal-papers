module

public import PaperLib.Optimization.InventoryControl.CostStructure
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.Convex.Slope
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Order.Filter.ENNReal
import Mathlib.Probability.Independence.InfinitePi

/-!
# Stochastic Multi-Location Inventory Control: Terminal-State Bounds and Witnesses

Asymptotic terminal-state vanishing under finite long-run average cost for regular convex
coercive holding costs and uniformly bounded demands, together with a non-degenerate
two-location Bernoulli inventory control witness.

## Main declarations

- `Optimization.InventoryControl.tendsto_div_nat_zero_of_step_le_of_avg_bdd`,
  `tendsto_div_nat_zero_of_step_ge_of_avg_bdd`.
- `Optimization.InventoryControl.IsRegularHoldingCost.exists_linear_lower_bound`.
- `Optimization.InventoryControl.tendsto_expected_terminal_abs_invState_div_zero`,
  `tendsto_expected_terminal_invState_sub_div_zero`.
- `Optimization.InventoryControl.bernoulliStepLaw`, `twoLocationBernoulliProblem`,
  `twoLocationBernoulliProblem_regular`, `expectedFiniteCostENN_zeroPolicy_lt_top`,
  `twoLocationBernoulliProblem_finite_cost`.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace Optimization.InventoryControl

/-! ## Terminal-state Cesàro vanishing under finite infinite-horizon cost -/

section TerminalVanishing

/-- Any nonnegative sequence with bounded upward steps `b (k + 1) ≤ b k + B` and uniformly
bounded Cesàro averages satisfies `b N / N → 0`. -/
theorem tendsto_div_nat_zero_of_step_le_of_avg_bdd {b : ℕ → ℝ} {B M₀ : ℝ} {N₀ : ℕ}
    (hb_nn : ∀ k, 0 ≤ b k) (hB : 0 < B) (hstep : ∀ k, b (k + 1) ≤ b k + B)
    (havg : ∀ N ≥ N₀, (∑ k ∈ Finset.range N, b (k + 1)) ≤ M₀ * (N : ℝ)) :
    Tendsto (fun N : ℕ ↦ b N / (N : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := min ε B
  have hδ : 0 < δ := lt_min hε hB
  have hδ_le_ε : δ ≤ ε := min_le_left ε B
  have hδ_le_B : δ ≤ B := min_le_right ε B
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (max (4 * B / δ) (8 * max M₀ 0 * B / (δ ^ 2)))
  refine ⟨max (max N₀ N₁) 1, fun N hN ↦ ?_⟩
  have hN0 : N₀ ≤ N := (le_max_left N₀ N₁).trans ((le_max_left _ 1).trans hN)
  have hN1 : N₁ ≤ N := (le_max_right N₀ N₁).trans ((le_max_left _ 1).trans hN)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr ((le_max_right _ 1).trans hN)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (hb_nn N) hN_pos.le)]
  by_contra hnot
  have hge : δ * (N : ℝ) ≤ b N := by
    have hεN : ε * (N : ℝ) ≤ b N := (le_div_iff₀ hN_pos).mp (le_of_not_gt hnot)
    exact (mul_le_mul_of_nonneg_right hδ_le_ε hN_pos.le).trans hεN
  set m : ℕ := Nat.floor (δ * (N : ℝ) / (2 * B))
  have hN_gt1 : 4 * B / δ < (N : ℝ) :=
    (le_max_left _ _).trans_lt (lt_of_lt_of_le hN₁ (by exact_mod_cast hN1))
  have hN_gt2 : 8 * max M₀ 0 * B / (δ ^ 2) < (N : ℝ) :=
    (le_max_right _ _).trans_lt (lt_of_lt_of_le hN₁ (by exact_mod_cast hN1))
  have hm_ge : δ * (N : ℝ) / (4 * B) < (m : ℝ) := by
    have h1 : (2 : ℝ) < δ * (N : ℝ) / (2 * B) := by
      rw [lt_div_iff₀ (by positivity)]
      have := (div_lt_iff₀ hδ).mp hN_gt1
      linarith
    have h2 : δ * (N : ℝ) / (2 * B) - 1 < (m : ℝ) := by
      linarith [Nat.lt_floor_add_one (δ * (N : ℝ) / (2 * B))]
    have hdiv : δ * (N : ℝ) / (4 * B) = (δ * (N : ℝ) / (2 * B)) / 2 := by ring
    linarith
  have hm_le_real : (m : ℝ) ≤ δ * (N : ℝ) / (2 * B) := Nat.floor_le (by positivity)
  have hm_le_N : m ≤ N := by
    have : (m : ℝ) ≤ (N : ℝ) := by
      calc (m : ℝ) ≤ δ * (N : ℝ) / (2 * B) := hm_le_real
        _ ≤ B * (N : ℝ) / (2 * B) := by gcongr
        _ = (N : ℝ) / 2 := by field_simp [hB.ne']
        _ ≤ (N : ℝ) := by linarith
    exact_mod_cast this
  have hstep_iter : ∀ j : ℕ, j ≤ N → b N - (j : ℝ) * B ≤ b (N - j) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 : N - (j + 1) + 1 = N - j := by omega
      have hs := hstep (N - (j + 1))
      rw [h1] at hs
      have := ih (by omega)
      push_cast
      linarith
  have hsum_ge : (m : ℝ) * (δ * (N : ℝ) / 2) ≤ ∑ k ∈ Finset.range N, b (k + 1) := by
    let f : ℕ → ℕ := fun j ↦ N - 1 - j
    have hf_inj : Set.InjOn f (Finset.range m : Set ℕ) := by
      intro a ha b' hb' hab
      simp only [Finset.mem_coe, Finset.mem_range] at ha hb'
      dsimp only [f] at hab
      omega
    have hf_maps : Finset.image f (Finset.range m) ⊆ Finset.range N := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
      rw [Finset.mem_range] at hj ⊢
      dsimp only [f]
      omega
    calc (m : ℝ) * (δ * (N : ℝ) / 2)
        = ∑ _j ∈ Finset.range m, (δ * (N : ℝ) / 2) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range m, b (f j + 1) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          have hfj : f j + 1 = N - j := by dsimp only [f]; omega
          rw [hfj]
          have hj_le : (j : ℝ) ≤ δ * (N : ℝ) / (2 * B) :=
            (Nat.cast_le.mpr hj.le).trans hm_le_real
          have hjB : (j : ℝ) * B ≤ δ * (N : ℝ) / 2 := by
            have := mul_le_mul_of_nonneg_right hj_le hB.le
            have hsimp : δ * (N : ℝ) / (2 * B) * B = δ * (N : ℝ) / 2 := by
              field_simp [hB.ne']
            linarith
          linarith [hstep_iter j (by omega)]
      _ = ∑ k ∈ Finset.image f (Finset.range m), b (k + 1) := by
          rw [Finset.sum_image hf_inj]
      _ ≤ ∑ k ∈ Finset.range N, b (k + 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg hf_maps fun k _ _ ↦ hb_nn (k + 1)
  have hsum_le : ∑ k ∈ Finset.range N, b (k + 1) ≤ max M₀ 0 * (N : ℝ) :=
    (havg N hN0).trans (mul_le_mul_of_nonneg_right (le_max_left M₀ 0) hN_pos.le)
  have hcontra1 : (δ * (N : ℝ) / (4 * B)) * (δ * (N : ℝ) / 2) < max M₀ 0 * (N : ℝ) :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_right hm_ge (by positivity)) (hsum_ge.trans hsum_le)
  have hcontra2 : δ ^ 2 * (N : ℝ) / (8 * B) < max M₀ 0 := by
    have heq : (δ * (N : ℝ) / (4 * B)) * (δ * (N : ℝ) / 2) =
        (δ ^ 2 * (N : ℝ) / (8 * B)) * (N : ℝ) := by ring
    rw [heq] at hcontra1
    exact lt_of_mul_lt_mul_right hcontra1 hN_pos.le
  have hcontra3 : δ ^ 2 * (N : ℝ) < 8 * max M₀ 0 * B := by
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 8 * B)).mp hcontra2
    linarith
  have hN_mul : 8 * max M₀ 0 * B < δ ^ 2 * (N : ℝ) := by
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < δ ^ 2)).mp hN_gt2
    linarith
  linarith

/-- Symmetric version: any nonnegative sequence with bounded downward steps `b k ≤ b (k + 1) + B`
and uniformly bounded Cesàro averages satisfies `b N / N → 0`. -/
theorem tendsto_div_nat_zero_of_step_ge_of_avg_bdd {b : ℕ → ℝ} {B M₀ : ℝ} {N₀ : ℕ}
    (hb_nn : ∀ k, 0 ≤ b k) (hB : 0 < B) (hstep : ∀ k, b k ≤ b (k + 1) + B)
    (havg : ∀ N ≥ N₀, (∑ k ∈ Finset.range N, b (k + 1)) ≤ M₀ * (N : ℝ)) :
    Tendsto (fun N : ℕ ↦ b N / (N : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := min ε B
  have hδ : 0 < δ := lt_min hε hB
  have hδ_le_ε : δ ≤ ε := min_le_left ε B
  have hδ_le_B : δ ≤ B := min_le_right ε B
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (max (4 * B / δ) (16 * max M₀ 0 * B / (δ ^ 2)))
  refine ⟨max (max N₀ N₁) 1, fun N hN ↦ ?_⟩
  have hN0 : N₀ ≤ N := (le_max_left N₀ N₁).trans ((le_max_left _ 1).trans hN)
  have hN1 : N₁ ≤ N := (le_max_right N₀ N₁).trans ((le_max_left _ 1).trans hN)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr ((le_max_right _ 1).trans hN)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (hb_nn N) hN_pos.le)]
  by_contra hnot
  have hge : δ * (N : ℝ) ≤ b N := by
    have hεN : ε * (N : ℝ) ≤ b N := (le_div_iff₀ hN_pos).mp (le_of_not_gt hnot)
    exact (mul_le_mul_of_nonneg_right hδ_le_ε hN_pos.le).trans hεN
  set m : ℕ := Nat.floor (δ * (N : ℝ) / (2 * B))
  have hN_gt1 : 4 * B / δ < (N : ℝ) :=
    (le_max_left _ _).trans_lt (lt_of_lt_of_le hN₁ (by exact_mod_cast hN1))
  have hN_gt2 : 16 * max M₀ 0 * B / (δ ^ 2) < (N : ℝ) :=
    (le_max_right _ _).trans_lt (lt_of_lt_of_le hN₁ (by exact_mod_cast hN1))
  have hm_ge : δ * (N : ℝ) / (4 * B) < (m : ℝ) := by
    have h1 : (2 : ℝ) < δ * (N : ℝ) / (2 * B) := by
      rw [lt_div_iff₀ (by positivity)]
      have := (div_lt_iff₀ hδ).mp hN_gt1
      linarith
    have h2 : δ * (N : ℝ) / (2 * B) - 1 < (m : ℝ) := by
      linarith [Nat.lt_floor_add_one (δ * (N : ℝ) / (2 * B))]
    have hdiv : δ * (N : ℝ) / (4 * B) = (δ * (N : ℝ) / (2 * B)) / 2 := by ring
    linarith
  have hm_le_real : (m : ℝ) ≤ δ * (N : ℝ) / (2 * B) := Nat.floor_le (by positivity)
  have hm_le_N : m ≤ N := by
    have : (m : ℝ) ≤ (N : ℝ) := by
      calc (m : ℝ) ≤ δ * (N : ℝ) / (2 * B) := hm_le_real
        _ ≤ B * (N : ℝ) / (2 * B) := by gcongr
        _ = (N : ℝ) / 2 := by field_simp [hB.ne']
        _ ≤ (N : ℝ) := by linarith
    exact_mod_cast this
  have hstep_iter : ∀ j : ℕ, b N - (j : ℝ) * B ≤ b (N + j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hs := hstep (N + j)
      have h1 : N + (j + 1) = N + j + 1 := by omega
      rw [h1]
      push_cast
      linarith
  have hsum_ge : (m : ℝ) * (δ * (N : ℝ) / 2) ≤ ∑ k ∈ Finset.range (N + m), b (k + 1) := by
    let f : ℕ → ℕ := fun j ↦ N - 1 + j
    have hf_inj : Set.InjOn f (Finset.range m : Set ℕ) := by
      intro a _ b' _ hab; dsimp only [f] at hab; omega
    have hf_maps : Finset.image f (Finset.range m) ⊆ Finset.range (N + m) := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
      rw [Finset.mem_range] at hj ⊢; dsimp only [f]; omega
    calc (m : ℝ) * (δ * (N : ℝ) / 2)
        = ∑ _j ∈ Finset.range m, (δ * (N : ℝ) / 2) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range m, b (f j + 1) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          have hfj : f j + 1 = N + j := by dsimp only [f]; omega
          rw [hfj]
          have hj_le : (j : ℝ) ≤ δ * (N : ℝ) / (2 * B) :=
            (Nat.cast_le.mpr hj.le).trans hm_le_real
          have hjB : (j : ℝ) * B ≤ δ * (N : ℝ) / 2 := by
            have := mul_le_mul_of_nonneg_right hj_le hB.le
            have hsimp : δ * (N : ℝ) / (2 * B) * B = δ * (N : ℝ) / 2 := by
              field_simp [hB.ne']
            linarith
          linarith [hstep_iter j]
      _ = ∑ k ∈ Finset.image f (Finset.range m), b (k + 1) := by
          rw [Finset.sum_image hf_inj]
      _ ≤ ∑ k ∈ Finset.range (N + m), b (k + 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg hf_maps fun k _ _ ↦ hb_nn (k + 1)
  have hsum_le : ∑ k ∈ Finset.range (N + m), b (k + 1) ≤ max M₀ 0 * (2 * (N : ℝ)) := by
    have h1 := havg (N + m) (by omega)
    have h2 : ((N + m : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
      push_cast; linarith [Nat.cast_le (α := ℝ).mpr hm_le_N]
    calc ∑ k ∈ Finset.range (N + m), b (k + 1)
        ≤ M₀ * ((N + m : ℕ) : ℝ) := h1
      _ ≤ max M₀ 0 * ((N + m : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_left M₀ 0) (Nat.cast_nonneg _)
      _ ≤ max M₀ 0 * (2 * (N : ℝ)) := mul_le_mul_of_nonneg_left h2 (le_max_right M₀ 0)
  have hcontra1 : (δ * (N : ℝ) / (4 * B)) * (δ * (N : ℝ) / 2) < max M₀ 0 * (2 * (N : ℝ)) :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_right hm_ge (by positivity)) (hsum_ge.trans hsum_le)
  have hcontra2 : δ ^ 2 * (N : ℝ) / (8 * B) < 2 * max M₀ 0 := by
    have heq : (δ * (N : ℝ) / (4 * B)) * (δ * (N : ℝ) / 2) =
        (δ ^ 2 * (N : ℝ) / (8 * B)) * (N : ℝ) := by ring
    have heq2 : max M₀ 0 * (2 * (N : ℝ)) = (2 * max M₀ 0) * (N : ℝ) := by ring
    rw [heq, heq2] at hcontra1
    exact lt_of_mul_lt_mul_right hcontra1 hN_pos.le
  have hcontra3 : δ ^ 2 * (N : ℝ) < 16 * max M₀ 0 * B := by
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 8 * B)).mp hcontra2
    linarith
  have hN_mul : 16 * max M₀ 0 * B < δ ^ 2 * (N : ℝ) := by
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < δ ^ 2)).mp hN_gt2
    linarith
  linarith

/-- Every regular (convex, nonnegative, coercive) holding cost admits a linear lower bound
`α * |z| - C ≤ r z` with `0 < α` and `0 ≤ C`. -/
lemma IsRegularHoldingCost.exists_linear_lower_bound {r : ℝ → ℝ}
    (hr : IsRegularHoldingCost r) :
    ∃ α C : ℝ, 0 < α ∧ 0 ≤ C ∧ ∀ z : ℝ, α * |z| - C ≤ r z := by
  obtain ⟨hr_nn, hr_conv, hr_lim⟩ := isRegularHoldingCost_iff.mp hr
  obtain ⟨Rpos, hRpos⟩ := eventually_atTop.mp
    ((hr_lim.mono_left atTop_le_cocompact).eventually (eventually_ge_atTop (r 0 + 1)))
  obtain ⟨Rneg, hRneg⟩ := eventually_atBot.mp
    ((hr_lim.mono_left atBot_le_cocompact).eventually (eventually_ge_atTop (r 0 + 1)))
  let x₁ : ℝ := max Rpos 1
  let x₂ : ℝ := min Rneg (-1)
  have hx₁_pos : 0 < x₁ := lt_of_lt_of_le zero_lt_one (le_max_right Rpos 1)
  have hx₂_neg : x₂ < 0 := lt_of_le_of_lt (min_le_right Rneg (-1)) (by norm_num)
  have hr₁ : r 0 + 1 ≤ r x₁ := hRpos x₁ (le_max_left Rpos 1)
  have hr₂ : r 0 + 1 ≤ r x₂ := hRneg x₂ (min_le_left Rneg (-1))
  let α₁ : ℝ := (r x₁ - r 0) / x₁
  let α₂ : ℝ := (r x₂ - r 0) / (-x₂)
  have hα₁ : 0 < α₁ := div_pos (by linarith) hx₁_pos
  have hα₂ : 0 < α₂ := div_pos (by linarith) (by linarith)
  let α : ℝ := min α₁ α₂
  have hα : 0 < α := lt_min hα₁ hα₂
  let C : ℝ := α * max x₁ (-x₂)
  have hC : 0 ≤ C := mul_nonneg hα.le (le_trans hx₁_pos.le (le_max_left _ _))
  refine ⟨α, C, hα, hC, fun z ↦ ?_⟩
  rcases le_or_gt 0 z with hz | hz
  · rw [abs_of_nonneg hz]
    rcases le_or_gt z x₁ with hzx | hxz
    · have h1 : α * z ≤ C := by
        dsimp only [C]
        exact mul_le_mul_of_nonneg_left (hzx.trans (le_max_left _ _)) hα.le
      linarith [hr_nn z]
    · have hslope := hr_conv.secant_mono (Set.mem_univ (0 : ℝ)) (Set.mem_univ x₁)
        (Set.mem_univ z) hx₁_pos.ne' (hx₁_pos.trans hxz).ne' hxz.le
      simp only [sub_zero] at hslope
      have hα_le : α ≤ (r z - r 0) / z := (min_le_left α₁ α₂).trans hslope
      have hmul : α * z ≤ r z - r 0 := (le_div_iff₀ (hx₁_pos.trans hxz)).mp hα_le
      linarith [hr_nn 0, hC]
  · rw [abs_of_neg hz]
    rcases le_or_gt x₂ z with hxz | hzx
    · have h1 : α * (-z) ≤ C := by
        dsimp only [C]
        exact mul_le_mul_of_nonneg_left (le_trans (by linarith) (le_max_right _ _)) hα.le
      linarith [hr_nn z]
    · have hslope := hr_conv.secant_mono (Set.mem_univ (0 : ℝ)) (Set.mem_univ z)
        (Set.mem_univ x₂) hz.ne hx₂_neg.ne hzx.le
      simp only [sub_zero] at hslope
      have hdiv : (r x₂ - r 0) / x₂ = -α₂ := by
        dsimp only [α₂]; rw [div_neg, neg_neg]
      have hα_le : (r z - r 0) / z ≤ -α := by
        linarith [min_le_right α₁ α₂, hslope, hdiv]
      have hmul : α * (-z) ≤ r z - r 0 := by
        have hpos : 0 < -z := neg_pos.mpr hz
        have hdiv' : (r z - r 0) / (-z) = -((r z - r 0) / z) := by rw [div_neg]
        have hge' : α ≤ (r z - r 0) / (-z) := by linarith
        exact (le_div_iff₀ hpos).mp hge'
      linarith [hr_nn 0, hC]

private lemma rolloutKernel_compProd_map_castLE {M : ℕ} (π : CausalPolicy M)
    [∀ k, IsMarkovKernel (π k)] (x₀ : Fin M → ℝ) (k N : ℕ) (hk : k ≤ N) :
    (rolloutKernel π x₀ N).map (fun u j ↦ u (Fin.castLE hk j)) = rolloutKernel π x₀ k := by
  induction N with
  | zero =>
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    have hid : (fun (u : Fin 0 → Fin M → ℝ≥0) (j : Fin 0) ↦ u (Fin.castLE le_rfl j)) = id := by
      ext u j; exact j.elim0
    rw [hid, Kernel.map_id]
  | succ N ih =>
    rcases eq_or_lt_of_le hk with rfl | hlt
    · have hid : (fun (u : Fin (N + 1) → Fin M → ℝ≥0) (j : Fin (N + 1)) ↦
          u (Fin.castLE le_rfl j)) = id := by
        ext u j; rfl
      rw [hid, Kernel.map_id]
    · have hkN : k ≤ N := Nat.lt_succ_iff.mp hlt
      have hcomp : (fun (u : Fin (N + 1) → Fin M → ℝ≥0) (j : Fin k) ↦
          u (Fin.castLE hk j)) =
          (fun (v : Fin N → Fin M → ℝ≥0) (j : Fin k) ↦ v (Fin.castLE hkN j)) ∘ Fin.init := by
        ext u j; simp [Fin.init_def]
      have hm_init : Measurable (@Fin.init N (fun _ ↦ (Fin M → ℝ≥0))) :=
        measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.castSucc
      have hm_cast : Measurable (fun (v : Fin N → Fin M → ℝ≥0) (j : Fin k) ↦
          v (Fin.castLE hkN j)) :=
        measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (Fin.castLE hkN j)
      rw [hcomp, Kernel.map_comp_right _ hm_init hm_cast, rolloutKernel_restrict_eq, ih hkN]

private lemma lintegral_stage_r_le_of_expectedFiniteCost {M : ℕ} (P : InventoryProblem M)
    [SFinite P.demandLaw]
    (π : CausalPolicy M) [∀ k, IsMarkovKernel (π k)] (x₀ : Fin M → ℝ) (N : ℕ)
    (hc_nn : ∀ z ≥ 0, 0 ≤ P.c z) (hr_nn : ∀ i z, 0 ≤ P.r i z)
    (hr_meas : ∀ i, Measurable (P.r i)) (i : Fin M) :
    ∑ k ∈ Finset.range N,
        ∫⁻ p, ENNReal.ofReal (P.r i (invState x₀ (k + 1) p.2 p.1 i))
          ∂(P.demandLaw ⊗ₘ rolloutKernel π x₀ (k + 1)) ≤
      (N : ℝ≥0∞) * expectedFiniteCostENN P π x₀ N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hm_r : ∀ k : ℕ, Measurable (fun p : (ℕ → Fin M → ℝ≥0) × (Fin (k + 1) → Fin M → ℝ≥0) ↦
      ENNReal.ofReal (P.r i (invState x₀ (k + 1) p.2 p.1 i))) := fun k ↦
    ENNReal.measurable_ofReal.comp ((hr_meas i).comp
      ((measurable_pi_apply i).comp (measurable_invState_traj x₀)))
  have hterm : ∀ k : Fin N,
      ∫⁻ p, ENNReal.ofReal (P.r i (invState x₀ ((k : ℕ) + 1) p.2 p.1 i))
          ∂(P.demandLaw ⊗ₘ rolloutKernel π x₀ ((k : ℕ) + 1)) =
        ∫⁻ w, ∫⁻ u, ENNReal.ofReal (P.r i (invState x₀ ((k : ℕ) + 1)
          (fun j ↦ u (Fin.castLE k.isLt j)) w i))
          ∂(rolloutKernel π x₀ N w) ∂P.demandLaw := by
    intro k
    rw [Measure.lintegral_compProd (hm_r k)]
    refine lintegral_congr fun w ↦ ?_
    have hmap := rolloutKernel_compProd_map_castLE π x₀ ((k : ℕ) + 1) N k.isLt
    have hm_cast : Measurable (fun (u : Fin N → Fin M → ℝ≥0) (j : Fin ((k : ℕ) + 1)) ↦
        u (Fin.castLE k.isLt j)) :=
      measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (Fin.castLE k.isLt j)
    have hm_u : Measurable (fun v : Fin ((k : ℕ) + 1) → Fin M → ℝ≥0 ↦
        ENNReal.ofReal (P.r i (invState x₀ ((k : ℕ) + 1) v w i))) :=
      (hm_r k).comp (measurable_const.prodMk measurable_id)
    have hmap_w : (rolloutKernel π x₀ N w).map (fun u j ↦ u (Fin.castLE k.isLt j)) =
        rolloutKernel π x₀ ((k : ℕ) + 1) w := by
      rw [← Kernel.map_apply _ hm_cast, hmap]
    rw [← hmap_w, MeasureTheory.lintegral_map hm_u hm_cast]
  have hsum_range : ∑ k ∈ Finset.range N,
      ∫⁻ p, ENNReal.ofReal (P.r i (invState x₀ (k + 1) p.2 p.1 i))
        ∂(P.demandLaw ⊗ₘ rolloutKernel π x₀ (k + 1)) =
      ∑ k : Fin N, ∫⁻ w, ∫⁻ u, ENNReal.ofReal (P.r i (invState x₀ ((k : ℕ) + 1)
        (fun j ↦ u (Fin.castLE k.isLt j)) w i))
        ∂(rolloutKernel π x₀ N w) ∂P.demandLaw := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ ↦ hterm k
  rw [hsum_range]
  have hm_inner : ∀ k : Fin N, Measurable (fun p : (ℕ → Fin M → ℝ≥0) × (Fin N → Fin M → ℝ≥0) ↦
      ENNReal.ofReal (P.r i (invState x₀ ((k : ℕ) + 1)
        (fun j ↦ p.2 (Fin.castLE k.isLt j)) p.1 i))) := fun k ↦ by
    have hm_cast : Measurable (fun (u : Fin N → Fin M → ℝ≥0) (j : Fin ((k : ℕ) + 1)) ↦
        u (Fin.castLE k.isLt j)) :=
      measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (Fin.castLE k.isLt j)
    exact (hm_r k).comp (measurable_fst.prodMk (hm_cast.comp measurable_snd))
  have hm_outer : ∀ k : Fin N, Measurable (fun w : ℕ → Fin M → ℝ≥0 ↦
      ∫⁻ u, ENNReal.ofReal (P.r i (invState x₀ ((k : ℕ) + 1)
        (fun j ↦ u (Fin.castLE k.isLt j)) w i)) ∂(rolloutKernel π x₀ N w)) := fun k ↦
    (hm_inner k).lintegral_kernel_prod_right'
  rw [← lintegral_finsetSum Finset.univ fun k _ ↦ hm_outer k]
  rw [expectedFiniteCostENN_def, ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top N)]
  refine lintegral_mono fun w ↦ ?_
  have hm_w : ∀ k : Fin N, Measurable (fun u : Fin N → Fin M → ℝ≥0 ↦
      ENNReal.ofReal (P.r i (invState x₀ ((k : ℕ) + 1)
        (fun j ↦ u (Fin.castLE k.isLt j)) w i))) := fun k ↦
    (hm_inner k).comp (measurable_const.prodMk measurable_id)
  rw [← lintegral_finsetSum Finset.univ fun k _ ↦ hm_w k]
  rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top N)]
  refine lintegral_mono fun u ↦ ?_
  rw [finiteAvgCostENN_def, ← mul_assoc, one_div,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hN.ne') (ENNReal.natCast_ne_top N), one_mul]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [stageCostENN_eq_ofReal_invState]
  refine ENNReal.ofReal_le_ofReal ?_
  have hc0 : 0 ≤ P.c (∑ j, (u (Fin.castLE k.isLt (Fin.last k)) j : ℝ)) :=
    hc_nn _ (Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _)
  have hr_le : P.r i (invState x₀ ((k : ℕ) + 1) (fun j ↦ u (Fin.castLE k.isLt j)) w i) ≤
      ∑ j : Fin M, P.r j (invState x₀ ((k : ℕ) + 1) (fun l ↦ u (Fin.castLE k.isLt l)) w j) :=
    Finset.single_le_sum (fun j _ ↦ hr_nn j _) (Finset.mem_univ i)
  linarith

/-- Under finite long-run average cost, regular holding cost, and uniformly bounded demands,
the expected normalized absolute terminal inventory `(1 / N) * E[|x_N^i|]` converges to `0`. -/
theorem tendsto_expected_terminal_abs_invState_div_zero {M : ℕ} (P : InventoryProblem M)
    (π : CausalPolicy M) [∀ k, IsMarkovKernel (π k)] (x₀ : Fin M → ℝ) (i : Fin M)
    (hc_nn : ∀ z ≥ 0, 0 ≤ P.c z) (hr_nn : ∀ j z, 0 ≤ P.r j z)
    (hr_meas : ∀ j, Measurable (P.r j)) (hri : IsRegularHoldingCost (P.r i))
    [IsProbabilityMeasure P.demandLaw]
    {B : ℝ} (hB_ae : ∀ k, ∀ᵐ w ∂P.demandLaw, (w k i : ℝ) ≤ B)
    (hfin : expectedInfiniteCostENN P π x₀ < ⊤) :
    Tendsto (fun N : ℕ ↦
      (∫⁻ p, ENNReal.ofReal |invState x₀ N p.2 p.1 i|
        ∂(P.demandLaw ⊗ₘ rolloutKernel π x₀ N)).toReal / (N : ℝ)) atTop (𝓝 0) := by
  obtain ⟨α, C, hα, hC, hlin⟩ := hri.exists_linear_lower_bound
  let M_enn : ℝ≥0∞ := expectedInfiniteCostENN P π x₀ + 1
  have hM_ne : M_enn ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hfin.ne, ENNReal.one_ne_top⟩
  have hlt_M : Filter.limsup (expectedFiniteCostENN P π x₀) Filter.atTop < M_enn := by
    rw [← expectedInfiniteCostENN_def]
    exact ENNReal.lt_add_right hfin.ne one_ne_zero
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (Filter.eventually_lt_of_limsup_lt hlt_M)
  let B' : ℝ := max B 1
  have hB'_pos : 0 < B' := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  have hB'_ae : ∀ k, ∀ᵐ w ∂P.demandLaw, (w k i : ℝ) ≤ B' := fun k ↦ by
    filter_upwards [hB_ae k] with w hw using hw.trans (le_max_left B 1)
  let a : ℕ → ℝ := fun k ↦
    (∫⁻ p, ENNReal.ofReal (max 0 (-invState x₀ k p.2 p.1 i))
      ∂(P.demandLaw ⊗ₘ rolloutKernel π x₀ k)).toReal
  let c : ℕ → ℝ := fun k ↦
    (∫⁻ p, ENNReal.ofReal (max 0 (invState x₀ k p.2 p.1 i))
      ∂(P.demandLaw ⊗ₘ rolloutKernel π x₀ k)).toReal
  have h_r_fin : ∀ k : ℕ,
      ∫⁻ p, ENNReal.ofReal (P.r i (invState x₀ (k + 1) p.2 p.1 i))
        ∂(P.demandLaw ⊗ₘ rolloutKernel π x₀ (k + 1)) ≠ ⊤ := by
    intro k
    let N := max N₀ (k + 1)
    have hsum := lintegral_stage_r_le_of_expectedFiniteCost P π x₀ N hc_nn hr_nn hr_meas i
    have hk_mem : k ∈ Finset.range N := Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self k)
      (le_max_right N₀ (k + 1)))
    have hle : ∫⁻ p, ENNReal.ofReal (P.r i (invState x₀ (k + 1) p.2 p.1 i))
        ∂(P.demandLaw ⊗ₘ rolloutKernel π x₀ (k + 1)) ≤ (N : ℝ≥0∞) * M_enn :=
      (Finset.single_le_sum (fun _ _ ↦ zero_le) hk_mem).trans
        (hsum.trans (mul_le_mul_of_nonneg_left (hN₀ N (le_max_left N₀ (k + 1))).le zero_le))
    exact (lt_of_le_of_lt hle (ENNReal.mul_lt_top (ENNReal.natCast_lt_top N) hM_ne.lt_top)).ne
  have h_abs_le_r : ∀ k : ℕ,
      ∫⁻ p, ENNReal.ofReal |invState x₀ k p.2 p.1 i|
          ∂(P.demandLaw ⊗ₘ rolloutKernel π x₀ k) ≤
        ENNReal.ofReal (α⁻¹) *
          ((∫⁻ p, ENNReal.ofReal (P.r i (invState x₀ k p.2 p.1 i))
              ∂(P.demandLaw ⊗ₘ rolloutKernel π x₀ k)) + ENNReal.ofReal C) := by
    intro k
    have hprob_μ : IsProbabilityMeasure (P.demandLaw ⊗ₘ rolloutKernel π x₀ k) := inferInstance
    have hC_int : ENNReal.ofReal C =
        ∫⁻ _p, ENNReal.ofReal C ∂(P.demandLaw ⊗ₘ rolloutKernel π x₀ k) := by simp
    rw [hC_int, ← lintegral_add_right _ measurable_const,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun p ↦ ?_
    rw [← ENNReal.ofReal_add (hr_nn i _) hC, ← ENNReal.ofReal_mul (inv_nonneg.mpr hα.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := hlin (invState x₀ k p.2 p.1 i)
    have h2 : |invState x₀ k p.2 p.1 i| ≤ α⁻¹ * (P.r i (invState x₀ k p.2 p.1 i) + C) := by
      rw [inv_mul_eq_div, le_div_iff₀ hα]; linarith
    exact h2
  have h_abs_fin : ∀ k : ℕ,
      ∫⁻ p, ENNReal.ofReal |invState x₀ k p.2 p.1 i|
        ∂(P.demandLaw ⊗ₘ rolloutKernel π x₀ k) ≠ ⊤ := by
    intro k
    cases k with
    | zero =>
      have hprob0 : IsProbabilityMeasure (P.demandLaw ⊗ₘ rolloutKernel π x₀ 0) := inferInstance
      have h_eq : (fun p : (ℕ → Fin M → ℝ≥0) × (Fin 0 → Fin M → ℝ≥0) ↦
          ENNReal.ofReal |invState x₀ 0 p.2 p.1 i|) = fun _ ↦ ENNReal.ofReal |x₀ i| := by
        ext p; simp [invState_zero]
      rw [h_eq, lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_ne_top
    | succ k =>
      have hle := h_abs_le_r (k + 1)
      have hr_f := h_r_fin k
      exact (lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.add_lt_top.mpr ⟨hr_f.lt_top, ENNReal.ofReal_lt_top⟩))).ne
  have h_neg_fin : ∀ k : ℕ,
      ∫⁻ p, ENNReal.ofReal (max 0 (-invState x₀ k p.2 p.1 i))
        ∂(P.demandLaw ⊗ₘ rolloutKernel π x₀ k) ≠ ⊤ := fun k ↦ by
    have hle : ∫⁻ p, ENNReal.ofReal (max 0 (-invState x₀ k p.2 p.1 i))
        ∂(P.demandLaw ⊗ₘ rolloutKernel π x₀ k) ≤
        ∫⁻ p, ENNReal.ofReal |invState x₀ k p.2 p.1 i|
          ∂(P.demandLaw ⊗ₘ rolloutKernel π x₀ k) :=
      lintegral_mono fun p ↦ ENNReal.ofReal_le_ofReal (max_le (abs_nonneg _) (neg_le_abs _))
    exact (lt_of_le_of_lt hle (h_abs_fin k).lt_top).ne
  have h_pos_fin : ∀ k : ℕ,
      ∫⁻ p, ENNReal.ofReal (max 0 (invState x₀ k p.2 p.1 i))
        ∂(P.demandLaw ⊗ₘ rolloutKernel π x₀ k) ≠ ⊤ := fun k ↦ by
    have hle : ∫⁻ p, ENNReal.ofReal (max 0 (invState x₀ k p.2 p.1 i))
        ∂(P.demandLaw ⊗ₘ rolloutKernel π x₀ k) ≤
        ∫⁻ p, ENNReal.ofReal |invState x₀ k p.2 p.1 i|
          ∂(P.demandLaw ⊗ₘ rolloutKernel π x₀ k) :=
      lintegral_mono fun p ↦ ENNReal.ofReal_le_ofReal (max_le (abs_nonneg _) (le_abs_self _))
    exact (lt_of_le_of_lt hle (h_abs_fin k).lt_top).ne
  have h_step_ae : ∀ k : ℕ,
      ∀ᵐ p ∂(P.demandLaw ⊗ₘ rolloutKernel π x₀ (k + 1)),
        invState x₀ k (Fin.init p.2) p.1 i - B' ≤ invState x₀ (k + 1) p.2 p.1 i := by
    intro k
    have hms : MeasurableSet {w : ℕ → Fin M → ℝ≥0 | (w k i : ℝ) ≤ B'} :=
      measurableSet_le (NNReal.continuous_coe.measurable.comp
        ((measurable_pi_apply i).comp (measurable_pi_apply k))) measurable_const
    have hfst : (P.demandLaw ⊗ₘ rolloutKernel π x₀ (k + 1)).map Prod.fst = P.demandLaw :=
      Measure.fst_compProd P.demandLaw _
    have h_ae : ∀ᵐ p ∂(P.demandLaw ⊗ₘ rolloutKernel π x₀ (k + 1)), (p.1 k i : ℝ) ≤ B' := by
      have h1 : ∀ᵐ w ∂((P.demandLaw ⊗ₘ rolloutKernel π x₀ (k + 1)).map Prod.fst),
          (w k i : ℝ) ≤ B' := by rw [hfst]; exact hB'_ae k
      exact (ae_map_iff measurable_fst.aemeasurable hms).mp h1
    filter_upwards [h_ae] with p hp
    rw [invState_succ_init]
    linarith [NNReal.coe_nonneg (p.2 (Fin.last k) i)]
  have h_init_map : ∀ k : ℕ, ∀ g : (ℕ → Fin M → ℝ≥0) × (Fin k → Fin M → ℝ≥0) → ℝ≥0∞,
      Measurable g →
      ∫⁻ p, g (p.1, Fin.init p.2) ∂(P.demandLaw ⊗ₘ rolloutKernel π x₀ (k + 1)) =
        ∫⁻ q, g q ∂(P.demandLaw ⊗ₘ rolloutKernel π x₀ k) := by
    intro k g hg
    have hm_init : Measurable (@Fin.init k (fun _ ↦ (Fin M → ℝ≥0))) :=
      measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.castSucc
    have hm_comp : Measurable (fun p : (ℕ → Fin M → ℝ≥0) × (Fin (k + 1) → Fin M → ℝ≥0) ↦
        g (p.1, Fin.init p.2)) := hg.comp (measurable_fst.prodMk (hm_init.comp measurable_snd))
    rw [Measure.lintegral_compProd hm_comp, Measure.lintegral_compProd hg]
    refine lintegral_congr fun w ↦ ?_
    have hm_w : Measurable (fun b : Fin k → Fin M → ℝ≥0 ↦ g (w, b)) :=
      hg.comp (measurable_const.prodMk measurable_id)
    rw [← rolloutKernel_restrict_apply_eq π x₀ k w, MeasureTheory.lintegral_map hm_w hm_init]
  have ha_step : ∀ k : ℕ, a (k + 1) ≤ a k + B' := by
    intro k
    have hprob : IsProbabilityMeasure (P.demandLaw ⊗ₘ rolloutKernel π x₀ (k + 1)) := inferInstance
    have hle_enn : ∫⁻ p, ENNReal.ofReal (max 0 (-invState x₀ (k + 1) p.2 p.1 i))
          ∂(P.demandLaw ⊗ₘ rolloutKernel π x₀ (k + 1)) ≤
        (∫⁻ q, ENNReal.ofReal (max 0 (-invState x₀ k q.2 q.1 i))
          ∂(P.demandLaw ⊗ₘ rolloutKernel π x₀ k)) + ENNReal.ofReal B' := by
      have hm_g : Measurable (fun q : (ℕ → Fin M → ℝ≥0) × (Fin k → Fin M → ℝ≥0) ↦
          ENNReal.ofReal (max 0 (-invState x₀ k q.2 q.1 i))) :=
        ENNReal.measurable_ofReal.comp (measurable_const.max
          ((measurable_pi_apply i).comp (measurable_invState_traj x₀)).neg)
      have hB_int : ENNReal.ofReal B' =
          ∫⁻ _p, ENNReal.ofReal B' ∂(P.demandLaw ⊗ₘ rolloutKernel π x₀ (k + 1)) := by simp
      rw [← h_init_map k _ hm_g, hB_int, ← lintegral_add_right _ measurable_const]
      refine lintegral_mono_ae ?_
      filter_upwards [h_step_ae k] with p hp
      rw [← ENNReal.ofReal_add (le_max_left 0 _) hB'_pos.le]
      refine ENNReal.ofReal_le_ofReal ?_
      exact max_le (by linarith [le_max_left 0 (-invState x₀ k (Fin.init p.2) p.1 i), hB'_pos])
        (by linarith [le_max_right 0 (-invState x₀ k (Fin.init p.2) p.1 i)])
    have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h_neg_fin k, ENNReal.ofReal_ne_top⟩)
      hle_enn
    rwa [ENNReal.toReal_add (h_neg_fin k) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hB'_pos.le] at hto
  have hc_step : ∀ k : ℕ, c k ≤ c (k + 1) + B' := by
    intro k
    have hprob : IsProbabilityMeasure (P.demandLaw ⊗ₘ rolloutKernel π x₀ (k + 1)) := inferInstance
    have hle_enn : ∫⁻ q, ENNReal.ofReal (max 0 (invState x₀ k q.2 q.1 i))
          ∂(P.demandLaw ⊗ₘ rolloutKernel π x₀ k) ≤
        (∫⁻ p, ENNReal.ofReal (max 0 (invState x₀ (k + 1) p.2 p.1 i))
          ∂(P.demandLaw ⊗ₘ rolloutKernel π x₀ (k + 1))) + ENNReal.ofReal B' := by
      have hm_g : Measurable (fun q : (ℕ → Fin M → ℝ≥0) × (Fin k → Fin M → ℝ≥0) ↦
          ENNReal.ofReal (max 0 (invState x₀ k q.2 q.1 i))) :=
        ENNReal.measurable_ofReal.comp (measurable_const.max
          ((measurable_pi_apply i).comp (measurable_invState_traj x₀)))
      have hB_int : ENNReal.ofReal B' =
          ∫⁻ _p, ENNReal.ofReal B' ∂(P.demandLaw ⊗ₘ rolloutKernel π x₀ (k + 1)) := by simp
      rw [← h_init_map k _ hm_g, hB_int, ← lintegral_add_right _ measurable_const]
      refine lintegral_mono_ae ?_
      filter_upwards [h_step_ae k] with p hp
      rw [← ENNReal.ofReal_add (le_max_left 0 _) hB'_pos.le]
      refine ENNReal.ofReal_le_ofReal ?_
      exact max_le (by linarith [le_max_left 0 (invState x₀ (k + 1) p.2 p.1 i), hB'_pos])
        (by linarith [le_max_right 0 (invState x₀ (k + 1) p.2 p.1 i)])
    have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h_pos_fin (k + 1),
      ENNReal.ofReal_ne_top⟩) hle_enn
    rwa [ENNReal.toReal_add (h_pos_fin (k + 1)) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hB'_pos.le] at hto
  have havg_abs : ∀ N ≥ N₀,
      ∑ k ∈ Finset.range N, (∫⁻ p, ENNReal.ofReal |invState x₀ (k + 1) p.2 p.1 i|
        ∂(P.demandLaw ⊗ₘ rolloutKernel π x₀ (k + 1))).toReal ≤
      (α⁻¹ * (M_enn.toReal + C)) * (N : ℝ) := by
    intro N hN
    have hsum_enn : ∑ k ∈ Finset.range N,
        ∫⁻ p, ENNReal.ofReal |invState x₀ (k + 1) p.2 p.1 i|
          ∂(P.demandLaw ⊗ₘ rolloutKernel π x₀ (k + 1)) ≤
        ENNReal.ofReal α⁻¹ * ((N : ℝ≥0∞) * M_enn + (N : ℝ≥0∞) * ENNReal.ofReal C) := by
      calc ∑ k ∈ Finset.range N,
            ∫⁻ p, ENNReal.ofReal |invState x₀ (k + 1) p.2 p.1 i|
              ∂(P.demandLaw ⊗ₘ rolloutKernel π x₀ (k + 1))
          ≤ ∑ k ∈ Finset.range N, ENNReal.ofReal α⁻¹ *
              ((∫⁻ p, ENNReal.ofReal (P.r i (invState x₀ (k + 1) p.2 p.1 i))
                ∂(P.demandLaw ⊗ₘ rolloutKernel π x₀ (k + 1))) + ENNReal.ofReal C) :=
            Finset.sum_le_sum fun k _ ↦ h_abs_le_r (k + 1)
        _ = ENNReal.ofReal α⁻¹ * ((∑ k ∈ Finset.range N,
              ∫⁻ p, ENNReal.ofReal (P.r i (invState x₀ (k + 1) p.2 p.1 i))
                ∂(P.demandLaw ⊗ₘ rolloutKernel π x₀ (k + 1))) + (N : ℝ≥0∞) * ENNReal.ofReal C) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
              nsmul_eq_mul]
        _ ≤ ENNReal.ofReal α⁻¹ * ((N : ℝ≥0∞) * expectedFiniteCostENN P π x₀ N +
              (N : ℝ≥0∞) * ENNReal.ofReal C) := by
            gcongr; exact lintegral_stage_r_le_of_expectedFiniteCost P π x₀ N hc_nn hr_nn hr_meas i
        _ ≤ ENNReal.ofReal α⁻¹ * ((N : ℝ≥0∞) * M_enn + (N : ℝ≥0∞) * ENNReal.ofReal C) := by
            gcongr; exact (hN₀ N hN).le
    have hto := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top N) hM_ne,
          ENNReal.mul_ne_top (ENNReal.natCast_ne_top N) ENNReal.ofReal_ne_top⟩)) hsum_enn
    rw [ENNReal.toReal_sum (fun k _ ↦ h_abs_fin (k + 1)), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hα.le),
      ENNReal.toReal_add (ENNReal.mul_ne_top (ENNReal.natCast_ne_top N) hM_ne)
        (ENNReal.mul_ne_top (ENNReal.natCast_ne_top N) ENNReal.ofReal_ne_top),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal hC] at hto
    linarith
  have ha_avg : ∀ N ≥ N₀, ∑ k ∈ Finset.range N, a (k + 1) ≤ (α⁻¹ * (M_enn.toReal + C)) * (N : ℝ) :=
    fun N hN ↦ (Finset.sum_le_sum fun k _ ↦ ENNReal.toReal_mono (h_abs_fin (k + 1))
      (lintegral_mono fun p ↦ ENNReal.ofReal_le_ofReal
        (max_le (abs_nonneg _) (neg_le_abs _)))).trans (havg_abs N hN)
  have hc_avg : ∀ N ≥ N₀, ∑ k ∈ Finset.range N, c (k + 1) ≤ (α⁻¹ * (M_enn.toReal + C)) * (N : ℝ) :=
    fun N hN ↦ (Finset.sum_le_sum fun k _ ↦ ENNReal.toReal_mono (h_abs_fin (k + 1))
      (lintegral_mono fun p ↦ ENNReal.ofReal_le_ofReal
        (max_le (abs_nonneg _) (le_abs_self _)))).trans (havg_abs N hN)
  have ha_tend := tendsto_div_nat_zero_of_step_le_of_avg_bdd (b := a)
    (fun _ ↦ ENNReal.toReal_nonneg) hB'_pos ha_step ha_avg
  have hc_tend := tendsto_div_nat_zero_of_step_ge_of_avg_bdd (b := c)
    (fun _ ↦ ENNReal.toReal_nonneg) hB'_pos hc_step hc_avg
  have hsum_tend : Tendsto (fun N : ℕ ↦ (a N + c N) / (N : ℝ)) atTop (𝓝 0) := by
    have h := ha_tend.add hc_tend
    rw [add_zero] at h
    exact h.congr fun N ↦ by ring
  refine squeeze_zero (fun N ↦ div_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg N))
    (fun N ↦ ?_) hsum_tend
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
  have hle_enn : ∫⁻ p, ENNReal.ofReal |invState x₀ N p.2 p.1 i|
        ∂(P.demandLaw ⊗ₘ rolloutKernel π x₀ N) ≤
      (∫⁻ p, ENNReal.ofReal (max 0 (-invState x₀ N p.2 p.1 i))
        ∂(P.demandLaw ⊗ₘ rolloutKernel π x₀ N)) +
      (∫⁻ p, ENNReal.ofReal (max 0 (invState x₀ N p.2 p.1 i))
        ∂(P.demandLaw ⊗ₘ rolloutKernel π x₀ N)) := by
    have hm1 : Measurable (fun p : (ℕ → Fin M → ℝ≥0) × (Fin N → Fin M → ℝ≥0) ↦
        ENNReal.ofReal (max 0 (-invState x₀ N p.2 p.1 i))) :=
      ENNReal.measurable_ofReal.comp (measurable_const.max
        ((measurable_pi_apply i).comp (measurable_invState_traj x₀)).neg)
    rw [← lintegral_add_left hm1]
    refine lintegral_mono fun p ↦ ?_
    rw [← ENNReal.ofReal_add (le_max_left 0 _) (le_max_left 0 _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases le_or_gt 0 (invState x₀ N p.2 p.1 i) with h | h
    · rw [abs_of_nonneg h, max_eq_right h, max_eq_left (by linarith), zero_add]
    · rw [abs_of_neg h, max_eq_right (by linarith), max_eq_left h.le, add_zero]
  have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h_neg_fin N, h_pos_fin N⟩) hle_enn
  rwa [ENNReal.toReal_add (h_neg_fin N) (h_pos_fin N)] at hto

/-- Under finite long-run average cost, regular holding cost, and uniformly bounded demands,
the expected normalized terminal-initial inventory difference `(1 / N) * E[x_N^i - x_0^i]`
converges to `0`. -/
theorem tendsto_expected_terminal_invState_sub_div_zero {M : ℕ} (P : InventoryProblem M)
    (π : CausalPolicy M) [∀ k, IsMarkovKernel (π k)] (x₀ : Fin M → ℝ) (i : Fin M)
    (hc_nn : ∀ z ≥ 0, 0 ≤ P.c z) (hr_nn : ∀ j z, 0 ≤ P.r j z)
    (hr_meas : ∀ j, Measurable (P.r j)) (hri : IsRegularHoldingCost (P.r i))
    [IsProbabilityMeasure P.demandLaw]
    {B : ℝ} (hB_ae : ∀ k, ∀ᵐ w ∂P.demandLaw, (w k i : ℝ) ≤ B)
    (hfin : expectedInfiniteCostENN P π x₀ < ⊤) :
    Tendsto (fun N : ℕ ↦
      (∫ p, (invState x₀ N p.2 p.1 i - x₀ i)
        ∂(P.demandLaw ⊗ₘ rolloutKernel π x₀ N)) / (N : ℝ)) atTop (𝓝 0) := by
  have habs := tendsto_expected_terminal_abs_invState_div_zero P π x₀ i hc_nn hr_nn hr_meas
    hri hB_ae hfin
  have hx₀ : Tendsto (fun N : ℕ ↦ |x₀ i| / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat |x₀ i|
  have hbound : Tendsto (fun N : ℕ ↦
      (∫⁻ p, ENNReal.ofReal |invState x₀ N p.2 p.1 i|
        ∂(P.demandLaw ⊗ₘ rolloutKernel π x₀ N)).toReal / (N : ℝ) + |x₀ i| / (N : ℝ))
      atTop (𝓝 0) := by simpa using habs.add hx₀
  refine squeeze_zero_norm (fun N ↦ ?_) hbound
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (a := (N : ℝ)) (Nat.cast_nonneg N)]
  have h_le : |∫ p, (invState x₀ N p.2 p.1 i - x₀ i)
        ∂(P.demandLaw ⊗ₘ rolloutKernel π x₀ N)| ≤
      (∫⁻ p, ENNReal.ofReal |invState x₀ N p.2 p.1 i|
        ∂(P.demandLaw ⊗ₘ rolloutKernel π x₀ N)).toReal + |x₀ i| := by
    have hprob : IsProbabilityMeasure (P.demandLaw ⊗ₘ rolloutKernel π x₀ N) := inferInstance
    by_cases hint : Integrable (fun p : (ℕ → Fin M → ℝ≥0) × (Fin N → Fin M → ℝ≥0) ↦
        invState x₀ N p.2 p.1 i - x₀ i) (P.demandLaw ⊗ₘ rolloutKernel π x₀ N)
    · have hint_x : Integrable (fun p : (ℕ → Fin M → ℝ≥0) × (Fin N → Fin M → ℝ≥0) ↦
          invState x₀ N p.2 p.1 i) (P.demandLaw ⊗ₘ rolloutKernel π x₀ N) := by
        convert hint.add (integrable_const (x₀ i)) using 1; ext p; simp only [Pi.add_apply]; ring
      rw [integral_sub hint_x (integrable_const (x₀ i)), integral_const, measureReal_def,
        measure_univ, ENNReal.toReal_one, one_smul]
      refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
      have h_norm := norm_integral_le_integral_norm
        (f := fun p : (ℕ → Fin M → ℝ≥0) × (Fin N → Fin M → ℝ≥0) ↦ invState x₀ N p.2 p.1 i)
        (μ := P.demandLaw ⊗ₘ rolloutKernel π x₀ N)
      rw [Real.norm_eq_abs] at h_norm
      refine h_norm.trans_eq ?_
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ norm_nonneg _)
        hint_x.norm.aestronglyMeasurable]
      simp_rw [Real.norm_eq_abs]
    · rw [integral_undef hint, abs_zero]
      exact add_nonneg ENNReal.toReal_nonneg (abs_nonneg _)
  calc |∫ p, (invState x₀ N p.2 p.1 i - x₀ i) ∂(P.demandLaw ⊗ₘ rolloutKernel π x₀ N)| / (N : ℝ)
      ≤ ((∫⁻ p, ENNReal.ofReal |invState x₀ N p.2 p.1 i|
          ∂(P.demandLaw ⊗ₘ rolloutKernel π x₀ N)).toReal + |x₀ i|) / (N : ℝ) :=
        div_le_div_of_nonneg_right h_le (Nat.cast_nonneg N)
    _ = (∫⁻ p, ENNReal.ofReal |invState x₀ N p.2 p.1 i|
          ∂(P.demandLaw ⊗ₘ rolloutKernel π x₀ N)).toReal / (N : ℝ) + |x₀ i| / (N : ℝ) :=
        add_div _ _ _

end TerminalVanishing

/-! ## Positive witness on `Fin 2` -/

section PositiveWitness

/-- Fair Bernoulli step demand law `(1/2) δ₀ + (1/2) δ₁` on `ℝ≥0`. -/
noncomputable def bernoulliStepLaw : Measure ℝ≥0 :=
  ((1 / 2 : ℝ≥0∞) • Measure.dirac 0) + ((1 / 2 : ℝ≥0∞) • Measure.dirac 1)

instance bernoulliStepLaw_isProb : IsProbabilityMeasure bernoulliStepLaw := by
  refine ⟨?_⟩
  simp only [bernoulliStepLaw, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, measure_univ, mul_one, ENNReal.add_halves]

/-- Nontrivial two-location inventory problem with fixed-plus-linear ordering cost,
quadratic holding/backorder cost, and i.i.d. fair Bernoulli demands in `{0, 1}`. -/
noncomputable def twoLocationBernoulliProblem : InventoryProblem 2 where
  c := fun z ↦ (if 0 < z then (1 : ℝ) else 0) + 2 * z
  r := fun _ z ↦ z ^ 2
  demandLaw := Measure.infinitePi fun (_ : ℕ) ↦ Measure.infinitePi fun (_ : Fin 2) ↦
    bernoulliStepLaw

/-- Joint regularity witness on `twoLocationBernoulliProblem`. -/
theorem twoLocationBernoulliProblem_regular :
    IsRegularOrderingCost twoLocationBernoulliProblem.c ∧
      (∀ i, IsRegularHoldingCost (twoLocationBernoulliProblem.r i)) ∧
      IsIIDBoundedDemand twoLocationBernoulliProblem.demandLaw ∧
      IsIndependentBoundedDemand twoLocationBernoulliProblem.demandLaw ∧
      (∀ N, IsBoundedDemandUpTo N twoLocationBernoulliProblem.demandLaw) := by
  have hc : IsRegularOrderingCost twoLocationBernoulliProblem.c := by
    simpa [twoLocationBernoulliProblem] using
      isRegularOrderingCost_fixedPlusLinear (K := 1) (m := 2) zero_le_one zero_le_two
  have hr : ∀ i : Fin 2, IsRegularHoldingCost (twoLocationBernoulliProblem.r i) := by
    intro _
    refine isRegularHoldingCost_iff.mpr
      ⟨fun z ↦ sq_nonneg z, ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩, ?_⟩
    · dsimp [twoLocationBernoulliProblem]
      change (a * x + b * y) ^ 2 ≤ a * x ^ 2 + b * y ^ 2
      have hba : a = 1 - b := by linarith
      have hid : (a * x + b * y) ^ 2 = a * x ^ 2 + b * y ^ 2 - b * (1 - b) * (x - y) ^ 2 := by
        rw [hba]; ring
      rw [hid]
      linarith [mul_nonneg (mul_nonneg hb (by linarith : 0 ≤ 1 - b)) (sq_nonneg (x - y))]
    · have htend : Filter.Tendsto (fun z : ℝ ↦ ‖z‖ ^ 2) (Filter.cocompact ℝ) Filter.atTop :=
        (tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cocompact_atTop
      simpa [twoLocationBernoulliProblem, Real.norm_eq_abs, sq_abs] using htend
  have hind : ProbabilityTheory.iIndepFun
      (fun (p : ℕ × Fin 2) (w : ℕ → Fin 2 → ℝ≥0) ↦ w p.1 p.2)
      twoLocationBernoulliProblem.demandLaw := by
    simpa [twoLocationBernoulliProblem] using
      ProbabilityTheory.iIndepFun_uncurry_infinitePi'
        (fun (_ : ℕ) (_ : Fin 2) ↦ bernoulliStepLaw) (X := fun _ _ x ↦ x)
        (fun _ _ ↦ measurable_id)
  have hprob : IsProbabilityMeasure twoLocationBernoulliProblem.demandLaw := by
    dsimp [twoLocationBernoulliProblem]; infer_instance
  have hmap : ∀ k (i : Fin 2),
      twoLocationBernoulliProblem.demandLaw.map (fun w ↦ w k i) = bernoulliStepLaw := by
    intro k i
    have hm_eval : (fun w : ℕ → Fin 2 → ℝ≥0 ↦ w k i) =
        (fun row : Fin 2 → ℝ≥0 ↦ row i) ∘ (fun w ↦ w k) := rfl
    rw [twoLocationBernoulliProblem, hm_eval, ← Measure.map_map (measurable_pi_apply i)
      (measurable_pi_apply k), Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
  have hae_bound : ∀ k (i : Fin 2),
      ∀ᵐ w ∂twoLocationBernoulliProblem.demandLaw, (w k i : ℝ) ≤ 1 := by
    intro k i
    have hms : MeasurableSet {x : ℝ≥0 | (x : ℝ) ≤ 1} :=
      measurableSet_le NNReal.continuous_coe.measurable measurable_const
    have hm1 : Measurable (fun w : ℕ → Fin 2 → ℝ≥0 ↦ w k i) :=
      (measurable_pi_apply i).comp (measurable_pi_apply k)
    change ∀ᵐ w ∂twoLocationBernoulliProblem.demandLaw, (fun x : ℝ≥0 ↦ (x : ℝ) ≤ 1) (w k i)
    rw [← ae_map_iff hm1.aemeasurable hms, hmap k i, ae_iff]
    simp [bernoulliStepLaw]
  have hiid : IsIIDBoundedDemand twoLocationBernoulliProblem.demandLaw :=
    isIIDBoundedDemand_iff.mpr ⟨hprob, hind, fun k i ↦ by rw [hmap k i, hmap 0 i], ⟨1, hae_bound⟩⟩
  exact ⟨hc, hr, hiid, hiid.isIndependentBoundedDemand,
    fun N ↦ hiid.isIndependentBoundedDemand.isBoundedDemandUpTo N⟩

/-- Constant-zero orders incur finite expected finite-horizon cost on any regular problem with
bounded demands up to `N`. -/
theorem expectedFiniteCostENN_zeroPolicy_lt_top {M : ℕ} (P : InventoryProblem M)
    (hc : IsRegularOrderingCost P.c) (hr : ∀ i, IsRegularHoldingCost (P.r i))
    (x₀ : Fin M → ℝ) (N : ℕ) (hdem : IsBoundedDemandUpTo N P.demandLaw) :
    expectedFiniteCostENN P
      (deterministicMarkovPolicy (fun _ _ _ ↦ 0) (fun _ ↦ measurable_const)).toCausal
      x₀ N < ⊤ := by
  obtain ⟨hprob, B, hB⟩ := (isBoundedDemandUpTo_iff N).mp hdem
  have hc_meas : Measurable P.c := (isRegularOrderingCost_iff.mp hc).2.1
  let f : (k : ℕ) → (Fin M → ℝ) → (Fin k → Fin M → ℝ≥0) → (Fin M → ℝ≥0) := fun _ _ _ ↦ 0
  have hf : ∀ k, Measurable (Function.uncurry (f k)) := fun _ ↦ measurable_const
  let g₀ : ℕ → (Fin M → ℝ) → (Fin M → ℝ≥0) := fun _ _ ↦ 0
  have hpol : (deterministicMarkovPolicy g₀ (fun _ ↦ measurable_const)).toCausal =
      deterministicCausalPolicy f hf :=
    deterministicMarkovPolicy_toCausal g₀ (fun _ ↦ measurable_const) hf
  have h_bd : ∀ᵐ w ∂P.demandLaw, ∀ k : Fin N, ∀ i : Fin M, (w k i : ℝ) ≤ max 0 B := by
    rw [ae_all_iff]; intro k; rw [ae_all_iff]; intro i
    filter_upwards [hB k k.isLt i] with w hw using hw.trans (le_max_right 0 B)
  have hR_bdd : ∀ i : Fin M, ∃ R_i : ℝ,
      ∀ z ∈ Set.Icc (x₀ i - (N : ℝ) * max 0 B) (x₀ i), P.r i z ≤ R_i := fun i ↦
    (hr i).bddAbove_Icc _ _
  choose R_i hR_i using hR_bdd
  let C_tot : ℝ := P.c 0 + ∑ i : Fin M, max 0 (R_i i)
  have hm_all : Measurable (fun p : (Fin N → Fin M → ℝ≥0) × (ℕ → Fin M → ℝ≥0) ↦
      finiteAvgCostENN P x₀ N p.1 p.2) :=
    measurable_finiteAvgCostENN P x₀ N hc_meas fun i ↦ (hr i).measurable
  have hdet : ∀ (n : ℕ) (w : ℕ → Fin M → ℝ≥0) (j : Fin n) (i : Fin M),
      deterministicTrajectory f x₀ n w j i = 0 := by
    intro n w; induction n with
    | zero => intro j; exact j.elim0
    | succ n ih =>
      intro j i; refine Fin.lastCases ?_ ?_ j
      · simp [deterministicTrajectory_succ, f]
      · intro j'; simpa [deterministicTrajectory_succ] using ih j' i
  have h_le : ∀ᵐ w ∂P.demandLaw,
      ∫⁻ u, finiteAvgCostENN P x₀ N u w
        ∂(rolloutKernel (deterministicMarkovPolicy g₀ (fun _ ↦ measurable_const)).toCausal
          x₀ N w) ≤ ENNReal.ofReal C_tot := by
    filter_upwards [h_bd] with w hw
    have hm_u : Measurable (fun u ↦ finiteAvgCostENN P x₀ N u w) :=
      hm_all.comp (measurable_id.prodMk measurable_const)
    rw [rolloutKernel_congr hpol x₀ N, rolloutKernel_deterministic f hf x₀ N w,
      lintegral_dirac' _ hm_u]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    let u_tr := deterministicTrajectory f x₀ N w
    have hstage : ∀ k : Fin N,
        stageCostENN P x₀ k (fun j ↦ u_tr (Fin.castLE k.isLt j)) w ≤ ENNReal.ofReal C_tot := by
      intro k
      rw [stageCostENN_eq_ofReal_invState]
      refine ENNReal.ofReal_le_ofReal ?_
      have hlast : ∑ i : Fin M, ((fun j ↦ u_tr (Fin.castLE k.isLt j)) (Fin.last k) i : ℝ) = 0 := by
        simp [u_tr, hdet]
      rw [hlast]
      refine add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ ?_)
      have hmem : invState x₀ ((k : ℕ) + 1) (fun j ↦ u_tr (Fin.castLE k.isLt j)) w i ∈
          Set.Icc (x₀ i - (N : ℝ) * max 0 B) (x₀ i) := by
        rw [invState_apply]
        have hu0 : ∀ j : Fin ((k : ℕ) + 1), (u_tr (Fin.castLE k.isLt j) i : ℝ) = 0 := fun j ↦ by
          simp [u_tr, hdet]
        simp_rw [hu0, zero_sub, Finset.sum_neg_distrib]
        constructor
        · have hwsum : ∑ j : Fin ((k : ℕ) + 1), (w j i : ℝ) ≤ (N : ℝ) * max 0 B := by
            calc ∑ j : Fin ((k : ℕ) + 1), (w j i : ℝ)
                ≤ ∑ _j : Fin ((k : ℕ) + 1), max 0 B := Finset.sum_le_sum fun j _ ↦
                  hw (Fin.castLE k.isLt j) i
              _ = (((k : ℕ) + 1 : ℕ) : ℝ) * max 0 B := by simp [nsmul_eq_mul]
              _ ≤ (N : ℝ) * max 0 B :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast k.isLt) (le_max_left 0 B)
          linarith
        · linarith [Finset.sum_nonneg (s := Finset.univ)
            fun (j : Fin ((k : ℕ) + 1)) _ ↦ NNReal.coe_nonneg (w j i)]
      exact (hR_i i _ hmem).trans (le_max_right 0 (R_i i))
    calc finiteAvgCostENN P x₀ N u_tr w
        ≤ (1 / (N : ℝ≥0∞)) * ∑ _k : Fin N, ENNReal.ofReal C_tot := by
          rw [finiteAvgCostENN_def]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hstage k) zero_le
      _ = ENNReal.ofReal C_tot := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← mul_assoc, one_div]
          rw [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hN.ne') (ENNReal.natCast_ne_top N),
            one_mul]
  rw [expectedFiniteCostENN_def]
  calc ∫⁻ w, ∫⁻ u, finiteAvgCostENN P x₀ N u w
          ∂(rolloutKernel (deterministicMarkovPolicy g₀ (fun _ ↦ measurable_const)).toCausal
            x₀ N w) ∂P.demandLaw
      ≤ ∫⁻ _w, ENNReal.ofReal C_tot ∂P.demandLaw := lintegral_mono_ae h_le
    _ = ENNReal.ofReal C_tot := by simp
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- Constant-zero orders incur finite expected cost on `twoLocationBernoulliProblem`. -/
theorem twoLocationBernoulliProblem_finite_cost (x₀ : Fin 2 → ℝ) (N : ℕ) :
    expectedFiniteCostENN twoLocationBernoulliProblem
      (deterministicMarkovPolicy (fun _ _ _ ↦ 0) (fun _ ↦ measurable_const)).toCausal
      x₀ N < ⊤ :=
  expectedFiniteCostENN_zeroPolicy_lt_top twoLocationBernoulliProblem
    twoLocationBernoulliProblem_regular.1 twoLocationBernoulliProblem_regular.2.1 x₀ N
    (twoLocationBernoulliProblem_regular.2.2.2.2 N)

end PositiveWitness

end Optimization.InventoryControl

