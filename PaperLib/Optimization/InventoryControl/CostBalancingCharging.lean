module

public import PaperLib.Optimization.InventoryControl.CostBalancing
public import PaperLib.Optimization.InventoryControl.BellmanOptimality

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Stochastic Inventory Control: Pathwise Charging and Stage Disintegration for Cost Balancing

Pathwise cumulative-order charging inequalities, coupled stage-`k` rollout disintegration, and
one-step balancing inequalities for the single-location randomized cost-balancing policy of
Levi--Pál--Roundy--Shmoys (2007) and Levi--Shi (2013).

## Main declarations

- `Optimization.InventoryControl.cumOrders`, `sum_marginalHoldingCost_lt_le`,
  `sum_oneStepBacklogCost_ge_le`, `sum_fixedCost_crossing_le`: pathwise cumulative-order charging
  inequalities for marginal holding, one-step backlog, and setup costs.
- `Optimization.InventoryControl.lintegral_cb_pair_stage_eq`,
  `costBalancingPolicy_stage_le`, `finiteAvgCostENN_pwLinear_eq_marginal`: stage-`k` coupled
  disintegration, one-step balancing inequalities (`2` for `K = 0`, `3` for `0 ≤ K`), and exact
  `ℝ≥0∞` marginal decomposition of `finiteAvgCostENN`.
- `Optimization.InventoryControl.pathwise_charging_witness`: concrete positive witness on `Fin 2`
  verifying strict positivity and the pathwise holding, backlog, and setup charging inequalities.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace Optimization.InventoryControl

/-! ### 1. Pathwise cumulative-order charging inequalities -/

section PathwiseCharging

/-- Cumulative scalar orders strictly prior to period `k` along `u : Fin N → ℝ≥0`. -/
def cumOrders {N : ℕ} (u : Fin N → ℝ≥0) (k : ℕ) : ℝ :=
  ∑ j : Fin N, if (j : ℕ) < k then (u j : ℝ) else 0

lemma cumOrders_def {N : ℕ} (u : Fin N → ℝ≥0) (k : ℕ) :
    cumOrders u k = ∑ j : Fin N, if (j : ℕ) < k then (u j : ℝ) else 0 := by rfl

@[simp, grind =]
lemma cumOrders_zero {N : ℕ} (u : Fin N → ℝ≥0) : cumOrders u 0 = 0 := by
  simp [cumOrders_def]

lemma cumOrders_nonneg {N : ℕ} (u : Fin N → ℝ≥0) (k : ℕ) : 0 ≤ cumOrders u k :=
  Finset.sum_nonneg fun j _ ↦ by
    by_cases h : (j : ℕ) < k <;> simp [h]

lemma cumOrders_succ {N : ℕ} (u : Fin N → ℝ≥0) (k : Fin N) :
    cumOrders u ((k : ℕ) + 1) = cumOrders u k + (u k : ℝ) := by
  have hpt : ∀ j : Fin N,
      (if (j : ℕ) < (k : ℕ) + 1 then (u j : ℝ) else 0) =
        (if (j : ℕ) < (k : ℕ) then (u j : ℝ) else 0) + (if j = k then (u j : ℝ) else 0) := by
    intro j
    by_cases hjk : j = k
    · subst hjk; simp
    · have hne : (j : ℕ) ≠ (k : ℕ) := fun h ↦ hjk (Fin.ext h)
      have hiff : ((j : ℕ) < (k : ℕ) + 1) ↔ ((j : ℕ) < (k : ℕ)) := by omega
      simp [hjk, hiff]
  simp only [cumOrders_def]
  simp_rw [hpt]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

lemma cumOrders_mono {N : ℕ} (u : Fin N → ℝ≥0) : Monotone (cumOrders u) := by
  intro k₁ k₂ hk
  simp only [cumOrders_def]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  split_ifs with h1 h2
  · exact le_rfl
  · omega
  · exact (u j).coe_nonneg
  · exact le_rfl

private lemma cumDemRange_split_cb (w : ℕ → ℝ≥0) {k n : ℕ} (hkn : k ≤ n) :
    cumDemRange w 0 n = (∑ j ∈ Finset.range k, (w j : ℝ)) + cumDemRange w k n := by
  simp only [cumDemRange_def]
  have hdisj : Disjoint (Finset.range k) (Finset.Icc k n) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    rw [Finset.mem_range] at hj1; rw [Finset.mem_Icc] at hj2; omega
  have hunion : Finset.range k ∪ Finset.Icc k n = Finset.Icc 0 n := by
    ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]; omega
  rw [← Finset.sum_union hdisj, hunion]

private lemma scalarState_sub_cumDemRange_cb (x₀ : ℝ) {N : ℕ} (u : Fin N → ℝ≥0) (w : ℕ → ℝ≥0)
    {k n : ℕ} (hkn : k ≤ n) (hn : n < N) :
    scalarState x₀ u w k - cumDemRange w k n =
      x₀ + cumOrders u k - cumDemRange w 0 n := by
  have hkN : k ≤ N := hkn.trans hn.le
  rw [scalarState_def, cumOrders_def, cumDemRange_split_cb w hkn]
  have hsplit : (∑ j : Fin N, if (j : ℕ) < k then ((u j : ℝ) - (w j : ℝ)) else 0) =
      (∑ j : Fin N, if (j : ℕ) < k then (u j : ℝ) else 0) -
        (∑ j : Fin N, if (j : ℕ) < k then (w j : ℝ) else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  rw [hsplit]
  have hw_filt : (∑ j : Fin N, if (j : ℕ) < k then (w j : ℝ) else 0) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < k), (w j : ℝ) := by
    rw [Finset.sum_filter]
  have hw_eq2 : ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < k), (w j : ℝ) =
      ∑ j ∈ Finset.range k, (w j : ℝ) := by
    refine Finset.sum_bij (fun (j : Fin N) _ ↦ (j : ℕ)) ?_ ?_ ?_ ?_
    · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
    · intro j₁ _ j₂ _ h; exact Fin.ext h
    · intro m hm
      exact ⟨⟨m, (Finset.mem_range.mp hm).trans_le hkN⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩
    · intro _ _; rfl
  linarith [hw_filt, hw_eq2]

private lemma scalarState_add_eq_cumOrders (x₀ : ℝ) {N : ℕ} (u : Fin N → ℝ≥0) (w : ℕ → ℝ≥0)
    (k : Fin N) :
    scalarState x₀ u w k + (u k : ℝ) =
      x₀ + cumOrders u ((k : ℕ) + 1) -
        ∑ j : Fin N, if (j : ℕ) < (k : ℕ) then (w j : ℝ) else 0 := by
  rw [scalarState_def, cumOrders_succ u k, cumOrders_def]
  have hsplit : (∑ j : Fin N, if (j : ℕ) < (k : ℕ) then ((u j : ℝ) - (w j : ℝ)) else 0) =
      (∑ j : Fin N, if (j : ℕ) < (k : ℕ) then (u j : ℝ) else 0) -
        (∑ j : Fin N, if (j : ℕ) < (k : ℕ) then (w j : ℝ) else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  linarith [hsplit]

/-- Pathwise holding-cost charging inequality: summing `marginalHoldingCost` over stages `k` where
`cumOrders u (k + 1) < cumOrders u_star (k + 1)` never exceeds the full marginal holding cost of
`u_star`. -/
theorem sum_marginalHoldingCost_lt_le {N : ℕ} {a m : ℝ} (ha : 0 ≤ a) (hm : 0 ≤ m)
    (x₀ : ℝ) (u u_star : Fin N → ℝ≥0) (w : ℕ → ℝ≥0) :
    ∑ k : Fin N, (if cumOrders u ((k : ℕ) + 1) < cumOrders u_star ((k : ℕ) + 1) then
        marginalHoldingCost N a m k (scalarState x₀ u w k) (u k) w else 0) ≤
      ∑ k : Fin N, marginalHoldingCost N a m k (scalarState x₀ u_star w k) (u_star k) w := by
  have hrewrite : ∀ (v : Fin N → ℝ≥0) (k : Fin N),
      marginalHoldingCost N a m k (scalarState x₀ v w k) (v k) w =
        ∑ n ∈ Finset.range N, if (k : ℕ) ≤ n then
          adjHoldingWeight N a m n *
            (max 0 (x₀ + cumOrders v ((k : ℕ) + 1) - cumDemRange w 0 n) -
              max 0 (x₀ + cumOrders v k - cumDemRange w 0 n)) else 0 := fun v k ↦ by
    rw [marginalHoldingCost_eq_posPart_sub N a m k _ (v k).coe_nonneg w]
    have hIco : Finset.Ico (k : ℕ) N = (Finset.range N).filter (fun n ↦ (k : ℕ) ≤ n) := by
      ext n; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega
    rw [hIco, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    split_ifs with hkn
    · have hsub := scalarState_sub_cumDemRange_cb x₀ v w hkn (Finset.mem_range.mp hn)
      have hsub' : scalarState x₀ v w k + (v k : ℝ) - cumDemRange w k n =
          x₀ + cumOrders v ((k : ℕ) + 1) - cumDemRange w 0 n := by
        rw [cumOrders_succ v k]; linarith
      rw [hsub, hsub']
    · rfl
  have hLHS : (∑ k : Fin N, if cumOrders u ((k : ℕ) + 1) < cumOrders u_star ((k : ℕ) + 1) then
        marginalHoldingCost N a m k (scalarState x₀ u w k) (u k) w else 0) =
      ∑ n ∈ Finset.range N, adjHoldingWeight N a m n *
        ∑ k ∈ (Finset.range (n + 1)).filter
            (fun k ↦ cumOrders u (k + 1) < cumOrders u_star (k + 1)),
          (max 0 (x₀ + cumOrders u (k + 1) - cumDemRange w 0 n) -
            max 0 (x₀ + cumOrders u k - cumDemRange w 0 n)) := by
    have h1 : ∀ k : Fin N,
        (if cumOrders u ((k : ℕ) + 1) < cumOrders u_star ((k : ℕ) + 1) then
            marginalHoldingCost N a m k (scalarState x₀ u w k) (u k) w else 0) =
          ∑ n ∈ Finset.range N,
            if (k : ℕ) ≤ n ∧ cumOrders u ((k : ℕ) + 1) < cumOrders u_star ((k : ℕ) + 1) then
              adjHoldingWeight N a m n *
                (max 0 (x₀ + cumOrders u ((k : ℕ) + 1) - cumDemRange w 0 n) -
                  max 0 (x₀ + cumOrders u k - cumDemRange w 0 n)) else 0 := fun k ↦ by
      rw [hrewrite u k]
      by_cases hlt : cumOrders u ((k : ℕ) + 1) < cumOrders u_star ((k : ℕ) + 1) <;> simp [hlt]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hnN : n < N := Finset.mem_range.mp hn
    rw [Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_bij (fun (k : Fin N) _ ↦ (k : ℕ)) ?_ ?_ ?_ ?_
    · intro k hk
      obtain ⟨_, hk1, hk2⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk1), hk2⟩
    · intro k₁ _ k₂ _ h; exact Fin.ext h
    · intro t ht
      obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
      have htle : t ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht1)
      exact ⟨⟨t, htle.trans_lt hnN⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htle, ht2⟩, rfl⟩
    · intro _ _; rfl
  have hRHS : (∑ k : Fin N, marginalHoldingCost N a m k (scalarState x₀ u_star w k) (u_star k) w) =
      ∑ n ∈ Finset.range N, adjHoldingWeight N a m n *
        (max 0 (x₀ + cumOrders u_star (n + 1) - cumDemRange w 0 n) -
          max 0 (x₀ - cumDemRange w 0 n)) := by
    simp_rw [hrewrite u_star]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hnN : n < N := Finset.mem_range.mp hn
    have hbij : (∑ k : Fin N, if (k : ℕ) ≤ n then
        adjHoldingWeight N a m n *
          (max 0 (x₀ + cumOrders u_star ((k : ℕ) + 1) - cumDemRange w 0 n) -
            max 0 (x₀ + cumOrders u_star k - cumDemRange w 0 n)) else 0) =
        adjHoldingWeight N a m n * ∑ k ∈ Finset.range (n + 1),
          (max 0 (x₀ + cumOrders u_star (k + 1) - cumDemRange w 0 n) -
            max 0 (x₀ + cumOrders u_star k - cumDemRange w 0 n)) := by
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_bij (fun (k : Fin N) _ ↦ (k : ℕ)) ?_ ?_ ?_ ?_
      · intro k hk; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hk).2)
      · intro k₁ _ k₂ _ h; exact Fin.ext h
      · intro t ht
        have htle : t ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
        exact ⟨⟨t, htle.trans_lt hnN⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htle⟩, rfl⟩
      · intro _ _; rfl
    rw [hbij, Finset.sum_range_sub
      (fun t ↦ max 0 (x₀ + cumOrders u_star t - cumDemRange w 0 n)) (n + 1),
      cumOrders_zero, add_zero]
  rw [hLHS, hRHS]
  refine Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left ?_ (adjHoldingWeight_nonneg ha hm n)
  let S := (Finset.range (n + 1)).filter (fun k ↦ cumOrders u (k + 1) < cumOrders u_star (k + 1))
  let g : ℕ → ℝ := fun t ↦ max 0 (x₀ + cumOrders u t - cumDemRange w 0 n)
  have hg_step_nn : ∀ k : ℕ, 0 ≤ g (k + 1) - g k := fun k ↦ by
    dsimp only [g]
    have hle := cumOrders_mono u (Nat.le_succ k)
    exact sub_nonneg.mpr (max_le_max le_rfl (by linarith))
  change ∑ k ∈ S, (g (k + 1) - g k) ≤ _
  by_cases hS : S.Nonempty
  · let k_max := S.max' hS
    have hk_mem : k_max ∈ S := Finset.max'_mem S hS
    obtain ⟨hk_rn, hk_lt⟩ := Finset.mem_filter.mp hk_mem
    have hk_le_n : k_max ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_rn)
    have hsub_S : S ⊆ Finset.range (k_max + 1) := fun k hk ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S k hk))
    calc ∑ k ∈ S, (g (k + 1) - g k)
        ≤ ∑ k ∈ Finset.range (k_max + 1), (g (k + 1) - g k) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_S fun k _ _ ↦ hg_step_nn k
      _ = g (k_max + 1) - g 0 := Finset.sum_range_sub g (k_max + 1)
      _ ≤ max 0 (x₀ + cumOrders u_star (n + 1) - cumDemRange w 0 n) -
            max 0 (x₀ - cumDemRange w 0 n) := by
          dsimp only [g]
          rw [cumOrders_zero, add_zero]
          have hustar_le : cumOrders u_star (k_max + 1) ≤ cumOrders u_star (n + 1) :=
            cumOrders_mono u_star (Nat.succ_le_succ hk_le_n)
          exact sub_le_sub_right (max_le_max le_rfl (by linarith)) _
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sum_empty]
    have h0_le : 0 ≤ cumOrders u_star (n + 1) := cumOrders_nonneg u_star (n + 1)
    exact sub_nonneg.mpr (max_le_max le_rfl (by linarith))

/-- Pathwise backlog-cost charging inequality: whenever
`cumOrders u_star (k + 1) ≤ cumOrders u (k + 1)`, post-order inventory under `u` dominates that
under `u_star`, so `oneStepBacklogCost` under `u` is at most that under `u_star`. -/
theorem sum_oneStepBacklogCost_ge_le {N : ℕ} {b m : ℝ} (hm : 0 ≤ m) (hmb : m ≤ b)
    (x₀ : ℝ) (u u_star : Fin N → ℝ≥0) (w : ℕ → ℝ≥0) :
    ∑ k : Fin N, (if cumOrders u_star ((k : ℕ) + 1) ≤ cumOrders u ((k : ℕ) + 1) then
        oneStepBacklogCost N b m k (scalarState x₀ u w k) (u k) w else 0) ≤
      ∑ k : Fin N, oneStepBacklogCost N b m k (scalarState x₀ u_star w k) (u_star k) w := by
  refine Finset.sum_le_sum fun k _ ↦ ?_
  split_ifs with hge
  · rw [oneStepBacklogCost_def, oneStepBacklogCost_def]
    refine mul_le_mul_of_nonneg_left ?_ (adjBacklogWeight_nonneg hm hmb k)
    have h1 := scalarState_add_eq_cumOrders x₀ u w k
    have h2 := scalarState_add_eq_cumOrders x₀ u_star w k
    exact max_le_max le_rfl (by linarith)
  · exact oneStepBacklogCost_nonneg hm hmb k _ _ w

/-- Pathwise fixed-cost crossing inequality: every period `k` at which cumulative orders of `u`
cross `cumOrders u_star (k + 1)` from strictly below (`cumOrders u k < cumOrders u_star (k + 1) ≤
cumOrders u (k + 1)`) maps injectively to the most recent positive order of `u_star` up to `k`. -/
theorem sum_fixedCost_crossing_le {N : ℕ} {K : ℝ} (hK : 0 ≤ K) (u u_star : Fin N → ℝ≥0) :
    ∑ k : Fin N, K * (if cumOrders u k < cumOrders u_star ((k : ℕ) + 1) ∧
        cumOrders u_star ((k : ℕ) + 1) ≤ cumOrders u ((k : ℕ) + 1) then 1 else 0) ≤
      ∑ k : Fin N, K * (if 0 < (u_star k : ℝ) then 1 else 0) := by
  classical
  let C : Finset (Fin N) := Finset.univ.filter fun k : Fin N ↦
    cumOrders u k < cumOrders u_star ((k : ℕ) + 1) ∧
      cumOrders u_star ((k : ℕ) + 1) ≤ cumOrders u ((k : ℕ) + 1)
  let P_pos : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ 0 < (u_star j : ℝ)
  have hL : (∑ k : Fin N, K * (if cumOrders u k < cumOrders u_star ((k : ℕ) + 1) ∧
      cumOrders u_star ((k : ℕ) + 1) ≤ cumOrders u ((k : ℕ) + 1) then (1 : ℝ) else 0)) =
      K * (C.card : ℝ) := by
    rw [← Finset.mul_sum, ← Finset.sum_filter]; simp [C, nsmul_eq_mul]
  have hR : (∑ k : Fin N, K * (if 0 < (u_star k : ℝ) then (1 : ℝ) else 0)) =
      K * (P_pos.card : ℝ) := by
    rw [← Finset.mul_sum, ← Finset.sum_filter]; simp [P_pos, nsmul_eq_mul]
  rw [hL, hR]
  refine mul_le_mul_of_nonneg_left ?_ hK
  suffices hcard : C.card ≤ P_pos.card by exact_mod_cast hcard
  have hne_prev : ∀ k ∈ C, (P_pos.filter (fun j ↦ j ≤ k)).Nonempty := fun k hk ↦ by
    have hlt : 0 < cumOrders u_star ((k : ℕ) + 1) :=
      (cumOrders_nonneg u k).trans_lt (Finset.mem_filter.mp hk).2.1
    rw [cumOrders_def] at hlt
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hsum0 : (∑ j : Fin N, if (j : ℕ) < (k : ℕ) + 1 then (u_star j : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      split_ifs with hjk
      · have hj_le : j ≤ k := Nat.lt_succ_iff.mp hjk
        by_contra hnz
        have hpos : 0 < (u_star j : ℝ) :=
          lt_of_le_of_ne (u_star j).coe_nonneg (Ne.symm hnz)
        have hmem : j ∈ P_pos.filter (fun l ↦ l ≤ k) :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩, hj_le⟩
        rw [hemp] at hmem
        exact Finset.notMem_empty j hmem
      · rfl
    linarith
  let φ : Fin N → Fin N := fun k ↦
    if hk : k ∈ C then (P_pos.filter (fun j ↦ j ≤ k)).max' (hne_prev k hk) else k
  have hstrict : ∀ {k₁ k₂ : Fin N}, k₁ ∈ C → k₂ ∈ C → k₁ < k₂ → φ k₁ < φ k₂ :=
    fun {k₁ k₂} hk₁ hk₂ hlt ↦ by
      have hφ1 : φ k₁ = (P_pos.filter (fun j ↦ j ≤ k₁)).max' (hne_prev k₁ hk₁) := by
        simp only [φ, hk₁, ↓reduceDIte]
      have hφ2 : φ k₂ = (P_pos.filter (fun j ↦ j ≤ k₂)).max' (hne_prev k₂ hk₂) := by
        simp only [φ, hk₂, ↓reduceDIte]
      have hφ1_le : φ k₁ ≤ k₁ := by
        rw [hφ1]; exact (Finset.mem_filter.mp (Finset.max'_mem _ (hne_prev k₁ hk₁))).2
      have hgap : cumOrders u_star ((k₁ : ℕ) + 1) < cumOrders u_star ((k₂ : ℕ) + 1) := by
        have hc1 := (Finset.mem_filter.mp hk₁).2.2
        have hc2 := (Finset.mem_filter.mp hk₂).2.1
        have hmono := cumOrders_mono u (Nat.succ_le_of_lt hlt)
        linarith
      have hex_mid : ∃ j : Fin N, k₁ < j ∧ j ≤ k₂ ∧ 0 < (u_star j : ℝ) := by
        by_contra hnone; push Not at hnone
        have heq_sum : cumOrders u_star ((k₂ : ℕ) + 1) = cumOrders u_star ((k₁ : ℕ) + 1) := by
          simp only [cumOrders_def]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hj1 : (j : ℕ) < (k₁ : ℕ) + 1
          · have hj2 : (j : ℕ) < (k₂ : ℕ) + 1 := hj1.trans (Nat.succ_lt_succ hlt)
            simp [hj1, hj2]
          · by_cases hj2 : (j : ℕ) < (k₂ : ℕ) + 1
            · have hgt : k₁ < j := Nat.lt_of_not_ge (fun hle ↦ hj1 (Nat.lt_succ_of_le hle))
              have hle2 : j ≤ k₂ := Nat.lt_succ_iff.mp hj2
              have h0 : (u_star j : ℝ) = 0 :=
                le_antisymm (hnone j hgt hle2) (u_star j).coe_nonneg
              simp [hj1, hj2, h0]
            · simp [hj1, hj2]
        linarith
      obtain ⟨j, hj_gt, hj_le, hj_pos⟩ := hex_mid
      have hj_mem : j ∈ P_pos.filter (fun l ↦ l ≤ k₂) :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_pos⟩, hj_le⟩
      have hj_le_φ2 : j ≤ φ k₂ := by rw [hφ2]; exact Finset.le_max' _ j hj_mem
      exact lt_of_le_of_lt hφ1_le (lt_of_lt_of_le hj_gt hj_le_φ2)
  refine Finset.card_le_card_of_injOn φ (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_)
  · have hkC : k ∈ C := hk
    have hφ : φ k = (P_pos.filter (fun j ↦ j ≤ k)).max' (hne_prev k hkC) := by
      simp only [φ, hkC, ↓reduceDIte]
    rw [hφ]
    exact (Finset.mem_filter.mp (Finset.max'_mem _ (hne_prev k hkC))).1
  · rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exact absurd heq (hstrict hk₁ hk₂ hlt).ne
    · rfl
    · exact absurd heq.symm (hstrict hk₂ hk₁ hgt).ne

end PathwiseCharging

/-! ### 2. Stage-`k` disintegration and one-step balancing inequalities -/

section StageDisintegration

/-- Joint measurability of `marginalHoldingCost` in `(x, y, Δ, w_s)`. -/
lemma measurable_marginalHoldingCost_cb (N : ℕ) (a m : ℝ) (k : ℕ) :
    Measurable (fun q : ℝ × ℝ × ℝ × (ℕ → ℝ≥0) ↦
      marginalHoldingCost N a m k q.1 q.2.1 q.2.2.2) := by
  simp_rw [marginalHoldingCost_def]
  refine Finset.measurable_sum (Finset.Ico k N) fun n _ ↦ measurable_const.mul ?_
  refine measurable_const.max (measurable_snd.fst.sub (measurable_const.max ?_))
  have hm_cum : Measurable (fun w : ℕ → ℝ≥0 ↦ cumDemRange w k n) := by
    simp_rw [cumDemRange_def]
    exact Finset.measurable_sum (Finset.Icc k n) fun j _ ↦
      NNReal.continuous_coe.measurable.comp (measurable_pi_apply j)
  exact (hm_cum.comp measurable_snd.snd.snd).sub measurable_fst

/-- Joint measurability of `oneStepBacklogCost` in `(x, y, Δ, w_s)`. -/
lemma measurable_oneStepBacklogCost_cb (N : ℕ) (b m : ℝ) (k : ℕ) :
    Measurable (fun q : ℝ × ℝ × ℝ × (ℕ → ℝ≥0) ↦
      oneStepBacklogCost N b m k q.1 q.2.1 q.2.2.2) := by
  simp_rw [oneStepBacklogCost_def]
  refine measurable_const.mul (measurable_const.max ?_)
  exact (NNReal.continuous_coe.measurable.comp
    ((measurable_pi_apply k).comp measurable_snd.snd.snd)).sub
    (measurable_fst.add measurable_snd.fst)

/-- Integrability of `marginalHoldingCost` under any probability measure `μ`. -/
lemma integrable_marginalHoldingCost_cb {μ : Measure (ℕ → ℝ≥0)} [IsProbabilityMeasure μ]
    {N : ℕ} {a m : ℝ} (ha : 0 ≤ a) (hm : 0 ≤ m) (k : ℕ) (x u : ℝ) :
    Integrable (fun w ↦ marginalHoldingCost N a m k x u w) μ := by
  have hm_tup : Measurable (fun w : ℕ → ℝ≥0 ↦ (x, u, (0 : ℝ), w)) :=
    measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hmeas : Measurable (fun w ↦ marginalHoldingCost N a m k x u w) :=
    (measurable_marginalHoldingCost_cb N a m k).comp hm_tup
  refine Integrable.of_bound hmeas.aestronglyMeasurable
    ((∑ n ∈ Finset.Ico k N, adjHoldingWeight N a m n) * max 0 u)
    (Eventually.of_forall fun w ↦ ?_)
  rw [Real.norm_of_nonneg (marginalHoldingCost_nonneg ha hm k x u w), marginalHoldingCost_def,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left ?_ (adjHoldingWeight_nonneg ha hm n)
  exact max_le_max le_rfl (by linarith [le_max_left 0 (cumDemRange w k n - x)])

/-- Integrability of `oneStepBacklogCost` under bounded demand at period `k`. -/
lemma integrable_oneStepBacklogCost_cb {μ : Measure (ℕ → ℝ≥0)} [IsProbabilityMeasure μ]
    {N : ℕ} {b m B : ℝ} (hm : 0 ≤ m) (hmb : m ≤ b) (k : ℕ) (x u : ℝ)
    (hB : ∀ᵐ w ∂μ, (w k : ℝ) ≤ B) :
    Integrable (fun w ↦ oneStepBacklogCost N b m k x u w) μ := by
  have hm_tup : Measurable (fun w : ℕ → ℝ≥0 ↦ (x, u, (0 : ℝ), w)) :=
    measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hmeas : Measurable (fun w ↦ oneStepBacklogCost N b m k x u w) :=
    (measurable_oneStepBacklogCost_cb N b m k).comp hm_tup
  refine Integrable.of_bound hmeas.aestronglyMeasurable
    (adjBacklogWeight N b m k * max 0 (B - (x + u))) ?_
  filter_upwards [hB] with w hw
  rw [Real.norm_of_nonneg (oneStepBacklogCost_nonneg hm hmb k x u w), oneStepBacklogCost_def]
  exact mul_le_mul_of_nonneg_left (max_le_max le_rfl (by linarith))
    (adjBacklogWeight_nonneg hm hmb k)

/-- `marginalHoldingCost` depends on demands only in `futDemand k N w`. -/
lemma marginalHoldingCost_futDemand_eq {N k : ℕ} (a m x u : ℝ)
    (w : ℕ → Fin 1 → ℝ≥0) :
    marginalHoldingCost N a m k x u (fun t ↦ futDemand k N w t 0) =
      marginalHoldingCost N a m k x u (fun t ↦ w t 0) := by
  simp only [marginalHoldingCost_def]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  obtain ⟨_, hnN⟩ := Finset.mem_Ico.mp hn
  have hcum : cumDemRange (fun t ↦ futDemand k N w t 0) k n =
      cumDemRange (fun t ↦ w t 0) k n := by
    simp only [cumDemRange_def]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    obtain ⟨hjk, hjn⟩ := Finset.mem_Icc.mp hj
    rw [futDemand_apply_of_mem hjk (hjn.trans_lt hnN)]
  rw [hcum]

/-- `oneStepBacklogCost` at `k < N` depends on demands only in `futDemand k N w`. -/
lemma oneStepBacklogCost_futDemand_eq {N k : ℕ} (hk : k < N) (b m x u : ℝ)
    (w : ℕ → Fin 1 → ℝ≥0) :
    oneStepBacklogCost N b m k x u (fun t ↦ futDemand k N w t 0) =
      oneStepBacklogCost N b m k x u (fun t ↦ w t 0) := by
  simp only [oneStepBacklogCost_def, futDemand_apply_of_mem le_rfl hk]

private lemma cumOrders_eq_sum_prefix {N : ℕ} (u : Fin N → ℝ≥0) {m : ℕ} (hm : m ≤ N) :
    cumOrders u m = ∑ j : Fin m, (u (Fin.castLE hm j) : ℝ) := by
  rw [cumOrders_def, ← Finset.sum_filter]
  refine Finset.sum_bij (fun (j : Fin N) hj ↦ ⟨(j : ℕ), (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun j _ ↦ ⟨Fin.castLE hm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩,
      by ext; simp⟩)
    (fun j _ ↦ by congr 2)

/-- Coupled stage-`k` disintegration identity expressing expectations over independent demand
prefixes, future demands, `costBalancingPolicy` actions, and arbitrary causal `π_star` prefixes. -/
theorem lintegral_cb_pair_stage_eq (P : InventoryProblem 1)
    (hdem : IsIndependentBoundedDemand P.demandLaw)
    (N : ℕ) (K a b m : ℝ) (x₀ : Fin 1 → ℝ)
    (π_star : CausalPolicy 1) [∀ t, IsMarkovKernel (π_star t)] (k : Fin N)
    {Φ : ℝ → ℝ → ℝ → (ℕ → ℝ≥0) → ℝ≥0∞}
    (hΦ : Measurable (fun q : ℝ × ℝ × ℝ × (ℕ → ℝ≥0) ↦ Φ q.1 q.2.1 q.2.2.1 q.2.2.2))
    (hΦ_fut : ∀ (x y Δ : ℝ) (w : ℕ → Fin 1 → ℝ≥0),
      Φ x y Δ (fun t ↦ futDemand k N w t 0) = Φ x y Δ (fun t ↦ w t 0)) :
    let μ := P.demandLaw.map (fun w t ↦ w t 0)
    let π_cb := (costBalancingPolicy μ N K a b m).toMulti.toCausal
    ∫⁻ w, ∫⁻ u, ∫⁻ u_star,
        Φ (scalarState (x₀ 0) (fun j ↦ u j 0) (fun t ↦ w t 0) k)
          (u k 0 : ℝ)
          (cumOrders (fun j ↦ u_star j 0) ((k : ℕ) + 1) - cumOrders (fun j ↦ u j 0) k)
          (fun t ↦ w t 0)
        ∂(rolloutKernel π_star x₀ N w) ∂(rolloutKernel π_cb x₀ N w) ∂P.demandLaw =
      ∫⁻ w₁, ∫⁻ u_prev, ∫⁻ v_star, ∫⁻ a_val, ∫⁻ w_s,
          Φ (invState x₀ k u_prev (truncDemand k w₁) 0)
            (a_val : ℝ)
            ((∑ j : Fin ((k : ℕ) + 1), (v_star j 0 : ℝ)) - (∑ j : Fin k, (u_prev j 0 : ℝ)))
            w_s
          ∂μ
        ∂(costBalancingPolicy μ N K a b m k (invState x₀ k u_prev (truncDemand k w₁) 0))
        ∂(rolloutKernel π_star x₀ ((k : ℕ) + 1) (truncDemand k w₁))
        ∂(rolloutKernel π_cb x₀ k (truncDemand k w₁))
        ∂P.demandLaw := by
  intro μ π_cb
  have hprob_P : IsProbabilityMeasure P.demandLaw := (isIndependentBoundedDemand_iff.mp hdem).1
  have hm_proj0 : Measurable (fun (w : ℕ → Fin 1 → ℝ≥0) (t : ℕ) ↦ w t 0) :=
    measurable_pi_iff.mpr fun t ↦ (measurable_pi_apply (0 : Fin 1)).comp (measurable_pi_apply t)
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hm_proj0.aemeasurable).mpr hprob_P
  have hm_cast1 : Measurable (fun (u : Fin N → Fin 1 → ℝ≥0) (j : Fin ((k : ℕ) + 1)) ↦
      u (Fin.castLE k.isLt j)) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (Fin.castLE k.isLt j)
  have hm_init : Measurable (@Fin.init (k : ℕ) (fun _ ↦ (Fin 1 → ℝ≥0))) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.castSucc
  let Ψ : (Fin ((k : ℕ) + 1) → Fin 1 → ℝ≥0) → (Fin ((k : ℕ) + 1) → Fin 1 → ℝ≥0) →
      (ℕ → Fin 1 → ℝ≥0) → (ℕ → Fin 1 → ℝ≥0) → ℝ≥0∞ := fun v v_star w_p w_f ↦
    Φ (invState x₀ k (Fin.init v) w_p 0)
      (v (Fin.last k) 0 : ℝ)
      ((∑ j : Fin ((k : ℕ) + 1), (v_star j 0 : ℝ)) - (∑ j : Fin k, (Fin.init v j 0 : ℝ)))
      (fun t ↦ w_f t 0)
  let R_tup := ((Fin ((k : ℕ) + 1) → Fin 1 → ℝ≥0) × (Fin ((k : ℕ) + 1) → Fin 1 → ℝ≥0)) ×
    ((ℕ → Fin 1 → ℝ≥0) × (ℕ → Fin 1 → ℝ≥0))
  have hm_Ψ_tup : Measurable (fun r : R_tup ↦ Ψ r.1.1 r.1.2 r.2.1 r.2.2) := by
    have hm_x : Measurable (fun r : R_tup ↦ invState x₀ k (Fin.init r.1.1) r.2.1 0) :=
      (measurable_pi_apply (0 : Fin 1)).comp (measurable_invState.comp
        ((measurable_const (a := x₀)).prodMk
          ((hm_init.comp measurable_fst.fst).prodMk measurable_snd.fst)))
    have hm_y : Measurable (fun r : R_tup ↦ (r.1.1 (Fin.last k) 0 : ℝ)) :=
      NNReal.continuous_coe.measurable.comp
        ((measurable_pi_apply (0 : Fin 1)).comp
          ((measurable_pi_apply (Fin.last k)).comp measurable_fst.fst))
    have hm_d1 : Measurable (fun r : R_tup ↦ ∑ j : Fin ((k : ℕ) + 1), (r.1.2 j 0 : ℝ)) :=
      Finset.measurable_sum Finset.univ fun j _ ↦
        NNReal.continuous_coe.measurable.comp
          ((measurable_pi_apply (0 : Fin 1)).comp ((measurable_pi_apply j).comp measurable_fst.snd))
    have hm_d2 : Measurable (fun r : R_tup ↦ ∑ j : Fin k, (Fin.init r.1.1 j 0 : ℝ)) :=
      Finset.measurable_sum Finset.univ fun j _ ↦
        NNReal.continuous_coe.measurable.comp ((measurable_pi_apply (0 : Fin 1)).comp
          ((measurable_pi_apply j).comp (hm_init.comp measurable_fst.fst)))
    exact hΦ.comp (hm_x.prodMk (hm_y.prodMk ((hm_d1.sub hm_d2).prodMk
      (hm_proj0.comp measurable_snd.snd))))
  let G : (ℕ → Fin 1 → ℝ≥0) × (ℕ → Fin 1 → ℝ≥0) → ℝ≥0∞ := fun q ↦
    ∫⁻ v, ∫⁻ v_star, Ψ v v_star q.1 q.2
      ∂(rolloutKernel π_star x₀ ((k : ℕ) + 1) q.1)
      ∂(rolloutKernel π_cb x₀ ((k : ℕ) + 1) q.1)
  have hm_G : Measurable G := by
    have hm_inner : Measurable (fun p :
        ((ℕ → Fin 1 → ℝ≥0) × (ℕ → Fin 1 → ℝ≥0)) × (Fin ((k : ℕ) + 1) → Fin 1 → ℝ≥0) ↦
        ∫⁻ v_star, Ψ p.2 v_star p.1.1 p.1.2
          ∂(rolloutKernel π_star x₀ ((k : ℕ) + 1) p.1.1)) := by
      let κ1 : Kernel (((ℕ → Fin 1 → ℝ≥0) × (ℕ → Fin 1 → ℝ≥0)) ×
          (Fin ((k : ℕ) + 1) → Fin 1 → ℝ≥0)) (Fin ((k : ℕ) + 1) → Fin 1 → ℝ≥0) :=
        (rolloutKernel π_star x₀ ((k : ℕ) + 1)).comap (fun p ↦ p.1.1) measurable_fst.fst
      have hm_sub := hm_Ψ_tup.comp
        ((measurable_fst.snd.prodMk measurable_snd).prodMk measurable_fst.fst)
      exact hm_sub.lintegral_kernel_prod_right' (κ := κ1)
    let κ2 : Kernel ((ℕ → Fin 1 → ℝ≥0) × (ℕ → Fin 1 → ℝ≥0))
        (Fin ((k : ℕ) + 1) → Fin 1 → ℝ≥0) :=
      (rolloutKernel π_cb x₀ ((k : ℕ) + 1)).comap Prod.fst measurable_fst
    exact hm_inner.lintegral_kernel_prod_right' (κ := κ2)
  have hLHS_G : (∫⁻ w, ∫⁻ u, ∫⁻ u_star,
      Φ (scalarState (x₀ 0) (fun j ↦ u j 0) (fun t ↦ w t 0) k)
        (u k 0 : ℝ)
        (cumOrders (fun j ↦ u_star j 0) ((k : ℕ) + 1) - cumOrders (fun j ↦ u j 0) k)
        (fun t ↦ w t 0)
      ∂(rolloutKernel π_star x₀ N w) ∂(rolloutKernel π_cb x₀ N w) ∂P.demandLaw) =
      ∫⁻ w, G (truncDemand k w, futDemand k N w) ∂P.demandLaw := by
    refine lintegral_congr fun w ↦ ?_
    have hpt_u : ∀ u : Fin N → Fin 1 → ℝ≥0,
        (∫⁻ u_star,
          Φ (scalarState (x₀ 0) (fun j ↦ u j 0) (fun t ↦ w t 0) k)
            (u k 0 : ℝ)
            (cumOrders (fun j ↦ u_star j 0) ((k : ℕ) + 1) - cumOrders (fun j ↦ u j 0) k)
            (fun t ↦ w t 0)
          ∂(rolloutKernel π_star x₀ N w)) =
        ∫⁻ v_star, Ψ (fun j ↦ u (Fin.castLE k.isLt j)) v_star (truncDemand k w) (futDemand k N w)
          ∂(rolloutKernel π_star x₀ ((k : ℕ) + 1) (truncDemand k w)) := fun u ↦ by
      set v_u : Fin ((k : ℕ) + 1) → Fin 1 → ℝ≥0 := fun j ↦ u (Fin.castLE k.isLt j)
      have hx_eq : scalarState (x₀ 0) (fun j ↦ u j 0) (fun t ↦ w t 0) k =
          invState x₀ k (Fin.init v_u) (truncDemand k w) 0 := by
        rw [scalarState_eq_invState x₀ u w 0 (Nat.le_of_lt k.isLt),
          invState_truncDemand x₀ le_rfl (Fin.init v_u) w]
        congr 2
      have hy_eq : (u k 0 : ℝ) = (v_u (Fin.last k) 0 : ℝ) := by
        dsimp only [v_u]; simp [show Fin.castLE k.isLt (Fin.last (k : ℕ)) = k by ext; simp]
      have hcu_eq : cumOrders (fun j ↦ u j 0) k = ∑ j : Fin k, (Fin.init v_u j 0 : ℝ) := by
        rw [cumOrders_eq_sum_prefix (fun j ↦ u j 0) (Nat.le_of_lt k.isLt)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [v_u]; simp [Fin.init_def]
      have hm_vs : Measurable (fun v_star : Fin ((k : ℕ) + 1) → Fin 1 → ℝ≥0 ↦
          Ψ v_u v_star (truncDemand k w) (futDemand k N w)) :=
        hm_Ψ_tup.comp (((measurable_const (a := v_u)).prodMk measurable_id).prodMk
          (measurable_const (a := (truncDemand k w, futDemand k N w))))
      rw [rolloutKernel_truncDemand π_star x₀ w le_rfl,
        ← rolloutKernel_map_castLE_apply π_star x₀ k.isLt w,
        MeasureTheory.lintegral_map hm_vs hm_cast1]
      refine lintegral_congr fun u_star ↦ ?_
      dsimp only [Ψ]
      rw [hx_eq, hy_eq, hcu_eq, cumOrders_eq_sum_prefix (fun j ↦ u_star j 0) k.isLt, hΦ_fut]
    simp_rw [hpt_u]
    have hm_v : Measurable (fun v : Fin ((k : ℕ) + 1) → Fin 1 → ℝ≥0 ↦
        ∫⁻ v_star, Ψ v v_star (truncDemand k w) (futDemand k N w)
          ∂(rolloutKernel π_star x₀ ((k : ℕ) + 1) (truncDemand k w))) := by
      have hm_p : Measurable (fun p :
          (Fin ((k : ℕ) + 1) → Fin 1 → ℝ≥0) × (Fin ((k : ℕ) + 1) → Fin 1 → ℝ≥0) ↦
          Ψ p.1 p.2 (truncDemand k w) (futDemand k N w)) :=
        hm_Ψ_tup.comp (measurable_id.prodMk
          (measurable_const (a := (truncDemand k w, futDemand k N w))))
      exact hm_p.lintegral_prod_right'
    dsimp only [G]
    rw [rolloutKernel_truncDemand π_cb x₀ w le_rfl,
      ← rolloutKernel_map_castLE_apply π_cb x₀ k.isLt w,
      MeasureTheory.lintegral_map hm_v hm_cast1]
  rw [hLHS_G, lintegral_truncDemand_futDemand hdem (k : ℕ) N hm_G]
  refine lintegral_congr fun w₁ ↦ ?_
  set w_p := truncDemand k w₁
  dsimp only [G]
  have hm_w2_v_vs : ∀ v : Fin ((k : ℕ) + 1) → Fin 1 → ℝ≥0,
      AEMeasurable (fun p : (ℕ → Fin 1 → ℝ≥0) × (Fin ((k : ℕ) + 1) → Fin 1 → ℝ≥0) ↦
        Ψ v p.2 w_p (futDemand k N p.1))
      (P.demandLaw.prod (rolloutKernel π_star x₀ ((k : ℕ) + 1) w_p)) := fun v ↦
    (hm_Ψ_tup.comp ((measurable_const.prodMk measurable_snd).prodMk
      (measurable_const.prodMk ((measurable_futDemand k N).comp measurable_fst)))).aemeasurable
  have hm_w2_outer : AEMeasurable (fun p :
      (ℕ → Fin 1 → ℝ≥0) × (Fin ((k : ℕ) + 1) → Fin 1 → ℝ≥0) ↦
      ∫⁻ v_star, Ψ p.2 v_star w_p (futDemand k N p.1)
        ∂(rolloutKernel π_star x₀ ((k : ℕ) + 1) w_p))
      (P.demandLaw.prod (rolloutKernel π_cb x₀ ((k : ℕ) + 1) w_p)) := by
    have hm_m : Measurable (fun q :
        ((ℕ → Fin 1 → ℝ≥0) × (Fin ((k : ℕ) + 1) → Fin 1 → ℝ≥0)) ×
          (Fin ((k : ℕ) + 1) → Fin 1 → ℝ≥0) ↦
        Ψ q.1.2 q.2 w_p (futDemand k N q.1.1)) :=
      hm_Ψ_tup.comp ((measurable_fst.snd.prodMk measurable_snd).prodMk
        (measurable_const.prodMk ((measurable_futDemand k N).comp measurable_fst.fst)))
    exact hm_m.lintegral_prod_right'.aemeasurable
  rw [lintegral_lintegral_swap hm_w2_outer]
  have hswap_in : ∀ v : Fin ((k : ℕ) + 1) → Fin 1 → ℝ≥0,
      (∫⁻ w₂, ∫⁻ v_star, Ψ v v_star w_p (futDemand k N w₂)
        ∂(rolloutKernel π_star x₀ ((k : ℕ) + 1) w_p) ∂P.demandLaw) =
      ∫⁻ v_star, ∫⁻ w_s,
        Φ (invState x₀ k (Fin.init v) w_p 0)
          (v (Fin.last k) 0 : ℝ)
          ((∑ j : Fin ((k : ℕ) + 1), (v_star j 0 : ℝ)) - (∑ j : Fin k, (Fin.init v j 0 : ℝ)))
          w_s ∂μ
        ∂(rolloutKernel π_star x₀ ((k : ℕ) + 1) w_p) := fun v ↦ by
    rw [lintegral_lintegral_swap (hm_w2_v_vs v)]
    refine lintegral_congr fun v_star ↦ ?_
    have hfut : ∀ w₂ : ℕ → Fin 1 → ℝ≥0,
        Ψ v v_star w_p (futDemand k N w₂) =
          Φ (invState x₀ k (Fin.init v) w_p 0)
            (v (Fin.last k) 0 : ℝ)
            ((∑ j : Fin ((k : ℕ) + 1), (v_star j 0 : ℝ)) - (∑ j : Fin k, (Fin.init v j 0 : ℝ)))
            (fun t ↦ w₂ t 0) := fun w₂ ↦ by
      dsimp only [Ψ]; exact hΦ_fut _ _ _ w₂
    simp_rw [hfut]
    have hm_ws : Measurable (fun w_s : ℕ → ℝ≥0 ↦
        Φ (invState x₀ k (Fin.init v) w_p 0)
          (v (Fin.last k) 0 : ℝ)
          ((∑ j : Fin ((k : ℕ) + 1), (v_star j 0 : ℝ)) - (∑ j : Fin k, (Fin.init v j 0 : ℝ)))
          w_s) :=
      hΦ.comp (measurable_const.prodMk
        (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
    dsimp only [μ]
    rw [MeasureTheory.lintegral_map hm_ws hm_proj0]
  simp_rw [hswap_in]
  let H_v : (Fin ((k : ℕ) + 1) → Fin 1 → ℝ≥0) → ℝ≥0∞ := fun v ↦
    ∫⁻ v_star, ∫⁻ w_s,
      Φ (invState x₀ k (Fin.init v) w_p 0)
        (v (Fin.last k) 0 : ℝ)
        ((∑ j : Fin ((k : ℕ) + 1), (v_star j 0 : ℝ)) - (∑ j : Fin k, (Fin.init v j 0 : ℝ)))
        w_s ∂μ
      ∂(rolloutKernel π_star x₀ ((k : ℕ) + 1) w_p)
  let P_tup := ((Fin ((k : ℕ) + 1) → Fin 1 → ℝ≥0) × (Fin ((k : ℕ) + 1) → Fin 1 → ℝ≥0)) ×
    (ℕ → ℝ≥0)
  have hm_ws_pair : Measurable (fun p : P_tup ↦
      Φ (invState x₀ k (Fin.init p.1.1) w_p 0)
        (p.1.1 (Fin.last k) 0 : ℝ)
        ((∑ j : Fin ((k : ℕ) + 1), (p.1.2 j 0 : ℝ)) - (∑ j : Fin k, (Fin.init p.1.1 j 0 : ℝ)))
        p.2) := by
    have hm_x : Measurable (fun p : P_tup ↦ invState x₀ k (Fin.init p.1.1) w_p 0) :=
      (measurable_pi_apply (0 : Fin 1)).comp ((measurable_invState_pair w_p).comp
        ((measurable_const (a := x₀)).prodMk (hm_init.comp measurable_fst.fst)))
    have hm_y : Measurable (fun p : P_tup ↦ (p.1.1 (Fin.last k) 0 : ℝ)) :=
      NNReal.continuous_coe.measurable.comp ((measurable_pi_apply (0 : Fin 1)).comp
        ((measurable_pi_apply (Fin.last k)).comp measurable_fst.fst))
    have hm_d1 : Measurable (fun p : P_tup ↦ ∑ j : Fin ((k : ℕ) + 1), (p.1.2 j 0 : ℝ)) :=
      Finset.measurable_sum Finset.univ fun j _ ↦
        NNReal.continuous_coe.measurable.comp ((measurable_pi_apply (0 : Fin 1)).comp
          ((measurable_pi_apply j).comp measurable_fst.snd))
    have hm_d2 : Measurable (fun p : P_tup ↦ ∑ j : Fin k, (Fin.init p.1.1 j 0 : ℝ)) :=
      Finset.measurable_sum Finset.univ fun j _ ↦
        NNReal.continuous_coe.measurable.comp ((measurable_pi_apply (0 : Fin 1)).comp
          ((measurable_pi_apply j).comp (hm_init.comp measurable_fst.fst)))
    exact hΦ.comp (hm_x.prodMk (hm_y.prodMk ((hm_d1.sub hm_d2).prodMk measurable_snd)))
  have hm_Hv : Measurable H_v :=
    (hm_ws_pair.lintegral_prod_right').lintegral_prod_right'
  change ∫⁻ v, H_v v ∂(rolloutKernel π_cb x₀ ((k : ℕ) + 1) w_p) = _
  rw [lintegral_rolloutKernel_succ π_cb x₀ k w_p hm_Hv]
  refine lintegral_congr fun u_prev ↦ ?_
  dsimp only [H_v]
  let snoc1 : (Fin k → Fin 1 → ℝ≥0) → (Fin 1 → ℝ≥0) → (Fin ((k : ℕ) + 1) → Fin 1 → ℝ≥0) :=
    @Fin.snoc (k : ℕ) (fun _ ↦ (Fin 1 → ℝ≥0))
  have hm_snoc : ∀ u_p : Fin k → Fin 1 → ℝ≥0, Measurable (snoc1 u_p) :=
    fun _ ↦ measurable_pi_iff.mpr fun j ↦ Fin.lastCases
      (by simp only [snoc1, Fin.snoc_last]; exact measurable_id)
      (fun _ ↦ by simp only [snoc1, Fin.snoc_castSucc]; exact measurable_const) j
  have hm_swap_a : AEMeasurable (fun q :
      (Fin 1 → ℝ≥0) × (Fin ((k : ℕ) + 1) → Fin 1 → ℝ≥0) ↦
      ∫⁻ w_s,
        Φ (invState x₀ k (Fin.init (snoc1 u_prev q.1)) w_p 0)
          ((snoc1 u_prev q.1) (Fin.last k) 0 : ℝ)
          ((∑ j : Fin ((k : ℕ) + 1), (q.2 j 0 : ℝ)) -
            (∑ j : Fin k, (Fin.init (snoc1 u_prev q.1) j 0 : ℝ)))
          w_s ∂μ)
      ((π_cb k (invState x₀ k u_prev w_p, u_prev)).prod
        (rolloutKernel π_star x₀ ((k : ℕ) + 1) w_p)) :=
    (hm_ws_pair.lintegral_prod_right'.comp
      (((hm_snoc u_prev).comp measurable_fst).prodMk measurable_snd)).aemeasurable
  rw [lintegral_lintegral_swap hm_swap_a]
  refine lintegral_congr fun v_star ↦ ?_
  have hpi_cb : π_cb k (invState x₀ k u_prev w_p, u_prev) =
      (costBalancingPolicy μ N K a b m k (invState x₀ k u_prev w_p 0)).map (fun y _ ↦ y) := by
    dsimp only [π_cb]
    rw [MarkovPolicy.toCausal_apply, SingleMarkovPolicy.toMulti_apply]
  have hm_rep : Measurable (fun (y : ℝ≥0) (_ : Fin 1) ↦ y) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_id
  have hm_inner_y : Measurable (fun a_vec : Fin 1 → ℝ≥0 ↦
      ∫⁻ w_s,
        Φ (invState x₀ k (Fin.init (snoc1 u_prev a_vec)) w_p 0)
          ((snoc1 u_prev a_vec) (Fin.last k) 0 : ℝ)
          ((∑ j : Fin ((k : ℕ) + 1), (v_star j 0 : ℝ)) -
            (∑ j : Fin k, (Fin.init (snoc1 u_prev a_vec) j 0 : ℝ)))
          w_s ∂μ) :=
    hm_ws_pair.lintegral_prod_right'.comp
      ((hm_snoc u_prev).prodMk (measurable_const (a := v_star)))
  rw [hpi_cb, MeasureTheory.lintegral_map hm_inner_y hm_rep]
  refine lintegral_congr fun a_val ↦ ?_
  simp only [snoc1, Fin.init_snoc, Fin.snoc_last]

/-- Single-stage balancing charging inequality for `K = 0` (`2`-approximation) and general `0 ≤ K`
(`3`-approximation). -/
theorem costBalancingPolicy_stage_le {μ : Measure (ℕ → ℝ≥0)} [IsProbabilityMeasure μ]
    {N k : ℕ} (hk : k < N) {K a b m B : ℝ} (hK : 0 ≤ K) (ha : 0 < a) (hm : 0 ≤ m) (hmb : m ≤ b)
    (hB : ∀ j < N, ∀ᵐ w ∂μ, (w j : ℝ) ≤ B) (x Δ : ℝ) :
    (K = 0 →
      ∫⁻ y : ℝ≥0, ENNReal.ofReal
          (0 * (if 0 < (y : ℝ) then 1 else 0) +
            expMarginalHolding μ N a m k x (y : ℝ) + expOneStepBacklog μ N b m k x (y : ℝ))
          ∂(costBalancingPolicy μ N 0 a b m k x) ≤
        2 * ∫⁻ y : ℝ≥0, ENNReal.ofReal
          (0 * (if 0 < Δ ∧ Δ ≤ (y : ℝ) then 1 else 0) +
            (if (y : ℝ) < Δ then expMarginalHolding μ N a m k x (y : ℝ) else 0) +
            (if Δ ≤ (y : ℝ) then expOneStepBacklog μ N b m k x (y : ℝ) else 0))
          ∂(costBalancingPolicy μ N 0 a b m k x)) ∧
    (∫⁻ y : ℝ≥0, ENNReal.ofReal
        (K * (if 0 < (y : ℝ) then 1 else 0) +
          expMarginalHolding μ N a m k x (y : ℝ) + expOneStepBacklog μ N b m k x (y : ℝ))
        ∂(costBalancingPolicy μ N K a b m k x) ≤
      3 * ∫⁻ y : ℝ≥0, ENNReal.ofReal
        (K * (if 0 < Δ ∧ Δ ≤ (y : ℝ) then 1 else 0) +
          (if (y : ℝ) < Δ then expMarginalHolding μ N a m k x (y : ℝ) else 0) +
          (if Δ ≤ (y : ℝ) then expOneStepBacklog μ N b m k x (y : ℝ) else 0))
        ∂(costBalancingPolicy μ N K a b m k x)) := by
  have hm_H : Measurable (fun y : ℝ≥0 ↦ expMarginalHolding μ N a m k x (y : ℝ)) := by
    have hmono : Monotone (fun u : ℝ ↦ expMarginalHolding μ N a m k x u) := fun u₁ u₂ hu ↦ by
      dsimp only
      rw [expMarginalHolding_def, expMarginalHolding_def]
      refine integral_mono (integrable_marginalHoldingCost_cb ha.le hm k x u₁)
        (integrable_marginalHoldingCost_cb ha.le hm k x u₂) fun w ↦ ?_
      rw [marginalHoldingCost_def, marginalHoldingCost_def]
      exact Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left
        (max_le_max le_rfl (by linarith)) (adjHoldingWeight_nonneg ha.le hm n)
    exact hmono.measurable.comp NNReal.continuous_coe.measurable
  have hm_B : Measurable (fun y : ℝ≥0 ↦ expOneStepBacklog μ N b m k x (y : ℝ)) := by
    have hanti : Antitone (fun u : ℝ ↦ expOneStepBacklog μ N b m k x u) := fun u₁ u₂ hu ↦ by
      dsimp only
      rw [expOneStepBacklog_def, expOneStepBacklog_def]
      refine integral_mono (integrable_oneStepBacklogCost_cb hm hmb k x u₂ (hB k hk))
        (integrable_oneStepBacklogCost_cb hm hmb k x u₁ (hB k hk)) fun w ↦ ?_
      rw [oneStepBacklogCost_def, oneStepBacklogCost_def]
      exact mul_le_mul_of_nonneg_left (max_le_max le_rfl (by linarith))
        (adjBacklogWeight_nonneg hm hmb k)
    exact hanti.measurable.comp NNReal.continuous_coe.measurable
  have hm_coe : Measurable (fun y : ℝ≥0 ↦ (y : ℝ)) := NNReal.continuous_coe.measurable
  constructor
  · intro _
    simp only [zero_mul, zero_add]
    have hspec0 := costBalancing_params_spec hk le_rfl ha hm hmb hB x
    have hpol0 : costBalancingPolicy μ N 0 a b m k x =
        Measure.dirac (Real.toNNReal (balancingOrder μ N a b m k x)) := by
      rw [costBalancingPolicy_apply hk le_rfl ha hm hmb hB x,
        ite_eq_left_iff.mpr fun hnot ↦ (hnot hspec0.2.2.1).elim]
    have hm_L : Measurable (fun y : ℝ≥0 ↦ ENNReal.ofReal
        (expMarginalHolding μ N a m k x (y : ℝ) + expOneStepBacklog μ N b m k x (y : ℝ))) :=
      ENNReal.measurable_ofReal.comp (hm_H.add hm_B)
    have hm_R : Measurable (fun y : ℝ≥0 ↦ ENNReal.ofReal
        ((if (y : ℝ) < Δ then expMarginalHolding μ N a m k x (y : ℝ) else 0) +
          (if Δ ≤ (y : ℝ) then expOneStepBacklog μ N b m k x (y : ℝ) else 0))) :=
      ENNReal.measurable_ofReal.comp
        ((hm_H.ite (measurableSet_lt hm_coe measurable_const) measurable_const).add
          (hm_B.ite (measurableSet_le measurable_const hm_coe) measurable_const))
    rw [hpol0, lintegral_dirac' _ hm_L, lintegral_dirac' _ hm_R]
    set u_hat := balancingOrder μ N a b m k x
    have hu_coe : (Real.toNNReal u_hat : ℝ) = u_hat := Real.coe_toNNReal u_hat hspec0.1
    rw [hu_coe, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul zero_le_two]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases lt_or_ge u_hat Δ with hlt | hge
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hlt).elim),
        ite_eq_right_iff.mpr (fun h ↦ (not_le.mpr hlt h).elim)]
      linarith [hspec0.2.1]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (not_lt.mpr hge h).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h hge).elim)]
      linarith [hspec0.2.1]
  · have hspec := costBalancing_params_spec hk hK ha hm hmb hB x
    have hm_L1 : Measurable (fun y : ℝ≥0 ↦ K * (if 0 < (y : ℝ) then (1 : ℝ) else 0)) :=
      (measurable_const (a := K)).mul ((measurable_const (a := (1 : ℝ))).ite
        (measurableSet_lt (measurable_const (a := (0 : ℝ))) hm_coe)
        (measurable_const (a := (0 : ℝ))))
    have hm_L : Measurable (fun y : ℝ≥0 ↦ ENNReal.ofReal
        (K * (if 0 < (y : ℝ) then 1 else 0) +
          expMarginalHolding μ N a m k x (y : ℝ) + expOneStepBacklog μ N b m k x (y : ℝ))) :=
      ENNReal.measurable_ofReal.comp ((hm_L1.add hm_H).add hm_B)
    have hm_R1 : Measurable (fun y : ℝ≥0 ↦
        K * (if 0 < Δ ∧ Δ ≤ (y : ℝ) then (1 : ℝ) else 0)) :=
      (measurable_const (a := K)).mul ((measurable_const (a := (1 : ℝ))).ite
        ((measurableSet_lt (measurable_const (a := (0 : ℝ))) (measurable_const (a := Δ))).inter
          (measurableSet_le (measurable_const (a := Δ)) hm_coe))
        (measurable_const (a := (0 : ℝ))))
    have hm_R2 : Measurable (fun y : ℝ≥0 ↦
        if (y : ℝ) < Δ then expMarginalHolding μ N a m k x (y : ℝ) else 0) :=
      hm_H.ite (measurableSet_lt hm_coe (measurable_const (a := Δ)))
        (measurable_const (a := (0 : ℝ)))
    have hm_R3 : Measurable (fun y : ℝ≥0 ↦
        if Δ ≤ (y : ℝ) then expOneStepBacklog μ N b m k x (y : ℝ) else 0) :=
      hm_B.ite (measurableSet_le (measurable_const (a := Δ)) hm_coe)
        (measurable_const (a := (0 : ℝ)))
    have hm_R : Measurable (fun y : ℝ≥0 ↦ ENNReal.ofReal
        (K * (if 0 < Δ ∧ Δ ≤ (y : ℝ) then 1 else 0) +
          (if (y : ℝ) < Δ then expMarginalHolding μ N a m k x (y : ℝ) else 0) +
          (if Δ ≤ (y : ℝ) then expOneStepBacklog μ N b m k x (y : ℝ) else 0))) :=
      ENNReal.measurable_ofReal.comp ((hm_R1.add hm_R2).add hm_R3)
    rw [costBalancingPolicy_apply hk hK ha hm hmb hB x]
    split_ifs with hθ
    · rw [lintegral_dirac' _ hm_L, lintegral_dirac' _ hm_R]
      set u_hat := balancingOrder μ N a b m k x
      have hu_coe : (Real.toNNReal u_hat : ℝ) = u_hat := Real.coe_toNNReal u_hat hspec.1
      rw [hu_coe, show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hK_if : K * (if 0 < u_hat then (1 : ℝ) else 0) ≤ K := by split_ifs <;> linarith
      have hK_cr : 0 ≤ K * (if 0 < Δ ∧ Δ ≤ u_hat then (1 : ℝ) else 0) :=
        mul_nonneg hK (by split_ifs <;> norm_num)
      have hθ_def : expMarginalHolding μ N a m k x u_hat = balancingCost μ N a b m k x :=
        (balancingCost_def μ N a b m k x).symm
      rcases lt_or_ge u_hat Δ with hlt | hge
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h hlt).elim),
          ite_eq_right_iff.mpr (fun h ↦ (not_le.mpr hlt h).elim)]
        linarith [hspec.2.1, hθ_def, hθ]
      · rw [ite_eq_right_iff.mpr (fun h ↦ (not_lt.mpr hge h).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h hge).elim)]
        linarith [hspec.2.1, hθ_def, hθ]
    · obtain ⟨hu_pos, hp_nn, hp_lt1, hp_bal⟩ := hspec.2.2.2.2.2 (lt_of_not_ge hθ)
      set u_til := holdingKOrder μ N K a m k x
      set p := balancingProb μ N K a b m k x
      have hu_coe : (Real.toNNReal u_til : ℝ) = u_til := Real.coe_toNNReal u_til hspec.2.2.2.1
      have hp1_nn : 0 ≤ 1 - p := sub_nonneg.mpr hp_lt1.le
      rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
        lintegral_dirac' _ hm_L, lintegral_dirac' _ hm_L,
        lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
        lintegral_dirac' _ hm_R, lintegral_dirac' _ hm_R, hu_coe, NNReal.coe_zero]
      simp only [smul_eq_mul]
      have hH_til : expMarginalHolding μ N a m k x u_til = K := hspec.2.2.2.2.1
      have hH_0 : expMarginalHolding μ N a m k x 0 = 0 := expMarginalHolding_zero μ N a m k x
      have hB_til_nn : 0 ≤ expOneStepBacklog μ N b m k x u_til :=
        expOneStepBacklog_nonneg μ hm hmb k x u_til
      have hB_0_nn : 0 ≤ expOneStepBacklog μ N b m k x 0 :=
        expOneStepBacklog_nonneg μ hm hmb k x 0
      have hL_eval : ENNReal.ofReal p * ENNReal.ofReal
            (K * (if 0 < u_til then 1 else 0) + expMarginalHolding μ N a m k x u_til +
              expOneStepBacklog μ N b m k x u_til) +
          ENNReal.ofReal (1 - p) * ENNReal.ofReal
            (K * (if 0 < (0 : ℝ) then 1 else 0) + expMarginalHolding μ N a m k x 0 +
              expOneStepBacklog μ N b m k x 0) =
          ENNReal.ofReal (3 * p * K) := by
        rw [ite_eq_left_iff.mpr (fun h ↦ (h hu_pos).elim), mul_one, hH_til,
          ite_eq_right_iff.mpr (fun h ↦ (lt_irrefl (0 : ℝ) h).elim), mul_zero, hH_0,
          zero_add, zero_add,
          ← ENNReal.ofReal_mul hp_nn, ← ENNReal.ofReal_mul hp1_nn,
          ← ENNReal.ofReal_add (mul_nonneg hp_nn (by linarith)) (mul_nonneg hp1_nn hB_0_nn)]
        congr 1; linarith [hp_bal]
      have hR_arg_nn : ∀ y_r : ℝ, 0 ≤ y_r →
          0 ≤ K * (if 0 < Δ ∧ Δ ≤ y_r then 1 else 0) +
            (if y_r < Δ then expMarginalHolding μ N a m k x y_r else 0) +
            (if Δ ≤ y_r then expOneStepBacklog μ N b m k x y_r else 0) := fun y_r _ ↦ by
        refine add_nonneg (add_nonneg (mul_nonneg hK (by split_ifs <;> norm_num)) ?_) ?_
        · by_cases hlt_y : y_r < Δ
          · simp [hlt_y, expMarginalHolding_nonneg μ ha.le hm k x y_r]
          · simp [hlt_y]
        · by_cases hle_y : Δ ≤ y_r
          · simp [hle_y, expOneStepBacklog_nonneg μ hm hmb k x y_r]
          · simp [hle_y]
      have hR_eval : (3 : ℝ≥0∞) * (ENNReal.ofReal p * ENNReal.ofReal
            (K * (if 0 < Δ ∧ Δ ≤ u_til then 1 else 0) +
              (if u_til < Δ then expMarginalHolding μ N a m k x u_til else 0) +
              (if Δ ≤ u_til then expOneStepBacklog μ N b m k x u_til else 0)) +
          ENNReal.ofReal (1 - p) * ENNReal.ofReal
            (K * (if 0 < Δ ∧ Δ ≤ 0 then 1 else 0) +
              (if 0 < Δ then expMarginalHolding μ N a m k x 0 else 0) +
              (if Δ ≤ 0 then expOneStepBacklog μ N b m k x 0 else 0))) =
          ENNReal.ofReal (3 * (p *
            (K * (if 0 < Δ ∧ Δ ≤ u_til then 1 else 0) +
              (if u_til < Δ then K else 0) +
              (if Δ ≤ u_til then expOneStepBacklog μ N b m k x u_til else 0)) +
            (1 - p) * (if Δ ≤ 0 then expOneStepBacklog μ N b m k x 0 else 0))) := by
        rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
          ← ENNReal.ofReal_mul hp_nn, ← ENNReal.ofReal_mul hp1_nn,
          ← ENNReal.ofReal_add (mul_nonneg hp_nn (hR_arg_nn u_til hu_pos.le))
            (mul_nonneg hp1_nn (hR_arg_nn 0 le_rfl)),
          ← ENNReal.ofReal_mul (by norm_num), hH_til, hH_0,
          ite_eq_right_iff.mpr (fun h : 0 < Δ ∧ Δ ≤ 0 ↦ (not_lt_of_ge h.2 h.1).elim)]
        congr 1; split_ifs <;> ring
      rw [hL_eval, hR_eval]
      refine ENNReal.ofReal_le_ofReal ?_
      rcases le_or_gt Δ 0 with hΔ0 | hΔ_pos
      · have hΔ_til : Δ ≤ u_til := hΔ0.trans hu_pos.le
        rw [ite_eq_right_iff.mpr (fun h : 0 < Δ ∧ Δ ≤ u_til ↦ (not_lt.mpr hΔ0 h.1).elim),
          ite_eq_right_iff.mpr (fun h : u_til < Δ ↦ (not_lt.mpr hΔ_til h).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h hΔ_til).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h hΔ0).elim)]
        linarith [hp_bal]
      · rcases le_or_gt Δ u_til with hΔ_til | hΔ_gt
        · rw [ite_eq_left_iff.mpr (fun h ↦ (h ⟨hΔ_pos, hΔ_til⟩).elim),
            ite_eq_right_iff.mpr (fun h ↦ (not_lt.mpr hΔ_til h).elim),
            ite_eq_left_iff.mpr (fun h ↦ (h hΔ_til).elim),
            ite_eq_right_iff.mpr (fun h ↦ (not_le.mpr hΔ_pos h).elim)]
          nlinarith [hp_nn, hB_til_nn]
        · rw [ite_eq_right_iff.mpr (fun h : 0 < Δ ∧ Δ ≤ u_til ↦ (not_le.mpr hΔ_gt h.2).elim),
            ite_eq_left_iff.mpr (fun h ↦ (h hΔ_gt).elim),
            ite_eq_right_iff.mpr (fun h ↦ (not_le.mpr hΔ_gt h).elim),
            ite_eq_right_iff.mpr (fun h ↦ (not_le.mpr hΔ_pos h).elim)]
          linarith

/-- Express `finiteAvgCostENN` on a single-location problem with fixed-plus-linear ordering cost
and piecewise-linear holding/backorder cost via `sum_stageCost_pwLinear_eq_marginal`. -/
theorem finiteAvgCostENN_pwLinear_eq_marginal (P : InventoryProblem 1)
    {N : ℕ} (hN : 1 ≤ N) {K a b m : ℝ} (hK : 0 ≤ K) (ha : 0 < a) (hm : 0 ≤ m) (hmb : m ≤ b)
    (hc : ∀ z ≥ 0, P.c z = K * (if 0 < z then 1 else 0) + m * z)
    (hr : ∀ j z, P.r j z = pwLinearHoldingCost a b z)
    (x₀ : Fin 1 → ℝ) (u : Fin N → Fin 1 → ℝ≥0) (w : ℕ → Fin 1 → ℝ≥0) :
    finiteAvgCostENN P x₀ N u w =
      (1 / (N : ℝ≥0∞)) *
        (ENNReal.ofReal (initialConst N a m (x₀ 0) (fun t ↦ w t 0)) +
          ∑ k : Fin N, ENNReal.ofReal
            (K * (if 0 < (u k 0 : ℝ) then 1 else 0) +
              marginalHoldingCost N a m k
                (scalarState (x₀ 0) (fun j ↦ u j 0) (fun t ↦ w t 0) k)
                (u k 0) (fun t ↦ w t 0) +
              oneStepBacklogCost N b m k
                (scalarState (x₀ 0) (fun j ↦ u j 0) (fun t ↦ w t 0) k)
                (u k 0) (fun t ↦ w t 0))) := by
  have hb_nn : 0 ≤ b := hm.trans hmb
  rw [finiteAvgCostENN_def]
  congr 1
  have hstg : ∀ k : Fin N,
      stageCostENN P x₀ k (fun j ↦ u (Fin.castLE k.isLt j)) w =
        ENNReal.ofReal (K * (if 0 < (u k 0 : ℝ) then 1 else 0) + m * (u k 0 : ℝ) +
          pwLinearHoldingCost a b
            (scalarState (x₀ 0) (fun j ↦ u j 0) (fun t ↦ w t 0) ((k : ℕ) + 1))) := fun k ↦ by
    rw [stageCostENN_eq_ofReal_invState, Fin.sum_univ_one, Fin.sum_univ_one,
      hc _ (NNReal.coe_nonneg _), hr 0,
      ← scalarState_eq_invState x₀ u w 0 k.isLt]
    simp [show Fin.castLE k.isLt (Fin.last (k : ℕ)) = k by ext; simp]
  simp_rw [hstg]
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ add_nonneg
    (add_nonneg (mul_nonneg hK (by split_ifs <;> norm_num)) (mul_nonneg hm (u k 0).coe_nonneg))
    (pwLinearHoldingCost_nonneg ha.le hb_nn _),
    sum_stageCost_pwLinear_eq_marginal hN K a b m (x₀ 0) (fun j ↦ u j 0) (fun t ↦ w t 0),
    ENNReal.ofReal_add (initialConst_nonneg ha.le hm _ _)
      (Finset.sum_nonneg fun k _ ↦ add_nonneg
        (add_nonneg (mul_nonneg hK (by split_ifs <;> norm_num))
          (marginalHoldingCost_nonneg ha.le hm _ _ _ _))
        (oneStepBacklogCost_nonneg hm hmb _ _ _ _)),
    ENNReal.ofReal_sum_of_nonneg fun k _ ↦ add_nonneg
      (add_nonneg (mul_nonneg hK (by split_ifs <;> norm_num))
        (marginalHoldingCost_nonneg ha.le hm _ _ _ _))
      (oneStepBacklogCost_nonneg hm hmb _ _ _ _)]

/-- Concrete non-vacuity witness on `Fin 2` verifying strict positivity and all three pathwise
charging inequalities simultaneously. -/
theorem pathwise_charging_witness :
    let u : Fin 2 → ℝ≥0 := ![1, 2]
    let u_star : Fin 2 → ℝ≥0 := ![2, 0]
    let w : ℕ → ℝ≥0 := fun _ ↦ 1
    0 < (∑ k : Fin 2, marginalHoldingCost 2 1 1 k (scalarState 0 u_star w k) (u_star k) w) ∧
    (∑ k : Fin 2, if cumOrders u ((k : ℕ) + 1) < cumOrders u_star ((k : ℕ) + 1) then
        marginalHoldingCost 2 1 1 k (scalarState 0 u w k) (u k) w else 0) ≤
      (∑ k : Fin 2, marginalHoldingCost 2 1 1 k (scalarState 0 u_star w k) (u_star k) w) ∧
    (∑ k : Fin 2, if cumOrders u_star ((k : ℕ) + 1) ≤ cumOrders u ((k : ℕ) + 1) then
        oneStepBacklogCost 2 2 1 k (scalarState 0 u w k) (u k) w else 0) ≤
      (∑ k : Fin 2, oneStepBacklogCost 2 2 1 k (scalarState 0 u_star w k) (u_star k) w) ∧
    (∑ k : Fin 2, (1 : ℝ) * (if cumOrders u k < cumOrders u_star ((k : ℕ) + 1) ∧
        cumOrders u_star ((k : ℕ) + 1) ≤ cumOrders u ((k : ℕ) + 1) then 1 else 0)) ≤
      (∑ k : Fin 2, (1 : ℝ) * (if 0 < (u_star k : ℝ) then 1 else 0)) := by
  intro u u_star w
  refine ⟨?_,
    sum_marginalHoldingCost_lt_le zero_le_one zero_le_one 0 u u_star w,
    sum_oneStepBacklogCost_ge_le zero_le_one one_le_two 0 u u_star w,
    sum_fixedCost_crossing_le zero_le_one u u_star⟩
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one]
  rw [marginalHoldingCost_def, scalarState_zero]
  have h1 : 0 < ∑ n ∈ Finset.Ico 0 2, adjHoldingWeight 2 1 1 n *
      max 0 ((u_star 0 : ℝ) - max 0 (cumDemRange w 0 n - 0)) := by
    have h0_mem : 0 ∈ Finset.Ico 0 2 := Finset.mem_Ico.mpr ⟨le_rfl, zero_lt_two⟩
    refine lt_of_lt_of_le ?_
      (Finset.single_le_sum (fun n _ ↦ mul_nonneg
        (adjHoldingWeight_nonneg zero_le_one zero_le_one n) (le_max_left 0 _)) h0_mem)
    simp [u_star, w, adjHoldingWeight_def, cumDemRange_def]
  linarith [marginalHoldingCost_nonneg (N := 2) zero_le_one zero_le_one 1
    (scalarState 0 u_star w 1) (u_star 1) w]

end StageDisintegration

end Optimization.InventoryControl
