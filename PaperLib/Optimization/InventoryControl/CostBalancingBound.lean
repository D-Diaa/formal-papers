module

public import PaperLib.Optimization.InventoryControl.CostBalancingCharging

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.InfinitePi

/-!
# Stochastic Inventory Control: Competitive Guarantees for Randomized Cost Balancing

Competitive-ratio upper and lower bounds for the single-location cost-balancing Markov policy of
Levi--Pál--Roundy--Shmoys (2007) and Levi--Shi (2013) under independent bounded demands,
fixed-plus-linear ordering costs `c(z) = K * 1_{z > 0} + m * z` (`0 ≤ K`, `0 ≤ m`), and
piecewise-linear holding/backorder costs `r(z) = a * max 0 z + b * max 0 (-z)` (`0 < a`, `m ≤ b`).

## Main declarations

- `Optimization.InventoryControl.expectedFiniteCostENN_costBalancing_linear_le`: tight
  2-approximation guarantee for `costBalancingPolicy` when `K = 0`.
- `Optimization.InventoryControl.expectedFiniteCostENN_costBalancing_affine_le`: 3-approximation
  guarantee for `costBalancingPolicy` for general `0 ≤ K`.
- `Optimization.InventoryControl.exists_costBalancing_linear_ratio_ge`: asymptotic tightness of
  the competitive ratio `2` (`2 - ε` lower bound for every `ε > 0`) on single-period Bernoulli
  instances with `0 < m ≤ b` and `0 < a`.
- `Optimization.InventoryControl.bernoulli_costBalancing_affine_witness`: concrete non-vacuity
  witness on fair Bernoulli demands with positive setup cost `K = 1` and `m = 2 ≤ b = 3`.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace Optimization.InventoryControl

/-! ### 1. Unified competitive-ratio bound for `costBalancingPolicy` -/

section CompetitiveBounds

private lemma measurable_stage_coupled_integrals
    {Φ : ℝ → ℝ → ℝ → (ℕ → ℝ≥0) → ℝ≥0∞}
    (hΦ : Measurable (fun q : ℝ × ℝ × ℝ × (ℕ → ℝ≥0) ↦ Φ q.1 q.2.1 q.2.2.1 q.2.2.2))
    (μ : Measure (ℕ → ℝ≥0)) [IsProbabilityMeasure μ]
    (κ_cb : Kernel ℝ ℝ≥0) [IsMarkovKernel κ_cb]
    (π_cb π_star : CausalPolicy 1) [∀ t, IsMarkovKernel (π_cb t)] [∀ t, IsMarkovKernel (π_star t)]
    (x₀ : Fin 1 → ℝ) (k : ℕ) :
    Measurable (fun w₁ ↦
      ∫⁻ u_prev, ∫⁻ v_star, ∫⁻ a_val, ∫⁻ w_s,
        Φ (invState x₀ k u_prev (truncDemand k w₁) 0) (a_val : ℝ)
          ((∑ j : Fin (k + 1), (v_star j 0 : ℝ)) - (∑ j : Fin k, (u_prev j 0 : ℝ))) w_s ∂μ
        ∂(κ_cb (invState x₀ k u_prev (truncDemand k w₁) 0))
        ∂(rolloutKernel π_star x₀ (k + 1) (truncDemand k w₁))
        ∂(rolloutKernel π_cb x₀ k (truncDemand k w₁))) ∧
    (∀ w₁, Measurable (fun u_prev : Fin k → Fin 1 → ℝ≥0 ↦
      ∫⁻ v_star, ∫⁻ a_val, ∫⁻ w_s,
        Φ (invState x₀ k u_prev (truncDemand k w₁) 0) (a_val : ℝ)
          ((∑ j : Fin (k + 1), (v_star j 0 : ℝ)) - (∑ j : Fin k, (u_prev j 0 : ℝ))) w_s ∂μ
        ∂(κ_cb (invState x₀ k u_prev (truncDemand k w₁) 0))
        ∂(rolloutKernel π_star x₀ (k + 1) (truncDemand k w₁)))) ∧
    (∀ w₁ (u_prev : Fin k → Fin 1 → ℝ≥0),
      Measurable (fun v_star : Fin (k + 1) → Fin 1 → ℝ≥0 ↦
        ∫⁻ a_val, ∫⁻ w_s,
          Φ (invState x₀ k u_prev (truncDemand k w₁) 0) (a_val : ℝ)
            ((∑ j : Fin (k + 1), (v_star j 0 : ℝ)) - (∑ j : Fin k, (u_prev j 0 : ℝ))) w_s ∂μ
          ∂(κ_cb (invState x₀ k u_prev (truncDemand k w₁) 0)))) := by
  refine ⟨?_, fun w₁ ↦ ?_, fun w₁ u_prev ↦ ?_⟩
  · let κ_a : Kernel ((ℕ → Fin 1 → ℝ≥0) × (Fin k → Fin 1 → ℝ≥0) ×
        (Fin (k + 1) → Fin 1 → ℝ≥0)) ℝ≥0 :=
      κ_cb.comap
        (fun p ↦ invState x₀ k p.2.1 (truncDemand k p.1) 0)
        ((measurable_pi_apply (0 : Fin 1)).comp (measurable_invState.comp
          ((measurable_const (a := x₀)).prodMk (measurable_snd.fst.prodMk
            ((measurable_truncDemand k).comp measurable_fst)))))
    let P1 := (((ℕ → Fin 1 → ℝ≥0) × (Fin k → Fin 1 → ℝ≥0) ×
      (Fin (k + 1) → Fin 1 → ℝ≥0)) × ℝ≥0) × (ℕ → ℝ≥0)
    have hm1 : Measurable (fun p : P1 ↦
        Φ (invState x₀ k p.1.1.2.1 (truncDemand k p.1.1.1) 0) (p.1.2 : ℝ)
          ((∑ j : Fin (k + 1), (p.1.1.2.2 j 0 : ℝ)) -
            (∑ j : Fin k, (p.1.1.2.1 j 0 : ℝ))) p.2) := by
      have hmx : Measurable (fun p : P1 ↦ invState x₀ k p.1.1.2.1 (truncDemand k p.1.1.1) 0) :=
        (measurable_pi_apply (0 : Fin 1)).comp (measurable_invState.comp
          ((measurable_const (a := x₀)).prodMk (measurable_fst.fst.snd.fst.prodMk
            ((measurable_truncDemand k).comp measurable_fst.fst.fst))))
      have hmy : Measurable (fun p : P1 ↦ (p.1.2 : ℝ)) :=
        NNReal.continuous_coe.measurable.comp measurable_fst.snd
      have hmd : Measurable (fun p : P1 ↦
          (∑ j : Fin (k + 1), (p.1.1.2.2 j 0 : ℝ)) - (∑ j : Fin k, (p.1.1.2.1 j 0 : ℝ))) :=
        (Finset.measurable_sum Finset.univ fun j _ ↦
            NNReal.continuous_coe.measurable.comp ((measurable_pi_apply (0 : Fin 1)).comp
              ((measurable_pi_apply j).comp measurable_fst.fst.snd.snd))).sub
          (Finset.measurable_sum Finset.univ fun j _ ↦
            NNReal.continuous_coe.measurable.comp ((measurable_pi_apply (0 : Fin 1)).comp
              ((measurable_pi_apply j).comp measurable_fst.fst.snd.fst)))
      exact hΦ.comp (hmx.prodMk (hmy.prodMk (hmd.prodMk measurable_snd)))
    have hm2 := (hm1.lintegral_prod_right' (ν := μ)).lintegral_kernel_prod_right' (κ := κ_a)
    let κ_vs : Kernel ((ℕ → Fin 1 → ℝ≥0) × (Fin k → Fin 1 → ℝ≥0))
        (Fin (k + 1) → Fin 1 → ℝ≥0) :=
      (rolloutKernel π_star x₀ (k + 1)).comap
        (fun p ↦ truncDemand k p.1) ((measurable_truncDemand k).comp measurable_fst)
    have hm3 : Measurable (fun p :
        ((ℕ → Fin 1 → ℝ≥0) × (Fin k → Fin 1 → ℝ≥0)) × (Fin (k + 1) → Fin 1 → ℝ≥0) ↦
        (p.1.1, p.1.2, p.2)) :=
      measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
    have hm4 := (hm2.comp hm3).lintegral_kernel_prod_right' (κ := κ_vs)
    let κ_up : Kernel (ℕ → Fin 1 → ℝ≥0) (Fin k → Fin 1 → ℝ≥0) :=
      (rolloutKernel π_cb x₀ k).comap (truncDemand k) (measurable_truncDemand k)
    exact hm4.lintegral_kernel_prod_right' (κ := κ_up)
  · let κ_a : Kernel ((Fin k → Fin 1 → ℝ≥0) × (Fin (k + 1) → Fin 1 → ℝ≥0)) ℝ≥0 :=
      κ_cb.comap
        (fun p ↦ invState x₀ k p.1 (truncDemand k w₁) 0)
        ((measurable_pi_apply (0 : Fin 1)).comp
          ((measurable_invState_pair (truncDemand k w₁)).comp
            ((measurable_const (a := x₀)).prodMk measurable_fst)))
    let P2 := (((Fin k → Fin 1 → ℝ≥0) × (Fin (k + 1) → Fin 1 → ℝ≥0)) × ℝ≥0) × (ℕ → ℝ≥0)
    have hm1 : Measurable (fun p : P2 ↦
        Φ (invState x₀ k p.1.1.1 (truncDemand k w₁) 0) (p.1.2 : ℝ)
          ((∑ j : Fin (k + 1), (p.1.1.2 j 0 : ℝ)) - (∑ j : Fin k, (p.1.1.1 j 0 : ℝ))) p.2) := by
      have hmx : Measurable (fun p : P2 ↦ invState x₀ k p.1.1.1 (truncDemand k w₁) 0) :=
        (measurable_pi_apply (0 : Fin 1)).comp
          ((measurable_invState_pair (truncDemand k w₁)).comp
            ((measurable_const (a := x₀)).prodMk measurable_fst.fst.fst))
      have hmy : Measurable (fun p : P2 ↦ (p.1.2 : ℝ)) :=
        NNReal.continuous_coe.measurable.comp measurable_fst.snd
      have hmd : Measurable (fun p : P2 ↦
          (∑ j : Fin (k + 1), (p.1.1.2 j 0 : ℝ)) - (∑ j : Fin k, (p.1.1.1 j 0 : ℝ))) :=
        (Finset.measurable_sum Finset.univ fun j _ ↦
            NNReal.continuous_coe.measurable.comp ((measurable_pi_apply (0 : Fin 1)).comp
              ((measurable_pi_apply j).comp measurable_fst.fst.snd))).sub
          (Finset.measurable_sum Finset.univ fun j _ ↦
            NNReal.continuous_coe.measurable.comp ((measurable_pi_apply (0 : Fin 1)).comp
              ((measurable_pi_apply j).comp measurable_fst.fst.fst)))
      exact hΦ.comp (hmx.prodMk (hmy.prodMk (hmd.prodMk measurable_snd)))
    exact ((hm1.lintegral_prod_right' (ν := μ)).lintegral_kernel_prod_right'
      (κ := κ_a)).lintegral_prod_right'
  · set x := invState x₀ k u_prev (truncDemand k w₁) 0
    have hm1 : Measurable (fun p : ((Fin (k + 1) → Fin 1 → ℝ≥0) × ℝ≥0) × (ℕ → ℝ≥0) ↦
        Φ x (p.1.2 : ℝ)
          ((∑ j : Fin (k + 1), (p.1.1 j 0 : ℝ)) - (∑ j : Fin k, (u_prev j 0 : ℝ))) p.2) :=
      hΦ.comp ((measurable_const (a := x)).prodMk
        ((NNReal.continuous_coe.measurable.comp measurable_fst.snd).prodMk
          (((Finset.measurable_sum Finset.univ fun j _ ↦
            NNReal.continuous_coe.measurable.comp ((measurable_pi_apply (0 : Fin 1)).comp
              ((measurable_pi_apply j).comp measurable_fst.fst))).sub
                (measurable_const (a := ∑ j : Fin k, (u_prev j 0 : ℝ)))).prodMk
            measurable_snd)))
    exact (hm1.lintegral_prod_right').lintegral_prod_right'

private lemma expectedFiniteCostENN_costBalancing_le_aux (P : InventoryProblem 1)
    (hdem : IsIndependentBoundedDemand P.demandLaw)
    {N : ℕ} (hN : 1 ≤ N) {K a b m : ℝ} (hK : 0 ≤ K) (ha : 0 < a) (hm : 0 ≤ m) (hmb : m ≤ b)
    (hc : ∀ z ≥ 0, P.c z = K * (if 0 < z then 1 else 0) + m * z)
    (hr : ∀ j z, P.r j z = pwLinearHoldingCost a b z)
    {c_mult : ℝ≥0∞} (hc_one : 1 ≤ c_mult)
    (hstage_one : ∀ (k : Fin N) (x Δ : ℝ),
      let μ := P.demandLaw.map (fun w t ↦ w t 0)
      ∫⁻ y : ℝ≥0, ENNReal.ofReal
          (K * (if 0 < (y : ℝ) then 1 else 0) +
            expMarginalHolding μ N a m k x (y : ℝ) + expOneStepBacklog μ N b m k x (y : ℝ))
          ∂(costBalancingPolicy μ N K a b m k x) ≤
        c_mult * ∫⁻ y : ℝ≥0, ENNReal.ofReal
          (K * (if 0 < Δ ∧ Δ ≤ (y : ℝ) then 1 else 0) +
            (if (y : ℝ) < Δ then expMarginalHolding μ N a m k x (y : ℝ) else 0) +
            (if Δ ≤ (y : ℝ) then expOneStepBacklog μ N b m k x (y : ℝ) else 0))
          ∂(costBalancingPolicy μ N K a b m k x))
    (x₀ : Fin 1 → ℝ) (π_star : CausalPolicy 1) [∀ t, IsMarkovKernel (π_star t)] :
    let μ := P.demandLaw.map (fun w t ↦ w t 0)
    expectedFiniteCostENN P (costBalancingPolicy μ N K a b m).toMulti.toCausal x₀ N ≤
      c_mult * expectedFiniteCostENN P π_star x₀ N := by
  intro μ
  set π_cb := (costBalancingPolicy μ N K a b m).toMulti.toCausal
  obtain ⟨hprob, B, hB_raw⟩ := (isBoundedDemandUpTo_iff N).mp (hdem.isBoundedDemandUpTo N)
  have hm_proj0 : Measurable (fun (w : ℕ → Fin 1 → ℝ≥0) (t : ℕ) ↦ w t 0) :=
    measurable_pi_iff.mpr fun t ↦ (measurable_pi_apply (0 : Fin 1)).comp (measurable_pi_apply t)
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hm_proj0.aemeasurable).mpr hprob
  have hB : ∀ j < N, ∀ᵐ w_s ∂μ, (w_s j : ℝ) ≤ B := fun j hj ↦ by
    have hms : MeasurableSet {w_s : ℕ → ℝ≥0 | (w_s j : ℝ) ≤ B} :=
      measurableSet_le (NNReal.continuous_coe.measurable.comp (measurable_pi_apply j))
        measurable_const
    exact (ae_map_iff hm_proj0.aemeasurable hms).mpr (hB_raw j hj 0)
  have hm_init_w : Measurable (fun w : ℕ → Fin 1 → ℝ≥0 ↦
      ENNReal.ofReal (initialConst N a m (x₀ 0) (fun t ↦ w t 0))) := by
    simp_rw [initialConst_def, cumDemRange_def]
    have hm_c1 : Measurable (fun w : ℕ → Fin 1 → ℝ≥0 ↦
        m * max 0 ((∑ j ∈ Finset.Icc 0 (N - 1), (w j 0 : ℝ)) - x₀ 0)) :=
      (measurable_const (a := m)).mul ((measurable_const (a := (0 : ℝ))).max
        (((Finset.measurable_sum (Finset.Icc 0 (N - 1)) fun j _ ↦
          NNReal.continuous_coe.measurable.comp
            ((measurable_pi_apply (0 : Fin 1)).comp (measurable_pi_apply j)))).sub
              (measurable_const (a := x₀ 0))))
    have hm_c2 : Measurable (fun w : ℕ → Fin 1 → ℝ≥0 ↦
        ∑ n ∈ Finset.range N, a * max 0 (x₀ 0 - ∑ j ∈ Finset.Icc 0 n, (w j 0 : ℝ))) :=
      Finset.measurable_sum (Finset.range N) fun n _ ↦
        (measurable_const (a := a)).mul ((measurable_const (a := (0 : ℝ))).max
          ((measurable_const (a := x₀ 0)).sub (Finset.measurable_sum (Finset.Icc 0 n) fun j _ ↦
            NNReal.continuous_coe.measurable.comp
              ((measurable_pi_apply (0 : Fin 1)).comp (measurable_pi_apply j)))))
    exact ENNReal.measurable_ofReal.comp (hm_c1.add hm_c2)
  let stgTerm : Fin N → (Fin N → Fin 1 → ℝ≥0) × (ℕ → Fin 1 → ℝ≥0) → ℝ≥0∞ := fun k p ↦
    ENNReal.ofReal
      (K * (if 0 < (p.1 k 0 : ℝ) then 1 else 0) +
        marginalHoldingCost N a m k
          (scalarState (x₀ 0) (fun j ↦ p.1 j 0) (fun t ↦ p.2 t 0) k)
          (p.1 k 0) (fun t ↦ p.2 t 0) +
        oneStepBacklogCost N b m k
          (scalarState (x₀ 0) (fun j ↦ p.1 j 0) (fun t ↦ p.2 t 0) k)
          (p.1 k 0) (fun t ↦ p.2 t 0))
  have hm_stgTerm : ∀ k : Fin N, Measurable (stgTerm k) := fun k ↦ by
    have hm_u_j : ∀ j : Fin N,
        Measurable (fun p : (Fin N → Fin 1 → ℝ≥0) × (ℕ → Fin 1 → ℝ≥0) ↦ (p.1 j 0 : ℝ)) :=
      fun j ↦ NNReal.continuous_coe.measurable.comp
        ((measurable_pi_apply (0 : Fin 1)).comp ((measurable_pi_apply j).comp measurable_fst))
    have hm_w_j : ∀ j : Fin N,
        Measurable (fun p : (Fin N → Fin 1 → ℝ≥0) × (ℕ → Fin 1 → ℝ≥0) ↦ (p.2 (j : ℕ) 0 : ℝ)) :=
      fun j ↦ NNReal.continuous_coe.measurable.comp ((measurable_pi_apply (0 : Fin 1)).comp
        ((measurable_pi_apply (j : ℕ)).comp measurable_snd))
    have hm_sc : Measurable (fun p : (Fin N → Fin 1 → ℝ≥0) × (ℕ → Fin 1 → ℝ≥0) ↦
        scalarState (x₀ 0) (fun j ↦ p.1 j 0) (fun t ↦ p.2 t 0) k) := by
      simp_rw [scalarState_def]
      exact (measurable_const (a := x₀ 0)).add (Finset.measurable_sum Finset.univ fun j _ ↦
        Measurable.ite (by simp) ((hm_u_j j).sub (hm_w_j j)) (measurable_const (a := (0 : ℝ))))
    have hm_uk := hm_u_j k
    have hm_tup : Measurable (fun p : (Fin N → Fin 1 → ℝ≥0) × (ℕ → Fin 1 → ℝ≥0) ↦
        (scalarState (x₀ 0) (fun j ↦ p.1 j 0) (fun t ↦ p.2 t 0) k,
          ((p.1 k 0 : ℝ), ((0 : ℝ), fun t ↦ p.2 t 0)))) :=
      hm_sc.prodMk
        (hm_uk.prodMk ((measurable_const (a := (0 : ℝ))).prodMk (hm_proj0.comp measurable_snd)))
    have hm_k1 : Measurable (fun p : (Fin N → Fin 1 → ℝ≥0) × (ℕ → Fin 1 → ℝ≥0) ↦
        K * (if 0 < (p.1 k 0 : ℝ) then (1 : ℝ) else 0)) :=
      (measurable_const (a := K)).mul ((measurable_const (a := (1 : ℝ))).ite
        (measurableSet_lt (measurable_const (a := (0 : ℝ))) hm_uk)
        (measurable_const (a := (0 : ℝ))))
    exact ENNReal.measurable_ofReal.comp
      ((hm_k1.add ((measurable_marginalHoldingCost_cb N a m k).comp hm_tup)).add
        ((measurable_oneStepBacklogCost_cb N b m k).comp hm_tup))
  have hexpand : ∀ (π : CausalPolicy 1) [∀ t, IsMarkovKernel (π t)],
      expectedFiniteCostENN P π x₀ N =
        (1 / (N : ℝ≥0∞)) *
          ((∫⁻ w, ENNReal.ofReal (initialConst N a m (x₀ 0) (fun t ↦ w t 0)) ∂P.demandLaw) +
            ∑ k : Fin N, ∫⁻ w, ∫⁻ u, stgTerm k (u, w) ∂(rolloutKernel π x₀ N w) ∂P.demandLaw) :=
    fun π _ ↦ by
      rw [expectedFiniteCostENN_def]
      have hcongr : ∀ w,
          (∫⁻ u, finiteAvgCostENN P x₀ N u w ∂(rolloutKernel π x₀ N w)) =
            (1 / (N : ℝ≥0∞)) *
              (ENNReal.ofReal (initialConst N a m (x₀ 0) (fun t ↦ w t 0)) +
                ∑ k : Fin N, ∫⁻ u, stgTerm k (u, w) ∂(rolloutKernel π x₀ N w)) := fun w ↦ by
        have h1 : ∀ u, finiteAvgCostENN P x₀ N u w =
            (1 / (N : ℝ≥0∞)) * (ENNReal.ofReal (initialConst N a m (x₀ 0) (fun t ↦ w t 0)) +
              ∑ k : Fin N, stgTerm k (u, w)) := fun u ↦
          finiteAvgCostENN_pwLinear_eq_marginal P hN hK ha hm hmb hc hr x₀ u w
        simp_rw [h1]
        have hm_uw : ∀ k : Fin N, Measurable (fun u ↦ stgTerm k (u, w)) := fun k ↦
          (hm_stgTerm k).comp (measurable_id.prodMk (measurable_const (a := w)))
        have hm_in_sum : Measurable (fun u : Fin N → Fin 1 → ℝ≥0 ↦
            ENNReal.ofReal (initialConst N a m (x₀ 0) (fun t ↦ w t 0)) +
              ∑ k : Fin N, stgTerm k (u, w)) :=
          (measurable_const (a := ENNReal.ofReal
            (initialConst N a m (x₀ 0) (fun t ↦ w t 0)))).add
            (Finset.measurable_sum Finset.univ fun k _ ↦ hm_uw k)
        rw [lintegral_const_mul _ hm_in_sum,
          lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_finsetSum Finset.univ fun k _ ↦ hm_uw k]
      simp_rw [hcongr]
      have hm_out : ∀ k : Fin N, Measurable (fun w ↦
          ∫⁻ u, stgTerm k (u, w) ∂(rolloutKernel π x₀ N w)) := fun k ↦
        ((hm_stgTerm k).comp (measurable_snd.prodMk measurable_fst)).lintegral_kernel_prod_right'
      have hm_out_sum : Measurable (fun w : ℕ → Fin 1 → ℝ≥0 ↦
          ENNReal.ofReal (initialConst N a m (x₀ 0) (fun t ↦ w t 0)) +
            ∑ k : Fin N, ∫⁻ u, stgTerm k (u, w) ∂(rolloutKernel π x₀ N w)) :=
        hm_init_w.add (Finset.measurable_sum Finset.univ fun k _ ↦ hm_out k)
      rw [lintegral_const_mul _ hm_out_sum,
        lintegral_add_left hm_init_w, lintegral_finsetSum Finset.univ fun k _ ↦ hm_out k]
  rw [hexpand π_cb, hexpand π_star, ← mul_assoc, mul_comm c_mult (1 / (N : ℝ≥0∞)), mul_assoc]
  refine mul_le_mul_right ?_ _
  rw [mul_add]
  have hinit_le :
      (∫⁻ w, ENNReal.ofReal (initialConst N a m (x₀ 0) (fun t ↦ w t 0)) ∂P.demandLaw) ≤
        c_mult * ∫⁻ w, ENNReal.ofReal (initialConst N a m (x₀ 0) (fun t ↦ w t 0)) ∂P.demandLaw := by
    simpa only [mul_one, mul_comm _ c_mult] using mul_le_mul_right hc_one
      (∫⁻ w, ENNReal.ofReal (initialConst N a m (x₀ 0) (fun t ↦ w t 0)) ∂P.demandLaw)
  refine add_le_add hinit_le ?_
  let chgTerm : Fin N → (Fin N → Fin 1 → ℝ≥0) → (Fin N → Fin 1 → ℝ≥0) →
      (ℕ → Fin 1 → ℝ≥0) → ℝ≥0∞ := fun k u u_star w ↦
    ENNReal.ofReal
      (K * (if cumOrders (fun j ↦ u j 0) k < cumOrders (fun j ↦ u_star j 0) ((k : ℕ) + 1) ∧
            cumOrders (fun j ↦ u_star j 0) ((k : ℕ) + 1) ≤
              cumOrders (fun j ↦ u j 0) ((k : ℕ) + 1) then 1 else 0) +
        (if cumOrders (fun j ↦ u j 0) ((k : ℕ) + 1) <
            cumOrders (fun j ↦ u_star j 0) ((k : ℕ) + 1) then
          marginalHoldingCost N a m k
            (scalarState (x₀ 0) (fun j ↦ u j 0) (fun t ↦ w t 0) k) (u k 0) (fun t ↦ w t 0)
        else 0) +
        (if cumOrders (fun j ↦ u_star j 0) ((k : ℕ) + 1) ≤
            cumOrders (fun j ↦ u j 0) ((k : ℕ) + 1) then
          oneStepBacklogCost N b m k
            (scalarState (x₀ 0) (fun j ↦ u j 0) (fun t ↦ w t 0) k) (u k 0) (fun t ↦ w t 0)
        else 0))
  have hstage_le : ∀ k : Fin N,
      (∫⁻ w, ∫⁻ u, stgTerm k (u, w) ∂(rolloutKernel π_cb x₀ N w) ∂P.demandLaw) ≤
        c_mult * ∫⁻ w, ∫⁻ u, ∫⁻ u_star, chgTerm k u u_star w
          ∂(rolloutKernel π_star x₀ N w) ∂(rolloutKernel π_cb x₀ N w) ∂P.demandLaw := fun k ↦ by
    let Φ_L : ℝ → ℝ → ℝ → (ℕ → ℝ≥0) → ℝ≥0∞ := fun x y _ w_s ↦
      ENNReal.ofReal (K * (if 0 < y then 1 else 0) +
        marginalHoldingCost N a m k x y w_s + oneStepBacklogCost N b m k x y w_s)
    let Φ_R : ℝ → ℝ → ℝ → (ℕ → ℝ≥0) → ℝ≥0∞ := fun x y Δ w_s ↦
      ENNReal.ofReal
        (K * (if 0 < Δ ∧ Δ ≤ y then 1 else 0) +
          (if y < Δ then marginalHoldingCost N a m k x y w_s else 0) +
          (if Δ ≤ y then oneStepBacklogCost N b m k x y w_s else 0))
    have hm_ΦL : Measurable (fun q : ℝ × ℝ × ℝ × (ℕ → ℝ≥0) ↦ Φ_L q.1 q.2.1 q.2.2.1 q.2.2.2) := by
      have hm_1 : Measurable (fun q : ℝ × ℝ × ℝ × (ℕ → ℝ≥0) ↦
          K * (if 0 < q.2.1 then (1 : ℝ) else 0)) :=
        (measurable_const (a := K)).mul ((measurable_const (a := (1 : ℝ))).ite
          (measurableSet_lt (measurable_const (a := (0 : ℝ))) measurable_snd.fst)
          (measurable_const (a := (0 : ℝ))))
      exact ENNReal.measurable_ofReal.comp
        ((hm_1.add (measurable_marginalHoldingCost_cb N a m k)).add
          (measurable_oneStepBacklogCost_cb N b m k))
    have hm_ΦR : Measurable (fun q : ℝ × ℝ × ℝ × (ℕ → ℝ≥0) ↦ Φ_R q.1 q.2.1 q.2.2.1 q.2.2.2) := by
      have hm_1 : Measurable (fun q : ℝ × ℝ × ℝ × (ℕ → ℝ≥0) ↦
          K * (if 0 < q.2.2.1 ∧ q.2.2.1 ≤ q.2.1 then (1 : ℝ) else 0)) :=
        (measurable_const (a := K)).mul ((measurable_const (a := (1 : ℝ))).ite
          ((measurableSet_lt (measurable_const (a := (0 : ℝ))) measurable_snd.snd.fst).inter
            (measurableSet_le measurable_snd.snd.fst measurable_snd.fst))
          (measurable_const (a := (0 : ℝ))))
      have hm_2 : Measurable (fun q : ℝ × ℝ × ℝ × (ℕ → ℝ≥0) ↦
          if q.2.1 < q.2.2.1 then marginalHoldingCost N a m k q.1 q.2.1 q.2.2.2 else 0) :=
        (measurable_marginalHoldingCost_cb N a m k).ite
          (measurableSet_lt measurable_snd.fst measurable_snd.snd.fst)
          (measurable_const (a := (0 : ℝ)))
      have hm_3 : Measurable (fun q : ℝ × ℝ × ℝ × (ℕ → ℝ≥0) ↦
          if q.2.2.1 ≤ q.2.1 then oneStepBacklogCost N b m k q.1 q.2.1 q.2.2.2 else 0) :=
        (measurable_oneStepBacklogCost_cb N b m k).ite
          (measurableSet_le measurable_snd.snd.fst measurable_snd.fst)
          (measurable_const (a := (0 : ℝ)))
      exact ENNReal.measurable_ofReal.comp ((hm_1.add hm_2).add hm_3)
    have hL_eq : (∫⁻ w, ∫⁻ u, stgTerm k (u, w) ∂(rolloutKernel π_cb x₀ N w) ∂P.demandLaw) =
        ∫⁻ w, ∫⁻ u, ∫⁻ u_star,
          Φ_L (scalarState (x₀ 0) (fun j ↦ u j 0) (fun t ↦ w t 0) k) (u k 0 : ℝ)
            (cumOrders (fun j ↦ u_star j 0) ((k : ℕ) + 1) - cumOrders (fun j ↦ u j 0) k)
            (fun t ↦ w t 0)
          ∂(rolloutKernel π_star x₀ N w) ∂(rolloutKernel π_cb x₀ N w) ∂P.demandLaw := by
      refine lintegral_congr fun w ↦ lintegral_congr fun u ↦ ?_
      simp [Φ_L, stgTerm]
    have hR_eq : (∫⁻ w, ∫⁻ u, ∫⁻ u_star, chgTerm k u u_star w
          ∂(rolloutKernel π_star x₀ N w) ∂(rolloutKernel π_cb x₀ N w) ∂P.demandLaw) =
        ∫⁻ w, ∫⁻ u, ∫⁻ u_star,
          Φ_R (scalarState (x₀ 0) (fun j ↦ u j 0) (fun t ↦ w t 0) k) (u k 0 : ℝ)
            (cumOrders (fun j ↦ u_star j 0) ((k : ℕ) + 1) - cumOrders (fun j ↦ u j 0) k)
            (fun t ↦ w t 0)
          ∂(rolloutKernel π_star x₀ N w) ∂(rolloutKernel π_cb x₀ N w) ∂P.demandLaw := by
      refine lintegral_congr fun w ↦ lintegral_congr fun u ↦ lintegral_congr fun u_star ↦ ?_
      dsimp only [chgTerm, Φ_R]
      have hsucc := cumOrders_succ (fun j ↦ u j 0) k
      have hiff0 : (cumOrders (fun j ↦ u j 0) k < cumOrders (fun j ↦ u_star j 0) ((k : ℕ) + 1) ∧
          cumOrders (fun j ↦ u_star j 0) ((k : ℕ) + 1) ≤
            cumOrders (fun j ↦ u j 0) ((k : ℕ) + 1)) ↔
          (0 < cumOrders (fun j ↦ u_star j 0) ((k : ℕ) + 1) - cumOrders (fun j ↦ u j 0) k ∧
            cumOrders (fun j ↦ u_star j 0) ((k : ℕ) + 1) -
              cumOrders (fun j ↦ u j 0) k ≤ (u k 0 : ℝ)) := by
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      have hiff1 : (cumOrders (fun j ↦ u j 0) ((k : ℕ) + 1) <
          cumOrders (fun j ↦ u_star j 0) ((k : ℕ) + 1)) ↔
          (u k 0 : ℝ) < cumOrders (fun j ↦ u_star j 0) ((k : ℕ) + 1) -
            cumOrders (fun j ↦ u j 0) k := by
        constructor <;> intro h <;> linarith
      have hiff2 : (cumOrders (fun j ↦ u_star j 0) ((k : ℕ) + 1) ≤
          cumOrders (fun j ↦ u j 0) ((k : ℕ) + 1)) ↔
          cumOrders (fun j ↦ u_star j 0) ((k : ℕ) + 1) -
            cumOrders (fun j ↦ u j 0) k ≤ (u k 0 : ℝ) := by
        constructor <;> intro h <;> linarith
      rw [if_congr hiff0 rfl rfl, if_congr hiff1 rfl rfl, if_congr hiff2 rfl rfl]
    rw [hL_eq, hR_eq,
      lintegral_cb_pair_stage_eq P hdem N K a b m x₀ π_star k hm_ΦL (fun x y _ w ↦ by
        dsimp only [Φ_L]
        rw [marginalHoldingCost_futDemand_eq, oneStepBacklogCost_futDemand_eq k.isLt]),
      lintegral_cb_pair_stage_eq P hdem N K a b m x₀ π_star k hm_ΦR (fun x y Δ w ↦ by
        dsimp only [Φ_R]
        rw [marginalHoldingCost_futDemand_eq, oneStepBacklogCost_futDemand_eq k.isLt])]
    obtain ⟨hm_outer_w1, hm_up, hm_vs⟩ :=
      measurable_stage_coupled_integrals hm_ΦR μ (costBalancingPolicy μ N K a b m k)
        π_cb π_star x₀ k
    rw [← lintegral_const_mul _ hm_outer_w1]
    refine lintegral_mono fun w₁ ↦ ?_
    rw [← lintegral_const_mul _ (hm_up w₁)]
    refine lintegral_mono fun u_prev ↦ ?_
    rw [← lintegral_const_mul _ (hm_vs w₁ u_prev)]
    set x := invState x₀ k u_prev (truncDemand k w₁) 0
    refine lintegral_mono fun v_star ↦ ?_
    set Δ := (∑ j : Fin ((k : ℕ) + 1), (v_star j 0 : ℝ)) - (∑ j : Fin k, (u_prev j 0 : ℝ))
    have hev_L : ∀ a_val : ℝ≥0,
        (∫⁻ w_s, Φ_L x (a_val : ℝ) Δ w_s ∂μ) =
          ENNReal.ofReal (K * (if 0 < (a_val : ℝ) then 1 else 0) +
            expMarginalHolding μ N a m k x (a_val : ℝ) +
            expOneStepBacklog μ N b m k x (a_val : ℝ)) := fun a_val ↦ by
      dsimp only [Φ_L]
      have hK_nn : 0 ≤ K * (if 0 < (a_val : ℝ) then (1 : ℝ) else 0) :=
        mul_nonneg hK (by split_ifs <;> norm_num)
      have hint0 : Integrable (fun _ : ℕ → ℝ≥0 ↦ K * (if 0 < (a_val : ℝ) then 1 else 0)) μ :=
        integrable_const _
      have hint1 := integrable_marginalHoldingCost_cb (N := N) ha.le hm k x (a_val : ℝ) (μ := μ)
      have hint2 := integrable_oneStepBacklogCost_cb (N := N) hm hmb k x (a_val : ℝ) (hB k k.isLt)
      have hint01 : Integrable (fun w_s ↦
          K * (if 0 < (a_val : ℝ) then 1 else 0) +
            marginalHoldingCost N a m k x (a_val : ℝ) w_s) μ := hint0.add hint1
      have hint_all : Integrable (fun w_s ↦
          (K * (if 0 < (a_val : ℝ) then 1 else 0) +
            marginalHoldingCost N a m k x (a_val : ℝ) w_s) +
          oneStepBacklogCost N b m k x (a_val : ℝ) w_s) μ := hint01.add hint2
      rw [← ofReal_integral_eq_lintegral_ofReal hint_all
        (Eventually.of_forall fun w_s ↦ add_nonneg
          (add_nonneg hK_nn (marginalHoldingCost_nonneg ha.le hm _ _ _ _))
          (oneStepBacklogCost_nonneg hm hmb _ _ _ _)),
        integral_add hint01 hint2, integral_add hint0 hint1,
        ← expMarginalHolding_def, ← expOneStepBacklog_def]
      congr 1; simp
    have hev_R : ∀ a_val : ℝ≥0,
        (∫⁻ w_s, Φ_R x (a_val : ℝ) Δ w_s ∂μ) =
          ENNReal.ofReal (K * (if 0 < Δ ∧ Δ ≤ (a_val : ℝ) then 1 else 0) +
            (if (a_val : ℝ) < Δ then expMarginalHolding μ N a m k x (a_val : ℝ) else 0) +
            (if Δ ≤ (a_val : ℝ) then expOneStepBacklog μ N b m k x (a_val : ℝ) else 0)) :=
      fun a_val ↦ by
        dsimp only [Φ_R]
        have hK_nn : 0 ≤ K * (if 0 < Δ ∧ Δ ≤ (a_val : ℝ) then (1 : ℝ) else 0) :=
          mul_nonneg hK (by split_ifs <;> norm_num)
        have hint0 : Integrable (fun _ : ℕ → ℝ≥0 ↦
            K * (if 0 < Δ ∧ Δ ≤ (a_val : ℝ) then 1 else 0)) μ := integrable_const _
        have hint1 : Integrable (fun w_s ↦
            if (a_val : ℝ) < Δ then marginalHoldingCost N a m k x (a_val : ℝ) w_s else 0) μ := by
          split_ifs
          · exact integrable_marginalHoldingCost_cb ha.le hm k x (a_val : ℝ)
          · exact integrable_zero _ _ _
        have hint2 : Integrable (fun w_s ↦
            if Δ ≤ (a_val : ℝ) then oneStepBacklogCost N b m k x (a_val : ℝ) w_s else 0) μ := by
          split_ifs
          · exact integrable_oneStepBacklogCost_cb hm hmb k x (a_val : ℝ) (hB k k.isLt)
          · exact integrable_zero _ _ _
        have hnn_h : ∀ w_s, 0 ≤ if (a_val : ℝ) < Δ then
            marginalHoldingCost N a m k x (a_val : ℝ) w_s else 0 := fun w_s ↦ by
          by_cases hlt : (a_val : ℝ) < Δ
          · simp [hlt, marginalHoldingCost_nonneg ha.le hm _ _ _ _]
          · simp [hlt]
        have hnn_b : ∀ w_s, 0 ≤ if Δ ≤ (a_val : ℝ) then
            oneStepBacklogCost N b m k x (a_val : ℝ) w_s else 0 := fun w_s ↦ by
          by_cases hle : Δ ≤ (a_val : ℝ)
          · simp [hle, oneStepBacklogCost_nonneg hm hmb _ _ _ _]
          · simp [hle]
        have hint01 : Integrable (fun w_s ↦
            K * (if 0 < Δ ∧ Δ ≤ (a_val : ℝ) then 1 else 0) +
              if (a_val : ℝ) < Δ then marginalHoldingCost N a m k x (a_val : ℝ) w_s else 0) μ :=
          hint0.add hint1
        have hint_all : Integrable (fun w_s ↦
            (K * (if 0 < Δ ∧ Δ ≤ (a_val : ℝ) then 1 else 0) +
              if (a_val : ℝ) < Δ then marginalHoldingCost N a m k x (a_val : ℝ) w_s else 0) +
            if Δ ≤ (a_val : ℝ) then oneStepBacklogCost N b m k x (a_val : ℝ) w_s else 0) μ :=
          hint01.add hint2
        rw [← ofReal_integral_eq_lintegral_ofReal hint_all
          (Eventually.of_forall fun w_s ↦ add_nonneg (add_nonneg hK_nn (hnn_h w_s)) (hnn_b w_s)),
          integral_add hint01 hint2, integral_add hint0 hint1]
        congr 1; congr 1
        · congr 1
          · simp
          · by_cases hlt : (a_val : ℝ) < Δ <;> simp [hlt, expMarginalHolding_def]
        · by_cases hle : Δ ≤ (a_val : ℝ) <;> simp [hle, expOneStepBacklog_def]
    change (∫⁻ a_val, ∫⁻ w_s, Φ_L x (a_val : ℝ) Δ w_s ∂μ
        ∂(costBalancingPolicy μ N K a b m k x)) ≤
      c_mult * (∫⁻ a_val, ∫⁻ w_s, Φ_R x (a_val : ℝ) Δ w_s ∂μ
        ∂(costBalancingPolicy μ N K a b m k x))
    rw [lintegral_congr hev_L, lintegral_congr hev_R]
    exact hstage_one k x Δ
  calc ∑ k : Fin N, ∫⁻ w, ∫⁻ u, stgTerm k (u, w) ∂(rolloutKernel π_cb x₀ N w) ∂P.demandLaw
      ≤ ∑ k : Fin N, c_mult * ∫⁻ w, ∫⁻ u, ∫⁻ u_star, chgTerm k u u_star w
          ∂(rolloutKernel π_star x₀ N w) ∂(rolloutKernel π_cb x₀ N w) ∂P.demandLaw :=
        Finset.sum_le_sum fun k _ ↦ hstage_le k
    _ = c_mult * ∑ k : Fin N, ∫⁻ w, ∫⁻ u, ∫⁻ u_star, chgTerm k u u_star w
          ∂(rolloutKernel π_star x₀ N w) ∂(rolloutKernel π_cb x₀ N w) ∂P.demandLaw :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ c_mult * ∑ k : Fin N, ∫⁻ w, ∫⁻ u_star, stgTerm k (u_star, w)
          ∂(rolloutKernel π_star x₀ N w) ∂P.demandLaw := by
        refine mul_le_mul_right ?_ c_mult
        have hm_chg_all : ∀ k : Fin N, Measurable (fun p :
            ((ℕ → Fin 1 → ℝ≥0) × (Fin N → Fin 1 → ℝ≥0)) × (Fin N → Fin 1 → ℝ≥0) ↦
            chgTerm k p.1.2 p.2 p.1.1) := fun k ↦ by
          have hm_u1 : ∀ j : Fin N, Measurable (fun p :
              ((ℕ → Fin 1 → ℝ≥0) × (Fin N → Fin 1 → ℝ≥0)) × (Fin N → Fin 1 → ℝ≥0) ↦
              (p.1.2 j 0 : ℝ)) := fun j ↦
            NNReal.continuous_coe.measurable.comp ((measurable_pi_apply (0 : Fin 1)).comp
              ((measurable_pi_apply j).comp measurable_fst.snd))
          have hm_u2 : ∀ j : Fin N, Measurable (fun p :
              ((ℕ → Fin 1 → ℝ≥0) × (Fin N → Fin 1 → ℝ≥0)) × (Fin N → Fin 1 → ℝ≥0) ↦
              (p.2 j 0 : ℝ)) := fun j ↦
            NNReal.continuous_coe.measurable.comp ((measurable_pi_apply (0 : Fin 1)).comp
              ((measurable_pi_apply j).comp measurable_snd))
          have hm_wj : ∀ j : Fin N, Measurable (fun p :
              ((ℕ → Fin 1 → ℝ≥0) × (Fin N → Fin 1 → ℝ≥0)) × (Fin N → Fin 1 → ℝ≥0) ↦
              (p.1.1 (j : ℕ) 0 : ℝ)) := fun j ↦
            NNReal.continuous_coe.measurable.comp ((measurable_pi_apply (0 : Fin 1)).comp
              ((measurable_pi_apply (j : ℕ)).comp measurable_fst.fst))
          let R_chg := ((ℕ → Fin 1 → ℝ≥0) × (Fin N → Fin 1 → ℝ≥0)) × (Fin N → Fin 1 → ℝ≥0)
          have hm_cu0 : Measurable (fun p : R_chg ↦ cumOrders (fun j ↦ p.1.2 j 0) k) := by
            simp_rw [cumOrders_def]
            exact Finset.measurable_sum Finset.univ fun j _ ↦
              Measurable.ite (by simp) (hm_u1 j) (measurable_const (a := (0 : ℝ)))
          have hm_cu1 : Measurable (fun p : R_chg ↦
              cumOrders (fun j ↦ p.1.2 j 0) ((k : ℕ) + 1)) := by
            simp_rw [cumOrders_def]
            exact Finset.measurable_sum Finset.univ fun j _ ↦
              Measurable.ite (by simp) (hm_u1 j) (measurable_const (a := (0 : ℝ)))
          have hm_cu2 : Measurable (fun p : R_chg ↦
              cumOrders (fun j ↦ p.2 j 0) ((k : ℕ) + 1)) := by
            simp_rw [cumOrders_def]
            exact Finset.measurable_sum Finset.univ fun j _ ↦
              Measurable.ite (by simp) (hm_u2 j) (measurable_const (a := (0 : ℝ)))
          have hm_sc : Measurable (fun p : R_chg ↦
              scalarState (x₀ 0) (fun j ↦ p.1.2 j 0) (fun t ↦ p.1.1 t 0) k) := by
            simp_rw [scalarState_def]
            exact (measurable_const (a := x₀ 0)).add (Finset.measurable_sum Finset.univ fun j _ ↦
              Measurable.ite (by simp) ((hm_u1 j).sub (hm_wj j)) (measurable_const (a := (0 : ℝ))))
          have hm_uk := hm_u1 k
          have hm_tup : Measurable (fun p : R_chg ↦
              (scalarState (x₀ 0) (fun j ↦ p.1.2 j 0) (fun t ↦ p.1.1 t 0) k,
                ((p.1.2 k 0 : ℝ), ((0 : ℝ), fun t ↦ p.1.1 t 0)))) :=
            hm_sc.prodMk (hm_uk.prodMk
              ((measurable_const (a := (0 : ℝ))).prodMk (hm_proj0.comp measurable_fst.fst)))
          have hm_c1 : Measurable (fun p : R_chg ↦
              K * (if cumOrders (fun j ↦ p.1.2 j 0) k <
                    cumOrders (fun j ↦ p.2 j 0) ((k : ℕ) + 1) ∧
                  cumOrders (fun j ↦ p.2 j 0) ((k : ℕ) + 1) ≤
                    cumOrders (fun j ↦ p.1.2 j 0) ((k : ℕ) + 1) then (1 : ℝ) else 0)) :=
            (measurable_const (a := K)).mul ((measurable_const (a := (1 : ℝ))).ite
              ((measurableSet_lt hm_cu0 hm_cu2).inter (measurableSet_le hm_cu2 hm_cu1))
              (measurable_const (a := (0 : ℝ))))
          have hm_c2 : Measurable (fun p : R_chg ↦
              if cumOrders (fun j ↦ p.1.2 j 0) ((k : ℕ) + 1) <
                  cumOrders (fun j ↦ p.2 j 0) ((k : ℕ) + 1) then
                marginalHoldingCost N a m k
                  (scalarState (x₀ 0) (fun j ↦ p.1.2 j 0) (fun t ↦ p.1.1 t 0) k)
                  (p.1.2 k 0) (fun t ↦ p.1.1 t 0) else 0) :=
            ((measurable_marginalHoldingCost_cb N a m k).comp hm_tup).ite
              (measurableSet_lt hm_cu1 hm_cu2) (measurable_const (a := (0 : ℝ)))
          have hm_c3 : Measurable (fun p : R_chg ↦
              if cumOrders (fun j ↦ p.2 j 0) ((k : ℕ) + 1) ≤
                  cumOrders (fun j ↦ p.1.2 j 0) ((k : ℕ) + 1) then
                oneStepBacklogCost N b m k
                  (scalarState (x₀ 0) (fun j ↦ p.1.2 j 0) (fun t ↦ p.1.1 t 0) k)
                  (p.1.2 k 0) (fun t ↦ p.1.1 t 0) else 0) :=
            ((measurable_oneStepBacklogCost_cb N b m k).comp hm_tup).ite
              (measurableSet_le hm_cu2 hm_cu1) (measurable_const (a := (0 : ℝ)))
          exact ENNReal.measurable_ofReal.comp ((hm_c1.add hm_c2).add hm_c3)
        have hm_chg_w : ∀ k : Fin N, Measurable (fun w ↦
            ∫⁻ u, ∫⁻ u_star, chgTerm k u u_star w
              ∂(rolloutKernel π_star x₀ N w) ∂(rolloutKernel π_cb x₀ N w)) := fun k ↦ by
          let κ_st : Kernel ((ℕ → Fin 1 → ℝ≥0) × (Fin N → Fin 1 → ℝ≥0))
              (Fin N → Fin 1 → ℝ≥0) :=
            (rolloutKernel π_star x₀ N).comap Prod.fst measurable_fst
          have hm_in := (hm_chg_all k).lintegral_kernel_prod_right' (κ := κ_st)
          exact hm_in.lintegral_kernel_prod_right'
        have hm_stg_w : ∀ k : Fin N, Measurable (fun w ↦
            ∫⁻ u_star, stgTerm k (u_star, w) ∂(rolloutKernel π_star x₀ N w)) := fun k ↦
          ((hm_stgTerm k).comp (measurable_snd.prodMk measurable_fst)).lintegral_kernel_prod_right'
        rw [← lintegral_finsetSum Finset.univ fun k _ ↦ hm_chg_w k,
          ← lintegral_finsetSum Finset.univ fun k _ ↦ hm_stg_w k]
        refine lintegral_mono fun w ↦ ?_
        have hm_chg_u : ∀ k : Fin N, Measurable (fun u ↦
            ∫⁻ u_star, chgTerm k u u_star w ∂(rolloutKernel π_star x₀ N w)) := fun k ↦
          ((hm_chg_all k).comp
            (((measurable_const (a := w)).prodMk measurable_fst).prodMk
              measurable_snd)).lintegral_prod_right'
        rw [← lintegral_finsetSum Finset.univ fun k _ ↦ hm_chg_u k]
        calc (∫⁻ u, ∑ k : Fin N, ∫⁻ u_star, chgTerm k u u_star w
                ∂(rolloutKernel π_star x₀ N w) ∂(rolloutKernel π_cb x₀ N w))
            ≤ ∫⁻ _u, (∑ k : Fin N, ∫⁻ u_star, stgTerm k (u_star, w)
                ∂(rolloutKernel π_star x₀ N w)) ∂(rolloutKernel π_cb x₀ N w) := by
              refine lintegral_mono fun u ↦ ?_
              have hm_us1 : ∀ k : Fin N, Measurable (fun u_star ↦ chgTerm k u u_star w) := fun k ↦
                (hm_chg_all k).comp ((measurable_const (a := (w, u))).prodMk measurable_id)
              have hm_us2 : ∀ k : Fin N, Measurable (fun u_star ↦ stgTerm k (u_star, w)) := fun k ↦
                (hm_stgTerm k).comp (measurable_id.prodMk (measurable_const (a := w)))
              rw [← lintegral_finsetSum Finset.univ fun k _ ↦ hm_us1 k,
                ← lintegral_finsetSum Finset.univ fun k _ ↦ hm_us2 k]
              refine lintegral_mono fun u_star ↦ ?_
              dsimp only [chgTerm, stgTerm]
              have hnn_chg : ∀ k ∈ (Finset.univ : Finset (Fin N)),
                  0 ≤ K * (if cumOrders (fun j ↦ u j 0) k <
                        cumOrders (fun j ↦ u_star j 0) ((k : ℕ) + 1) ∧
                      cumOrders (fun j ↦ u_star j 0) ((k : ℕ) + 1) ≤
                        cumOrders (fun j ↦ u j 0) ((k : ℕ) + 1) then 1 else 0) +
                    (if cumOrders (fun j ↦ u j 0) ((k : ℕ) + 1) <
                        cumOrders (fun j ↦ u_star j 0) ((k : ℕ) + 1) then
                      marginalHoldingCost N a m k
                        (scalarState (x₀ 0) (fun j ↦ u j 0) (fun t ↦ w t 0) k)
                        (u k 0) (fun t ↦ w t 0) else 0) +
                    (if cumOrders (fun j ↦ u_star j 0) ((k : ℕ) + 1) ≤
                        cumOrders (fun j ↦ u j 0) ((k : ℕ) + 1) then
                      oneStepBacklogCost N b m k
                        (scalarState (x₀ 0) (fun j ↦ u j 0) (fun t ↦ w t 0) k)
                        (u k 0) (fun t ↦ w t 0) else 0) := fun k _ ↦ by
                refine add_nonneg (add_nonneg (mul_nonneg hK (by split_ifs <;> norm_num)) ?_) ?_
                · by_cases hlt : cumOrders (fun j ↦ u j 0) ((k : ℕ) + 1) <
                      cumOrders (fun j ↦ u_star j 0) ((k : ℕ) + 1)
                  · simp [hlt, marginalHoldingCost_nonneg ha.le hm _ _ _ _]
                  · simp [hlt]
                · by_cases hle : cumOrders (fun j ↦ u_star j 0) ((k : ℕ) + 1) ≤
                      cumOrders (fun j ↦ u j 0) ((k : ℕ) + 1)
                  · simp [hle, oneStepBacklogCost_nonneg hm hmb _ _ _ _]
                  · simp [hle]
              rw [← ENNReal.ofReal_sum_of_nonneg hnn_chg,
                ← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ add_nonneg
                  (add_nonneg (mul_nonneg hK (by split_ifs <;> norm_num))
                    (marginalHoldingCost_nonneg ha.le hm _ _ _ _))
                  (oneStepBacklogCost_nonneg hm hmb _ _ _ _)]
              refine ENNReal.ofReal_le_ofReal ?_
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
                Finset.sum_add_distrib, Finset.sum_add_distrib]
              exact add_le_add
                (add_le_add
                  (sum_fixedCost_crossing_le hK (fun j ↦ u j 0) (fun j ↦ u_star j 0))
                  (sum_marginalHoldingCost_lt_le ha.le hm (x₀ 0)
                    (fun j ↦ u j 0) (fun j ↦ u_star j 0) (fun t ↦ w t 0)))
                (sum_oneStepBacklogCost_ge_le hm hmb (x₀ 0)
                  (fun j ↦ u j 0) (fun j ↦ u_star j 0) (fun t ↦ w t 0))
          _ = ∑ k : Fin N, ∫⁻ u_star, stgTerm k (u_star, w) ∂(rolloutKernel π_star x₀ N w) := by
              simp

/-- Single-location 2-approximation theorem (Levi--Pál--Roundy--Shmoys 2007): under independent
bounded demands, linear ordering cost `c(z) = m * z` (`0 ≤ m`), and piecewise-linear
holding/backorder cost `r(z) = a * max 0 z + b * max 0 (-z)` (`0 < a`, `m ≤ b`), the deterministic
cost-balancing policy `costBalancingPolicy μ N 0 a b m` achieves finite-horizon expected cost at
most `2` times that of any causal Markov policy `π_star`. -/
theorem expectedFiniteCostENN_costBalancing_linear_le (P : InventoryProblem 1)
    (hdem : IsIndependentBoundedDemand P.demandLaw)
    {N : ℕ} (hN : 1 ≤ N) {a b m : ℝ} (ha : 0 < a) (hm : 0 ≤ m) (hmb : m ≤ b)
    (hc : ∀ z ≥ 0, P.c z = m * z)
    (hr : ∀ j z, P.r j z = pwLinearHoldingCost a b z)
    (x₀ : Fin 1 → ℝ) (π_star : CausalPolicy 1) [∀ t, IsMarkovKernel (π_star t)] :
    let μ := P.demandLaw.map (fun w t ↦ w t 0)
    expectedFiniteCostENN P (costBalancingPolicy μ N 0 a b m).toMulti.toCausal x₀ N ≤
      2 * expectedFiniteCostENN P π_star x₀ N := by
  obtain ⟨hprob, B, hB_raw⟩ := (isBoundedDemandUpTo_iff N).mp (hdem.isBoundedDemandUpTo N)
  have hm_proj0 : Measurable (fun (w : ℕ → Fin 1 → ℝ≥0) (t : ℕ) ↦ w t 0) :=
    measurable_pi_iff.mpr fun t ↦ (measurable_pi_apply (0 : Fin 1)).comp (measurable_pi_apply t)
  have : IsProbabilityMeasure (P.demandLaw.map (fun w t ↦ w t 0)) :=
    (Measure.isProbabilityMeasure_map_iff hm_proj0.aemeasurable).mpr hprob
  have hB : ∀ j < N, ∀ᵐ w_s ∂(P.demandLaw.map (fun w t ↦ w t 0)), (w_s j : ℝ) ≤ B := fun j hj ↦
    (ae_map_iff hm_proj0.aemeasurable (measurableSet_le
      (NNReal.continuous_coe.measurable.comp (measurable_pi_apply j)) measurable_const)).mpr
      (hB_raw j hj 0)
  exact expectedFiniteCostENN_costBalancing_le_aux P hdem hN le_rfl ha hm hmb
    (fun z hz ↦ by simp [hc z hz]) hr one_le_two
    (fun k x Δ ↦ (costBalancingPolicy_stage_le k.isLt (K := 0) le_rfl ha hm hmb hB x Δ).1 rfl)
    x₀ π_star

/-- Single-location 3-approximation theorem (Levi--Shi 2013): under independent bounded demands,
fixed-plus-linear ordering cost `c(z) = K * 1_{z > 0} + m * z` (`0 ≤ K`, `0 ≤ m`), and
piecewise-linear holding/backorder cost `r(z) = a * max 0 z + b * max 0 (-z)` (`0 < a`, `m ≤ b`),
the randomized cost-balancing policy `costBalancingPolicy μ N K a b m` achieves finite-horizon
expected cost at most `3` times that of any causal Markov policy `π_star`. -/
theorem expectedFiniteCostENN_costBalancing_affine_le (P : InventoryProblem 1)
    (hdem : IsIndependentBoundedDemand P.demandLaw)
    {N : ℕ} (hN : 1 ≤ N) {K a b m : ℝ} (hK : 0 ≤ K) (ha : 0 < a) (hm : 0 ≤ m) (hmb : m ≤ b)
    (hc : ∀ z ≥ 0, P.c z = K * (if 0 < z then 1 else 0) + m * z)
    (hr : ∀ j z, P.r j z = pwLinearHoldingCost a b z)
    (x₀ : Fin 1 → ℝ) (π_star : CausalPolicy 1) [∀ t, IsMarkovKernel (π_star t)] :
    let μ := P.demandLaw.map (fun w t ↦ w t 0)
    expectedFiniteCostENN P (costBalancingPolicy μ N K a b m).toMulti.toCausal x₀ N ≤
      3 * expectedFiniteCostENN P π_star x₀ N := by
  obtain ⟨hprob, B, hB_raw⟩ := (isBoundedDemandUpTo_iff N).mp (hdem.isBoundedDemandUpTo N)
  have hm_proj0 : Measurable (fun (w : ℕ → Fin 1 → ℝ≥0) (t : ℕ) ↦ w t 0) :=
    measurable_pi_iff.mpr fun t ↦ (measurable_pi_apply (0 : Fin 1)).comp (measurable_pi_apply t)
  have : IsProbabilityMeasure (P.demandLaw.map (fun w t ↦ w t 0)) :=
    (Measure.isProbabilityMeasure_map_iff hm_proj0.aemeasurable).mpr hprob
  have hB : ∀ j < N, ∀ᵐ w_s ∂(P.demandLaw.map (fun w t ↦ w t 0)), (w_s j : ℝ) ≤ B := fun j hj ↦
    (ae_map_iff hm_proj0.aemeasurable (measurableSet_le
      (NNReal.continuous_coe.measurable.comp (measurable_pi_apply j)) measurable_const)).mpr
      (hB_raw j hj 0)
  exact expectedFiniteCostENN_costBalancing_le_aux P hdem hN hK ha hm hmb hc hr (by norm_num)
    (fun k x Δ ↦ (costBalancingPolicy_stage_le k.isLt hK ha hm hmb hB x Δ).2) x₀ π_star

end CompetitiveBounds

/-! ### 2. Tightness of factor 2 and positive affine witness -/

section TightnessAndWitness

private noncomputable def twoPointPathLaw : Measure (ℕ → Fin 1 → ℝ≥0) :=
  ((1 / 2 : ℝ≥0∞) • Measure.dirac (fun _ _ ↦ 0)) +
    ((1 / 2 : ℝ≥0∞) • Measure.dirac (fun t _ ↦ if t = 0 then 1 else 0))

private lemma isIndependentBoundedDemand_twoPointPathLaw :
    IsIndependentBoundedDemand twoPointPathLaw := by
  let w₀ : ℕ → Fin 1 → ℝ≥0 := fun _ _ ↦ 0
  let w₁ : ℕ → Fin 1 → ℝ≥0 := fun t _ ↦ if t = 0 then 1 else 0
  have hprob : IsProbabilityMeasure twoPointPathLaw := by
    refine ⟨?_⟩
    simp only [twoPointPathLaw, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, measure_univ, mul_one, ENNReal.add_halves]
  refine isIndependentBoundedDemand_iff.mpr ⟨hprob, ?_, fun k i ↦ ⟨1, ?_⟩⟩
  · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S s hs
    have hm_ev : ∀ p : ℕ × Fin 1, Measurable (fun w : ℕ → Fin 1 → ℝ≥0 ↦ w p.1 p.2) := fun p ↦
      (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
    have hm_inter : MeasurableSet (⋂ p ∈ S, (fun w : ℕ → Fin 1 → ℝ≥0 ↦ w p.1 p.2) ⁻¹' s p) :=
      MeasurableSet.biInter S.countable_toSet fun p hp ↦ (hs p hp).preimage (hm_ev p)
    have heval : ∀ t : Set (ℕ → Fin 1 → ℝ≥0), MeasurableSet t →
        twoPointPathLaw t = (1 / 2 : ℝ≥0∞) * t.indicator 1 w₀ +
          (1 / 2 : ℝ≥0∞) * t.indicator 1 w₁ := fun t ht ↦ by
      simp only [twoPointPathLaw, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Measure.dirac_apply' _ ht]
      rfl
    rw [heval _ hm_inter]
    have hfac : ∀ p ∈ S,
        twoPointPathLaw ((fun w : ℕ → Fin 1 → ℝ≥0 ↦ w p.1 p.2) ⁻¹' s p) =
          (1 / 2 : ℝ≥0∞) * (s p).indicator 1 (w₀ p.1 p.2) +
            (1 / 2 : ℝ≥0∞) * (s p).indicator 1 (w₁ p.1 p.2) := fun p hp ↦ by
      rw [heval _ ((hs p hp).preimage (hm_ev p))]; rfl
    rw [Finset.prod_congr rfl hfac]
    by_cases hall0 : ∀ p ∈ S, p ≠ (0, 0) → (0 : ℝ≥0) ∈ s p
    · have hother1 : ∀ p ∈ S, p ≠ (0, 0) →
          (1 / 2 : ℝ≥0∞) * (s p).indicator 1 (w₀ p.1 p.2) +
            (1 / 2 : ℝ≥0∞) * (s p).indicator 1 (w₁ p.1 p.2) = 1 := fun p hp hne ↦ by
        have hp0 : p.1 ≠ 0 := fun h0 ↦ hne (Prod.ext h0 (Subsingleton.elim p.2 0))
        have hw0 : w₀ p.1 p.2 = 0 := rfl
        have hw1 : w₁ p.1 p.2 = 0 := by simp [w₁, hp0]
        rw [hw0, hw1, Set.indicator_of_mem (hall0 p hp hne), Pi.one_apply, mul_one,
          ENNReal.add_halves]
      by_cases h00 : ((0 : ℕ), (0 : Fin 1)) ∈ S
      · rw [Finset.prod_eq_single (0, 0) (fun p hp hne ↦ hother1 p hp hne)
          (fun hnot ↦ absurd h00 hnot)]
        have hinter0 : (w₀ ∈ ⋂ p ∈ S, (fun w : ℕ → Fin 1 → ℝ≥0 ↦ w p.1 p.2) ⁻¹' s p) ↔
            (0 : ℝ≥0) ∈ s (0, 0) := by
          simp only [Set.mem_iInter, Set.mem_preimage]
          exact ⟨fun h ↦ h (0, 0) h00, fun h p hp ↦ by
            by_cases hpeq : p = (0, 0)
            · subst hpeq; exact h
            · exact hall0 p hp hpeq⟩
        have hinter1 : (w₁ ∈ ⋂ p ∈ S, (fun w : ℕ → Fin 1 → ℝ≥0 ↦ w p.1 p.2) ⁻¹' s p) ↔
            (1 : ℝ≥0) ∈ s (0, 0) := by
          simp only [Set.mem_iInter, Set.mem_preimage]
          exact ⟨fun h ↦ by simpa [w₁] using h (0, 0) h00, fun h p hp ↦ by
            by_cases hpeq : p = (0, 0)
            · subst hpeq; simpa [w₁] using h
            · have hp0 : p.1 ≠ 0 := fun h0 ↦ hpeq (Prod.ext h0 (Subsingleton.elim p.2 0))
              simpa [w₁, hp0] using hall0 p hp hpeq⟩
        congr 1
        · congr 1; by_cases h : (0 : ℝ≥0) ∈ s (0, 0) <;> simp [hinter0, h, w₀]
        · congr 1; by_cases h : (1 : ℝ≥0) ∈ s (0, 0) <;> simp [hinter1, h, w₁]
      · rw [Finset.prod_eq_one fun p hp ↦ hother1 p hp (fun hpeq ↦ h00 (hpeq ▸ hp))]
        have hm0 : w₀ ∈ ⋂ p ∈ S, (fun w : ℕ → Fin 1 → ℝ≥0 ↦ w p.1 p.2) ⁻¹' s p := by
          simp only [Set.mem_iInter, Set.mem_preimage]
          exact fun p hp ↦ hall0 p hp (fun hpeq ↦ h00 (hpeq ▸ hp))
        have hm1 : w₁ ∈ ⋂ p ∈ S, (fun w : ℕ → Fin 1 → ℝ≥0 ↦ w p.1 p.2) ⁻¹' s p := by
          simp only [Set.mem_iInter, Set.mem_preimage]
          intro p hp
          have hne : p ≠ (0, 0) := fun hpeq ↦ h00 (hpeq ▸ hp)
          have hp0 : p.1 ≠ 0 := fun h0 ↦ hne (Prod.ext h0 (Subsingleton.elim p.2 0))
          simpa [w₁, hp0] using hall0 p hp hne
        rw [Set.indicator_of_mem hm0, Set.indicator_of_mem hm1]
        simp only [Pi.one_apply, mul_one, ENNReal.add_halves]
    · push Not at hall0
      obtain ⟨p₀, hp₀S, hp₀ne, hp₀not⟩ := hall0
      have hp0 : p₀.1 ≠ 0 := fun h0 ↦ hp₀ne (Prod.ext h0 (Subsingleton.elim p₀.2 0))
      have hw0_not : w₀ ∉ ⋂ p ∈ S, (fun w : ℕ → Fin 1 → ℝ≥0 ↦ w p.1 p.2) ⁻¹' s p := fun hm ↦
        hp₀not (by simpa [w₀] using Set.mem_iInter₂.mp hm p₀ hp₀S)
      have hw1_not : w₁ ∉ ⋂ p ∈ S, (fun w : ℕ → Fin 1 → ℝ≥0 ↦ w p.1 p.2) ⁻¹' s p := fun hm ↦
        hp₀not (by simpa [w₁, hp0] using Set.mem_iInter₂.mp hm p₀ hp₀S)
      have hfac0 : (1 / 2 : ℝ≥0∞) * (s p₀).indicator 1 (w₀ p₀.1 p₀.2) +
          (1 / 2 : ℝ≥0∞) * (s p₀).indicator 1 (w₁ p₀.1 p₀.2) = 0 := by
        simp [w₀, w₁, hp0, hp₀not]
      rw [Set.indicator_of_notMem hw0_not, Set.indicator_of_notMem hw1_not, mul_zero, add_zero,
        Finset.prod_eq_zero hp₀S hfac0]
  · rw [Subsingleton.elim i 0, ae_iff]
    have hms : MeasurableSet {w : ℕ → Fin 1 → ℝ≥0 | ¬(w k 0 : ℝ) ≤ 1} :=
      (measurableSet_le (NNReal.continuous_coe.measurable.comp
        ((measurable_pi_apply (0 : Fin 1)).comp (measurable_pi_apply k))) measurable_const).compl
    simp only [twoPointPathLaw, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [Measure.dirac_apply' _ hms, Measure.dirac_apply' _ hms]
    by_cases hk0 : k = 0 <;> simp [hk0]

/-- Tightness of the competitive ratio `2` for linear `costBalancingPolicy` (`eq:levi_1`): for
every `ε > 0`, there exists a single-location horizon-`1` instance with independent bounded
demands, linear ordering cost `c(z) = m * z` (`0 < m`), and piecewise-linear holding/backorder
cost `r(z) = a * max 0 z + b * max 0 (-z)` (`0 < a`, `m ≤ b`), together with an optimal base-stock
policy of strictly positive finite cost, on which `costBalancingPolicy` incurs expected cost at
least `(2 - ε)` times optimal. -/
theorem exists_costBalancing_linear_ratio_ge {ε : ℝ} (hε : 0 < ε) :
    ∃ (P : InventoryProblem 1) (a b m : ℝ) (S_opt : ℕ → ℝ),
      IsIndependentBoundedDemand P.demandLaw ∧
      0 < a ∧ 0 < m ∧ m ≤ b ∧
      (∀ z ≥ 0, P.c z = m * z) ∧
      (∀ j z, P.r j z = pwLinearHoldingCost a b z) ∧
      0 < expectedFiniteCostENN P (baseStockPolicy S_opt).toMulti.toCausal 0 1 ∧
      expectedFiniteCostENN P (baseStockPolicy S_opt).toMulti.toCausal 0 1 < ⊤ ∧
      (∀ (π : CausalPolicy 1) [∀ t, IsMarkovKernel (π t)],
        expectedFiniteCostENN P (baseStockPolicy S_opt).toMulti.toCausal 0 1 ≤
          expectedFiniteCostENN P π 0 1) ∧
      ENNReal.ofReal (2 - ε) *
          expectedFiniteCostENN P (baseStockPolicy S_opt).toMulti.toCausal 0 1 ≤
        expectedFiniteCostENN P
          (costBalancingPolicy (P.demandLaw.map (fun w t ↦ w t 0)) 1 0 a b m).toMulti.toCausal
          0 1 := by
  let δ : ℝ := min (1 / 2) (ε / 4)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ_le_ε : 4 * δ ≤ ε := by linarith [min_le_right (1 / 2) (ε / 4)]
  let A : ℝ := 4 / δ
  have hA_ge8 : 8 ≤ A := by
    dsimp only [A]; rw [le_div_iff₀ hδ_pos]; linarith [min_le_left (1 / 2) (ε / 4)]
  have hA_pos : 0 < A := by linarith
  let a : ℝ := A
  let m : ℝ := 1
  let b : ℝ := 1 + 2 * A ^ 2
  have hm_pos : 0 < m := zero_lt_one
  have hmb : m ≤ b := by dsimp only [m, b]; nlinarith
  have hb_pos : 0 < b := lt_of_lt_of_le hm_pos hmb
  let P : InventoryProblem 1 :=
    { c := fun z ↦ m * z
      r := fun _ ↦ pwLinearHoldingCost a b
      demandLaw := twoPointPathLaw }
  have hdem : IsIndependentBoundedDemand P.demandLaw := isIndependentBoundedDemand_twoPointPathLaw
  have hr_reg : IsRegularHoldingCost (P.r 0) :=
    isRegularHoldingCost_pwLinearHoldingCost hA_pos hb_pos
  obtain ⟨S_opt, hopt_single⟩ :=
    exists_finite_optimal_baseStockPolicy P 0 hdem hr_reg hm_pos.le 0 1
  have hP_eq_loc : P.loc 0 = P := by
    refine InventoryProblem.ext (by simp) ?_ ?_
    · ext j z; rw [Subsingleton.elim j 0, InventoryProblem.loc_r]
    · simp only [InventoryProblem.loc_demandLaw]
      have hid : (fun (w : ℕ → Fin 1 → ℝ≥0) (k : ℕ) (_ : Fin 1) ↦ w k 0) = id := by
        ext w k j; rw [Subsingleton.elim j 0]; rfl
      rw [hid, Measure.map_id]
  have hopt_P : ∀ (π : CausalPolicy 1) [∀ t, IsMarkovKernel (π t)],
      expectedFiniteCostENN P (baseStockPolicy S_opt).toMulti.toCausal 0 1 ≤
        expectedFiniteCostENN P π 0 1 := fun π _ ↦ by
    have hP_locm : ({ P.loc 0 with c := fun z ↦ m * z } : InventoryProblem 1) = P := by
      rw [hP_eq_loc]
    have h0_eq : (fun _ : Fin 1 ↦ (0 : Fin 1 → ℝ) 0) = 0 := by ext; rfl
    have h1 := hopt_single π
    rwa [hP_locm, h0_eq] at h1
  let w₀ : ℕ → Fin 1 → ℝ≥0 := fun _ _ ↦ 0
  let w₁ : ℕ → Fin 1 → ℝ≥0 := fun t _ ↦ if t = 0 then 1 else 0
  have hdet_cost : ∀ (g : ℕ → (Fin 1 → ℝ) → (Fin 1 → ℝ≥0)) (hg : ∀ k, Measurable (g k)),
      expectedFiniteCostENN P (deterministicMarkovPolicy g hg).toCausal 0 1 =
        ENNReal.ofReal ((1 / 2) *
          ((g 0 0 0 : ℝ) + pwLinearHoldingCost a b (g 0 0 0 : ℝ) +
            (g 0 0 0 : ℝ) + pwLinearHoldingCost a b ((g 0 0 0 : ℝ) - 1))) := fun g hg ↦ by
    have hg' : ∀ k, Measurable (Function.uncurry fun x (_ : Fin k → Fin 1 → ℝ≥0) ↦ g k x) :=
      fun k ↦ (hg k).comp measurable_fst
    have hpol := deterministicMarkovPolicy_toCausal g hg hg'
    have hc_meas : Measurable P.c := (measurable_const (a := m)).mul measurable_id
    have hr_meas : ∀ j, Measurable (P.r j) := fun _ ↦ measurable_pwLinearHoldingCost a b
    have hm_f : Measurable (fun w ↦
        ∫⁻ u, finiteAvgCostENN P 0 1 u w
          ∂(rolloutKernel (deterministicMarkovPolicy g hg).toCausal 0 1 w)) :=
      ((measurable_finiteAvgCostENN P 0 1 hc_meas hr_meas).comp
        (measurable_snd.prodMk measurable_fst)).lintegral_kernel_prod_right'
    rw [expectedFiniteCostENN_def]
    change ∫⁻ w, _ ∂(((1 / 2 : ℝ≥0∞) • Measure.dirac w₀) +
      ((1 / 2 : ℝ≥0∞) • Measure.dirac w₁)) = _
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac' _ hm_f, lintegral_dirac' _ hm_f]
    simp only [smul_eq_mul]
    have hev_w : ∀ w : ℕ → Fin 1 → ℝ≥0,
        (∫⁻ u, finiteAvgCostENN P 0 1 u w
          ∂(rolloutKernel (deterministicMarkovPolicy g hg).toCausal 0 1 w)) =
          ENNReal.ofReal ((g 0 0 0 : ℝ) +
            pwLinearHoldingCost a b ((g 0 0 0 : ℝ) - (w 0 0 : ℝ))) := fun w ↦ by
      have hm_u : Measurable (fun u ↦ finiteAvgCostENN P 0 1 u w) :=
        (measurable_finiteAvgCostENN P 0 1 hc_meas hr_meas).comp
          (measurable_id.prodMk (measurable_const (a := w)))
      rw [rolloutKernel_congr hpol 0 1, rolloutKernel_deterministic _ hg' 0 1 w,
        lintegral_dirac' _ hm_u, finiteAvgCostENN_def]
      simp only [Nat.cast_one, div_one, one_mul, Fin.sum_univ_one, Fin.val_zero]
      rw [stageCostENN_eq_ofReal_invState]
      have hlast0 : deterministicTrajectory (fun k x _ ↦ g k x) 0 1 w
          (Fin.castLE (0 : Fin 1).isLt (Fin.last 0)) = g 0 0 := by
        change deterministicTrajectory (fun k x _ ↦ g k x) 0 1 w (Fin.last 0) = g 0 0
        rw [deterministicTrajectory_succ, Fin.snoc_last, invState_zero]
      have hlast0' : deterministicTrajectory (fun k x _ ↦ g k x) 0 1 w 0 = g 0 0 := hlast0
      simp [P, m, invState_succ, invState_zero, hlast0']
    rw [hev_w w₀, hev_w w₁]
    have hu_nn : 0 ≤ (g 0 0 0 : ℝ) := (g 0 0 0).coe_nonneg
    have hnn0 : 0 ≤ (g 0 0 0 : ℝ) + pwLinearHoldingCost a b (g 0 0 0 : ℝ) :=
      add_nonneg hu_nn (pwLinearHoldingCost_nonneg hA_pos.le hb_pos.le _)
    have hnn1 : 0 ≤ (g 0 0 0 : ℝ) + pwLinearHoldingCost a b ((g 0 0 0 : ℝ) - 1) :=
      add_nonneg hu_nn (pwLinearHoldingCost_nonneg hA_pos.le hb_pos.le _)
    have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    simp only [w₀, w₁, ↓reduceIte, NNReal.coe_zero, NNReal.coe_one, sub_zero, hhalf]
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  have hopt_le_1 : expectedFiniteCostENN P (baseStockPolicy S_opt).toMulti.toCausal 0 1 ≤
      ENNReal.ofReal ((A + 2) / 2) := by
    let g1 : ℕ → (Fin 1 → ℝ) → (Fin 1 → ℝ≥0) := fun _ _ _ ↦ 1
    refine (hopt_P (deterministicMarkovPolicy g1 (fun _ ↦ measurable_const)).toCausal).trans ?_
    rw [hdet_cost g1 (fun _ ↦ measurable_const)]
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp only [g1, a]
    rw [pwLinearHoldingCost_def, pwLinearHoldingCost_def]
    norm_num; linarith
  have hopt_lt_top : expectedFiniteCostENN P (baseStockPolicy S_opt).toMulti.toCausal 0 1 < ⊤ :=
    hopt_le_1.trans_lt ENNReal.ofReal_lt_top
  have hopt_pos : 0 < expectedFiniteCostENN P (baseStockPolicy S_opt).toMulti.toCausal 0 1 := by
    let g_opt : ℕ → (Fin 1 → ℝ) → (Fin 1 → ℝ≥0) := fun k x _ ↦ baseStockFeedback S_opt k (x 0)
    have hg_opt : ∀ k, Measurable (g_opt k) := fun k ↦
      measurable_pi_iff.mpr fun _ ↦
        (measurable_baseStockFeedback S_opt k).comp (measurable_pi_apply (0 : Fin 1))
    have hpol_eq : (baseStockPolicy S_opt).toMulti = deterministicMarkovPolicy g_opt hg_opt := by
      ext1 k; ext1 x
      rw [SingleMarkovPolicy.toMulti_apply, baseStockPolicy_apply, deterministicMarkovPolicy_apply]
      exact Measure.map_dirac' (measurable_pi_iff.mpr fun _ ↦ measurable_id) _
    have hcongr : expectedFiniteCostENN P (baseStockPolicy S_opt).toMulti.toCausal 0 1 =
        expectedFiniteCostENN P (deterministicMarkovPolicy g_opt hg_opt).toCausal 0 1 := by
      have h1 := congrArg MarkovPolicy.toCausal hpol_eq
      rw [expectedFiniteCostENN_def, expectedFiniteCostENN_def]
      refine lintegral_congr fun w ↦ ?_
      rw [rolloutKernel_congr h1 0 1]
    rw [hcongr, hdet_cost g_opt hg_opt]
    refine ENNReal.ofReal_pos.mpr ?_
    set u0 := (g_opt 0 0 0 : ℝ)
    have hu0_nn : 0 ≤ u0 := (g_opt 0 0 0).coe_nonneg
    have hpw0 : 0 ≤ pwLinearHoldingCost a b u0 :=
      pwLinearHoldingCost_nonneg hA_pos.le hb_pos.le u0
    have h1_ge : 1 ≤ u0 + pwLinearHoldingCost a b (u0 - 1) := by
      rw [pwLinearHoldingCost_def]
      rcases le_or_gt 1 u0 with hge1 | hlt1
      · linarith [mul_nonneg hA_pos.le (le_max_left 0 (u0 - 1)),
          mul_nonneg hb_pos.le (le_max_left 0 (-(u0 - 1)))]
      · have hmax : max 0 (-(u0 - 1)) = 1 - u0 := by
          rw [show -(u0 - 1) = 1 - u0 by ring]
          exact max_eq_right (by linarith)
        have hb1 : 1 ≤ b := by dsimp only [b]; nlinarith
        have hmul : 1 - u0 ≤ b * (1 - u0) := le_mul_of_one_le_left (by linarith) hb1
        rw [hmax]
        linarith [mul_nonneg hA_pos.le (le_max_left 0 (u0 - 1)), hmul]
    linarith
  set μ := P.demandLaw.map (fun w t ↦ w t 0)
  have hm_proj0 : Measurable (fun (w : ℕ → Fin 1 → ℝ≥0) (t : ℕ) ↦ w t 0) :=
    measurable_pi_iff.mpr fun t ↦ (measurable_pi_apply (0 : Fin 1)).comp (measurable_pi_apply t)
  have hμ_eq : μ = ((1 / 2 : ℝ≥0∞) • Measure.dirac (fun _ ↦ 0)) +
      ((1 / 2 : ℝ≥0∞) • Measure.dirac (fun t ↦ if t = 0 then 1 else 0)) := by
    refine Measure.ext fun s hs ↦ ?_
    simp only [μ, P, twoPointPathLaw, Measure.map_apply hm_proj0 hs, FunLike.coe_add,
      FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, Measure.dirac_apply' _ hs,
      Measure.dirac_apply' _ (hm_proj0 hs)]
    rfl
  let u_star_val : ℝ := A ^ 2 / ((A + 1) / 2 + A ^ 2)
  have hden_pos : 0 < (A + 1) / 2 + A ^ 2 := by positivity
  have hu_star_pos : 0 < u_star_val := div_pos (sq_pos_of_pos hA_pos) hden_pos
  have hu_star_lt1 : u_star_val < 1 := (div_lt_one hden_pos).mpr (by linarith)
  have hH_eval : ∀ u ≥ 0, expMarginalHolding μ 1 a m 0 0 u =
      (1 / 2) * ((A + 1) * u + (A + 1) * max 0 (u - 1)) := fun u hu ↦ by
    rw [expMarginalHolding_def, hμ_eq]
    have hmeas : Measurable (fun w_s : ℕ → ℝ≥0 ↦ marginalHoldingCost 1 a m 0 0 u w_s) :=
      (measurable_marginalHoldingCost_cb 1 a m 0).comp
        ((measurable_const (a := (0 : ℝ))).prodMk
          ((measurable_const (a := u)).prodMk
            ((measurable_const (a := (0 : ℝ))).prodMk measurable_id)))
    have hint_d0 : Integrable (fun w_s ↦ marginalHoldingCost 1 a m 0 0 u w_s)
        (((1 / 2 : ℝ≥0∞) • Measure.dirac (fun _ ↦ 0))) :=
      Integrable.smul_measure (integrable_dirac eNorm_lt_top) (by norm_num)
    have hint_d1 : Integrable (fun w_s ↦ marginalHoldingCost 1 a m 0 0 u w_s)
        (((1 / 2 : ℝ≥0∞) • Measure.dirac (fun t ↦ if t = 0 then 1 else 0))) :=
      Integrable.smul_measure (integrable_dirac eNorm_lt_top) (by norm_num)
    rw [integral_add_measure hint_d0 hint_d1, integral_smul_measure, integral_smul_measure,
      integral_dirac' _ _ hmeas.stronglyMeasurable, integral_dirac' _ _ hmeas.stronglyMeasurable]
    have hhalf_tr : (1 / 2 : ℝ≥0∞).toReal = 1 / 2 := by norm_num
    have hIco0 : Finset.Ico 0 1 = {0} := rfl
    have hIcc0 : Finset.Icc 0 0 = {0} := rfl
    simp only [smul_eq_mul, hhalf_tr, marginalHoldingCost_def, hIco0, Finset.sum_singleton,
      adjHoldingWeight_def, zero_add, ↓reduceIte, cumDemRange_def, hIcc0, sub_zero,
      NNReal.coe_zero, NNReal.coe_one, max_eq_right (le_refl (0 : ℝ)), max_eq_right zero_le_one,
      max_eq_right hu, a, m]
    ring
  have hB_eval : ∀ u ≥ 0, expOneStepBacklog μ 1 b m 0 0 u = A ^ 2 * max 0 (1 - u) := fun u hu ↦ by
    rw [expOneStepBacklog_def, hμ_eq]
    have hmeas : Measurable (fun w_s : ℕ → ℝ≥0 ↦ oneStepBacklogCost 1 b m 0 0 u w_s) :=
      (measurable_oneStepBacklogCost_cb 1 b m 0).comp
        ((measurable_const (a := (0 : ℝ))).prodMk
          ((measurable_const (a := u)).prodMk
            ((measurable_const (a := (0 : ℝ))).prodMk measurable_id)))
    have hint_d0 : Integrable (fun w_s ↦ oneStepBacklogCost 1 b m 0 0 u w_s)
        (((1 / 2 : ℝ≥0∞) • Measure.dirac (fun _ ↦ 0))) :=
      Integrable.smul_measure (integrable_dirac eNorm_lt_top) (by norm_num)
    have hint_d1 : Integrable (fun w_s ↦ oneStepBacklogCost 1 b m 0 0 u w_s)
        (((1 / 2 : ℝ≥0∞) • Measure.dirac (fun t ↦ if t = 0 then 1 else 0))) :=
      Integrable.smul_measure (integrable_dirac eNorm_lt_top) (by norm_num)
    rw [integral_add_measure hint_d0 hint_d1, integral_smul_measure, integral_smul_measure,
      integral_dirac' _ _ hmeas.stronglyMeasurable, integral_dirac' _ _ hmeas.stronglyMeasurable]
    have hhalf_tr : (1 / 2 : ℝ≥0∞).toReal = 1 / 2 := by norm_num
    simp only [smul_eq_mul, hhalf_tr, oneStepBacklogCost_def, adjBacklogWeight_def, zero_add,
      ↓reduceIte, NNReal.coe_zero, NNReal.coe_one, b, m, max_eq_left (by linarith : 0 - u ≤ 0)]
    ring
  have hbal_eq : balancingOrder μ 1 a b m 0 0 = u_star_val := by
    rw [balancingOrder_def]
    have hmem : u_star_val ∈ {u : ℝ | 0 ≤ u ∧
        expOneStepBacklog μ 1 b m 0 0 u ≤ expMarginalHolding μ 1 a m 0 0 u} := by
      refine ⟨hu_star_pos.le, ?_⟩
      rw [hB_eval u_star_val hu_star_pos.le, hH_eval u_star_val hu_star_pos.le,
        max_eq_right (by linarith : 0 ≤ 1 - u_star_val),
        max_eq_left (by linarith : u_star_val - 1 ≤ 0)]
      dsimp only [u_star_val]
      field_simp [hden_pos.ne']
      exact le_of_eq (by ring)
    refine le_antisymm (csInf_le ⟨0, fun _ h ↦ h.1⟩ hmem)
      (le_csInf ⟨u_star_val, hmem⟩ fun u hu ↦ ?_)
    by_contra hlt; push Not at hlt
    have hu_lt1 : u < 1 := hlt.trans hu_star_lt1
    have hineq := hu.2
    rw [hB_eval u hu.1, hH_eval u hu.1,
      max_eq_right (by linarith : 0 ≤ 1 - u), max_eq_left (by linarith : u - 1 ≤ 0)] at hineq
    have h1 : ((A + 1) / 2 + A ^ 2) * u < A ^ 2 := by
      dsimp only [u_star_val] at hlt
      have hmul := (lt_div_iff₀ hden_pos).mp hlt
      linarith
    linarith
  have hcb_cost : expectedFiniteCostENN P
      (costBalancingPolicy μ 1 0 a b m).toMulti.toCausal 0 1 =
      ENNReal.ofReal (1 / 2 + (A + 1) * A ^ 2 / ((A + 1) / 2 + A ^ 2)) := by
    have hprob_P : IsProbabilityMeasure P.demandLaw := (isIndependentBoundedDemand_iff.mp hdem).1
    have : IsProbabilityMeasure μ :=
      (Measure.isProbabilityMeasure_map_iff hm_proj0.aemeasurable).mpr hprob_P
    have hB_μ : ∀ j < 1, ∀ᵐ w_s ∂μ, (w_s j : ℝ) ≤ 1 := fun j _ ↦ by
      have hms : MeasurableSet {w_s : ℕ → ℝ≥0 | (w_s j : ℝ) ≤ 1} :=
        measurableSet_le (NNReal.continuous_coe.measurable.comp (measurable_pi_apply j))
          measurable_const
      refine (ae_map_iff hm_proj0.aemeasurable hms).mpr ?_
      rw [ae_iff]
      have hm_evj : Measurable (fun w : ℕ → Fin 1 → ℝ≥0 ↦ (w j 0 : ℝ)) :=
        NNReal.continuous_coe.measurable.comp
          ((measurable_pi_apply (0 : Fin 1)).comp (measurable_pi_apply j))
      have hms' : MeasurableSet {w : ℕ → Fin 1 → ℝ≥0 | ¬(w j 0 : ℝ) ≤ 1} :=
        (measurableSet_le hm_evj measurable_const).compl
      simp only [P, twoPointPathLaw, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      rw [Measure.dirac_apply' _ hms', Measure.dirac_apply' _ hms']
      by_cases hj0 : j = 0 <;> simp [hj0]
    let g_cb : ℕ → (Fin 1 → ℝ) → (Fin 1 → ℝ≥0) := fun k x _ ↦
      if k = 0 then Real.toNNReal (balancingOrder μ 1 a b m 0 (x 0)) else 0
    have hg_cb : ∀ k, Measurable (g_cb k) := fun k ↦ by
      by_cases hk0 : k = 0
      · subst hk0
        refine measurable_pi_iff.mpr fun _ ↦ ?_
        simp only [g_cb, ↓reduceIte]
        have hanti : Antitone (fun x : ℝ ↦ balancingOrder μ 1 a b m 0 x) := by
          intro x₁ x₂ hx
          dsimp only
          rw [balancingOrder_def, balancingOrder_def]
          refine csInf_le_csInf ⟨0, fun _ h ↦ h.1⟩ ?_ fun u hu ↦ ⟨hu.1, ?_⟩
          · refine ⟨max 0 (1 - x₁), le_max_left 0 _, ?_⟩
            have h0 : expOneStepBacklog μ 1 b m 0 x₁ (max 0 (1 - x₁)) = 0 := by
              rw [expOneStepBacklog_def]; refine integral_eq_zero_of_ae ?_
              filter_upwards [hB_μ 0 zero_lt_one] with w_s hw_s
              change oneStepBacklogCost 1 b m 0 x₁ (max 0 (1 - x₁)) w_s = 0
              rw [oneStepBacklogCost_def, max_eq_left (by linarith [le_max_right 0 (1 - x₁)]),
                mul_zero]
            rw [h0]; exact expMarginalHolding_nonneg μ hA_pos.le hm_pos.le 0 x₁ _
          · have hB0 := hB_μ 0 zero_lt_one
            have hint_b2 := integrable_oneStepBacklogCost_cb (N := 1) hm_pos.le hmb 0 x₂ u hB0
            have hint_b1 := integrable_oneStepBacklogCost_cb (N := 1) hm_pos.le hmb 0 x₁ u hB0
            have h1 : expOneStepBacklog μ 1 b m 0 x₂ u ≤ expOneStepBacklog μ 1 b m 0 x₁ u := by
              rw [expOneStepBacklog_def, expOneStepBacklog_def]
              refine integral_mono hint_b2 hint_b1 fun w_s ↦ ?_
              rw [oneStepBacklogCost_def, oneStepBacklogCost_def]
              exact mul_le_mul_of_nonneg_left (max_le_max le_rfl (by linarith))
                (adjBacklogWeight_nonneg hm_pos.le hmb 0)
            have h2 : expMarginalHolding μ 1 a m 0 x₁ u ≤ expMarginalHolding μ 1 a m 0 x₂ u := by
              rw [expMarginalHolding_def, expMarginalHolding_def]
              refine integral_mono (integrable_marginalHoldingCost_cb hA_pos.le hm_pos.le 0 x₁ u)
                (integrable_marginalHoldingCost_cb hA_pos.le hm_pos.le 0 x₂ u) fun w_s ↦ ?_
              rw [marginalHoldingCost_def, marginalHoldingCost_def]
              exact Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left
                (max_le_max le_rfl (sub_le_sub_left (max_le_max le_rfl (by linarith)) u))
                (adjHoldingWeight_nonneg hA_pos.le hm_pos.le n)
            exact h1.trans (hu.2.trans h2)
        exact continuous_real_toNNReal.measurable.comp
          (hanti.measurable.comp (measurable_pi_apply (0 : Fin 1)))
      · refine measurable_pi_iff.mpr fun _ ↦ ?_
        simp only [g_cb, hk0, ↓reduceIte]; exact measurable_const
    have hroll_eq : ∀ w : ℕ → Fin 1 → ℝ≥0,
        rolloutKernel (costBalancingPolicy μ 1 0 a b m).toMulti.toCausal 0 1 w =
          rolloutKernel (deterministicMarkovPolicy g_cb hg_cb).toCausal 0 1 w := fun w ↦ by
      refine Measure.ext fun s hs ↦ ?_
      let ind : (Fin 1 → Fin 1 → ℝ≥0) → ℝ≥0∞ := s.indicator 1
      have hind : Measurable ind := measurable_one.indicator hs
      rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs]
      change ∫⁻ v, ind v ∂(rolloutKernel _ 0 1 w) = ∫⁻ v, ind v ∂(rolloutKernel _ 0 1 w)
      rw [lintegral_rolloutKernel_succ _ 0 0 w hind, lintegral_rolloutKernel_succ _ 0 0 w hind,
        rolloutKernel_zero, rolloutKernel_zero]
      refine lintegral_congr fun u ↦ ?_
      have ha_pos : 0 < a := hA_pos
      have hθ0 := (costBalancing_params_spec zero_lt_one le_rfl ha_pos hm_pos.le hmb hB_μ 0).2.2.1
      rw [invState_zero, MarkovPolicy.toCausal_apply, SingleMarkovPolicy.toMulti_apply,
        MarkovPolicy.toCausal_apply, deterministicMarkovPolicy_apply]
      simp only [Pi.zero_apply]
      have hm_c1 : Measurable (fun (y : ℝ≥0) (_ : Fin 1) ↦ y) :=
        measurable_pi_iff.mpr fun _ ↦ (measurable_id : Measurable fun y : ℝ≥0 ↦ y)
      rw [costBalancingPolicy_apply zero_lt_one le_rfl ha_pos hm_pos.le hmb hB_μ 0,
        ite_eq_left_iff.mpr (fun hnot ↦ (hnot hθ0).elim), Measure.map_dirac' hm_c1 _]
      rfl
    have hcost_congr : expectedFiniteCostENN P
        (costBalancingPolicy μ 1 0 a b m).toMulti.toCausal 0 1 =
        expectedFiniteCostENN P (deterministicMarkovPolicy g_cb hg_cb).toCausal 0 1 := by
      rw [expectedFiniteCostENN_def, expectedFiniteCostENN_def]
      exact lintegral_congr fun w ↦ by rw [hroll_eq w]
    rw [hcost_congr, hdet_cost g_cb hg_cb]
    congr 1
    have hg0 : (g_cb 0 0 0 : ℝ) = u_star_val := by
      simp only [g_cb, ↓reduceIte, show (0 : Fin 1 → ℝ) 0 = 0 from rfl, hbal_eq]
      exact Real.coe_toNNReal u_star_val hu_star_pos.le
    rw [hg0, pwLinearHoldingCost_def, pwLinearHoldingCost_def,
      max_eq_right hu_star_pos.le, max_eq_left (by linarith : -u_star_val ≤ 0),
      max_eq_left (by linarith : u_star_val - 1 ≤ 0),
      max_eq_right (by linarith : 0 ≤ -(u_star_val - 1))]
    dsimp only [a, b, u_star_val]
    field_simp [hden_pos.ne']
    ring
  refine ⟨P, a, b, m, S_opt, hdem, hA_pos, hm_pos, hmb, (fun _ _ ↦ rfl), (fun _ _ ↦ rfl),
    hopt_pos, hopt_lt_top, hopt_P, ?_⟩
  rw [hcb_cost]
  refine (mul_le_mul_of_nonneg_left hopt_le_1 zero_le).trans ?_
  rcases le_or_gt (2 - ε) 0 with hnonpos | hpos_2ε
  · rw [ENNReal.ofReal_of_nonpos hnonpos, zero_mul]; exact zero_le
  · rw [← ENNReal.ofReal_mul hpos_2ε.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (2 - ε) * ((A + 2) / 2) ≤ (2 - 4 * δ) * ((A + 2) / 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : (2 - 4 * δ) * ((A + 2) / 2) = A - 6 - 4 * δ := by
      have hδA : δ * A = 4 := by dsimp only [A]; exact mul_div_cancel₀ 4 hδ_pos.ne'
      linarith
    have h3 : A - 6 - 4 * δ ≤ (A + 1) * A ^ 2 / ((A + 1) / 2 + A ^ 2) := by
      rw [le_div_iff₀ hden_pos]
      nlinarith [hδ_pos, hA_ge8]
    linarith

/-- Concrete non-vacuity witness for the single-location 3-approximation under positive setup cost:
on fair Bernoulli path demand with `K = 1`, `m = 2`, `a = 1`, `b = 3` (`m ≤ b`),
`costBalancingPolicy` incurs finite expected cost at most `3` times any causal Markov policy. -/
theorem bernoulli_costBalancing_affine_witness (N : ℕ) (hN : 1 ≤ N) :
    let P : InventoryProblem 1 :=
      { c := fun z ↦ (1 : ℝ) * (if 0 < z then 1 else 0) + 2 * z
        r := fun _ ↦ pwLinearHoldingCost 1 3
        demandLaw := ((1 / 2 : ℝ≥0∞) • Measure.dirac (fun _ _ ↦ 0)) +
          ((1 / 2 : ℝ≥0∞) • Measure.dirac (fun t _ ↦ if t = 0 then 1 else 0)) }
    let μ := P.demandLaw.map (fun w t ↦ w t 0)
    expectedFiniteCostENN P (costBalancingPolicy μ N 1 1 3 2).toMulti.toCausal 0 N < ⊤ ∧
      ∀ (π_star : CausalPolicy 1) [∀ t, IsMarkovKernel (π_star t)],
        expectedFiniteCostENN P (costBalancingPolicy μ N 1 1 3 2).toMulti.toCausal 0 N ≤
          3 * expectedFiniteCostENN P π_star 0 N := by
  intro P μ
  have hdem : IsIndependentBoundedDemand P.demandLaw := isIndependentBoundedDemand_twoPointPathLaw
  have h3 : ∀ (π_star : CausalPolicy 1) [∀ t, IsMarkovKernel (π_star t)],
      expectedFiniteCostENN P (costBalancingPolicy μ N 1 1 3 2).toMulti.toCausal 0 N ≤
        3 * expectedFiniteCostENN P π_star 0 N := fun π_star _ ↦
    expectedFiniteCostENN_costBalancing_affine_le P hdem hN zero_le_one zero_lt_one zero_le_two
      (by norm_num) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) 0 π_star
  refine ⟨?_, h3⟩
  have hc_reg : IsRegularOrderingCost P.c :=
    isRegularOrderingCost_fixedPlusLinear zero_le_one zero_le_two
  have hr_reg : ∀ j, IsRegularHoldingCost (P.r j) := fun _ ↦
    isRegularHoldingCost_pwLinearHoldingCost zero_lt_one (by norm_num)
  have h0_lt := expectedFiniteCostENN_zeroPolicy_lt_top P hc_reg hr_reg 0 N
    (hdem.isBoundedDemandUpTo N)
  let π0 := (deterministicMarkovPolicy
    (fun _ (_ : Fin 1 → ℝ) (_ : Fin 1) ↦ (0 : ℝ≥0)) (fun _ ↦ measurable_const)).toCausal
  exact (h3 π0).trans_lt (ENNReal.mul_lt_top (by norm_num) h0_lt)

end TightnessAndWitness

end Optimization.InventoryControl
