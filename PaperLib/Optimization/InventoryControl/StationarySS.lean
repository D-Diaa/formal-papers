module

public import PaperLib.Optimization.InventoryControl.LinearOptimality
public import PaperLib.Optimization.InventoryControl.VanishingDiscount

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Order.Filter.ENNReal

/-!
# Stochastic Inventory Control: Infinite-Horizon Stationary $(s, S)$ Optimality

Infinite-horizon average-cost stationary $(s, S)$ optimality and coordinate lower bounds under
fixed-plus-linear ordering costs `K * 1_{z > 0} + m * z` (`0 ≤ K`, `0 ≤ m`) and i.i.d. bounded
demands.

## Main declarations

- `Optimization.InventoryControl.exists_infinite_optimal_stationarySSPolicy`: stationary `(s, S)`
  optimality on `P.loc i` and coordinate lower bound on any `M`-location problem `Q`.
- `Optimization.InventoryControl.twoLocationBernoulli_sS_optimal_witness`: finite-cost stationary
  $(s, S)$ optimality and coordinate lower-bound witness on `twoLocationBernoulliProblem`.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace Optimization.InventoryControl

section InfiniteHorizonSS

private lemma measurable_pair_snoc_ss {N : ℕ} {α : Type*} [MeasurableSpace α] :
    Measurable (fun p : (Fin N → α) × α ↦ @Fin.snoc N (fun _ ↦ α) p.1 p.2) :=
  measurable_pi_iff.mpr fun j ↦ Fin.lastCases
    (by simp only [Fin.snoc_last]; exact measurable_snd)
    (fun i ↦ by simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply i).comp measurable_fst) j

private lemma measurable_deterministicTrajectory_ss {M : ℕ}
    (f : (k : ℕ) → (Fin M → ℝ) → (Fin k → Fin M → ℝ≥0) → (Fin M → ℝ≥0))
    (hf : ∀ k, Measurable (Function.uncurry (f k))) (x₀ : Fin M → ℝ) :
    ∀ n : ℕ, Measurable (deterministicTrajectory f x₀ n)
  | 0 => by rw [funext (deterministicTrajectory_zero f x₀)]; exact measurable_const
  | n + 1 => by
    have ih := measurable_deterministicTrajectory_ss f hf x₀ n
    rw [funext (deterministicTrajectory_succ f x₀ n)]
    exact measurable_pair_snoc_ss.comp (ih.prodMk ((hf n).comp
      ((measurable_invState.comp (measurable_const.prodMk (ih.prodMk measurable_id))).prodMk ih)))

private lemma expectedInfiniteCostENN_congr_pol {M : ℕ} (P : InventoryProblem M)
    {π₁ π₂ : CausalPolicy M} [h₁ : ∀ t, IsMarkovKernel (π₁ t)] [h₂ : ∀ t, IsMarkovKernel (π₂ t)]
    (h : π₁ = π₂) (x₀ : Fin M → ℝ) :
    expectedInfiniteCostENN P π₁ x₀ = expectedInfiniteCostENN P π₂ x₀ := by
  subst h; cases Subsingleton.elim h₁ h₂; rfl

private lemma marginal_demand_ae_bdd {M : ℕ} (μ : Measure (ℕ → Fin M → ℝ≥0))
    (i : Fin M) {B : ℝ} (hB : ∀ᵐ w ∂μ, (w 0 i : ℝ) ≤ B) :
    (∃ B' : ℝ, ∀ᵐ v : ℝ≥0 ∂(μ.map (fun w ↦ w 0 i)), (v : ℝ) ≤ B') ∧
    (∃ M₀ : ℝ≥0, ∀ᵐ v : ℝ≥0 ∂(μ.map (fun w ↦ w 0 i)), v ≤ M₀) := by
  have hm0 : Measurable (fun w : ℕ → Fin M → ℝ≥0 ↦ w 0 i) :=
    (measurable_pi_apply i).comp (measurable_pi_apply 0)
  refine ⟨⟨B, ?_⟩, ⟨Real.toNNReal (max 0 B), ?_⟩⟩
  · have hms : MeasurableSet {v : ℝ≥0 | (v : ℝ) ≤ B} :=
      measurableSet_le NNReal.continuous_coe.measurable measurable_const
    change ∀ᵐ v : ℝ≥0 ∂(μ.map (fun w ↦ w 0 i)), (fun x : ℝ≥0 ↦ (x : ℝ) ≤ B) v
    exact (ae_map_iff hm0.aemeasurable hms).mpr hB
  · have hms : MeasurableSet {v : ℝ≥0 | v ≤ Real.toNNReal (max 0 B)} :=
      measurableSet_le measurable_id measurable_const
    refine (ae_map_iff hm0.aemeasurable hms).mpr ?_
    filter_upwards [hB] with w hw
    exact (Real.le_toNNReal_iff_coe_le (by positivity)).mpr (hw.trans (le_max_right 0 B))

private lemma disc_bellman_coord_le {M : ℕ} (Q : InventoryProblem M) (i : Fin M)
    (hdem : IsIIDBoundedDemand Q.demandLaw) (hr_i : IsRegularHoldingCost (Q.r i))
    {K β : ℝ} (hK : 0 ≤ K) (hβ : β ∈ Set.Ico 0 1)
    (x₀ : Fin M → ℝ) (π : CausalPolicy M) [∀ t, IsMarkovKernel (π t)] (M_hor : ℕ) :
    let ν := Q.demandLaw.map (fun w ↦ w 0 i)
    let L := expectedHoldingCost (Q.r i) ν
    ENNReal.ofReal (bellmanVal K 0 β (fun _ ↦ L) (fun _ ↦ ν) M_hor 0 (x₀ i)) ≤
      ∑ k ∈ Finset.range M_hor, ENNReal.ofReal (β ^ k) *
        ∫⁻ w, ∫⁻ u,
          ENNReal.ofReal (K * (if 0 < (u (Fin.last k) i : ℝ) then 1 else 0) +
            Q.r i (invState x₀ (k + 1) u w i))
          ∂(rolloutKernel π x₀ (k + 1) w) ∂Q.demandLaw := by
  intro ν L
  obtain ⟨hprob, _, hident, B_iid, hB_iid⟩ := isIIDBoundedDemand_iff.mp hdem
  have hm0 : Measurable (fun w : ℕ → Fin M → ℝ≥0 ↦ w 0 i) :=
    (measurable_pi_apply i).comp (measurable_pi_apply 0)
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hm0.aemeasurable).mpr hprob
  obtain ⟨hν_bdd_R, hν_bdd⟩ := marginal_demand_ae_bdd Q.demandLaw i (hB_iid 0 i)
  obtain ⟨_, hV_C, hV_nn, h_opt⟩ := bellmanVal_finite_horizon_sS_optimality
    (K := K) (m := 0) (β := β) (L := fun _ ↦ L) (ν := fun _ ↦ ν) (N := M_hor)
    hK le_rfl ⟨hβ.1, hβ.2.le⟩
    (fun _ _ ↦ expectedHoldingCost_nonneg hr_i)
    (fun _ _ ↦ expectedHoldingCost_convexOn hr_i hν_bdd_R)
    (fun _ _ ↦ by simpa only [zero_mul, zero_add] using
      expectedHoldingCost_tendsto_cocompact hr_i hν_bdd_R)
    (fun _ _ ↦ hν_prob) (fun _ _ ↦ hν_bdd)
  have hind : ∀ n ≤ M_hor,
      ENNReal.ofReal (bellmanVal K 0 β (fun _ ↦ L) (fun _ ↦ ν) M_hor 0 (x₀ i)) ≤
        (∑ k ∈ Finset.range n, ENNReal.ofReal (β ^ k) *
          ∫⁻ w, ∫⁻ u,
            ENNReal.ofReal (K * (if 0 < (u (Fin.last k) i : ℝ) then 1 else 0) +
              Q.r i (invState x₀ (k + 1) u w i))
            ∂(rolloutKernel π x₀ (k + 1) w) ∂Q.demandLaw) +
        ENNReal.ofReal (β ^ n) * ∫⁻ w, ∫⁻ u,
          ENNReal.ofReal (bellmanVal K 0 β (fun _ ↦ L) (fun _ ↦ ν) M_hor n (invState x₀ n u w i))
          ∂(rolloutKernel π x₀ n w) ∂Q.demandLaw := by
    intro n hn
    induction n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, ENNReal.ofReal_one,
        one_mul]
      have h0 : ∀ (w : ℕ → Fin M → ℝ≥0) (u : Fin 0 → Fin M → ℝ≥0),
          invState x₀ 0 u w i = x₀ i := fun _ _ ↦ by rw [invState_zero]
      simp_rw [h0, lintegral_const, measure_univ, mul_one, lintegral_const, measure_univ, mul_one]
      exact le_rfl
    | succ n ih =>
      have hn_lt : n < M_hor := hn
      refine (ih hn_lt.le).trans ?_
      rw [Finset.sum_range_succ, add_assoc]
      refine add_le_add le_rfl ?_
      rw [pow_succ, ENNReal.ofReal_mul (pow_nonneg hβ.1 n), mul_assoc, ← mul_add]
      refine mul_le_mul_right ?_ _
      have hm_init : Measurable (@Fin.init n (fun _ ↦ (Fin M → ℝ≥0))) :=
        measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.castSucc
      have hpull_V : ∀ w : ℕ → Fin M → ℝ≥0,
          ∫⁻ u, ENNReal.ofReal
              (bellmanVal K 0 β (fun _ ↦ L) (fun _ ↦ ν) M_hor n (invState x₀ n u w i))
              ∂(rolloutKernel π x₀ n w) =
            ∫⁻ v, ENNReal.ofReal
              (bellmanVal K 0 β (fun _ ↦ L) (fun _ ↦ ν) M_hor n (invState x₀ n (Fin.init v) w i))
              ∂(rolloutKernel π x₀ (n + 1) w) := fun w ↦ by
        have hm_u : Measurable (fun u : Fin n → Fin M → ℝ≥0 ↦
            ENNReal.ofReal
              (bellmanVal K 0 β (fun _ ↦ L) (fun _ ↦ ν) M_hor n (invState x₀ n u w i))) :=
          ENNReal.measurable_ofReal.comp ((hV_C n hn_lt.le).measurable.comp
            ((measurable_pi_apply i).comp
              ((measurable_invState_pair w).comp (measurable_const.prodMk measurable_id))))
        rw [← rolloutKernel_restrict_apply_eq π x₀ n w, MeasureTheory.lintegral_map hm_u hm_init]
      rw [lintegral_congr hpull_V]
      let V_next : ℝ → ℝ := fun z ↦
        β * bellmanVal K 0 β (fun _ ↦ L) (fun _ ↦ ν) M_hor (n + 1) z
      have hVn_cont : Continuous V_next := continuous_const.mul (hV_C (n + 1) hn)
      have hVn_nn : ∀ z, 0 ≤ V_next z := fun z ↦ mul_nonneg hβ.1 (hV_nn (n + 1) hn z)
      have hm_Vnext : Measurable (fun p : (ℕ → Fin M → ℝ≥0) × (Fin (n + 1) → Fin M → ℝ≥0) ↦
          ENNReal.ofReal (bellmanVal K 0 β (fun _ ↦ L) (fun _ ↦ ν) M_hor (n + 1)
            (invState x₀ (n + 1) p.2 p.1 i))) :=
        ENNReal.measurable_ofReal.comp ((hV_C (n + 1) hn).measurable.comp
          ((measurable_pi_apply i).comp (measurable_invState_traj x₀)))
      have hm_stg : Measurable (fun p : (ℕ → Fin M → ℝ≥0) × (Fin (n + 1) → Fin M → ℝ≥0) ↦
          ENNReal.ofReal (K * (if 0 < (p.2 (Fin.last n) i : ℝ) then 1 else 0) +
            Q.r i (invState x₀ (n + 1) p.2 p.1 i))) := by
        have hm_a : Measurable (fun p : (ℕ → Fin M → ℝ≥0) × (Fin (n + 1) → Fin M → ℝ≥0) ↦
            (p.2 (Fin.last n) i : ℝ)) :=
          NNReal.continuous_coe.measurable.comp
            ((measurable_pi_apply i).comp ((measurable_pi_apply (Fin.last n)).comp measurable_snd))
        exact ENNReal.measurable_ofReal.comp ((measurable_const.mul (measurable_const.ite
          (measurableSet_lt measurable_const hm_a) measurable_const)).add
          (hr_i.measurable.comp ((measurable_pi_apply i).comp (measurable_invState_traj x₀))))
      rw [← lintegral_const_mul _ hm_Vnext.lintegral_kernel_prod_right',
        ← lintegral_add_left hm_stg.lintegral_kernel_prod_right']
      have hcomb : ∀ w : ℕ → Fin M → ℝ≥0,
          (∫⁻ u, ENNReal.ofReal (K * (if 0 < (u (Fin.last n) i : ℝ) then 1 else 0) +
              Q.r i (invState x₀ (n + 1) u w i)) ∂(rolloutKernel π x₀ (n + 1) w)) +
            ENNReal.ofReal β * (∫⁻ u, ENNReal.ofReal (bellmanVal K 0 β (fun _ ↦ L) (fun _ ↦ ν)
              M_hor (n + 1) (invState x₀ (n + 1) u w i)) ∂(rolloutKernel π x₀ (n + 1) w)) =
          ∫⁻ u, (ENNReal.ofReal (K * (if 0 < (u (Fin.last n) i : ℝ) then 1 else 0) +
              0 * (u (Fin.last n) i : ℝ) + Q.r i (invState x₀ (n + 1) u w i)) +
            ENNReal.ofReal (V_next (invState x₀ (n + 1) u w i)))
              ∂(rolloutKernel π x₀ (n + 1) w) := fun w ↦ by
        have hm_Vn_w : Measurable (fun u : Fin (n + 1) → Fin M → ℝ≥0 ↦
            ENNReal.ofReal (bellmanVal K 0 β (fun _ ↦ L) (fun _ ↦ ν) M_hor (n + 1)
              (invState x₀ (n + 1) u w i))) :=
          hm_Vnext.comp (measurable_const.prodMk measurable_id)
        have hm_stg_w : Measurable (fun u : Fin (n + 1) → Fin M → ℝ≥0 ↦
            ENNReal.ofReal (K * (if 0 < (u (Fin.last n) i : ℝ) then 1 else 0) +
              Q.r i (invState x₀ (n + 1) u w i))) :=
          hm_stg.comp (measurable_const.prodMk measurable_id)
        rw [← lintegral_const_mul _ hm_Vn_w, ← lintegral_add_left hm_stg_w]
        refine lintegral_congr fun u ↦ ?_
        dsimp only [V_next]
        rw [ENNReal.ofReal_mul hβ.1, zero_mul, add_zero]
      simp_rw [hcomb]
      rw [lintegral_coord_step_eq Q i hdem.isIndependentBoundedDemand hr_i π x₀ hn_lt
        (V := V_next) hVn_cont hVn_nn hK le_rfl]
      rw [hident n i]
      refine lintegral_mono fun w ↦ lintegral_mono fun v ↦ ENNReal.ofReal_le_ofReal ?_
      set x := invState x₀ n (Fin.init v) w i
      set a := (v (Fin.last n) i : ℝ)
      obtain ⟨s_n, S_n, _, hopt_n⟩ := h_opt n hn_lt
      have hstep := (hopt_n x).2.2 (x + a) (by linarith [NNReal.coe_nonneg (v (Fin.last n) i)])
      have hif : (if x < x + a then K else 0) = K * (if 0 < a then 1 else 0) := by
        by_cases ha0 : 0 < a
        · rw [ite_eq_left_iff.mpr (fun h ↦ (h (by linarith)).elim),
            ite_eq_left_iff.mpr (fun h ↦ (h ha0).elim), mul_one]
        · rw [ite_eq_right_iff.mpr (fun h ↦ (ha0 (by linarith)).elim),
            ite_eq_right_iff.mpr (fun h ↦ (ha0 h).elim), mul_zero]
      have hint_mul : (∫ u' : ℝ≥0, V_next (x + a - (u' : ℝ)) ∂ν) =
          β * ∫ u' : ℝ≥0, bellmanVal K 0 β (fun _ ↦ L) (fun _ ↦ ν) M_hor (n + 1)
            (x + a - (u' : ℝ)) ∂ν := integral_const_mul β _
      rw [hif, zero_mul, add_zero] at hstep
      rw [zero_mul, add_zero, hint_mul]
      exact hstep
  simpa only [bellmanVal_base, ENNReal.ofReal_zero, lintegral_zero, mul_zero, add_zero] using
    hind M_hor le_rfl

private lemma stationarySS_traj_mem_Icc (s S x₀ B : ℝ) (hsS : s ≤ S) (hB : 0 ≤ B)
    (w : ℕ → Fin 1 → ℝ≥0) (hw : ∀ j, (w j 0 : ℝ) ≤ B) :
    let f : (k : ℕ) → (Fin 1 → ℝ) → (Fin k → Fin 1 → ℝ≥0) → (Fin 1 → ℝ≥0) :=
      fun k x _ _ ↦ sSFeedback (fun _ ↦ s) (fun _ ↦ S) k (x 0)
    ∀ k : ℕ,
      invState (fun _ ↦ x₀) k (deterministicTrajectory f (fun _ ↦ x₀) k w) w 0 ∈
        Set.Icc (min x₀ s - B) (max x₀ S) := by
  intro f k
  induction k with
  | zero =>
    rw [invState_zero]
    exact ⟨by linarith [min_le_left x₀ s], le_max_left x₀ S⟩
  | succ k ih =>
    rw [deterministicTrajectory_succ, invState_succ]
    dsimp only
    set x := invState (fun _ ↦ x₀) k (deterministicTrajectory f (fun _ ↦ x₀) k w) w 0
    have hf_eq : f k (invState (fun _ ↦ x₀) k (deterministicTrajectory f (fun _ ↦ x₀) k w) w)
        (deterministicTrajectory f (fun _ ↦ x₀) k w) 0 =
        if x < s then Real.toNNReal (S - x) else 0 :=
      sSFeedback_apply (fun _ ↦ s) (fun _ ↦ S) k x
    rw [hf_eq]
    split_ifs with hlt
    · rw [Real.coe_toNNReal _ (by linarith [hsS])]
      exact ⟨by linarith [min_le_right x₀ s, hsS, hw k],
        by linarith [le_max_right x₀ S, (w k 0).coe_nonneg]⟩
    · simp only [NNReal.coe_zero, zero_sub]
      exact ⟨by linarith [min_le_right x₀ s, hw k],
        by linarith [ih.2, (w k 0).coe_nonneg]⟩

private lemma superharmonic_sS_finite_bound (P_loc : InventoryProblem 1)
    (hdem : IsIIDBoundedDemand P_loc.demandLaw) (hr : IsRegularHoldingCost (P_loc.r 0))
    {K ρ_star : ℝ} (hK : 0 ≤ K)
    (hc_loc : P_loc.c = fun z ↦ K * (if 0 < z then 1 else 0))
    {s S : ℝ} (hsS : s ≤ S) {hInf : ℝ → ℝ≥0∞} (hm_hInf : Measurable hInf)
    (hsuper : ∀ x : ℝ,
      let y := if x < s then S else x
      ENNReal.ofReal ((if x < y then K else 0) +
          expectedHoldingCost (P_loc.r 0) (P_loc.demandLaw.map (fun w' ↦ w' 0 0)) y) +
          ∫⁻ v : ℝ≥0, hInf (y - (v : ℝ)) ∂(P_loc.demandLaw.map (fun w' ↦ w' 0 0)) ≤
        ENNReal.ofReal ρ_star + hInf x)
    (x₀ : ℝ) {N : ℕ} (hN : 0 < N) :
    expectedFiniteCostENN P_loc (stationarySSPolicy s S).toMulti.toCausal (fun _ ↦ x₀) N ≤
      ENNReal.ofReal ρ_star + (1 / (N : ℝ≥0∞)) * hInf x₀ := by
  obtain ⟨hprob, _, hident, B_iid, hB_iid⟩ := isIIDBoundedDemand_iff.mp hdem
  set ν := P_loc.demandLaw.map (fun w' ↦ w' 0 0)
  have hm0 : Measurable (fun w' : ℕ → Fin 1 → ℝ≥0 ↦ w' 0 0) :=
    (measurable_pi_apply (0 : Fin 1)).comp (measurable_pi_apply 0)
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hm0.aemeasurable).mpr hprob
  have hν_bdd : ∃ M₀ : ℝ≥0, ∀ᵐ v : ℝ≥0 ∂ν, v ≤ M₀ :=
    (marginal_demand_ae_bdd P_loc.demandLaw 0 (hB_iid 0 0)).2
  set π_sS := (stationarySSPolicy s S).toMulti.toCausal
  let f : (k : ℕ) → (Fin 1 → ℝ) → (Fin k → Fin 1 → ℝ≥0) → (Fin 1 → ℝ≥0) :=
    fun k x _ _ ↦ sSFeedback (fun _ ↦ s) (fun _ ↦ S) k (x 0)
  have hf_m : ∀ k, Measurable (fun (x : Fin 1 → ℝ) (_ : Fin 1) ↦
      sSFeedback (fun _ ↦ s) (fun _ ↦ S) k (x 0)) :=
    fun k ↦ measurable_pi_iff.mpr fun _ ↦
      (measurable_sSFeedback _ _ k).comp (measurable_pi_apply (0 : Fin 1))
  have hf : ∀ k, Measurable (Function.uncurry (f k)) := fun k ↦ (hf_m k).comp measurable_fst
  have hpol : π_sS = deterministicCausalPolicy f hf := by
    dsimp only [π_sS]
    rw [stationarySSPolicy_def, sSPolicy_toMulti_eq_deterministic _ _ hf_m,
      deterministicMarkovPolicy_toCausal _ hf_m hf]
  have hind : ∀ n ≤ N,
      (∑ k : Fin n, ∫⁻ w, ∫⁻ u,
        ENNReal.ofReal (K * (if 0 < (u (Fin.last k) 0 : ℝ) then 1 else 0) +
          P_loc.r 0 (invState (fun _ ↦ x₀) ((k : ℕ) + 1) u w 0))
        ∂(rolloutKernel π_sS (fun _ ↦ x₀) ((k : ℕ) + 1) w) ∂P_loc.demandLaw) +
      ∫⁻ w, ∫⁻ u, hInf (invState (fun _ ↦ x₀) n u w 0)
        ∂(rolloutKernel π_sS (fun _ ↦ x₀) n w) ∂P_loc.demandLaw ≤
      (n : ℝ≥0∞) * ENNReal.ofReal ρ_star + hInf x₀ := by
    intro n hn
    induction n with
    | zero =>
      simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, Nat.cast_zero, zero_mul]
      have h0 : ∀ (w : ℕ → Fin 1 → ℝ≥0) (u : Fin 0 → Fin 1 → ℝ≥0),
          invState (fun _ ↦ x₀) 0 u w 0 = x₀ := fun _ _ ↦ by rw [invState_zero]
      simp_rw [h0, lintegral_const, measure_univ, mul_one, lintegral_const, measure_univ, mul_one]
      exact le_rfl
    | succ n ih =>
      have hn_lt : n < N := hn
      rw [Fin.sum_univ_castSucc, add_assoc]
      set S_prev : ℝ≥0∞ := ∑ i : Fin n, ∫⁻ w, ∫⁻ u,
        ENNReal.ofReal (K * (if 0 < (u (Fin.last (i.castSucc : ℕ)) 0 : ℝ) then 1 else 0) +
          P_loc.r 0 (invState (fun _ ↦ x₀) ((i.castSucc : ℕ) + 1) u w 0))
        ∂(rolloutKernel π_sS (fun _ ↦ x₀) ((i.castSucc : ℕ) + 1) w) ∂P_loc.demandLaw
      set H_prev : ℝ≥0∞ := ∫⁻ w, ∫⁻ u, hInf (invState (fun _ ↦ x₀) n u w 0)
        ∂(rolloutKernel π_sS (fun _ ↦ x₀) n w) ∂P_loc.demandLaw
      have hS_prev_eq : S_prev = ∑ k : Fin n, ∫⁻ w, ∫⁻ u,
          ENNReal.ofReal (K * (if 0 < (u (Fin.last k) 0 : ℝ) then 1 else 0) +
            P_loc.r 0 (invState (fun _ ↦ x₀) ((k : ℕ) + 1) u w 0))
          ∂(rolloutKernel π_sS (fun _ ↦ x₀) ((k : ℕ) + 1) w) ∂P_loc.demandLaw := rfl
      suffices hstep :
          (∫⁻ w, ∫⁻ u,
              ENNReal.ofReal (K * (if 0 < (u (Fin.last n) 0 : ℝ) then 1 else 0) +
                P_loc.r 0 (invState (fun _ ↦ x₀) (n + 1) u w 0))
              ∂(rolloutKernel π_sS (fun _ ↦ x₀) (n + 1) w) ∂P_loc.demandLaw) +
            (∫⁻ w, ∫⁻ u, hInf (invState (fun _ ↦ x₀) (n + 1) u w 0)
              ∂(rolloutKernel π_sS (fun _ ↦ x₀) (n + 1) w) ∂P_loc.demandLaw) ≤
          ENNReal.ofReal ρ_star + H_prev by
        calc S_prev + _
            ≤ S_prev + (ENNReal.ofReal ρ_star + H_prev) := add_le_add le_rfl hstep
          _ = ENNReal.ofReal ρ_star + (S_prev + H_prev) := by ac_rfl
          _ ≤ ENNReal.ofReal ρ_star + ((n : ℝ≥0∞) * ENNReal.ofReal ρ_star + hInf x₀) := by
              rw [hS_prev_eq]; exact add_le_add le_rfl (ih hn_lt.le)
          _ = (((n + 1 : ℕ) : ℝ≥0∞)) * ENNReal.ofReal ρ_star + hInf x₀ := by
              rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]; ac_rfl
      have hm_stg_p : Measurable (fun p : (ℕ → Fin 1 → ℝ≥0) × (Fin (n + 1) → Fin 1 → ℝ≥0) ↦
          ENNReal.ofReal (K * (if 0 < (p.2 (Fin.last n) 0 : ℝ) then 1 else 0) +
            P_loc.r 0 (invState (fun _ ↦ x₀) (n + 1) p.2 p.1 0))) := by
        have hm_a : Measurable (fun p : (ℕ → Fin 1 → ℝ≥0) × (Fin (n + 1) → Fin 1 → ℝ≥0) ↦
            (p.2 (Fin.last n) 0 : ℝ)) :=
          NNReal.continuous_coe.measurable.comp
            ((measurable_pi_apply (0 : Fin 1)).comp
              ((measurable_pi_apply (Fin.last n)).comp measurable_snd))
        exact ENNReal.measurable_ofReal.comp ((measurable_const.mul (measurable_const.ite
          (measurableSet_lt measurable_const hm_a) measurable_const)).add
          (hr.measurable.comp ((measurable_pi_apply (0 : Fin 1)).comp
            (measurable_invState_traj (fun _ ↦ x₀)))))
      rw [← lintegral_add_left hm_stg_p.lintegral_kernel_prod_right']
      let G : (ℕ → Fin 1 → ℝ≥0) × (ℕ → Fin 1 → ℝ≥0) → ℝ≥0∞ := fun q ↦
        let u := deterministicTrajectory f (fun _ ↦ x₀) n q.1
        let x := invState (fun _ ↦ x₀) n u q.1 0
        let a := (sSFeedback (fun _ ↦ s) (fun _ ↦ S) n x : ℝ)
        let wn := (q.2 n 0 : ℝ)
        ENNReal.ofReal (K * (if 0 < a then 1 else 0) + P_loc.r 0 (x + a - wn)) +
          hInf (x + a - wn)
      have hm_u_det : Measurable (deterministicTrajectory f (fun _ ↦ x₀) n) :=
        measurable_deterministicTrajectory_ss f hf (fun _ ↦ x₀) n
      have hm_x_q : Measurable (fun q : (ℕ → Fin 1 → ℝ≥0) × (ℕ → Fin 1 → ℝ≥0) ↦
          invState (fun _ ↦ x₀) n (deterministicTrajectory f (fun _ ↦ x₀) n q.1) q.1 0) :=
        (measurable_pi_apply (0 : Fin 1)).comp (measurable_invState.comp
          (measurable_const.prodMk ((hm_u_det.comp measurable_fst).prodMk measurable_fst)))
      have hm_a_q : Measurable (fun q : (ℕ → Fin 1 → ℝ≥0) × (ℕ → Fin 1 → ℝ≥0) ↦
          (sSFeedback (fun _ ↦ s) (fun _ ↦ S) n
            (invState (fun _ ↦ x₀) n (deterministicTrajectory f (fun _ ↦ x₀) n q.1) q.1 0) : ℝ)) :=
        NNReal.continuous_coe.measurable.comp ((measurable_sSFeedback _ _ n).comp hm_x_q)
      have hm_evn0 : Measurable (fun w : ℕ → Fin 1 → ℝ≥0 ↦ w n 0) :=
        (measurable_pi_apply (0 : Fin 1)).comp (measurable_pi_apply n)
      have hm_wn_q : Measurable (fun q : (ℕ → Fin 1 → ℝ≥0) × (ℕ → Fin 1 → ℝ≥0) ↦
          (q.2 n 0 : ℝ)) :=
        NNReal.continuous_coe.measurable.comp (hm_evn0.comp measurable_snd)
      have hm_G : Measurable G :=
        (ENNReal.measurable_ofReal.comp ((measurable_const.mul (measurable_const.ite
          (measurableSet_lt measurable_const hm_a_q) measurable_const)).add
          (hr.measurable.comp ((hm_x_q.add hm_a_q).sub hm_wn_q)))).add
          (hm_hInf.comp ((hm_x_q.add hm_a_q).sub hm_wn_q))
      have htr_trunc : ∀ w : ℕ → Fin 1 → ℝ≥0,
          deterministicTrajectory f (fun _ ↦ x₀) n (truncDemand n w) =
            deterministicTrajectory f (fun _ ↦ x₀) n w := fun w ↦ by
        have hdir : (Measure.dirac (deterministicTrajectory f (fun _ ↦ x₀) n (truncDemand n w)) :
            Measure (Fin n → Fin 1 → ℝ≥0)) =
            Measure.dirac (deterministicTrajectory f (fun _ ↦ x₀) n w) := by
          rw [← rolloutKernel_deterministic f hf (fun _ ↦ x₀) n (truncDemand n w),
            rolloutKernel_truncDemand (deterministicCausalPolicy f hf) (fun _ ↦ x₀) w
              (Nat.le_succ n),
            rolloutKernel_deterministic f hf (fun _ ↦ x₀) n w]
        have h := congrArg (fun μ : Measure (Fin n → Fin 1 → ℝ≥0) ↦
          μ {deterministicTrajectory f (fun _ ↦ x₀) n w}) hdir
        simp only [Measure.dirac_apply' _ (measurableSet_singleton _),
          Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply] at h
        by_contra hne; rw [Set.indicator_of_notMem hne] at h; exact zero_ne_one h
      have hLHS_G : (∫⁻ w, ((∫⁻ u, ENNReal.ofReal (K * (if 0 < (u (Fin.last n) 0 : ℝ) then 1 else 0)
            + P_loc.r 0 (invState (fun _ ↦ x₀) (n + 1) u w 0))
            ∂(rolloutKernel π_sS (fun _ ↦ x₀) (n + 1) w)) +
          (∫⁻ u, hInf (invState (fun _ ↦ x₀) (n + 1) u w 0)
            ∂(rolloutKernel π_sS (fun _ ↦ x₀) (n + 1) w))) ∂P_loc.demandLaw) =
          ∫⁻ w, G (truncDemand n w, futDemand n N w) ∂P_loc.demandLaw := by
        refine lintegral_congr fun w ↦ ?_
        have hm1 : Measurable (fun u : Fin (n + 1) → Fin 1 → ℝ≥0 ↦
            ENNReal.ofReal (K * (if 0 < (u (Fin.last n) 0 : ℝ) then 1 else 0) +
              P_loc.r 0 (invState (fun _ ↦ x₀) (n + 1) u w 0))) :=
          hm_stg_p.comp (measurable_const.prodMk measurable_id)
        have hm2 : Measurable (fun u : Fin (n + 1) → Fin 1 → ℝ≥0 ↦
            hInf (invState (fun _ ↦ x₀) (n + 1) u w 0)) :=
          hm_hInf.comp ((measurable_pi_apply (0 : Fin 1)).comp
            ((measurable_invState_pair w).comp (measurable_const.prodMk measurable_id)))
        rw [rolloutKernel_congr hpol (fun _ ↦ x₀) (n + 1),
          rolloutKernel_deterministic f hf (fun _ ↦ x₀) (n + 1) w,
          lintegral_dirac' _ hm1, lintegral_dirac' _ hm2]
        dsimp only [G]
        rw [htr_trunc w, invState_truncDemand (fun _ ↦ x₀) le_rfl _ w,
          futDemand_apply_of_mem le_rfl hn_lt, deterministicTrajectory_succ, invState_succ]
        simp only [Fin.snoc_last]; dsimp only [f]
        rw [← add_sub_assoc]
      rw [hLHS_G, lintegral_truncDemand_futDemand hdem.isIndependentBoundedDemand n N hm_G]
      have hRHS_eq : ENNReal.ofReal ρ_star + H_prev =
          ∫⁻ w₁, (ENNReal.ofReal ρ_star +
            hInf (invState (fun _ ↦ x₀) n
              (deterministicTrajectory f (fun _ ↦ x₀) n w₁) w₁ 0)) ∂P_loc.demandLaw := by
        dsimp only [H_prev]
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
        congr 1
        refine lintegral_congr fun w₁ ↦ ?_
        have hm_h0 : Measurable (fun u : Fin n → Fin 1 → ℝ≥0 ↦
            hInf (invState (fun _ ↦ x₀) n u w₁ 0)) :=
          hm_hInf.comp ((measurable_pi_apply (0 : Fin 1)).comp
            ((measurable_invState_pair w₁).comp (measurable_const.prodMk measurable_id)))
        rw [rolloutKernel_congr hpol (fun _ ↦ x₀) n,
          rolloutKernel_deterministic f hf (fun _ ↦ x₀) n w₁, lintegral_dirac' _ hm_h0]
      rw [hRHS_eq]
      refine lintegral_mono fun w₁ ↦ ?_
      set x := invState (fun _ ↦ x₀) n (deterministicTrajectory f (fun _ ↦ x₀) n w₁) w₁ 0
      set y := if x < s then S else x
      have ha_eq : x + (sSFeedback (fun _ ↦ s) (fun _ ↦ S) n x : ℝ) = y := by
        dsimp only [y]; rw [sSFeedback_apply]
        split_ifs with hlt
        · rw [Real.coe_toNNReal _ (by linarith [hsS])]; ring
        · simp
      have hif : K * (if 0 < (sSFeedback (fun _ ↦ s) (fun _ ↦ S) n x : ℝ) then 1 else 0) =
          if x < y then K else 0 := by
        have hsub : (sSFeedback (fun _ ↦ s) (fun _ ↦ S) n x : ℝ) = y - x := by linarith [ha_eq]
        rw [hsub]
        by_cases hxy : x < y
        · rw [ite_eq_left_iff.mpr (fun h ↦ (h (sub_pos.mpr hxy)).elim),
            ite_eq_left_iff.mpr (fun h ↦ (h hxy).elim), mul_one]
        · rw [ite_eq_right_iff.mpr (fun h ↦ (hxy (sub_pos.mp h)).elim),
            ite_eq_right_iff.mpr (fun h ↦ (hxy h).elim), mul_zero]
      have hG_pt : ∀ w₂ : ℕ → Fin 1 → ℝ≥0,
          G (truncDemand n w₁, futDemand n N w₂) =
            ENNReal.ofReal ((if x < y then K else 0) + P_loc.r 0 (y - (w₂ n 0 : ℝ))) +
              hInf (y - (w₂ n 0 : ℝ)) := fun w₂ ↦ by
        dsimp only [G]
        rw [htr_trunc w₁, invState_truncDemand (fun _ ↦ x₀) le_rfl _ w₁,
          futDemand_apply_of_mem le_rfl hn_lt]
        change ENNReal.ofReal (K * (if 0 < (sSFeedback (fun _ ↦ s) (fun _ ↦ S) n x : ℝ)
            then 1 else 0) + P_loc.r 0 (x + (sSFeedback (fun _ ↦ s) (fun _ ↦ S) n x : ℝ) -
            (w₂ n 0 : ℝ))) + hInf (x + (sSFeedback (fun _ ↦ s) (fun _ ↦ S) n x : ℝ) -
            (w₂ n 0 : ℝ)) = _
        rw [ha_eq, hif]
      simp_rw [hG_pt]
      have hm_1 : Measurable (fun v : ℝ≥0 ↦
          ENNReal.ofReal ((if x < y then K else 0) + P_loc.r 0 (y - (v : ℝ)))) :=
        ENNReal.measurable_ofReal.comp (measurable_const.add
          (hr.measurable.comp (measurable_const.sub NNReal.continuous_coe.measurable)))
      have hm_2 : Measurable (fun v : ℝ≥0 ↦ hInf (y - (v : ℝ))) :=
        hm_hInf.comp (measurable_const.sub NNReal.continuous_coe.measurable)
      have hm_1w : Measurable (fun w₂ : ℕ → Fin 1 → ℝ≥0 ↦
          ENNReal.ofReal ((if x < y then K else 0) + P_loc.r 0 (y - (w₂ n 0 : ℝ)))) :=
        hm_1.comp hm_evn0
      rw [lintegral_add_left hm_1w,
        ← MeasureTheory.lintegral_map hm_1 hm_evn0,
        ← MeasureTheory.lintegral_map hm_2 hm_evn0, hident n 0]
      have hr_int : Integrable (fun v : ℝ≥0 ↦ P_loc.r 0 (y - (v : ℝ))) ν :=
        integrable_sub_of_continuous ν hr.continuous hν_bdd y
      have hif_nn : 0 ≤ (if x < y then K else 0) := by split_ifs <;> linarith
      have htot_int : Integrable (fun v : ℝ≥0 ↦
          (if x < y then K else 0) + P_loc.r 0 (y - (v : ℝ))) ν :=
        (integrable_const _).add hr_int
      rw [← ofReal_integral_eq_lintegral_ofReal htot_int
        (Eventually.of_forall fun v ↦ add_nonneg hif_nn ((isRegularHoldingCost_iff.mp hr).1 _))]
      have hint_split := integral_add (integrable_const (if x < y then K else 0)) hr_int
      simp only [integral_const, measureReal_def, measure_univ,
        ENNReal.toReal_one, one_smul] at hint_split
      rw [hint_split, ← expectedHoldingCost_apply]
      exact hsuper x
  have hN_bound := hind N le_rfl
  have hcost_eq : expectedFiniteCostENN P_loc π_sS (fun _ ↦ x₀) N =
      (1 / (N : ℝ≥0∞)) * ∑ k : Fin N, ∫⁻ w, ∫⁻ u,
        ENNReal.ofReal (K * (if 0 < (u (Fin.last k) 0 : ℝ) then 1 else 0) +
          P_loc.r 0 (invState (fun _ ↦ x₀) ((k : ℕ) + 1) u w 0))
        ∂(rolloutKernel π_sS (fun _ ↦ x₀) ((k : ℕ) + 1) w) ∂P_loc.demandLaw := by
    have hle := sum_coord_stage_le_expectedFiniteCostENN P_loc π_sS (fun _ ↦ x₀) N
      (S := {0}) hK le_rfl (fun u ↦ by simp [hc_loc])
      (fun j z ↦ by rw [Subsingleton.elim j 0]; exact (isRegularHoldingCost_iff.mp hr).1 z)
      (fun j ↦ by rw [Subsingleton.elim j 0]; exact hr.measurable)
    simp only [Finset.sum_singleton, zero_mul, add_zero] at hle
    refine le_antisymm ?_ hle
    rw [expectedFiniteCostENN_def]
    have hc_meas : Measurable P_loc.c := by
      have hEq : P_loc.c = fun z ↦ K * (if 0 < z then 1 else 0) + 0 * z := by
        ext z; simp [hc_loc]
      rw [hEq]
      exact (isRegularOrderingCost_iff.mp (isRegularOrderingCost_fixedPlusLinear hK le_rfl)).2.1
    have hr_meas : ∀ j, Measurable (P_loc.r j) := fun j ↦ by
      rw [Subsingleton.elim j 0]; exact hr.measurable
    have hpull : ∀ (k : Fin N) (w : ℕ → Fin 1 → ℝ≥0),
        ∫⁻ u, ENNReal.ofReal (K * (if 0 < (u (Fin.last k) 0 : ℝ) then 1 else 0) +
            P_loc.r 0 (invState (fun _ ↦ x₀) ((k : ℕ) + 1) u w 0))
            ∂(rolloutKernel π_sS (fun _ ↦ x₀) ((k : ℕ) + 1) w) =
          ∫⁻ u, stageCostENN P_loc (fun _ ↦ x₀) k (fun j ↦ u (Fin.castLE k.isLt j)) w
            ∂(rolloutKernel π_sS (fun _ ↦ x₀) N w) := fun k w ↦ by
      have hm_cast : Measurable (fun (u : Fin N → Fin 1 → ℝ≥0) (j : Fin ((k : ℕ) + 1)) ↦
          u (Fin.castLE k.isLt j)) :=
        measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (Fin.castLE k.isLt j)
      have hm_u : Measurable (fun v : Fin ((k : ℕ) + 1) → Fin 1 → ℝ≥0 ↦
          stageCostENN P_loc (fun _ ↦ x₀) k v w) :=
        (measurable_stageCostENN P_loc (fun _ ↦ x₀) k hc_meas hr_meas).comp
          (measurable_id.prodMk measurable_const)
      have hstg : ∀ v : Fin ((k : ℕ) + 1) → Fin 1 → ℝ≥0,
          ENNReal.ofReal (K * (if 0 < (v (Fin.last k) 0 : ℝ) then 1 else 0) +
            P_loc.r 0 (invState (fun _ ↦ x₀) ((k : ℕ) + 1) v w 0)) =
          stageCostENN P_loc (fun _ ↦ x₀) k v w := fun v ↦ by
        rw [stageCostENN_eq_ofReal_invState]; simp [hc_loc]
      simp_rw [hstg]
      rw [← rolloutKernel_map_castLE_apply _ _ k.isLt w, MeasureTheory.lintegral_map hm_u hm_cast]
    simp_rw [hpull]
    have hm_outer : ∀ k : Fin N, Measurable (fun w : ℕ → Fin 1 → ℝ≥0 ↦
        ∫⁻ u, stageCostENN P_loc (fun _ ↦ x₀) k (fun j ↦ u (Fin.castLE k.isLt j)) w
          ∂(rolloutKernel π_sS (fun _ ↦ x₀) N w)) := fun k ↦ by
      have hm_cast : Measurable (fun (u : Fin N → Fin 1 → ℝ≥0) (j : Fin ((k : ℕ) + 1)) ↦
          u (Fin.castLE k.isLt j)) :=
        measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (Fin.castLE k.isLt j)
      exact ((measurable_stageCostENN P_loc (fun _ ↦ x₀) k hc_meas hr_meas).comp
        ((hm_cast.comp measurable_snd).prodMk measurable_fst)).lintegral_kernel_prod_right'
    rw [← lintegral_finsetSum Finset.univ fun k _ ↦ hm_outer k,
      ← lintegral_const_mul _ (Finset.measurable_sum Finset.univ fun k _ ↦ hm_outer k)]
    refine lintegral_mono fun w ↦ ?_
    have hm_in : ∀ k : Fin N, Measurable (fun u : Fin N → Fin 1 → ℝ≥0 ↦
        stageCostENN P_loc (fun _ ↦ x₀) k (fun j ↦ u (Fin.castLE k.isLt j)) w) := fun k ↦ by
      have hm_cast : Measurable (fun (u : Fin N → Fin 1 → ℝ≥0) (j : Fin ((k : ℕ) + 1)) ↦
          u (Fin.castLE k.isLt j)) :=
        measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (Fin.castLE k.isLt j)
      exact (measurable_stageCostENN P_loc (fun _ ↦ x₀) k hc_meas hr_meas).comp
        (hm_cast.prodMk measurable_const)
    rw [← lintegral_finsetSum Finset.univ fun k _ ↦ hm_in k,
      ← lintegral_const_mul _ (Finset.measurable_sum Finset.univ fun k _ ↦ hm_in k)]
    simp_rw [finiteAvgCostENN_def]; exact le_rfl
  rw [hcost_eq]
  have hsum_le : (∑ k : Fin N, ∫⁻ w, ∫⁻ u,
      ENNReal.ofReal (K * (if 0 < (u (Fin.last k) 0 : ℝ) then 1 else 0) +
        P_loc.r 0 (invState (fun _ ↦ x₀) ((k : ℕ) + 1) u w 0))
      ∂(rolloutKernel π_sS (fun _ ↦ x₀) ((k : ℕ) + 1) w) ∂P_loc.demandLaw) ≤
      (N : ℝ≥0∞) * ENNReal.ofReal ρ_star + hInf x₀ := le_self_add.trans hN_bound
  calc (1 / (N : ℝ≥0∞)) * ∑ k : Fin N, _
      ≤ (1 / (N : ℝ≥0∞)) * ((N : ℝ≥0∞) * ENNReal.ofReal ρ_star + hInf x₀) :=
        mul_le_mul_right hsum_le _
    _ = ENNReal.ofReal ρ_star + (1 / (N : ℝ≥0∞)) * hInf x₀ := by
        rw [mul_add, ← mul_assoc, one_div,
          ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hN.ne') (ENNReal.natCast_ne_top N), one_mul]

private lemma expectedInfiniteCostENN_stationarySS_le_of_superharmonic
    (P_loc : InventoryProblem 1) (hdem_loc : IsIIDBoundedDemand P_loc.demandLaw)
    (hr_0 : IsRegularHoldingCost (P_loc.r 0))
    {K m s_star S_star ρ_star μ_mean B_iid : ℝ} {hInf : ℝ → ℝ≥0∞}
    (hK : 0 ≤ K) (hm : 0 ≤ m) (hsS_star : s_star ≤ S_star) (hρ_star_nn : 0 ≤ ρ_star)
    (hmean_nn : 0 ≤ μ_mean) (hm_hInf : Measurable hInf) (hhInf_lt_top : ∀ u, hInf u < ⊤)
    (hc_loc : P_loc.c = fun z ↦ K * (if 0 < z then 1 else 0) + m * z)
    (hB_loc_iid : ∀ j : ℕ, ∀ᵐ w' ∂P_loc.demandLaw, (w' j 0 : ℝ) ≤ B_iid)
    (hmean_loc : (∫ w', (w' 0 0 : ℝ) ∂P_loc.demandLaw) = μ_mean)
    (hsuper : ∀ x : ℝ,
      let y := if x < s_star then S_star else x
      ENNReal.ofReal ((if x < y then K else 0) +
          expectedHoldingCost (P_loc.r 0) (P_loc.demandLaw.map (fun w' ↦ w' 0 0)) y) +
          ∫⁻ v : ℝ≥0, hInf (y - (v : ℝ)) ∂(P_loc.demandLaw.map (fun w' ↦ w' 0 0)) ≤
        ENNReal.ofReal ρ_star + hInf x)
    (x₀ : ℝ) :
    expectedInfiniteCostENN P_loc (stationarySSPolicy s_star S_star).toMulti.toCausal
      (fun _ ↦ x₀) ≤ ENNReal.ofReal (ρ_star + m * μ_mean) := by
  have : IsProbabilityMeasure P_loc.demandLaw := (isIIDBoundedDemand_iff.mp hdem_loc).1
  let P_loc0 : InventoryProblem 1 :=
    { P_loc with c := fun z ↦ K * (if 0 < z then 1 else 0) }
  have hr_all : ∀ j : Fin 1, P_loc.r j = P_loc.r 0 := fun j ↦ by rw [Subsingleton.elim j 0]
  have hfin0_bound : ∀ {N : ℕ}, 0 < N →
      expectedFiniteCostENN P_loc0 (stationarySSPolicy s_star S_star).toMulti.toCausal
        (fun _ ↦ x₀) N ≤ ENNReal.ofReal ρ_star + (1 / (N : ℝ≥0∞)) * hInf x₀ := fun hN ↦
    superharmonic_sS_finite_bound P_loc0 hdem_loc hr_0 hK rfl hsS_star hm_hInf hsuper x₀ hN
  set B_pos : ℝ := max 0 B_iid
  have hB_loc_all : ∀ᵐ w' ∂P_loc.demandLaw, ∀ j : ℕ, (w' j 0 : ℝ) ≤ B_pos := by
    rw [ae_all_iff]; intro j
    filter_upwards [hB_loc_iid j] with w' hw' using hw'.trans (le_max_right 0 B_iid)
  let f_det : (k : ℕ) → (Fin 1 → ℝ) → (Fin k → Fin 1 → ℝ≥0) → (Fin 1 → ℝ≥0) :=
    fun k x _ _ ↦ sSFeedback (fun _ ↦ s_star) (fun _ ↦ S_star) k (x 0)
  have hf_m : ∀ k, Measurable (fun (x : Fin 1 → ℝ) (_ : Fin 1) ↦
      sSFeedback (fun _ ↦ s_star) (fun _ ↦ S_star) k (x 0)) :=
    fun k ↦ measurable_pi_iff.mpr fun _ ↦
      (measurable_sSFeedback _ _ k).comp (measurable_pi_apply (0 : Fin 1))
  have hf_det : ∀ k, Measurable (Function.uncurry (f_det k)) :=
    fun k ↦ (hf_m k).comp measurable_fst
  have hpol_det : (stationarySSPolicy s_star S_star).toMulti.toCausal =
      deterministicCausalPolicy f_det hf_det := by
    rw [stationarySSPolicy_def, sSPolicy_toMulti_eq_deterministic _ _ hf_m,
      deterministicMarkovPolicy_toCausal _ hf_m hf_det]
  obtain ⟨R_box, hR_box⟩ := hr_0.bddAbove_Icc (min x₀ s_star - B_pos) (max x₀ S_star)
  have hfin_Ploc : ∀ {N : ℕ}, 1 ≤ N →
      expectedFiniteCostENN P_loc (stationarySSPolicy s_star S_star).toMulti.toCausal
        (fun _ ↦ x₀) N < ⊤ := fun {N} hN ↦ by
    let C_max : ℝ := K + m * max 0 (S_star - (min x₀ s_star - B_pos)) + max 0 R_box
    have hc_meas : Measurable P_loc.c := by
      rw [hc_loc]
      exact (isRegularOrderingCost_iff.mp (isRegularOrderingCost_fixedPlusLinear hK hm)).2.1
    have hr_meas : ∀ j, Measurable (P_loc.r j) := fun j ↦ by
      rw [hr_all j]; exact hr_0.measurable
    have hm_all := measurable_finiteAvgCostENN P_loc (fun _ ↦ x₀) N hc_meas hr_meas
    have hae_le : ∀ᵐ w' ∂P_loc.demandLaw,
        ∫⁻ u, finiteAvgCostENN P_loc (fun _ ↦ x₀) N u w'
          ∂(rolloutKernel (stationarySSPolicy s_star S_star).toMulti.toCausal
            (fun _ ↦ x₀) N w') ≤ ENNReal.ofReal C_max := by
      filter_upwards [hB_loc_all] with w' hw'
      have hm_u : Measurable (fun u : Fin N → Fin 1 → ℝ≥0 ↦
          finiteAvgCostENN P_loc (fun _ ↦ x₀) N u w') :=
        hm_all.comp (measurable_id.prodMk (measurable_const (a := w')))
      rw [rolloutKernel_congr hpol_det (fun _ ↦ x₀) N,
        rolloutKernel_deterministic f_det hf_det (fun _ ↦ x₀) N w', lintegral_dirac' _ hm_u,
        finiteAvgCostENN_def]
      have htr_gen : ∀ {M_n k : ℕ} (hk : k ≤ M_n) (j : Fin k),
          deterministicTrajectory f_det (fun _ ↦ x₀) M_n w' (Fin.castLE hk j) =
            deterministicTrajectory f_det (fun _ ↦ x₀) k w' j := by
        intro M_n
        induction M_n with
        | zero =>
          intro k hk j
          obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
          exact j.elim0
        | succ N' ihN =>
          intro k hk j
          rcases eq_or_lt_of_le hk with rfl | hlt
          · rfl
          · have hk' : k ≤ N' := Nat.lt_succ_iff.mp hlt
            have h1 : Fin.castLE hk j = (Fin.castLE hk' j).castSucc := by ext; simp
            rw [h1, deterministicTrajectory_succ, Fin.snoc_castSucc]
            exact ihN hk' j
      set u_tr := deterministicTrajectory f_det (fun _ ↦ x₀) N w'
      have hstg : ∀ k : Fin N,
          stageCostENN P_loc (fun _ ↦ x₀) k (fun j ↦ u_tr (Fin.castLE k.isLt j)) w' ≤
            ENNReal.ofReal C_max := fun k ↦ by
        rw [stageCostENN_eq_ofReal_invState]
        refine ENNReal.ofReal_le_ofReal ?_
        have hprefix : (fun j : Fin ((k : ℕ) + 1) ↦ u_tr (Fin.castLE k.isLt j)) =
            deterministicTrajectory f_det (fun _ ↦ x₀) ((k : ℕ) + 1) w' :=
          funext (htr_gen k.isLt)
        have hu_last : u_tr (Fin.castLE k.isLt (Fin.last k)) =
            deterministicTrajectory f_det (fun _ ↦ x₀) ((k : ℕ) + 1) w' (Fin.last k) :=
          htr_gen k.isLt (Fin.last k)
        rw [hprefix, hu_last, Fin.sum_univ_one, Fin.sum_univ_one]
        have hmem_k := stationarySS_traj_mem_Icc s_star S_star x₀ B_pos hsS_star
          (le_max_left 0 B_iid) w' hw' k
        have hmem_k1 := stationarySS_traj_mem_Icc s_star S_star x₀ B_pos hsS_star
          (le_max_left 0 B_iid) w' hw' ((k : ℕ) + 1)
        have hu_le : (deterministicTrajectory f_det (fun _ ↦ x₀) ((k : ℕ) + 1) w'
            (Fin.last k) 0 : ℝ) ≤ max 0 (S_star - (min x₀ s_star - B_pos)) := by
          rw [deterministicTrajectory_succ, Fin.snoc_last]
          dsimp only [f_det]
          rw [sSFeedback_apply]
          split_ifs
          · rw [Real.coe_toNNReal', max_comm]
            exact max_le_max le_rfl (by linarith [hmem_k.1])
          · exact le_max_left 0 _
        have hc_le : P_loc.c (deterministicTrajectory f_det (fun _ ↦ x₀) ((k : ℕ) + 1) w'
            (Fin.last k) 0 : ℝ) ≤ K + m * max 0 (S_star - (min x₀ s_star - B_pos)) := by
          rw [hc_loc]
          have hif_K : K * (if 0 < (deterministicTrajectory f_det (fun _ ↦ x₀) ((k : ℕ) + 1)
              w' (Fin.last k) 0 : ℝ) then (1 : ℝ) else 0) ≤ K := by split_ifs <;> linarith
          linarith [mul_le_mul_of_nonneg_left hu_le hm, hif_K]
        have hr_le : P_loc.r 0 (invState (fun _ ↦ x₀) ((k : ℕ) + 1)
            (deterministicTrajectory f_det (fun _ ↦ x₀) ((k : ℕ) + 1) w') w' 0) ≤
            max 0 R_box := (hR_box _ hmem_k1).trans (le_max_right 0 R_box)
        dsimp only [C_max]; linarith
      calc (1 / (N : ℝ≥0∞)) * ∑ k : Fin N, _
          ≤ (1 / (N : ℝ≥0∞)) * ∑ _k : Fin N, ENNReal.ofReal C_max :=
            mul_le_mul_right (Finset.sum_le_sum fun k _ ↦ hstg k) _
        _ = ENNReal.ofReal C_max := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← mul_assoc, one_div,
              ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN))
                (ENNReal.natCast_ne_top N), one_mul]
    rw [expectedFiniteCostENN_def]
    exact (lintegral_mono_ae hae_le).trans_lt (by simp [ENNReal.ofReal_lt_top])
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε_r : (0 : ℝ) < ε := ENNReal.coe_pos.mp (ENNReal.coe_pos.mpr hε)
  set D_max : ℝ := max (|min x₀ s_star - B_pos - x₀|) (|max x₀ S_star - x₀|)
  have hterm_le : ∀ {N : ℕ}, 1 ≤ N →
      |(m / (N : ℝ)) * ∫ p, ∑ j : Fin 1, (invState (fun _ ↦ x₀) N p.2 p.1 j - x₀)
        ∂(P_loc.demandLaw ⊗ₘ
          rolloutKernel (stationarySSPolicy s_star S_star).toMulti.toCausal (fun _ ↦ x₀) N)| ≤
        m * D_max / (N : ℝ) := fun {N} _ ↦ by
    let κ_N := rolloutKernel (stationarySSPolicy s_star S_star).toMulti.toCausal (fun _ ↦ x₀) N
    let μ_N := P_loc.demandLaw ⊗ₘ κ_N
    by_cases hint_D : Integrable (fun p : (ℕ → Fin 1 → ℝ≥0) × (Fin N → Fin 1 → ℝ≥0) ↦
        ∑ j : Fin 1, (invState (fun _ ↦ x₀) N p.2 p.1 j - x₀)) μ_N
    · have hae_D : ∀ᵐ p ∂μ_N,
          ‖∑ j : Fin 1, (invState (fun _ ↦ x₀) N p.2 p.1 j - x₀)‖ ≤ D_max := by
        let E : Set ((ℕ → Fin 1 → ℝ≥0) × (Fin N → Fin 1 → ℝ≥0)) :=
          {p | D_max < |invState (fun _ ↦ x₀) N p.2 p.1 0 - x₀|}
        have hms_E : MeasurableSet E :=
          measurableSet_lt (measurable_const (a := D_max)) (continuous_abs.measurable.comp
            (((measurable_pi_apply (0 : Fin 1)).comp
              (measurable_invState_traj (fun _ ↦ x₀))).sub (measurable_const (a := x₀))))
        have hm_ind : Measurable (E.indicator (fun _ ↦ (1 : ℝ≥0∞))) :=
          measurable_const.indicator hms_E
        have hμE : μ_N E = 0 := by
          dsimp only [μ_N]
          rw [← lintegral_indicator_one hms_E]
          change ∫⁻ a, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) a ∂(P_loc.demandLaw ⊗ₘ κ_N) = 0
          rw [Measure.lintegral_compProd hm_ind]
          refine lintegral_eq_zero_iff hm_ind.lintegral_kernel_prod_right' |>.mpr ?_
          filter_upwards [hB_loc_all] with w' hw'
          have hm_sec : Measurable (fun u : Fin N → Fin 1 → ℝ≥0 ↦
              E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (w', u)) :=
            hm_ind.comp ((measurable_const (a := w')).prodMk measurable_id)
          dsimp only [κ_N]
          rw [rolloutKernel_congr hpol_det (fun _ ↦ x₀) N,
            rolloutKernel_deterministic f_det hf_det (fun _ ↦ x₀) N w',
            lintegral_dirac' _ hm_sec]
          have hmem := stationarySS_traj_mem_Icc s_star S_star x₀ B_pos hsS_star
            (le_max_left 0 B_iid) w' hw' N
          have hnot : (w', deterministicTrajectory f_det (fun _ ↦ x₀) N w') ∉ E := by
            change ¬ (D_max <
              |invState (fun _ ↦ x₀) N (deterministicTrajectory f_det (fun _ ↦ x₀) N w') w' 0 - x₀|)
            rw [not_lt, abs_le]
            refine ⟨?_, ?_⟩
            · linarith [hmem.1, neg_abs_le (min x₀ s_star - B_pos - x₀),
                le_max_left (|min x₀ s_star - B_pos - x₀|) (|max x₀ S_star - x₀|)]
            · linarith [hmem.2, le_abs_self (max x₀ S_star - x₀),
                le_max_right (|min x₀ s_star - B_pos - x₀|) (|max x₀ S_star - x₀|)]
          exact Set.indicator_of_notMem hnot _
        filter_upwards [ae_iff.mpr (show μ_N {p | ¬ p ∉ E} = 0 by simpa [E] using hμE)] with p hp
        rw [Fin.sum_univ_one, Real.norm_eq_abs]
        exact not_lt.mp hp
      have hnorm_le : |∫ p, ∑ j : Fin 1, (invState (fun _ ↦ x₀) N p.2 p.1 j - x₀) ∂μ_N| ≤
          D_max := by
        simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (C := D_max) hae_D
      rw [abs_mul, abs_of_nonneg (div_nonneg hm (Nat.cast_nonneg N)), div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm_le hm) (Nat.cast_nonneg N)
    · rw [integral_undef hint_D, mul_zero, abs_zero]
      exact div_nonneg (mul_nonneg hm (le_trans (abs_nonneg _) (le_max_left _ _)))
        (Nat.cast_nonneg N)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * (m * D_max + (hInf x₀).toReal) / (ε : ℝ))
  have hev_N : ∀ᶠ N : ℕ in atTop,
      expectedFiniteCostENN P_loc (stationarySSPolicy s_star S_star).toMulti.toCausal
        (fun _ ↦ x₀) N ≤ ENNReal.ofReal (ρ_star + m * μ_mean) + (ε : ℝ≥0∞) := by
    filter_upwards [eventually_ge_atTop (max 1 N₁)] with N hN
    have hN1 : 1 ≤ N := (le_max_left 1 N₁).trans hN
    have hN_pos : 0 < N := hN1
    have hfinN := hfin_Ploc hN1
    have htr := expectedFiniteCost_costTransform P_loc P_loc0
      (stationarySSPolicy s_star S_star).toMulti.toCausal (fun _ ↦ x₀) hN_pos hK hm
      (fun z _ ↦ by rw [hc_loc]) (fun _ _ ↦ rfl) rfl rfl
      (fun j z ↦ by rw [hr_all j]; exact (isRegularHoldingCost_iff.mp hr_0).1 z)
      (fun j ↦ by rw [hr_all j]; exact hr_0.measurable)
      (hdem_loc.isIndependentBoundedDemand.isBoundedDemandUpTo N) hfinN
    have h0_real : expectedFiniteCost P_loc0
        (stationarySSPolicy s_star S_star).toMulti.toCausal (fun _ ↦ x₀) N ≤
        ρ_star + (hInf x₀).toReal / (N : ℝ) := by
      have hb := hfin0_bound hN_pos
      have hrhs_ne : ENNReal.ofReal ρ_star + (1 / (N : ℝ≥0∞)) * hInf x₀ ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
          ENNReal.mul_ne_top (by simp [Nat.pos_iff_ne_zero.mp hN_pos]) (hhInf_lt_top x₀).ne⟩
      have hto := ENNReal.toReal_mono hrhs_ne hb
      rw [ENNReal.toReal_add ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top (by simp [Nat.pos_iff_ne_zero.mp hN_pos]) (hhInf_lt_top x₀).ne),
        ENNReal.toReal_ofReal hρ_star_nn, ENNReal.toReal_mul, one_div, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, ← div_eq_inv_mul] at hto
      rw [expectedFiniteCost_def]; exact hto
    have hdem_sum : (m / (N : ℝ)) *
        (∫ w', ∑ k : Fin N, ∑ j : Fin 1, (w' k j : ℝ) ∂P_loc.demandLaw) = m * μ_mean := by
      have hint_w' : ∀ k : Fin N, Integrable (fun w' : ℕ → Fin 1 → ℝ≥0 ↦
          ∑ j : Fin 1, (w' (k : ℕ) j : ℝ)) P_loc.demandLaw := fun k ↦ by
        simp_rw [Fin.sum_univ_one]
        obtain ⟨_, _, _, BL, hBL⟩ := isIIDBoundedDemand_iff.mp hdem_loc
        refine Integrable.of_bound (NNReal.continuous_coe.measurable.comp
          ((measurable_pi_apply (0 : Fin 1)).comp
            (measurable_pi_apply (k : ℕ)))).aestronglyMeasurable
          (max 0 BL) ?_
        filter_upwards [hBL (k : ℕ) 0] with w' hw'
        rw [Real.norm_of_nonneg (w' (k : ℕ) 0).coe_nonneg]
        exact hw'.trans (le_max_right 0 BL)
      rw [MeasureTheory.integral_finsetSum (Finset.univ : Finset (Fin N))
        fun k _ ↦ hint_w' k]
      have hk_eq : ∀ k : Fin N,
          (∫ w', ∑ j : Fin 1, (w' (k : ℕ) j : ℝ) ∂P_loc.demandLaw) = μ_mean := fun k ↦ by
        simp_rw [Fin.sum_univ_one]
        exact ((hdem_loc.identDistrib (k : ℕ) 0).comp
          NNReal.continuous_coe.measurable).integral_eq.trans hmean_loc
      rw [Finset.sum_congr rfl fun k _ ↦ hk_eq k,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
      field_simp [hN_ne]
    have hsmall_err : (hInf x₀).toReal / (N : ℝ) + m * D_max / (N : ℝ) ≤ (ε : ℝ) := by
      rw [← add_div, div_le_iff₀ (Nat.cast_pos.mpr hN_pos)]
      have hgt : 2 * (m * D_max + (hInf x₀).toReal) < (N : ℝ) * (ε : ℝ) := by
        have h1 := (div_lt_iff₀ hε_r).mp hN₁
        have h2 : (N₁ : ℝ) * (ε : ℝ) ≤ (N : ℝ) * (ε : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (le_max_right 1 N₁).trans hN) hε_r.le
        linarith
      have hsum_nn : 0 ≤ m * D_max + (hInf x₀).toReal :=
        add_nonneg (mul_nonneg hm (le_trans (abs_nonneg _) (le_max_left _ _))) ENNReal.toReal_nonneg
      linarith
    have hreal_tot : expectedFiniteCost P_loc
        (stationarySSPolicy s_star S_star).toMulti.toCausal (fun _ ↦ x₀) N ≤
        (ρ_star + m * μ_mean) + (ε : ℝ) := by
      have ht_le := le_abs_self ((m / (N : ℝ)) * ∫ p, ∑ j : Fin 1,
        (invState (fun _ ↦ x₀) N p.2 p.1 j - x₀)
        ∂(P_loc.demandLaw ⊗ₘ
          rolloutKernel (stationarySSPolicy s_star S_star).toMulti.toCausal (fun _ ↦ x₀) N))
      rw [htr, mul_add, hdem_sum]
      linarith [h0_real, hterm_le hN1, hsmall_err]
    have hof := ENNReal.ofReal_le_ofReal hreal_tot
    rw [expectedFiniteCost_def, ENNReal.ofReal_toReal hfinN.ne,
      ENNReal.ofReal_add (add_nonneg hρ_star_nn (mul_nonneg hm hmean_nn))
        ε.coe_nonneg, ENNReal.ofReal_coe_nnreal] at hof
    exact hof
  rw [expectedInfiniteCostENN_def]
  exact Filter.limsup_le_of_le (by isBoundedDefault) hev_N

private lemma expectedInfiniteCostENN_ge_of_vanishing_discount
    {K m ρ_star μ_mean : ℝ} (hK : 0 ≤ K) (hm : 0 ≤ m) (hρ_star_nn : 0 ≤ ρ_star)
    (hmean_nn : 0 ≤ μ_mean) {r_loc : ℝ → ℝ} (hr_i : IsRegularHoldingCost r_loc)
    {ν : Measure ℝ≥0} (hν_prob : IsProbabilityMeasure ν)
    (hν_bdd_R : ∃ B' : ℝ, ∀ᵐ v : ℝ≥0 ∂ν, (v : ℝ) ≤ B')
    (hν_bdd : ∃ M₀ : ℝ≥0, ∀ᵐ v : ℝ≥0 ∂ν, v ≤ M₀)
    {β_seq : ℕ → ℝ} (hβ_seq : ∀ k, β_seq k ∈ Set.Ico 0 1)
    (h1mβ_seq : Tendsto (fun k ↦ 1 - β_seq k) atTop (𝓝 0))
    (hρ_dom : ∀ (x : ℝ) {ε : ℝ}, 0 < ε → ∀ᶠ k in atTop,
      ρ_star - ε ≤ (1 - β_seq k) * discBellmanVal K (β_seq k) (expectedHoldingCost r_loc ν) ν x)
    {M' : ℕ} (Q : InventoryProblem M') (j : Fin M')
    (hdemQ : IsIIDBoundedDemand Q.demandLaw) (hcQ_meas : Measurable Q.c)
    (hcQ : ∀ u : Fin M' → ℝ≥0, K * (if 0 < (u j : ℝ) then 1 else 0) + m * (u j : ℝ) ≤
      Q.c (∑ l, (u l : ℝ)))
    (hrQ : ∀ l, IsRegularHoldingCost (Q.r l)) (hrj : Q.r j = r_loc)
    (hνQ : Q.demandLaw.map (fun w ↦ w 0 j) = ν)
    (hmeanQ : (∫ w, (w 0 j : ℝ) ∂Q.demandLaw) = μ_mean)
    (x₀ : Fin M' → ℝ) (π : CausalPolicy M') [∀ t, IsMarkovKernel (π t)] :
    ENNReal.ofReal (ρ_star + m * μ_mean) ≤ expectedInfiniteCostENN Q π x₀ := by
  by_cases htop : expectedInfiniteCostENN Q π x₀ = ⊤
  · rw [htop]; exact le_top
  have hfin_inf : expectedInfiniteCostENN Q π x₀ < ⊤ := lt_top_iff_ne_top.mpr htop
  obtain ⟨_, _, _, BQ, hBQ⟩ := isIIDBoundedDemand_iff.mp hdemQ
  let a_stg : ℕ → ℝ≥0∞ := fun k ↦
    ∫⁻ w, ∫⁻ u,
      ENNReal.ofReal (K * (if 0 < (u (Fin.last k) j : ℝ) then 1 else 0) +
        Q.r j (invState x₀ (k + 1) u w j))
      ∂(rolloutKernel π x₀ (k + 1) w) ∂Q.demandLaw
  let A_avg : ℕ → ℝ≥0∞ := fun N ↦ (1 / (N : ℝ≥0∞)) * ∑ k ∈ Finset.range N, a_stg k
  have hρ_le_A : ENNReal.ofReal ρ_star ≤ Filter.limsup A_avg atTop := by
    by_cases hA_top : Filter.limsup A_avg atTop = ⊤
    · rw [hA_top]; exact le_top
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    set C_A : ℝ := (Filter.limsup A_avg atTop + (ε : ℝ≥0∞) / 2).toReal
    have hCA_nn : 0 ≤ C_A := ENNReal.toReal_nonneg
    have hpos2 : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 := ENNReal.half_pos (ENNReal.coe_pos.mpr hε).ne'
    have hlt_CA : Filter.limsup A_avg atTop < Filter.limsup A_avg atTop + (ε : ℝ≥0∞) / 2 := by
      simpa [add_zero] using ENNReal.add_lt_add_left hA_top hpos2
    have hCA_ne_top : Filter.limsup A_avg atTop + (ε : ℝ≥0∞) / 2 ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨hA_top, ENNReal.div_ne_top ENNReal.coe_ne_top two_ne_zero⟩
    obtain ⟨N_A, hN_A⟩ := eventually_atTop.mp (Filter.eventually_lt_of_limsup_lt hlt_CA)
    let N₀ : ℕ := max 1 N_A
    have hsum_A : ∀ N ≥ N₀, ∑ k ∈ Finset.range N, a_stg k ≤
        ENNReal.ofReal ((N : ℝ) * C_A) := fun N hN ↦ by
      have hN1 : 1 ≤ N := (le_max_left 1 N_A).trans hN
      have hNA : N_A ≤ N := (le_max_right 1 N_A).trans hN
      have hle := (hN_A N hNA).le
      dsimp only [A_avg] at hle
      have hmul := mul_le_mul_right hle (N : ℝ≥0∞)
      rw [← mul_assoc, one_div, ENNReal.mul_inv_cancel
        (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN1)) (ENNReal.natCast_ne_top N),
        one_mul] at hmul
      refine hmul.trans ?_
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast,
        ENNReal.ofReal_toReal hCA_ne_top]
    have ha_lt_top : ∀ k : ℕ, a_stg k < ⊤ := fun k ↦ by
      let N := max N₀ (k + 1)
      have hk_mem : k ∈ Finset.range N :=
        Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_right N₀ (k + 1)))
      exact ((Finset.single_le_sum (f := a_stg) (fun _ _ ↦ zero_le) hk_mem).trans
        (hsum_A N (le_max_left N₀ (k + 1)))).trans_lt ENNReal.ofReal_lt_top
    let a_real : ℕ → ℝ := fun k ↦ (a_stg k).toReal
    let S₀ : ℝ := ∑ k ∈ Finset.range N₀, a_real k
    have hS₀_nn : 0 ≤ S₀ := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
    have hpart_real : ∀ n : ℕ, (∑ k ∈ Finset.range n, a_real k) ≤ S₀ + (n : ℝ) * C_A := by
      intro n
      by_cases hn : n < N₀
      · have hsub : (∑ k ∈ Finset.range n, a_real k) ≤ S₀ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn.le)
            fun _ _ _ ↦ ENNReal.toReal_nonneg
        linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hCA_nn]
      · have hge : N₀ ≤ n := le_of_not_gt hn
        have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hsum_A n hge)
        rw [ENNReal.toReal_sum (fun k _ ↦ (ha_lt_top k).ne),
          ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg n) hCA_nn)] at hto
        linarith
    have hε2_r : (0 : ℝ) < (ε : ℝ) / 4 := by
      have : (0 : ℝ) < ε := ENNReal.coe_pos.mp (ENNReal.coe_pos.mpr hε)
      linarith
    have hev_k1 := hρ_dom (x₀ j) hε2_r
    have hev_k2 : ∀ᶠ k in atTop, (1 - β_seq k) * S₀ < (ε : ℝ) / 4 := by
      by_cases hS0_z : S₀ = 0
      · simp [hS0_z, hε2_r]
      · have hS0_pos : 0 < S₀ := lt_of_le_of_ne hS₀_nn (Ne.symm hS0_z)
        filter_upwards [Metric.tendsto_nhds.mp h1mβ_seq ((ε : ℝ) / (4 * S₀))
          (by positivity)] with k hk
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr (hβ_seq k).2.le)] at hk
        have hmul := (lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hS0_pos)).mp hk
        linarith
    obtain ⟨k₀, hk1, hk2⟩ := (hev_k1.and hev_k2).exists
    have hdisc_le : (1 - β_seq k₀) *
        discBellmanVal K (β_seq k₀) (expectedHoldingCost r_loc ν) ν (x₀ j) ≤
        (1 - β_seq k₀) * S₀ + C_A := by
      have h1m_nn : 0 ≤ 1 - β_seq k₀ := sub_nonneg.mpr (hβ_seq k₀).2.le
      have hM : ∀ M_hor : ℕ,
          bellmanVal K 0 (β_seq k₀) (fun _ ↦ expectedHoldingCost r_loc ν)
            (fun _ ↦ ν) M_hor 0 (x₀ j) ≤
            ∑ k ∈ Finset.range M_hor, (β_seq k₀) ^ k * a_real k := fun M_hor ↦ by
        have hd := disc_bellman_coord_le Q j hdemQ (hrQ j) hK (hβ_seq k₀) x₀ π M_hor
        have hLQ : expectedHoldingCost (Q.r j) (Q.demandLaw.map (fun w ↦ w 0 j)) =
            expectedHoldingCost r_loc ν := by rw [hrj, hνQ]
        change ENNReal.ofReal (bellmanVal K 0 (β_seq k₀)
            (fun _ ↦ expectedHoldingCost (Q.r j) (Q.demandLaw.map (fun w ↦ w 0 j)))
            (fun _ ↦ Q.demandLaw.map (fun w ↦ w 0 j)) M_hor 0 (x₀ j)) ≤
          ∑ k ∈ Finset.range M_hor, ENNReal.ofReal ((β_seq k₀) ^ k) * a_stg k at hd
        rw [hLQ, hνQ] at hd
        have hrhs_fin : (∑ k ∈ Finset.range M_hor,
            ENNReal.ofReal ((β_seq k₀) ^ k) * a_stg k) ≠ ⊤ :=
          ENNReal.sum_ne_top.mpr fun k _ ↦
            ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ha_lt_top k).ne
        have hto := ENNReal.toReal_mono hrhs_fin hd
        have hW_nn := bellmanVal_nonneg (Nat.zero_le M_hor) hK le_rfl
          ⟨(hβ_seq k₀).1, (hβ_seq k₀).2.le⟩
          (fun _ _ ↦ expectedHoldingCost_nonneg hr_i)
          (fun _ _ ↦ expectedHoldingCost_convexOn hr_i hν_bdd_R)
          (fun _ _ ↦ by simpa only [zero_mul, zero_add] using
            expectedHoldingCost_tendsto_cocompact hr_i hν_bdd_R)
          (fun _ _ ↦ hν_prob) (fun _ _ ↦ hν_bdd) (x₀ j)
        rw [ENNReal.toReal_ofReal hW_nn, ENNReal.toReal_sum fun k _ ↦
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ha_lt_top k).ne] at hto
        refine hto.trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (hβ_seq k₀).1 k)]
      have hsup_le : discBellmanVal K (β_seq k₀) (expectedHoldingCost r_loc ν) ν (x₀ j) ≤
          ((1 - β_seq k₀) * S₀ + C_A) / (1 - β_seq k₀) := by
        rw [discBellmanVal_def]
        refine ciSup_le fun M_hor ↦ ?_
        have h1m_pos : 0 < 1 - β_seq k₀ := sub_pos.mpr (hβ_seq k₀).2
        rw [le_div_iff₀ h1m_pos, mul_comm]
        exact (mul_le_mul_of_nonneg_left (hM M_hor) h1m_nn).trans
          (abelian_cesaro_bound hS₀_nn hCA_nn (hβ_seq k₀) hpart_real M_hor)
      have h1m_pos : 0 < 1 - β_seq k₀ := sub_pos.mpr (hβ_seq k₀).2
      rwa [le_div_iff₀ h1m_pos, mul_comm] at hsup_le
    have hρ_le_r : ρ_star ≤ C_A + (ε : ℝ) / 2 := by linarith
    have hof := ENNReal.ofReal_le_ofReal hρ_le_r
    rw [ENNReal.ofReal_add hCA_nn (by positivity), ENNReal.ofReal_toReal hCA_ne_top,
      show ENNReal.ofReal ((ε : ℝ) / 2) = (ε : ℝ≥0∞) / 2 by
        rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_ofNat],
      add_assoc, ENNReal.add_halves] at hof
    exact hof
  rcases hm.eq_or_lt with rfl | hm_pos
  · simp only [zero_mul, add_zero]
    rw [expectedInfiniteCostENN_def]
    refine hρ_le_A.trans (Filter.limsup_le_limsup (eventually_ge_atTop 1 |>.mono fun N _ ↦ ?_)
      (Filter.isCoboundedUnder_le_of_le atTop fun _ ↦ zero_le)
      (Filter.isBoundedUnder_of ⟨⊤, fun _ ↦ le_top⟩))
    have hdom := sum_coord_stage_le_expectedFiniteCostENN Q π x₀ N (S := {j}) hK le_rfl
      (fun u ↦ by simpa only [Finset.sum_singleton, zero_mul, add_zero] using hcQ u)
      (fun l z ↦ (isRegularHoldingCost_iff.mp (hrQ l)).1 z) (fun l ↦ (hrQ l).measurable)
    simp only [Finset.sum_singleton, zero_mul, add_zero] at hdom
    simpa only [A_avg, ← Fin.sum_univ_eq_sum_range] using hdom
  · have hlt_ev : ∀ᶠ N : ℕ in atTop, expectedFiniteCostENN Q π x₀ N < ⊤ := by
      have hlt : Filter.limsup (expectedFiniteCostENN Q π x₀) atTop <
          expectedInfiniteCostENN Q π x₀ + 1 := by
        rw [← expectedInfiniteCostENN_def]; exact ENNReal.lt_add_right htop one_ne_zero
      filter_upwards [Filter.eventually_lt_of_limsup_lt hlt] with N hN
      exact hN.trans (ENNReal.add_lt_top.mpr ⟨hfin_inf, ENNReal.one_lt_top⟩)
    have hcQ_lin : ∀ z ≥ 0, m * z ≤ Q.c z := fun z hz ↦ by
      let u_z : Fin M' → ℝ≥0 := fun l ↦ if l = j then Real.toNNReal z else 0
      have hsum_uz : (∑ l : Fin M', (u_z l : ℝ)) = z := by
        rw [Finset.sum_eq_single j (fun l _ hlj ↦ by simp [u_z, hlj])
          (fun h ↦ absurd (Finset.mem_univ j) h)]
        simp [u_z, Real.coe_toNNReal _ hz]
      have h1 := hcQ u_z
      rw [hsum_uz] at h1
      have huj : (u_z j : ℝ) = z := by simp [u_z, Real.coe_toNNReal _ hz]
      have hK_nn : 0 ≤ K * (if 0 < (u_z j : ℝ) then (1 : ℝ) else 0) :=
        mul_nonneg hK (by split_ifs <;> norm_num)
      rw [huj] at h1 hK_nn
      linarith
    have hterm_Q := (tendsto_expected_terminal_invState_sub_div_zero Q π x₀ j
      (fun z hz ↦ le_trans (mul_nonneg hm hz) (hcQ_lin z hz))
      (fun l z ↦ (isRegularHoldingCost_iff.mp (hrQ l)).1 z)
      (fun l ↦ (hrQ l).measurable) (hrQ j) (fun k ↦ hBQ k j) hfin_inf).const_mul m
    rw [mul_zero] at hterm_Q
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hε_r : (0 : ℝ) < ε := ENNReal.coe_pos.mp (ENNReal.coe_pos.mpr hε)
    have hev_term : ∀ᶠ N : ℕ in atTop,
        -((ε : ℝ) / 2) ≤ m * ((∫ p, (invState x₀ N p.2 p.1 j - x₀ j)
          ∂(Q.demandLaw ⊗ₘ rolloutKernel π x₀ N)) / (N : ℝ)) := by
      filter_upwards [Metric.tendsto_nhds.mp hterm_Q ((ε : ℝ) / 2) (half_pos hε_r)] with N hN
      rw [Real.dist_eq, sub_zero] at hN
      linarith [neg_abs_le (m * ((∫ p, (invState x₀ N p.2 p.1 j - x₀ j)
        ∂(Q.demandLaw ⊗ₘ rolloutKernel π x₀ N)) / (N : ℝ)))]
    have hev_split : ∀ᶠ N : ℕ in atTop,
        A_avg N + ENNReal.ofReal (m * μ_mean - (ε : ℝ) / 2) ≤
          expectedFiniteCostENN Q π x₀ N := by
      filter_upwards [eventually_ge_atTop 1, hlt_ev, hev_term] with N hN1 hfinN htermN
      let B_ord : ℝ≥0∞ := ∫⁻ p, ENNReal.ofReal ((m / (N : ℝ)) * ∑ k : Fin N, (p.2 k j : ℝ))
        ∂(Q.demandLaw ⊗ₘ rolloutKernel π x₀ N)
      have hAB_le : A_avg N + B_ord ≤ expectedFiniteCostENN Q π x₀ N := by
        let f_a : Fin N → (ℕ → Fin M' → ℝ≥0) × (Fin N → Fin M' → ℝ≥0) → ℝ≥0∞ := fun k p ↦
          ENNReal.ofReal (K * (if 0 < (p.2 k j : ℝ) then 1 else 0) +
            Q.r j (invState x₀ ((k : ℕ) + 1) (fun t ↦ p.2 (Fin.castLE k.isLt t)) p.1 j))
        have hm_fa : ∀ k : Fin N, Measurable (f_a k) := fun k ↦ by
          have hm_uk : Measurable (fun p : (ℕ → Fin M' → ℝ≥0) × (Fin N → Fin M' → ℝ≥0) ↦
              (p.2 k j : ℝ)) :=
            NNReal.continuous_coe.measurable.comp
              ((measurable_pi_apply j).comp ((measurable_pi_apply k).comp measurable_snd))
          have hm_cast : Measurable (fun (u : Fin N → Fin M' → ℝ≥0)
              (t : Fin ((k : ℕ) + 1)) ↦ u (Fin.castLE k.isLt t)) :=
            measurable_pi_iff.mpr fun t ↦ measurable_pi_apply (Fin.castLE k.isLt t)
          exact ENNReal.measurable_ofReal.comp ((measurable_const.mul (measurable_const.ite
            (measurableSet_lt measurable_const hm_uk) measurable_const)).add
            ((hrQ j).measurable.comp ((measurable_pi_apply j).comp
              ((measurable_invState_traj x₀).comp
                (measurable_fst.prodMk (hm_cast.comp measurable_snd))))))
        have ha_eq : A_avg N = ∫⁻ p, (1 / (N : ℝ≥0∞)) * ∑ k : Fin N, f_a k p
            ∂(Q.demandLaw ⊗ₘ rolloutKernel π x₀ N) := by
          have hm_sum_fa := (Finset.measurable_sum Finset.univ fun k _ ↦ hm_fa k).const_mul
            (1 / (N : ℝ≥0∞))
          rw [Measure.lintegral_compProd hm_sum_fa]
          dsimp only [A_avg]
          rw [← Fin.sum_univ_eq_sum_range]
          have hpull_k : ∀ k : Fin N, a_stg k =
              ∫⁻ w, ∫⁻ u, f_a k (w, u) ∂(rolloutKernel π x₀ N w) ∂Q.demandLaw := fun k ↦ by
            dsimp only [a_stg]
            refine lintegral_congr fun w ↦ ?_
            have hm_cast : Measurable (fun (u : Fin N → Fin M' → ℝ≥0)
                (t : Fin ((k : ℕ) + 1)) ↦ u (Fin.castLE k.isLt t)) :=
              measurable_pi_iff.mpr fun t ↦ measurable_pi_apply (Fin.castLE k.isLt t)
            have hm_v : Measurable (fun v : Fin ((k : ℕ) + 1) → Fin M' → ℝ≥0 ↦
                ENNReal.ofReal (K * (if 0 < (v (Fin.last k) j : ℝ) then 1 else 0) +
                  Q.r j (invState x₀ ((k : ℕ) + 1) v w j))) := by
              have hm_vl : Measurable (fun v : Fin ((k : ℕ) + 1) → Fin M' → ℝ≥0 ↦
                  (v (Fin.last k) j : ℝ)) :=
                NNReal.continuous_coe.measurable.comp
                  ((measurable_pi_apply j).comp (measurable_pi_apply (Fin.last k)))
              exact ENNReal.measurable_ofReal.comp ((measurable_const.mul (measurable_const.ite
                (measurableSet_lt measurable_const hm_vl) measurable_const)).add
                ((hrQ j).measurable.comp ((measurable_pi_apply j).comp
                  ((measurable_invState_pair w).comp (measurable_const.prodMk measurable_id)))))
            rw [← rolloutKernel_map_castLE_apply π x₀ k.isLt w,
              MeasureTheory.lintegral_map hm_v hm_cast]
            refine lintegral_congr fun u ↦ ?_
            dsimp only [f_a]
            simp only [show Fin.castLE k.isLt (Fin.last (k : ℕ)) = k by ext; simp]
          simp_rw [hpull_k]
          rw [← lintegral_finsetSum Finset.univ fun k _ ↦
            (hm_fa k).lintegral_kernel_prod_right',
            ← lintegral_const_mul _ (Finset.measurable_sum Finset.univ fun k _ ↦
              (hm_fa k).lintegral_kernel_prod_right')]
          refine lintegral_congr fun w ↦ ?_
          have hm_w : ∀ k : Fin N, Measurable (fun u ↦ f_a k (w, u)) := fun k ↦
            (hm_fa k).comp (measurable_const.prodMk measurable_id)
          rw [← lintegral_finsetSum Finset.univ fun k _ ↦ hm_w k,
            ← lintegral_const_mul _ (Finset.measurable_sum Finset.univ fun k _ ↦ hm_w k)]
        have hm_sum_fa := (Finset.measurable_sum Finset.univ fun k _ ↦ hm_fa k).const_mul
          (1 / (N : ℝ≥0∞))
        have hm_Q : Measurable (fun p : (ℕ → Fin M' → ℝ≥0) × (Fin N → Fin M' → ℝ≥0) ↦
            finiteAvgCostENN Q x₀ N p.2 p.1) :=
          (measurable_finiteAvgCostENN Q x₀ N hcQ_meas
            fun l ↦ (hrQ l).measurable).comp (measurable_snd.prodMk measurable_fst)
        rw [ha_eq, ← lintegral_add_left hm_sum_fa, expectedFiniteCostENN_def,
          ← Measure.lintegral_compProd hm_Q]
        refine lintegral_mono fun p ↦ ?_
        have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
        rw [finiteAvgCostENN_def, show ENNReal.ofReal ((m / (N : ℝ)) *
            ∑ k : Fin N, (p.2 k j : ℝ)) =
            (1 / (N : ℝ≥0∞)) * ∑ k : Fin N, ENNReal.ofReal (m * (p.2 k j : ℝ)) by
          rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ mul_nonneg hm (p.2 k j).coe_nonneg,
            ← Finset.mul_sum, show (1 : ℝ≥0∞) / (N : ℝ≥0∞) = ENNReal.ofReal (1 / (N : ℝ)) by
              rw [one_div, one_div, ENNReal.ofReal_inv_of_pos hN_pos, ENNReal.ofReal_natCast],
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring, ← mul_add, ← Finset.sum_add_distrib]
        refine mul_le_mul_right (Finset.sum_le_sum fun k _ ↦ ?_) _
        dsimp only [f_a]
        rw [← ENNReal.ofReal_add (add_nonneg (mul_nonneg hK (by split_ifs <;> norm_num))
          ((isRegularHoldingCost_iff.mp (hrQ j)).1 _)) (mul_nonneg hm (p.2 k j).coe_nonneg),
          stageCostENN_eq_ofReal_invState]
        have hlast : Fin.castLE k.isLt (Fin.last (k : ℕ)) = k := by ext; simp
        rw [hlast]
        refine ENNReal.ofReal_le_ofReal ?_
        have hc_k := hcQ (p.2 k)
        have hr_k : Q.r j (invState x₀ ((k : ℕ) + 1) (fun t ↦ p.2 (Fin.castLE k.isLt t))
            p.1 j) ≤ ∑ l : Fin M', Q.r l (invState x₀ ((k : ℕ) + 1)
              (fun t ↦ p.2 (Fin.castLE k.isLt t)) p.1 l) :=
          Finset.single_le_sum (fun l _ ↦ (isRegularHoldingCost_iff.mp (hrQ l)).1 _)
            (Finset.mem_univ j)
        linarith
      have hint_u : ∀ k : Fin N, Integrable
          (fun p : (ℕ → Fin M' → ℝ≥0) × (Fin N → Fin M' → ℝ≥0) ↦ (p.2 k j : ℝ))
          (Q.demandLaw ⊗ₘ rolloutKernel π x₀ N) :=
        integrable_order_of_linear_lower_bound Q π x₀ hcQ_meas
          (fun l z ↦ (isRegularHoldingCost_iff.mp (hrQ l)).1 z) (fun l ↦ (hrQ l).measurable)
          hm_pos j (fun u ↦ le_trans (le_add_of_nonneg_left
            (mul_nonneg hK (by split_ifs <;> norm_num))) (hcQ u)) hN1 hfinN
      have hint_w : ∀ k : Fin N, Integrable
          (fun p : (ℕ → Fin M' → ℝ≥0) × (Fin N → Fin M' → ℝ≥0) ↦ (p.1 (k : ℕ) j : ℝ))
          (Q.demandLaw ⊗ₘ rolloutKernel π x₀ N) := fun k ↦ by
        let μ_N := Q.demandLaw ⊗ₘ rolloutKernel π x₀ N
        have hm_wk : Measurable (fun w : ℕ → Fin M' → ℝ≥0 ↦ w (k : ℕ) j) :=
          (measurable_pi_apply j).comp (measurable_pi_apply (k : ℕ))
        refine Integrable.of_bound (NNReal.continuous_coe.measurable.comp
          (hm_wk.comp measurable_fst)).aestronglyMeasurable (max 0 BQ) ?_
        have hms : MeasurableSet {w : ℕ → Fin M' → ℝ≥0 | (w (k : ℕ) j : ℝ) ≤ BQ} :=
          measurableSet_le (NNReal.continuous_coe.measurable.comp hm_wk) measurable_const
        have hfst : μ_N.map Prod.fst = Q.demandLaw := Measure.fst_compProd Q.demandLaw _
        have hae : ∀ᵐ p ∂μ_N, (p.1 (k : ℕ) j : ℝ) ≤ BQ :=
          (ae_map_iff measurable_fst.aemeasurable hms).mp (hfst ▸ hBQ k j)
        filter_upwards [hae] with p hp
        rw [Real.norm_of_nonneg (p.1 (k : ℕ) j).coe_nonneg]
        exact hp.trans (le_max_right 0 BQ)
      have hB_eq : B_ord = ENNReal.ofReal
          (m * μ_mean + m * ((∫ p, (invState x₀ N p.2 p.1 j - x₀ j)
            ∂(Q.demandLaw ⊗ₘ rolloutKernel π x₀ N)) / (N : ℝ))) := by
        let μ_N := Q.demandLaw ⊗ₘ rolloutKernel π x₀ N
        have hint_sum_u : Integrable (fun p : (ℕ → Fin M' → ℝ≥0) × (Fin N → Fin M' → ℝ≥0) ↦
            ∑ k : Fin N, (p.2 k j : ℝ)) μ_N := by
          classical
          exact Finset.univ.induction_on (by simp) fun k s hk ih ↦ by
            simp_rw [Finset.sum_insert hk]; exact (hint_u k).add ih
        dsimp only [B_ord]
        rw [← ofReal_integral_eq_lintegral_ofReal (hint_sum_u.const_mul (m / (N : ℝ)))
          (Eventually.of_forall fun p ↦ mul_nonneg (div_nonneg hm (Nat.cast_nonneg N))
            (Finset.sum_nonneg fun k _ ↦ (p.2 k j).coe_nonneg))]
        congr 1; rw [integral_const_mul]
        have hdecomp : (fun p : (ℕ → Fin M' → ℝ≥0) × (Fin N → Fin M' → ℝ≥0) ↦
            ∑ k : Fin N, (p.2 k j : ℝ)) =
            fun p ↦ (∑ k : Fin N, (p.1 (k : ℕ) j : ℝ)) + (invState x₀ N p.2 p.1 j - x₀ j) := by
          ext p; rw [invState_apply, add_sub_cancel_left, Finset.sum_sub_distrib]; ring
        have hint_sum_w : Integrable (fun p : (ℕ → Fin M' → ℝ≥0) × (Fin N → Fin M' → ℝ≥0) ↦
            ∑ k : Fin N, (p.1 (k : ℕ) j : ℝ)) μ_N := by
          classical
          exact Finset.univ.induction_on (by simp) fun k s hk ih ↦ by
            simp_rw [Finset.sum_insert hk]; exact (hint_w k).add ih
        have hint_D : Integrable (fun p : (ℕ → Fin M' → ℝ≥0) × (Fin N → Fin M' → ℝ≥0) ↦
            invState x₀ N p.2 p.1 j - x₀ j) μ_N := by
          have hEqD : (fun p : (ℕ → Fin M' → ℝ≥0) × (Fin N → Fin M' → ℝ≥0) ↦
              invState x₀ N p.2 p.1 j - x₀ j) =
              fun p ↦ (∑ k : Fin N, (p.2 k j : ℝ)) - (∑ k : Fin N, (p.1 (k : ℕ) j : ℝ)) := by
            ext p; rw [invState_apply, add_sub_cancel_left, Finset.sum_sub_distrib]
          rw [hEqD]; exact hint_sum_u.sub hint_sum_w
        rw [hdecomp, integral_add hint_sum_w hint_D,
          MeasureTheory.integral_finsetSum Finset.univ fun k _ ↦ hint_w k]
        have hw_mean : ∀ k : Fin N, (∫ p, (p.1 (k : ℕ) j : ℝ) ∂μ_N) = μ_mean := fun k ↦ by
          have hfst : μ_N.map Prod.fst = Q.demandLaw := Measure.fst_compProd Q.demandLaw _
          have hm_wk : Measurable (fun w : ℕ → Fin M' → ℝ≥0 ↦ (w (k : ℕ) j : ℝ)) :=
            NNReal.continuous_coe.measurable.comp
              ((measurable_pi_apply j).comp (measurable_pi_apply (k : ℕ)))
          calc (∫ p, (p.1 (k : ℕ) j : ℝ) ∂μ_N)
              = ∫ w, (w (k : ℕ) j : ℝ) ∂Q.demandLaw := by
                  rw [← hfst,
                    integral_map measurable_fst.aemeasurable hm_wk.aestronglyMeasurable]
            _ = ∫ w, (w 0 j : ℝ) ∂Q.demandLaw :=
                  ((hdemQ.identDistrib (k : ℕ) j).comp
                    NNReal.continuous_coe.measurable).integral_eq
            _ = μ_mean := hmeanQ
        rw [Finset.sum_congr rfl fun k _ ↦ hw_mean k,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN1)
        field_simp [hN_ne]; rfl
      have hB_ge : ENNReal.ofReal (m * μ_mean - (ε : ℝ) / 2) ≤ B_ord := by
        rw [hB_eq]; exact ENNReal.ofReal_le_ofReal (by linarith)
      exact (add_le_add le_rfl hB_ge).trans hAB_le
    set c_const := ENNReal.ofReal (m * μ_mean - (ε : ℝ) / 2)
    have hls_sum : Filter.limsup A_avg atTop + c_const ≤
        Filter.limsup (fun N ↦ A_avg N + c_const) atTop := by
      by_cases htop_sum : Filter.limsup (fun N ↦ A_avg N + c_const) atTop = ⊤
      · rw [htop_sum]; exact le_top
      · refine ENNReal.le_of_forall_pos_le_add fun δ_e hδ_e _ ↦ ?_
        have hpos_d : (0 : ℝ≥0∞) < δ_e := ENNReal.coe_pos.mpr hδ_e
        have hlt_L : Filter.limsup (fun N ↦ A_avg N + c_const) atTop <
            Filter.limsup (fun N ↦ A_avg N + c_const) atTop + δ_e := by
          simpa [add_zero] using ENNReal.add_lt_add_left htop_sum hpos_d
        have hev_L := Filter.eventually_lt_of_limsup_lt hlt_L
        obtain ⟨N₀_L, hN₀_L⟩ := hev_L.exists
        have hc_le_L : c_const ≤ Filter.limsup (fun N ↦ A_avg N + c_const) atTop + δ_e :=
          le_add_self.trans hN₀_L.le
        have hls_A : Filter.limsup A_avg atTop ≤
            (Filter.limsup (fun N ↦ A_avg N + c_const) atTop + δ_e) - c_const :=
          Filter.limsup_le_of_le (by isBoundedDefault) (hev_L.mono fun _ hN ↦
            ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top hN.le)
        calc Filter.limsup A_avg atTop + c_const
            ≤ ((Filter.limsup (fun N ↦ A_avg N + c_const) atTop + δ_e) - c_const) +
                c_const := add_le_add hls_A le_rfl
          _ = Filter.limsup (fun N ↦ A_avg N + c_const) atTop + δ_e :=
                tsub_add_cancel_of_le hc_le_L
    have hls_le : Filter.limsup (fun N ↦ A_avg N + c_const) atTop ≤
        expectedInfiniteCostENN Q π x₀ := by
      rw [expectedInfiniteCostENN_def]
      exact Filter.limsup_le_limsup hev_split
        (Filter.isCoboundedUnder_le_of_le atTop fun _ ↦ zero_le)
        (Filter.isBoundedUnder_of ⟨⊤, fun _ ↦ le_top⟩)
    have h1 : ENNReal.ofReal ρ_star + c_const ≤ expectedInfiniteCostENN Q π x₀ :=
      (add_le_add hρ_le_A le_rfl).trans (hls_sum.trans hls_le)
    calc ENNReal.ofReal (ρ_star + m * μ_mean)
        = ENNReal.ofReal ρ_star + ENNReal.ofReal (m * μ_mean) :=
          ENNReal.ofReal_add hρ_star_nn (mul_nonneg hm hmean_nn)
      _ ≤ ENNReal.ofReal ρ_star + (c_const + ENNReal.ofReal ((ε : ℝ) / 2)) := by
          refine add_le_add le_rfl ?_
          dsimp only [c_const]
          by_cases hnn : 0 ≤ m * μ_mean - (ε : ℝ) / 2
          · rw [← ENNReal.ofReal_add hnn (by positivity)]
            exact ENNReal.ofReal_le_ofReal (by linarith)
          · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hnn), zero_add]
            exact ENNReal.ofReal_le_ofReal (by linarith [mul_nonneg hm hmean_nn])
      _ = (ENNReal.ofReal ρ_star + c_const) + ENNReal.ofReal ((ε : ℝ) / 2) := by ac_rfl
      _ ≤ expectedInfiniteCostENN Q π x₀ + (ε : ℝ≥0∞) := by
          refine add_le_add h1 ?_
          exact (ENNReal.ofReal_le_ofReal (by linarith : (ε : ℝ) / 2 ≤ (ε : ℝ))).trans_eq
            ENNReal.ofReal_coe_nnreal

/-- Infinite-horizon average-cost stationary `(s, S)` optimality and multi-location coordinate
lower bound: for any `M`-location problem `P` with i.i.d. bounded demands, regular holding cost at
location `i`, `0 ≤ K`, and `0 ≤ m`, there exist initial-state-free thresholds `s ≤ S` such that
`(stationarySSPolicy s S).toMulti.toCausal` uniformly minimizes `expectedInfiniteCostENN` on
`P.loc i` with ordering cost `K * 1_{z > 0} + m * z` across all initial states `x₀ : ℝ`, and
lower-bounds `expectedInfiniteCostENN Q π x₀` for every `M`-location problem `Q` with regular
holding costs whose ordering cost dominates location `i`'s fixed-plus-linear ordering cost. -/
theorem exists_infinite_optimal_stationarySSPolicy {M : ℕ} (P : InventoryProblem M) (i : Fin M)
    (hdem : IsIIDBoundedDemand P.demandLaw) (hr_i : IsRegularHoldingCost (P.r i))
    {K m : ℝ} (hK : 0 ≤ K) (hm : 0 ≤ m) :
    let P_loc : InventoryProblem 1 :=
      { P.loc i with c := fun z ↦ K * (if 0 < z then 1 else 0) + m * z }
    ∃ s S : ℝ, s ≤ S ∧
      (∀ (x₀ : ℝ) (π' : CausalPolicy 1) [∀ t, IsMarkovKernel (π' t)],
        expectedInfiniteCostENN P_loc (stationarySSPolicy s S).toMulti.toCausal (fun _ ↦ x₀) ≤
          expectedInfiniteCostENN P_loc π' (fun _ ↦ x₀)) ∧
      (∀ (Q : InventoryProblem M),
        Measurable Q.c →
        (∀ u : Fin M → ℝ≥0, K * (if 0 < (u i : ℝ) then 1 else 0) + m * (u i : ℝ) ≤
          Q.c (∑ j, (u j : ℝ))) →
        (∀ j, IsRegularHoldingCost (Q.r j)) →
        Q.r i = P.r i → Q.demandLaw = P.demandLaw →
        ∀ (x₀ : Fin M → ℝ) (π : CausalPolicy M) [∀ t, IsMarkovKernel (π t)],
          expectedInfiniteCostENN P_loc (stationarySSPolicy s S).toMulti.toCausal
              (fun _ ↦ x₀ i) ≤
            expectedInfiniteCostENN Q π x₀) := by
  intro P_loc
  obtain ⟨hprob, _, hident, B_iid, hB_iid⟩ := isIIDBoundedDemand_iff.mp hdem
  have hm_proj : Measurable (fun (w : ℕ → Fin M → ℝ≥0) (k : ℕ) (_ : Fin 1) ↦ w k i) :=
    measurable_pi_iff.mpr fun k ↦ measurable_pi_iff.mpr fun _ ↦
      (measurable_pi_apply i).comp (measurable_pi_apply k)
  have hd_loc : P_loc.demandLaw = (P.loc i).demandLaw := rfl
  have hr_loc : ∀ j, P_loc.r j = P.r i := fun j ↦ by
    change (P.loc i).r j = P.r i; exact congrFun (InventoryProblem.loc_r P i) j
  have hdem_loc : IsIIDBoundedDemand P_loc.demandLaw := by
    rw [hd_loc]; exact isIIDBoundedDemand_loc P i hdem
  have : IsProbabilityMeasure P_loc.demandLaw := (isIIDBoundedDemand_iff.mp hdem_loc).1
  have hm_ev0 : Measurable (fun w' : ℕ → Fin 1 → ℝ≥0 ↦ w' 0 0) :=
    (measurable_pi_apply (0 : Fin 1)).comp (measurable_pi_apply 0)
  have hν_eq : P_loc.demandLaw.map (fun w' ↦ w' 0 0) = P.demandLaw.map (fun w ↦ w 0 i) := by
    rw [hd_loc, InventoryProblem.loc_demandLaw, Measure.map_map hm_ev0 hm_proj]
    rfl
  by_cases hmean0 : (∫ w, (w 0 i : ℝ) ∂P.demandLaw) = 0
  · obtain ⟨S_min, hS_min⟩ :=
      hr_i.continuous.exists_forall_le (isRegularHoldingCost_iff.mp hr_i).2.2
    have hpol_eq : (stationarySSPolicy S_min S_min).toMulti =
        decoupledStationaryBaseStockPolicy (fun _ : Fin 1 ↦ S_min) := by
      ext1 k; ext1 x
      rw [stationarySSPolicy_def, sSPolicy_toMulti_eq_deterministic,
        decoupledStationaryBaseStockPolicy_def]
      have hdec : decoupledPolicy (fun _ : Fin 1 ↦ stationaryBaseStockPolicy S_min) =
          decoupledBaseStockPolicy (fun _ _ ↦ S_min) := by
        rw [decoupledBaseStockPolicy_def]; simp_rw [stationaryBaseStockPolicy_def]
      rw [hdec, decoupledBaseStockPolicy_eq_deterministic]
      simp only [deterministicMarkovPolicy_apply, sSFeedback_self]
      congr 1; ext j; rw [Subsingleton.elim j 0]
    have hcost_Smin : ∀ x₀ : ℝ,
        expectedInfiniteCostENN P_loc (stationarySSPolicy S_min S_min).toMulti.toCausal
          (fun _ ↦ x₀) = ENNReal.ofReal (P.r i (max x₀ S_min)) := fun x₀ ↦ by
      have hcongr : expectedInfiniteCostENN P_loc
          (stationarySSPolicy S_min S_min).toMulti.toCausal (fun _ ↦ x₀) =
          expectedInfiniteCostENN P_loc
            (decoupledStationaryBaseStockPolicy (fun _ : Fin 1 ↦ S_min)).toCausal (fun _ ↦ x₀) :=
        expectedInfiniteCostENN_congr_pol P_loc (congrArg MarkovPolicy.toCausal hpol_eq) _
      rw [hcongr, expectedInfiniteCostENN_decoupledStationaryBaseStock_eq P_loc (fun _ ↦ x₀)
        (fun _ ↦ S_min) (isRegularOrderingCost_fixedPlusLinear hK hm)
        (fun j ↦ by rw [hr_loc j]; exact hr_i) hdem_loc]
      congr 1
      rw [stationaryBaseStockLimit_def, Fin.sum_univ_one]
      have hm_evR : Measurable (fun w' : ℕ → Fin 1 → ℝ≥0 ↦ (w' 0 0 : ℝ)) :=
        NNReal.continuous_coe.measurable.comp hm_ev0
      have hint_eq : (∫ w', (w' 0 0 : ℝ) ∂P_loc.demandLaw) = 0 := by
        rw [hd_loc, InventoryProblem.loc_demandLaw,
          integral_map hm_proj.aemeasurable hm_evR.aestronglyMeasurable]
        exact hmean0
      have hae0 := ae_zero_demand_of_mean_zero_iid hdem_loc 0 hint_eq
      have hord0 : (∫ w', P_loc.c (w' 0 0 : ℝ) ∂P_loc.demandLaw) = 0 := by
        have hae_c : (fun w' : ℕ → Fin 1 → ℝ≥0 ↦ P_loc.c (w' 0 0 : ℝ)) =ᵐ[P_loc.demandLaw]
            fun _ ↦ (0 : ℝ) := by
          filter_upwards [hae0] with w' hw'
          simp [P_loc, hw' 0]
        rw [integral_congr_ae hae_c]
        simp
      simp [hord0, hint_eq, hr_loc 0]
    have hlow_gen : ∀ {M' : ℕ} (Q : InventoryProblem M') (j : Fin M')
        (hdemQ : IsIIDBoundedDemand Q.demandLaw)
        (hcQ_nn : ∀ u : Fin M' → ℝ≥0, 0 ≤ Q.c (∑ l, (u l : ℝ)))
        (hrQ_nn : ∀ l z, 0 ≤ Q.r l z) (hrQ_meas : ∀ l, Measurable (Q.r l))
        (hrj : Q.r j = P.r i) (h0Q : (∫ w, (w 0 j : ℝ) ∂Q.demandLaw) = 0)
        (x₀ : Fin M' → ℝ) (π : CausalPolicy M') [∀ t, IsMarkovKernel (π t)],
        ENNReal.ofReal (P.r i (max (x₀ j) S_min)) ≤ expectedInfiniteCostENN Q π x₀ := by
      intro M' Q j hdemQ hcQ_nn hrQ_nn hrQ_meas hrj h0Q x₀ π _
      have hae0 := ae_zero_demand_of_mean_zero_iid hdemQ j h0Q
      have hfin_ge : ∀ N ≥ 1,
          ENNReal.ofReal (P.r i (max (x₀ j) S_min)) ≤ expectedFiniteCostENN Q π x₀ N := by
        intro N hN
        have hstep : ∀ k : Fin N, ENNReal.ofReal (P.r i (max (x₀ j) S_min)) ≤
            ∫⁻ w, ∫⁻ u, ENNReal.ofReal (0 * (if 0 < (u (Fin.last k) j : ℝ) then 1 else 0) +
              0 * (u (Fin.last k) j : ℝ) + Q.r j (invState x₀ ((k : ℕ) + 1) u w j))
              ∂(rolloutKernel π x₀ ((k : ℕ) + 1) w) ∂Q.demandLaw := fun k ↦ by
          have hae_w : ∀ᵐ w ∂Q.demandLaw, ENNReal.ofReal (P.r i (max (x₀ j) S_min)) ≤
              ∫⁻ u, ENNReal.ofReal (0 * (if 0 < (u (Fin.last k) j : ℝ) then 1 else 0) +
                0 * (u (Fin.last k) j : ℝ) + Q.r j (invState x₀ ((k : ℕ) + 1) u w j))
                ∂(rolloutKernel π x₀ ((k : ℕ) + 1) w) := by
            filter_upwards [hae0] with w hw
            calc ENNReal.ofReal (P.r i (max (x₀ j) S_min))
                = ∫⁻ _u, ENNReal.ofReal (P.r i (max (x₀ j) S_min))
                    ∂(rolloutKernel π x₀ ((k : ℕ) + 1) w) := by simp
              _ ≤ _ := lintegral_mono fun u ↦ ENNReal.ofReal_le_ofReal <| by
                    simp only [zero_mul, zero_add, hrj]
                    refine convex_min_le_on_Ici hr_i hS_min (x₀ j) _ ?_
                    rw [invState_apply]
                    have hsum_nn : 0 ≤ ∑ t : Fin ((k : ℕ) + 1),
                        ((u t j : ℝ) - (w t j : ℝ)) :=
                      Finset.sum_nonneg fun t _ ↦ by simp [hw t]
                    linarith
          have : IsProbabilityMeasure Q.demandLaw := (isIIDBoundedDemand_iff.mp hdemQ).1
          calc ENNReal.ofReal (P.r i (max (x₀ j) S_min))
              = ∫⁻ _w, ENNReal.ofReal (P.r i (max (x₀ j) S_min)) ∂Q.demandLaw := by simp
            _ ≤ _ := lintegral_mono_ae hae_w
        have hdom := sum_coord_stage_le_expectedFiniteCostENN Q π x₀ N (S := {j}) le_rfl le_rfl
          (fun u ↦ by simpa using hcQ_nn u) hrQ_nn hrQ_meas
        simp only [Finset.sum_singleton] at hdom
        have hN_ne0 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
        calc ENNReal.ofReal (P.r i (max (x₀ j) S_min))
            = (1 / (N : ℝ≥0∞)) * ∑ _k : Fin N, ENNReal.ofReal (P.r i (max (x₀ j) S_min)) := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                  ← mul_assoc, one_div, ENNReal.inv_mul_cancel hN_ne0 (ENNReal.natCast_ne_top N),
                  one_mul]
          _ ≤ (1 / (N : ℝ≥0∞)) * ∑ k : Fin N, _ :=
                mul_le_mul_right (Finset.sum_le_sum fun k _ ↦ hstep k) _
          _ ≤ expectedFiniteCostENN Q π x₀ N := hdom
      rw [expectedInfiniteCostENN_def]
      exact Filter.le_limsup_of_frequently_le (eventually_ge_atTop 1 |>.mono hfin_ge).frequently
        (by isBoundedDefault)
    refine ⟨S_min, S_min, le_rfl, fun x₀ π' _ ↦ ?_,
      fun Q _ hc_Q hr_Q hri_eq hd_eq x₀ π _ ↦ ?_⟩
    · rw [hcost_Smin x₀]
      have hm_evR : Measurable (fun w' : ℕ → Fin 1 → ℝ≥0 ↦ (w' 0 0 : ℝ)) :=
        NNReal.continuous_coe.measurable.comp hm_ev0
      have hint_eq : (∫ w', (w' 0 0 : ℝ) ∂P_loc.demandLaw) = 0 := by
        rw [hd_loc, InventoryProblem.loc_demandLaw,
          integral_map hm_proj.aemeasurable hm_evR.aestronglyMeasurable]
        exact hmean0
      exact hlow_gen P_loc 0 hdem_loc
        (fun u ↦ by
          dsimp only [P_loc]
          exact add_nonneg (mul_nonneg hK (by split_ifs <;> norm_num))
            (mul_nonneg hm (Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _)))
        (fun l z ↦ by rw [hr_loc l]; exact (isRegularHoldingCost_iff.mp hr_i).1 z)
        (fun l ↦ by rw [hr_loc l]; exact hr_i.measurable)
        (hr_loc 0) hint_eq (fun _ ↦ x₀) π'
    · rw [hcost_Smin (x₀ i)]
      exact hlow_gen Q i (hd_eq ▸ hdem)
        (fun u ↦ le_trans (add_nonneg (mul_nonneg hK (by split_ifs <;> norm_num))
          (mul_nonneg hm (u i).coe_nonneg)) (hc_Q u))
        (fun l z ↦ (isRegularHoldingCost_iff.mp (hr_Q l)).1 z)
        (fun l ↦ (hr_Q l).measurable) hri_eq (by rw [hd_eq]; exact hmean0) x₀ π
  · have hm0 : Measurable (fun w : ℕ → Fin M → ℝ≥0 ↦ w 0 i) :=
      (measurable_pi_apply i).comp (measurable_pi_apply 0)
    set ν := P.demandLaw.map (fun w ↦ w 0 i)
    have hν_prob : IsProbabilityMeasure ν :=
      (Measure.isProbabilityMeasure_map_iff hm0.aemeasurable).mpr hprob
    obtain ⟨hν_bdd_R, hν_bdd⟩ := marginal_demand_ae_bdd P.demandLaw i (hB_iid 0 i)
    have hmean_pos_P : 0 < ∫ w, (w 0 i : ℝ) ∂P.demandLaw :=
      lt_of_le_of_ne (integral_nonneg fun w ↦ (w 0 i).coe_nonneg) (Ne.symm hmean0)
    have hmean_pos_ν : 0 < ∫ v : ℝ≥0, (v : ℝ) ∂ν := by
      rw [integral_map hm0.aemeasurable NNReal.continuous_coe.measurable.aestronglyMeasurable]
      exact hmean_pos_P
    obtain ⟨s_star, S_star, ρ_star, hInf, β_seq, hsS_star, hρ_star_nn, hm_hInf, hhInf_lt_top,
      hsuper, hβ_seq, h1mβ_seq, hρ_dom⟩ :=
      vanishing_discount_sS_envelope hK hr_i hν_bdd_R hν_bdd hmean_pos_ν
    let μ_mean : ℝ := ∫ w, (w 0 i : ℝ) ∂P.demandLaw
    have hm_evR : Measurable (fun w' : ℕ → Fin 1 → ℝ≥0 ↦ (w' 0 0 : ℝ)) :=
      NNReal.continuous_coe.measurable.comp hm_ev0
    have hmean_loc : (∫ w', (w' 0 0 : ℝ) ∂P_loc.demandLaw) = μ_mean := by
      rw [hd_loc, InventoryProblem.loc_demandLaw,
        integral_map hm_proj.aemeasurable hm_evR.aestronglyMeasurable]
    have hB_loc_iid : ∀ j : ℕ, ∀ᵐ w' ∂P_loc.demandLaw, (w' j 0 : ℝ) ≤ B_iid := fun j ↦ by
      have hms : MeasurableSet {w' : ℕ → Fin 1 → ℝ≥0 | (w' j 0 : ℝ) ≤ B_iid} :=
        measurableSet_le (NNReal.continuous_coe.measurable.comp
          ((measurable_pi_apply (0 : Fin 1)).comp (measurable_pi_apply j))) measurable_const
      rw [hd_loc, InventoryProblem.loc_demandLaw]
      exact (ae_map_iff hm_proj.aemeasurable hms).mpr (hB_iid j i)
    have hsuper_loc : ∀ x : ℝ,
        let y := if x < s_star then S_star else x
        ENNReal.ofReal ((if x < y then K else 0) +
            expectedHoldingCost (P_loc.r 0) (P_loc.demandLaw.map (fun w' ↦ w' 0 0)) y) +
            ∫⁻ v : ℝ≥0, hInf (y - (v : ℝ)) ∂(P_loc.demandLaw.map (fun w' ↦ w' 0 0)) ≤
          ENNReal.ofReal ρ_star + hInf x := by
      simpa only [hr_loc 0, hν_eq] using hsuper
    have hupper_sS : ∀ x₀ : ℝ,
        expectedInfiniteCostENN P_loc (stationarySSPolicy s_star S_star).toMulti.toCausal
          (fun _ ↦ x₀) ≤ ENNReal.ofReal (ρ_star + m * μ_mean) :=
      expectedInfiniteCostENN_stationarySS_le_of_superharmonic P_loc hdem_loc
        (by rw [hr_loc 0]; exact hr_i) hK hm hsS_star hρ_star_nn hmean_pos_P.le hm_hInf
        hhInf_lt_top rfl hB_loc_iid hmean_loc hsuper_loc
    refine ⟨s_star, S_star, hsS_star, fun x₀ π' _ ↦ ?_,
      fun Q hcQ_meas hcQ hrQ hri_eq hd_eq x₀ π _ ↦ ?_⟩
    · refine (hupper_sS x₀).trans ?_
      have hc_loc_meas : Measurable P_loc.c :=
        (isRegularOrderingCost_iff.mp (isRegularOrderingCost_fixedPlusLinear hK hm)).2.1
      exact expectedInfiniteCostENN_ge_of_vanishing_discount hK hm hρ_star_nn hmean_pos_P.le
        hr_i hν_prob hν_bdd_R hν_bdd hβ_seq h1mβ_seq hρ_dom P_loc 0 hdem_loc hc_loc_meas
        (fun u ↦ by simp [P_loc]) (fun l ↦ by rw [hr_loc l]; exact hr_i) (hr_loc 0)
        hν_eq hmean_loc (fun _ ↦ x₀) π'
    · refine (hupper_sS (x₀ i)).trans ?_
      exact expectedInfiniteCostENN_ge_of_vanishing_discount hK hm hρ_star_nn hmean_pos_P.le
        hr_i hν_prob hν_bdd_R hν_bdd hβ_seq h1mβ_seq hρ_dom Q i (hd_eq ▸ hdem) hcQ_meas
        hcQ hrQ hri_eq (by rw [hd_eq]) (by rw [hd_eq]) x₀ π

/-- Non-vacuity witness: the two-location i.i.d. Bernoulli problem with fixed-plus-linear ordering
cost `c(z) = 1_{z > 0} + 2z` and quadratic holding/backorder cost `r_i(z) = z^2` admits stationary
`(s, S)` single-location policies with finite optimal cost that lower-bound the two-location optimal
cost at every initial state. -/
theorem twoLocationBernoulli_sS_optimal_witness (i : Fin 2) :
    let P_prob : InventoryProblem 2 :=
      { twoLocationBernoulliProblem with
        c := fun z ↦ (1 : ℝ) * (if 0 < z then 1 else 0) + 2 * z }
    let P_loc : InventoryProblem 1 :=
      { P_prob.loc i with
        c := fun z ↦ (1 : ℝ) * (if 0 < z then 1 else 0) + 2 * z }
    ∃ s S : ℝ, s ≤ S ∧
      expectedInfiniteCostENN P_loc (stationarySSPolicy s S).toMulti.toCausal 0 < ⊤ ∧
      ∀ (x₀ : Fin 2 → ℝ) (π : CausalPolicy 2) [∀ t, IsMarkovKernel (π t)],
        expectedInfiniteCostENN P_loc (stationarySSPolicy s S).toMulti.toCausal
            (fun _ ↦ x₀ i) ≤
          expectedInfiniteCostENN P_prob π x₀ := by
  intro P_prob P_loc
  obtain ⟨_, hr, hiid, _, _⟩ := twoLocationBernoulliProblem_regular
  obtain ⟨s, S, hsS, hopt1, hlow⟩ := exists_infinite_optimal_stationarySSPolicy
    P_prob i hiid (hr i) zero_le_one zero_le_two
  have hc_prob : IsRegularOrderingCost P_prob.c :=
    isRegularOrderingCost_fixedPlusLinear zero_le_one zero_le_two
  have hc_loc_reg : IsRegularOrderingCost P_loc.c :=
    isRegularOrderingCost_fixedPlusLinear zero_le_one zero_le_two
  have hdem_loc : IsIIDBoundedDemand P_loc.demandLaw :=
    isIIDBoundedDemand_loc P_prob i hiid
  have hr_loc : ∀ j, IsRegularHoldingCost (P_loc.r j) := fun j ↦ by
    change IsRegularHoldingCost ((P_prob.loc i).r j)
    rw [congrFun (InventoryProblem.loc_r P_prob i) j]
    exact hr i
  have hfin : expectedInfiniteCostENN P_loc (stationarySSPolicy s S).toMulti.toCausal 0 < ⊤ := by
    have h0_eq : (0 : Fin 1 → ℝ) = fun _ ↦ (0 : ℝ) := rfl
    rw [h0_eq]
    refine (hopt1 0 (decoupledStationaryBaseStockPolicy (0 : Fin 1 → ℝ)).toCausal).trans_lt ?_
    rw [expectedInfiniteCostENN_decoupledStationaryBaseStock_eq P_loc (fun _ ↦ 0) 0
      hc_loc_reg hr_loc hdem_loc]
    exact ENNReal.ofReal_lt_top
  refine ⟨s, S, hsS, hfin, fun x₀ π _ ↦ hlow P_prob
    (isRegularOrderingCost_iff.mp hc_prob).2.1 ?_ hr rfl rfl x₀ π⟩
  intro u
  dsimp only [P_prob]
  have hu_le : (u i : ℝ) ≤ ∑ j : Fin 2, (u j : ℝ) :=
    Finset.single_le_sum (fun _ _ ↦ NNReal.coe_nonneg _) (Finset.mem_univ i)
  have hif_le : (if 0 < (u i : ℝ) then (1 : ℝ) else 0) ≤
      if 0 < ∑ j : Fin 2, (u j : ℝ) then 1 else 0 := by
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; linarith
    · exact zero_le_one
    · exact le_rfl
  linarith

end InfiniteHorizonSS

end Optimization.InventoryControl
