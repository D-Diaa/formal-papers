module

public import PaperLib.Optimization.InventoryControl.BellmanOptimality

import Mathlib.Order.Filter.ENNReal

/-!
# Stochastic Inventory Control: Infinite-Horizon Linear Base-Stock Optimality

Infinite-horizon long-run average-cost stationary base-stock optimality under linear ordering
costs `c(z) = m * z` (`0 ≤ m`) and i.i.d. bounded demands, together with integrable order bounds
under finite stage cost and a two-location Bernoulli witness.

## Main declarations

- `Optimization.InventoryControl.integrable_order_of_linear_lower_bound`: integrability of
  per-period coordinates `u k j` on `demandLaw ⊗ₘ rolloutKernel π x₀ N` whenever finite-horizon
  cost is finite and `c(∑ l, u l) ≥ m * u j` (`0 < m`).
- `Optimization.InventoryControl.exists_infinite_optimal_decoupledStationaryBaseStock`: existence
  of a single initial-state-free stationary target vector `S : Fin M → ℝ` simultaneously
  optimizing every single-location projection `P.loc i` and the coupled `M`-location problem `P`
  across all initial states `x₀` and all causal Markov policies `π`.
- `Optimization.InventoryControl.twoLocationBernoulli_linear_optimal_witness`: finite-cost
  optimality witness on the two-location Bernoulli problem.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace Optimization.InventoryControl

section LinearOptimality

private lemma expectedInfiniteCostENN_congr_pol {M : ℕ} (P : InventoryProblem M)
    {π₁ π₂ : CausalPolicy M} [∀ t, IsMarkovKernel (π₁ t)] [∀ t, IsMarkovKernel (π₂ t)]
    (h : π₁ = π₂) (x₀ : Fin M → ℝ) :
    expectedInfiniteCostENN P π₁ x₀ = expectedInfiniteCostENN P π₂ x₀ := by
  subst h; rfl

private lemma integrable_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b t hb ih =>
    simp_rw [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Convexity monotonicity above a global minimizer: if `s_min` globally minimizes a regular
holding cost `r` on `ℝ`, then `r (max x₀ s_min) ≤ r y` for all `y ≥ x₀`. -/
lemma convex_min_le_on_Ici {r : ℝ → ℝ} (hr : IsRegularHoldingCost r)
    {s_min : ℝ} (hmin : ∀ y, r s_min ≤ r y) (x₀ y : ℝ) (hy : x₀ ≤ y) :
    r (max x₀ s_min) ≤ r y := by
  rcases le_or_gt x₀ s_min with hx | hx
  · rw [max_eq_right hx]; exact hmin y
  · rw [max_eq_left hx.le]
    rcases eq_or_lt_of_le hy with rfl | hxy
    · exact le_rfl
    · have hconv := (isRegularHoldingCost_iff.mp hr).2.1
      have hsec := hconv.secant_mono_aux1 (Set.mem_univ s_min) (Set.mem_univ y) hx hxy
      have h1 : (y - x₀) * r s_min ≤ (y - x₀) * r y :=
        mul_le_mul_of_nonneg_left (hmin y) (by linarith)
      have h2 : (y - s_min) * r x₀ ≤ (y - s_min) * r y := by linarith
      exact le_of_mul_le_mul_left h2 (by linarith)

/-- Under i.i.d. bounded demands, vanishing period-`0` mean at location `i` implies `w k i = 0`
almost surely for all `k : ℕ`. -/
lemma ae_zero_demand_of_mean_zero_iid {M : ℕ} {μ : Measure (ℕ → Fin M → ℝ≥0)}
    (hdem : IsIIDBoundedDemand μ) (i : Fin M) (h0 : ∫ w, (w 0 i : ℝ) ∂μ = 0) :
    ∀ᵐ w ∂μ, ∀ k : ℕ, w k i = 0 := by
  obtain ⟨_, _, hident, B, hB⟩ := isIIDBoundedDemand_iff.mp hdem
  have hm0 : Measurable (fun w : ℕ → Fin M → ℝ≥0 ↦ w 0 i) :=
    (measurable_pi_apply i).comp (measurable_pi_apply 0)
  have hint0 : Integrable (fun w : ℕ → Fin M → ℝ≥0 ↦ (w 0 i : ℝ)) μ := by
    refine Integrable.of_bound (NNReal.continuous_coe.measurable.comp hm0).aestronglyMeasurable
      (max 0 B) ?_
    filter_upwards [hB 0 i] with w hw
    rw [Real.norm_of_nonneg (w 0 i).coe_nonneg]
    exact hw.trans (le_max_right 0 B)
  have hae0 : (fun w : ℕ → Fin M → ℝ≥0 ↦ (w 0 i : ℝ)) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun w ↦ (w 0 i).coe_nonneg) hint0).mp h0
  refine ae_all_iff.mpr fun k ↦ ?_
  have hmk : Measurable (fun w : ℕ → Fin M → ℝ≥0 ↦ w k i) :=
    (measurable_pi_apply i).comp (measurable_pi_apply k)
  have hms : MeasurableSet ({x : ℝ≥0 | x = 0} : Set ℝ≥0) := measurableSet_singleton 0
  have h0_eq : ∀ᵐ x ∂(μ.map (fun w ↦ w 0 i)), x = 0 := by
    refine (ae_map_iff hm0.aemeasurable hms).mpr ?_
    filter_upwards [hae0] with w hw using NNReal.coe_eq_zero.mp hw
  have hk_eq : ∀ᵐ x ∂(μ.map (fun w ↦ w k i)), x = 0 := by rwa [hident k i]
  exact (ae_map_iff hmk.aemeasurable hms).mp hk_eq

/-- Whenever `Q.c (∑ l, u l) ≥ m * u j` with `0 < m` and `expectedFiniteCostENN Q π x₀ N < ⊤`,
every stage order `p.2 k j` is integrable on `Q.demandLaw ⊗ₘ rolloutKernel π x₀ N`. -/
lemma integrable_order_of_linear_lower_bound {M : ℕ} (Q : InventoryProblem M)
    (π : CausalPolicy M) [∀ t, IsMarkovKernel (π t)] (x₀ : Fin M → ℝ)
    (hc_meas : Measurable Q.c) (hr_nn : ∀ l z, 0 ≤ Q.r l z) (hr_meas : ∀ l, Measurable (Q.r l))
    [SFinite Q.demandLaw] {m : ℝ} (hm : 0 < m) (j : Fin M)
    (hc_ge : ∀ u : Fin M → ℝ≥0, m * (u j : ℝ) ≤ Q.c (∑ l, (u l : ℝ)))
    {N : ℕ} (hN : 0 < N) (hfin : expectedFiniteCostENN Q π x₀ N < ⊤) (k : Fin N) :
    Integrable (fun p : (ℕ → Fin M → ℝ≥0) × (Fin N → Fin M → ℝ≥0) ↦ (p.2 k j : ℝ))
      (Q.demandLaw ⊗ₘ rolloutKernel π x₀ N) := by
  let μ := Q.demandLaw ⊗ₘ rolloutKernel π x₀ N
  have hm_u : Measurable (fun p : (ℕ → Fin M → ℝ≥0) × (Fin N → Fin M → ℝ≥0) ↦ (p.2 k j : ℝ)) :=
    NNReal.continuous_coe.measurable.comp
      ((measurable_pi_apply j).comp ((measurable_pi_apply k).comp measurable_snd))
  refine ⟨hm_u.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun p ↦ (p.2 k j).coe_nonneg)]
  have hm_avg : Measurable (fun p : (ℕ → Fin M → ℝ≥0) × (Fin N → Fin M → ℝ≥0) ↦
      finiteAvgCostENN Q x₀ N p.2 p.1) :=
    (measurable_finiteAvgCostENN Q x₀ N hc_meas hr_meas).comp measurable_swap
  have hpt : ∀ p : (ℕ → Fin M → ℝ≥0) × (Fin N → Fin M → ℝ≥0),
      ENNReal.ofReal (p.2 k j : ℝ) ≤
        ENNReal.ofReal ((N : ℝ) / m) * finiteAvgCostENN Q x₀ N p.2 p.1 := fun p ↦ by
    have h1 : m * (p.2 k j : ℝ) ≤ Q.c (∑ l, (p.2 k l : ℝ)) := hc_ge (p.2 k)
    have h2 : ENNReal.ofReal (m * (p.2 k j : ℝ)) ≤
        stageCostENN Q x₀ k (fun t ↦ p.2 (Fin.castLE k.isLt t)) p.1 := by
      rw [stageCostENN_eq_ofReal_invState]
      have hlast : Fin.castLE k.isLt (Fin.last (k : ℕ)) = k := by ext; simp
      rw [hlast]
      refine ENNReal.ofReal_le_ofReal ?_
      have hr_sum_nn : 0 ≤ ∑ l : Fin M,
          Q.r l (invState x₀ ((k : ℕ) + 1) (fun t ↦ p.2 (Fin.castLE k.isLt t)) p.1 l) :=
        Finset.sum_nonneg fun l _ ↦ hr_nn l _
      linarith
    have h3 : ENNReal.ofReal (m * (p.2 k j : ℝ)) ≤
        (N : ℝ≥0∞) * finiteAvgCostENN Q x₀ N p.2 p.1 := by
      rw [finiteAvgCostENN_def, ← mul_assoc, one_div,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hN.ne') (ENNReal.natCast_ne_top N), one_mul]
      exact h2.trans (Finset.single_le_sum
        (f := fun k' : Fin N ↦ stageCostENN Q x₀ k' (fun t ↦ p.2 (Fin.castLE k'.isLt t)) p.1)
        (fun _ _ ↦ zero_le) (Finset.mem_univ k))
    calc ENNReal.ofReal (p.2 k j : ℝ)
        = ENNReal.ofReal (1 / m) * ENNReal.ofReal (m * (p.2 k j : ℝ)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1; field_simp [hm.ne']
      _ ≤ ENNReal.ofReal (1 / m) * ((N : ℝ≥0∞) * finiteAvgCostENN Q x₀ N p.2 p.1) :=
            mul_le_mul_right h3 _
      _ = ENNReal.ofReal ((N : ℝ) / m) * finiteAvgCostENN Q x₀ N p.2 p.1 := by
            rw [← mul_assoc, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (by positivity)]
            congr 2; ring
  calc ∫⁻ p, ENNReal.ofReal (p.2 k j : ℝ) ∂μ
      ≤ ∫⁻ p, ENNReal.ofReal ((N : ℝ) / m) * finiteAvgCostENN Q x₀ N p.2 p.1 ∂μ :=
        lintegral_mono hpt
    _ = ENNReal.ofReal ((N : ℝ) / m) * expectedFiniteCostENN Q π x₀ N := by
        rw [lintegral_const_mul _ hm_avg, Measure.lintegral_compProd hm_avg,
          expectedFiniteCostENN_def]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin

private lemma integrable_invState_sub_of_linear_cost_lt_top {M : ℕ} (Q : InventoryProblem M)
    (π : CausalPolicy M) [∀ t, IsMarkovKernel (π t)] (x₀ : Fin M → ℝ)
    (hr : ∀ j, IsRegularHoldingCost (Q.r j)) {m BQ : ℝ} (hm : 0 < m)
    [IsProbabilityMeasure Q.demandLaw]
    (hBQ : ∀ k j, ∀ᵐ w ∂Q.demandLaw, (w k j : ℝ) ≤ BQ)
    {N : ℕ} (hN : 0 < N)
    (hfin : expectedFiniteCostENN ({ Q with c := fun z ↦ m * z }) π x₀ N < ⊤) (j : Fin M) :
    Integrable (fun p : (ℕ → Fin M → ℝ≥0) × (Fin N → Fin M → ℝ≥0) ↦
      invState x₀ N p.2 p.1 j - x₀ j) (Q.demandLaw ⊗ₘ rolloutKernel π x₀ N) := by
  let Q_lin : InventoryProblem M := { Q with c := fun z ↦ m * z }
  let μ := Q.demandLaw ⊗ₘ rolloutKernel π x₀ N
  have hEq : (fun p : (ℕ → Fin M → ℝ≥0) × (Fin N → Fin M → ℝ≥0) ↦
      invState x₀ N p.2 p.1 j - x₀ j) =
      fun p ↦ ∑ k : Fin N, ((p.2 k j : ℝ) - (p.1 k j : ℝ)) := by
    ext p; rw [invState_apply, add_sub_cancel_left]
  rw [hEq]
  refine integrable_sum_finset Finset.univ fun k _ ↦ Integrable.sub ?_ ?_
  · exact integrable_order_of_linear_lower_bound Q_lin π x₀ (measurable_const.mul measurable_id)
      (fun l z ↦ (isRegularHoldingCost_iff.mp (hr l)).1 z) (fun l ↦ (hr l).measurable) hm j
      (fun u ↦ mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun _ _ ↦ NNReal.coe_nonneg _) (Finset.mem_univ j)) hm.le)
      hN hfin k
  · have hm_wk : Measurable (fun w : ℕ → Fin M → ℝ≥0 ↦ w (k : ℕ) j) :=
      (measurable_pi_apply j).comp (measurable_pi_apply (k : ℕ))
    have hm_w : Measurable (fun p : (ℕ → Fin M → ℝ≥0) × (Fin N → Fin M → ℝ≥0) ↦
        (p.1 (k : ℕ) j : ℝ)) :=
      NNReal.continuous_coe.measurable.comp (hm_wk.comp measurable_fst)
    refine Integrable.of_bound hm_w.aestronglyMeasurable (max 0 BQ) ?_
    have hms : MeasurableSet {w : ℕ → Fin M → ℝ≥0 | (w (k : ℕ) j : ℝ) ≤ BQ} :=
      measurableSet_le (NNReal.continuous_coe.measurable.comp hm_wk) measurable_const
    have hfst : μ.map Prod.fst = Q.demandLaw := Measure.fst_compProd Q.demandLaw _
    have hae : ∀ᵐ p ∂μ, (p.1 (k : ℕ) j : ℝ) ≤ BQ := by
      have h1 : ∀ᵐ w ∂(μ.map Prod.fst), (w (k : ℕ) j : ℝ) ≤ BQ := by rw [hfst]; exact hBQ k j
      exact (ae_map_iff measurable_fst.aemeasurable hms).mp h1
    filter_upwards [hae] with p hp
    rw [Real.norm_of_nonneg (p.1 (k : ℕ) j).coe_nonneg]
    exact hp.trans (le_max_right 0 BQ)

private lemma stationaryBaseStockPolicy_toMulti_eq (s : ℝ) :
    (stationaryBaseStockPolicy s).toMulti =
      decoupledStationaryBaseStockPolicy (fun _ : Fin 1 ↦ s) := by
  ext1 k; ext1 x
  rw [stationaryBaseStockPolicy_def, ← sSPolicy_self, sSPolicy_toMulti_eq_deterministic]
  have hdec : decoupledStationaryBaseStockPolicy (fun _ : Fin 1 ↦ s) =
      decoupledBaseStockPolicy (fun _ _ ↦ s) := by
    rw [decoupledStationaryBaseStockPolicy_def, decoupledBaseStockPolicy_def]
    simp_rw [stationaryBaseStockPolicy_def]
  rw [hdec, decoupledBaseStockPolicy_eq_deterministic]
  simp only [deterministicMarkovPolicy_apply, sSFeedback_self]
  congr 1; ext j; rw [Subsingleton.elim j 0]

/-- Infinite-horizon average-cost stationary base-stock optimality under linear ordering cost
`P.c(z) = m * z` (`0 ≤ m`) and i.i.d. bounded demands: there exists a single initial-state-free
stationary target vector `S : Fin M → ℝ` such that `(decoupledStationaryBaseStockPolicy S).toCausal`
uniformly minimizes `expectedInfiniteCostENN P · x₀` over all initial states `x₀ : Fin M → ℝ` and
all causal Markov policies `π`, and simultaneously optimizes every single-location subproblem
`P.loc i`. -/
theorem exists_infinite_optimal_decoupledStationaryBaseStock {M : ℕ} (P : InventoryProblem M)
    (hdem : IsIIDBoundedDemand P.demandLaw) (hr : ∀ i, IsRegularHoldingCost (P.r i))
    {m : ℝ} (hm : 0 ≤ m) (hc : ∀ z ≥ 0, P.c z = m * z) :
    ∃ S : Fin M → ℝ,
      (∀ (i : Fin M) (x₀ : ℝ) (π' : CausalPolicy 1) [∀ t, IsMarkovKernel (π' t)],
        expectedInfiniteCostENN (P.loc i) (stationaryBaseStockPolicy (S i)).toMulti.toCausal
            (fun _ ↦ x₀) ≤
          expectedInfiniteCostENN (P.loc i) π' (fun _ ↦ x₀)) ∧
      (∀ (x₀ : Fin M → ℝ) (π : CausalPolicy M) [∀ t, IsMarkovKernel (π t)],
        expectedInfiniteCostENN P (decoupledStationaryBaseStockPolicy S).toCausal x₀ ≤
          expectedInfiniteCostENN P π x₀) := by
  obtain ⟨hprob, _, _, B_iid, hB_iid⟩ := isIIDBoundedDemand_iff.mp hdem
  have hcoord_S : ∀ i : Fin M, ∃ s : ℝ,
      if (∫ w, (w 0 i : ℝ) ∂P.demandLaw) = 0 then ∀ z : ℝ, P.r i s ≤ P.r i z
      else IsMinOn (expectedHoldingCost (P.r i) (P.demandLaw.map (fun w ↦ w 0 i))) Set.univ s := by
    intro i
    by_cases h0 : (∫ w, (w 0 i : ℝ) ∂P.demandLaw) = 0
    · obtain ⟨s, hs⟩ := (hr i).continuous.exists_forall_le (isRegularHoldingCost_iff.mp (hr i)).2.2
      exact ⟨s, by simp [h0, hs]⟩
    · have hm0 : Measurable (fun w : ℕ → Fin M → ℝ≥0 ↦ w 0 i) :=
        (measurable_pi_apply i).comp (measurable_pi_apply 0)
      have : IsProbabilityMeasure (P.demandLaw.map (fun w ↦ w 0 i)) :=
        (Measure.isProbabilityMeasure_map_iff hm0.aemeasurable).mpr hprob
      have hbdd : ∃ B' : ℝ, ∀ᵐ v : ℝ≥0 ∂(P.demandLaw.map (fun w ↦ w 0 i)), (v : ℝ) ≤ B' := by
        refine ⟨B_iid, ?_⟩
        have hms : MeasurableSet {v : ℝ≥0 | (v : ℝ) ≤ B_iid} :=
          measurableSet_le NNReal.continuous_coe.measurable measurable_const
        change ∀ᵐ v : ℝ≥0 ∂(P.demandLaw.map (fun w ↦ w 0 i)), (fun x : ℝ≥0 ↦ (x : ℝ) ≤ B_iid) v
        exact (ae_map_iff hm0.aemeasurable hms).mpr (hB_iid 0 i)
      obtain ⟨s, hs⟩ := exists_isMinOn_expectedHoldingCost (hr i) hbdd
      exact ⟨s, by simp [h0, hs]⟩
  choose S hS using hcoord_S
  have hmain : ∀ {M' : ℕ} (Q : InventoryProblem M')
      (hdemQ : IsIIDBoundedDemand Q.demandLaw) (hrQ : ∀ j, IsRegularHoldingCost (Q.r j))
      (hcQ : ∀ z ≥ 0, Q.c z = m * z) (T : Fin M' → ℝ)
      (hT : ∀ j : Fin M',
        if (∫ w, (w 0 j : ℝ) ∂Q.demandLaw) = 0 then ∀ z : ℝ, Q.r j (T j) ≤ Q.r j z
        else IsMinOn (expectedHoldingCost (Q.r j) (Q.demandLaw.map (fun w ↦ w 0 j)))
          Set.univ (T j))
      (x₀ : Fin M' → ℝ) (π : CausalPolicy M') [∀ t, IsMarkovKernel (π t)],
      expectedInfiniteCostENN Q (decoupledStationaryBaseStockPolicy T).toCausal x₀ ≤
        expectedInfiniteCostENN Q π x₀ := by
    intro M' Q hdemQ hrQ hcQ T hT x₀ π _
    obtain ⟨hprobQ, _, hidentQ, BQ, hBQ⟩ := isIIDBoundedDemand_iff.mp hdemQ
    let Q_lin : InventoryProblem M' := { Q with c := fun z ↦ m * z }
    have hQ_eq : ∀ (π' : CausalPolicy M') [∀ t, IsMarkovKernel (π' t)],
        expectedInfiniteCostENN Q π' x₀ = expectedInfiniteCostENN Q_lin π' x₀ := fun π' _ ↦
      (expectedInfiniteCostENN_mono_ordering Q Q_lin π' x₀
        (fun z hz ↦ (hcQ z hz).le) rfl rfl).antisymm
        (expectedInfiniteCostENN_mono_ordering Q_lin Q π' x₀
          (fun z hz ↦ (hcQ z hz).ge) rfl rfl)
    rw [hQ_eq, hQ_eq]
    have hc_reg : IsRegularOrderingCost Q_lin.c := by
      have hEq : Q_lin.c = fun z ↦ (0 : ℝ) * (if 0 < z then 1 else 0) + m * z := by
        ext z; simp [Q_lin]
      rw [hEq]; exact isRegularOrderingCost_fixedPlusLinear le_rfl hm
    rw [expectedInfiniteCostENN_decoupledStationaryBaseStock_eq Q_lin x₀ T hc_reg hrQ hdemQ]
    by_cases htop : expectedInfiniteCostENN Q_lin π x₀ = ⊤
    · rw [htop]; exact le_top
    have hfin_inf : expectedInfiniteCostENN Q_lin π x₀ < ⊤ := lt_top_iff_ne_top.mpr htop
    have hlt_top_ev : ∀ᶠ N : ℕ in atTop, expectedFiniteCostENN Q_lin π x₀ N < ⊤ := by
      have hlt : Filter.limsup (expectedFiniteCostENN Q_lin π x₀) atTop <
          expectedInfiniteCostENN Q_lin π x₀ + 1 := by
        rw [← expectedInfiniteCostENN_def]; exact ENNReal.lt_add_right htop one_ne_zero
      filter_upwards [Filter.eventually_lt_of_limsup_lt hlt] with N hN
      exact hN.trans (ENNReal.add_lt_top.mpr ⟨hfin_inf, ENNReal.one_lt_top⟩)
    let Q_zero : InventoryProblem M' := { Q with c := fun _ ↦ 0 }
    let holdMin : Fin M' → ℝ := fun j ↦
      if (∫ w, (w 0 j : ℝ) ∂Q.demandLaw) = 0 then Q.r j (max (x₀ j) (T j))
      else expectedHoldingCost (Q.r j) (Q.demandLaw.map (fun w ↦ w 0 j)) (T j)
    have hhold_nn : ∀ j, 0 ≤ holdMin j := fun j ↦ by
      dsimp only [holdMin]; split_ifs
      · exact (isRegularHoldingCost_iff.mp (hrQ j)).1 _
      · exact expectedHoldingCost_nonneg (hrQ j) _
    have hint_k : ∀ (k : ℕ) (j : Fin M'),
        Integrable (fun w : ℕ → Fin M' → ℝ≥0 ↦ (w k j : ℝ)) Q.demandLaw := fun k j ↦ by
      refine Integrable.of_bound (NNReal.continuous_coe.measurable.comp
        ((measurable_pi_apply j).comp (measurable_pi_apply k))).aestronglyMeasurable
        (max 0 BQ) ?_
      filter_upwards [hBQ k j] with w hw
      rw [Real.norm_of_nonneg (w k j).coe_nonneg]; exact hw.trans (le_max_right 0 BQ)
    have hlim_eq : stationaryBaseStockLimit Q_lin x₀ T =
        m * (∑ j : Fin M', ∫ w, (w 0 j : ℝ) ∂Q.demandLaw) + ∑ j : Fin M', holdMin j := by
      rw [stationaryBaseStockLimit_def]
      congr 1
      dsimp only [Q_lin]
      simp_rw [Finset.mul_sum]
      rw [MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ (hint_k 0 j).const_mul m]
      simp_rw [integral_const_mul]
    have hzero_ge : ∀ N ≥ 1, expectedFiniteCostENN Q_zero π x₀ N < ⊤ →
        ∑ j : Fin M', holdMin j ≤ expectedFiniteCost Q_zero π x₀ N := by
      intro N hN hfin0
      have hcoord_ge : ∀ (j : Fin M') (k : Fin N),
          ENNReal.ofReal (holdMin j) ≤
            ∫⁻ w, ∫⁻ u,
              ENNReal.ofReal (0 * (if 0 < (u (Fin.last k) j : ℝ) then 1 else 0) +
                0 * (u (Fin.last k) j : ℝ) + Q_zero.r j (invState x₀ ((k : ℕ) + 1) u w j))
              ∂(rolloutKernel π x₀ ((k : ℕ) + 1) w) ∂Q_zero.demandLaw := by
        intro j k
        have hj_spec := hT j
        by_cases h0 : (∫ w, (w 0 j : ℝ) ∂Q.demandLaw) = 0
        · simp only [holdMin, h0, ↓reduceIte] at hj_spec ⊢
          have hae0 := ae_zero_demand_of_mean_zero_iid hdemQ j h0
          have hae_w : ∀ᵐ w ∂Q.demandLaw, ENNReal.ofReal (Q.r j (max (x₀ j) (T j))) ≤
              ∫⁻ u, ENNReal.ofReal (0 * (if 0 < (u (Fin.last k) j : ℝ) then 1 else 0) +
                0 * (u (Fin.last k) j : ℝ) + Q.r j (invState x₀ ((k : ℕ) + 1) u w j))
                ∂(rolloutKernel π x₀ ((k : ℕ) + 1) w) := by
            filter_upwards [hae0] with w hw
            calc ENNReal.ofReal (Q.r j (max (x₀ j) (T j)))
                = ∫⁻ _u, ENNReal.ofReal (Q.r j (max (x₀ j) (T j)))
                    ∂(rolloutKernel π x₀ ((k : ℕ) + 1) w) := by simp
              _ ≤ _ := lintegral_mono fun u ↦ ENNReal.ofReal_le_ofReal <| by
                    simp only [zero_mul, zero_add]
                    refine convex_min_le_on_Ici (hrQ j) hj_spec (x₀ j) _ ?_
                    rw [invState_apply]
                    have hsum_nn : 0 ≤ ∑ t : Fin ((k : ℕ) + 1),
                        ((u t j : ℝ) - (w t j : ℝ)) :=
                      Finset.sum_nonneg fun t _ ↦ by simp [hw t]
                    linarith
          calc ENNReal.ofReal (Q.r j (max (x₀ j) (T j)))
              = ∫⁻ _w, ENNReal.ofReal (Q.r j (max (x₀ j) (T j))) ∂Q.demandLaw := by simp
            _ ≤ _ := lintegral_mono_ae hae_w
        · simp only [holdMin, h0, ↓reduceIte] at hj_spec ⊢
          have hstep := lintegral_coord_step_eq Q_zero j hdemQ.isIndependentBoundedDemand
            (hrQ j) π x₀ k.isLt (V := fun _ ↦ 0) continuous_const (fun _ ↦ le_rfl)
            (K := 0) (m := 0) le_rfl le_rfl
          simp only [ENNReal.ofReal_zero, add_zero, integral_zero, Q_zero] at hstep
          rw [hstep, hidentQ k j]
          calc ENNReal.ofReal (expectedHoldingCost (Q.r j) (Q.demandLaw.map (fun w ↦ w 0 j))
                (T j))
              = ∫⁻ _w, ∫⁻ _u, ENNReal.ofReal
                  (expectedHoldingCost (Q.r j) (Q.demandLaw.map (fun w ↦ w 0 j)) (T j))
                  ∂(rolloutKernel π x₀ ((k : ℕ) + 1) _w) ∂Q.demandLaw := by simp
            _ ≤ _ := lintegral_mono fun _ ↦ lintegral_mono fun _ ↦
                  ENNReal.ofReal_le_ofReal (by
                    simp only [zero_mul, zero_add]; exact hj_spec trivial)
      have hdom := sum_coord_stage_le_expectedFiniteCostENN Q_zero π x₀ N
        (S := Finset.univ) le_rfl le_rfl (fun _ ↦ by simp [Q_zero])
        (fun j z ↦ (isRegularHoldingCost_iff.mp (hrQ j)).1 z) (fun j ↦ (hrQ j).measurable)
      have hN_ne0 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
      have hsum_enn : ENNReal.ofReal (∑ j : Fin M', holdMin j) ≤
          expectedFiniteCostENN Q_zero π x₀ N := by
        calc ENNReal.ofReal (∑ j : Fin M', holdMin j)
            = ∑ j : Fin M', ENNReal.ofReal (holdMin j) :=
                ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hhold_nn j
          _ = (1 / (N : ℝ≥0∞)) * ∑ j : Fin M', ∑ _k : Fin N, ENNReal.ofReal (holdMin j) := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                  ← Finset.mul_sum, ← mul_assoc, one_div,
                  ENNReal.inv_mul_cancel hN_ne0 (ENNReal.natCast_ne_top N), one_mul]
          _ ≤ (1 / (N : ℝ≥0∞)) * ∑ j : Fin M', ∑ k : Fin N, _ :=
                mul_le_mul_right (Finset.sum_le_sum fun j _ ↦
                  Finset.sum_le_sum fun k _ ↦ hcoord_ge j k) _
          _ ≤ expectedFiniteCostENN Q_zero π x₀ N := hdom
      rw [expectedFiniteCost_def,
        ← ENNReal.toReal_ofReal (Finset.sum_nonneg fun j _ ↦ hhold_nn j)]
      exact ENNReal.toReal_mono hfin0.ne hsum_enn
    have hterm_tend : Tendsto (fun N : ℕ ↦
        (m / (N : ℝ)) * ∫ p, ∑ j : Fin M', (invState x₀ N p.2 p.1 j - x₀ j)
          ∂(Q.demandLaw ⊗ₘ rolloutKernel π x₀ N)) atTop (𝓝 0) := by
      rcases hm.eq_or_lt with rfl | hm_pos
      · simp
      · have hcoord_tend : ∀ j : Fin M', Tendsto (fun N : ℕ ↦
            (∫ p, (invState x₀ N p.2 p.1 j - x₀ j)
              ∂(Q_lin.demandLaw ⊗ₘ rolloutKernel π x₀ N)) / (N : ℝ)) atTop (𝓝 0) :=
          fun j ↦ tendsto_expected_terminal_invState_sub_div_zero Q_lin π x₀ j
            (isRegularOrderingCost_iff.mp hc_reg).1
            (fun l z ↦ (isRegularHoldingCost_iff.mp (hrQ l)).1 z)
            (fun l ↦ (hrQ l).measurable) (hrQ j) (fun k ↦ hBQ k j) hfin_inf
        have hsum_tend : Tendsto (fun N : ℕ ↦
            m * ∑ j : Fin M', (∫ p, (invState x₀ N p.2 p.1 j - x₀ j)
              ∂(Q.demandLaw ⊗ₘ rolloutKernel π x₀ N)) / (N : ℝ)) atTop (𝓝 0) := by
          simpa [Q_lin] using (tendsto_finsetSum Finset.univ fun j _ ↦ hcoord_tend j).const_mul m
        refine hsum_tend.congr' ?_
        filter_upwards [hlt_top_ev, eventually_ge_atTop 1] with N hfinN hN1
        have hint : ∀ j : Fin M', Integrable (fun p : (ℕ → Fin M' → ℝ≥0) ×
            (Fin N → Fin M' → ℝ≥0) ↦ invState x₀ N p.2 p.1 j - x₀ j)
            (Q.demandLaw ⊗ₘ rolloutKernel π x₀ N) :=
          integrable_invState_sub_of_linear_cost_lt_top Q π x₀ hrQ hm_pos hBQ hN1 hfinN
        rw [MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ hint j,
          Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hε_real : (0 : ℝ) < ε := ENNReal.coe_pos.mp (ENNReal.coe_pos.mpr hε)
    have hev_term : ∀ᶠ N : ℕ in atTop,
        -((ε : ℝ)) ≤ (m / (N : ℝ)) * ∫ p, ∑ j : Fin M', (invState x₀ N p.2 p.1 j - x₀ j)
          ∂(Q.demandLaw ⊗ₘ rolloutKernel π x₀ N) := by
      filter_upwards [(Metric.tendsto_nhds.mp hterm_tend ε hε_real)] with N hN
      rw [Real.dist_eq, sub_zero] at hN
      linarith [neg_abs_le ((m / (N : ℝ)) * ∫ p, ∑ j : Fin M',
        (invState x₀ N p.2 p.1 j - x₀ j) ∂(Q.demandLaw ⊗ₘ rolloutKernel π x₀ N))]
    have hev_bound : ∀ᶠ N : ℕ in atTop,
        ENNReal.ofReal (stationaryBaseStockLimit Q_lin x₀ T) ≤
          expectedFiniteCostENN Q_lin π x₀ N + (ε : ℝ≥0∞) := by
      filter_upwards [hlt_top_ev, eventually_ge_atTop 1, hev_term] with N hfinN hN1 htermN
      have hfin0 : expectedFiniteCostENN Q_zero π x₀ N < ⊤ :=
        (expectedFiniteCostENN_mono_ordering Q_zero Q_lin π x₀ N
          (fun z hz ↦ by dsimp only [Q_zero, Q_lin]; positivity) rfl rfl).trans_lt hfinN
      have hlin_add := expectedFiniteCost_add_linear Q_lin Q_zero π x₀ hN1 hm
        (fun _ _ ↦ by simp [Q_lin, Q_zero]) (fun _ _ ↦ le_rfl) measurable_const rfl rfl
        (fun j z ↦ (isRegularHoldingCost_iff.mp (hrQ j)).1 z) (fun j ↦ (hrQ j).measurable)
        (hdemQ.isIndependentBoundedDemand.isBoundedDemandUpTo N) hfinN
      have hdem_sum : (m / (N : ℝ)) * (∫ w, ∑ k : Fin N, ∑ j : Fin M', (w k j : ℝ)
          ∂Q_lin.demandLaw) = m * ∑ j : Fin M', ∫ w, (w 0 j : ℝ) ∂Q.demandLaw := by
        dsimp only [Q_lin]
        have h1 := MeasureTheory.integral_finsetSum (Finset.univ : Finset (Fin N))
          (f := fun (k : Fin N) (w : ℕ → Fin M' → ℝ≥0) ↦ ∑ j : Fin M', (w (k : ℕ) j : ℝ))
          (fun k _ ↦ integrable_sum_finset Finset.univ fun j _ ↦ hint_k (k : ℕ) j)
        rw [h1]
        have hk_eq : ∀ k : Fin N, (∫ w, ∑ j : Fin M', (w (k : ℕ) j : ℝ) ∂Q.demandLaw) =
            ∑ j : Fin M', ∫ w, (w 0 j : ℝ) ∂Q.demandLaw := fun k ↦ by
          rw [MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ hint_k (k : ℕ) j]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          exact ((hdemQ.identDistrib (k : ℕ) j).comp NNReal.continuous_coe.measurable).integral_eq
        simp_rw [hk_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN1)
        field_simp [hN_ne]
      have hreal_le : stationaryBaseStockLimit Q_lin x₀ T ≤
          expectedFiniteCost Q_lin π x₀ N + (ε : ℝ) := by
        rw [hlim_eq, hlin_add, mul_add, hdem_sum]
        linarith [hzero_ge N hN1 hfin0]
      have h_ofReal := ENNReal.ofReal_le_ofReal hreal_le
      rw [ENNReal.ofReal_add (expectedFiniteCost_nonneg Q_lin π x₀ N) (ε.coe_nonneg),
        expectedFiniteCost_def, ENNReal.ofReal_toReal hfinN.ne, ENNReal.ofReal_coe_nnreal]
        at h_ofReal
      exact h_ofReal
    have h_ls : ENNReal.ofReal (stationaryBaseStockLimit Q_lin x₀ T) ≤
        Filter.limsup (fun N ↦ expectedFiniteCostENN Q_lin π x₀ N + (ε : ℝ≥0∞)) atTop :=
      Filter.le_limsup_of_frequently_le hev_bound.frequently (by isBoundedDefault)
    have h_add : Filter.limsup (fun N ↦ expectedFiniteCostENN Q_lin π x₀ N + (ε : ℝ≥0∞)) atTop ≤
        expectedInfiniteCostENN Q_lin π x₀ + (ε : ℝ≥0∞) := by
      refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
      have hpos : (0 : ℝ≥0∞) < δ := ENNReal.coe_pos.mpr hδ
      have h1 : Filter.limsup (expectedFiniteCostENN Q_lin π x₀) atTop <
          expectedInfiniteCostENN Q_lin π x₀ + δ := by
        rw [← expectedInfiniteCostENN_def]
        exact ENNReal.lt_add_right htop hpos.ne'
      refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [Filter.eventually_lt_of_limsup_lt h1] with N hN
      calc expectedFiniteCostENN Q_lin π x₀ N + (ε : ℝ≥0∞)
          ≤ (expectedInfiniteCostENN Q_lin π x₀ + δ) + (ε : ℝ≥0∞) := add_le_add hN.le le_rfl
        _ = expectedInfiniteCostENN Q_lin π x₀ + (ε : ℝ≥0∞) + δ := by ring
    exact h_ls.trans h_add
  refine ⟨S, fun i x₀ π' _ ↦ ?_, fun x₀ π _ ↦ hmain P hdem hr hc S hS x₀ π⟩
  rw [expectedInfiniteCostENN_congr_pol (P.loc i)
    (congrArg MarkovPolicy.toCausal (stationaryBaseStockPolicy_toMulti_eq (S i))) (fun _ ↦ x₀)]
  refine hmain (P.loc i) (isIIDBoundedDemand_loc P i hdem)
    (fun j ↦ by rw [congrFun (InventoryProblem.loc_r P i) j]; exact hr i)
    (fun z hz ↦ by simp [InventoryProblem.loc_c, hc z hz]) (fun _ ↦ S i) (fun j ↦ ?_)
    (fun _ ↦ x₀) π'
  rw [Subsingleton.elim j 0]
  have hm_proj : Measurable (fun (w : ℕ → Fin M → ℝ≥0) (k : ℕ) (_ : Fin 1) ↦ w k i) :=
    measurable_pi_iff.mpr fun k ↦ measurable_pi_iff.mpr fun _ ↦
      (measurable_pi_apply i).comp (measurable_pi_apply k)
  have hm_ev0 : Measurable (fun w' : ℕ → Fin 1 → ℝ≥0 ↦ w' 0 0) :=
    (measurable_pi_apply 0).comp (measurable_pi_apply 0)
  have hmap_eq : (P.loc i).demandLaw.map (fun w' ↦ w' 0 0) = P.demandLaw.map (fun w ↦ w 0 i) := by
    rw [InventoryProblem.loc_demandLaw, Measure.map_map hm_ev0 hm_proj]
    rfl
  have hm_evR : Measurable (fun w' : ℕ → Fin 1 → ℝ≥0 ↦ (w' 0 0 : ℝ)) :=
    NNReal.continuous_coe.measurable.comp hm_ev0
  have hint_eq : (∫ w', (w' 0 0 : ℝ) ∂(P.loc i).demandLaw) = ∫ w, (w 0 i : ℝ) ∂P.demandLaw := by
    rw [InventoryProblem.loc_demandLaw,
      integral_map hm_proj.aemeasurable hm_evR.aestronglyMeasurable]
  have hr_eq0 : (P.loc i).r 0 = P.r i := congrFun (InventoryProblem.loc_r P i) 0
  simpa only [hr_eq0, hmap_eq, hint_eq] using hS i

/-- Non-vacuity witness: the two-location Bernoulli problem with linear ordering cost `c(z) = 2 * z`
admits a decoupled stationary base-stock policy with finite optimal infinite-horizon cost. -/
theorem twoLocationBernoulli_linear_optimal_witness :
    let P_lin : InventoryProblem 2 := { twoLocationBernoulliProblem with c := fun z ↦ 2 * z }
    ∃ S : Fin 2 → ℝ,
      expectedInfiniteCostENN P_lin (decoupledStationaryBaseStockPolicy S).toCausal 0 < ⊤ ∧
      ∀ (x₀ : Fin 2 → ℝ) (π : CausalPolicy 2) [∀ t, IsMarkovKernel (π t)],
        expectedInfiniteCostENN P_lin (decoupledStationaryBaseStockPolicy S).toCausal x₀ ≤
          expectedInfiniteCostENN P_lin π x₀ := by
  intro P_lin
  obtain ⟨_, hr, hiid, _, _⟩ := twoLocationBernoulliProblem_regular
  obtain ⟨S, _, hopt⟩ := exists_infinite_optimal_decoupledStationaryBaseStock P_lin hiid hr
    zero_le_two (fun _ _ ↦ rfl)
  have hc_reg : IsRegularOrderingCost P_lin.c := by
    have hEq : P_lin.c = fun z ↦ (0 : ℝ) * (if 0 < z then 1 else 0) + 2 * z := by
      ext z; simp [P_lin]
    rw [hEq]; exact isRegularOrderingCost_fixedPlusLinear le_rfl zero_le_two
  refine ⟨S, ?_, hopt⟩
  rw [expectedInfiniteCostENN_decoupledStationaryBaseStock_eq P_lin 0 S hc_reg hr hiid]
  exact ENNReal.ofReal_lt_top

end LinearOptimality

end Optimization.InventoryControl
