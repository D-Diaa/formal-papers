module

public import PaperLib.Optimization.DynamicNetworkTransport.ContinuousTraj

import PaperLib.Analysis.Variational.WeakStarCompactness
import PaperLib.Optimization.DynamicNetworkTransport.ContinuousWeakLSC
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.AEMeasurableSequence
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.LocallyConvex.Mazur

/-!
# Compactness and Existence of Optimal Continuous Dynamic Network Flows

Compactness of uniformly capacity-bounded trajectory families via Arzelà--Ascoli, weak-$^*$
compactness in $L^2((0, 1); \mathbb{R}^{C \times E})$, Carathéodory measurability of time-varying
capacities, and existence of optimal capacity-constrained dynamic network flows:

1. `Optimization.exists_isMinOn_multiCommodityNetworkAction`: existence of a finite-action
   minimizer in `Optimization.AdmissibleContinuousMultiFlows` under Carathéodory regularity,
   concavity in density, and a uniform upper bound on capacities `Q`.
2. `Optimization.exists_isMinOn_continuousNetworkAction`: single-commodity specialization via
   `PUnit` reduction.

Connected-graph feasibility and uniqueness of finite-action minimizers are treated in
`PaperLib.Optimization.DynamicNetworkTransport.ConnectedNetworkFlow` and
`PaperLib.Optimization.DynamicNetworkTransport.ContinuousUniqueness`.

## Main declarations

- `Optimization.exists_isMinOn_multiCommodityNetworkAction`,
  `Optimization.exists_isMinOn_continuousNetworkAction`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace Interval

namespace Optimization

private lemma lipschitz_traj_of_bound {V E : Type*} [Fintype E] [DecidableEq V]
    (tail head : E → V) {ρ₀ ρ₁ : V → ℝ} {ρ : ℝ → V → ℝ} {m : ℝ → E → ℝ}
    (htraj : IsContinuousNetworkTraj tail head ρ₀ ρ₁ ρ m)
    {M_m : ℝ} (hM_m : 0 ≤ M_m)
    (hm_bdd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : E, |m t e| ≤ M_m) :
    ∀ v : V, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |ρ s v - ρ t v| ≤ (2 * (Fintype.card E : ℝ) * M_m) * |s - t| := by
  intro v s hs t ht
  wlog hst : s ≤ t generalizing s t
  · rw [abs_sub_comm (ρ s v) (ρ t v), abs_sub_comm s t]
    exact this t ht s hs (le_of_not_ge hst)
  have h01 : Set.Icc (0 : ℝ) 1 = Set.uIcc 0 1 := (Set.uIcc_of_le (zero_le_one' ℝ)).symm
  have hdiv_int : IntervalIntegrable
      (fun u ↦ networkDivergence tail head (m u) v) volume s t :=
    (intervalIntegrable_networkDivergence tail head htraj.2.1 v).mono_set
      (Set.uIcc_subset_uIcc (h01 ▸ hs) (h01 ▸ ht))
  have hsub : ρ t v - ρ s v = ∫ u in s..t, networkDivergence tail head (m u) v := by
    rw [htraj.2.2.1 t ht v, htraj.2.2.1 s hs v]
    have h0s := (intervalIntegrable_networkDivergence tail head htraj.2.1 v).mono_set
      (Set.uIcc_subset_uIcc_left (h01 ▸ hs))
    linarith [intervalIntegral.integral_add_adjacent_intervals h0s hdiv_int]
  rw [abs_sub_comm (ρ s v) (ρ t v), hsub]
  have hbd : ∀ u ∈ Set.uIoc s t,
      ‖networkDivergence tail head (m u) v‖ ≤ 2 * (Fintype.card E : ℝ) * M_m := by
    intro u hu
    have hu_cc : u ∈ Set.Icc (0 : ℝ) 1 :=
      Set.Icc_subset_Icc hs.1 ht.2 (Set.Ioc_subset_Icc_self (Set.uIoc_of_le hst ▸ hu))
    rw [Real.norm_eq_abs, networkDivergence_apply]
    have hcard_head : ((Finset.univ.filter fun e ↦ head e = v).card : ℝ) ≤ (Fintype.card E : ℝ) :=
      Nat.cast_le.mpr (Finset.card_filter_le Finset.univ _)
    have hcard_tail : ((Finset.univ.filter fun e ↦ tail e = v).card : ℝ) ≤ (Fintype.card E : ℝ) :=
      Nat.cast_le.mpr (Finset.card_filter_le Finset.univ _)
    have h1 : |∑ e with head e = v, m u e| ≤ (Fintype.card E : ℝ) * M_m :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun e _ ↦ hm_bdd u hu_cc e).trans
          (by simpa using mul_le_mul_of_nonneg_right hcard_head hM_m))
    have h2 : |∑ e with tail e = v, m u e| ≤ (Fintype.card E : ℝ) * M_m :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun e _ ↦ hm_bdd u hu_cc e).trans
          (by simpa using mul_le_mul_of_nonneg_right hcard_tail hM_m))
    calc
      |(∑ e with head e = v, m u e) - ∑ e with tail e = v, m u e|
          ≤ |∑ e with head e = v, m u e| + |∑ e with tail e = v, m u e| := abs_sub _ _
      _ ≤ (Fintype.card E : ℝ) * M_m + (Fintype.card E : ℝ) * M_m := add_le_add h1 h2
      _ = 2 * (Fintype.card E : ℝ) * M_m := by ring
  simpa [Real.norm_eq_abs, abs_sub_comm t s] using
    intervalIntegral.norm_integral_le_of_norm_le_const hbd

private lemma exists_subseq_uniform_traj {C V E : Type*} [Finite C] [Finite V] [Fintype E]
    [DecidableEq V] (tail head : E → V) (ρ₀ ρ₁ : C → V → ℝ)
    (ρ : ℕ → C → ℝ → V → ℝ) (m : ℕ → C → ℝ → E → ℝ)
    (htraj : ∀ k c, IsContinuousNetworkTraj tail head (ρ₀ c) (ρ₁ c) (ρ k c) (m k c))
    (hρ_nn : ∀ k c, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v, 0 ≤ ρ k c t v)
    {M_m : ℝ} (hM_m : 0 ≤ M_m)
    (hm_bdd : ∀ k c, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e, |m k c t e| ≤ M_m) :
    ∃ ρStar : C → ℝ → V → ℝ,
      (∀ c v, ContinuousOn (fun t ↦ ρStar c t v) (Set.Icc (0 : ℝ) 1)) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ c, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v : V,
          Tendsto (fun j ↦ ρ (φ j) c t v) atTop (𝓝 (ρStar c t v)) := by
  classical
  let _ : Fintype C := Fintype.ofFinite C
  let _ : Fintype V := Fintype.ofFinite V
  let I : Type := Set.Icc (0 : ℝ) 1
  let B := (C × V) → ℝ
  let M_ρ : ℝ := ∑ c : C, ∑ v : V, max (ρ₀ c v) 0
  have hρ_le : ∀ k c, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v, ρ k c t v ≤ M_ρ := by
    intro k c t ht v
    have hsum := (htraj k c).sum_eq ht
    calc
      ρ k c t v ≤ ∑ w : V, ρ k c t w :=
        Finset.single_le_sum (fun w _ ↦ hρ_nn k c t ht w) (Finset.mem_univ v)
      _ = ∑ w : V, ρ₀ c w := hsum
      _ ≤ ∑ w : V, max (ρ₀ c w) 0 := Finset.sum_le_sum fun w _ ↦ le_max_left _ _
      _ ≤ M_ρ := Finset.single_le_sum
          (f := fun c' ↦ ∑ w : V, max (ρ₀ c' w) 0)
          (fun c' _ ↦ Finset.sum_nonneg fun w _ ↦ le_max_right _ _) (Finset.mem_univ c)
  let L : ℝ := 2 * (Fintype.card E : ℝ) * M_m
  have hL_nn : 0 ≤ L := by positivity
  have hLip : ∀ k : ℕ, ∀ t₁ t₂ : I,
      dist (fun p : C × V ↦ ρ k p.1 t₁.1 p.2) (fun p : C × V ↦ ρ k p.1 t₂.1 p.2) ≤
        L * dist t₁ t₂ := by
    intro k t₁ t₂
    rw [dist_pi_le_iff (mul_nonneg hL_nn dist_nonneg)]
    rintro ⟨c, v⟩
    exact lipschitz_traj_of_bound tail head (htraj k c) hM_m (hm_bdd k c) v t₁.1 t₁.2 t₂.1 t₂.2
  let g : ℕ → BoundedContinuousFunction I B := fun k ↦
    ⟨⟨fun t p ↦ ρ k p.1 t.1 p.2, continuous_pi fun p ↦
      continuousOn_iff_continuous_domRestrict.mp ((htraj k p.1).continuousOn p.2)⟩,
      L * (1 - 0), fun t₁ t₂ ↦ (hLip k t₁ t₂).trans (mul_le_mul_of_nonneg_left
        ((Metric.dist_le_diam_of_mem (Metric.isBounded_Icc 0 1) t₁.2 t₂.2).trans_eq
          (Real.diam_Icc (zero_le_one' ℝ))) hL_nn)⟩
  let s : Set B := Set.pi Set.univ (fun _ : C × V ↦ Set.Icc (0 : ℝ) M_ρ)
  have hs_compact : IsCompact s := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hg_mem : ∀ f ∈ Set.range g, ∀ t : I, f t ∈ s := by
    rintro _ ⟨k, rfl⟩ t ⟨c, v⟩ _
    exact ⟨hρ_nn k c t.1 t.2 v, hρ_le k c t.1 t.2 v⟩
  have hg_equi :
      Equicontinuous (fun x : Set.range g ↦ ⇑(x : BoundedContinuousFunction I B)) := by
    intro t₂
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    refine ⟨ε / (L + 1), by positivity, fun t₁ ht ⟨_, k, rfl⟩ ↦ ?_⟩
    calc
      dist (g k t₂) (g k t₁) ≤ L * dist t₂ t₁ := hLip k t₂ t₁
      _ ≤ (L + 1) * dist t₂ t₁ := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      _ < (L + 1) * (ε / (L + 1)) := by
        rw [dist_comm]
        exact mul_lt_mul_of_pos_left ht (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hcomp : IsCompact (closure (Set.range g)) :=
    BoundedContinuousFunction.arzela_ascoli s hs_compact (Set.range g)
      (fun f x hf ↦ hg_mem f hf x) hg_equi
  obtain ⟨gStar, _, φ, hφ, hlim⟩ :=
    hcomp.isSeqCompact (fun k ↦ subset_closure (mem_range_self k))
  let ρStar : C → ℝ → V → ℝ := fun c t v ↦
    if ht : t ∈ Set.Icc (0 : ℝ) 1 then gStar ⟨t, ht⟩ (c, v) else 0
  refine ⟨ρStar, fun c v ↦ ?_, φ, hφ, fun c t ht v ↦ ?_⟩
  · have hcont : ContinuousOn (fun t : ℝ ↦
        if ht : t ∈ Set.Icc (0 : ℝ) 1 then gStar ⟨t, ht⟩ (c, v) else 0)
        (Set.Icc (0 : ℝ) 1) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : (Set.Icc (0 : ℝ) 1).domRestrict (fun t : ℝ ↦
          if ht : t ∈ Set.Icc (0 : ℝ) 1 then gStar ⟨t, ht⟩ (c, v) else 0) =
          fun t : I ↦ gStar t (c, v) := by
        ext t
        simp [Set.domRestrict, t.2]
      rw [heq]
      exact (continuous_apply (c, v)).comp gStar.continuous
    exact hcont
  · have hpt :
        Tendsto (fun j ↦ g (φ j) ⟨t, ht⟩ (c, v)) atTop (𝓝 (gStar ⟨t, ht⟩ (c, v))) :=
      (continuous_apply (c, v)).continuousAt.tendsto.comp
        ((BoundedContinuousFunction.evalCLM ℝ (⟨t, ht⟩ : I)).continuous.continuousAt.tendsto.comp
          hlim)
    simp only [ρStar, ht, ↓reduceDIte]
    exact hpt

private lemma aestronglyMeasurable_caratheodory {Q : ℝ → ℝ → ℝ}
    (hQ_meas : ∀ r ≥ 0,
      AEStronglyMeasurable (fun t ↦ Q t r) (volume.restrict (Set.Ioc (0 : ℝ) 1)))
    (hQ_cont : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContinuousOn (Q t) (Set.Ici 0))
    {r : ℝ → ℝ} (hr_meas : AEStronglyMeasurable r (volume.restrict (Set.Ioc (0 : ℝ) 1)))
    (hr_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ r t)
    {M_r : ℝ} (hr_bdd : ∀ t ∈ Set.Icc (0 : ℝ) 1, r t ≤ M_r) :
    AEStronglyMeasurable (fun t ↦ Q t (r t)) (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  let μ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  let rN : ℕ → ℝ → ℝ := fun N t ↦ (Nat.floor ((N + 1 : ℝ) * max (r t) 0) : ℝ) / (N + 1 : ℝ)
  have hrN_meas : ∀ N, AEStronglyMeasurable (fun t ↦ Q t (rN N t)) μ := by
    intro N
    let K : ℕ := Nat.floor ((N + 1 : ℝ) * max M_r 0)
    let f : ℕ → ℝ → ℝ := fun k ↦
      {t : ℝ | Nat.floor ((N + 1 : ℝ) * max (r t) 0) = k}.indicator
        (fun t ↦ Q t ((k : ℝ) / (N + 1 : ℝ)))
    have hf_meas : ∀ k ∈ Finset.range (K + 1), AEStronglyMeasurable (f k) μ := by
      intro k _
      refine (hQ_meas ((k : ℝ) / (N + 1 : ℝ)) (by positivity)).indicator₀ ?_
      have hfloor_meas : Measurable (Nat.floor : ℝ → ℕ) :=
        Monotone.measurable fun _ _ h ↦ Nat.floor_mono h
      have hm_floor : AEMeasurable (fun t ↦ Nat.floor ((N + 1 : ℝ) * max (r t) 0)) μ :=
        hfloor_meas.comp_aemeasurable
          ((hr_meas.aemeasurable.max aemeasurable_const).const_mul _)
      exact hm_floor.nullMeasurableSet_preimage (measurableSet_singleton k)
    refine (Finset.aestronglyMeasurable_sum (Finset.range (K + 1)) hf_meas).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht_cc : t ∈ Set.Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
    set k₀ : ℕ := Nat.floor ((N + 1 : ℝ) * max (r t) 0)
    have hk₀_mem : k₀ ∈ Finset.range (K + 1) := by
      rw [Finset.mem_range, Nat.lt_succ_iff]
      exact Nat.floor_mono (mul_le_mul_of_nonneg_left
        (max_le_max (hr_bdd t ht_cc) le_rfl) (by positivity))
    rw [Finset.sum_apply, Finset.sum_eq_single k₀]
    · have ht_mem : t ∈ {t : ℝ | Nat.floor ((N + 1 : ℝ) * max (r t) 0) = k₀} := rfl
      dsimp only [f]
      rw [Set.indicator_of_mem ht_mem]
    · intro k _ hk
      have ht_notMem : t ∉ {t : ℝ | Nat.floor ((N + 1 : ℝ) * max (r t) 0) = k} := by
        simpa [Set.mem_ofPred_eq, k₀] using hk.symm
      dsimp only [f]
      rw [Set.indicator_of_notMem ht_notMem]
    · intro hnot
      exact absurd hk₀_mem hnot
  refine aestronglyMeasurable_of_tendsto_ae atTop hrN_meas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht_cc : t ∈ Set.Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
  have hrN_nn : ∀ N, rN N t ∈ Set.Ici (0 : ℝ) := fun N ↦ by
    dsimp [rN]
    rw [Set.mem_Ici]
    positivity
  have hrN_lim : Tendsto (fun N ↦ rN N t) atTop (𝓝 (r t)) := by
    have hmax : max (r t) 0 = r t := max_eq_left (hr_nn t ht_cc)
    have hdist : ∀ N : ℕ, |rN N t - r t| ≤ 1 / ((N : ℝ) + 1) := fun N ↦ by
      dsimp [rN]
      rw [hmax]
      have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have hinv_nn : (0 : ℝ) ≤ 1 / ((N : ℝ) + 1) := by positivity
      have hfl1 : (Nat.floor ((N + 1 : ℝ) * r t) : ℝ) ≤ (N + 1 : ℝ) * r t :=
        Nat.floor_le (mul_nonneg hN_pos.le (hr_nn t ht_cc))
      have hfl2 : (N + 1 : ℝ) * r t < (Nat.floor ((N + 1 : ℝ) * r t) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      rw [abs_le]
      constructor
      · have h1 : (N + 1 : ℝ) * r t - 1 < (Nat.floor ((N + 1 : ℝ) * r t) : ℝ) := by linarith
        have h2 := div_lt_div_of_pos_right h1 hN_pos
        rw [sub_div, mul_div_cancel_left₀ _ hN_pos.ne'] at h2
        linarith
      · have h2 := div_le_div_of_nonneg_right hfl1 hN_pos.le
        rw [mul_div_cancel_left₀ _ hN_pos.ne'] at h2
        linarith
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hdist tendsto_one_div_add_atTop_nhds_zero_nat
  exact ((hQ_cont t ht_cc).continuousWithinAt (hr_nn t ht_cc)).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hrN_lim
      (Eventually.of_forall hrN_nn))

private lemma integral_zero_one_mul_ite_le {f : ℝ → ℝ} (_hf : IntervalIntegrable f volume 0 1)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (∫ s in (0 : ℝ)..1, f s * (if s ≤ t then (1 : ℝ) else 0)) = ∫ s in (0 : ℝ)..t, f s := by
  have hind : (fun s ↦ f s * (if s ≤ t then (1 : ℝ) else 0)) =
      (Set.Iic t).indicator f := by
    ext s
    by_cases hs : s ≤ t <;> simp [Set.indicator, hs]
  rw [intervalIntegral.integral_of_le (zero_le_one' ℝ), intervalIntegral.integral_of_le ht.1, hind]
  change (∫ s in Set.Ioc (0 : ℝ) 1, (Set.Iic t).indicator f s) = ∫ s in Set.Ioc (0 : ℝ) t, f s
  rw [MeasureTheory.setIntegral_indicator measurableSet_Iic]
  have hinter : Set.Ioc (0 : ℝ) 1 ∩ Set.Iic t = Set.Ioc (0 : ℝ) t := by
    ext s
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
    exact ⟨fun ⟨⟨h0, _⟩, hst⟩ ↦ ⟨h0, hst⟩, fun ⟨h0, hst⟩ ↦ ⟨⟨h0, hst.trans ht.2⟩, hst⟩⟩
  rw [hinter]

/-- **Existence of optimal multi-commodity continuous-time dynamic network flows.** Under
Carathéodory regularity, concavity in density, and a uniform upper bound on capacities `Q t e r`,
whenever at least one admissible multi-commodity flow has finite action, the multi-commodity
action attains its minimum on `AdmissibleContinuousMultiFlows` at a finite-action minimizer. -/
theorem exists_isMinOn_multiCommodityNetworkAction {C V E : Type*} [Fintype C] [Finite V]
    [Fintype E] [DecidableEq V] (tail head : E → V) (Q : ℝ → E → ℝ → ℝ) (w : C → ℝ)
    (hQ_meas : ∀ e : E, ∀ r ≥ 0,
      AEStronglyMeasurable (fun t ↦ Q t e r) (volume.restrict (Set.Ioc (0 : ℝ) 1)))
    (hQ_cont : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : E, ContinuousOn (Q t e) (Set.Ici 0))
    (hQ_bdd : ∃ M_Q : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : E, ∀ r ≥ 0, Q t e r ≤ M_Q)
    (hQ_conc : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : E, ConcaveOn ℝ (Set.Ici 0) (Q t e))
    (ρ₀ ρ₁ : C → V → ℝ)
    (hne : ∃ p₀ ∈ AdmissibleContinuousMultiFlows tail head Q ρ₀ ρ₁,
      multiCommodityNetworkAction tail head w p₀.1 p₀.2 < ⊤) :
    ∃ pStar ∈ AdmissibleContinuousMultiFlows tail head Q ρ₀ ρ₁,
      IsMinOn (fun p ↦ multiCommodityNetworkAction tail head w p.1 p.2)
        (AdmissibleContinuousMultiFlows tail head Q ρ₀ ρ₁) pStar ∧
      multiCommodityNetworkAction tail head w pStar.1 pStar.2 < ⊤ := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let μ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  let S := AdmissibleContinuousMultiFlows tail head Q ρ₀ ρ₁
  let J : ((C → ℝ → V → ℝ) × (C → ℝ → E → ℝ)) → ℝ≥0∞ :=
    fun p ↦ multiCommodityNetworkAction tail head w p.1 p.2
  obtain ⟨p₀, hp₀_mem, hp₀_lt⟩ := hne
  let α : ℝ≥0∞ := sInf (J '' S)
  have hα_le : α ≤ J p₀ := sInf_le (mem_image_of_mem J hp₀_mem)
  have hα_ne : α ≠ ⊤ := (lt_of_le_of_lt hα_le hp₀_lt).ne
  have hseq_ex : ∀ k : ℕ, ∃ pk ∈ S, J pk < α + ((k : ℝ≥0∞) + 1)⁻¹ := by
    intro k
    have hlt : α < α + ((k : ℝ≥0∞) + 1)⁻¹ :=
      ENNReal.lt_add_right hα_ne (ENNReal.inv_ne_zero.mpr (by simp))
    obtain ⟨y, ⟨pk, hpk_S, rfl⟩, hy_lt⟩ := (sInf_lt_iff).mp hlt
    exact ⟨pk, hpk_S, hy_lt⟩
  choose p hp_S hp_lt using hseq_ex
  obtain ⟨M_Q, hM_Q⟩ := hQ_bdd
  let M_m : ℝ := max M_Q 0
  have hM_m_nn : 0 ≤ M_m := le_max_right M_Q 0
  have hm_abs_bdd : ∀ k c, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : E, |(p k).2 c t e| ≤ M_m := by
    intro k c t ht e
    have hnn := (hp_S k).2.2.1 c t ht e
    have hsum_le : (p k).2 c t e ≤ ∑ c' : C, (p k).2 c' t e :=
      Finset.single_le_sum (fun c' _ ↦ (hp_S k).2.2.1 c' t ht e) (Finset.mem_univ c)
    have hr_nn :
        0 ≤ (∑ c' : C, (p k).1 c' t (tail e) + ∑ c' : C, (p k).1 c' t (head e)) / 2 :=
      div_nonneg (add_nonneg (Finset.sum_nonneg fun c' _ ↦ (hp_S k).2.1 c' t ht (tail e))
        (Finset.sum_nonneg fun c' _ ↦ (hp_S k).2.1 c' t ht (head e))) (by norm_num)
    have hcap := (hp_S k).2.2.2 t ht e
    have hbdd := hM_Q t ht e _ hr_nn
    rw [abs_of_nonneg hnn]
    exact hsum_le.trans (hcap.trans (hbdd.trans (le_max_left M_Q 0)))
  obtain ⟨ρStar, hρStar_cont, φ₁, hφ₁, hρStar_lim⟩ :=
    exists_subseq_uniform_traj tail head ρ₀ ρ₁ (fun k ↦ (p k).1) (fun k ↦ (p k).2)
      (fun k ↦ (hp_S k).1) (fun k ↦ (hp_S k).2.1) hM_m_nn hm_abs_bdd
  let vseq : ℕ → ℝ → EuclideanSpace ℝ (C × E) := fun j t ↦
    WithLp.toLp 2 (fun q : C × E ↦ (p (φ₁ j)).2 q.1 t q.2)
  have hv_meas : ∀ j, AEStronglyMeasurable (vseq j) μ := by
    intro j
    have heq : vseq j = ∑ q : C × E, fun t ↦
        WithLp.toLp 2 (Pi.single q ((p (φ₁ j)).2 q.1 t q.2)) := by
      ext t q
      simp [vseq]
    rw [heq]
    refine Finset.aestronglyMeasurable_sum Finset.univ fun q _ ↦ ?_
    have hcont : Continuous (fun x : ℝ ↦
        WithLp.toLp 2 (Pi.single q x : (C × E) → ℝ)) :=
      (PiLp.continuous_toLp 2 (fun _ : C × E ↦ ℝ)).comp
        (continuous_single (A := fun _ : C × E ↦ ℝ) q)
    exact hcont.comp_aestronglyMeasurable
      ((continuous_apply q.2).comp_aestronglyMeasurable ((hp_S (φ₁ j)).1 q.1).1)
  let C_m : ℝ := √((Fintype.card (C × E) : ℝ) * M_m ^ 2)
  have hv_bdd : ∀ j, ∀ᵐ t ∂μ, ‖vseq j t‖ ≤ C_m := by
    intro j
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht_cc : t ∈ Set.Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    calc
      ∑ q : C × E, ‖(p (φ₁ j)).2 q.1 t q.2‖ ^ 2
          ≤ ∑ _q : C × E, M_m ^ 2 := Finset.sum_le_sum fun q _ ↦ by
            rw [Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hm_abs_bdd (φ₁ j) q.1 t ht_cc q.2) 2
      _ = (Fintype.card (C × E) : ℝ) * M_m ^ 2 := by simp
  obtain ⟨v₀, hv₀_meas, hv₀_bdd, φ₂, hφ₂, ⟨hv_mem, hv₀_mem, hv_weak⟩, hv_weakStar⟩ :=
    TauCeti.exists_subseq_intervalIntegral_weakStar_of_ae_norm_le
      (zero_le_one' ℝ) hv_meas hv_bdd
  let ψ : ℕ → ℕ := φ₁ ∘ φ₂
  have hψ_mono : StrictMono ψ := hφ₁.comp hφ₂
  let mTilde : C → ℝ → E → ℝ := fun c t e ↦ (WithLp.ofLp (v₀ t)) (c, e)
  have hmTilde_meas : ∀ c, AEStronglyMeasurable (mTilde c) μ := by
    intro c
    have heq : mTilde c = ∑ e : E, fun t ↦ Pi.single e ((WithLp.ofLp (v₀ t)) (c, e)) := by
      ext t e
      simp [mTilde]
    rw [heq]
    refine Finset.aestronglyMeasurable_sum Finset.univ fun e _ ↦ ?_
    have hcont : Continuous (fun u : EuclideanSpace ℝ (C × E) ↦
        (Pi.single e ((WithLp.ofLp u) (c, e)) : E → ℝ)) :=
      (continuous_single e).comp ((continuous_apply (c, e)).comp
        (PiLp.continuous_ofLp 2 (fun _ : C × E ↦ ℝ)))
    exact hcont.comp_aestronglyMeasurable hv₀_meas
  have hmTilde_int : ∀ c, IntervalIntegrable (mTilde c) volume 0 1 := by
    intro c
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one' ℝ)]
    refine (integrable_const C_m).mono' (hmTilde_meas c) ?_
    filter_upwards [hv₀_bdd] with t ht
    rw [pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ C_m)]
    intro e
    have hnorm : ‖mTilde c t e‖ ≤ ‖v₀ t‖ := by
      rw [Real.norm_eq_abs, ← Real.sqrt_sq (abs_nonneg _), EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt ?_
      simpa [mTilde] using
        Finset.single_le_sum (f := fun q : C × E ↦ ‖(WithLp.ofLp (v₀ t)) q‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (c, e))
    exact hnorm.trans ht
  have hm_weakStar : ∀ (c : C) (e : E) (g : ℝ → ℝ),
      AEStronglyMeasurable g μ → (∃ K : ℝ, ∀ᵐ t ∂μ, |g t| ≤ K) →
      Tendsto (fun l ↦ ∫ t in (0 : ℝ)..1, (p (ψ l)).2 c t e * g t) atTop
        (𝓝 (∫ t in (0 : ℝ)..1, mTilde c t e * g t)) := by
    intro c e g hg_meas ⟨K, hg_bdd⟩
    let G : ℝ → EuclideanSpace ℝ (C × E) := fun t ↦ WithLp.toLp 2 (Pi.single (c, e) (g t))
    have hG_meas : AEStronglyMeasurable G μ :=
      ((PiLp.continuous_toLp 2 (fun _ : C × E ↦ ℝ)).comp
        (continuous_single (c, e))).comp_aestronglyMeasurable hg_meas
    have hG_int : IntervalIntegrable G volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one' ℝ)]
      refine (integrable_const K).mono' hG_meas ?_
      filter_upwards [hg_bdd] with t ht
      have hGn : ‖G t‖ = |g t| := by
        rw [EuclideanSpace.norm_eq]
        have hsum : (∑ q : C × E, ‖(WithLp.ofLp (G t)) q‖ ^ 2) = |g t| ^ 2 := by
          rw [Finset.sum_eq_single (c, e)]
          · simp [G, Real.norm_eq_abs]
          · intro q _ hq; simp [G, hq]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        rw [hsum, Real.sqrt_sq (abs_nonneg _)]
      rw [hGn]
      exact ht
    have hinner : ∀ u : EuclideanSpace ℝ (C × E), ∀ t : ℝ,
        ⟪u, G t⟫_ℝ = (WithLp.ofLp u) (c, e) * g t := fun u t ↦ by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, G, mul_comm]
    simpa [vseq, ψ, mTilde, hinner] using hv_weakStar G hG_int
  have hρStar_nn : ∀ c, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v, 0 ≤ ρStar c t v := by
    intro c t ht v
    exact ge_of_tendsto' (hρStar_lim c t ht v) fun j ↦ (hp_S (φ₁ j)).2.1 c t ht v
  let rStar : ℝ → E → ℝ := fun t e ↦
    (∑ c : C, ρStar c t (tail e) + ∑ c : C, ρStar c t (head e)) / 2
  have hrStar_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : E, 0 ≤ rStar t e := fun t ht e ↦
    div_nonneg (add_nonneg (Finset.sum_nonneg fun c _ ↦ hρStar_nn c t ht (tail e))
      (Finset.sum_nonneg fun c _ ↦ hρStar_nn c t ht (head e))) (by norm_num)
  have hQ_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : E, 0 ≤ Q t e (rStar t e) := by
    intro t ht e
    let rj : ℕ → ℝ := fun j ↦
      (∑ c : C, (p (φ₁ j)).1 c t (tail e) + ∑ c : C, (p (φ₁ j)).1 c t (head e)) / 2
    have hrj_nn : ∀ j, 0 ≤ rj j := fun j ↦
      div_nonneg (add_nonneg (Finset.sum_nonneg fun c _ ↦ (hp_S (φ₁ j)).2.1 c t ht (tail e))
        (Finset.sum_nonneg fun c _ ↦ (hp_S (φ₁ j)).2.1 c t ht (head e))) (by norm_num)
    have hQj_nn : ∀ j, 0 ≤ Q t e (rj j) := fun j ↦
      (Finset.sum_nonneg fun c _ ↦ (hp_S (φ₁ j)).2.2.1 c t ht e).trans
        ((hp_S (φ₁ j)).2.2.2 t ht e)
    have hrj_lim : Tendsto rj atTop (𝓝 (rStar t e)) :=
      ((tendsto_finsetSum Finset.univ fun c _ ↦ hρStar_lim c t ht (tail e)).add
        (tendsto_finsetSum Finset.univ fun c _ ↦ hρStar_lim c t ht (head e))).div_const 2
    have hQ_lim : Tendsto (fun j ↦ Q t e (rj j)) atTop (𝓝 (Q t e (rStar t e))) :=
      ((hQ_cont t ht e).continuousWithinAt (hrStar_nn t ht e)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hrj_lim
          (Eventually.of_forall hrj_nn))
    exact ge_of_tendsto' hQ_lim hQj_nn
  obtain ⟨sm, w_maz, hw_nn, hw_sum, hmaz_lim⟩ :=
    TauCeti.exists_tendsto_sum_smul_of_tendsto_weak hv_weak
  obtain ⟨χ, hχ, hmaz_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hmaz_lim).exists_seq_tendsto_ae
  let u_comb : ℕ → Lp (EuclideanSpace ℝ (C × E)) 2 μ := fun n ↦
    ∑ i ∈ sm n, w_maz n i • (hv_mem (φ₂ (n + i))).toLp (vseq (φ₂ (n + i)))
  have hu_comb_ae : ∀ n, u_comb n =ᵐ[μ]
      fun t ↦ ∑ i ∈ sm n, w_maz n i • vseq (φ₂ (n + i)) t := by
    intro n
    have hterm : ∀ i ∈ sm n,
        (fun t ↦ (w_maz n i • (hv_mem (φ₂ (n + i))).toLp (vseq (φ₂ (n + i)))) t) =ᵐ[μ]
          fun t ↦ w_maz n i • vseq (φ₂ (n + i)) t := by
      intro i _
      filter_upwards [Lp.coeFn_smul (w_maz n i)
        ((hv_mem (φ₂ (n + i))).toLp (vseq (φ₂ (n + i)))),
        (hv_mem (φ₂ (n + i))).coeFn_toLp] with t h1 h2
      rw [h1, Pi.smul_apply, h2]
    have hsum_fn_gen : ∀ S : Finset ℕ,
        (⇑(∑ i ∈ S, w_maz n i • (hv_mem (φ₂ (n + i))).toLp (vseq (φ₂ (n + i))))) =ᵐ[μ]
          fun t ↦ ∑ i ∈ S, (w_maz n i • (hv_mem (φ₂ (n + i))).toLp (vseq (φ₂ (n + i)))) t := by
      intro S
      induction S using Finset.induction with
      | empty =>
        exact Lp.coeFn_zero (EuclideanSpace ℝ (C × E)) 2 μ
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        filter_upwards [Lp.coeFn_add
          (w_maz n a • (hv_mem (φ₂ (n + a))).toLp (vseq (φ₂ (n + a))))
          (∑ i ∈ s, w_maz n i • (hv_mem (φ₂ (n + i))).toLp (vseq (φ₂ (n + i)))),
          ih] with t hadd hih
        rw [hadd, Pi.add_apply, hih, Finset.sum_insert ha]
    have hsum_fn : (⇑(u_comb n)) =ᵐ[μ]
        fun t ↦ ∑ i ∈ sm n, (w_maz n i • (hv_mem (φ₂ (n + i))).toLp (vseq (φ₂ (n + i)))) t :=
      hsum_fn_gen (sm n)
    filter_upwards [hsum_fn, (ae_ball_iff (sm n).countable_toSet).mpr hterm] with t h1 h2
    rw [h1]
    exact Finset.sum_congr rfl h2
  have hmTilde_good : ∀ᵐ t ∂μ,
      ∀ e : E, (∀ c : C, 0 ≤ mTilde c t e) ∧ ∑ c : C, mTilde c t e ≤ Q t e (rStar t e) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hmaz_ae, ae_all_iff.mpr hu_comb_ae,
      hv₀_mem.coeFn_toLp] with t ht ht_lim ht_comb ht_v₀
    have ht_cc : t ∈ Set.Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
    have ht_pt : Tendsto (fun l ↦ ∑ i ∈ sm (χ l), w_maz (χ l) i • vseq (φ₂ (χ l + i)) t)
        atTop (𝓝 (v₀ t)) :=
      (ht_v₀ ▸ ht_lim).congr (fun l ↦ ht_comb (χ l))
    intro e
    have hpt_c : ∀ c : C, Tendsto (fun l ↦ ∑ i ∈ sm (χ l), w_maz (χ l) i *
          (p (ψ (χ l + i))).2 c t e) atTop (𝓝 (mTilde c t e)) := fun c ↦ by
      have hcomp := (continuous_apply (c, e)).continuousAt.tendsto.comp
        ((PiLp.continuous_ofLp 2 (fun _ : C × E ↦ ℝ)).continuousAt.tendsto.comp ht_pt)
      change Tendsto
        (fun l ↦ (WithLp.ofLp (∑ i ∈ sm (χ l), w_maz (χ l) i • vseq (φ₂ (χ l + i)) t)) (c, e))
        atTop (𝓝 (mTilde c t e)) at hcomp
      simpa [vseq, ψ, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] using hcomp
    refine ⟨fun c ↦ ge_of_tendsto' (hpt_c c) (fun l ↦
      Finset.sum_nonneg fun i hi ↦
        mul_nonneg (hw_nn (χ l) i hi) ((hp_S (ψ (χ l + i))).2.2.1 c t ht_cc e)), ?_⟩
    let r_term : ℕ → ℕ → ℝ := fun l i ↦
      (∑ c : C, (p (ψ (χ l + i))).1 c t (tail e) +
        ∑ c : C, (p (ψ (χ l + i))).1 c t (head e)) / 2
    let r_comb : ℕ → ℝ := fun l ↦ ∑ i ∈ sm (χ l), w_maz (χ l) i * r_term l i
    have hr_comb_lim : Tendsto r_comb atTop (𝓝 (rStar t e)) := by
      have hbase : Tendsto (fun j ↦ (∑ c : C, (p (φ₁ j)).1 c t (tail e) +
          ∑ c : C, (p (φ₁ j)).1 c t (head e)) / 2) atTop (𝓝 (rStar t e)) :=
        ((tendsto_finsetSum Finset.univ fun c _ ↦ hρStar_lim c t ht_cc (tail e)).add
          (tendsto_finsetSum Finset.univ fun c _ ↦ hρStar_lim c t ht_cc (head e))).div_const 2
      rw [Metric.tendsto_atTop] at hbase ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hbase (ε / 2) (half_pos hε)
      obtain ⟨L, hL⟩ := eventually_atTop.mp (hχ.tendsto_atTop.eventually_ge_atTop N)
      refine ⟨L, fun l hl ↦ ?_⟩
      have hsum1 : ∑ i ∈ sm (χ l), w_maz (χ l) i = 1 := hw_sum (χ l)
      calc
        dist (r_comb l) (rStar t e)
            = |∑ i ∈ sm (χ l), w_maz (χ l) i * (r_term l i - rStar t e)| := by
              rw [Real.dist_eq]
              congr 1
              simp only [r_comb, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1, one_mul]
        _ ≤ ∑ i ∈ sm (χ l), |w_maz (χ l) i * (r_term l i - rStar t e)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ sm (χ l), w_maz (χ l) i * (ε / 2) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            rw [abs_mul, abs_of_nonneg (hw_nn (χ l) i hi)]
            have hidx : N ≤ φ₂ (χ l + i) :=
              (hL l hl).trans ((Nat.le_add_right (χ l) i).trans (hφ₂.id_le (χ l + i)))
            have hlt := hN (φ₂ (χ l + i)) hidx
            rw [Real.dist_eq] at hlt
            exact mul_le_mul_of_nonneg_left hlt.le (hw_nn (χ l) i hi)
        _ = ε / 2 := by rw [← Finset.sum_mul, hsum1, one_mul]
        _ < ε := half_lt_self hε
    have hr_term_nn : ∀ l, ∀ i ∈ sm (χ l), r_term l i ∈ Set.Ici (0 : ℝ) := fun l i _ ↦
      div_nonneg (add_nonneg
        (Finset.sum_nonneg fun c _ ↦ (hp_S (ψ (χ l + i))).2.1 c t ht_cc (tail e))
        (Finset.sum_nonneg fun c _ ↦ (hp_S (ψ (χ l + i))).2.1 c t ht_cc (head e))) (by norm_num)
    have hr_comb_nn : ∀ l, r_comb l ∈ Set.Ici (0 : ℝ) := fun l ↦
      Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw_nn (χ l) i hi) (hr_term_nn l i hi)
    have hQ_lim : Tendsto (fun l ↦ Q t e (r_comb l)) atTop (𝓝 (Q t e (rStar t e))) :=
      ((hQ_cont t ht_cc e).continuousWithinAt (hrStar_nn t ht_cc e)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hr_comb_lim
          (Eventually.of_forall hr_comb_nn))
    have hm_sum_lim : Tendsto
        (fun l ↦ ∑ i ∈ sm (χ l), w_maz (χ l) i * ∑ c : C, (p (ψ (χ l + i))).2 c t e)
        atTop (𝓝 (∑ c : C, mTilde c t e)) := by
      have hsum_lim := tendsto_finsetSum Finset.univ fun c _ ↦ hpt_c c
      refine hsum_lim.congr fun l ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
    refine le_of_tendsto_of_tendsto' hm_sum_lim hQ_lim fun l ↦ ?_
    calc
      ∑ i ∈ sm (χ l), w_maz (χ l) i * ∑ c : C, (p (ψ (χ l + i))).2 c t e
          ≤ ∑ i ∈ sm (χ l), w_maz (χ l) i • Q t e (r_term l i) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            rw [smul_eq_mul]
            exact mul_le_mul_of_nonneg_left
              ((hp_S (ψ (χ l + i))).2.2.2 t ht_cc e) (hw_nn (χ l) i hi)
      _ ≤ Q t e (∑ i ∈ sm (χ l), w_maz (χ l) i • r_term l i) :=
          (hQ_conc t ht_cc e).le_map_sum (hw_nn (χ l)) (hw_sum (χ l)) (hr_term_nn l)
      _ = Q t e (r_comb l) := by simp only [r_comb, smul_eq_mul]
  let G : Set ℝ :=
    {t | ∀ e : E, (∀ c : C, 0 ≤ mTilde c t e) ∧ ∑ c : C, mTilde c t e ≤ Q t e (rStar t e)}
  let mStar : C → ℝ → E → ℝ := fun c t e ↦ if t ∈ G then mTilde c t e else 0
  have hmStar_ae : ∀ c : C, mStar c =ᵐ[μ] mTilde c := by
    intro c
    filter_upwards [hmTilde_good] with t ht
    have htG : t ∈ G := ht
    ext e
    simp [mStar, htG]
  have hQ_rStar_meas : ∀ e : E, AEStronglyMeasurable (fun t ↦ Q t e (rStar t e)) μ := by
    intro e
    have hρ_meas : ∀ c v, AEStronglyMeasurable (fun t ↦ ρStar c t v) μ := fun c v ↦
      ((hρStar_cont c v).aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)
    have hr_meas : AEStronglyMeasurable (fun t ↦ rStar t e) μ := by
      have hsum : AEStronglyMeasurable (fun t ↦
          ∑ c : C, ρStar c t (tail e) + ∑ c : C, ρStar c t (head e)) μ := by
        have h1 : AEStronglyMeasurable (fun t ↦ ∑ c : C, ρStar c t (tail e)) μ := by
          convert Finset.aestronglyMeasurable_sum Finset.univ fun c _ ↦ hρ_meas c (tail e) using 1
          ext t; simp
        have h2 : AEStronglyMeasurable (fun t ↦ ∑ c : C, ρStar c t (head e)) μ := by
          convert Finset.aestronglyMeasurable_sum Finset.univ fun c _ ↦ hρ_meas c (head e) using 1
          ext t; simp
        exact h1.add h2
      exact (continuous_id.div_const 2).comp_aestronglyMeasurable hsum
    have hρ_bdd : ∀ c, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v,
        ρStar c t v ≤ ∑ w : V, max (ρ₀ c w) 0 := fun c t ht v ↦
      le_of_tendsto' (hρStar_lim c t ht v) fun j ↦
        (Finset.single_le_sum (fun w _ ↦ (hp_S (φ₁ j)).2.1 c t ht w) (Finset.mem_univ v)).trans
          (((hp_S (φ₁ j)).1 c).sum_eq ht ▸ Finset.sum_le_sum fun w _ ↦ le_max_left _ _)
    have hr_bdd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        rStar t e ≤ ∑ c : C, ∑ w : V, max (ρ₀ c w) 0 := fun t ht ↦ by
      have h1 : ∑ c : C, ρStar c t (tail e) ≤ ∑ c : C, ∑ w : V, max (ρ₀ c w) 0 :=
        Finset.sum_le_sum fun c _ ↦ hρ_bdd c t ht (tail e)
      have h2 : ∑ c : C, ρStar c t (head e) ≤ ∑ c : C, ∑ w : V, max (ρ₀ c w) 0 :=
        Finset.sum_le_sum fun c _ ↦ hρ_bdd c t ht (head e)
      have hnn : 0 ≤ ∑ c : C, ∑ w : V, max (ρ₀ c w) 0 :=
        Finset.sum_nonneg fun c _ ↦ Finset.sum_nonneg fun w _ ↦ le_max_right _ _
      dsimp [rStar]
      linarith
    exact aestronglyMeasurable_caratheodory (hQ_meas e) (fun t ht ↦ hQ_cont t ht e)
      hr_meas (fun t ht ↦ hrStar_nn t ht e) hr_bdd
  have hG_nullMeas : NullMeasurableSet G μ := by
    have hGe : ∀ e : E, NullMeasurableSet
        {t | (∀ c : C, 0 ≤ mTilde c t e) ∧ ∑ c : C, mTilde c t e ≤ Q t e (rStar t e)} μ := by
      intro e
      have h1 : NullMeasurableSet {t | ∀ c : C, 0 ≤ mTilde c t e} μ := by
        have heq : {t | ∀ c : C, 0 ≤ mTilde c t e} = ⋂ c : C, {t | 0 ≤ mTilde c t e} := by
          ext t; simp
        rw [heq]
        refine NullMeasurableSet.iInter fun c ↦ nullMeasurableSet_le aemeasurable_const ?_
        exact ((continuous_apply e).comp_aestronglyMeasurable (hmTilde_meas c)).aemeasurable
      have h2 : NullMeasurableSet {t | ∑ c : C, mTilde c t e ≤ Q t e (rStar t e)} μ := by
        refine nullMeasurableSet_le ?_ (hQ_rStar_meas e).aemeasurable
        have hsum_meas : AEStronglyMeasurable (fun t ↦ ∑ c : C, mTilde c t e) μ := by
          convert Finset.aestronglyMeasurable_sum Finset.univ fun c _ ↦
            (continuous_apply e).comp_aestronglyMeasurable (hmTilde_meas c) using 1
          ext t; simp
        exact hsum_meas.aemeasurable
      exact h1.inter h2
    have hG_eq : G = ⋂ e : E,
        {t | (∀ c : C, 0 ≤ mTilde c t e) ∧ ∑ c : C, mTilde c t e ≤ Q t e (rStar t e)} := by
      ext t; simp [G]
    rw [hG_eq]
    exact NullMeasurableSet.iInter hGe
  have hmStar_meas : ∀ c : C, AEStronglyMeasurable (mStar c) μ := fun c ↦ by
    have heq : mStar c = G.indicator (mTilde c) := by
      ext t e
      by_cases htG : t ∈ G <;> simp [mStar, Set.indicator, htG]
    rw [heq]
    exact (hmTilde_meas c).indicator₀ hG_nullMeas
  have hmStar_int : ∀ c : C, IntervalIntegrable (mStar c) volume 0 1 := fun c ↦ by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one' ℝ)]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one' ℝ)).mp
      (hmTilde_int c)).congr_fun_ae (hmStar_ae c).symm
  have hmStar_traj : ∀ c : C,
      IsContinuousNetworkTraj tail head (ρ₀ c) (ρ₁ c) (ρStar c) (mStar c) := by
    intro c
    refine ⟨hmStar_meas c, hmStar_int c, fun t ht v ↦ ?_, ?_⟩
    · let ψ_t : ℝ → ℝ := fun s ↦ if s ≤ t then (1 : ℝ) else 0
      have hψ_meas : AEStronglyMeasurable ψ_t μ :=
        (Measurable.ite measurableSet_Iic measurable_const measurable_const).aestronglyMeasurable
      have hψ_bdd : ∃ K : ℝ, ∀ᵐ s ∂μ, |ψ_t s| ≤ K :=
        ⟨1, Eventually.of_forall fun s ↦ by dsimp [ψ_t]; split_ifs <;> norm_num⟩
      have hlim_lhs :
          Tendsto (fun l ↦ (p (ψ l)).1 c t v) atTop (𝓝 (ρStar c t v)) :=
        (hρStar_lim c t ht v).comp hφ₂.tendsto_atTop
      have hlim_edge : ∀ e : E,
          Tendsto (fun l ↦ ∫ s in (0 : ℝ)..t, (p (ψ l)).2 c s e) atTop
            (𝓝 (∫ s in (0 : ℝ)..t, mTilde c s e)) := by
        intro e
        have hm_lim := hm_weakStar c e ψ_t hψ_meas hψ_bdd
        have hcoord_tilde : IntervalIntegrable (fun s ↦ mTilde c s e) volume 0 1 :=
          ⟨(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E ↦ ℝ) e).integrable_comp
            (hmTilde_int c).1,
           (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E ↦ ℝ) e).integrable_comp
            (hmTilde_int c).2⟩
        have hcoord_seq : ∀ l, IntervalIntegrable (fun s ↦ (p (ψ l)).2 c s e) volume 0 1 :=
          fun l ↦
            ⟨(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E ↦ ℝ) e).integrable_comp
              ((hp_S (ψ l)).1 c).2.1.1,
             (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E ↦ ℝ) e).integrable_comp
              ((hp_S (ψ l)).1 c).2.1.2⟩
        have h1 := hm_lim
        simp_rw [ψ_t, integral_zero_one_mul_ite_le (hcoord_seq _) ht,
          integral_zero_one_mul_ite_le hcoord_tilde ht] at h1
        exact h1
      have hlim_div :
          Tendsto
            (fun l ↦ ρ₀ c v + ∫ s in (0 : ℝ)..t, networkDivergence tail head ((p (ψ l)).2 c s) v)
            atTop (𝓝 (ρ₀ c v + ∫ s in (0 : ℝ)..t, networkDivergence tail head (mTilde c s) v)) := by
        have hdiv_seq : ∀ l,
            (∫ s in (0 : ℝ)..t, networkDivergence tail head ((p (ψ l)).2 c s) v) =
              (∑ e with head e = v, ∫ s in (0 : ℝ)..t, (p (ψ l)).2 c s e) -
              (∑ e with tail e = v, ∫ s in (0 : ℝ)..t, (p (ψ l)).2 c s e) := by
          intro l
          have hc : ∀ e : E, IntervalIntegrable (fun s ↦ (p (ψ l)).2 c s e) volume 0 t :=
            fun e ↦
              ⟨(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E ↦ ℝ) e).integrable_comp
                (((hp_S (ψ l)).1 c).2.1.mono_set
                  (Set.uIcc_subset_uIcc_left (Set.uIcc_of_le (zero_le_one' ℝ) ▸ ht))).1,
               (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E ↦ ℝ) e).integrable_comp
                (((hp_S (ψ l)).1 c).2.1.mono_set
                  (Set.uIcc_subset_uIcc_left (Set.uIcc_of_le (zero_le_one' ℝ) ▸ ht))).2⟩
          have hint_h :
              IntervalIntegrable (fun s ↦ ∑ e with head e = v, (p (ψ l)).2 c s e) volume 0 t := by
            convert IntervalIntegrable.sum (Finset.univ.filter fun e ↦ head e = v)
              fun e _ ↦ hc e using 1
            ext s
            simp
          have hint_t :
              IntervalIntegrable (fun s ↦ ∑ e with tail e = v, (p (ψ l)).2 c s e) volume 0 t := by
            convert IntervalIntegrable.sum (Finset.univ.filter fun e ↦ tail e = v)
              fun e _ ↦ hc e using 1
            ext s
            simp
          simp_rw [networkDivergence_apply]
          rw [intervalIntegral.integral_sub hint_h hint_t,
            intervalIntegral.integral_finsetSum
              (s := Finset.univ.filter fun e ↦ head e = v) fun e _ ↦ hc e,
            intervalIntegral.integral_finsetSum
              (s := Finset.univ.filter fun e ↦ tail e = v) fun e _ ↦ hc e]
        have hdiv_tilde :
            (∫ s in (0 : ℝ)..t, networkDivergence tail head (mTilde c s) v) =
              (∑ e with head e = v, ∫ s in (0 : ℝ)..t, mTilde c s e) -
              (∑ e with tail e = v, ∫ s in (0 : ℝ)..t, mTilde c s e) := by
          have hc : ∀ e : E, IntervalIntegrable (fun s ↦ mTilde c s e) volume 0 t :=
            fun e ↦
              ⟨(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E ↦ ℝ) e).integrable_comp
                ((hmTilde_int c).mono_set
                  (Set.uIcc_subset_uIcc_left (Set.uIcc_of_le (zero_le_one' ℝ) ▸ ht))).1,
               (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E ↦ ℝ) e).integrable_comp
                ((hmTilde_int c).mono_set
                  (Set.uIcc_subset_uIcc_left (Set.uIcc_of_le (zero_le_one' ℝ) ▸ ht))).2⟩
          have hint_h :
              IntervalIntegrable (fun s ↦ ∑ e with head e = v, mTilde c s e) volume 0 t := by
            convert IntervalIntegrable.sum (Finset.univ.filter fun e ↦ head e = v)
              fun e _ ↦ hc e using 1
            ext s
            simp
          have hint_t :
              IntervalIntegrable (fun s ↦ ∑ e with tail e = v, mTilde c s e) volume 0 t := by
            convert IntervalIntegrable.sum (Finset.univ.filter fun e ↦ tail e = v)
              fun e _ ↦ hc e using 1
            ext s
            simp
          simp_rw [networkDivergence_apply]
          rw [intervalIntegral.integral_sub hint_h hint_t,
            intervalIntegral.integral_finsetSum
              (s := Finset.univ.filter fun e ↦ head e = v) fun e _ ↦ hc e,
            intervalIntegral.integral_finsetSum
              (s := Finset.univ.filter fun e ↦ tail e = v) fun e _ ↦ hc e]
        simp_rw [hdiv_seq, hdiv_tilde]
        exact tendsto_const_nhds.add
          ((tendsto_finsetSum _ fun e _ ↦ hlim_edge e).sub
            (tendsto_finsetSum _ fun e _ ↦ hlim_edge e))
      have hlim_lhs' : Tendsto
          (fun l ↦ ρ₀ c v + ∫ s in (0 : ℝ)..t, networkDivergence tail head ((p (ψ l)).2 c s) v)
          atTop (𝓝 (ρStar c t v)) :=
        hlim_lhs.congr fun l ↦ ((hp_S (ψ l)).1 c).2.2.1 t ht v
      have heq_tilde :
          ρStar c t v = ρ₀ c v + ∫ s in (0 : ℝ)..t, networkDivergence tail head (mTilde c s) v :=
        tendsto_nhds_unique hlim_lhs' hlim_div
      have hint_eq :
          (∫ s in (0 : ℝ)..t, networkDivergence tail head (mStar c s) v) =
            ∫ s in (0 : ℝ)..t, networkDivergence tail head (mTilde c s) v := by
        rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
        refine setIntegral_congr_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp ?_)
        filter_upwards [ae_restrict_of_ae_restrict_of_subset
          (Set.Ioc_subset_Ioc_right ht.2) (hmStar_ae c)] with s hs
        rw [hs]
      rw [heq_tilde, hint_eq]
    · ext v
      have h1 := (hρStar_lim c 1 (right_mem_Icc.mpr (zero_le_one' ℝ)) v).comp hφ₂.tendsto_atTop
      have h1' : Tendsto (fun _ : ℕ ↦ ρ₁ c v) atTop (𝓝 (ρStar c 1 v)) :=
        h1.congr fun l ↦ by
          dsimp only [Function.comp_apply, ψ]
          rw [((hp_S (φ₁ (φ₂ l))).1 c).2.2.2]
      exact (tendsto_const_nhds_iff.mp h1').symm
  have hmStar_nn : ∀ c, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : E, 0 ≤ mStar c t e := by
    intro c t _ e
    dsimp [mStar]
    split_ifs with htG
    · exact (htG e).1 c
    · exact le_rfl
  have hmStar_cap : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : E,
      ∑ c : C, mStar c t e ≤ Q t e (rStar t e) := by
    intro t ht e
    by_cases htG : t ∈ G
    · simp only [mStar, htG, ↓reduceIte]
      exact (htG e).2
    · simp only [mStar, htG, ↓reduceIte, Finset.sum_const_zero]
      exact hQ_nn t ht e
  have hpStar_mem : (ρStar, mStar) ∈ S :=
    ⟨hmStar_traj, hρStar_nn, hmStar_nn, hmStar_cap⟩
  have hρStar_meas : ∀ c : C, AEStronglyMeasurable (ρStar c) μ := fun c ↦
    (hmStar_traj c).aestronglyMeasurable
  have hρStar_ae_nn : ∀ c : C, ∀ᵐ t ∂μ, ∀ v : V, 0 ≤ ρStar c t v := fun c ↦
    (ae_restrict_iff' measurableSet_Ioc).mpr
      (Eventually.of_forall fun t ht ↦ hρStar_nn c t (Ioc_subset_Icc_self ht))
  have hρ_seq_meas : ∀ c k, AEStronglyMeasurable ((p (ψ k)).1 c) μ := fun c k ↦
    ((hp_S (ψ k)).1 c).aestronglyMeasurable
  have hρ_seq_nn : ∀ c k, ∀ᵐ t ∂μ, ∀ v : V, 0 ≤ (p (ψ k)).1 c t v := fun c k ↦
    (ae_restrict_iff' measurableSet_Ioc).mpr
      (Eventually.of_forall fun t ht ↦ (hp_S (ψ k)).2.1 c t (Ioc_subset_Icc_self ht))
  have hρ_seq_bdd : ∀ c : C, ∃ M_ρ : ℝ, ∀ k, ∀ᵐ t ∂μ, ∀ v : V, (p (ψ k)).1 c t v ≤ M_ρ := by
    intro c
    refine ⟨∑ v : V, max (ρ₀ c v) 0, fun k ↦ (ae_restrict_iff' measurableSet_Ioc).mpr
      (Eventually.of_forall fun t ht v ↦ ?_)⟩
    have ht_cc : t ∈ Set.Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
    calc
      (p (ψ k)).1 c t v ≤ ∑ w : V, (p (ψ k)).1 c t w :=
        Finset.single_le_sum (fun w _ ↦ (hp_S (ψ k)).2.1 c t ht_cc w) (Finset.mem_univ v)
      _ = ∑ w : V, ρ₀ c w := ((hp_S (ψ k)).1 c).sum_eq ht_cc
      _ ≤ ∑ w : V, max (ρ₀ c w) 0 := Finset.sum_le_sum fun w _ ↦ le_max_left _ _
  have hρ_seq_tendsto : ∀ c v, ∀ᵐ t ∂μ,
      Tendsto (fun k ↦ (p (ψ k)).1 c t v) atTop (𝓝 (ρStar c t v)) := fun c v ↦
    (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht ↦
      (hρStar_lim c t (Ioc_subset_Icc_self ht) v).comp hφ₂.tendsto_atTop)
  have hlsc : J (ρStar, mTilde) ≤ liminf (fun k ↦ J (p (ψ k))) atTop :=
    multiCommodityNetworkAction_le_liminf tail head w hρ_seq_meas (fun c k ↦ ((hp_S (ψ k)).1 c).1)
      hρStar_meas hmTilde_int hρ_seq_nn hρStar_ae_nn hρ_seq_bdd hρ_seq_tendsto hm_weakStar
  have hliminf_le : liminf (fun k ↦ J (p (ψ k))) atTop ≤ α := by
    have hupper : Tendsto (fun k ↦ α + ((ψ k : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 α) := by
      have hinv : Tendsto (fun k ↦ ((ψ k : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
        have hcast : (fun k : ℕ ↦ ((ψ k : ℝ≥0∞) + 1)⁻¹) =
            (fun n : ℕ ↦ (n : ℝ≥0∞)⁻¹) ∘ (fun k ↦ ψ k + 1) := by
          ext k
          simp
        rw [hcast]
        exact ENNReal.tendsto_inv_nat_nhds_zero.comp
          ((tendsto_add_atTop_nat 1).comp hψ_mono.tendsto_atTop)
      simpa using tendsto_const_nhds.add hinv
    rw [← hupper.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun k ↦ (hp_lt (ψ k)).le)
  have hj_eq : J (ρStar, mStar) = J (ρStar, mTilde) :=
    multiCommodityNetworkAction_congr_ae tail head w (fun _ ↦ EventuallyEq.rfl) hmStar_ae
  have hj_le : J (ρStar, mStar) ≤ α := hj_eq ▸ hlsc.trans hliminf_le
  refine ⟨(ρStar, mStar), hpStar_mem, fun q hq ↦ ?_, lt_of_le_of_lt (hj_le.trans hα_le) hp₀_lt⟩
  exact hj_le.trans (sInf_le (mem_image_of_mem J hq))

/-- **Existence of optimal single-commodity continuous-time dynamic network flows.** -/
theorem exists_isMinOn_continuousNetworkAction {V E : Type*} [Finite V] [Fintype E]
    [DecidableEq V] (tail head : E → V) (Q : ℝ → E → ℝ → ℝ)
    (hQ_meas : ∀ e : E, ∀ r ≥ 0,
      AEStronglyMeasurable (fun t ↦ Q t e r) (volume.restrict (Set.Ioc (0 : ℝ) 1)))
    (hQ_cont : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : E, ContinuousOn (Q t e) (Set.Ici 0))
    (hQ_bdd : ∃ M_Q : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : E, ∀ r ≥ 0, Q t e r ≤ M_Q)
    (hQ_conc : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : E, ConcaveOn ℝ (Set.Ici 0) (Q t e))
    (ρ₀ ρ₁ : V → ℝ)
    (hne : ∃ p₀ ∈ AdmissibleContinuousFlows tail head Q ρ₀ ρ₁,
      continuousNetworkAction tail head p₀.1 p₀.2 < ⊤) :
    ∃ pStar ∈ AdmissibleContinuousFlows tail head Q ρ₀ ρ₁,
      IsMinOn (fun p ↦ continuousNetworkAction tail head p.1 p.2)
        (AdmissibleContinuousFlows tail head Q ρ₀ ρ₁) pStar ∧
      continuousNetworkAction tail head pStar.1 pStar.2 < ⊤ := by
  obtain ⟨p₀, hp₀_mem, hp₀_lt⟩ := hne
  let w : PUnit.{1} → ℝ := fun _ ↦ 1
  have hne_multi : ∃ q₀ ∈ AdmissibleContinuousMultiFlows tail head Q
      (fun _ : PUnit.{1} ↦ ρ₀) (fun _ : PUnit.{1} ↦ ρ₁),
      multiCommodityNetworkAction tail head w q₀.1 q₀.2 < ⊤ := by
    refine ⟨(fun _ ↦ p₀.1, fun _ ↦ p₀.2),
      (mem_admissibleContinuousFlows_iff_multi tail head Q ρ₀ ρ₁ p₀).mp hp₀_mem, ?_⟩
    simpa [w, multiCommodityNetworkAction_punit] using hp₀_lt
  obtain ⟨⟨ρM, mM⟩, hmemM, hminM, hltM⟩ :=
    exists_isMinOn_multiCommodityNetworkAction tail head Q w hQ_meas hQ_cont hQ_bdd hQ_conc
      (fun _ : PUnit.{1} ↦ ρ₀) (fun _ : PUnit.{1} ↦ ρ₁) hne_multi
  let pStar : (ℝ → V → ℝ) × (ℝ → E → ℝ) := (ρM PUnit.unit, mM PUnit.unit)
  have hEq : (fun _ : PUnit.{1} ↦ pStar.1) = ρM ∧ (fun _ : PUnit.{1} ↦ pStar.2) = mM :=
    ⟨funext fun c ↦ by cases c; rfl, funext fun c ↦ by cases c; rfl⟩
  have hpStar_mem : pStar ∈ AdmissibleContinuousFlows tail head Q ρ₀ ρ₁ := by
    rw [mem_admissibleContinuousFlows_iff_multi, hEq.1, hEq.2]
    exact hmemM
  have hpStar_eq :
      continuousNetworkAction tail head pStar.1 pStar.2 =
        multiCommodityNetworkAction tail head w ρM mM := by
    rw [← multiCommodityNetworkAction_punit tail head pStar.1 pStar.2]
  have hltStar : continuousNetworkAction tail head pStar.1 pStar.2 < ⊤ := hpStar_eq ▸ hltM
  refine ⟨pStar, hpStar_mem, fun q hq ↦ ?_, hltStar⟩
  change continuousNetworkAction tail head pStar.1 pStar.2 ≤
    continuousNetworkAction tail head q.1 q.2
  rw [hpStar_eq, ← multiCommodityNetworkAction_punit tail head q.1 q.2]
  exact hminM (a := (fun _ ↦ q.1, fun _ ↦ q.2))
    ((mem_admissibleContinuousFlows_iff_multi tail head Q ρ₀ ρ₁ q).mp hq)

end Optimization
