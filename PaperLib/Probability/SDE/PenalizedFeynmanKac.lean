/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Process.Filtration
public import PaperLib.Analysis.ParabolicDirichlet.DoublePenalizedLimit
public import PaperLib.Probability.BrownianMotion.BesselProcess

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import PaperLib.Analysis.ParabolicDirichlet.ForwardPathChain
import PaperLib.Analysis.ParabolicDirichlet.WholeSpaceKernel
import PaperLib.Probability.SDE.DyadicStepEstimate
import PaperLib.Probability.SDE.PenalizedSemigroupEst

/-!
# Penalized Feynman–Kac Identification for Killed Drift-Diffusions

This module passes from the one-step dyadic Feynman–Kac error estimate
`PaperLib.ProbabilityTheory.one_step_feynman_kac_error` through the stopped dyadic telescoping
argument and the limits `n → ∞`, `m → ∞`, `t₁ ↑ t`, and `k → ∞` to identify the killed
drift-diffusion expectation of a compactly supported continuous test function `φ` with the
integral against `TauCeti.PDE.parabolicDirichletKernel`.

## Main results

* `PaperLib.ProbabilityTheory.measurableSet_stay_in_bounded_open`: measurability of the event that
  a continuous path remains in a bounded open space-time domain `Q` over `[0, t]`.
* `PaperLib.ProbabilityTheory.integral_killed_drift_diffusion_eq_parabolicDirichletKernel`:
  for any `[0, 1]`-valued continuous test function `φ` compactly supported in `spaceTimeSlice Q t`,
  the expectation of `φ (X_t)` on the event `{X_0 ∈ A ∧ ∀ s ∈ [0, t], (s, X_s) ∈ Q}` equals the
  iterated integral against `parabolicDirichletKernel Q b 0 (X_0) t y * φ y`.

## References

* A. Friedman, *Stochastic Differential Equations and Applications*, Vol. 1, Academic Press,
  New York (1975), Ch. 6.
* N. Ikeda and S. Watanabe, *Stochastic Differential Equations and Diffusion Processes*, 2nd ed.,
  North-Holland Mathematical Library **24**, North-Holland, Amsterdam (1989), Ch. IV & Ch. VI.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set TauCeti TauCeti.PDE Topology
open scoped ENNReal NNReal

namespace PaperLib.ProbabilityTheory

section StaySetHelpers

private lemma stopped_sum_cases (N : ℕ) (a : ℕ → ℝ) (P_mid : ℕ → Prop) [DecidablePred P_mid] :
    ((∀ r < N, P_mid r) ∧
      a 0 + ∑ j ∈ Finset.range N, (if ∀ r ≤ j, P_mid r then a (j + 1) - a j else 0) = a N) ∨
    (∃ j < N, ¬ P_mid j ∧
      a 0 + ∑ l ∈ Finset.range N, (if ∀ r ≤ l, P_mid r then a (l + 1) - a l else 0) = a j) := by
  induction N with
  | zero =>
    exact Or.inl ⟨fun r hr ↦ (Nat.not_lt_zero r hr).elim, by simp⟩
  | succ N ih =>
    rcases ih with ⟨hall, hsum⟩ | ⟨j, hj, hnot, hsum⟩
    · by_cases hN : P_mid N
      · have hle : ∀ r ≤ N, P_mid r := fun r hr ↦
          hr.lt_or_eq.elim (hall r) (fun heq ↦ heq ▸ hN)
        refine Or.inl ⟨fun r hr ↦ hle r (Nat.lt_succ_iff.mp hr), ?_⟩
        rw [Finset.sum_range_succ]
        split_ifs
        linarith
      · have hnotle : ¬ ∀ r ≤ N, P_mid r := fun h ↦ hN (h N le_rfl)
        refine Or.inr ⟨N, Nat.lt_succ_self N, hN, ?_⟩
        rw [Finset.sum_range_succ]
        split_ifs
        rw [add_zero, hsum]
    · have hnotle : ¬ ∀ r ≤ N, P_mid r := fun h ↦ hnot (h j hj.le)
      refine Or.inr ⟨j, Nat.lt_succ_of_lt hj, hnot, ?_⟩
      rw [Finset.sum_range_succ]
      split_ifs
      rw [add_zero, hsum]

private lemma measurableSet_forall_Icc_closed {ι Ω : Type*} [Finite ι] {mΩ : MeasurableSpace Ω}
    {X : Ω → ℝ≥0 → EuclideanSpace ℝ ι} (hX_cont : ∀ ω, Continuous (X ω))
    (hX_meas : ∀ s : ℝ≥0, Measurable (fun ω ↦ X ω s))
    {F : Set (ℝ × EuclideanSpace ℝ ι)} (hF : IsClosed F) (t : ℝ≥0) :
    MeasurableSet {ω | ∀ s ∈ Icc (0 : ℝ≥0) t, ((s : ℝ), X ω s) ∈ F} := by
  have heq : {ω | ∀ s ∈ Icc (0 : ℝ≥0) t, ((s : ℝ), X ω s) ∈ F} =
      {ω | ((0 : ℝ), X ω 0) ∈ F} ∩ {ω | ((t : ℝ), X ω t) ∈ F} ∩
      ⋂ (q : ℚ) (_ : (0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ (t : ℝ)),
        {ω | (((q : ℝ).toNNReal : ℝ), X ω (q : ℝ).toNNReal) ∈ F} := by
    ext ω
    simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
    constructor
    · intro h
      refine ⟨⟨h 0 ⟨le_rfl, zero_le⟩, h t ⟨zero_le, le_rfl⟩⟩, fun q ⟨hq0, hqt⟩ ↦ ?_⟩
      exact h (q : ℝ).toNNReal ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr hqt⟩
    · rintro ⟨⟨h0, ht⟩, hq⟩ s hs
      rcases eq_or_lt_of_le hs.1 with rfl | hs0
      · exact h0
      rcases eq_or_lt_of_le hs.2 with rfl | hst
      · exact ht
      have hpath : Continuous (fun r : ℝ ↦ (r, X ω r.toNNReal)) :=
        continuous_id.prodMk ((hX_cont ω).comp continuous_real_toNNReal)
      have hmem : ∀ n : ℕ, ∃ q : ℚ,
          max (0 : ℝ) ((s : ℝ) - 1 / ((n : ℝ) + 1)) < (q : ℝ) ∧
          (q : ℝ) < min (t : ℝ) ((s : ℝ) + 1 / ((n : ℝ) + 1)) := fun n ↦ by
        refine exists_rat_btwn ?_
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        have hs0' : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs0
        have hst' : (s : ℝ) < (t : ℝ) := by exact_mod_cast hst
        exact lt_min (max_lt (hs0'.trans hst') (by linarith))
          (max_lt (by linarith) (by linarith))
      choose q hq_lo hq_hi using hmem
      have hqtend : Tendsto (fun n : ℕ ↦ ((q n : ℝ))) atTop (𝓝 (s : ℝ)) := by
        refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        refine ⟨N, fun n hn ↦ ?_⟩
        have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
        have hlo : (s : ℝ) - 1 / ((n : ℝ) + 1) < (q n : ℝ) := (le_max_right _ _).trans_lt (hq_lo n)
        have hhi : (q n : ℝ) < (s : ℝ) + 1 / ((n : ℝ) + 1) := (hq_hi n).trans_le (min_le_right _ _)
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith, by linarith⟩
      have hF_seq : ∀ n : ℕ, (((q n : ℝ)), X ω (q n : ℝ).toNNReal) ∈ F := fun n ↦ by
        have hq0 : (0 : ℝ) ≤ (q n : ℝ) := ((le_max_left _ _).trans_lt (hq_lo n)).le
        have hqt : (q n : ℝ) ≤ (t : ℝ) := ((hq_hi n).trans_le (min_le_left _ _)).le
        simpa only [Real.coe_toNNReal _ hq0] using hq (q n) ⟨hq0, hqt⟩
      have hlim := hF.mem_of_tendsto (hpath.continuousAt.tendsto.comp hqtend)
        (Eventually.of_forall hF_seq)
      simpa only [Real.toNNReal_coe] using hlim
  rw [heq]
  have hpt : ∀ r : ℝ≥0, MeasurableSet {ω | ((r : ℝ), X ω r) ∈ F} := fun r ↦
    (measurable_const.prodMk (hX_meas r)) hF.measurableSet
  exact ((hpt 0).inter (hpt t)).inter
    (MeasurableSet.iInter fun q ↦ MeasurableSet.iInter fun _ ↦ hpt _)

private lemma iUnion_clStay_eq_stay {ι Ω : Type*} [Fintype ι]
    {Q : Set (ℝ × EuclideanSpace ℝ ι)} (hQ : IsBoundedOpenSpaceTime Q)
    (X : Ω → ℝ≥0 → EuclideanSpace ℝ ι) (hX_cont : ∀ ω, Continuous (X ω)) (t : ℝ≥0) :
    (⋃ k : ℕ, {ω | ∀ s ∈ Icc (0 : ℝ≥0) t,
        ((s : ℝ), X ω s) ∈ closure (domainExhaustion Q (2 * k + 1))}) =
      {ω | ∀ s ∈ Icc (0 : ℝ≥0) t, ((s : ℝ), X ω s) ∈ Q} := by
  ext ω
  simp only [mem_iUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨k, hk⟩ s hs
    exact domainExhaustion_subset Q (2 * k + 2)
      (closure_domainExhaustion_subset Q (2 * k + 1) (hk s hs))
  · intro hQ_path
    have hcomp : IsCompact (Icc (0 : ℝ≥0) t) := isCompact_Icc
    have hne : (Icc (0 : ℝ≥0) t).Nonempty := ⟨0, le_rfl, zero_le⟩
    have hf_cont : Continuous (fun s : ℝ≥0 ↦ Metric.infDist ((s : ℝ), X ω s) Qᶜ) :=
      (Metric.continuous_infDist_pt Qᶜ).comp
        (NNReal.continuous_coe.prodMk (hX_cont ω))
    obtain ⟨s₀, hs₀, hmin⟩ := hcomp.exists_isMinOn hne hf_cont.continuousOn
    have hpos : 0 < Metric.infDist ((s₀ : ℝ), X ω s₀) Qᶜ := by
      have hne_c : Qᶜ.Nonempty := by
        obtain ⟨R, hR⟩ := hQ.isBounded.subset_closedBall (0 : ℝ × EuclideanSpace ℝ ι)
        refine ⟨(R + 1, 0), fun hmem ↦ ?_⟩
        have hle := Metric.mem_closedBall.mp (hR hmem)
        have h1 : |R + 1| ≤ dist ((R + 1 : ℝ), (0 : EuclideanSpace ℝ ι)) 0 := by
          rw [Prod.dist_eq]
          exact (le_max_left _ _).trans_eq' (by simp)
        have hR_nn : 0 ≤ R := by
          have : dist ((s₀ : ℝ), X ω s₀) 0 ≤ R := Metric.mem_closedBall.mp (hR (hQ_path s₀ hs₀))
          exact dist_nonneg.trans this
        linarith [abs_of_nonneg (show 0 ≤ R + 1 by linarith)]
      exact (hQ.isOpen.isClosed_compl.notMem_iff_infDist_pos hne_c).mp
        (fun hc ↦ hc (hQ_path s₀ hs₀))
    have htend : Tendsto (fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ (2 * k + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_atTop_mono (fun k : ℕ ↦ (by omega : k ≤ 2 * k + 1)) tendsto_id)
    obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds hpos)).exists
    refine ⟨k, fun s hs ↦ subset_closure ?_⟩
    refine ⟨hQ_path s hs, ?_⟩
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact hk.trans_le (hmin hs)

/-- The event that a continuous measurable process stays inside a bounded open space-time domain `Q`
over `[0, t]` is measurable. -/
theorem measurableSet_stay_in_bounded_open {ι Ω : Type*} [Finite ι]
    {mΩ : MeasurableSpace Ω} {Q : Set (ℝ × EuclideanSpace ℝ ι)} (hQ : IsBoundedOpenSpaceTime Q)
    {X : Ω → ℝ≥0 → EuclideanSpace ℝ ι} (hX_cont : ∀ ω, Continuous (X ω))
    (hX_meas : ∀ s : ℝ≥0, Measurable (fun ω ↦ X ω s)) (t : ℝ≥0) :
    MeasurableSet {ω | ∀ s ∈ Icc (0 : ℝ≥0) t, ((s : ℝ), X ω s) ∈ Q} := by
  have := Fintype.ofFinite ι
  rw [← iUnion_clStay_eq_stay hQ X hX_cont t]
  exact MeasurableSet.iUnion fun _ ↦
    measurableSet_forall_Icc_closed hX_cont hX_meas isClosed_closure t

private lemma integrable_and_integral_parabolicDirichletKernel_le_one_all
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {Q : Set (ℝ × EuclideanSpace ℝ ι)} (hQ : IsBoundedOpenSpaceTime Q)
    {α M L : ℝ} {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : IsParabolicDriftOn Q α M L b) {t u : ℝ} (htu : t < u) (x : EuclideanSpace ℝ ι) :
    Integrable (fun y : EuclideanSpace ℝ ι ↦ parabolicDirichletKernel Q b t x u y) ∧
      ∫ y : EuclideanSpace ℝ ι, parabolicDirichletKernel Q b t x u y ≤ 1 := by
  by_cases hx : (t, x) ∈ Q
  · exact integrable_and_integral_parabolicDirichletKernel_le_one hQ hb htu hx
  · have hzero : (fun y : EuclideanSpace ℝ ι ↦ parabolicDirichletKernel Q b t x u y) = 0 := by
      ext y
      exact parabolicDirichletKernel_eq_zero_of_not_mem Q b fun h ↦ hx h.2.1
    rw [hzero]
    exact ⟨integrable_zero _ _ _, by simp⟩

private lemma penalizedVal_le_zero_pot {ι : Type*} [Fintype ι]
    {Q : Set (ℝ × EuclideanSpace ℝ ι)}
    {α M L : ℝ} {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : IsParabolicDriftOn Q α M L b) (k m : ℕ) {u : ℝ}
    {φ : EuclideanSpace ℝ ι → ℝ} (hφ_cont : Continuous φ)
    (hφ_01 : ∀ y, 0 ≤ φ y ∧ φ y ≤ 1) (s : ℝ) (z : EuclideanSpace ℝ ι) :
    penalizedVal Q b k m u φ s z ≤ penalizedVal Q b k 0 u φ s z := by
  obtain ⟨_, _, _, hglob⟩ := exists_stage_drift_pot hb k
  rcases lt_or_ge s u with hsu | hus
  · have hφ_bd : ∀ y, |φ y| ≤ 1 := fun y ↦ by
      rw [abs_of_nonneg (hφ_01 y).1]; exact (hφ_01 y).2
    rw [penalizedVal_eq_leviSemigroup, penalizedVal_eq_leviSemigroup,
      leviSemigroup_eq_integral_kernel (hglob m) hsu z hφ_cont hφ_bd,
      leviSemigroup_eq_integral_kernel (hglob 0) hsu z hφ_cont hφ_bd]
    have hint_m : Integrable (fun y ↦ wholeSpacePenalizedKernel (localizedDrift Q b k)
        (fun r w ↦ (m : ℝ) * killingProfile Q k r w) s z u y * φ y) := by
      have hp := integrable_wholeSpacePenalizedKernel (hglob m) hsu z
      refine hp.mono' (hp.aestronglyMeasurable.mul hφ_cont.aestronglyMeasurable)
        (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (wholeSpacePenalizedKernel_nonneg (hglob m) _ _ _ _)
        (hφ_01 y).1)]
      exact mul_le_of_le_one_right (wholeSpacePenalizedKernel_nonneg (hglob m) _ _ _ _) (hφ_01 y).2
    have hint_0 : Integrable (fun y ↦ wholeSpacePenalizedKernel (localizedDrift Q b k)
        (fun r w ↦ ((0 : ℕ) : ℝ) * killingProfile Q k r w) s z u y * φ y) := by
      have hp := integrable_wholeSpacePenalizedKernel (hglob 0) hsu z
      refine hp.mono' (hp.aestronglyMeasurable.mul hφ_cont.aestronglyMeasurable)
        (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (wholeSpacePenalizedKernel_nonneg (hglob 0) _ _ _ _)
        (hφ_01 y).1)]
      exact mul_le_of_le_one_right (wholeSpacePenalizedKernel_nonneg (hglob 0) _ _ _ _) (hφ_01 y).2
    refine integral_mono hint_m hint_0 fun y ↦ mul_le_mul_of_nonneg_right ?_ (hφ_01 y).1
    exact wholeSpacePenalizedKernel_anti_pot (hglob 0) (hglob m)
      (fun r w ↦ by
        simp only [Nat.cast_zero, zero_mul]
        exact mul_nonneg (Nat.cast_nonneg m) (killingProfile_bounds Q k r w).1) s z u y
  · rw [penalizedVal_of_le Q b k m u φ s z hus, penalizedVal_of_le Q b k 0 u φ s z hus]

private lemma continuous_killingProfile {ι : Type*} [Fintype ι]
    {Q : Set (ℝ × EuclideanSpace ℝ ι)} {α M L : ℝ}
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : IsParabolicDriftOn Q α M L b) (k : ℕ) :
    Continuous (Function.uncurry (killingProfile Q k)) := by
  obtain ⟨_, _, _, hglob⟩ := exists_stage_drift_pot hb k
  have heq : Function.uncurry (killingProfile Q k) =
      Function.uncurry (fun r w ↦ ((1 : ℕ) : ℝ) * killingProfile Q k r w) := by
    ext ⟨r, w⟩; simp
  rw [heq]; exact (hglob 1).continuous_pot

private lemma intervalIntegral_killingProfile_eq_zero_iff {ι : Type*} [Fintype ι]
    {Q : Set (ℝ × EuclideanSpace ℝ ι)} {α M L : ℝ}
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : IsParabolicDriftOn Q α M L b) (k : ℕ) {x : ℝ≥0 → EuclideanSpace ℝ ι}
    (hx_cont : Continuous x) {t₁ : ℝ≥0} (ht₁ : 0 < t₁) :
    (∫ r in (0 : ℝ)..(t₁ : ℝ), killingProfile Q k r (x r.toNNReal)) = 0 ↔
      ∀ s ∈ Icc (0 : ℝ≥0) t₁, ((s : ℝ), x s) ∈ closure (domainExhaustion Q (2 * k + 1)) := by
  have hV_cont : Continuous (Function.uncurry (killingProfile Q k)) :=
    continuous_killingProfile hb k
  let f : ℝ → ℝ := fun r ↦ killingProfile Q k r (x r.toNNReal)
  have hf_cont : Continuous f := by
    change Continuous (Function.uncurry (killingProfile Q k) ∘ fun r : ℝ ↦ (r, x r.toNNReal))
    exact hV_cont.comp (continuous_id.prodMk (hx_cont.comp continuous_real_toNNReal))
  have hf_nn : ∀ r ∈ Icc (0 : ℝ) (t₁ : ℝ), 0 ≤ f r := fun r _ ↦ (killingProfile_bounds Q k r _).1
  have ht_pos : (0 : ℝ) < (t₁ : ℝ) := by exact_mod_cast ht₁
  constructor
  · intro hzero s hs
    rw [mem_closure_domainExhaustion_iff_killingProfile_eq_zero]
    have h0 := (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun r ↦ (killingProfile_bounds Q k r (x r.toNNReal)).1)
      (hf_cont.intervalIntegrable 0 (t₁ : ℝ))).mp hzero
    have hvan : ∀ r ∈ Icc (0 : ℝ) (t₁ : ℝ), f r = 0 := by
      intro r hr
      by_contra hne
      have hpos : 0 < f r := lt_of_le_of_ne (hf_nn r hr) (Ne.symm hne)
      have hopen : IsOpen {u : ℝ | 0 < f u} := isOpen_lt continuous_const hf_cont
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen r hpos
      have ha_lt_b : max (0 : ℝ) (r - δ) < min (t₁ : ℝ) (r + δ) :=
        lt_min (max_lt ht_pos (by linarith [hr.2])) (max_lt (by linarith [hr.1]) (by linarith))
      have hpos_meas : 0 < volume (Ioo (max (0 : ℝ) (r - δ)) (min (t₁ : ℝ) (r + δ))) := by
        rw [Real.volume_Ioo]
        exact ENNReal.ofReal_pos.mpr (sub_pos.mpr ha_lt_b)
      have hsub : Ioo (max (0 : ℝ) (r - δ)) (min (t₁ : ℝ) (r + δ)) ⊆
          {u ∈ Ioc (0 : ℝ) (t₁ : ℝ) | f u ≠ 0} := fun u hu ↦ by
        refine ⟨⟨(le_max_left _ _).trans_lt hu.1, hu.2.le.trans (min_le_left _ _)⟩, ?_⟩
        have hdist : dist u r < δ := by
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith [(le_max_right _ _).trans_lt hu.1],
            by linarith [hu.2.trans_le (min_le_right _ _)]⟩
        exact (hball hdist).ne'
      have hzero_m : volume {u ∈ Ioc (0 : ℝ) (t₁ : ℝ) | f u ≠ 0} = 0 := by
        have hIoc : Ioc (0 : ℝ) (t₁ : ℝ) ∪ Ioc (t₁ : ℝ) 0 = Ioc (0 : ℝ) (t₁ : ℝ) := by
          rw [Ioc_eq_empty_of_le (NNReal.coe_nonneg t₁), union_empty]
        have h0' : (fun r ↦ f r) =ᵐ[volume.restrict (Ioc (0 : ℝ) (t₁ : ℝ))] 0 := by
          rwa [hIoc] at h0
        rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc] at h0'
        simpa [ae_iff, and_assoc] using h0'
      exact hpos_meas.ne' (measure_mono_null hsub hzero_m)
    simpa only [f, Real.toNNReal_coe] using
      hvan (s : ℝ) ⟨NNReal.coe_nonneg s, NNReal.coe_le_coe.mpr hs.2⟩
  · intro hall
    trans (∫ _ in (0 : ℝ)..(t₁ : ℝ), (0 : ℝ))
    · refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le (NNReal.coe_nonneg t₁)] at hr
      have hmem := hall r.toNNReal ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr hr.2⟩
      rw [mem_closure_domainExhaustion_iff_killingProfile_eq_zero,
        Real.coe_toNNReal r hr.1] at hmem
      exact hmem
    · exact intervalIntegral.integral_zero

end StaySetHelpers

section FeynmanKacLimits

private lemma dyadic_feynman_kac_lower_upper {ι Ω : Type*} [Fintype ι] [Nonempty ι]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {X : Ω → ℝ≥0 → EuclideanSpace ℝ ι} {B : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {Q : Set (ℝ × EuclideanSpace ℝ ι)} (hQ : IsBoundedOpenSpaceTime Q)
    {α M L : ℝ} {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : IsParabolicDriftOn Q α M L b) (k m : ℕ)
    {T t₁ t : ℝ≥0} (ht₁0 : 0 < t₁) (ht₁t : t₁ < t) (htT : t ≤ T)
    {φ : EuclideanSpace ℝ ι → ℝ} (hφ_cont : Continuous φ)
    (hφ_01 : ∀ y, 0 ≤ φ y ∧ φ y ≤ 1)
    (hφ_supp : ∃ k₀ : ℕ, ∀ y, φ y ≠ 0 → ((t : ℝ), y) ∈ domainExhaustion Q (2 * k₀ + 1))
    (hX_cont : ∀ ω, Continuous (X ω))
    (hX_meas : ∀ u : ℝ≥0, Measurable[ℱ u] (fun ω ↦ X ω u))
    (hB_cont : ∀ i : ι, ∀ᵐ ω ∂P, Continuous (B i · ω))
    (hB_filt : IsFilteredIndepPreBrownian ℱ B P)
    (hSDE : ∀ (i : ι) (s : ℝ≥0), s ≤ T → ∀ᵐ ω ∂P,
      IntervalIntegrable (fun u : ℝ ↦ b u (X ω u.toNNReal) i) volume 0 (s : ℝ) ∧
      X ω s i - X ω 0 i = B i s ω + ∫ u in (0 : ℝ)..(s : ℝ), b u (X ω u.toNNReal) i)
    {A : Set (EuclideanSpace ℝ ι)} (hA : MeasurableSet A)
    {η : ℕ → ℝ} (hη : ∀ s₀ ∈ Icc (0 : ℝ) (t₁ : ℝ), ∀ z₀ : EuclideanSpace ℝ ι,
      (s₀, z₀) ∉ midExhaustion Q k → penalizedVal Q b k m (t : ℝ) φ s₀ z₀ ≤ η m) :
    (∫ ω in {ω | X ω 0 ∈ A ∧
        ∀ s ∈ Icc (0 : ℝ≥0) t, ((s : ℝ), X ω s) ∈ closure (domainExhaustion Q (2 * k + 1))},
        penalizedVal Q b k m (t : ℝ) φ (t₁ : ℝ) (X ω t₁) ∂P ≤
      ∫ ω in {ω | X ω 0 ∈ A}, penalizedVal Q b k m (t : ℝ) φ 0 (X ω 0) ∂P) ∧
    (∫ ω in {ω | X ω 0 ∈ A}, penalizedVal Q b k m (t : ℝ) φ 0 (X ω 0) ∂P ≤
      ∫ ω in {ω | X ω 0 ∈ A},
        Real.exp (-((m : ℝ) * ∫ r in (0 : ℝ)..(t₁ : ℝ), killingProfile Q k r (X ω r.toNNReal))) *
          penalizedVal Q b k 0 (t : ℝ) φ (t₁ : ℝ) (X ω t₁) ∂P + max (η m) 0) := by
  classical
  have := hB_filt.isProbabilityMeasure
  let E_exp : ℝ≥0 → Ω → ℝ := fun s ω ↦
    Real.exp (-((m : ℝ) * ∫ r in (0 : ℝ)..(s : ℝ), killingProfile Q k r (X ω r.toNNReal)))
  let Z : ℝ≥0 → Ω → ℝ := fun s ω ↦
    E_exp s ω * penalizedVal Q b k m (t : ℝ) φ (s : ℝ) (X ω s)
  obtain ⟨C_step, θ, N₀, hθ_pos, hC_nn, hstep⟩ :=
    one_step_feynman_kac_error hQ hb k m ht₁0 ht₁t htT hφ_cont hφ_01 hφ_supp
      hX_cont hX_meas hB_cont hB_filt hSDE hA
  have hV_cont : Continuous (Function.uncurry (killingProfile Q k)) :=
    continuous_killingProfile hb k
  have hX_meas' : ∀ s : ℝ≥0, Measurable (fun ω ↦ X ω s) := fun s ↦
    (hX_meas s).mono (ℱ.le s) le_rfl
  have hA0_meas : MeasurableSet {ω | X ω 0 ∈ A} := hX_meas' 0 hA
  have hCl_meas : MeasurableSet {ω | ∀ s ∈ Icc (0 : ℝ≥0) t,
      ((s : ℝ), X ω s) ∈ closure (domainExhaustion Q (2 * k + 1))} :=
    measurableSet_forall_Icc_closed hX_cont hX_meas' isClosed_closure t
  have hE_bd : ∀ s ω, 0 ≤ E_exp s ω ∧ E_exp s ω ≤ 1 := fun s ω ↦ by
    refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr ?_⟩
    have hint_nn : 0 ≤ ∫ r in (0 : ℝ)..(s : ℝ), killingProfile Q k r (X ω r.toNNReal) :=
      intervalIntegral.integral_nonneg (NNReal.coe_nonneg s) fun r _ ↦
        (killingProfile_bounds Q k r _).1
    linarith [mul_nonneg (Nat.cast_nonneg m) hint_nn]
  have hZ_bd : ∀ s ω, 0 ≤ Z s ω ∧ Z s ω ≤ 1 := fun s ω ↦ by
    have h1 := hE_bd s ω
    have h2 := penalizedVal_bounds hb k m (u := (t : ℝ)) hφ_cont hφ_01 (s : ℝ) (X ω s)
    exact ⟨mul_nonneg h1.1 h2.1,
      (mul_le_mul_of_nonneg_left h2.2 h1.1).trans (by simpa using h1.2)⟩
  have hZ_meas : ∀ s : ℝ≥0, s ≤ t₁ → Measurable (Z s) := fun s hs ↦ by
    have hE_m : Measurable (E_exp s) :=
      (((measurable_intervalIntegral_of_continuous_adapted hX_cont hX_meas hV_cont s).mono
        (ℱ.le s) le_rfl).const_mul (m : ℝ)).neg.exp
    have hv_cont : Continuous (fun z ↦ penalizedVal Q b k m (t : ℝ) φ (s : ℝ) z) :=
      (continuousOn_penalizedVal hb k m (a := 0) (u := (t : ℝ)) hφ_cont hφ_01).comp_continuous
        (continuous_const.prodMk continuous_id) fun _ ↦
          ⟨⟨NNReal.coe_nonneg s, (NNReal.coe_le_coe.mpr (hs.trans ht₁t.le))⟩, trivial⟩
    exact hE_m.mul (hv_cont.measurable.comp (hX_meas' s))
  have hZ_int : ∀ s : ℝ≥0, s ≤ t₁ → Integrable (Z s) P := fun s hs ↦
    (integrable_const (1 : ℝ)).mono' (hZ_meas s hs).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (hZ_bd s ω).1]; exact (hZ_bd s ω).2)
  have hE0_one : ∀ ω, E_exp 0 ω = 1 := fun ω ↦ by simp [E_exp]
  have hZ0_eq : ∀ ω, Z 0 ω = penalizedVal Q b k m (t : ℝ) φ 0 (X ω 0) := fun ω ↦ by
    simp [Z, hE0_one]
  let A_step : ℕ → ℕ → Set Ω := fun n j ↦
    {ω | X ω 0 ∈ A ∧ ∀ r ≤ j, ((dyadicPt t₁ n r : ℝ), X ω (dyadicPt t₁ n r)) ∈ midExhaustion Q k}
  have hAstep_meas : ∀ n j, MeasurableSet (A_step n j) := fun n j ↦ by
    have heq : A_step n j = {ω | X ω 0 ∈ A} ∩ ⋂ r ∈ Finset.range (j + 1),
        {ω | ((dyadicPt t₁ n r : ℝ), X ω (dyadicPt t₁ n r)) ∈ midExhaustion Q k} := by
      ext ω; simp [A_step]
    rw [heq]
    exact hA0_meas.inter (Finset.measurableSet_biInter _ fun r _ ↦
      (measurable_const.prodMk (hX_meas' _)) (isOpen_midExhaustion hQ k).measurableSet)
  let Z_stop : ℕ → Ω → ℝ := fun n ω ↦
    Set.indicator {ω | X ω 0 ∈ A} (Z 0) ω +
      ∑ j ∈ Finset.range (2 ^ n),
        Set.indicator (A_step n j) (fun ω ↦ Z (dyadicPt t₁ n (j + 1)) ω - Z (dyadicPt t₁ n j) ω) ω
  have hZstop_int : ∀ n, Integrable (Z_stop n) P := fun n ↦ by
    refine ((hZ_int 0 zero_le).indicator hA0_meas).add
      (integrable_finsetSum _ fun j hj ↦ ?_)
    have hj1 : dyadicPt t₁ n (j + 1) ≤ t₁ :=
      dyadicPt_le t₁ n (Nat.succ_le_of_lt (Finset.mem_range.mp hj))
    have hj0 : dyadicPt t₁ n j ≤ t₁ :=
      dyadicPt_le t₁ n (Finset.mem_range.mp hj).le
    exact ((hZ_int _ hj1).sub (hZ_int _ hj0)).indicator (hAstep_meas n j)
  have hZstop_cases : ∀ n ω,
      Z_stop n ω = Set.indicator {ω | X ω 0 ∈ A}
        (fun ω ↦ Z 0 ω + ∑ j ∈ Finset.range (2 ^ n),
          if ∀ r ≤ j, ((dyadicPt t₁ n r : ℝ), X ω (dyadicPt t₁ n r)) ∈ midExhaustion Q k
          then Z (dyadicPt t₁ n (j + 1)) ω - Z (dyadicPt t₁ n j) ω else 0) ω := fun n ω ↦ by
    by_cases hω : X ω 0 ∈ A
    · have hω' : ω ∈ {ω | X ω 0 ∈ A} := hω
      dsimp only [Z_stop]
      rw [Set.indicator_of_mem hω', Set.indicator_of_mem hω']
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hmid : ∀ r ≤ j,
          ((dyadicPt t₁ n r : ℝ), X ω (dyadicPt t₁ n r)) ∈ midExhaustion Q k
      · rw [Set.indicator_of_mem (show ω ∈ A_step n j from ⟨hω, hmid⟩)]
        split_ifs
        rfl
      · rw [Set.indicator_of_notMem (show ω ∉ A_step n j from fun h ↦ hmid h.2)]
        split_ifs
        rfl
    · have hω' : ω ∉ {ω | X ω 0 ∈ A} := hω
      dsimp only [Z_stop]
      rw [Set.indicator_of_notMem hω', Set.indicator_of_notMem hω', zero_add]
      refine Finset.sum_eq_zero fun j _ ↦
        Set.indicator_of_notMem (show ω ∉ A_step n j from fun h ↦ hω h.1) _
  have hZstop_lo : ∀ n ω,
      Set.indicator {ω | X ω 0 ∈ A ∧
          ∀ s ∈ Icc (0 : ℝ≥0) t, ((s : ℝ), X ω s) ∈ closure (domainExhaustion Q (2 * k + 1))}
        (fun ω ↦ penalizedVal Q b k m (t : ℝ) φ (t₁ : ℝ) (X ω t₁)) ω ≤ Z_stop n ω := by
    intro n ω
    rw [hZstop_cases n ω]
    by_cases hω : X ω 0 ∈ A
    · rw [Set.indicator_of_mem (show ω ∈ {ω | X ω 0 ∈ A} from hω)]
      rcases stopped_sum_cases (2 ^ n) (fun r ↦ Z (dyadicPt t₁ n r) ω)
        (fun r ↦ ((dyadicPt t₁ n r : ℝ), X ω (dyadicPt t₁ n r)) ∈ midExhaustion Q k)
        with ⟨_, hsum⟩ | ⟨j, hj, hnot, hsum⟩
      · rw [dyadicPt_zero] at hsum
        rw [hsum, dyadicPt_pow]
        by_cases hcl : ∀ s ∈ Icc (0 : ℝ≥0) t,
            ((s : ℝ), X ω s) ∈ closure (domainExhaustion Q (2 * k + 1))
        · have hmem_cl : ω ∈ {ω | X ω 0 ∈ A ∧ ∀ s ∈ Icc (0 : ℝ≥0) t,
              ((s : ℝ), X ω s) ∈ closure (domainExhaustion Q (2 * k + 1))} := ⟨hω, hcl⟩
          rw [Set.indicator_of_mem hmem_cl]
          have hE1 : E_exp t₁ ω = 1 := by
            have hz : (∫ r in (0 : ℝ)..(t₁ : ℝ), killingProfile Q k r (X ω r.toNNReal)) = 0 := by
              trans (∫ _ in (0 : ℝ)..(t₁ : ℝ), (0 : ℝ))
              · refine intervalIntegral.integral_congr fun r hr ↦ ?_
                rw [uIcc_of_le (NNReal.coe_nonneg t₁)] at hr
                have hmem := hcl r.toNNReal
                  ⟨zero_le, (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans ht₁t.le⟩
                rw [mem_closure_domainExhaustion_iff_killingProfile_eq_zero,
                  Real.coe_toNNReal r hr.1] at hmem
                exact hmem
              · exact intervalIntegral.integral_zero
            simp [E_exp, hz]
          simp [Z, hE1]
        · have hnot_cl : ω ∉ {ω | X ω 0 ∈ A ∧ ∀ s ∈ Icc (0 : ℝ≥0) t,
              ((s : ℝ), X ω s) ∈ closure (domainExhaustion Q (2 * k + 1))} := fun h ↦ hcl h.2
          rw [Set.indicator_of_notMem hnot_cl]
          exact (hZ_bd t₁ ω).1
      · rw [dyadicPt_zero] at hsum
        rw [hsum]
        have hnot_cl : ω ∉ {ω | X ω 0 ∈ A ∧ ∀ s ∈ Icc (0 : ℝ≥0) t,
            ((s : ℝ), X ω s) ∈ closure (domainExhaustion Q (2 * k + 1))} := fun hcl ↦
          hnot (closure_domainExhaustion_subset_midExhaustion Q k
            (hcl.2 (dyadicPt t₁ n j) ⟨zero_le, (dyadicPt_le t₁ n hj.le).trans ht₁t.le⟩))
        rw [Set.indicator_of_notMem hnot_cl]
        exact (hZ_bd _ ω).1
    · have hnot_cl : ω ∉ {ω | X ω 0 ∈ A ∧ ∀ s ∈ Icc (0 : ℝ≥0) t,
          ((s : ℝ), X ω s) ∈ closure (domainExhaustion Q (2 * k + 1))} := fun h ↦ hω h.1
      rw [Set.indicator_of_notMem (show ω ∉ {ω | X ω 0 ∈ A} from hω),
        Set.indicator_of_notMem hnot_cl]
  have hZstop_hi : ∀ n ω,
      Z_stop n ω ≤
        Set.indicator {ω | X ω 0 ∈ A}
          (fun ω ↦ E_exp t₁ ω * penalizedVal Q b k 0 (t : ℝ) φ (t₁ : ℝ) (X ω t₁)) ω +
          max (η m) 0 := by
    intro n ω
    rw [hZstop_cases n ω]
    by_cases hω : X ω 0 ∈ A
    · rw [Set.indicator_of_mem (show ω ∈ {ω | X ω 0 ∈ A} from hω),
        Set.indicator_of_mem (show ω ∈ {ω | X ω 0 ∈ A} from hω)]
      rcases stopped_sum_cases (2 ^ n) (fun r ↦ Z (dyadicPt t₁ n r) ω)
        (fun r ↦ ((dyadicPt t₁ n r : ℝ), X ω (dyadicPt t₁ n r)) ∈ midExhaustion Q k)
        with ⟨_, hsum⟩ | ⟨j, hj, hnot, hsum⟩
      · rw [dyadicPt_zero] at hsum
        rw [hsum, dyadicPt_pow]
        have hle1 : Z t₁ ω ≤ E_exp t₁ ω * penalizedVal Q b k 0 (t : ℝ) φ (t₁ : ℝ) (X ω t₁) :=
          mul_le_mul_of_nonneg_left
            (penalizedVal_le_zero_pot hb k m hφ_cont hφ_01 (t₁ : ℝ) (X ω t₁)) (hE_bd t₁ ω).1
        linarith [le_max_right (η m) 0]
      · rw [dyadicPt_zero] at hsum
        rw [hsum]
        have hmem_Icc : (dyadicPt t₁ n j : ℝ) ∈ Icc (0 : ℝ) (t₁ : ℝ) :=
          ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.mpr (dyadicPt_le t₁ n hj.le)⟩
        have hle_η : penalizedVal Q b k m (t : ℝ) φ
            (dyadicPt t₁ n j : ℝ) (X ω (dyadicPt t₁ n j)) ≤ η m :=
          hη _ hmem_Icc _ hnot
        have hZ_le : Z (dyadicPt t₁ n j) ω ≤ max (η m) 0 := by
          have h2 := (hE_bd (dyadicPt t₁ n j) ω).2
          have h3 := (penalizedVal_bounds hb k m (u := (t : ℝ)) hφ_cont hφ_01
            (dyadicPt t₁ n j : ℝ) (X ω (dyadicPt t₁ n j))).1
          exact (mul_le_of_le_one_left h3 h2).trans (hle_η.trans (le_max_left _ _))
        have hnn : 0 ≤ E_exp t₁ ω * penalizedVal Q b k 0 (t : ℝ) φ (t₁ : ℝ) (X ω t₁) :=
          mul_nonneg (hE_bd t₁ ω).1 (penalizedVal_bounds hb k 0 hφ_cont hφ_01 _ _).1
        linarith
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | X ω 0 ∈ A} from hω),
        Set.indicator_of_notMem (show ω ∉ {ω | X ω 0 ∈ A} from hω), zero_add]
      exact le_max_right _ _
  have hdiff_tendsto : Tendsto
      (fun n : ℕ ↦ ∫ ω, Z_stop n ω ∂P) atTop
      (𝓝 (∫ ω in {ω | X ω 0 ∈ A}, penalizedVal Q b k m (t : ℝ) φ 0 (X ω 0) ∂P)) := by
    have hbd : ∀ n ≥ N₀,
        |∫ ω, Z_stop n ω ∂P -
            ∫ ω in {ω | X ω 0 ∈ A}, penalizedVal Q b k m (t : ℝ) φ 0 (X ω 0) ∂P| ≤
          (C_step * (t₁ : ℝ) ^ (1 + θ)) * ((2 : ℝ) ^ (-θ)) ^ n := by
      intro n hn
      have hint_sum : ∫ ω, Z_stop n ω ∂P -
          ∫ ω in {ω | X ω 0 ∈ A}, penalizedVal Q b k m (t : ℝ) φ 0 (X ω 0) ∂P =
          ∑ j ∈ Finset.range (2 ^ n),
            ∫ ω, Set.indicator (A_step n j)
              (fun ω ↦ Z (dyadicPt t₁ n (j + 1)) ω - Z (dyadicPt t₁ n j) ω) ω ∂P := by
        have hZ0_int : ∫ ω, Set.indicator {ω | X ω 0 ∈ A} (Z 0) ω ∂P =
            ∫ ω in {ω | X ω 0 ∈ A}, penalizedVal Q b k m (t : ℝ) φ 0 (X ω 0) ∂P := by
          rw [integral_indicator hA0_meas]
          exact setIntegral_congr_fun hA0_meas fun ω _ ↦ hZ0_eq ω
        have hterm_int : ∀ j ∈ Finset.range (2 ^ n),
            Integrable (fun ω ↦ Set.indicator (A_step n j)
              (fun ω ↦ Z (dyadicPt t₁ n (j + 1)) ω - Z (dyadicPt t₁ n j) ω) ω) P := fun j hj ↦
          ((hZ_int _ (dyadicPt_le t₁ n (Nat.succ_le_of_lt (Finset.mem_range.mp hj)))).sub
            (hZ_int _ (dyadicPt_le t₁ n (Finset.mem_range.mp hj).le))).indicator (hAstep_meas n j)
        have hadd := integral_add ((hZ_int 0 zero_le).indicator hA0_meas)
          (integrable_finsetSum (Finset.range (2 ^ n)) hterm_int)
        have hfin := integral_finsetSum (Finset.range (2 ^ n)) hterm_int
        change ∫ ω, (Set.indicator {ω | X ω 0 ∈ A} (Z 0) ω +
            ∑ j ∈ Finset.range (2 ^ n), Set.indicator (A_step n j)
              (fun ω ↦ Z (dyadicPt t₁ n (j + 1)) ω - Z (dyadicPt t₁ n j) ω) ω) ∂P - _ = _
        rw [hadd, hZ0_int, hfin]; ring
      rw [hint_sum]
      calc
        |∑ j ∈ Finset.range (2 ^ n),
            ∫ ω, Set.indicator (A_step n j)
              (fun ω ↦ Z (dyadicPt t₁ n (j + 1)) ω - Z (dyadicPt t₁ n j) ω) ω ∂P|
          ≤ ∑ j ∈ Finset.range (2 ^ n),
              |∫ ω, Set.indicator (A_step n j)
                (fun ω ↦ Z (dyadicPt t₁ n (j + 1)) ω - Z (dyadicPt t₁ n j) ω) ω ∂P| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ Finset.range (2 ^ n), C_step * ((t₁ : ℝ) / (2 : ℝ) ^ n) ^ (1 + θ) :=
            Finset.sum_le_sum fun j hj ↦ hstep n hn j (Finset.mem_range.mp hj)
        _ = (2 : ℝ) ^ n * (C_step * ((t₁ : ℝ) / (2 : ℝ) ^ n) ^ (1 + θ)) := by
            simp [Finset.sum_const, Finset.card_range]
        _ = (C_step * (t₁ : ℝ) ^ (1 + θ)) * ((2 : ℝ) ^ (-θ)) ^ n := by
            have ht₁_pos : (0 : ℝ) < (t₁ : ℝ) := by exact_mod_cast ht₁0
            have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
            rw [Real.div_rpow ht₁_pos.le h2n_pos.le, Real.rpow_add h2n_pos, Real.rpow_one,
              ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
              ← Real.rpow_natCast ((2 : ℝ) ^ (-θ)) n,
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            have hinv : ((2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ ((n : ℝ) * θ))⁻¹ =
                (2 : ℝ) ^ (-(n : ℝ)) * (2 : ℝ) ^ (-((n : ℝ) * θ)) := by
              rw [mul_inv, Real.rpow_neg (by norm_num), Real.rpow_neg (by norm_num)]
            have hmul2 : (2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ (-(n : ℝ)) = 1 := by
              rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero]
            have hneg_eq : (-θ) * (n : ℝ) = -((n : ℝ) * θ) := by ring
            rw [div_eq_mul_inv, hinv, hneg_eq]
            calc
              (2 : ℝ) ^ (n : ℝ) * (C_step * ((t₁ : ℝ) ^ (1 + θ) *
                  ((2 : ℝ) ^ (-(n : ℝ)) * (2 : ℝ) ^ (-((n : ℝ) * θ)))))
                = ((2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ (-(n : ℝ))) *
                    ((C_step * (t₁ : ℝ) ^ (1 + θ)) * (2 : ℝ) ^ (-((n : ℝ) * θ))) := by ring
              _ = (C_step * (t₁ : ℝ) ^ (1 + θ)) * (2 : ℝ) ^ (-((n : ℝ) * θ)) := by
                    rw [hmul2, one_mul]
    have hpow0 : Tendsto (fun n : ℕ ↦ (C_step * (t₁ : ℝ) ^ (1 + θ)) * ((2 : ℝ) ^ (-θ)) ^ n)
        atTop (𝓝 0) := by
      have hlt1 : (2 : ℝ) ^ (-θ) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
      have hnn : 0 ≤ (2 : ℝ) ^ (-θ) := Real.rpow_nonneg (by norm_num) _
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hnn hlt1).const_mul (C_step * (t₁ : ℝ) ^ (1 + θ))
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hpow0 ε hε
    refine ⟨max N₀ N₁, fun n hn ↦ ?_⟩
    rw [Real.dist_eq]
    have h1 := hbd n ((le_max_left _ _).trans hn)
    have h2 := hN₁ n ((le_max_right _ _).trans hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
    exact h1.trans_lt h2
  have hACl_meas : MeasurableSet {ω | X ω 0 ∈ A ∧
      ∀ s ∈ Icc (0 : ℝ≥0) t, ((s : ℝ), X ω s) ∈ closure (domainExhaustion Q (2 * k + 1))} :=
    hA0_meas.inter hCl_meas
  have hv_m_int : Integrable (Set.indicator {ω | X ω 0 ∈ A ∧
      ∀ s ∈ Icc (0 : ℝ≥0) t, ((s : ℝ), X ω s) ∈ closure (domainExhaustion Q (2 * k + 1))}
      (fun ω ↦ penalizedVal Q b k m (t : ℝ) φ (t₁ : ℝ) (X ω t₁))) P := by
    have hv_cont : Continuous (fun z ↦ penalizedVal Q b k m (t : ℝ) φ (t₁ : ℝ) z) :=
      (continuousOn_penalizedVal hb k m (a := 0) (u := (t : ℝ)) hφ_cont hφ_01).comp_continuous
        (continuous_const.prodMk continuous_id) fun _ ↦
          ⟨⟨NNReal.coe_nonneg t₁, NNReal.coe_le_coe.mpr ht₁t.le⟩, trivial⟩
    have hv_meas : Measurable (fun ω ↦ penalizedVal Q b k m (t : ℝ) φ (t₁ : ℝ) (X ω t₁)) :=
      hv_cont.measurable.comp (hX_meas' t₁)
    refine ((integrable_const (1 : ℝ)).mono' hv_meas.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        have h01 := penalizedVal_bounds hb k m (u := (t : ℝ)) hφ_cont hφ_01 (t₁ : ℝ) (X ω t₁)
        rw [Real.norm_of_nonneg h01.1]; exact h01.2)).indicator hACl_meas
  have hhi_int : Integrable (fun ω ↦ Set.indicator {ω | X ω 0 ∈ A}
      (fun ω ↦ E_exp t₁ ω * penalizedVal Q b k 0 (t : ℝ) φ (t₁ : ℝ) (X ω t₁)) ω +
      max (η m) 0) P := by
    have hE_m : Measurable (E_exp t₁) :=
      (((measurable_intervalIntegral_of_continuous_adapted hX_cont hX_meas hV_cont t₁).mono
        (ℱ.le t₁) le_rfl).const_mul (m : ℝ)).neg.exp
    have hv0_cont : Continuous (fun z ↦ penalizedVal Q b k 0 (t : ℝ) φ (t₁ : ℝ) z) :=
      (continuousOn_penalizedVal hb k 0 (a := 0) (u := (t : ℝ)) hφ_cont hφ_01).comp_continuous
        (continuous_const.prodMk continuous_id) fun _ ↦
          ⟨⟨NNReal.coe_nonneg t₁, NNReal.coe_le_coe.mpr ht₁t.le⟩, trivial⟩
    have hv0_meas : Measurable (fun ω ↦ E_exp t₁ ω *
        penalizedVal Q b k 0 (t : ℝ) φ (t₁ : ℝ) (X ω t₁)) :=
      hE_m.mul (hv0_cont.measurable.comp (hX_meas' t₁))
    refine (((integrable_const (1 : ℝ)).mono' hv0_meas.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        have h1 := hE_bd t₁ ω
        have h2 := penalizedVal_bounds hb k 0 (u := (t : ℝ)) hφ_cont hφ_01 (t₁ : ℝ) (X ω t₁)
        rw [Real.norm_of_nonneg (mul_nonneg h1.1 h2.1)]
        exact (mul_le_mul_of_nonneg_left h2.2 h1.1).trans (by simpa using h1.2))).indicator
      hA0_meas).add (integrable_const _)
  refine ⟨?_, ?_⟩
  · have hle_n : ∀ n, ∫ ω in {ω | X ω 0 ∈ A ∧
        ∀ s ∈ Icc (0 : ℝ≥0) t, ((s : ℝ), X ω s) ∈ closure (domainExhaustion Q (2 * k + 1))},
        penalizedVal Q b k m (t : ℝ) φ (t₁ : ℝ) (X ω t₁) ∂P ≤ ∫ ω, Z_stop n ω ∂P := fun n ↦ by
      rw [← integral_indicator hACl_meas]
      exact integral_mono hv_m_int (hZstop_int n) (hZstop_lo n)
    exact ge_of_tendsto' hdiff_tendsto hle_n
  · have hge_n : ∀ n, ∫ ω, Z_stop n ω ∂P ≤
        ∫ ω in {ω | X ω 0 ∈ A},
          E_exp t₁ ω * penalizedVal Q b k 0 (t : ℝ) φ (t₁ : ℝ) (X ω t₁) ∂P + max (η m) 0 := by
      intro n
      have h1 := integral_mono (hZstop_int n) hhi_int (hZstop_hi n)
      rw [integral_add
        (hhi_int.sub (integrable_const (max (η m) 0)) |>.congr
          (Eventually.of_forall fun ω ↦ by simp))
        (integrable_const _), integral_indicator hA0_meas, integral_const,
        probReal_univ, one_smul] at h1
      exact h1
    exact le_of_tendsto' hdiff_tendsto hge_n

/-- **Penalized Feynman–Kac Identification on Compactly Supported Continuous Test Functions**:
for any bounded open space-time domain `Q`, parabolic drift `b` on `Q`, filtered drift-diffusion
`(X, B)` on `[0, T]`, time `0 < t ≤ T`, measurable initial set `A`, and `[0, 1]`-valued continuous
test function `φ` supported inside `domainExhaustion Q (2 * k₀ + 1)` at time `t`, the killed
expectation equals the iterated integral against `parabolicDirichletKernel Q b`. -/
theorem integral_killed_drift_diffusion_eq_parabolicDirichletKernel
    {ι Ω : Type*} [Fintype ι] [Nonempty ι]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {X : Ω → ℝ≥0 → EuclideanSpace ℝ ι} {B : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {Q : Set (ℝ × EuclideanSpace ℝ ι)} (hQ : IsBoundedOpenSpaceTime Q)
    {α M L : ℝ} {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hb : IsParabolicDriftOn Q α M L b)
    {T t : ℝ≥0} (ht : 0 < t) (htT : t ≤ T)
    {φ : EuclideanSpace ℝ ι → ℝ} (hφ_cont : Continuous φ)
    (hφ_01 : ∀ y, 0 ≤ φ y ∧ φ y ≤ 1)
    (hφ_supp : ∃ k₀ : ℕ, ∀ y, φ y ≠ 0 → ((t : ℝ), y) ∈ domainExhaustion Q (2 * k₀ + 1))
    (hX_cont : ∀ ω, Continuous (X ω))
    (hX_meas : ∀ u : ℝ≥0, Measurable[ℱ u] (fun ω ↦ X ω u))
    (hB_cont : ∀ i : ι, ∀ᵐ ω ∂P, Continuous (B i · ω))
    (hB_filt : IsFilteredIndepPreBrownian ℱ B P)
    (hSDE : ∀ (i : ι) (s : ℝ≥0), s ≤ T → ∀ᵐ ω ∂P,
      IntervalIntegrable (fun u : ℝ ↦ b u (X ω u.toNNReal) i) volume 0 (s : ℝ) ∧
      X ω s i - X ω 0 i = B i s ω + ∫ u in (0 : ℝ)..(s : ℝ), b u (X ω u.toNNReal) i)
    {A : Set (EuclideanSpace ℝ ι)} (hA : MeasurableSet A) :
    ∫ ω in {ω | X ω 0 ∈ A ∧ ∀ s ∈ Icc (0 : ℝ≥0) t, ((s : ℝ), X ω s) ∈ Q}, φ (X ω t) ∂P =
      ∫ ω in {ω | X ω 0 ∈ A},
        (∫ y, parabolicDirichletKernel Q b 0 (X ω 0) (t : ℝ) y * φ y) ∂P := by
  classical
  have := hB_filt.isProbabilityMeasure
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  obtain ⟨k₀, hk₀⟩ := hφ_supp
  have hX_meas' : ∀ s : ℝ≥0, Measurable (fun ω ↦ X ω s) := fun s ↦
    (hX_meas s).mono (ℱ.le s) le_rfl
  have hA0_meas : MeasurableSet {ω | X ω 0 ∈ A} := hX_meas' 0 hA
  have hφ_bd : ∀ y, |φ y| ≤ 1 := fun y ↦ by
    rw [abs_of_nonneg (hφ_01 y).1]; exact (hφ_01 y).2
  -- Define t_seq n = t * (n + 1) / (n + 2), strictly in (0, t) and increasing to t
  let t_seq : ℕ → ℝ≥0 := fun n ↦
    ⟨(t : ℝ) * (((n : ℝ) + 1) / ((n : ℝ) + 2)), by positivity⟩
  have ht_seq_pos : ∀ n, 0 < t_seq n := fun n ↦ by
    change (0 : ℝ) < (t : ℝ) * (((n : ℝ) + 1) / ((n : ℝ) + 2)); positivity
  have ht_seq_lt : ∀ n, t_seq n < t := fun n ↦ by
    change (t : ℝ) * (((n : ℝ) + 1) / ((n : ℝ) + 2)) < (t : ℝ)
    have hlt1 : ((n : ℝ) + 1) / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    calc (t : ℝ) * (((n : ℝ) + 1) / ((n : ℝ) + 2)) < (t : ℝ) * 1 :=
          mul_lt_mul_of_pos_left hlt1 ht_pos
      _ = (t : ℝ) := mul_one _
  have ht_seq_tendsto : Tendsto t_seq atTop (𝓝 t) := by
    rw [← NNReal.tendsto_coe]
    have hfrac : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / ((n : ℝ) + 2)) atTop (𝓝 1) := by
      have heq : (fun n : ℕ ↦ ((n : ℝ) + 1) / ((n : ℝ) + 2)) =
          fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2) := by
        ext n; field_simp; ring
      rw [heq]
      have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (tendsto_add_atTop_nat 1)).congr fun n ↦ by
            dsimp only [Function.comp_apply]
            push_cast
            ring_nf
      simpa only [sub_zero] using tendsto_const_nhds.sub h0
    change Tendsto (fun n : ℕ ↦ (t : ℝ) * (((n : ℝ) + 1) / ((n : ℝ) + 2))) atTop (𝓝 (t : ℝ))
    simpa only [mul_one] using hfrac.const_mul (t : ℝ)
  -- Helper: limit as m → ∞ of ∫_{A} penalizedVal Q b k m t φ 0 (X ω 0)
  have hlim_m_lhs : ∀ k : ℕ,
      Tendsto (fun m : ℕ ↦
          ∫ ω in {ω | X ω 0 ∈ A}, penalizedVal Q b k m (t : ℝ) φ 0 (X ω 0) ∂P)
        atTop
        (𝓝 (∫ ω in {ω | X ω 0 ∈ A},
          (∫ y, (⨅ m : ℕ, wholeSpacePenalizedKernel (localizedDrift Q b k)
            (fun r w ↦ (m : ℝ) * killingProfile Q k r w) 0 (X ω 0) (t : ℝ) y) * φ y) ∂P)) := by
    intro k
    obtain ⟨_, _, _, hglob⟩ := exists_stage_drift_pot hb k
    have hpt_ω : ∀ ω : Ω,
        Tendsto (fun m : ℕ ↦ penalizedVal Q b k m (t : ℝ) φ 0 (X ω 0)) atTop
          (𝓝 (∫ y, (⨅ m : ℕ, wholeSpacePenalizedKernel (localizedDrift Q b k)
            (fun r w ↦ (m : ℝ) * killingProfile Q k r w) 0 (X ω 0) (t : ℝ) y) * φ y)) := by
      intro ω
      have heq_m : ∀ m : ℕ, penalizedVal Q b k m (t : ℝ) φ 0 (X ω 0) =
          ∫ y, wholeSpacePenalizedKernel (localizedDrift Q b k)
            (fun r w ↦ (m : ℝ) * killingProfile Q k r w) 0 (X ω 0) (t : ℝ) y * φ y := fun m ↦
        leviSemigroup_eq_integral_kernel (hglob m) ht_pos (X ω 0) hφ_cont hφ_bd
      simp_rw [heq_m]
      refine tendsto_integral_of_dominated_convergence
        (bound := fun y ↦ wholeSpacePenalizedKernel (localizedDrift Q b k)
          (fun r w ↦ ((0 : ℕ) : ℝ) * killingProfile Q k r w) 0 (X ω 0) (t : ℝ) y)
        (fun m ↦ (integrable_wholeSpacePenalizedKernel (hglob m) ht_pos
          (X ω 0)).aestronglyMeasurable.mul hφ_cont.aestronglyMeasurable)
        (integrable_wholeSpacePenalizedKernel (hglob 0) ht_pos (X ω 0))
        (fun m ↦ Eventually.of_forall fun y ↦ ?_)
        (Eventually.of_forall fun y ↦ ?_)
      · have hnn := wholeSpacePenalizedKernel_nonneg (hglob m) 0 (X ω 0) (t : ℝ) y
        rw [Real.norm_of_nonneg (mul_nonneg hnn (hφ_01 y).1)]
        refine (mul_le_of_le_one_right hnn (hφ_01 y).2).trans ?_
        exact wholeSpacePenalizedKernel_anti_pot (hglob 0) (hglob m)
          (fun r w ↦ by simp only [Nat.cast_zero, zero_mul]
                        exact mul_nonneg (Nat.cast_nonneg m) (killingProfile_bounds Q k r w).1)
          0 (X ω 0) (t : ℝ) y
      · have hanti : Antitone (fun m : ℕ ↦ wholeSpacePenalizedKernel (localizedDrift Q b k)
            (fun r w ↦ (m : ℝ) * killingProfile Q k r w) 0 (X ω 0) (t : ℝ) y) := fun m₁ m₂ hle ↦
          wholeSpacePenalizedKernel_anti_pot (hglob m₁) (hglob m₂)
            (fun r w ↦ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle)
              (killingProfile_bounds Q k r w).1) 0 (X ω 0) (t : ℝ) y
        have hbdd : BddBelow (range (fun m : ℕ ↦ wholeSpacePenalizedKernel (localizedDrift Q b k)
            (fun r w ↦ (m : ℝ) * killingProfile Q k r w) 0 (X ω 0) (t : ℝ) y)) :=
          ⟨0, by rintro _ ⟨m, rfl⟩; exact wholeSpacePenalizedKernel_nonneg (hglob m) _ _ _ _⟩
        exact (tendsto_atTop_ciInf hanti hbdd).mul_const (φ y)
    refine tendsto_integral_of_dominated_convergence (bound := fun _ ↦ (1 : ℝ)) ?_
      (integrable_const (1 : ℝ)) ?_ (Eventually.of_forall hpt_ω)
    · intro m
      have hv_cont : Continuous (fun z ↦ penalizedVal Q b k m (t : ℝ) φ 0 z) :=
        (continuousOn_penalizedVal hb k m (a := 0) (u := (t : ℝ)) hφ_cont hφ_01).comp_continuous
          (continuous_const.prodMk continuous_id) fun _ ↦ ⟨⟨le_rfl, ht_pos.le⟩, trivial⟩
      exact (hv_cont.measurable.comp (hX_meas' 0)).aestronglyMeasurable
    · intro m
      refine Eventually.of_forall fun ω ↦ ?_
      have h01 := penalizedVal_bounds hb k m (u := (t : ℝ)) hφ_cont hφ_01 0 (X ω 0)
      rw [Real.norm_of_nonneg h01.1]; exact h01.2
  -- Helper: stage-k integral is bounded by parabolicDirichletKernel integral for k ≥ k₀
  have hstage_le_dir : ∀ k ≥ k₀, ∀ ω : Ω,
      ∫ y, (⨅ m : ℕ, wholeSpacePenalizedKernel (localizedDrift Q b k)
          (fun r w ↦ (m : ℝ) * killingProfile Q k r w) 0 (X ω 0) (t : ℝ) y) * φ y ≤
        ∫ y, parabolicDirichletKernel Q b 0 (X ω 0) (t : ℝ) y * φ y := by
    intro k hk ω
    obtain ⟨_, _, _, hglob⟩ := exists_stage_drift_pot hb k
    have hp_int_dir :
        Integrable (fun y ↦ parabolicDirichletKernel Q b 0 (X ω 0) (t : ℝ) y * φ y) := by
      have hp :=
        (integrable_and_integral_parabolicDirichletKernel_le_one_all hQ hb ht_pos (X ω 0)).1
      refine hp.mono' (hp.aestronglyMeasurable.mul hφ_cont.aestronglyMeasurable)
        (Eventually.of_forall fun y ↦ ?_)
      have hnn := parabolicDirichletKernel_nonneg hb 0 (X ω 0) (t : ℝ) y
      rw [Real.norm_of_nonneg (mul_nonneg hnn (hφ_01 y).1)]
      exact mul_le_of_le_one_right hnn (hφ_01 y).2
    have hp_int_st : Integrable (fun y ↦ (⨅ m : ℕ, wholeSpacePenalizedKernel (localizedDrift Q b k)
        (fun r w ↦ (m : ℝ) * killingProfile Q k r w) 0 (X ω 0) (t : ℝ) y) * φ y) := by
      have hp0 := integrable_wholeSpacePenalizedKernel (hglob 0) ht_pos (X ω 0)
      have hm_inf : Measurable (fun y ↦ ⨅ m : ℕ, wholeSpacePenalizedKernel (localizedDrift Q b k)
          (fun r w ↦ (m : ℝ) * killingProfile Q k r w) 0 (X ω 0) (t : ℝ) y) :=
        Measurable.iInf fun m ↦ (measurable_wholeSpacePenalizedKernel (hglob m)).comp
          ((measurable_const.prodMk measurable_const).prodMk
            (measurable_const.prodMk measurable_id))
      refine hp0.mono' (hm_inf.mul hφ_cont.measurable).aestronglyMeasurable
        (Eventually.of_forall fun y ↦ ?_)
      have hbdd : BddBelow (range (fun m : ℕ ↦ wholeSpacePenalizedKernel (localizedDrift Q b k)
          (fun r w ↦ (m : ℝ) * killingProfile Q k r w) 0 (X ω 0) (t : ℝ) y)) :=
        ⟨0, by rintro _ ⟨m, rfl⟩; exact wholeSpacePenalizedKernel_nonneg (hglob m) _ _ _ _⟩
      have hnn : 0 ≤ ⨅ m : ℕ, wholeSpacePenalizedKernel (localizedDrift Q b k)
          (fun r w ↦ (m : ℝ) * killingProfile Q k r w) 0 (X ω 0) (t : ℝ) y :=
        le_ciInf fun m ↦ wholeSpacePenalizedKernel_nonneg (hglob m) _ _ _ _
      rw [Real.norm_of_nonneg (mul_nonneg hnn (hφ_01 y).1)]
      exact (mul_le_of_le_one_right hnn (hφ_01 y).2).trans (ciInf_le hbdd 0)
    refine integral_mono hp_int_st hp_int_dir fun y ↦ ?_
    by_cases hφ0 : φ y = 0
    · simp [hφ0]
    · have hy_mem : ((t : ℝ), y) ∈ domainExhaustion Q (2 * k + 1) :=
        domainExhaustion_mono Q (by omega : 2 * k₀ + 1 ≤ 2 * k + 1) (hk₀ y hφ0)
      exact mul_le_mul_of_nonneg_right
        ((tendsto_iInf_wholeSpacePenalizedKernel_parabolicDirichletKernel hQ hb ht_pos
          (X ω 0) y).2 k hy_mem) (hφ_01 y).1
  -- Helper: stage-k integrals converge to parabolicDirichletKernel integral as k → ∞
  have hlim_k_lhs :
      Tendsto (fun k : ℕ ↦ ∫ ω in {ω | X ω 0 ∈ A},
          (∫ y, (⨅ m : ℕ, wholeSpacePenalizedKernel (localizedDrift Q b k)
            (fun r w ↦ (m : ℝ) * killingProfile Q k r w) 0 (X ω 0) (t : ℝ) y) * φ y) ∂P)
        atTop
        (𝓝 (∫ ω in {ω | X ω 0 ∈ A},
          (∫ y, parabolicDirichletKernel Q b 0 (X ω 0) (t : ℝ) y * φ y) ∂P)) := by
    have hpt_ω : ∀ ω : Ω,
        Tendsto (fun k : ℕ ↦ ∫ y, (⨅ m : ℕ, wholeSpacePenalizedKernel (localizedDrift Q b k)
            (fun r w ↦ (m : ℝ) * killingProfile Q k r w) 0 (X ω 0) (t : ℝ) y) * φ y)
          atTop
          (𝓝 (∫ y, parabolicDirichletKernel Q b 0 (X ω 0) (t : ℝ) y * φ y)) := by
      intro ω
      have hp_dom :=
        (integrable_and_integral_parabolicDirichletKernel_le_one_all hQ hb ht_pos (X ω 0)).1
      -- Work on the tail k ≥ k₀ where gated kernel equals ungated kernel on supp φ
      rw [← tendsto_add_atTop_iff_nat k₀]
      refine tendsto_integral_of_dominated_convergence
        (bound := fun y ↦ parabolicDirichletKernel Q b 0 (X ω 0) (t : ℝ) y)
        (fun k ↦ ?_) hp_dom (fun k ↦ Eventually.of_forall fun y ↦ ?_)
        (Eventually.of_forall fun y ↦ ?_)
      · obtain ⟨_, _, _, hglob⟩ := exists_stage_drift_pot hb (k + k₀)
        exact ((Measurable.iInf fun m ↦ (measurable_wholeSpacePenalizedKernel (hglob m)).comp
          ((measurable_const.prodMk measurable_const).prodMk
            (measurable_const.prodMk measurable_id))).mul
          hφ_cont.measurable).aestronglyMeasurable
      · by_cases hφ0 : φ y = 0
        · simp [hφ0, parabolicDirichletKernel_nonneg hb 0 (X ω 0) (t : ℝ) y]
        · obtain ⟨_, _, _, hglob⟩ := exists_stage_drift_pot hb (k + k₀)
          have hnn : 0 ≤ ⨅ m : ℕ, wholeSpacePenalizedKernel (localizedDrift Q b (k + k₀))
              (fun r w ↦ (m : ℝ) * killingProfile Q (k + k₀) r w) 0 (X ω 0) (t : ℝ) y :=
            le_ciInf fun m ↦ wholeSpacePenalizedKernel_nonneg (hglob m) _ _ _ _
          have hy_mem : ((t : ℝ), y) ∈ domainExhaustion Q (2 * (k + k₀) + 1) :=
            domainExhaustion_mono Q (by omega) (hk₀ y hφ0)
          rw [Real.norm_of_nonneg (mul_nonneg hnn (hφ_01 y).1)]
          exact (mul_le_of_le_one_right hnn (hφ_01 y).2).trans
            ((tendsto_iInf_wholeSpacePenalizedKernel_parabolicDirichletKernel hQ hb ht_pos
              (X ω 0) y).2 (k + k₀) hy_mem)
      · by_cases hφ0 : φ y = 0
        · simp [hφ0]
        · have htend_y := ((tendsto_iInf_wholeSpacePenalizedKernel_parabolicDirichletKernel
            hQ hb ht_pos (X ω 0) y).1.comp (tendsto_add_atTop_nat k₀)).mul_const (φ y)
          refine htend_y.congr fun k ↦ ?_
          have hy_mem : ((t : ℝ), y) ∈ domainExhaustion Q (2 * (k + k₀) + 1) :=
            domainExhaustion_mono Q (by omega) (hk₀ y hφ0)
          dsimp only [Function.comp_apply]
          simp only [hy_mem, ↓reduceIte]
    refine tendsto_integral_of_dominated_convergence (bound := fun _ ↦ (1 : ℝ)) ?_
      (integrable_const (1 : ℝ)) ?_ (Eventually.of_forall hpt_ω)
    · intro k
      obtain ⟨_, _, _, hglob⟩ := exists_stage_drift_pot hb k
      have hm_all : Measurable (fun p : Ω × EuclideanSpace ℝ ι ↦
          (⨅ m : ℕ, wholeSpacePenalizedKernel (localizedDrift Q b k)
            (fun r w ↦ (m : ℝ) * killingProfile Q k r w) 0 (X p.1 0) (t : ℝ) p.2) * φ p.2) :=
        (Measurable.iInf fun m ↦ (measurable_wholeSpacePenalizedKernel (hglob m)).comp
          ((measurable_const.prodMk ((hX_meas' 0).comp measurable_fst)).prodMk
            (measurable_const.prodMk measurable_snd))).mul
          (hφ_cont.measurable.comp measurable_snd)
      exact hm_all.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
    · intro k
      obtain ⟨_, _, _, hglob⟩ := exists_stage_drift_pot hb k
      refine Eventually.of_forall fun ω ↦ ?_
      have hnn_y : ∀ y, 0 ≤ (⨅ m : ℕ, wholeSpacePenalizedKernel (localizedDrift Q b k)
          (fun r w ↦ (m : ℝ) * killingProfile Q k r w) 0 (X ω 0) (t : ℝ) y) * φ y := fun y ↦
        mul_nonneg (le_ciInf fun m ↦ wholeSpacePenalizedKernel_nonneg (hglob m) _ _ _ _)
          (hφ_01 y).1
      rw [Real.norm_of_nonneg (integral_nonneg hnn_y)]
      have hp0 := integrable_wholeSpacePenalizedKernel (hglob 0) ht_pos (X ω 0)
      have hm_inf : Measurable (fun y ↦ ⨅ m : ℕ, wholeSpacePenalizedKernel (localizedDrift Q b k)
          (fun r w ↦ (m : ℝ) * killingProfile Q k r w) 0 (X ω 0) (t : ℝ) y) :=
        Measurable.iInf fun m ↦ (measurable_wholeSpacePenalizedKernel (hglob m)).comp
          ((measurable_const.prodMk measurable_const).prodMk
            (measurable_const.prodMk measurable_id))
      have hint_inf : Integrable (fun y ↦ (⨅ m : ℕ, wholeSpacePenalizedKernel (localizedDrift Q b k)
          (fun r w ↦ (m : ℝ) * killingProfile Q k r w) 0 (X ω 0) (t : ℝ) y) * φ y) := by
        refine hp0.mono' (hm_inf.mul hφ_cont.measurable).aestronglyMeasurable
          (Eventually.of_forall fun y ↦ ?_)
        have hbdd : BddBelow (range (fun m : ℕ ↦ wholeSpacePenalizedKernel (localizedDrift Q b k)
            (fun r w ↦ (m : ℝ) * killingProfile Q k r w) 0 (X ω 0) (t : ℝ) y)) :=
          ⟨0, by rintro _ ⟨m, rfl⟩; exact wholeSpacePenalizedKernel_nonneg (hglob m) _ _ _ _⟩
        rw [Real.norm_of_nonneg (hnn_y y)]
        exact (mul_le_of_le_one_right (le_ciInf fun m ↦
          wholeSpacePenalizedKernel_nonneg (hglob m) _ _ _ _) (hφ_01 y).2).trans (ciInf_le hbdd 0)
      refine (integral_mono hint_inf hp0 fun y ↦ ?_).trans
        (integral_wholeSpacePenalizedKernel_le_one (hglob 0) ht_pos (X ω 0))
      have hbdd : BddBelow (range (fun m : ℕ ↦ wholeSpacePenalizedKernel (localizedDrift Q b k)
          (fun r w ↦ (m : ℝ) * killingProfile Q k r w) 0 (X ω 0) (t : ℝ) y)) :=
        ⟨0, by rintro _ ⟨m, rfl⟩; exact wholeSpacePenalizedKernel_nonneg (hglob m) _ _ _ _⟩
      exact (mul_le_of_le_one_right (le_ciInf fun m ↦
        wholeSpacePenalizedKernel_nonneg (hglob m) _ _ _ _) (hφ_01 y).2).trans (ciInf_le hbdd 0)
  -- Helper: integrability of Dirichlet kernel integral in ω
  have hdir_int : Integrable (fun ω ↦
      ∫ y, parabolicDirichletKernel Q b 0 (X ω 0) (t : ℝ) y * φ y)
      (P.restrict {ω | X ω 0 ∈ A}) := by
    have hm_all : Measurable (fun p : Ω × EuclideanSpace ℝ ι ↦
        parabolicDirichletKernel Q b 0 (X p.1 0) (t : ℝ) p.2 * φ p.2) :=
      ((measurable_parabolicDirichletKernel hQ hb).comp
        ((measurable_const.prodMk ((hX_meas' 0).comp measurable_fst)).prodMk
          (measurable_const.prodMk measurable_snd))).mul
        (hφ_cont.measurable.comp measurable_snd)
    refine (integrable_const (1 : ℝ)).mono'
      hm_all.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    have hnn_y : ∀ y, 0 ≤ parabolicDirichletKernel Q b 0 (X ω 0) (t : ℝ) y * φ y := fun y ↦
      mul_nonneg (parabolicDirichletKernel_nonneg hb 0 (X ω 0) (t : ℝ) y) (hφ_01 y).1
    rw [Real.norm_of_nonneg (integral_nonneg hnn_y)]
    have hp_pair :=
      integrable_and_integral_parabolicDirichletKernel_le_one_all hQ hb ht_pos (X ω 0)
    have hmul : Integrable (fun y ↦ parabolicDirichletKernel Q b 0 (X ω 0) (t : ℝ) y * φ y) := by
      refine hp_pair.1.mono' (hp_pair.1.aestronglyMeasurable.mul hφ_cont.aestronglyMeasurable)
        (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (hnn_y y)]
      exact mul_le_of_le_one_right (parabolicDirichletKernel_nonneg hb _ _ _ _) (hφ_01 y).2
    exact (integral_mono hmul hp_pair.1 fun y ↦
      mul_le_of_le_one_right (parabolicDirichletKernel_nonneg hb _ _ _ _) (hφ_01 y).2).trans
      hp_pair.2
  -- Now prove both inequalities (≤ and ≥)
  apply le_antisymm
  · -- LOWER BOUND: ∫_{A ∩ Stay_Q} φ(X_t) ≤ ∫_{A} ∫ p_Q * φ
    have hle_k : ∀ k ≥ k₀,
        ∫ ω in {ω | X ω 0 ∈ A ∧
            ∀ s ∈ Icc (0 : ℝ≥0) t, ((s : ℝ), X ω s) ∈ closure (domainExhaustion Q (2 * k + 1))},
          φ (X ω t) ∂P ≤
        ∫ ω in {ω | X ω 0 ∈ A},
          (∫ y, parabolicDirichletKernel Q b 0 (X ω 0) (t : ℝ) y * φ y) ∂P := by
      intro k hk
      have hle_m : ∀ m : ℕ, 1 ≤ m →
          ∫ ω in {ω | X ω 0 ∈ A ∧
              ∀ s ∈ Icc (0 : ℝ≥0) t, ((s : ℝ), X ω s) ∈ closure (domainExhaustion Q (2 * k + 1))},
            φ (X ω t) ∂P ≤
          ∫ ω in {ω | X ω 0 ∈ A}, penalizedVal Q b k m (t : ℝ) φ 0 (X ω 0) ∂P := by
        intro m hm
        have htend_n : Tendsto (fun n : ℕ ↦
            ∫ ω in {ω | X ω 0 ∈ A ∧
                ∀ s ∈ Icc (0 : ℝ≥0) t, ((s : ℝ), X ω s) ∈ closure (domainExhaustion Q (2 * k + 1))},
              penalizedVal Q b k m (t : ℝ) φ (t_seq n : ℝ) (X ω (t_seq n)) ∂P)
            atTop
            (𝓝 (∫ ω in {ω | X ω 0 ∈ A ∧
                ∀ s ∈ Icc (0 : ℝ≥0) t, ((s : ℝ), X ω s) ∈ closure (domainExhaustion Q (2 * k + 1))},
              φ (X ω t) ∂P)) := by
          refine tendsto_integral_of_dominated_convergence (bound := fun _ ↦ (1 : ℝ)) ?_
            (integrable_const (1 : ℝ)) ?_ (Eventually.of_forall fun ω ↦ ?_)
          · intro n
            have hv_cont : Continuous (fun z ↦ penalizedVal Q b k m (t : ℝ) φ (t_seq n : ℝ) z) :=
              (continuousOn_penalizedVal hb k m (a := 0) (u := (t : ℝ))
                hφ_cont hφ_01).comp_continuous
                (continuous_const.prodMk continuous_id) fun _ ↦
                  ⟨⟨NNReal.coe_nonneg (t_seq n), NNReal.coe_le_coe.mpr (ht_seq_lt n).le⟩, trivial⟩
            exact (hv_cont.measurable.comp (hX_meas' (t_seq n))).aestronglyMeasurable
          · intro n
            refine Eventually.of_forall fun ω ↦ ?_
            have h01 := penalizedVal_bounds hb k m (u := (t : ℝ)) hφ_cont hφ_01
              (t_seq n : ℝ) (X ω (t_seq n))
            rw [Real.norm_of_nonneg h01.1]; exact h01.2
          · have hcont_u := continuousOn_penalizedVal hb k m (a := 0) (u := (t : ℝ)) hφ_cont hφ_01
            have hp_tend : Tendsto (fun n : ℕ ↦ ((t_seq n : ℝ), X ω (t_seq n))) atTop
                (𝓝 ((t : ℝ), X ω t)) :=
              (NNReal.tendsto_coe.mpr ht_seq_tendsto).prodMk_nhds
                ((hX_cont ω).continuousAt.tendsto.comp ht_seq_tendsto)
            have hp_mem : ∀ n, ((t_seq n : ℝ), X ω (t_seq n)) ∈ Icc (0 : ℝ) (t : ℝ) ×ˢ Set.univ :=
              fun n ↦ ⟨⟨NNReal.coe_nonneg (t_seq n),
                NNReal.coe_le_coe.mpr (ht_seq_lt n).le⟩, trivial⟩
            have hlim := (hcont_u ((t : ℝ), X ω t) ⟨⟨ht_pos.le, le_rfl⟩, trivial⟩).tendsto.comp
              (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hp_tend
                (Eventually.of_forall hp_mem))
            have hval : penalizedVal Q b k m (t : ℝ) φ (t : ℝ) (X ω t) = φ (X ω t) :=
              penalizedVal_of_le Q b k m (t : ℝ) φ (t : ℝ) (X ω t) le_rfl
            rw [Function.uncurry_apply_pair, hval] at hlim
            exact hlim.congr fun _ ↦ rfl
        refine le_of_tendsto' htend_n fun n ↦ ?_
        obtain ⟨η, _, hη⟩ := uniform_exterior_killing_penalizedVal hb k
          (NNReal.coe_lt_coe.mpr (ht_seq_lt n)) hφ_cont hφ_01
        exact (dyadic_feynman_kac_lower_upper hQ hb k m (ht_seq_pos n) (ht_seq_lt n) htT
          hφ_cont hφ_01 ⟨k₀, hk₀⟩ hX_cont hX_meas hB_cont hB_filt hSDE hA (hη m hm)).1
      have hle_inf := ge_of_tendsto (hlim_m_lhs k)
        (eventually_atTop.mpr ⟨1, hle_m⟩)
      refine hle_inf.trans ?_
      have hst_int : Integrable (fun ω ↦
          ∫ y, (⨅ m : ℕ, wholeSpacePenalizedKernel (localizedDrift Q b k)
            (fun r w ↦ (m : ℝ) * killingProfile Q k r w) 0 (X ω 0) (t : ℝ) y) * φ y)
          (P.restrict {ω | X ω 0 ∈ A}) := by
        obtain ⟨_, _, _, hglob⟩ := exists_stage_drift_pot hb k
        have hm_all : Measurable (fun p : Ω × EuclideanSpace ℝ ι ↦
            (⨅ m : ℕ, wholeSpacePenalizedKernel (localizedDrift Q b k)
              (fun r w ↦ (m : ℝ) * killingProfile Q k r w) 0 (X p.1 0) (t : ℝ) p.2) * φ p.2) :=
          (Measurable.iInf fun m ↦ (measurable_wholeSpacePenalizedKernel (hglob m)).comp
            ((measurable_const.prodMk ((hX_meas' 0).comp measurable_fst)).prodMk
              (measurable_const.prodMk measurable_snd))).mul
            (hφ_cont.measurable.comp measurable_snd)
        refine hdir_int.mono' hm_all.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ ?_)
        have hnn : 0 ≤ ∫ y, (⨅ m : ℕ, wholeSpacePenalizedKernel (localizedDrift Q b k)
            (fun r w ↦ (m : ℝ) * killingProfile Q k r w) 0 (X ω 0) (t : ℝ) y) * φ y :=
          integral_nonneg fun y ↦ mul_nonneg
            (le_ciInf fun m ↦ wholeSpacePenalizedKernel_nonneg (hglob m) _ _ _ _) (hφ_01 y).1
        rw [Real.norm_of_nonneg hnn]
        exact hstage_le_dir k hk ω
      exact integral_mono hst_int hdir_int (hstage_le_dir k hk)
    -- Pass k → ∞ on the left using DCT on indicator of ClStay k t ↑ Stay_Q
    have hCl_m : ∀ k, MeasurableSet {ω | X ω 0 ∈ A ∧
        ∀ s ∈ Icc (0 : ℝ≥0) t, ((s : ℝ), X ω s) ∈ closure (domainExhaustion Q (2 * k + 1))} :=
      fun k ↦ hA0_meas.inter (measurableSet_forall_Icc_closed hX_cont hX_meas' isClosed_closure t)
    have hStay_eq : {ω | X ω 0 ∈ A ∧ ∀ s ∈ Icc (0 : ℝ≥0) t, ((s : ℝ), X ω s) ∈ Q} =
        ⋃ k : ℕ, {ω | X ω 0 ∈ A ∧
          ∀ s ∈ Icc (0 : ℝ≥0) t, ((s : ℝ), X ω s) ∈ closure (domainExhaustion Q (2 * k + 1))} := by
      have hu := iUnion_clStay_eq_stay hQ X hX_cont t
      ext ω; simp only [mem_ofPred_eq, mem_iUnion]
      constructor
      · rintro ⟨hAω, hQω⟩
        have hmem : ω ∈ ⋃ k : ℕ, {ω | ∀ s ∈ Icc (0 : ℝ≥0) t,
            ((s : ℝ), X ω s) ∈ closure (domainExhaustion Q (2 * k + 1))} := by
          rw [hu]; exact hQω
        obtain ⟨k, hk⟩ := mem_iUnion.mp hmem
        exact ⟨k, hAω, hk⟩
      · rintro ⟨k, hAω, hk⟩
        refine ⟨hAω, ?_⟩
        have hmem : ω ∈ {ω | ∀ s ∈ Icc (0 : ℝ≥0) t, ((s : ℝ), X ω s) ∈ Q} := by
          rw [← hu]; exact mem_iUnion.mpr ⟨k, hk⟩
        exact hmem
    have hStay_meas : MeasurableSet
        {ω | X ω 0 ∈ A ∧ ∀ s ∈ Icc (0 : ℝ≥0) t, ((s : ℝ), X ω s) ∈ Q} := by
      rw [hStay_eq]; exact MeasurableSet.iUnion hCl_m
    have htend_lo : Tendsto (fun k : ℕ ↦ ∫ ω in {ω | X ω 0 ∈ A ∧
            ∀ s ∈ Icc (0 : ℝ≥0) t, ((s : ℝ), X ω s) ∈ closure (domainExhaustion Q (2 * k + 1))},
          φ (X ω t) ∂P)
        atTop
        (𝓝 (∫ ω in {ω | X ω 0 ∈ A ∧ ∀ s ∈ Icc (0 : ℝ≥0) t, ((s : ℝ), X ω s) ∈ Q},
          φ (X ω t) ∂P)) := by
      simp_rw [← integral_indicator (hCl_m _)]
      rw [← integral_indicator hStay_meas]
      refine tendsto_integral_of_dominated_convergence (bound := fun _ ↦ (1 : ℝ))
        (fun k ↦ ((hφ_cont.measurable.comp (hX_meas' t)).indicator (hCl_m k)).aestronglyMeasurable)
        (integrable_const (1 : ℝ))
        (fun k ↦ Eventually.of_forall fun ω ↦ by
          by_cases hω : ω ∈ {ω | X ω 0 ∈ A ∧ ∀ s ∈ Icc (0 : ℝ≥0) t,
              ((s : ℝ), X ω s) ∈ closure (domainExhaustion Q (2 * k + 1))}
          · rw [Set.indicator_of_mem hω, Real.norm_of_nonneg (hφ_01 _).1]; exact (hφ_01 _).2
          · rw [Set.indicator_of_notMem hω, norm_zero]; exact zero_le_one)
        (Eventually.of_forall fun ω ↦ ?_)
      by_cases hω : ω ∈ {ω | X ω 0 ∈ A ∧ ∀ s ∈ Icc (0 : ℝ≥0) t, ((s : ℝ), X ω s) ∈ Q}
      · rw [Set.indicator_of_mem hω]
        have hmem := hω
        rw [hStay_eq, mem_iUnion] at hmem
        obtain ⟨k₁, hk₁⟩ := hmem
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨k₁, fun k hk ↦ ?_⟩)
        have hsub : closure (domainExhaustion Q (2 * k₁ + 1)) ⊆
            closure (domainExhaustion Q (2 * k + 1)) :=
          closure_mono (domainExhaustion_mono Q (by omega))
        have hmem_k : ω ∈ {ω | X ω 0 ∈ A ∧ ∀ s ∈ Icc (0 : ℝ≥0) t,
            ((s : ℝ), X ω s) ∈ closure (domainExhaustion Q (2 * k + 1))} :=
          ⟨hk₁.1, fun s hs ↦ hsub (hk₁.2 s hs)⟩
        exact (Set.indicator_of_mem hmem_k (fun ω ↦ φ (X ω t))).symm
      · rw [Set.indicator_of_notMem hω]
        refine tendsto_const_nhds.congr fun k ↦ ?_
        have hnot : ω ∉ {ω | X ω 0 ∈ A ∧ ∀ s ∈ Icc (0 : ℝ≥0) t,
            ((s : ℝ), X ω s) ∈ closure (domainExhaustion Q (2 * k + 1))} := fun h ↦
          hω (by rw [hStay_eq]; exact mem_iUnion.mpr ⟨k, h⟩)
        exact (Set.indicator_of_notMem hnot (fun ω ↦ φ (X ω t))).symm
    exact le_of_tendsto htend_lo (eventually_atTop.mpr ⟨k₀, hle_k⟩)
  · -- UPPER BOUND: ∫_{A} ∫ p_Q * φ ≤ ∫_{A ∩ Stay_Q} φ(X_t)
    have hhi_k : ∀ k : ℕ,
        ∫ ω in {ω | X ω 0 ∈ A},
          (∫ y, (⨅ m : ℕ, wholeSpacePenalizedKernel (localizedDrift Q b k)
            (fun r w ↦ (m : ℝ) * killingProfile Q k r w) 0 (X ω 0) (t : ℝ) y) * φ y) ∂P ≤
        ∫ ω in {ω | X ω 0 ∈ A ∧ ∀ s ∈ Icc (0 : ℝ≥0) t, ((s : ℝ), X ω s) ∈ Q},
          φ (X ω t) ∂P := by
      intro k
      have hhi_n : ∀ n : ℕ,
          ∫ ω in {ω | X ω 0 ∈ A},
            (∫ y, (⨅ m : ℕ, wholeSpacePenalizedKernel (localizedDrift Q b k)
              (fun r w ↦ (m : ℝ) * killingProfile Q k r w) 0 (X ω 0) (t : ℝ) y) * φ y) ∂P ≤
          ∫ ω in {ω | X ω 0 ∈ A},
            Set.indicator {ω | ∀ s ∈ Icc (0 : ℝ≥0) (t_seq n),
                ((s : ℝ), X ω s) ∈ closure (domainExhaustion Q (2 * k + 1))}
              (fun ω ↦ penalizedVal Q b k 0 (t : ℝ) φ (t_seq n : ℝ) (X ω (t_seq n))) ω ∂P := by
        intro n
        obtain ⟨η, hη_tend, hη_bd⟩ := uniform_exterior_killing_penalizedVal hb k
          (NNReal.coe_lt_coe.mpr (ht_seq_lt n)) hφ_cont hφ_01
        have hV_cont : Continuous (Function.uncurry (killingProfile Q k)) :=
          continuous_killingProfile hb k
        have hlim_rhs : Tendsto (fun m : ℕ ↦
            ∫ ω in {ω | X ω 0 ∈ A},
              Real.exp (-((m : ℝ) *
                ∫ r in (0 : ℝ)..(t_seq n : ℝ), killingProfile Q k r (X ω r.toNNReal))) *
                penalizedVal Q b k 0 (t : ℝ) φ (t_seq n : ℝ) (X ω (t_seq n)) ∂P + max (η m) 0)
            atTop
            (𝓝 (∫ ω in {ω | X ω 0 ∈ A},
              Set.indicator {ω | ∀ s ∈ Icc (0 : ℝ≥0) (t_seq n),
                  ((s : ℝ), X ω s) ∈ closure (domainExhaustion Q (2 * k + 1))}
                (fun ω ↦ penalizedVal Q b k 0 (t : ℝ) φ (t_seq n : ℝ) (X ω (t_seq n))) ω ∂P +
              0)) := by
          refine Tendsto.add ?_ ?_
          · refine tendsto_integral_of_dominated_convergence (bound := fun _ ↦ (1 : ℝ)) ?_
              (integrable_const (1 : ℝ)) ?_ (Eventually.of_forall fun ω ↦ ?_)
            · intro m
              have hE_m : Measurable (fun ω ↦ Real.exp (-((m : ℝ) *
                  ∫ r in (0 : ℝ)..(t_seq n : ℝ), killingProfile Q k r (X ω r.toNNReal)))) :=
                (((measurable_intervalIntegral_of_continuous_adapted hX_cont hX_meas hV_cont
                  (t_seq n)).mono (ℱ.le (t_seq n)) le_rfl).const_mul (m : ℝ)).neg.exp
              have hv0_cont :
                  Continuous (fun z ↦ penalizedVal Q b k 0 (t : ℝ) φ (t_seq n : ℝ) z) :=
                (continuousOn_penalizedVal hb k 0 (a := 0) (u := (t : ℝ))
                  hφ_cont hφ_01).comp_continuous
                  (continuous_const.prodMk continuous_id) fun _ ↦
                    ⟨⟨NNReal.coe_nonneg (t_seq n), NNReal.coe_le_coe.mpr (ht_seq_lt n).le⟩, trivial⟩
              exact (hE_m.mul (hv0_cont.measurable.comp (hX_meas' (t_seq n)))).aestronglyMeasurable
            · intro m
              refine Eventually.of_forall fun ω ↦ ?_
              have hint_nn : 0 ≤ ∫ r in (0 : ℝ)..(t_seq n : ℝ),
                  killingProfile Q k r (X ω r.toNNReal) :=
                intervalIntegral.integral_nonneg (NNReal.coe_nonneg _) fun r _ ↦
                  (killingProfile_bounds Q k r _).1
              have hE_le1 : Real.exp (-((m : ℝ) *
                  ∫ r in (0 : ℝ)..(t_seq n : ℝ), killingProfile Q k r (X ω r.toNNReal))) ≤ 1 :=
                Real.exp_le_one_iff.mpr (by linarith [mul_nonneg (Nat.cast_nonneg m) hint_nn])
              have h01 := penalizedVal_bounds hb k 0 (u := (t : ℝ)) hφ_cont hφ_01
                (t_seq n : ℝ) (X ω (t_seq n))
              rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le h01.1)]
              exact (mul_le_mul_of_nonneg_left h01.2 (Real.exp_pos _).le).trans
                (by simpa using hE_le1)
            · set J : ℝ := ∫ r in (0 : ℝ)..(t_seq n : ℝ), killingProfile Q k r (X ω r.toNNReal)
              have hJ_nn : 0 ≤ J :=
                intervalIntegral.integral_nonneg (NNReal.coe_nonneg _) fun r _ ↦
                  (killingProfile_bounds Q k r _).1
              have hiff := intervalIntegral_killingProfile_eq_zero_iff hb k (hX_cont ω)
                (ht_seq_pos n)
              by_cases hJ0 : J = 0
              · have hcl : ω ∈ {ω | ∀ s ∈ Icc (0 : ℝ≥0) (t_seq n),
                    ((s : ℝ), X ω s) ∈ closure (domainExhaustion Q (2 * k + 1))} := hiff.mp hJ0
                rw [Set.indicator_of_mem hcl]
                simp [hJ0]
              · have hJ_pos : 0 < J := lt_of_le_of_ne hJ_nn (Ne.symm hJ0)
                have hnot : ω ∉ {ω | ∀ s ∈ Icc (0 : ℝ≥0) (t_seq n),
                    ((s : ℝ), X ω s) ∈ closure (domainExhaustion Q (2 * k + 1))} :=
                  fun h ↦ hJ0 (hiff.mpr h)
                rw [Set.indicator_of_notMem hnot]
                have hexp0 : Tendsto (fun m : ℕ ↦ Real.exp (-((m : ℝ) * J))) atTop (𝓝 0) :=
                  Real.tendsto_exp_atBot.comp
                    (tendsto_neg_atTop_atBot.comp
                      (tendsto_natCast_atTop_atTop.atTop_mul_const hJ_pos))
                simpa only [zero_mul] using hexp0.mul_const _
          · simpa only [max_self] using hη_tend.max (tendsto_const_nhds (x := (0 : ℝ)))
        rw [add_zero] at hlim_rhs
        exact le_of_tendsto_of_tendsto (hlim_m_lhs k) hlim_rhs
          (eventually_atTop.mpr ⟨1, fun m hm ↦
            (dyadic_feynman_kac_lower_upper hQ hb k m (ht_seq_pos n) (ht_seq_lt n) htT
              hφ_cont hφ_01 ⟨k₀, hk₀⟩ hX_cont hX_meas hB_cont hB_filt hSDE hA (hη_bd m hm)).2⟩)
      -- Let n → ∞ (t_seq n ↑ t) in hhi_n
      have hCl_t_meas : MeasurableSet {ω | ∀ s ∈ Icc (0 : ℝ≥0) t,
          ((s : ℝ), X ω s) ∈ closure (domainExhaustion Q (2 * k + 1))} :=
        measurableSet_forall_Icc_closed hX_cont hX_meas' isClosed_closure t
      have htend_rhs_n : Tendsto (fun n : ℕ ↦
          ∫ ω in {ω | X ω 0 ∈ A},
            Set.indicator {ω | ∀ s ∈ Icc (0 : ℝ≥0) (t_seq n),
                ((s : ℝ), X ω s) ∈ closure (domainExhaustion Q (2 * k + 1))}
              (fun ω ↦ penalizedVal Q b k 0 (t : ℝ) φ (t_seq n : ℝ) (X ω (t_seq n))) ω ∂P)
          atTop
          (𝓝 (∫ ω in {ω | X ω 0 ∈ A},
            Set.indicator {ω | ∀ s ∈ Icc (0 : ℝ≥0) t,
                ((s : ℝ), X ω s) ∈ closure (domainExhaustion Q (2 * k + 1))}
              (fun ω ↦ φ (X ω t)) ω ∂P)) := by
        refine tendsto_integral_of_dominated_convergence (bound := fun _ ↦ (1 : ℝ)) ?_
          (integrable_const (1 : ℝ)) ?_ (Eventually.of_forall fun ω ↦ ?_)
        · intro n
          have hv0_cont : Continuous (fun z ↦ penalizedVal Q b k 0 (t : ℝ) φ (t_seq n : ℝ) z) :=
            (continuousOn_penalizedVal hb k 0 (a := 0) (u := (t : ℝ)) hφ_cont hφ_01).comp_continuous
              (continuous_const.prodMk continuous_id) fun _ ↦
                ⟨⟨NNReal.coe_nonneg (t_seq n), NNReal.coe_le_coe.mpr (ht_seq_lt n).le⟩, trivial⟩
          exact ((hv0_cont.measurable.comp (hX_meas' (t_seq n))).indicator
            (measurableSet_forall_Icc_closed hX_cont hX_meas' isClosed_closure
              (t_seq n))).aestronglyMeasurable
        · intro n
          refine Eventually.of_forall fun ω ↦ ?_
          by_cases hω : ω ∈ {ω | ∀ s ∈ Icc (0 : ℝ≥0) (t_seq n),
              ((s : ℝ), X ω s) ∈ closure (domainExhaustion Q (2 * k + 1))}
          · rw [Set.indicator_of_mem hω]
            have h01 := penalizedVal_bounds hb k 0 (u := (t : ℝ)) hφ_cont hφ_01
              (t_seq n : ℝ) (X ω (t_seq n))
            rw [Real.norm_of_nonneg h01.1]; exact h01.2
          · rw [Set.indicator_of_notMem hω, norm_zero]; exact zero_le_one
        · by_cases hcl : ∀ s ∈ Icc (0 : ℝ≥0) t,
              ((s : ℝ), X ω s) ∈ closure (domainExhaustion Q (2 * k + 1))
          · rw [Set.indicator_of_mem hcl]
            have hcont_u := continuousOn_penalizedVal hb k 0 (a := 0) (u := (t : ℝ)) hφ_cont hφ_01
            have hp_tend : Tendsto (fun n : ℕ ↦ ((t_seq n : ℝ), X ω (t_seq n))) atTop
                (𝓝 ((t : ℝ), X ω t)) :=
              (NNReal.tendsto_coe.mpr ht_seq_tendsto).prodMk_nhds
                ((hX_cont ω).continuousAt.tendsto.comp ht_seq_tendsto)
            have hp_mem : ∀ n, ((t_seq n : ℝ), X ω (t_seq n)) ∈ Icc (0 : ℝ) (t : ℝ) ×ˢ Set.univ :=
              fun n ↦ ⟨⟨NNReal.coe_nonneg (t_seq n),
                NNReal.coe_le_coe.mpr (ht_seq_lt n).le⟩, trivial⟩
            have hlim := (hcont_u ((t : ℝ), X ω t) ⟨⟨ht_pos.le, le_rfl⟩, trivial⟩).tendsto.comp
              (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hp_tend
                (Eventually.of_forall hp_mem))
            have hval : penalizedVal Q b k 0 (t : ℝ) φ (t : ℝ) (X ω t) = φ (X ω t) :=
              penalizedVal_of_le Q b k 0 (t : ℝ) φ (t : ℝ) (X ω t) le_rfl
            rw [Function.uncurry_apply_pair, hval] at hlim
            refine hlim.congr fun n ↦ ?_
            have hmem_n : ω ∈ {ω | ∀ s ∈ Icc (0 : ℝ≥0) (t_seq n),
                ((s : ℝ), X ω s) ∈ closure (domainExhaustion Q (2 * k + 1))} :=
              fun s hs ↦ hcl s ⟨hs.1, hs.2.trans (ht_seq_lt n).le⟩
            dsimp only [Function.comp_apply, Function.uncurry_apply_pair]
            rw [Set.indicator_of_mem hmem_n]
          · rw [Set.indicator_of_notMem hcl]
            have hex : ∃ s₀ ∈ Icc (0 : ℝ≥0) t, s₀ < t ∧
                ((s₀ : ℝ), X ω s₀) ∉ closure (domainExhaustion Q (2 * k + 1)) := by
              push Not at hcl
              obtain ⟨s₀, hs₀, hnot⟩ := hcl
              rcases hs₀.2.lt_or_eq with hlt | rfl
              · exact ⟨s₀, hs₀, hlt, hnot⟩
              · have hopen : IsOpen ((closure (domainExhaustion Q (2 * k + 1)))ᶜ) :=
                  isClosed_closure.isOpen_compl
                have hpath : Continuous (fun s : ℝ≥0 ↦ ((s : ℝ), X ω s)) :=
                  NNReal.continuous_coe.prodMk (hX_cont ω)
                have hev := (hpath.continuousAt.tendsto.comp ht_seq_tendsto).eventually
                  (hopen.mem_nhds hnot)
                obtain ⟨N, hN⟩ := hev.exists
                exact ⟨t_seq N, ⟨zero_le, (ht_seq_lt N).le⟩, ht_seq_lt N, hN⟩
            obtain ⟨s₀, _, hs₀_lt, hs₀_not⟩ := hex
            obtain ⟨N, hN⟩ := (eventually_atTop.mp
              (ht_seq_tendsto.eventually (Ioi_mem_nhds hs₀_lt)))
            refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
            have hnot_n : ω ∉ {ω | ∀ s ∈ Icc (0 : ℝ≥0) (t_seq n),
                ((s : ℝ), X ω s) ∈ closure (domainExhaustion Q (2 * k + 1))} :=
              fun h ↦ hs₀_not (h s₀ ⟨zero_le, (hN n hn).le⟩)
            dsimp only
            rw [Set.indicator_of_notMem hnot_n]
      have hle_cl := ge_of_tendsto' htend_rhs_n hhi_n
      refine hle_cl.trans ?_
      have hsub : {ω | X ω 0 ∈ A ∧ ∀ s ∈ Icc (0 : ℝ≥0) t,
            ((s : ℝ), X ω s) ∈ closure (domainExhaustion Q (2 * k + 1))} ⊆
          {ω | X ω 0 ∈ A ∧ ∀ s ∈ Icc (0 : ℝ≥0) t, ((s : ℝ), X ω s) ∈ Q} := fun ω ⟨h1, h2⟩ ↦
        ⟨h1, fun s hs ↦ domainExhaustion_subset Q (2 * k + 2)
          (closure_domainExhaustion_subset Q (2 * k + 1) (h2 s hs))⟩
      have hCl_int_eq : ∫ ω in {ω | X ω 0 ∈ A},
          Set.indicator {ω | ∀ s ∈ Icc (0 : ℝ≥0) t,
              ((s : ℝ), X ω s) ∈ closure (domainExhaustion Q (2 * k + 1))}
            (fun ω ↦ φ (X ω t)) ω ∂P =
          ∫ ω in {ω | X ω 0 ∈ A ∧ ∀ s ∈ Icc (0 : ℝ≥0) t,
              ((s : ℝ), X ω s) ∈ closure (domainExhaustion Q (2 * k + 1))},
            φ (X ω t) ∂P := by
        rw [setIntegral_indicator hCl_t_meas]
        rfl
      rw [hCl_int_eq]
      have hφ_meas : Measurable (fun ω ↦ φ (X ω t)) := hφ_cont.measurable.comp (hX_meas' t)
      have hφ_int : IntegrableOn (fun ω ↦ φ (X ω t))
          {ω | X ω 0 ∈ A ∧ ∀ s ∈ Icc (0 : ℝ≥0) t, ((s : ℝ), X ω s) ∈ Q} P :=
        ((integrable_const (1 : ℝ)).mono' hφ_meas.aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (hφ_01 _).1]; exact (hφ_01 _).2)).integrableOn
      exact setIntegral_mono_set hφ_int (Eventually.of_forall fun ω ↦ (hφ_01 _).1)
        (Eventually.of_forall hsub)
    exact le_of_tendsto' hlim_k_lhs hhi_k

end FeynmanKacLimits

end PaperLib.ProbabilityTheory
