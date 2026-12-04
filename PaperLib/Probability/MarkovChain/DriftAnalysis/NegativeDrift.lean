module

public import PaperLib.Probability.MarkovChain.DriftAnalysis.NegativeDriftMGF
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Probability.Process.HittingTime
public import TauCeti.Probability.MarkovChain.Examples.IntegerWalk.Basic
public import TauCeti.Probability.Process.MarkovChain

import PaperLib.Probability.RandomWalk.GamblerRuin.IntegerWalk
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.Probability.Process.PathLaw.Filtration

/-!
# Oliveto–Witt Simplified Negative Drift Theorem

This module formalizes the Simplified Negative Drift Theorem of Oliveto and Witt (2011) in
non-asymptotic, Markov-chain, and asymptotic `o(d / log d)` forms on genuine Mathlib and `TauCeti`
probability carriers (`Measure`, `Filtration`, `StronglyAdapted`, `hittingAfter`, `condExp`,
`markovChainLaw`), building on the conditional exponential MGF and one-step contraction bounds in
`PaperLib.Probability.MarkovChain.DriftAnalysis.NegativeDriftMGF`.

## Main declarations

* `PaperLib.ProbabilityTheory.measureReal_hittingAfter_le_of_negativeDrift_nat`,
  `PaperLib.ProbabilityTheory.measureReal_hittingAfter_le_of_negativeDrift`: non-asymptotic
  Simplified Negative Drift Theorem.
* `PaperLib.ProbabilityTheory.markovChainLaw_real_hittingAfter_le_of_negativeDrift`,
  `PaperLib.ProbabilityTheory.HasLaw.measureReal_hittingAfter_le_of_negativeDrift`: Markov-chain
  and `HasLaw` specializations.
* `PaperLib.ProbabilityTheory.exists_const_asymptotic_negativeDrift`: asymptotic `o(d / log d)`
  form.
* `PaperLib.ProbabilityTheory.exists_biased_integerWalk_negativeDrift`,
  `PaperLib.ProbabilityTheory.symmetric_integerWalk_hittingAfter_le_four_mul_sq`,
  `PaperLib.ProbabilityTheory.not_negativeDrift_bound_of_symmetric_integerWalk`: non-degenerate
  positive and zero-drift sharpness witnesses on `TauCeti.Probability.integerWalk`.

## References

* P. S. Oliveto and C. Witt, *Simplified drift analysis for proving lower bounds in evolutionary
  computation*, Algorithmica **59** (2011), 369–386; Erratum, Algorithmica **65** (2013), 289–290.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal BigOperators Nat Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Non-asymptotic Simplified Negative Drift Theorem -/

section MainTheorems

private def stayEvent {Ω : Type*} (Y : ℕ → Ω → ℝ) (a b : ℝ) (s k : ℕ) : Set Ω :=
  {ω | b ≤ Y s ω} ∩ ⋂ j ∈ Finset.Ioc s k, {ω | a < Y j ω ∧ Y j ω < b}

private lemma measurableSet_stayEvent {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {Y : ℕ → Ω → ℝ} (hY : StronglyAdapted ℱ Y) (a b : ℝ)
    {s k : ℕ} (hsk : s ≤ k) :
    MeasurableSet[ℱ k] (stayEvent Y a b s k) :=
  (ℱ.mono hsk _ (measurableSet_Ici.preimage (hY s).measurable)).inter
    (Finset.measurableSet_biInter _ fun j hj ↦
      ℱ.mono (Finset.mem_Ioc.mp hj).2 _ (measurableSet_Ioo.preimage (hY j).measurable))

private lemma stayEvent_succ {Ω : Type*} (Y : ℕ → Ω → ℝ) (a b : ℝ) {s k : ℕ} (hsk : s ≤ k) :
    stayEvent Y a b s (k + 1) = stayEvent Y a b s k ∩ {ω | a < Y (k + 1) ω ∧ Y (k + 1) ω < b} := by
  ext ω; simp only [stayEvent, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_Ioc, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h0, hall⟩
    exact ⟨⟨h0, fun j hj ↦ hall j ⟨hj.1, hj.2.trans (Nat.le_succ k)⟩⟩,
      hall (k + 1) ⟨by omega, le_rfl⟩⟩
  · rintro ⟨⟨h0, hall⟩, hlast⟩
    refine ⟨h0, fun j hj ↦ ?_⟩
    rcases Nat.eq_or_lt_of_le hj.2 with rfl | hlt
    · exact hlast
    · exact hall j ⟨hj.1, Nat.lt_succ_iff.mp hlt⟩

private lemma integrable_and_integral_stayEvent_le {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {Y : ℕ → Ω → ℝ}
    {a b ε δ r : ℝ} (hY : StronglyAdapted ℱ Y) (hab : a < b) (hε : 0 < ε) (hδ : 0 < δ)
    (hr : 1 ≤ r)
    (h_drift : ∀ t : ℕ, {ω | a < Y t ω ∧ Y t ω < b}.indicator (fun _ ↦ ε) ≤ᵐ[μ]
      μ[{ω | a < Y t ω ∧ Y t ω < b}.indicator (fun ω ↦ Y (t + 1) ω - Y t ω) | ℱ t])
    (h_tail : ∀ t j : ℕ, {ω | a < Y t ω}.indicator
      (μ[{ω | (j : ℝ) ≤ |Y (t + 1) ω - Y t ω|}.indicator (1 : Ω → ℝ) | ℱ t]) ≤ᵐ[μ]
        fun _ ↦ r / (1 + δ) ^ j)
    (s k : ℕ) :
    Integrable ((stayEvent Y a b s (s + k)).indicator
      (fun ω ↦ Real.exp ((negDriftParam ε δ / r) * (b - Y (s + 1 + k) ω)))) μ ∧
      ∫ ω, (stayEvent Y a b s (s + k)).indicator
        (fun ω ↦ Real.exp ((negDriftParam ε δ / r) * (b - Y (s + 1 + k) ω))) ω ∂μ ≤
        negDriftAbsMGFBound (negDriftParam ε δ) δ := by
  set c : ℝ := negDriftParam ε δ
  have hc0 : 0 < c := negDriftParam_pos hε hδ
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  set α : ℝ := c / r
  have _hα_pos : 0 < α := div_pos hc0 hr_pos
  induction k with
  | zero =>
    simp only [Nat.add_zero]
    have hS_eq : stayEvent Y a b s s = {ω | b ≤ Y s ω} := by ext ω; simp [stayEvent]
    have hEb0 : MeasurableSet {ω | b ≤ Y s ω} :=
      (ℱ.le s) _ (measurableSet_Ici.preimage (hY s).measurable)
    have hmgf := condExp_exp_sub_succ_le_of_ge_of_tail_bound hY hab hc0 hδ
      (negDriftParam_le_half_log ε δ) hr s (h_tail s)
    rw [hS_eq]
    refine ⟨hmgf.1, (integral_condExp (ℱ.le s)).symm.trans_le
      ((integral_mono_ae integrable_condExp ((integrable_const _).indicator hEb0) hmgf.2).trans
      ((integral_mono ((integrable_const _).indicator hEb0) (integrable_const _) (fun ω ↦
        Set.indicator_le_self' (fun _ _ ↦ (negDriftAbsMGFBound_pos hc0.le hδ).le) ω)).trans
        (by simp)))⟩
  | succ k ih =>
    set t : ℕ := s + 1 + k
    have hsk : s ≤ s + k := Nat.le_add_right s k
    rw [show s + (k + 1) = t by dsimp [t]; omega,
      show s + 1 + (k + 1) = t + 1 by dsimp [t]; omega]
    have hS_t_eq : stayEvent Y a b s t =
        stayEvent Y a b s (s + k) ∩ {ω | a < Y t ω ∧ Y t ω < b} := by
      rw [show t = (s + k) + 1 by dsimp [t]; omega]; exact stayEvent_succ Y a b hsk
    have hS_t_m : MeasurableSet[ℱ t] (stayEvent Y a b s t) :=
      measurableSet_stayEvent hY a b (by dsimp [t]; omega)
    have hstep := condExp_exp_sub_succ_le_of_negativeDrift hY hε hδ hr t (h_drift t) (h_tail t)
    have h_ind_eq : (stayEvent Y a b s t).indicator
        (fun ω ↦ Real.exp (α * (b - Y (t + 1) ω))) =
        (stayEvent Y a b s t).indicator ({ω | a < Y t ω ∧ Y t ω < b}.indicator
          (fun ω ↦ Real.exp (α * (b - Y (t + 1) ω)))) := by
      ext ω; by_cases hω : ω ∈ stayEvent Y a b s t
      · have hωE : ω ∈ {ω | a < Y t ω ∧ Y t ω < b} := by rw [hS_t_eq] at hω; exact hω.2
        simp [Set.indicator_of_mem hω, Set.indicator_of_mem hωE]
      · simp [Set.indicator_of_notMem hω]
    refine ⟨by rw [h_ind_eq]; exact hstep.1.indicator ((ℱ.le t) _ hS_t_m), ?_⟩
    have hce_ind : μ[(stayEvent Y a b s t).indicator
        (fun ω ↦ Real.exp (α * (b - Y (t + 1) ω))) | ℱ t] =ᵐ[μ]
        (stayEvent Y a b s t).indicator (μ[{ω | a < Y t ω ∧ Y t ω < b}.indicator
          (fun ω ↦ Real.exp (α * (b - Y (t + 1) ω))) | ℱ t]) := by
      rw [h_ind_eq]; exact condExp_indicator hstep.1 hS_t_m
    have hexp_le_one : Real.exp (-(c * ε / (2 * r))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have h_ae_le : μ[(stayEvent Y a b s t).indicator
        (fun ω ↦ Real.exp (α * (b - Y (t + 1) ω))) | ℱ t] ≤ᵐ[μ]
        (stayEvent Y a b s (s + k)).indicator (fun ω ↦ Real.exp (α * (b - Y t ω))) := by
      filter_upwards [hce_ind, hstep.2] with ω h1 h2; rw [h1]
      by_cases hω : ω ∈ stayEvent Y a b s t
      · have hω' : ω ∈ stayEvent Y a b s (s + k) ∩ {ω | a < Y t ω ∧ Y t ω < b} := hS_t_eq ▸ hω
        rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω'.1]
        rw [Set.indicator_of_mem hω'.2] at h2
        exact h2.trans (by simpa using mul_le_mul_of_nonneg_right hexp_le_one (Real.exp_pos _).le)
      · rw [Set.indicator_of_notMem hω]
        exact Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) ω
    exact ((integral_condExp (ℱ.le t)).symm.trans_le
      (integral_mono_ae integrable_condExp ih.1 h_ae_le)).trans ih.2

private lemma measureReal_iUnion_finset_le {Ω ι : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] (s : Finset ι) (f : ι → Set Ω) :
    μ.real (⋃ i ∈ s, f i) ≤ ∑ i ∈ s, μ.real (f i) := by
  rw [measureReal_def]
  calc (μ (⋃ i ∈ s, f i)).toReal ≤ (∑ i ∈ s, μ (f i)).toReal :=
        ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun i _ ↦ measure_ne_top μ _)
          (measure_biUnion_finset_le s f)
    _ = ∑ i ∈ s, μ.real (f i) := ENNReal.toReal_sum fun i _ ↦ measure_ne_top μ _

/-- **Non-asymptotic Simplified Negative Drift Theorem (explicit integer horizon `N`)**. -/
theorem measureReal_hittingAfter_le_of_negativeDrift_nat
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} {Y : ℕ → Ω → ℝ} {a b ε δ r : ℝ}
    (hY : StronglyAdapted ℱ Y) (hab : a < b) (hε : 0 < ε) (hδ : 0 < δ) (hr : 1 ≤ r)
    (hD₀ : max 1 (4 / negDriftParam ε δ *
      Real.log (negDriftAbsMGFBound (negDriftParam ε δ) δ)) ≤ (b - a) / r)
    (h0 : ∀ᵐ ω ∂μ, b ≤ Y 0 ω)
    (h_drift : ∀ t : ℕ, {ω | a < Y t ω ∧ Y t ω < b}.indicator (fun _ ↦ ε) ≤ᵐ[μ]
      μ[{ω | a < Y t ω ∧ Y t ω < b}.indicator (fun ω ↦ Y (t + 1) ω - Y t ω) | ℱ t])
    (h_tail : ∀ t j : ℕ, {ω | a < Y t ω}.indicator
      (μ[{ω | (j : ℝ) ≤ |Y (t + 1) ω - Y t ω|}.indicator (1 : Ω → ℝ) | ℱ t]) ≤ᵐ[μ]
        fun _ ↦ r / (1 + δ) ^ j)
    {N : ℕ}
    (hN : (N : ℝ) ≤ (2 : ℝ) ^ (negDriftParam ε δ / (4 * Real.log 2) * (b - a) / r)) :
    μ.real {ω | hittingAfter (fun t ω ↦ Y t ω) (Set.Iic a) 0 ω ≤ (N : WithTop ℕ)} ≤
      (2 : ℝ) ^ (-(negDriftParam ε δ / (4 * Real.log 2) * (b - a) / r)) := by
  set c : ℝ := negDriftParam ε δ
  have hc0 : 0 < c := negDriftParam_pos hε hδ
  set C₀ : ℝ := negDriftAbsMGFBound c δ
  have hC₀_ge1 : 1 ≤ C₀ := one_le_negDriftAbsMGFBound hc0.le hδ
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  set α : ℝ := c / r
  have hα_pos : 0 < α := div_pos hc0 hr_pos
  set u : ℝ := (b - a) / r
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set z : ℝ := c / (4 * Real.log 2)
  have hpair_le : ∀ t ∈ Finset.Icc 1 N, ∀ s ∈ Finset.range t,
      μ.real (stayEvent Y a b s (t - 1) ∩ {ω | Y t ω ≤ a}) ≤ C₀ * Real.exp (-(c * u)) := by
    intro t ht s hs
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have hst : s < t := Finset.mem_range.mp hs
    have hstay := integrable_and_integral_stayEvent_le hY hab hε hδ hr h_drift h_tail s (t - 1 - s)
    rw [show s + (t - 1 - s) = t - 1 by omega, show s + 1 + (t - 1 - s) = t by omega] at hstay
    let E_st : Set Ω := stayEvent Y a b s (t - 1) ∩ {ω | Y t ω ≤ a}
    have hE_st_m : MeasurableSet E_st :=
      ((ℱ.le (t - 1)) _ (measurableSet_stayEvent hY a b (by omega))).inter
        ((ℱ.le t) _ (measurableSet_Iic.preimage (hY t).measurable))
    have h_ind_le : E_st.indicator (fun _ ↦ Real.exp (α * (b - a))) ≤
        (stayEvent Y a b s (t - 1)).indicator (fun ω ↦ Real.exp (α * (b - Y t ω))) := fun ω ↦ by
      by_cases hω : ω ∈ E_st
      · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω.1]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_left hω.2 b) hα_pos.le)
      · rw [Set.indicator_of_notMem hω]
        exact Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) ω
    have hmul_le : Real.exp (α * (b - a)) * μ.real E_st ≤ C₀ := by
      calc Real.exp (α * (b - a)) * μ.real E_st
          = ∫ ω, E_st.indicator (fun _ ↦ Real.exp (α * (b - a))) ω ∂μ := by
            rw [integral_indicator hE_st_m, setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ ω, (stayEvent Y a b s (t - 1)).indicator
              (fun ω ↦ Real.exp (α * (b - Y t ω))) ω ∂μ :=
            integral_mono ((integrable_const _).indicator hE_st_m) hstay.1 h_ind_le
        _ ≤ C₀ := hstay.2
    rw [show α * (b - a) = c * u by dsimp only [α, u]; ring] at hmul_le
    calc μ.real E_st = Real.exp (-(c * u)) * (Real.exp (c * u) * μ.real E_st) := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp (-(c * u)) * C₀ := mul_le_mul_of_nonneg_left hmul_le (Real.exp_pos _).le
      _ = C₀ * Real.exp (-(c * u)) := mul_comm _ _
  have hcover : {ω | b ≤ Y 0 ω} ∩
      {ω | hittingAfter (fun t ω ↦ Y t ω) (Set.Iic a) 0 ω ≤ (N : WithTop ℕ)} ⊆
      ⋃ t ∈ Finset.Icc 1 N, ⋃ s ∈ Finset.range t,
        (stayEvent Y a b s (t - 1) ∩ {ω | Y t ω ≤ a}) := by
    intro ω ⟨hω0, hωT⟩
    simp only [Set.mem_ofPred_eq] at hω0 hωT
    have hne_top : hittingAfter (fun t ω ↦ Y t ω) (Set.Iic a) 0 ω ≠ ⊤ :=
      ne_top_of_le_ne_top WithTop.coe_ne_top hωT
    obtain ⟨t, ht_eq⟩ := WithTop.ne_top_iff_exists.mp hne_top
    have ht_le : t ≤ N := WithTop.coe_le_coe.mp (ht_eq ▸ hωT)
    have hYt_le : Y t ω ≤ a := by
      have hm := hittingAfter_mem_set_of_ne_top (u := fun t ω ↦ Y t ω) (s := Set.Iic a) (n := 0)
        hne_top
      rwa [← ht_eq, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe] at hm
    have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr fun ht0 ↦ by rw [ht0] at hYt_le; linarith
    let S : Finset ℕ := (Finset.range t).filter (fun j ↦ b ≤ Y j ω)
    have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht1, hω0⟩⟩
    set s : ℕ := S.max' hS_ne
    have hs_mem : s ∈ S := Finset.max'_mem S hS_ne
    refine Set.mem_iUnion₂.mpr ⟨t, Finset.mem_Icc.mpr ⟨ht1, ht_le⟩,
      Set.mem_iUnion₂.mpr ⟨s, Finset.mem_range.mpr (Finset.mem_range.mp (Finset.mem_filter.mp
        hs_mem).1), ⟨⟨(Finset.mem_filter.mp hs_mem).2, Set.mem_iInter₂.mpr fun j hj ↦ ?_⟩,
        hYt_le⟩⟩⟩
    have hj_lt_t : j < t := by have := Finset.mem_Ioc.mp hj; omega
    have hnot_a : ¬ (Y j ω ≤ a) :=
      notMem_of_lt_hittingAfter (u := fun t ω ↦ Y t ω) (s := Set.Iic a) (n := 0)
        (ht_eq ▸ WithTop.coe_lt_coe.mpr hj_lt_t) (Nat.zero_le j)
    have hnot_b : ¬ (b ≤ Y j ω) := fun hjb ↦
      absurd (Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt_t, hjb⟩))
        (not_le_of_gt (Finset.mem_Ioc.mp hj).1)
    exact ⟨lt_of_not_ge hnot_a, lt_of_not_ge hnot_b⟩
  have hmeas_eq : μ.real {ω | hittingAfter (fun t ω ↦ Y t ω) (Set.Iic a) 0 ω ≤ (N : WithTop ℕ)} =
      μ.real ({ω | b ≤ Y 0 ω} ∩
        {ω | hittingAfter (fun t ω ↦ Y t ω) (Set.Iic a) 0 ω ≤ (N : WithTop ℕ)}) := by
    rw [measureReal_def, measureReal_def]; refine congrArg ENNReal.toReal (measure_congr ?_)
    filter_upwards [h0] with ω hω; exact ⟨fun h ↦ ⟨hω, h⟩, fun h ↦ h.2⟩
  have hsum_bound : μ.real {ω | hittingAfter (fun t ω ↦ Y t ω) (Set.Iic a) 0 ω ≤ (N : WithTop ℕ)} ≤
      (N : ℝ) ^ 2 * (C₀ * Real.exp (-(c * u))) := by
    rw [hmeas_eq]
    calc μ.real ({ω | b ≤ Y 0 ω} ∩
            {ω | hittingAfter (fun t ω ↦ Y t ω) (Set.Iic a) 0 ω ≤ (N : WithTop ℕ)})
        ≤ μ.real (⋃ t ∈ Finset.Icc 1 N, ⋃ s ∈ Finset.range t,
            (stayEvent Y a b s (t - 1) ∩ {ω | Y t ω ≤ a})) :=
          measureReal_mono hcover (measure_ne_top μ _)
      _ ≤ ∑ t ∈ Finset.Icc 1 N,
            μ.real (⋃ s ∈ Finset.range t, (stayEvent Y a b s (t - 1) ∩ {ω | Y t ω ≤ a})) :=
          measureReal_iUnion_finset_le _ _
      _ ≤ ∑ t ∈ Finset.Icc 1 N, ∑ s ∈ Finset.range t,
            μ.real (stayEvent Y a b s (t - 1) ∩ {ω | Y t ω ≤ a}) :=
          Finset.sum_le_sum fun t _ ↦ measureReal_iUnion_finset_le _ _
      _ ≤ ∑ t ∈ Finset.Icc 1 N, ∑ _s ∈ Finset.range t, (C₀ * Real.exp (-(c * u))) :=
          Finset.sum_le_sum fun t ht ↦ Finset.sum_le_sum fun s hs ↦ hpair_le t ht s hs
      _ ≤ ∑ _t ∈ Finset.Icc 1 N, ((N : ℝ) * (C₀ * Real.exp (-(c * u)))) := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.mem_Icc.mp ht).2)
            (mul_nonneg (zero_le_one.trans hC₀_ge1) (Real.exp_pos _).le)
      _ = (N : ℝ) ^ 2 * (C₀ * Real.exp (-(c * u))) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp only [Nat.add_sub_cancel]; ring
  have hN_sq : (N : ℝ) ^ 2 ≤ Real.exp (c / 2 * u) := by
    have hN_le : (N : ℝ) ≤ Real.exp (z * Real.log 2 * u) :=
      hN.trans_eq (by rw [show z * (b - a) / r = z * u by dsimp only [u]; ring,
        Real.rpow_def_of_pos two_pos]; congr 1; ring)
    calc (N : ℝ) ^ 2 ≤ (Real.exp (z * Real.log 2 * u)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg N) hN_le 2
      _ = Real.exp (c / 2 * u) := by
          rw [← Real.exp_nat_mul]; congr 1; dsimp only [z]; field_simp [hlog2_pos.ne']; ring
  have hC₀_exp : C₀ ≤ Real.exp (c / 4 * u) := by
    have hlog_le : Real.log C₀ ≤ c / 4 * u := by
      calc Real.log C₀ = c / 4 * (4 / c * Real.log C₀) := by field_simp [hc0.ne']
        _ ≤ c / 4 * u := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hD₀) (by positivity)
    exact (Real.exp_log (zero_lt_one.trans_le hC₀_ge1)).symm.trans_le (Real.exp_le_exp.mpr hlog_le)
  have hrhs_eq : (2 : ℝ) ^ (-(z * (b - a) / r)) = Real.exp (-(c / 4 * u)) := by
    rw [Real.rpow_def_of_pos two_pos]; congr 1; dsimp only [z, u]; field_simp [hlog2_pos.ne']
  calc μ.real {ω | hittingAfter (fun t ω ↦ Y t ω) (Set.Iic a) 0 ω ≤ (N : WithTop ℕ)}
      ≤ (N : ℝ) ^ 2 * (C₀ * Real.exp (-(c * u))) := hsum_bound
    _ ≤ Real.exp (c / 2 * u) * (Real.exp (c / 4 * u) * Real.exp (-(c * u))) := by gcongr
    _ = Real.exp (-(c / 4 * u)) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ = (2 : ℝ) ^ (-(z * (b - a) / r)) := hrhs_eq.symm

/-- **Oliveto–Witt Simplified Negative Drift Theorem (non-asymptotic form).** -/
theorem measureReal_hittingAfter_le_of_negativeDrift
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ z > 0, ∃ c > 0, ∃ D₀ > 0,
      ∀ {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
        {ℱ : Filtration ℕ m0} {Y : ℕ → Ω → ℝ} {a b r : ℝ},
        StronglyAdapted ℱ Y → a < b → 1 ≤ r → D₀ ≤ (b - a) / r → (∀ᵐ ω ∂μ, b ≤ Y 0 ω) →
        (∀ t : ℕ, {ω | a < Y t ω ∧ Y t ω < b}.indicator (fun _ ↦ ε) ≤ᵐ[μ]
          μ[{ω | a < Y t ω ∧ Y t ω < b}.indicator (fun ω ↦ Y (t + 1) ω - Y t ω) | ℱ t]) →
        (∀ t j : ℕ, {ω | a < Y t ω}.indicator
          (μ[{ω | (j : ℝ) ≤ |Y (t + 1) ω - Y t ω|}.indicator (1 : Ω → ℝ) | ℱ t]) ≤ᵐ[μ]
            fun _ ↦ r / (1 + δ) ^ j) →
        μ.real {ω | hittingAfter (fun t ω ↦ Y t ω) (Set.Iic a) 0 ω ≤
          (Nat.floor ((2 : ℝ) ^ (z * (b - a) / r)) : WithTop ℕ)} ≤
          (2 : ℝ) ^ (-(c * (b - a) / r)) := by
  have hc0 : 0 < negDriftParam ε δ := negDriftParam_pos hε hδ
  have _hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨negDriftParam ε δ / (4 * Real.log 2), div_pos hc0 (by positivity),
    negDriftParam ε δ / (4 * Real.log 2), div_pos hc0 (by positivity),
    max 1 (4 / negDriftParam ε δ * Real.log (negDriftAbsMGFBound (negDriftParam ε δ) δ)),
    lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
  intro Ω m0 μ _ ℱ Y a b r hY hab hr hD₀ h0 h_drift h_tail
  exact measureReal_hittingAfter_le_of_negativeDrift_nat hY hab hε hδ hr hD₀ h0 h_drift h_tail
    (Nat.floor_le (Real.rpow_pos_of_pos two_pos _).le)

end MainTheorems

/-! ### 2. Markov-chain specialization and asymptotic `o(d / log d)` form -/

section MarkovAndAsymptotic

private lemma condExp_pair_markovChainLaw {S : Type*} [MeasurableSpace S]
    {ν : Measure S} [IsProbabilityMeasure ν] {κ : Kernel S S} [IsMarkovKernel κ]
    (t : ℕ) {f : S → S → ℝ} (hf_meas : Measurable (Function.uncurry f))
    {M : ℝ} (hf_bdd : ∀ x : S, ∫⁻ y, ‖f x y‖ₑ ∂(κ x) ≤ ENNReal.ofReal M) :
    Integrable (fun ω : ℕ → S ↦ f (ω t) (ω (t + 1))) (markovChainLaw ν κ) ∧
      (markovChainLaw ν κ)[fun ω : ℕ → S ↦ f (ω t) (ω (t + 1)) | Filtration.piLE t]
        =ᵐ[markovChainLaw ν κ] fun ω ↦ ∫ y, f (ω t) y ∂(κ (ω t)) := by
  set P : Measure (ℕ → S) := markovChainLaw ν κ
  let pre : (ℕ → S) → (Fin (t + 1) → S) := fun ω i ↦ ω i.1
  let pair : (ℕ → S) → (Fin (t + 1) → S) × S := fun ω ↦ (pre ω, ω (t + 1))
  let F : (Fin (t + 1) → S) × S → ℝ := fun p ↦ Function.uncurry f (p.1 (Fin.last t), p.2)
  have hpre_m : Measurable pre := by fun_prop
  have hpair_m : Measurable pair := hpre_m.prodMk (measurable_pi_apply (t + 1))
  have hF_m : Measurable F :=
    hf_meas.comp (((measurable_pi_apply (Fin.last t)).comp measurable_fst).prodMk measurable_snd)
  set K : Kernel (Fin (t + 1) → S) S :=
    κ.comap (fun w : Fin (t + 1) → S ↦ w (Fin.last t)) (measurable_pi_apply (Fin.last t))
  have hjoint : P.map pair = P.map pre ⊗ₘ K := markovChainLaw_map_prefix_succ_eq_compProd ν κ t
  set M₀ : ℝ := max M 0
  have hf_bdd' : ∀ x : S, ∫⁻ y, ‖f x y‖ₑ ∂(κ x) ≤ ENNReal.ofReal M₀ := fun x ↦
    (hf_bdd x).trans (ENNReal.ofReal_le_ofReal (le_max_left M 0))
  have hKw_int : ∀ w : Fin (t + 1) → S, Integrable (fun y ↦ F (w, y)) (K w) := fun w ↦
    ⟨(hF_m.comp measurable_prodMk_left).aestronglyMeasurable, by
      rw [Kernel.comap_apply]; exact (hf_bdd' (w (Fin.last t))).trans_lt ENNReal.ofReal_lt_top⟩
  have hKw_norm_le : ∀ w : Fin (t + 1) → S, ∫ y, ‖F (w, y)‖ ∂(K w) ≤ M₀ := fun w ↦ by
    have heq : ENNReal.ofReal (∫ y, ‖F (w, y)‖ ∂(K w)) = ∫⁻ y, ‖F (w, y)‖ₑ ∂(K w) := by
      have hnorm : (fun y ↦ ‖F (w, y)‖ₑ) = fun y ↦ ENNReal.ofReal ‖F (w, y)‖ := by
        funext y; simp [Real.eNorm_eq_ofReal_abs]
      rw [hnorm, ofReal_integral_eq_lintegral_ofReal (hKw_int w).norm
        (Eventually.of_forall fun _ ↦ norm_nonneg _)]
    exact (ENNReal.ofReal_le_ofReal_iff (le_max_right M 0)).mp
      (by rw [heq, Kernel.comap_apply]; exact hf_bdd' _)
  have hF_int_comp : Integrable F (P.map pre ⊗ₘ K) := by
    rw [Measure.integrable_compProd_iff hF_m.aestronglyMeasurable]
    refine ⟨Eventually.of_forall hKw_int, Integrable.of_bound
      (hF_m.norm.stronglyMeasurable.integral_kernel_prod_right' (κ := K)).aestronglyMeasurable
      M₀ (Eventually.of_forall fun w ↦ ?_)⟩
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]; exact hKw_norm_le w
  have hfP : Integrable (fun ω : ℕ → S ↦ f (ω t) (ω (t + 1))) P :=
    ((integrable_map_measure hF_m.aestronglyMeasurable hpair_m.aemeasurable).mp
      (hjoint ▸ hF_int_comp)).congr (Eventually.of_forall fun ω ↦ by simp [F, pair, pre])
  have hg_m : StronglyMeasurable (fun w : Fin (t + 1) → S ↦ ∫ y, F (w, y) ∂(K w)) :=
    hF_m.stronglyMeasurable.integral_kernel_prod_right' (κ := K)
  have hpre_piLE : Measurable[Filtration.piLE t] pre := by
    rw [Filtration.piLE_eq_comap_prefix]; exact comap_measurable _
  have hg_piLE : StronglyMeasurable[Filtration.piLE t]
      (fun ω : ℕ → S ↦ ∫ y, f (ω t) y ∂(κ (ω t))) := by
    have heq : (fun ω : ℕ → S ↦ ∫ y, f (ω t) y ∂(κ (ω t))) =
        (fun w : Fin (t + 1) → S ↦ ∫ y, F (w, y) ∂(K w)) ∘ pre := by
      funext ω; simp [F, K, pre, Kernel.comap_apply]
    exact heq ▸ hg_m.comp_measurable hpre_piLE
  have hgP : Integrable (fun ω : ℕ → S ↦ ∫ y, f (ω t) y ∂(κ (ω t))) P :=
    ((integrable_map_measure hg_m.aestronglyMeasurable hpre_m.aemeasurable).mp
      hF_int_comp.integral_compProd).congr
      (Eventually.of_forall fun ω ↦ by simp [F, K, pre, Kernel.comap_apply])
  refine ⟨hfP, (ae_eq_condExp_of_forall_setIntegral_eq (Filtration.le _ t) hfP
    (fun _ _ _ ↦ hgP.integrableOn) ?_ hg_piLE.aestronglyMeasurable).symm⟩
  intro A hA _
  rw [Filtration.piLE_eq_comap_prefix] at hA; obtain ⟨A₀, hA₀, rfl⟩ := hA
  have hleft : ∫ ω in pre ⁻¹' A₀, f (ω t) (ω (t + 1)) ∂P =
      ∫ p in A₀ ×ˢ Set.univ, F p ∂(P.map pair) := by
    rw [show pre ⁻¹' A₀ = pair ⁻¹' (A₀ ×ˢ Set.univ) by ext ω; simp [pair]]
    exact (setIntegral_congr_ae (hpair_m (hA₀.prod MeasurableSet.univ))
      (Eventually.of_forall fun ω _ ↦ by simp [F, pair, pre])).trans
      (setIntegral_map (hA₀.prod MeasurableSet.univ) hF_m.aestronglyMeasurable
        hpair_m.aemeasurable).symm
  have hmid : ∫ p in A₀ ×ˢ Set.univ, F p ∂(P.map pair) =
      ∫ w in A₀, ∫ y, F (w, y) ∂(K w) ∂(P.map pre) := by
    rw [hjoint]; simpa using Measure.setIntegral_compProd (κ := K) hA₀ MeasurableSet.univ
      hF_int_comp.integrableOn
  have hright : ∫ w in A₀, ∫ y, F (w, y) ∂(K w) ∂(P.map pre) =
      ∫ ω in pre ⁻¹' A₀, ∫ y, f (ω t) y ∂(κ (ω t)) ∂P :=
    (setIntegral_map hA₀ hg_m.aestronglyMeasurable hpre_m.aemeasurable).trans
      (setIntegral_congr_ae (hpre_m hA₀)
        (Eventually.of_forall fun ω _ ↦ by simp [F, K, pre, Kernel.comap_apply]))
  exact (hleft.trans (hmid.trans hright)).symm

private lemma lintegral_enorm_sub_le_of_tail_bound {S : Type*} [MeasurableSpace S]
    {μ : Measure S} [IsProbabilityMeasure μ] {V : S → ℝ} (hV : Measurable V)
    {x : S} {r δ : ℝ} (hr : 1 ≤ r) (hδ : 0 < δ)
    (h_tail : ∀ j : ℕ, μ.real {y | (j : ℝ) ≤ |V y - V x|} ≤ r / (1 + δ) ^ j) :
    ∫⁻ y, ‖V y - V x‖ₑ ∂μ ≤ ENNReal.ofReal (1 + r * ∑' j : ℕ, (1 / (1 + δ)) ^ (j + 1)) := by
  have hsum : Summable fun j : ℕ ↦ (1 / (1 + δ)) ^ (j + 1) :=
    (summable_nat_add_iff 1).mpr
      (summable_geometric_of_lt_one (by positivity) ((div_lt_one (by linarith)).mpr (by linarith)))
  have hm_set : ∀ k : ℕ, MeasurableSet {z : S | (k : ℝ) ≤ |V z - V x|} := fun k ↦
    measurableSet_Ici.preimage (continuous_abs.measurable.comp (hV.sub measurable_const))
  have hpt : ∀ y : S, ‖V y - V x‖ₑ ≤
      1 + ∑' j : ℕ, ({z : S | ((j + 1 : ℕ) : ℝ) ≤ |V z - V x|}.indicator (1 : S → ℝ≥0∞) y) :=
    fun y ↦ by
      have hfin : (⌊|V y - V x|⌋₊ : ℝ≥0∞) = ∑ j ∈ Finset.range ⌊|V y - V x|⌋₊,
          ({z : S | ((j + 1 : ℕ) : ℝ) ≤ |V z - V x|}.indicator (1 : S → ℝ≥0∞) y) := by
        have hall : ∀ j ∈ Finset.range ⌊|V y - V x|⌋₊,
            ({z : S | ((j + 1 : ℕ) : ℝ) ≤ |V z - V x|}.indicator (1 : S → ℝ≥0∞) y) = 1 :=
          fun j hj ↦ by
            have hle := (Nat.le_floor_iff (abs_nonneg _)).mp (Finset.mem_range.mp hj)
            rw [Set.indicator_of_mem (show y ∈ {z | ((j + 1 : ℕ) : ℝ) ≤ |V z - V x|} from hle),
              Pi.one_apply]
        rw [Finset.sum_congr rfl hall, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      calc ‖V y - V x‖ₑ = ENNReal.ofReal |V y - V x| := Real.eNorm_eq_ofReal_abs _
        _ ≤ ENNReal.ofReal ((⌊|V y - V x|⌋₊ : ℝ) + 1) :=
            ENNReal.ofReal_le_ofReal (Nat.lt_floor_add_one _).le
        _ = 1 + (⌊|V y - V x|⌋₊ : ℝ≥0∞) := by
            rw [ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_natCast,
              ENNReal.ofReal_one, add_comm]
        _ ≤ 1 + ∑' j : ℕ, _ := add_le_add le_rfl (hfin ▸ sum_le_tsum (Finset.range ⌊|V y - V x|⌋₊))
  calc ∫⁻ y, ‖V y - V x‖ₑ ∂μ ≤ ∫⁻ y, (1 + ∑' j : ℕ,
        ({z : S | ((j + 1 : ℕ) : ℝ) ≤ |V z - V x|}.indicator (1 : S → ℝ≥0∞) y)) ∂μ :=
        lintegral_mono hpt
    _ = 1 + ∑' j : ℕ, μ {z : S | ((j + 1 : ℕ) : ℝ) ≤ |V z - V x|} := by
        rw [lintegral_add_left measurable_const, lintegral_one, measure_univ,
          lintegral_tsum (f := fun j y ↦
            ({z : S | ((j + 1 : ℕ) : ℝ) ≤ |V z - V x|}.indicator (1 : S → ℝ≥0∞) y))
            fun j ↦ (measurable_const.indicator (hm_set (j + 1))).aemeasurable]
        congr 1; refine tsum_congr fun j ↦ ?_; rw [lintegral_indicator (hm_set (j + 1))]; simp
    _ ≤ 1 + ∑' j : ℕ, ENNReal.ofReal (r * (1 / (1 + δ)) ^ (j + 1)) := by
        refine add_le_add le_rfl (tsum_le_tsum fun j ↦ ?_)
        rw [← ofReal_measureReal (μ := μ) (s := {z | ((j + 1 : ℕ) : ℝ) ≤ |V z - V x|})]
        refine ENNReal.ofReal_le_ofReal ((h_tail (j + 1)).trans_eq ?_)
        rw [one_div, inv_pow, div_eq_mul_inv]
    _ = ENNReal.ofReal (1 + r * ∑' j : ℕ, (1 / (1 + δ)) ^ (j + 1)) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity) (hsum.mul_left r),
          ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add zero_le_one (tsum_nonneg fun _ ↦ by positivity), tsum_mul_left]

/-- **Markov-chain specialization of the Simplified Negative Drift Theorem** for
`markovChainLaw ν κ` and potential `V : S → ℝ`. -/
theorem markovChainLaw_real_hittingAfter_le_of_negativeDrift
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ z > 0, ∃ c > 0, ∃ D₀ > 0,
      ∀ {S : Type*} [MeasurableSpace S] {ν : Measure S} [IsProbabilityMeasure ν]
        {κ : Kernel S S} [IsMarkovKernel κ] {V : S → ℝ} {a b r : ℝ},
        Measurable V → a < b → 1 ≤ r → D₀ ≤ (b - a) / r → (∀ᵐ x ∂ν, b ≤ V x) →
        (∀ x, a < V x → V x < b → ε ≤ ∫ y, (V y - V x) ∂(κ x)) →
        (∀ x, a < V x → ∀ j : ℕ, (κ x).real {y | (j : ℝ) ≤ |V y - V x|} ≤ r / (1 + δ) ^ j) →
        (markovChainLaw ν κ).real
          {ω | hittingAfter (fun t ω ↦ V (ω t)) (Set.Iic a) 0 ω ≤
            (Nat.floor ((2 : ℝ) ^ (z * (b - a) / r)) : WithTop ℕ)} ≤
          (2 : ℝ) ^ (-(c * (b - a) / r)) := by
  obtain ⟨z, hz, c, hc, D₀, hD₀, hmain⟩ := measureReal_hittingAfter_le_of_negativeDrift ε δ hε hδ
  refine ⟨z, hz, c, hc, D₀, hD₀, ?_⟩
  intro S _ ν _ κ _ V a b r hV hab hr hD₀_le h0 hdrift htail
  set P : Measure (ℕ → S) := markovChainLaw ν κ
  let Y : ℕ → (ℕ → S) → ℝ := fun t ω ↦ V (ω t)
  have hY : StronglyAdapted (Filtration.piLE (X := fun _ : ℕ ↦ S)) Y := fun t ↦
    (hV.comp (Filtration.adapted_piLE t)).stronglyMeasurable
  have hY0 : ∀ᵐ ω ∂P, b ≤ Y 0 ω := ae_of_ae_map (measurable_pi_apply 0).aemeasurable
    ((markovChainLaw_map_eval_zero ν κ).symm ▸ h0)
  have hY_drift : ∀ t : ℕ, {ω | a < Y t ω ∧ Y t ω < b}.indicator (fun _ ↦ ε) ≤ᵐ[P]
      P[{ω | a < Y t ω ∧ Y t ω < b}.indicator (fun ω ↦ Y (t + 1) ω - Y t ω) |
        Filtration.piLE t] := fun t ↦ by
    let f : S → S → ℝ := fun z y ↦ if a < V z ∧ V z < b then V y - V z else 0
    have hf_m : Measurable (Function.uncurry f) :=
      Measurable.ite (((measurableSet_Ioi.preimage hV).inter
        (measurableSet_Iio.preimage hV)).preimage measurable_fst)
        ((hV.comp measurable_snd).sub (hV.comp measurable_fst)) measurable_const
    set M := 1 + r * ∑' j : ℕ, (1 / (1 + δ)) ^ (j + 1)
    have hf_bdd : ∀ x : S, ∫⁻ y, ‖f x y‖ₑ ∂(κ x) ≤ ENNReal.ofReal M := fun x ↦ by
      by_cases hx : a < V x ∧ V x < b
      · rw [show (fun y ↦ ‖f x y‖ₑ) = fun y ↦ ‖V y - V x‖ₑ by funext y; simp [f, hx]]
        exact lintegral_enorm_sub_le_of_tail_bound hV hr hδ (htail x hx.1)
      · rw [show (fun y ↦ ‖f x y‖ₑ) = fun _ ↦ 0 by funext y; simp [f, hx]]; simp
    have hpair := condExp_pair_markovChainLaw (ν := ν) (κ := κ) t hf_m hf_bdd
    have hind : (fun ω : ℕ → S ↦ f (ω t) (ω (t + 1))) =
        {ω | a < Y t ω ∧ Y t ω < b}.indicator (fun ω ↦ Y (t + 1) ω - Y t ω) := by
      ext ω; by_cases hω : a < Y t ω ∧ Y t ω < b <;> simp [f, Y, hω]
    rw [← hind]; filter_upwards [hpair.2] with ω hω
    by_cases hωE : a < Y t ω ∧ Y t ω < b
    · rw [Set.indicator_of_mem (show ω ∈ {ω | a < Y t ω ∧ Y t ω < b} from hωE)]
      dsimp only [P]; rw [hω]; simp only [f, Y, ite_eq_left hωE]; exact hdrift (ω t) hωE.1 hωE.2
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | a < Y t ω ∧ Y t ω < b} from hωE)]
      dsimp only [P]; rw [hω]; simp [f, Y, ite_eq_right hωE]
  have hY_tail : ∀ t j : ℕ, {ω | a < Y t ω}.indicator
      (P[{ω | (j : ℝ) ≤ |Y (t + 1) ω - Y t ω|}.indicator (1 : (ℕ → S) → ℝ) |
        Filtration.piLE t]) ≤ᵐ[P] fun _ ↦ r / (1 + δ) ^ j := fun t j ↦ by
    let f : S → S → ℝ := fun z y ↦ if (j : ℝ) ≤ |V y - V z| then 1 else 0
    have hf_m : Measurable (Function.uncurry f) :=
      Measurable.ite (measurableSet_Ici.preimage (continuous_abs.measurable.comp
        ((hV.comp measurable_snd).sub (hV.comp measurable_fst)))) measurable_const measurable_const
    have hf_bdd : ∀ x : S, ∫⁻ y, ‖f x y‖ₑ ∂(κ x) ≤ ENNReal.ofReal 1 := fun x ↦ by
      rw [ENNReal.ofReal_one]
      exact (lintegral_mono (g := fun _ ↦ (1 : ℝ≥0∞)) fun y ↦ by
        dsimp only [f]; split_ifs <;> simp).trans_eq (by simp)
    have hpair := condExp_pair_markovChainLaw (ν := ν) (κ := κ) t hf_m hf_bdd
    have hind : (fun ω : ℕ → S ↦ f (ω t) (ω (t + 1))) =
        {ω | (j : ℝ) ≤ |Y (t + 1) ω - Y t ω|}.indicator (1 : (ℕ → S) → ℝ) := by
      ext ω; simp [f, Y, Set.indicator_apply]
    rw [← hind]; filter_upwards [hpair.2] with ω hω
    by_cases hωE : a < Y t ω
    · rw [Set.indicator_of_mem (show ω ∈ {ω | a < Y t ω} from hωE)]; dsimp only [P]; rw [hω]
      have hm_y : MeasurableSet {y : S | (j : ℝ) ≤ |V y - V (ω t)|} :=
        measurableSet_Ici.preimage (continuous_abs.measurable.comp (hV.sub measurable_const))
      have hint_eq : ∫ y, f (ω t) y ∂(κ (ω t)) =
          (κ (ω t)).real {y | (j : ℝ) ≤ |V y - V (ω t)|} := by
        rw [show (fun y ↦ f (ω t) y) = {y | (j : ℝ) ≤ |V y - V (ω t)|}.indicator 1 by
          funext y; simp [f, Set.indicator_apply], integral_indicator_one hm_y]
      rw [hint_eq]; exact htail (ω t) hωE j
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | a < Y t ω} from hωE)]; positivity
  exact hmain hY hab hr hD₀_le hY0 hY_drift hY_tail

/-- `HasLaw` specialization of `markovChainLaw_real_hittingAfter_le_of_negativeDrift` for any
process `X : ℕ → Ω → S` whose path has law `markovChainLaw ν κ`. -/
theorem HasLaw.measureReal_hittingAfter_le_of_negativeDrift
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ z > 0, ∃ c > 0, ∃ D₀ > 0,
      ∀ {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
        {μ : Measure Ω} {ν : Measure S} [IsProbabilityMeasure ν]
        {κ : Kernel S S} [IsMarkovKernel κ] {X : ℕ → Ω → S} {V : S → ℝ} {a b r : ℝ},
        HasLaw (fun ω n ↦ X n ω) (markovChainLaw ν κ) μ → Measurable V → a < b → 1 ≤ r →
        D₀ ≤ (b - a) / r → (∀ᵐ x ∂ν, b ≤ V x) →
        (∀ x, a < V x → V x < b → ε ≤ ∫ y, (V y - V x) ∂(κ x)) →
        (∀ x, a < V x → ∀ j : ℕ, (κ x).real {y | (j : ℝ) ≤ |V y - V x|} ≤ r / (1 + δ) ^ j) →
        μ.real {ω | hittingAfter (fun t ω ↦ V (X t ω)) (Set.Iic a) 0 ω ≤
          (Nat.floor ((2 : ℝ) ^ (z * (b - a) / r)) : WithTop ℕ)} ≤
          (2 : ℝ) ^ (-(c * (b - a) / r)) := by
  obtain ⟨z, hz, c, hc, D₀, hD₀, hmc⟩ :=
    markovChainLaw_real_hittingAfter_le_of_negativeDrift ε δ hε hδ
  refine ⟨z, hz, c, hc, D₀, hD₀, ?_⟩
  intro Ω S _ _ μ ν _ κ _ X V a b r hX hV hab hr hD₀_le h0 hdrift htail
  have hadapt : Adapted (Filtration.piLE (X := fun _ : ℕ ↦ S)) fun t ω ↦ V (ω t) :=
    fun t ↦ hV.comp (Filtration.adapted_piLE t)
  have hmeas_set : MeasurableSet {ω : ℕ → S | hittingAfter (fun t ω ↦ V (ω t)) (Set.Iic a) 0 ω ≤
      (Nat.floor ((2 : ℝ) ^ (z * (b - a) / r)) : WithTop ℕ)} :=
    (Filtration.le _ _) _ (hadapt.isStoppingTime_hittingAfter measurableSet_Iic _)
  exact le_of_eq_of_le (hX.measureReal_eq hmeas_set) (hmc hV hab hr hD₀_le h0 hdrift htail)

/-- **Oliveto–Witt Simplified Negative Drift Theorem (asymptotic `o(d / log d)` form).** -/
theorem exists_const_asymptotic_negativeDrift
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) {r : ℝ → ℝ}
    (hr_ge : ∀ d, 1 ≤ r d) (hr_o : r =o[atTop] fun d ↦ d / Real.log d) :
    ∃ z > 0, ∃ c > 0, ∃ d₀ > 0,
      ∀ d, d₀ ≤ d →
      ∀ {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
        {ℱ : Filtration ℕ m0} {Y : ℕ → Ω → ℝ} {a b : ℝ},
        b - a = d → StronglyAdapted ℱ Y → (∀ᵐ ω ∂μ, b ≤ Y 0 ω) →
        (∀ t : ℕ, {ω | a < Y t ω ∧ Y t ω < b}.indicator (fun _ ↦ ε) ≤ᵐ[μ]
          μ[{ω | a < Y t ω ∧ Y t ω < b}.indicator (fun ω ↦ Y (t + 1) ω - Y t ω) | ℱ t]) →
        (∀ t j : ℕ, {ω | a < Y t ω}.indicator
          (μ[{ω | (j : ℝ) ≤ |Y (t + 1) ω - Y t ω|}.indicator (1 : Ω → ℝ) | ℱ t]) ≤ᵐ[μ]
            fun _ ↦ r d / (1 + δ) ^ j) →
        μ.real {ω | hittingAfter (fun t ω ↦ Y t ω) (Set.Iic a) 0 ω ≤
          (Nat.floor ((2 : ℝ) ^ (z * d / r d)) : WithTop ℕ)} ≤
          (2 : ℝ) ^ (-(c * d / r d)) := by
  obtain ⟨z, hz, c, hc, D₀, hD₀, hmain⟩ := measureReal_hittingAfter_le_of_negativeDrift ε δ hε hδ
  obtain ⟨d₁, hd₁⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (Real.exp 1)).and (hr_o.bound (div_pos one_pos hD₀)))
  refine ⟨z, hz, c, hc, max 1 d₁, lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
  intro d hd Ω m0 μ _ ℱ Y a b hba hY h0 h_drift h_tail
  obtain ⟨hexp_le, hr_bd⟩ := hd₁ d ((le_max_right _ _).trans hd)
  have hd_pos : 0 < d := lt_of_lt_of_le (Real.exp_pos 1) hexp_le
  have hlog_ge : 1 ≤ Real.log d :=
    (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hexp_le)
  have hr_pos : 0 < r d := lt_of_lt_of_le zero_lt_one (hr_ge d)
  rw [Real.norm_of_nonneg hr_pos.le,
    Real.norm_of_nonneg (div_nonneg hd_pos.le (zero_le_one.trans hlog_ge))] at hr_bd
  have hD₀_le : D₀ ≤ (b - a) / r d := by
    rw [hba, le_div_iff₀ hr_pos]
    exact (mul_le_mul_of_nonneg_left hr_bd hD₀.le).trans
      ((by field_simp [hD₀.ne'] : D₀ * ((1 / D₀) * (d / Real.log d)) = d / Real.log d).trans_le
        (div_le_self hd_pos.le hlog_ge))
  simpa [hba] using hmain hY (by linarith : a < b) (hr_ge d) hD₀_le h0 h_drift h_tail

end MarkovAndAsymptotic

/-! ### 3. Non-degenerate positive and sharpness witnesses -/

section Witnesses

private lemma integerWalk_jump_tail_le (p : unitInterval) (x : ℤ) (j : ℕ) :
    (integerWalk p x).real {y : ℤ | (j : ℝ) ≤ |(y : ℝ) - (x : ℝ)|} ≤ 2 / (1 + 1 : ℝ) ^ j := by
  rcases j with _ | _ | j
  · exact measureReal_le_one.trans (by norm_num)
  · exact measureReal_le_one.trans (by norm_num)
  · have hzero : integerWalk p x {y : ℤ | ((j + 2 : ℕ) : ℝ) ≤ |(y : ℝ) - (x : ℝ)|} = 0 := by
      rw [integerWalk_apply]
      refine bernoulliMeasure_apply_of_notMem_of_notMem p MeasurableSet.of_discrete ?_ ?_
      · simp only [Set.mem_ofPred_eq, not_le, Int.cast_add, Int.cast_one]
        rw [show (x : ℝ) + 1 - x = 1 by ring, abs_one]; exact_mod_cast show 1 < j + 2 by omega
      · simp only [Set.mem_ofPred_eq, not_le, Int.cast_sub, Int.cast_one]
        rw [show (x : ℝ) - 1 - x = -1 by ring, abs_neg, abs_one]
        exact_mod_cast show 1 < j + 2 by omega
    rw [measureReal_def, hzero, ENNReal.toReal_zero]; positivity

/-- **Positive witness on `TauCeti.Probability.integerWalk` (`p = 2 / 3`)**: the biased random
walk with upward probability `2 / 3` (`ε = 1 / 3`, `δ = 1`, `r = 2`) started at `d : ℤ` hits
`(-∞, 0]` within `⌊2 ^ (z * d / 2)⌋` steps with probability `≤ 2 ^ (-(c * d / 2))`. -/
theorem exists_biased_integerWalk_negativeDrift :
    ∃ z > 0, ∃ c > 0, ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      (markovChainLaw (Measure.dirac (d : ℤ))
        (integerWalk ⟨2 / 3, by norm_num, by norm_num⟩)).real
        {ω | hittingAfter (fun t ω ↦ (ω t : ℝ)) (Set.Iic 0) 0 ω ≤
          (Nat.floor ((2 : ℝ) ^ (z * (d : ℝ) / 2)) : WithTop ℕ)} ≤
        (2 : ℝ) ^ (-(c * (d : ℝ) / 2)) := by
  let p : unitInterval := ⟨2 / 3, by norm_num, by norm_num⟩
  obtain ⟨z, hz, c, hc, D₀, _, hmc⟩ :=
    markovChainLaw_real_hittingAfter_le_of_negativeDrift (1 / 3) 1 (by norm_num) one_pos
  refine ⟨z, hz, c, hc, max 1 (Nat.ceil (2 * D₀)), fun d hd ↦ ?_⟩
  have hd1 : 1 ≤ d := (le_max_left _ _).trans hd
  have hd_ceil : 2 * D₀ ≤ (d : ℝ) :=
    (Nat.le_ceil (2 * D₀)).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hd))
  have h0_ae : ∀ᵐ x : ℤ ∂(Measure.dirac (d : ℤ)), (d : ℝ) ≤ (x : ℝ) := by simp
  have hdrift_p : ∀ x : ℤ, 0 < (x : ℝ) → (x : ℝ) < d →
      (1 / 3 : ℝ) ≤ ∫ y : ℤ, ((y : ℝ) - (x : ℝ)) ∂(integerWalk p x) := fun x _ _ ↦ by
    rw [integerWalk_apply, integral_bernoulliMeasure]
    dsimp [p]; simp only [Int.cast_add, Int.cast_sub, Int.cast_one]; ring_nf; norm_num
  simpa [sub_zero, p] using hmc (κ := integerWalk p) (V := fun k : ℤ ↦ (k : ℝ))
    (a := 0) (b := (d : ℝ)) (r := 2) Measurable.of_discrete (by positivity) (by norm_num)
    (by linarith) h0_ae hdrift_p (fun x _ j ↦ integerWalk_jump_tail_le p x j)

/-- **Quadratic hitting-time lower bound for the unbiased walk (`p = 1 / 2`)**: started at
`d ≥ 1`, the symmetric nearest-neighbor walk on `ℤ` hits `(-∞, 0]` within `4 * d ^ 2` steps with
probability at least `1 / 4`. -/
theorem symmetric_integerWalk_hittingAfter_le_four_mul_sq {d : ℕ} (hd : 1 ≤ d) :
    (1 / 4 : ℝ) ≤
      (markovChainLaw (Measure.dirac (d : ℤ))
        (integerWalk ⟨1 / 2, by norm_num, by norm_num⟩)).real
        {ω | hittingAfter (fun t ω ↦ (ω t : ℝ)) (Set.Iic 0) 0 ω ≤
          ((4 * d ^ 2 : ℕ) : WithTop ℕ)} := by
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hp : (p : ℝ) = 1 / 2 := rfl
  set P := markovChainLaw (Measure.dirac (d : ℤ)) (integerWalk p)
  let T₀ : (ℕ → ℤ) → WithTop ℕ := hittingAfter (fun k ω ↦ ω k) (Set.Iic (0 : ℤ)) 0
  let Tpair : (ℕ → ℤ) → WithTop ℕ :=
    hittingAfter (fun k ω ↦ ω k) ({(0 : ℤ), (2 * d : ℤ)} : Set ℤ) 0
  have hT_eq : ∀ ω, hittingAfter (fun t ω ↦ (ω t : ℝ)) (Set.Iic 0) 0 ω = T₀ ω := fun ω ↦ by
    apply WithTop.eq_of_forall_le_coe_iff; intro m
    simp only [hittingAfter_le_iff, Set.mem_Iic, Int.cast_nonpos, T₀]
  have hhit : P.real (hitBeforeEvent {(0 : ℤ)} {(2 * d : ℤ)}) = 1 / 2 := by
    have h := integerWalk_hitBeforeProb_left_of_eq_half hp (a := 0) (b := (2 * d : ℤ))
      (x := (d : ℤ)) (by omega) (by omega) (by omega)
    rw [Kernel.hitBeforeProb_def] at h; rw [h]
    have hd_ne : ((2 * d : ℤ) : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [hd_ne]; ring
  have hmean : ∫⁻ ω, ENat.toENNReal (Tpair ω) ∂P = ENNReal.ofReal ((d : ℝ) ^ 2) := by
    have h := integerWalk_meanSetHittingTime_pair_of_eq_half hp (a := 0) (b := (2 * d : ℤ))
      (x := (d : ℤ)) (by omega) (by omega) (by omega)
    rw [Kernel.meanSetHittingTime_def] at h; simpa [sub_zero, two_mul, sq, Tpair, P] using h
  have hmarkov : P.real {ω | ((4 * d ^ 2 : ℕ) : WithTop ℕ) < Tpair ω} ≤ 1 / 4 := by
    let N : ℕ := 4 * d ^ 2
    have hTpair_m : Measurable fun ω ↦ ENat.toENNReal (Tpair ω) :=
      (measurable_of_countable (fun z : WithTop ℕ ↦ ENat.toENNReal z)).comp
        ((Filtration.adapted_piLE (X := fun _ ↦ ℤ)).isStoppingTime_hittingAfter
          (MeasurableSet.of_discrete : MeasurableSet ({(0 : ℤ), (2 * d : ℤ)} : Set ℤ))).measurable'
    have hmul := mul_meas_ge_le_lintegral₀ (μ := P) hTpair_m.aemeasurable (N : ℝ≥0∞)
    have hsub : {ω | (N : WithTop ℕ) < Tpair ω} ⊆
        {ω | (N : ℝ≥0∞) ≤ ENat.toENNReal (Tpair ω)} := fun ω hω ↦ by
      by_cases htop : Tpair ω = ⊤
      · rw [Set.mem_ofPred_eq, htop]; exact le_top.trans_eq ENat.toENNReal_top.symm
      · obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp htop
        have hle : N ≤ k := (WithTop.coe_lt_coe.mp (hk ▸ hω)).le
        rw [Set.mem_ofPred_eq, ← hk]
        exact (Nat.cast_le.mpr hle).trans_eq (ENat.toENNReal_coe k).symm
    have hle_enn : (N : ℝ≥0∞) * P {ω | (N : WithTop ℕ) < Tpair ω} ≤ ENNReal.ofReal ((d : ℝ) ^ 2) :=
      (mul_le_mul_right (measure_mono hsub) (N : ℝ≥0∞)).trans (hmul.trans hmean.le)
    have hle_real : (N : ℝ) * P.real {ω | (N : WithTop ℕ) < Tpair ω} ≤ (d : ℝ) ^ 2 := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
      rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (sq_nonneg _)] at h1
    exact ((le_div_iff₀' (by dsimp [N]; positivity : 0 < (N : ℝ))).mpr hle_real).trans_eq
      (by dsimp [N]; push_cast; field_simp)
  have hsub_ev : hitBeforeEvent {(0 : ℤ)} {(2 * d : ℤ)} ⊆
      {ω | ((4 * d ^ 2 : ℕ) : WithTop ℕ) < Tpair ω} ∪
        {ω | T₀ ω ≤ ((4 * d ^ 2 : ℕ) : WithTop ℕ)} := fun ω hω ↦ by
    by_cases hgt : ((4 * d ^ 2 : ℕ) : WithTop ℕ) < Tpair ω
    · exact Or.inl hgt
    · right
      obtain ⟨j, ⟨_, hj_le⟩, hj_mem⟩ := hittingAfter_le_iff.mp (le_of_not_gt hgt)
      dsimp only [T₀]
      rcases hj_mem with hj0 | hj2d
      · exact (hittingAfter_le_of_mem (Nat.zero_le j)
          (le_of_eq (Set.mem_singleton_iff.mp hj0))).trans (WithTop.coe_le_coe.mpr hj_le)
      · have hlt_2d : hittingAfter (fun k ω ↦ ω k) {(0 : ℤ)} 0 ω < WithTop.some j :=
          lt_of_lt_of_le (mem_hitBeforeEvent_iff.mp hω)
            (hittingAfter_le_of_mem (Nat.zero_le j) hj2d)
        obtain ⟨k, ⟨hk0, hkj⟩, hk0_mem⟩ := hittingAfter_lt_iff.mp hlt_2d
        exact (hittingAfter_le_of_mem hk0 (le_of_eq (Set.mem_singleton_iff.mp hk0_mem))).trans
          (WithTop.coe_le_coe.mpr (hkj.le.trans hj_le))
  have hsum := (measureReal_mono hsub_ev (μ := P)).trans (measureReal_union_le _ _)
  have hset_eq : {ω | hittingAfter (fun t ω ↦ (ω t : ℝ)) (Set.Iic 0) 0 ω ≤
      ((4 * d ^ 2 : ℕ) : WithTop ℕ)} = {ω | T₀ ω ≤ ((4 * d ^ 2 : ℕ) : WithTop ℕ)} := by
    ext ω; simp [hT_eq]
  rw [hset_eq]; linarith

/-- **Sharpness witness (`ε = 0`)**: the symmetric nearest-neighbor random walk (`p = 1 / 2`)
satisfies all hypotheses of the Negative Drift Theorem with `ε = 0` (`δ = 1`, `r = 2`, `a = 0`,
`b = d`), yet for every `z > 0` and `c > 0`, the exponential hitting-time upper bound fails for
all sufficiently large `d : ℕ`. -/
theorem not_negativeDrift_bound_of_symmetric_integerWalk :
    let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    (∀ x : ℤ, ∫ y : ℤ, ((y : ℝ) - (x : ℝ)) ∂(integerWalk p x) = 0) ∧
    (∀ x : ℤ, ∀ j : ℕ, (integerWalk p x).real {y | (j : ℝ) ≤ |(y : ℝ) - (x : ℝ)|} ≤
      2 / (1 + 1 : ℝ) ^ j) ∧
    ∀ z > 0, ∀ c > 0, ∀ᶠ d : ℕ in atTop,
      (2 : ℝ) ^ (-(c * (d : ℝ) / 2)) <
        (markovChainLaw (Measure.dirac (d : ℤ)) (integerWalk p)).real
          {ω | hittingAfter (fun t ω ↦ (ω t : ℝ)) (Set.Iic 0) 0 ω ≤
            (Nat.floor ((2 : ℝ) ^ (z * (d : ℝ) / 2)) : WithTop ℕ)} := by
  dsimp only
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  refine ⟨fun x ↦ ?_, fun x j ↦ ?_, fun z hz c hc ↦ ?_⟩
  · rw [integerWalk_apply, integral_bernoulliMeasure]
    dsimp [p]; simp only [Int.cast_add, Int.cast_sub, Int.cast_one]; ring
  · exact integerWalk_jump_tail_le p x j
  · have hpoly : (fun d : ℕ ↦ (d : ℝ) ^ 2) =o[atTop] fun d : ℕ ↦ ((2 : ℝ) ^ (z / 2)) ^ d :=
      isLittleO_pow_const_const_pow_of_one_lt 2 (Real.one_lt_rpow one_lt_two (by positivity))
    have hev1 : ∀ᶠ d : ℕ in atTop, (4 : ℝ) * (d : ℝ) ^ 2 + 1 ≤ (2 : ℝ) ^ (z * (d : ℝ) / 2) := by
      filter_upwards [hpoly.bound (show (0 : ℝ) < 1 / 8 by norm_num), eventually_ge_atTop 3] with
        d hd3 h3
      have hpow_eq : ((2 : ℝ) ^ (z / 2)) ^ d = (2 : ℝ) ^ (z * (d : ℝ) / 2) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (z / 2)) d, ← Real.rpow_mul two_pos.le]; congr 1; ring
      rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (pow_nonneg (by positivity) _),
        hpow_eq] at hd3
      have hd_sq : (1 : ℝ) ≤ 4 * (d : ℝ) ^ 2 := by
        have hd3' : (3 : ℝ) ≤ d := by exact_mod_cast h3
        nlinarith
      linarith
    have hev2 : ∀ᶠ d : ℕ in atTop, (2 : ℝ) ^ (-(c * (d : ℝ) / 2)) < 1 / 4 := by
      have hfn : (fun d : ℕ ↦ (2 : ℝ) ^ (-(c * (d : ℝ) / 2))) =
          fun d : ℕ ↦ ((2 : ℝ) ^ (-(c / 2))) ^ d := by
        funext d; rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(c / 2))) d, ← Real.rpow_mul two_pos.le]
        congr 1; ring
      have htend : Tendsto (fun d : ℕ ↦ (2 : ℝ) ^ (-(c * (d : ℝ) / 2))) atTop (𝓝 0) := by
        rw [hfn]
        exact tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_pos_of_pos two_pos _).le
          (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
      exact htend.eventually_lt_const (by norm_num)
    filter_upwards [eventually_ge_atTop 1, hev1, hev2] with d hd1 h4d h2lt
    have hmono_ev : {ω : ℕ → ℤ | hittingAfter (fun t ω ↦ (ω t : ℝ)) (Set.Iic 0) 0 ω ≤
        ((4 * d ^ 2 : ℕ) : WithTop ℕ)} ⊆
        {ω : ℕ → ℤ | hittingAfter (fun t ω ↦ (ω t : ℝ)) (Set.Iic 0) 0 ω ≤
          (Nat.floor ((2 : ℝ) ^ (z * (d : ℝ) / 2)) : WithTop ℕ)} := fun ω hω ↦
      hω.trans (WithTop.coe_le_coe.mpr (Nat.le_floor (by push_cast; linarith)))
    exact (h2lt.trans_le (symmetric_integerWalk_hittingAfter_le_four_mul_sq hd1)).trans_le
      (measureReal_mono hmono_ev)

end Witnesses

end PaperLib.ProbabilityTheory
