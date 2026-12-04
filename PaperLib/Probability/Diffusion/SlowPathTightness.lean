/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Diffusion.Generator
public import PaperLib.Probability.Diffusion.MartingaleProblem
public import PaperLib.Probability.Diffusion.MartingaleTightness
public import PaperLib.Probability.FunctionalLimit.PathConvergence

import PaperLib.Probability.Diffusion.FellerDiffusion
import PaperLib.Probability.Diffusion.PathSpaceDuhamel
import PaperLib.Probability.FunctionalLimit.Modulus
import PaperLib.Probability.MarkovProcess.FellerStrongMarkov
import PaperLib.Probability.MarkovProcess.PathLawFamily
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Uniform Path-Space Tightness for Bounded-Coefficient Slow Diffusions

This module builds on `PaperLib.Probability.Diffusion.MartingaleTightness` to prove
`PaperLib.ProbabilityTheory.isTightMeasureSet_slow_paths_of_bounded_drift_cov`: any sequence of
adapted, a.s. continuous processes `(θ n, Y n)` solving the slow martingale problem over
`CompactSupportC2Domain (Fin d → ℝ)` with globally continuous, uniformly bounded coefficients
`(b, A)` and tight initial laws `(P n).map (Y n 0)` has tight path laws on `C(ℝ≥0, Fin d → ℝ)`.

The proof derives exact stopped polynomial martingale identities for
`y_i^k * smoothCutoffFin d R hR y` (`1 ≤ k ≤ 4`), applies Fubini's theorem to obtain uniform
fourth-moment increment bounds on stopped paths, combines them with uniform compact containment
from `compact_containment_of_canonical_martingales`, and invokes the single-basepoint
Arzelà–Ascoli tightness criterion on `C([0, N], Fin d → ℝ)`.

## Main declarations

* `PaperLib.ProbabilityTheory.isTightMeasureSet_slow_paths_of_bounded_drift_cov`

* `\label{spt:sec}`: section overview.
* `\label{spt:thm-tightness}`:
  `PaperLib.ProbabilityTheory.isTightMeasureSet_slow_paths_of_bounded_drift_cov`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal Interval Matrix NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Stopped Fourth-Moment Bounds and Slow-Path Tightness -/

section SlowPathTightness

private lemma coordPartial_coordPow {d : ℕ} (i j : Fin d) (k : ℕ) (y : Fin d → ℝ) :
    coordPartial j (fun z : Fin d → ℝ ↦ (z i) ^ k) y =
      if j = i then (k : ℝ) * (y i) ^ (k - 1) else 0 := by
  rw [coordPartial_eq_deriv_update]
  by_cases hji : j = i
  · subst hji
    have hupd : (fun t : ℝ ↦ (Function.update y j t j) ^ k) = id ^ k :=
      funext fun t ↦ by simp
    rw [hupd]
    simp only [↓reduceIte]
    rw [((hasDerivAt_id (y j)).pow k).deriv]
    simp
  · have hc : (fun t : ℝ ↦ (Function.update y j t i) ^ k) = fun _ ↦ (y i) ^ k :=
      funext fun t ↦ by rw [Function.update_of_ne (Ne.symm hji)]
    rw [hc]
    simp only [hji, ↓reduceIte, deriv_const]

private lemma multivariateDiffusionGenerator_coordPow {d : ℕ}
    (b : (Fin d → ℝ) → Fin d → ℝ) (A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (i : Fin d) (y : Fin d → ℝ) :
    multivariateDiffusionGenerator b A (fun z ↦ z i) y = b y i ∧
    multivariateDiffusionGenerator b A (fun z ↦ (z i) ^ 2) y = 2 * b y i * y i + A y i i ∧
    multivariateDiffusionGenerator b A (fun z ↦ (z i) ^ 3) y =
      3 * b y i * (y i) ^ 2 + 3 * A y i i * y i ∧
    multivariateDiffusionGenerator b A (fun z ↦ (z i) ^ 4) y =
      4 * b y i * (y i) ^ 3 + 6 * A y i i * (y i) ^ 2 := by
  have hcp1 (k : ℕ) (j : Fin d) :
      coordPartial j (fun z : Fin d → ℝ ↦ (z i) ^ k) =
        fun z ↦ if j = i then (k : ℝ) * (z i) ^ (k - 1) else 0 :=
    funext fun z ↦ coordPartial_coordPow i j k z
  have hcp2 (k : ℕ) (l j : Fin d) :
      coordPartial l (coordPartial j (fun z : Fin d → ℝ ↦ (z i) ^ k)) y =
        if j = i then if l = i then (k : ℝ) * ((k - 1 : ℕ) : ℝ) * (y i) ^ (k - 2)
        else 0 else 0 := by
    rw [hcp1 k j]
    by_cases hji : j = i
    · simp only [hji, ↓reduceIte]
      rw [coordPartial_eq_deriv_update]
      by_cases hli : l = i
      · subst hli
        have hupd : (fun t : ℝ ↦ (k : ℝ) * (Function.update y l t l) ^ (k - 1)) =
            fun t ↦ (k : ℝ) * (id ^ (k - 1)) t := funext fun t ↦ by simp
        rw [hupd]
        simp only [↓reduceIte]
        have hd := (((hasDerivAt_id (y l)).pow (k - 1)).const_mul (k : ℝ)).deriv
        rw [hd]
        simp only [id_eq, mul_one, Nat.sub_sub]
        ring
      · have hc : (fun t : ℝ ↦ (k : ℝ) * (Function.update y l t i) ^ (k - 1)) =
            fun _ ↦ (k : ℝ) * (y i) ^ (k - 1) :=
          funext fun t ↦ by rw [Function.update_of_ne (Ne.symm hli)]
        rw [hc]
        simp only [hli, ↓reduceIte, deriv_const]
    · simp only [hji, ↓reduceIte]
      rw [coordPartial_eq_deriv_update, deriv_const]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : (fun z : Fin d → ℝ ↦ z i) = fun z ↦ (z i) ^ 1 := funext fun z ↦ (pow_one _).symm
    rw [h1, multivariateDiffusionGenerator_apply]
    simp_rw [hcp2 1, hcp1 1]
    simp
  · rw [multivariateDiffusionGenerator_apply]
    simp_rw [hcp2 2, hcp1 2]
    simp [Finset.sum_ite_eq', Finset.mem_univ]; ring
  · rw [multivariateDiffusionGenerator_apply]
    simp_rw [hcp2 3, hcp1 3]
    simp [Finset.sum_ite_eq', Finset.mem_univ]; ring
  · rw [multivariateDiffusionGenerator_apply]
    simp_rw [hcp2 4, hcp1 4]
    simp [Finset.sum_ite_eq', Finset.mem_univ]; ring

private lemma continuous_intervalIntegral_pair {S : Type*} [TopologicalSpace S]
    [SecondCountableTopology S] [MetrizableSpace S] {g : S → ℝ} (hg : Continuous g)
    {Mg : ℝ} (hMg : ∀ x, |g x| ≤ Mg) :
    Continuous (fun p : C(ℝ≥0, S) × ℝ≥0 ↦ ∫ r in (0 : ℝ)..(p.2 : ℝ), g (p.1 r.toNNReal)) := by
  refine continuous_iff_seqContinuous.mpr fun v p hv ↦ ?_
  have h1 : Tendsto (fun n ↦ ∫ r in (0 : ℝ)..(p.2 : ℝ), g ((v n).1 r.toNNReal)) atTop
      (𝓝 (∫ r in (0 : ℝ)..(p.2 : ℝ), g (p.1 r.toNNReal))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ max 0 Mg) ?_ ?_ intervalIntegrable_const ?_
    · exact Eventually.of_forall fun n ↦
        (hg.comp ((v n).1.continuous.comp continuous_real_toNNReal)).aestronglyMeasurable
    · exact Eventually.of_forall fun n ↦ ae_of_all _ fun r _ ↦
        (Real.norm_eq_abs _).trans_le ((hMg _).trans (le_max_right _ _))
    · exact ae_of_all _ fun r _ ↦
        (hg.tendsto _).comp (((continuous_eval_const r.toNNReal).tendsto p.1).comp
          ((continuous_fst.tendsto p).comp hv))
  have h2 : Tendsto (fun n ↦ ∫ r in (p.2 : ℝ)..((v n).2 : ℝ), g ((v n).1 r.toNNReal))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n ↦ max 0 Mg * |((v n).2 : ℝ) - (p.2 : ℝ)|) (fun n ↦ ?_) ?_
    · have hi := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (p.2 : ℝ)) (b := ((v n).2 : ℝ)) (f := fun r ↦ g ((v n).1 r.toNNReal))
        (C := max 0 Mg) fun r _ ↦
          (Real.norm_eq_abs _).trans_le ((hMg _).trans (le_max_right _ _))
      simpa [mul_comm] using hi
    · have hcoe := (NNReal.continuous_coe.tendsto p.2).comp ((continuous_snd.tendsto p).comp hv)
      have hsub := hcoe.sub (tendsto_const_nhds (x := (p.2 : ℝ)))
      rw [sub_self] at hsub
      simpa using tendsto_const_nhds.mul hsub.abs
  have hadd := h1.add h2
  rw [add_zero] at hadd
  exact hadd.congr fun n ↦ intervalIntegral.integral_add_adjacent_intervals
    ((hg.comp ((v n).1.continuous.comp continuous_real_toNNReal)).intervalIntegrable _ _)
    ((hg.comp ((v n).1.continuous.comp continuous_real_toNNReal)).intervalIntegrable _ _)

private lemma integral_sub_zero_eq {f : ℝ → ℝ} {a b : ℝ}
    (ha : IntervalIntegrable f volume 0 a) (hab : IntervalIntegrable f volume a b) :
    (∫ r in (0 : ℝ)..b, f r) - (∫ r in (0 : ℝ)..a, f r) = ∫ r in a..b, f r := by
  have h := intervalIntegral.integral_add_adjacent_intervals ha hab
  linarith

private lemma measurable_min_stoppingTime_pathFiltration {S : Type*} [TopologicalSpace S]
    [SecondCountableTopology S] [MetrizableSpace S] [MeasurableSpace S] [BorelSpace S]
    {τ : C(ℝ≥0, S) → ℝ≥0} (hτ : IsStoppingTime (pathFiltration S) (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (s : ℝ≥0) :
    Measurable[pathFiltration S s] (fun γ : C(ℝ≥0, S) ↦ min s (τ γ)) := by
  refine measurable_of_Iic fun u ↦ ?_
  by_cases hsu : s ≤ u
  · have heq : (fun γ : C(ℝ≥0, S) ↦ min s (τ γ)) ⁻¹' Iic u = Set.univ := by
      ext γ; simp [le_trans (min_le_left s (τ γ)) hsu]
    rw [heq]; exact MeasurableSet.univ
  · have hus : u ≤ s := le_of_not_ge hsu
    have heq : (fun γ : C(ℝ≥0, S) ↦ min s (τ γ)) ⁻¹' Iic u =
        {γ | (τ γ : WithTop ℝ≥0) ≤ (u : WithTop ℝ≥0)} := by
      ext γ
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, min_le_iff,
        WithTop.coe_le_coe]
      exact ⟨fun h ↦ h.resolve_left hsu, fun h ↦ Or.inr h⟩
    rw [heq]
    exact (pathFiltration S).mono hus _ (hτ u)

private lemma measurable_eval_min_stoppingTime_pathFiltration {S : Type*} [TopologicalSpace S]
    [SecondCountableTopology S] [MetrizableSpace S] [MeasurableSpace S] [BorelSpace S]
    {τ : C(ℝ≥0, S) → ℝ≥0} (hτ : IsStoppingTime (pathFiltration S) (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (s : ℝ≥0) :
    Measurable[pathFiltration S s] (fun γ : C(ℝ≥0, S) ↦ γ (min s (τ γ))) := by
  have heq : (fun γ : C(ℝ≥0, S) ↦ γ (min s (τ γ))) =
      (fun p : C(ℝ≥0, S) × ℝ≥0 ↦ p.1 p.2) ∘ fun γ ↦ (pathStop s γ, min s (τ γ)) := by
    ext γ
    simp [Function.comp_apply, pathStop_apply]
  rw [heq]
  exact continuous_eval.measurable.comp
    ((measurable_pathStop_pathFiltration s).prodMk
      (measurable_min_stoppingTime_pathFiltration hτ s))

private lemma exitStop_meas_setup {d : ℕ} (N : ℕ) (R : ℝ) :
    let F : Set (ℝ × (Fin d → ℝ)) := {p | R ≤ ‖p.2‖}
    IsClosed F ∧
      Measurable (clampedStopTime (N : ℝ≥0) (firstHittingTime F)) ∧
      MeasurableSet {γ : C(ℝ≥0, ℝ × (Fin d → ℝ)) | ‖(γ 0).2‖ < R} := by
  have hF : IsClosed {p : ℝ × (Fin d → ℝ) | R ≤ ‖p.2‖} :=
    isClosed_le continuous_const continuous_snd.norm
  exact ⟨hF, measurable_clampedStopTime (measurable_firstHittingTime hF) _,
    (isOpen_lt continuous_snd.norm continuous_const).measurableSet.preimage
      (continuous_eval_const 0).measurable⟩

private lemma integrable_stopped_coordPow_diff {d : ℕ}
    {μ : Measure C(ℝ≥0, ℝ × (Fin d → ℝ))} [IsProbabilityMeasure μ]
    (N : ℕ) {R : ℝ} (hR : 0 < R) (i : Fin d) (k m : ℕ) (s u : ℝ≥0) :
    let F : Set (ℝ × (Fin d → ℝ)) := {p | R ≤ ‖p.2‖}
    let τ : C(ℝ≥0, ℝ × (Fin d → ℝ)) → ℝ≥0 := clampedStopTime (N : ℝ≥0) (firstHittingTime F)
    let A₀ : Set C(ℝ≥0, ℝ × (Fin d → ℝ)) := {γ | ‖(γ 0).2‖ < R}
    Integrable (A₀.indicator (fun γ ↦ ((γ (min s (τ γ))).2 i) ^ m *
      (((γ (min u (τ γ))).2 i) ^ k - ((γ (min s (τ γ))).2 i) ^ k))) μ := by
  intro F τ A₀
  obtain ⟨_, hτ_meas, hA₀_meas⟩ := exitStop_meas_setup (d := d) N R
  have hcoord_cont : Continuous (fun p : ℝ × (Fin d → ℝ) ↦ p.2 i) :=
    (continuous_apply i).comp continuous_snd
  have hms : Measurable (fun γ : C(ℝ≥0, ℝ × (Fin d → ℝ)) ↦ (γ (min s (τ γ))).2 i) :=
    hcoord_cont.measurable.comp
      (continuous_eval.measurable.comp (measurable_id.prodMk (measurable_const.min hτ_meas)))
  have hmu : Measurable (fun γ : C(ℝ≥0, ℝ × (Fin d → ℝ)) ↦ (γ (min u (τ γ))).2 i) :=
    hcoord_cont.measurable.comp
      (continuous_eval.measurable.comp (measurable_id.prodMk (measurable_const.min hτ_meas)))
  refine Integrable.of_bound
    (((hms.pow_const m).mul ((hmu.pow_const k).sub (hms.pow_const k))).indicator
      hA₀_meas).aestronglyMeasurable (R ^ m * (2 * R ^ k)) (ae_of_all _ fun γ ↦ ?_)
  by_cases hγ : γ ∈ A₀
  · rw [Set.indicator_of_mem hγ, Real.norm_eq_abs, abs_mul]
    have hs' : |(γ (min s (τ γ))).2 i| ≤ R :=
      ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm _ i)).trans
        (norm_eval_le_of_le_clamped_firstHittingTime hγ (min_le_right s (τ γ)))
    have hu' : |(γ (min u (τ γ))).2 i| ≤ R :=
      ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm _ i)).trans
        (norm_eval_le_of_le_clamped_firstHittingTime hγ (min_le_right u (τ γ)))
    refine mul_le_mul (by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hs' m)
      ((abs_sub _ _).trans (by
        have a1 : |((γ (min u (τ γ))).2 i) ^ k| ≤ R ^ k := by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hu' k
        have a2 : |((γ (min s (τ γ))).2 i) ^ k| ≤ R ^ k := by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hs' k
        linarith)) (abs_nonneg _) (by positivity)
  · rw [Set.indicator_of_notMem hγ, norm_zero]; positivity

private lemma integrable_stopped_coordPow_gen {d : ℕ}
    {b : ℝ → (Fin d → ℝ) → Fin d → ℝ}
    {A : ℝ → (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    (hb_cont : ∀ i, Continuous (fun p : ℝ × (Fin d → ℝ) ↦ b p.1 p.2 i))
    (hA_cont : ∀ i j, Continuous (fun p : ℝ × (Fin d → ℝ) ↦ A p.1 p.2 i j))
    {Cb CA : ℝ} (hCb : 0 ≤ Cb) (hCA : 0 ≤ CA)
    (hb_bdd : ∀ u y i, |b u y i| ≤ Cb) (hA_bdd : ∀ u y i j, |A u y i j| ≤ CA)
    {μ : Measure C(ℝ≥0, ℝ × (Fin d → ℝ))} [IsProbabilityMeasure μ]
    (N : ℕ) {R : ℝ} (hR : 0 < R) (i : Fin d) (k m : ℕ)
    {s u : ℝ≥0} (hsu : s ≤ u) (huN : u ≤ (N : ℝ≥0)) :
    let F : Set (ℝ × (Fin d → ℝ)) := {p | R ≤ ‖p.2‖}
    let τ : C(ℝ≥0, ℝ × (Fin d → ℝ)) → ℝ≥0 := clampedStopTime (N : ℝ≥0) (firstHittingTime F)
    let A₀ : Set C(ℝ≥0, ℝ × (Fin d → ℝ)) := {γ | ‖(γ 0).2‖ < R}
    Integrable (A₀.indicator (fun γ ↦ ((γ (min s (τ γ))).2 i) ^ m *
      ∫ r in (min s (τ γ) : ℝ)..(min u (τ γ) : ℝ),
        multivariateDiffusionGenerator (b (γ r.toNNReal).1) (A (γ r.toNNReal).1)
          (fun z ↦ (z i) ^ k) (γ r.toNNReal).2)) μ := by
  intro F τ A₀
  obtain ⟨_, hτ_meas, hA₀_meas⟩ := exitStop_meas_setup (d := d) N R
  let fk : (Fin d → ℝ) → ℝ := fun y ↦ (y i) ^ k * smoothCutoffFin d R hR y
  have hfk_dom : fk ∈ CompactSupportC2Domain (Fin d → ℝ) :=
    mul_smoothCutoffFin_mem_domain hR ((contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i).pow k)
  obtain ⟨hgk_cont, Mgk, hMgk⟩ :=
    contDiff_and_bounded_multivariateDiffusionGenerator hb_cont hA_cont hCb hCA
      hb_bdd hA_bdd hfk_dom
  have hcongr : A₀.indicator (fun γ ↦ ((γ (min s (τ γ))).2 i) ^ m *
      ∫ r in (min s (τ γ) : ℝ)..(min u (τ γ) : ℝ),
        multivariateDiffusionGenerator (b (γ r.toNNReal).1) (A (γ r.toNNReal).1)
          (fun z ↦ (z i) ^ k) (γ r.toNNReal).2) =
      A₀.indicator (fun γ ↦ ((γ (min s (τ γ))).2 i) ^ m *
        ∫ r in (min s (τ γ) : ℝ)..(min u (τ γ) : ℝ),
          multivariateDiffusionGenerator (b (γ r.toNNReal).1) (A (γ r.toNNReal).1)
            fk (γ r.toNNReal).2) := by
    ext γ
    by_cases hγ : γ ∈ A₀
    · simp only [Set.indicator_of_mem hγ]; congr 1
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      have hle : (min s (τ γ) : ℝ) ≤ (min u (τ γ) : ℝ) := by
        exact_mod_cast min_le_min_right (τ γ) hsu
      rw [Set.uIcc_of_le hle] at hr
      have hr_le : r.toNNReal ≤ τ γ :=
        (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans (min_le_right u (τ γ))
      exact (multivariateDiffusionGenerator_mul_smoothCutoffFin_eq hR _ _
        (norm_eval_le_of_le_clamped_firstHittingTime hγ hr_le)).symm
    · simp [Set.indicator_of_notMem hγ]
  rw [hcongr]
  have hjoint (v : ℝ≥0) : Measurable (fun γ : C(ℝ≥0, ℝ × (Fin d → ℝ)) ↦
      ∫ r in (0 : ℝ)..(min v (τ γ) : ℝ),
        multivariateDiffusionGenerator (b (γ r.toNNReal).1) (A (γ r.toNNReal).1)
          fk (γ r.toNNReal).2) :=
    (continuous_intervalIntegral_pair hgk_cont hMgk).measurable.comp
      (measurable_id.prodMk (measurable_const.min hτ_meas))
  have hint_meas : Measurable (fun γ : C(ℝ≥0, ℝ × (Fin d → ℝ)) ↦
      ∫ r in (min s (τ γ) : ℝ)..(min u (τ γ) : ℝ),
        multivariateDiffusionGenerator (b (γ r.toNNReal).1) (A (γ r.toNNReal).1)
          fk (γ r.toNNReal).2) := by
    have heq : (fun γ : C(ℝ≥0, ℝ × (Fin d → ℝ)) ↦
        ∫ r in (min s (τ γ) : ℝ)..(min u (τ γ) : ℝ),
          multivariateDiffusionGenerator (b (γ r.toNNReal).1) (A (γ r.toNNReal).1)
            fk (γ r.toNNReal).2) =
        fun γ ↦ (∫ r in (0 : ℝ)..(min u (τ γ) : ℝ),
            multivariateDiffusionGenerator (b (γ r.toNNReal).1) (A (γ r.toNNReal).1)
              fk (γ r.toNNReal).2) -
          (∫ r in (0 : ℝ)..(min s (τ γ) : ℝ),
            multivariateDiffusionGenerator (b (γ r.toNNReal).1) (A (γ r.toNNReal).1)
              fk (γ r.toNNReal).2) := by
      ext γ
      exact (integral_sub_zero_eq
        ((hgk_cont.comp (γ.continuous.comp continuous_real_toNNReal)).intervalIntegrable _ _)
        ((hgk_cont.comp (γ.continuous.comp continuous_real_toNNReal)).intervalIntegrable _ _)).symm
    rw [heq]; exact (hjoint u).sub (hjoint s)
  have hcoord_cont : Continuous (fun p : ℝ × (Fin d → ℝ) ↦ p.2 i) :=
    (continuous_apply i).comp continuous_snd
  have hms : Measurable (fun γ : C(ℝ≥0, ℝ × (Fin d → ℝ)) ↦ (γ (min s (τ γ))).2 i) :=
    hcoord_cont.measurable.comp
      (continuous_eval.measurable.comp (measurable_id.prodMk (measurable_const.min hτ_meas)))
  refine Integrable.of_bound
    (((hms.pow_const m).mul hint_meas).indicator hA₀_meas).aestronglyMeasurable
    (R ^ m * (max 0 Mgk * (N : ℝ))) (ae_of_all _ fun γ ↦ ?_)
  by_cases hγ : γ ∈ A₀
  · rw [Set.indicator_of_mem hγ, Real.norm_eq_abs, abs_mul]
    have hs' : |(γ (min s (τ γ))).2 i| ≤ R :=
      ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm _ i)).trans
        (norm_eval_le_of_le_clamped_firstHittingTime hγ (min_le_right s (τ γ)))
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (min s (τ γ) : ℝ)) (b := (min u (τ γ) : ℝ))
      (f := fun r : ℝ ↦ multivariateDiffusionGenerator (b (γ r.toNNReal).1) (A (γ r.toNNReal).1)
        fk (γ r.toNNReal).2)
      (C := max 0 Mgk) fun r _ ↦
        (Real.norm_eq_abs _).trans_le ((hMgk (γ r.toNNReal)).trans (le_max_right _ _))
    rw [Real.norm_eq_abs] at hi
    have hlen : |(min u (τ γ) : ℝ) - (min s (τ γ) : ℝ)| ≤ (N : ℝ) := by
      have hle : (min s (τ γ) : ℝ) ≤ (min u (τ γ) : ℝ) := by
        exact_mod_cast min_le_min_right (τ γ) hsu
      have hu' : (min u (τ γ) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (min_le_left u (τ γ)).trans huN
      rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      have hnn : (0 : ℝ) ≤ (min s (τ γ) : ℝ) := by positivity
      linarith
    exact mul_le_mul (by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hs' m)
      (hi.trans (mul_le_mul_of_nonneg_left hlen (le_max_left _ _)))
      (abs_nonneg _) (by positivity)
  · rw [Set.indicator_of_notMem hγ, norm_zero]; positivity

private lemma integral_stopped_coordPow_mul {d : ℕ}
    {b : ℝ → (Fin d → ℝ) → Fin d → ℝ}
    {A : ℝ → (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    (hb_cont : ∀ i, Continuous (fun p : ℝ × (Fin d → ℝ) ↦ b p.1 p.2 i))
    (hA_cont : ∀ i j, Continuous (fun p : ℝ × (Fin d → ℝ) ↦ A p.1 p.2 i j))
    {Cb CA : ℝ} (hCb : 0 ≤ Cb) (hCA : 0 ≤ CA)
    (hb_bdd : ∀ u y i, |b u y i| ≤ Cb) (hA_bdd : ∀ u y i j, |A u y i j| ≤ CA)
    {μ : Measure C(ℝ≥0, ℝ × (Fin d → ℝ))} [IsProbabilityMeasure μ]
    (hmart : ∀ f ∈ CompactSupportC2Domain (Fin d → ℝ),
      Martingale (fun t (γ : C(ℝ≥0, ℝ × (Fin d → ℝ))) ↦ f (γ t).2 - f (γ 0).2 -
        ∫ r in (0 : ℝ)..(t : ℝ),
          multivariateDiffusionGenerator (b (γ r.toNNReal).1) (A (γ r.toNNReal).1)
            f (γ r.toNNReal).2)
        (pathFiltration (ℝ × (Fin d → ℝ))) μ)
    (N : ℕ) {R : ℝ} (hR : 0 < R) (i : Fin d) (k m : ℕ)
    {s t : ℝ≥0} (hst : s ≤ t) (htN : t ≤ (N : ℝ≥0)) :
    let F : Set (ℝ × (Fin d → ℝ)) := {p | R ≤ ‖p.2‖}
    let τ : C(ℝ≥0, ℝ × (Fin d → ℝ)) → ℝ≥0 := clampedStopTime (N : ℝ≥0) (firstHittingTime F)
    let A₀ : Set C(ℝ≥0, ℝ × (Fin d → ℝ)) := {γ | ‖(γ 0).2‖ < R}
    ∫ γ, A₀.indicator (fun γ ↦ ((γ (min s (τ γ))).2 i) ^ m *
        (((γ (min t (τ γ))).2 i) ^ k - ((γ (min s (τ γ))).2 i) ^ k)) γ ∂μ =
      ∫ γ, A₀.indicator (fun γ ↦ ((γ (min s (τ γ))).2 i) ^ m *
        ∫ r in (min s (τ γ) : ℝ)..(min t (τ γ) : ℝ),
          multivariateDiffusionGenerator (b (γ r.toNNReal).1) (A (γ r.toNNReal).1)
            (fun z ↦ (z i) ^ k) (γ r.toNNReal).2) γ ∂μ := by
  intro F τ A₀
  have hF : IsClosed F := isClosed_le continuous_const continuous_snd.norm
  have hτ_st : IsStoppingTime (pathFiltration (ℝ × (Fin d → ℝ))) (fun ω ↦ (τ ω : WithTop ℝ≥0)) :=
    isStoppingTime_clamped_firstHittingTime hF (N : ℝ≥0)
  have hτ_le_N (γ : C(ℝ≥0, ℝ × (Fin d → ℝ))) : τ γ ≤ (N : ℝ≥0) :=
    clampedStopTime_le (N : ℝ≥0) _ γ
  let f : (Fin d → ℝ) → ℝ := fun y ↦ (y i) ^ k * smoothCutoffFin d R hR y
  have hf_dom : f ∈ CompactSupportC2Domain (Fin d → ℝ) :=
    mul_smoothCutoffFin_mem_domain hR ((contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i).pow k)
  let g : ℝ × (Fin d → ℝ) → ℝ := fun p ↦ multivariateDiffusionGenerator (b p.1) (A p.1) f p.2
  obtain ⟨hg_cont, Mg, hMg⟩ :=
    contDiff_and_bounded_multivariateDiffusionGenerator hb_cont hA_cont hCb hCA hb_bdd hA_bdd hf_dom
  have hf_cont : Continuous f := (mem_compactSupportC2Domain_iff.mp hf_dom).1.continuous
  obtain ⟨Mf, hMf⟩ : ∃ Mf : ℝ, ∀ y, |f y| ≤ Mf := by
    obtain ⟨C, hC⟩ :=
      (mem_compactSupportC2Domain_iff.mp hf_dom).2.exists_bound_of_continuous hf_cont
    exact ⟨C, fun y ↦ (Real.norm_eq_abs _).symm.trans_le (hC y)⟩
  let M : ℝ≥0 → C(ℝ≥0, ℝ × (Fin d → ℝ)) → ℝ := fun u γ ↦
    f (γ u).2 - f (γ 0).2 - ∫ r in (0 : ℝ)..(u : ℝ), g (γ r.toNNReal)
  have hM_mart : Martingale M (pathFiltration (ℝ × (Fin d → ℝ))) μ := hmart f hf_dom
  have hM_cont (γ : C(ℝ≥0, ℝ × (Fin d → ℝ))) : Continuous (fun u ↦ M u γ) := by
    have h1 : Continuous (fun u : ℝ≥0 ↦ f (γ u).2 - f (γ 0).2) :=
      (hf_cont.comp (continuous_snd.comp γ.continuous)).sub continuous_const
    have h2 : Continuous (fun u : ℝ≥0 ↦ ∫ r in (0 : ℝ)..(u : ℝ), g (γ r.toNNReal)) :=
      (intervalIntegral.continuous_primitive (fun a b ↦
        (hg_cont.comp (γ.continuous.comp continuous_real_toNNReal)).intervalIntegrable a b) 0).comp
        NNReal.continuous_coe
    exact h1.sub h2
  let CM : ℝ≥0 := (2 * max 0 Mf + ((N : ℝ) + 1) * max 0 Mg).toNNReal
  have hM_bdd : ∀ u ≤ (N : ℝ≥0) + 1, ∀ γ, |M u γ| ≤ (CM : ℝ) := fun u hu γ ↦ by
    have h1 : |f (γ u).2 - f (γ 0).2| ≤ 2 * max 0 Mf := by
      have ha : |f (γ u).2| ≤ max 0 Mf := (hMf _).trans (le_max_right _ _)
      have hb' : |f (γ 0).2| ≤ max 0 Mf := (hMf _).trans (le_max_right _ _)
      exact (abs_sub _ _).trans (by linarith)
    have h2 : |∫ r in (0 : ℝ)..(u : ℝ), g (γ r.toNNReal)| ≤ ((N : ℝ) + 1) * max 0 Mg := by
      have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (u : ℝ))
        (f := fun r ↦ g (γ r.toNNReal)) (C := max 0 Mg) fun r _ ↦
          (Real.norm_eq_abs _).trans_le ((hMg _).trans (le_max_right _ _))
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg u.coe_nonneg] at hi
      have huR : (u : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hu
      exact hi.trans (by nlinarith [le_max_left (0 : ℝ) Mg])
    exact ((abs_sub _ _).trans (add_le_add h1 h2)).trans (Real.le_coe_toNNReal _)
  have hA₀_meas : MeasurableSet[pathFiltration (ℝ × (Fin d → ℝ)) s] A₀ :=
    (pathFiltration _).mono zero_le _
      ((isOpen_lt continuous_snd.norm continuous_const).measurableSet.preimage
        (measurable_eval_pathFiltration 0))
  let H : C(ℝ≥0, ℝ × (Fin d → ℝ)) → ℝ :=
    A₀.indicator (fun γ ↦ ((γ (min s (τ γ))).2 i) ^ m)
  have hH_meas : StronglyMeasurable[pathFiltration (ℝ × (Fin d → ℝ)) s] H := by
    have hm_eval : Measurable[pathFiltration (ℝ × (Fin d → ℝ)) s]
        (fun γ : C(ℝ≥0, ℝ × (Fin d → ℝ)) ↦ ((γ (min s (τ γ))).2 i) ^ m) :=
      ((continuous_apply i).comp continuous_snd).measurable.pow_const m |>.comp
        (measurable_eval_min_stoppingTime_pathFiltration hτ_st s)
    exact hm_eval.stronglyMeasurable.indicator hA₀_meas
  let CH : ℝ≥0 := (R ^ m).toNNReal
  have hH_bdd : ∀ γ, |H γ| ≤ (CH : ℝ) := fun γ ↦ by
    by_cases hγ : γ ∈ A₀
    · simp only [H, Set.indicator_of_mem hγ, abs_pow]
      have hnorm : ‖(γ (min s (τ γ))).2‖ ≤ R :=
        norm_eval_le_of_le_clamped_firstHittingTime hγ (min_le_right s (τ γ))
      have hi : |(γ (min s (τ γ))).2 i| ≤ R :=
        ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm _ i)).trans hnorm
      exact (pow_le_pow_left₀ (abs_nonneg _) hi m).trans (Real.le_coe_toNNReal _)
    · simp only [H, Set.indicator_of_notMem hγ, abs_zero]
      exact CH.coe_nonneg
  have hstop0 := integral_mul_stopped_sub_eq_zero hM_mart hM_cont hM_bdd
    hst htN hH_meas hH_bdd hτ_st hτ_le_N
  have hdiff_eq (γ : C(ℝ≥0, ℝ × (Fin d → ℝ))) :
      H γ * (M (min t (τ γ)) γ - M (min s (τ γ)) γ) =
        A₀.indicator (fun γ ↦ ((γ (min s (τ γ))).2 i) ^ m *
          (((γ (min t (τ γ))).2 i) ^ k - ((γ (min s (τ γ))).2 i) ^ k)) γ -
        A₀.indicator (fun γ ↦ ((γ (min s (τ γ))).2 i) ^ m *
          ∫ r in (min s (τ γ) : ℝ)..(min t (τ γ) : ℝ),
            multivariateDiffusionGenerator (b (γ r.toNNReal).1) (A (γ r.toNNReal).1)
              (fun z ↦ (z i) ^ k) (γ r.toNNReal).2) γ := by
    by_cases hγ : γ ∈ A₀
    · simp only [H, Set.indicator_of_mem hγ]
      have hnorm_t : ‖(γ (min t (τ γ))).2‖ ≤ R :=
        norm_eval_le_of_le_clamped_firstHittingTime hγ (min_le_right t (τ γ))
      have hnorm_s : ‖(γ (min s (τ γ))).2‖ ≤ R :=
        norm_eval_le_of_le_clamped_firstHittingTime hγ (min_le_right s (τ γ))
      have hft : f (γ (min t (τ γ))).2 = ((γ (min t (τ γ))).2 i) ^ k := by
        simp [f, smoothCutoffFin_eq_one_of_norm_le hR (by linarith : ‖(γ (min t (τ γ))).2‖ ≤ R + 1)]
      have hfs : f (γ (min s (τ γ))).2 = ((γ (min s (τ γ))).2 i) ^ k := by
        simp [f, smoothCutoffFin_eq_one_of_norm_le hR (by linarith : ‖(γ (min s (τ γ))).2‖ ≤ R + 1)]
      have hint_sub : (∫ r in (0 : ℝ)..(min t (τ γ) : ℝ), g (γ r.toNNReal)) -
          (∫ r in (0 : ℝ)..(min s (τ γ) : ℝ), g (γ r.toNNReal)) =
            ∫ r in (min s (τ γ) : ℝ)..(min t (τ γ) : ℝ), g (γ r.toNNReal) := by
        have hcont_g : Continuous (fun r : ℝ ↦ g (γ r.toNNReal)) :=
          hg_cont.comp (γ.continuous.comp continuous_real_toNNReal)
        exact integral_sub_zero_eq (hcont_g.intervalIntegrable _ _) (hcont_g.intervalIntegrable _ _)
      have hint_eq : ∫ r in (min s (τ γ) : ℝ)..(min t (τ γ) : ℝ), g (γ r.toNNReal) =
          ∫ r in (min s (τ γ) : ℝ)..(min t (τ γ) : ℝ),
            multivariateDiffusionGenerator (b (γ r.toNNReal).1) (A (γ r.toNNReal).1)
              (fun z ↦ (z i) ^ k) (γ r.toNNReal).2 := by
        refine intervalIntegral.integral_congr fun r hr ↦ ?_
        have hle : (min s (τ γ) : ℝ) ≤ (min t (τ γ) : ℝ) := by
          exact_mod_cast min_le_min_right (τ γ) hst
        rw [Set.uIcc_of_le hle] at hr
        have hr_le : r.toNNReal ≤ τ γ :=
          (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans (min_le_right t (τ γ))
        have hnorm_r : ‖(γ r.toNNReal).2‖ ≤ R :=
          norm_eval_le_of_le_clamped_firstHittingTime hγ hr_le
        exact multivariateDiffusionGenerator_mul_smoothCutoffFin_eq hR _ _ hnorm_r
      have hMdiff : M (min t (τ γ)) γ - M (min s (τ γ)) γ =
          (((γ (min t (τ γ))).2 i) ^ k - ((γ (min s (τ γ))).2 i) ^ k) -
            ∫ r in (min s (τ γ) : ℝ)..(min t (τ γ) : ℝ),
              multivariateDiffusionGenerator (b (γ r.toNNReal).1) (A (γ r.toNNReal).1)
                (fun z ↦ (z i) ^ k) (γ r.toNNReal).2 := by
        simp only [M, hft, hfs, NNReal.coe_min]
        linarith [hint_sub, hint_eq]
      rw [hMdiff]; ring
    · simp [H, Set.indicator_of_notMem hγ]
  have hLHS_int := integrable_stopped_coordPow_diff (μ := μ) N hR i k m s t
  have hRHS_int := integrable_stopped_coordPow_gen hb_cont hA_cont hCb hCA hb_bdd hA_bdd
    (μ := μ) N hR i k m hst htN
  dsimp only at hLHS_int hRHS_int
  have hsub0 : ∫ γ, (A₀.indicator (fun γ ↦ ((γ (min s (τ γ))).2 i) ^ m *
      (((γ (min t (τ γ))).2 i) ^ k - ((γ (min s (τ γ))).2 i) ^ k)) γ -
      A₀.indicator (fun γ ↦ ((γ (min s (τ γ))).2 i) ^ m *
        ∫ r in (min s (τ γ) : ℝ)..(min t (τ γ) : ℝ),
          multivariateDiffusionGenerator (b (γ r.toNNReal).1) (A (γ r.toNNReal).1)
            (fun z ↦ (z i) ^ k) (γ r.toNNReal).2) γ) ∂μ = 0 := by
    simp_rw [← hdiff_eq]
    exact hstop0
  rw [integral_sub hLHS_int hRHS_int] at hsub0
  exact sub_eq_zero.mp hsub0

private lemma stopped_fourth_moment_of_canonical_martingales {d : ℕ}
    {b : ℝ → (Fin d → ℝ) → Fin d → ℝ}
    {A : ℝ → (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    (hb_cont : ∀ i, Continuous (fun p : ℝ × (Fin d → ℝ) ↦ b p.1 p.2 i))
    (hA_cont : ∀ i j, Continuous (fun p : ℝ × (Fin d → ℝ) ↦ A p.1 p.2 i j))
    {Cb CA : ℝ} (hCb : 0 ≤ Cb) (hCA : 0 ≤ CA)
    (hb_bdd : ∀ u y i, |b u y i| ≤ Cb) (hA_bdd : ∀ u y i j, |A u y i j| ≤ CA)
    {μ : Measure C(ℝ≥0, ℝ × (Fin d → ℝ))} [IsProbabilityMeasure μ]
    (hmart : ∀ f ∈ CompactSupportC2Domain (Fin d → ℝ),
      Martingale (fun t (γ : C(ℝ≥0, ℝ × (Fin d → ℝ))) ↦ f (γ t).2 - f (γ 0).2 -
        ∫ r in (0 : ℝ)..(t : ℝ),
          multivariateDiffusionGenerator (b (γ r.toNNReal).1) (A (γ r.toNNReal).1)
            f (γ r.toNNReal).2)
        (pathFiltration (ℝ × (Fin d → ℝ))) μ)
    (N : ℕ) {R : ℝ} (hR : 0 < R) {s t : ℝ≥0} (hst : s ≤ t) (htN : t ≤ (N : ℝ≥0)) :
    let F : Set (ℝ × (Fin d → ℝ)) := {p | R ≤ ‖p.2‖}
    let τ : C(ℝ≥0, ℝ × (Fin d → ℝ)) → ℝ≥0 := clampedStopTime (N : ℝ≥0) (firstHittingTime F)
    let A₀ : Set C(ℝ≥0, ℝ × (Fin d → ℝ)) := {γ | ‖(γ 0).2‖ < R}
    let Z : ℝ≥0 → C(ℝ≥0, ℝ × (Fin d → ℝ)) → Fin d → ℝ :=
      fun u γ ↦ if γ ∈ A₀ then (γ (min u (τ γ))).2 else 0
    Integrable (fun γ ↦ dist (Z t γ) (Z s γ) ^ 4) μ ∧
      ∫ γ, dist (Z t γ) (Z s γ) ^ 4 ∂μ ≤
        (d : ℝ) * (8 * Cb * R + 6 * CA) * (4 * Cb * R + CA) * ((t : ℝ) - (s : ℝ)) ^ 2 := by
  intro F τ A₀ Z
  obtain ⟨_, hτ_meas, hA₀_meas⟩ := exitStop_meas_setup (d := d) N R
  have hZ_meas (u : ℝ≥0) : Measurable (Z u) := by
    have hev : Measurable (fun γ : C(ℝ≥0, ℝ × (Fin d → ℝ)) ↦ (γ (min u (τ γ))).2) :=
      continuous_snd.measurable.comp
        (continuous_eval.measurable.comp (measurable_id.prodMk (measurable_const.min hτ_meas)))
    exact Measurable.ite hA₀_meas hev measurable_const
  have hZ_bdd (u : ℝ≥0) (γ : C(ℝ≥0, ℝ × (Fin d → ℝ))) : ‖Z u γ‖ ≤ R := by
    by_cases hγ : γ ∈ A₀
    · simp only [Z, hγ, ↓reduceIte]
      exact norm_eval_le_of_le_clamped_firstHittingTime hγ (min_le_right u (τ γ))
    · simp [Z, hγ, hR.le]
  have hZ_coord_bdd (u : ℝ≥0) (γ : C(ℝ≥0, ℝ × (Fin d → ℝ))) (i : Fin d) : |Z u γ i| ≤ R :=
    ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm (Z u γ) i)).trans (hZ_bdd u γ)
  have hdist_int : Integrable (fun γ ↦ dist (Z t γ) (Z s γ) ^ 4) μ := by
    refine Integrable.of_bound (((hZ_meas t).dist (hZ_meas s)).pow_const 4).aestronglyMeasurable
      ((2 * R) ^ 4) (ae_of_all _ fun γ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hd : dist (Z t γ) (Z s γ) ≤ 2 * R := by
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith [hZ_bdd t γ, hZ_bdd s γ])
    exact pow_le_pow_left₀ dist_nonneg hd 4
  have hcoord2 (i : Fin d) {u : ℝ≥0} (hsu : s ≤ u) (huN : u ≤ (N : ℝ≥0)) :
      ∫ γ, (Z u γ i - Z s γ i) ^ 2 ∂μ ≤ (4 * Cb * R + CA) * ((u : ℝ) - (s : ℝ)) := by
    have h1 := integral_stopped_coordPow_mul hb_cont hA_cont hCb hCA hb_bdd hA_bdd hmart
      N hR i 1 1 hsu huN
    have h2 := integral_stopped_coordPow_mul hb_cont hA_cont hCb hCA hb_bdd hA_bdd hmart
      N hR i 2 0 hsu huN
    dsimp only at h1 h2
    have hA_int (k m : ℕ) := integrable_stopped_coordPow_diff (μ := μ) N hR i k m s u
    have hR_int (k m : ℕ) := integrable_stopped_coordPow_gen hb_cont hA_cont hCb hCA hb_bdd hA_bdd
      (μ := μ) N hR i k m hsu huN
    dsimp only at hA_int hR_int
    have hcomb_eq (γ : C(ℝ≥0, ℝ × (Fin d → ℝ))) : (Z u γ i - Z s γ i) ^ 2 =
        A₀.indicator (fun γ ↦ ((γ (min s (τ γ))).2 i) ^ 0 *
          (((γ (min u (τ γ))).2 i) ^ 2 - ((γ (min s (τ γ))).2 i) ^ 2)) γ -
        2 * A₀.indicator (fun γ ↦ ((γ (min s (τ γ))).2 i) ^ 1 *
          (((γ (min u (τ γ))).2 i) ^ 1 - ((γ (min s (τ γ))).2 i) ^ 1)) γ := by
      by_cases hγ : γ ∈ A₀ <;> simp [Z, hγ]; ring
    have hR2_eq (γ : C(ℝ≥0, ℝ × (Fin d → ℝ))) :
        A₀.indicator (fun γ ↦ ((γ (min s (τ γ))).2 i) ^ 0 *
          ∫ r in (min s (τ γ) : ℝ)..(min u (τ γ) : ℝ),
            multivariateDiffusionGenerator (b (γ r.toNNReal).1) (A (γ r.toNNReal).1)
              (fun z ↦ (z i) ^ 2) (γ r.toNNReal).2) γ -
        2 * A₀.indicator (fun γ ↦ ((γ (min s (τ γ))).2 i) ^ 1 *
          ∫ r in (min s (τ γ) : ℝ)..(min u (τ γ) : ℝ),
            multivariateDiffusionGenerator (b (γ r.toNNReal).1) (A (γ r.toNNReal).1)
              (fun z ↦ (z i) ^ 1) (γ r.toNNReal).2) γ =
        A₀.indicator (fun γ ↦
          ∫ r in (min s (τ γ) : ℝ)..(min u (τ γ) : ℝ),
            (2 * b (γ r.toNNReal).1 (γ r.toNNReal).2 i *
              ((γ r.toNNReal).2 i - (γ (min s (τ γ))).2 i) +
              A (γ r.toNNReal).1 (γ r.toNNReal).2 i i)) γ := by
      by_cases hγ : γ ∈ A₀
      · simp only [Set.indicator_of_mem hγ, pow_zero, one_mul, pow_one]
        have hcb : Continuous (fun r : ℝ ↦ b (γ r.toNNReal).1 (γ r.toNNReal).2 i) :=
          (hb_cont i).comp (γ.continuous.comp continuous_real_toNNReal)
        have hcA : Continuous (fun r : ℝ ↦ A (γ r.toNNReal).1 (γ r.toNNReal).2 i i) :=
          (hA_cont i i).comp (γ.continuous.comp continuous_real_toNNReal)
        have hcy : Continuous (fun r : ℝ ↦ (γ r.toNNReal).2 i) :=
          ((continuous_apply i).comp continuous_snd).comp
            (γ.continuous.comp continuous_real_toNNReal)
        have hi1 : IntervalIntegrable (fun r : ℝ ↦
            multivariateDiffusionGenerator (b (γ r.toNNReal).1) (A (γ r.toNNReal).1)
              (fun z ↦ z i) (γ r.toNNReal).2) volume (min s (τ γ) : ℝ) (min u (τ γ) : ℝ) := by
          simp_rw [(multivariateDiffusionGenerator_coordPow _ _ i _).1]
          exact hcb.intervalIntegrable _ _
        have hi2 : IntervalIntegrable (fun r : ℝ ↦
            multivariateDiffusionGenerator (b (γ r.toNNReal).1) (A (γ r.toNNReal).1)
              (fun z ↦ (z i) ^ 2) (γ r.toNNReal).2) volume (min s (τ γ) : ℝ) (min u (τ γ) : ℝ) := by
          simp_rw [(multivariateDiffusionGenerator_coordPow _ _ i _).2.1]
          exact (((continuous_const.mul hcb).mul hcy).add hcA).intervalIntegrable _ _
        have hcomb_int :
            (∫ r in (min s (τ γ) : ℝ)..(min u (τ γ) : ℝ),
              multivariateDiffusionGenerator (b (γ r.toNNReal).1) (A (γ r.toNNReal).1)
                (fun z ↦ (z i) ^ 2) (γ r.toNNReal).2) -
            (2 * (γ (min s (τ γ))).2 i) *
              (∫ r in (min s (τ γ) : ℝ)..(min u (τ γ) : ℝ),
                multivariateDiffusionGenerator (b (γ r.toNNReal).1) (A (γ r.toNNReal).1)
                  (fun z ↦ z i) (γ r.toNNReal).2) =
            ∫ r in (min s (τ γ) : ℝ)..(min u (τ γ) : ℝ),
              (multivariateDiffusionGenerator (b (γ r.toNNReal).1) (A (γ r.toNNReal).1)
                (fun z ↦ (z i) ^ 2) (γ r.toNNReal).2 -
              (2 * (γ (min s (τ γ))).2 i) *
                multivariateDiffusionGenerator (b (γ r.toNNReal).1) (A (γ r.toNNReal).1)
                  (fun z ↦ z i) (γ r.toNNReal).2) := by
          rw [intervalIntegral.integral_sub hi2 (hi1.const_mul _),
            intervalIntegral.integral_const_mul]
        rw [← mul_assoc, hcomb_int]
        refine intervalIntegral.integral_congr fun r _ ↦ ?_
        have hp := multivariateDiffusionGenerator_coordPow
          (b (γ r.toNNReal).1) (A (γ r.toNNReal).1) i (γ r.toNNReal).2
        rw [hp.1, hp.2.1]; ring
      · simp [Set.indicator_of_notMem hγ]
    have heq_int : ∫ γ, (Z u γ i - Z s γ i) ^ 2 ∂μ =
        ∫ γ, A₀.indicator (fun γ ↦
          ∫ r in (min s (τ γ) : ℝ)..(min u (τ γ) : ℝ),
            (2 * b (γ r.toNNReal).1 (γ r.toNNReal).2 i *
              ((γ r.toNNReal).2 i - (γ (min s (τ γ))).2 i) +
              A (γ r.toNNReal).1 (γ r.toNNReal).2 i i)) γ ∂μ := by
      simp_rw [hcomb_eq]
      rw [integral_sub (hA_int 2 0) ((hA_int 1 1).const_mul 2), integral_const_mul, h2, h1,
        ← integral_const_mul, ← integral_sub (hR_int 2 0) ((hR_int 1 1).const_mul 2)]
      exact integral_congr_ae (ae_of_all _ hR2_eq)
    have hRHS2_int : Integrable (A₀.indicator (fun γ ↦
        ∫ r in (min s (τ γ) : ℝ)..(min u (τ γ) : ℝ),
          (2 * b (γ r.toNNReal).1 (γ r.toNNReal).2 i *
            ((γ r.toNNReal).2 i - (γ (min s (τ γ))).2 i) +
            A (γ r.toNNReal).1 (γ r.toNNReal).2 i i))) μ := by
      have heq := funext fun γ ↦ (hR2_eq γ).symm
      rw [heq]; exact (hR_int 2 0).sub ((hR_int 1 1).const_mul 2)
    have hpt (γ : C(ℝ≥0, ℝ × (Fin d → ℝ))) :
        A₀.indicator (fun γ ↦
          ∫ r in (min s (τ γ) : ℝ)..(min u (τ γ) : ℝ),
            (2 * b (γ r.toNNReal).1 (γ r.toNNReal).2 i *
              ((γ r.toNNReal).2 i - (γ (min s (τ γ))).2 i) +
              A (γ r.toNNReal).1 (γ r.toNNReal).2 i i)) γ ≤
          (4 * Cb * R + CA) * ((u : ℝ) - (s : ℝ)) := by
      by_cases hγ : γ ∈ A₀
      · rw [Set.indicator_of_mem hγ]
        have hle : (min s (τ γ) : ℝ) ≤ (min u (τ γ) : ℝ) := by
          exact_mod_cast min_le_min_right (τ γ) hsu
        have hi := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := (min s (τ γ) : ℝ)) (b := (min u (τ γ) : ℝ))
          (C := 4 * Cb * R + CA) fun r hr ↦ by
            rw [Set.uIoc_of_le hle] at hr
            have hr_le : r.toNNReal ≤ τ γ :=
              (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans (min_le_right u (τ γ))
            have hnr : |(γ r.toNNReal).2 i| ≤ R :=
              ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm _ i)).trans
                (norm_eval_le_of_le_clamped_firstHittingTime hγ hr_le)
            have hns : |(γ (min s (τ γ))).2 i| ≤ R := by simpa [Z, hγ] using hZ_coord_bdd s γ i
            have hdiff : |(γ r.toNNReal).2 i - (γ (min s (τ γ))).2 i| ≤ 2 * R :=
              (abs_sub _ _).trans (by linarith)
            rw [Real.norm_eq_abs]
            have h1' : |2 * b (γ r.toNNReal).1 (γ r.toNNReal).2 i *
                ((γ r.toNNReal).2 i - (γ (min s (τ γ))).2 i)| ≤ 4 * Cb * R := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
              have hb' := hb_bdd (γ r.toNNReal).1 (γ r.toNNReal).2 i
              nlinarith [abs_nonneg (b (γ r.toNNReal).1 (γ r.toNNReal).2 i),
                abs_nonneg ((γ r.toNNReal).2 i - (γ (min s (τ γ))).2 i)]
            exact (abs_add_le _ _).trans
              (add_le_add h1' (hA_bdd (γ r.toNNReal).1 (γ r.toNNReal).2 i i))
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle)] at hi
        have hlen : (min u (τ γ) : ℝ) - (min s (τ γ) : ℝ) ≤ (u : ℝ) - (s : ℝ) := by
          rcases le_total (τ γ) s with hτs | hsτ
          · have hτsR : (τ γ : ℝ) ≤ (s : ℝ) := by exact_mod_cast hτs
            have hτuR : (τ γ : ℝ) ≤ (u : ℝ) := by exact_mod_cast hτs.trans hsu
            rw [min_eq_right hτuR, min_eq_right hτsR, sub_self]
            exact sub_nonneg.mpr (by exact_mod_cast hsu)
          · have hsτR : (s : ℝ) ≤ (τ γ : ℝ) := by exact_mod_cast hsτ
            rw [min_eq_left hsτR]
            have hmu : (min u (τ γ) : ℝ) ≤ (u : ℝ) := by exact_mod_cast min_le_left u (τ γ)
            linarith
        exact (le_abs_self _).trans (hi.trans (mul_le_mul_of_nonneg_left hlen (by positivity)))
      · rw [Set.indicator_of_notMem hγ]
        exact mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast hsu))
    rw [heq_int]
    exact (integral_mono hRHS2_int (integrable_const _) hpt).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
  have hcoord4 (i : Fin d) :
      ∫ γ, (Z t γ i - Z s γ i) ^ 4 ∂μ ≤
        (8 * Cb * R + 6 * CA) * (4 * Cb * R + CA) * ((t : ℝ) - (s : ℝ)) ^ 2 := by
    have h1 := integral_stopped_coordPow_mul hb_cont hA_cont hCb hCA hb_bdd hA_bdd hmart
      N hR i 1 3 hst htN
    have h2 := integral_stopped_coordPow_mul hb_cont hA_cont hCb hCA hb_bdd hA_bdd hmart
      N hR i 2 2 hst htN
    have h3 := integral_stopped_coordPow_mul hb_cont hA_cont hCb hCA hb_bdd hA_bdd hmart
      N hR i 3 1 hst htN
    have h4 := integral_stopped_coordPow_mul hb_cont hA_cont hCb hCA hb_bdd hA_bdd hmart
      N hR i 4 0 hst htN
    dsimp only at h1 h2 h3 h4
    have hA_int (k m : ℕ) := integrable_stopped_coordPow_diff (μ := μ) N hR i k m s t
    have hR_int (k m : ℕ) := integrable_stopped_coordPow_gen hb_cont hA_cont hCb hCA hb_bdd hA_bdd
      (μ := μ) N hR i k m hst htN
    dsimp only at hA_int hR_int
    have hcomb4 (γ : C(ℝ≥0, ℝ × (Fin d → ℝ))) : (Z t γ i - Z s γ i) ^ 4 =
        A₀.indicator (fun γ ↦ ((γ (min s (τ γ))).2 i) ^ 0 *
          (((γ (min t (τ γ))).2 i) ^ 4 - ((γ (min s (τ γ))).2 i) ^ 4)) γ -
        4 * A₀.indicator (fun γ ↦ ((γ (min s (τ γ))).2 i) ^ 1 *
          (((γ (min t (τ γ))).2 i) ^ 3 - ((γ (min s (τ γ))).2 i) ^ 3)) γ +
        6 * A₀.indicator (fun γ ↦ ((γ (min s (τ γ))).2 i) ^ 2 *
          (((γ (min t (τ γ))).2 i) ^ 2 - ((γ (min s (τ γ))).2 i) ^ 2)) γ -
        4 * A₀.indicator (fun γ ↦ ((γ (min s (τ γ))).2 i) ^ 3 *
          (((γ (min t (τ γ))).2 i) ^ 1 - ((γ (min s (τ γ))).2 i) ^ 1)) γ := by
      by_cases hγ : γ ∈ A₀ <;> simp [Z, hγ]; ring
    have hR4_eq (γ : C(ℝ≥0, ℝ × (Fin d → ℝ))) :
        A₀.indicator (fun γ ↦ ((γ (min s (τ γ))).2 i) ^ 0 *
          ∫ r in (min s (τ γ) : ℝ)..(min t (τ γ) : ℝ),
            multivariateDiffusionGenerator (b (γ r.toNNReal).1) (A (γ r.toNNReal).1)
              (fun z ↦ (z i) ^ 4) (γ r.toNNReal).2) γ -
        4 * A₀.indicator (fun γ ↦ ((γ (min s (τ γ))).2 i) ^ 1 *
          ∫ r in (min s (τ γ) : ℝ)..(min t (τ γ) : ℝ),
            multivariateDiffusionGenerator (b (γ r.toNNReal).1) (A (γ r.toNNReal).1)
              (fun z ↦ (z i) ^ 3) (γ r.toNNReal).2) γ +
        6 * A₀.indicator (fun γ ↦ ((γ (min s (τ γ))).2 i) ^ 2 *
          ∫ r in (min s (τ γ) : ℝ)..(min t (τ γ) : ℝ),
            multivariateDiffusionGenerator (b (γ r.toNNReal).1) (A (γ r.toNNReal).1)
              (fun z ↦ (z i) ^ 2) (γ r.toNNReal).2) γ -
        4 * A₀.indicator (fun γ ↦ ((γ (min s (τ γ))).2 i) ^ 3 *
          ∫ r in (min s (τ γ) : ℝ)..(min t (τ γ) : ℝ),
            multivariateDiffusionGenerator (b (γ r.toNNReal).1) (A (γ r.toNNReal).1)
              (fun z ↦ (z i) ^ 1) (γ r.toNNReal).2) γ =
        A₀.indicator (fun γ ↦
          ∫ r in (min s (τ γ) : ℝ)..(min t (τ γ) : ℝ),
            (4 * b (γ r.toNNReal).1 (γ r.toNNReal).2 i *
              ((γ r.toNNReal).2 i - (γ (min s (τ γ))).2 i) ^ 3 +
              6 * A (γ r.toNNReal).1 (γ r.toNNReal).2 i i *
                ((γ r.toNNReal).2 i - (γ (min s (τ γ))).2 i) ^ 2)) γ := by
      by_cases hγ : γ ∈ A₀
      · simp only [Set.indicator_of_mem hγ, pow_zero, one_mul, pow_one]
        have hcb : Continuous (fun r : ℝ ↦ b (γ r.toNNReal).1 (γ r.toNNReal).2 i) :=
          (hb_cont i).comp (γ.continuous.comp continuous_real_toNNReal)
        have hcA : Continuous (fun r : ℝ ↦ A (γ r.toNNReal).1 (γ r.toNNReal).2 i i) :=
          (hA_cont i i).comp (γ.continuous.comp continuous_real_toNNReal)
        have hcy : Continuous (fun r : ℝ ↦ (γ r.toNNReal).2 i) :=
          ((continuous_apply i).comp continuous_snd).comp
            (γ.continuous.comp continuous_real_toNNReal)
        let Lf1 (r : ℝ) : ℝ :=
          multivariateDiffusionGenerator (b (γ r.toNNReal).1) (A (γ r.toNNReal).1)
            (fun z ↦ z i) (γ r.toNNReal).2
        let Lf2 (r : ℝ) : ℝ :=
          multivariateDiffusionGenerator (b (γ r.toNNReal).1) (A (γ r.toNNReal).1)
            (fun z ↦ (z i) ^ 2) (γ r.toNNReal).2
        let Lf3 (r : ℝ) : ℝ :=
          multivariateDiffusionGenerator (b (γ r.toNNReal).1) (A (γ r.toNNReal).1)
            (fun z ↦ (z i) ^ 3) (γ r.toNNReal).2
        let Lf4 (r : ℝ) : ℝ :=
          multivariateDiffusionGenerator (b (γ r.toNNReal).1) (A (γ r.toNNReal).1)
            (fun z ↦ (z i) ^ 4) (γ r.toNNReal).2
        have hi1 : IntervalIntegrable Lf1 volume (min s (τ γ) : ℝ) (min t (τ γ) : ℝ) := by
          simp_rw [Lf1, (multivariateDiffusionGenerator_coordPow _ _ i _).1]
          exact hcb.intervalIntegrable _ _
        have hi2 : IntervalIntegrable Lf2 volume (min s (τ γ) : ℝ) (min t (τ γ) : ℝ) := by
          simp_rw [Lf2, (multivariateDiffusionGenerator_coordPow _ _ i _).2.1]
          exact (((continuous_const.mul hcb).mul hcy).add hcA).intervalIntegrable _ _
        have hi3 : IntervalIntegrable Lf3 volume (min s (τ γ) : ℝ) (min t (τ γ) : ℝ) := by
          simp_rw [Lf3, (multivariateDiffusionGenerator_coordPow _ _ i _).2.2.1]
          exact (((continuous_const.mul hcb).mul (hcy.pow 2)).add
            ((continuous_const.mul hcA).mul hcy)).intervalIntegrable _ _
        have hi4 : IntervalIntegrable Lf4 volume (min s (τ γ) : ℝ) (min t (τ γ) : ℝ) := by
          simp_rw [Lf4, (multivariateDiffusionGenerator_coordPow _ _ i _).2.2.2]
          exact (((continuous_const.mul hcb).mul (hcy.pow 3)).add
            ((continuous_const.mul hcA).mul (hcy.pow 2))).intervalIntegrable _ _
        let y0 : ℝ := (γ (min s (τ γ))).2 i
        have hcomb4_int :
            (∫ r in (min s (τ γ) : ℝ)..(min t (τ γ) : ℝ), Lf4 r) -
            (4 * y0) * (∫ r in (min s (τ γ) : ℝ)..(min t (τ γ) : ℝ), Lf3 r) +
            (6 * y0 ^ 2) * (∫ r in (min s (τ γ) : ℝ)..(min t (τ γ) : ℝ), Lf2 r) -
            (4 * y0 ^ 3) * (∫ r in (min s (τ γ) : ℝ)..(min t (τ γ) : ℝ), Lf1 r) =
            ∫ r in (min s (τ γ) : ℝ)..(min t (τ γ) : ℝ),
              (Lf4 r - (4 * y0) * Lf3 r + (6 * y0 ^ 2) * Lf2 r - (4 * y0 ^ 3) * Lf1 r) := by
          rw [intervalIntegral.integral_sub
              ((hi4.sub (hi3.const_mul _)).add (hi2.const_mul _)) (hi1.const_mul _),
            intervalIntegral.integral_add (hi4.sub (hi3.const_mul _)) (hi2.const_mul _),
            intervalIntegral.integral_sub hi4 (hi3.const_mul _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const_mul]
        simp_rw [← mul_assoc]
        refine hcomb4_int.trans (intervalIntegral.integral_congr fun r _ ↦ ?_)
        have hp := multivariateDiffusionGenerator_coordPow
          (b (γ r.toNNReal).1) (A (γ r.toNNReal).1) i (γ r.toNNReal).2
        dsimp only [Lf1, Lf2, Lf3, Lf4, y0]
        rw [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2]; ring
      · simp [Set.indicator_of_notMem hγ]
    have h4_eq : ∫ γ, (Z t γ i - Z s γ i) ^ 4 ∂μ =
        ∫ γ, A₀.indicator (fun γ ↦
          ∫ r in (min s (τ γ) : ℝ)..(min t (τ γ) : ℝ),
            (4 * b (γ r.toNNReal).1 (γ r.toNNReal).2 i *
              ((γ r.toNNReal).2 i - (γ (min s (τ γ))).2 i) ^ 3 +
              6 * A (γ r.toNNReal).1 (γ r.toNNReal).2 i i *
                ((γ r.toNNReal).2 i - (γ (min s (τ γ))).2 i) ^ 2)) γ ∂μ := by
      let aF (k m : ℕ) (γ : C(ℝ≥0, ℝ × (Fin d → ℝ))) : ℝ :=
        A₀.indicator (fun γ ↦ ((γ (min s (τ γ))).2 i) ^ m *
          (((γ (min t (τ γ))).2 i) ^ k - ((γ (min s (τ γ))).2 i) ^ k)) γ
      let rF (k m : ℕ) (γ : C(ℝ≥0, ℝ × (Fin d → ℝ))) : ℝ :=
        A₀.indicator (fun γ ↦ ((γ (min s (τ γ))).2 i) ^ m *
          ∫ r in (min s (τ γ) : ℝ)..(min t (τ γ) : ℝ),
            multivariateDiffusionGenerator (b (γ r.toNNReal).1) (A (γ r.toNNReal).1)
              (fun z ↦ (z i) ^ k) (γ r.toNNReal).2) γ
      have ha43 : Integrable (fun γ ↦ aF 4 0 γ - 4 * aF 3 1 γ) μ :=
        (hA_int 4 0).sub ((hA_int 3 1).const_mul 4)
      have ha432 : Integrable (fun γ ↦ aF 4 0 γ - 4 * aF 3 1 γ + 6 * aF 2 2 γ) μ :=
        ha43.add ((hA_int 2 2).const_mul 6)
      have hr43 : Integrable (fun γ ↦ rF 4 0 γ - 4 * rF 3 1 γ) μ :=
        (hR_int 4 0).sub ((hR_int 3 1).const_mul 4)
      have hr432 : Integrable (fun γ ↦ rF 4 0 γ - 4 * rF 3 1 γ + 6 * rF 2 2 γ) μ :=
        hr43.add ((hR_int 2 2).const_mul 6)
      have hLHS : ∫ γ, (Z t γ i - Z s γ i) ^ 4 ∂μ =
          (∫ γ, aF 4 0 γ ∂μ) - 4 * (∫ γ, aF 3 1 γ ∂μ) +
          6 * (∫ γ, aF 2 2 γ ∂μ) - 4 * (∫ γ, aF 1 3 γ ∂μ) := by
        have hcomb' : ∀ γ, (Z t γ i - Z s γ i) ^ 4 =
            aF 4 0 γ - 4 * aF 3 1 γ + 6 * aF 2 2 γ - 4 * aF 1 3 γ := hcomb4
        simp_rw [hcomb']
        rw [integral_sub ha432 ((hA_int 1 3).const_mul 4),
          integral_add ha43 ((hA_int 2 2).const_mul 6),
          integral_sub (hA_int 4 0) ((hA_int 3 1).const_mul 4),
          integral_const_mul, integral_const_mul, integral_const_mul]
      have hRHS : ∫ γ, A₀.indicator (fun γ ↦
            ∫ r in (min s (τ γ) : ℝ)..(min t (τ γ) : ℝ),
              (4 * b (γ r.toNNReal).1 (γ r.toNNReal).2 i *
                ((γ r.toNNReal).2 i - (γ (min s (τ γ))).2 i) ^ 3 +
                6 * A (γ r.toNNReal).1 (γ r.toNNReal).2 i i *
                  ((γ r.toNNReal).2 i - (γ (min s (τ γ))).2 i) ^ 2)) γ ∂μ =
          (∫ γ, rF 4 0 γ ∂μ) - 4 * (∫ γ, rF 3 1 γ ∂μ) +
          6 * (∫ γ, rF 2 2 γ ∂μ) - 4 * (∫ γ, rF 1 3 γ ∂μ) := by
        have hreq' : ∀ γ, A₀.indicator (fun γ ↦
            ∫ r in (min s (τ γ) : ℝ)..(min t (τ γ) : ℝ),
              (4 * b (γ r.toNNReal).1 (γ r.toNNReal).2 i *
                ((γ r.toNNReal).2 i - (γ (min s (τ γ))).2 i) ^ 3 +
                6 * A (γ r.toNNReal).1 (γ r.toNNReal).2 i i *
                  ((γ r.toNNReal).2 i - (γ (min s (τ γ))).2 i) ^ 2)) γ =
            rF 4 0 γ - 4 * rF 3 1 γ + 6 * rF 2 2 γ - 4 * rF 1 3 γ := fun γ ↦ (hR4_eq γ).symm
        simp_rw [hreq']
        rw [integral_sub hr432 ((hR_int 1 3).const_mul 4),
          integral_add hr43 ((hR_int 2 2).const_mul 6),
          integral_sub (hR_int 4 0) ((hR_int 3 1).const_mul 4),
          integral_const_mul, integral_const_mul, integral_const_mul]
      rw [hLHS, hRHS]
      dsimp only [aF, rF]
      rw [h4, h3, h2, h1]
    have hR4_int : Integrable (A₀.indicator (fun γ ↦
        ∫ r in (min s (τ γ) : ℝ)..(min t (τ γ) : ℝ),
          (4 * b (γ r.toNNReal).1 (γ r.toNNReal).2 i *
            ((γ r.toNNReal).2 i - (γ (min s (τ γ))).2 i) ^ 3 +
            6 * A (γ r.toNNReal).1 (γ r.toNNReal).2 i i *
              ((γ r.toNNReal).2 i - (γ (min s (τ γ))).2 i) ^ 2))) μ := by
      have heq := funext fun γ ↦ (hR4_eq γ).symm
      rw [heq]
      exact (((hR_int 4 0).sub ((hR_int 3 1).const_mul 4)).add
        ((hR_int 2 2).const_mul 6)).sub ((hR_int 1 3).const_mul 4)
    have hstR : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast hst
    have hpt4 (γ : C(ℝ≥0, ℝ × (Fin d → ℝ))) :
        A₀.indicator (fun γ ↦
          ∫ r in (min s (τ γ) : ℝ)..(min t (τ γ) : ℝ),
            (4 * b (γ r.toNNReal).1 (γ r.toNNReal).2 i *
              ((γ r.toNNReal).2 i - (γ (min s (τ γ))).2 i) ^ 3 +
              6 * A (γ r.toNNReal).1 (γ r.toNNReal).2 i i *
                ((γ r.toNNReal).2 i - (γ (min s (τ γ))).2 i) ^ 2)) γ ≤
          (8 * Cb * R + 6 * CA) * ∫ r in (s : ℝ)..(t : ℝ), (Z r.toNNReal γ i - Z s γ i) ^ 2 := by
      by_cases hγ : γ ∈ A₀
      · rw [Set.indicator_of_mem hγ]
        rcases le_total (τ γ) s with hτs | hsτ
        · have hτsR : (τ γ : ℝ) ≤ (s : ℝ) := by exact_mod_cast hτs
          have hτtR : (τ γ : ℝ) ≤ (t : ℝ) := by exact_mod_cast hτs.trans hst
          rw [min_eq_right hτtR, min_eq_right hτsR, intervalIntegral.integral_same]
          exact mul_nonneg (by positivity)
            (intervalIntegral.integral_nonneg hstR fun r _ ↦ sq_nonneg _)
        · have hmin_s : min s (τ γ) = s := min_eq_left hsτ
          have hle1 : (s : ℝ) ≤ (min t (τ γ) : ℝ) := by exact_mod_cast le_min hst hsτ
          have hle2 : (min t (τ γ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast min_le_left t (τ γ)
          have hZ_cont_r : Continuous (fun r : ℝ ↦ (Z r.toNNReal γ i - Z s γ i) ^ 2) := by
            have heq : (fun r : ℝ ↦ (Z r.toNNReal γ i - Z s γ i) ^ 2) =
                fun r : ℝ ↦ ((γ (min r.toNNReal (τ γ))).2 i - (γ s).2 i) ^ 2 := by
              ext r; simp [Z, hγ, hmin_s]
            rw [heq]
            exact ((((continuous_apply i).comp continuous_snd).comp
              (γ.continuous.comp (continuous_real_toNNReal.min continuous_const))).sub
              continuous_const).pow 2
          have hcb : Continuous (fun r : ℝ ↦ b (γ r.toNNReal).1 (γ r.toNNReal).2 i) :=
            (hb_cont i).comp (γ.continuous.comp continuous_real_toNNReal)
          have hcA : Continuous (fun r : ℝ ↦ A (γ r.toNNReal).1 (γ r.toNNReal).2 i i) :=
            (hA_cont i i).comp (γ.continuous.comp continuous_real_toNNReal)
          have hcy : Continuous (fun r : ℝ ↦ (γ r.toNNReal).2 i) :=
            ((continuous_apply i).comp continuous_snd).comp
              (γ.continuous.comp continuous_real_toNNReal)
          have hmono1 : ∫ r in (s : ℝ)..(min t (τ γ) : ℝ),
              (4 * b (γ r.toNNReal).1 (γ r.toNNReal).2 i *
                ((γ r.toNNReal).2 i - (γ s).2 i) ^ 3 +
                6 * A (γ r.toNNReal).1 (γ r.toNNReal).2 i i *
                  ((γ r.toNNReal).2 i - (γ s).2 i) ^ 2) ≤
              ∫ r in (s : ℝ)..(min t (τ γ) : ℝ),
                (8 * Cb * R + 6 * CA) * (Z r.toNNReal γ i - Z s γ i) ^ 2 := by
            refine intervalIntegral.integral_mono_on hle1
              ((((continuous_const.mul hcb).mul ((hcy.sub continuous_const).pow 3)).add
                ((continuous_const.mul hcA).mul
                  ((hcy.sub continuous_const).pow 2))).intervalIntegrable _ _)
              ((continuous_const.mul hZ_cont_r).intervalIntegrable _ _) fun r hr ↦ ?_
            have hr_le : r.toNNReal ≤ τ γ :=
              (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans (min_le_right t (τ γ))
            have hZr : Z r.toNNReal γ i = (γ r.toNNReal).2 i := by
              simp [Z, hγ, min_eq_left hr_le]
            have hZs : Z s γ i = (γ s).2 i := by simp [Z, hγ, hmin_s]
            rw [hZr, hZs]
            have hnr : |(γ r.toNNReal).2 i| ≤ R := by rw [← hZr]; exact hZ_coord_bdd _ γ i
            have hns : |(γ s).2 i| ≤ R := by rw [← hZs]; exact hZ_coord_bdd s γ i
            have hdiff : |(γ r.toNNReal).2 i - (γ s).2 i| ≤ 2 * R :=
              (abs_sub _ _).trans (by linarith)
            set δ : ℝ := (γ r.toNNReal).2 i - (γ s).2 i
            have h1' : 4 * b (γ r.toNNReal).1 (γ r.toNNReal).2 i * δ ^ 3 ≤
                8 * Cb * R * δ ^ 2 := by
              have habs : |4 * b (γ r.toNNReal).1 (γ r.toNNReal).2 i * δ ^ 3| ≤
                  8 * Cb * R * δ ^ 2 := by
                have hδ3 : |δ| ^ 3 = |δ| * δ ^ 2 := by rw [pow_succ', sq_abs]
                rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4), abs_pow, hδ3]
                have hb' := hb_bdd (γ r.toNNReal).1 (γ r.toNNReal).2 i
                have h4b : 4 * |b (γ r.toNNReal).1 (γ r.toNNReal).2 i| * |δ| ≤ 8 * Cb * R := by
                  nlinarith [abs_nonneg (b (γ r.toNNReal).1 (γ r.toNNReal).2 i), abs_nonneg δ]
                nlinarith [sq_nonneg δ]
              exact (le_abs_self _).trans habs
            have h2' : 6 * A (γ r.toNNReal).1 (γ r.toNNReal).2 i i * δ ^ 2 ≤
                6 * CA * δ ^ 2 := by
              have hA' := (le_abs_self _).trans (hA_bdd (γ r.toNNReal).1 (γ r.toNNReal).2 i i)
              nlinarith [sq_nonneg δ]
            linarith
          have hmono2 : ∫ r in (s : ℝ)..(min t (τ γ) : ℝ), (Z r.toNNReal γ i - Z s γ i) ^ 2 ≤
              ∫ r in (s : ℝ)..(t : ℝ), (Z r.toNNReal γ i - Z s γ i) ^ 2 := by
            rw [← intervalIntegral.integral_add_adjacent_intervals
              (hZ_cont_r.intervalIntegrable (s : ℝ) (min t (τ γ) : ℝ))
              (hZ_cont_r.intervalIntegrable (min t (τ γ) : ℝ) (t : ℝ))]
            linarith [intervalIntegral.integral_nonneg (μ := volume) hle2 fun r _ ↦
              sq_nonneg (Z r.toNNReal γ i - Z s γ i)]
          have hmin_sR : min (s : ℝ) (τ γ : ℝ) = (s : ℝ) := min_eq_left (by exact_mod_cast hsτ)
          rw [hmin_s, hmin_sR]
          rw [intervalIntegral.integral_const_mul] at hmono1
          exact hmono1.trans (mul_le_mul_of_nonneg_left hmono2 (by positivity))
      · rw [Set.indicator_of_notMem hγ]
        exact mul_nonneg (by positivity)
          (intervalIntegral.integral_nonneg (μ := volume) hstR fun r _ ↦ sq_nonneg _)
    let μI : Measure ℝ := volume.restrict (Set.Ioc (s : ℝ) (t : ℝ))
    have : IsFiniteMeasure μI := ⟨by simp [μI, Real.volume_Ioc]⟩
    have hjoint_meas : Measurable (fun p : C(ℝ≥0, ℝ × (Fin d → ℝ)) × ℝ ↦
        (Z p.2.toNNReal p.1 i - Z s p.1 i) ^ 2) := by
      have hA_prod : MeasurableSet (A₀ ×ˢ (Set.univ : Set ℝ)) := hA₀_meas.prod MeasurableSet.univ
      have hcoord_cont : Continuous (fun q : ℝ × (Fin d → ℝ) ↦ q.2 i) :=
        (continuous_apply i).comp continuous_snd
      have hev1 : Measurable (fun p : C(ℝ≥0, ℝ × (Fin d → ℝ)) × ℝ ↦
          (p.1 (min p.2.toNNReal (τ p.1))).2 i) :=
        hcoord_cont.measurable.comp
          (continuous_eval.measurable.comp (measurable_fst.prodMk
            ((continuous_real_toNNReal.measurable.comp measurable_snd).min
              (hτ_meas.comp measurable_fst))))
      have hev2 : Measurable (fun p : C(ℝ≥0, ℝ × (Fin d → ℝ)) × ℝ ↦
          (p.1 (min s (τ p.1))).2 i) :=
        hcoord_cont.measurable.comp
          (continuous_eval.measurable.comp (measurable_fst.prodMk
            (measurable_const.min (hτ_meas.comp measurable_fst))))
      have heq : (fun p : C(ℝ≥0, ℝ × (Fin d → ℝ)) × ℝ ↦
          (Z p.2.toNNReal p.1 i - Z s p.1 i) ^ 2) =
          (A₀ ×ˢ Set.univ).indicator
            (fun p ↦ ((p.1 (min p.2.toNNReal (τ p.1))).2 i - (p.1 (min s (τ p.1))).2 i) ^ 2) := by
        ext ⟨γ, r⟩; by_cases hγ : γ ∈ A₀ <;> simp [Z, hγ]
      rw [heq]
      exact ((hev1.sub hev2).pow_const 2).indicator hA_prod
    have hprod_int : Integrable (fun p : C(ℝ≥0, ℝ × (Fin d → ℝ)) × ℝ ↦
        (Z p.2.toNNReal p.1 i - Z s p.1 i) ^ 2) (μ.prod μI) := by
      refine Integrable.of_bound hjoint_meas.aestronglyMeasurable ((2 * R) ^ 2)
        (ae_of_all _ fun ⟨γ, r⟩ ↦ ?_)
      dsimp only
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hd : |Z r.toNNReal γ i - Z s γ i| ≤ 2 * R :=
        (abs_sub _ _).trans (by linarith [hZ_coord_bdd r.toNNReal γ i, hZ_coord_bdd s γ i])
      nlinarith [sq_abs (Z r.toNNReal γ i - Z s γ i), abs_nonneg (Z r.toNNReal γ i - Z s γ i)]
    have hfub : ∫ γ, (∫ r in (s : ℝ)..(t : ℝ), (Z r.toNNReal γ i - Z s γ i) ^ 2) ∂μ =
        ∫ r in (s : ℝ)..(t : ℝ), (∫ γ, (Z r.toNNReal γ i - Z s γ i) ^ 2 ∂μ) := by
      simp_rw [intervalIntegral.integral_of_le hstR]
      exact MeasureTheory.integral_integral_swap hprod_int
    have hRHS_fub_int : Integrable (fun γ ↦
        (8 * Cb * R + 6 * CA) * ∫ r in (s : ℝ)..(t : ℝ), (Z r.toNNReal γ i - Z s γ i) ^ 2) μ := by
      simp_rw [intervalIntegral.integral_of_le hstR]
      exact hprod_int.integral_prod_left.const_mul _
    have hint_le : ∫ r in (s : ℝ)..(t : ℝ), (∫ γ, (Z r.toNNReal γ i - Z s γ i) ^ 2 ∂μ) ≤
        (4 * Cb * R + CA) * ((t : ℝ) - (s : ℝ)) ^ 2 := by
      have hbound : ∫ r in (s : ℝ)..(t : ℝ), (∫ γ, (Z r.toNNReal γ i - Z s γ i) ^ 2 ∂μ) ≤
          ∫ _r in (s : ℝ)..(t : ℝ), (4 * Cb * R + CA) * ((t : ℝ) - (s : ℝ)) := by
        refine intervalIntegral.integral_mono_on hstR ?_ intervalIntegrable_const fun r hr ↦ ?_
        · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hstR).mpr
            hprod_int.integral_prod_right
        · have hsr : s ≤ r.toNNReal := by
            rw [← NNReal.coe_le_coe, Real.coe_toNNReal r (s.coe_nonneg.trans hr.1)]
            exact hr.1
          have hrN : r.toNNReal ≤ (N : ℝ≥0) :=
            (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans htN
          have hr_eq : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r (s.coe_nonneg.trans hr.1)
          have h2r := hcoord2 i hsr hrN
          rw [hr_eq] at h2r
          exact h2r.trans (mul_le_mul_of_nonneg_left (by linarith [hr.2]) (by positivity))
      rw [intervalIntegral.integral_const, smul_eq_mul] at hbound
      exact hbound.trans_eq (by ring)
    rw [h4_eq]
    calc ∫ γ, A₀.indicator (fun γ ↦
            ∫ r in (min s (τ γ) : ℝ)..(min t (τ γ) : ℝ),
              (4 * b (γ r.toNNReal).1 (γ r.toNNReal).2 i *
                ((γ r.toNNReal).2 i - (γ (min s (τ γ))).2 i) ^ 3 +
                6 * A (γ r.toNNReal).1 (γ r.toNNReal).2 i i *
                  ((γ r.toNNReal).2 i - (γ (min s (τ γ))).2 i) ^ 2)) γ ∂μ
        ≤ ∫ γ, (8 * Cb * R + 6 * CA) *
            (∫ r in (s : ℝ)..(t : ℝ), (Z r.toNNReal γ i - Z s γ i) ^ 2) ∂μ :=
          integral_mono hR4_int hRHS_fub_int hpt4
      _ = (8 * Cb * R + 6 * CA) *
            ∫ r in (s : ℝ)..(t : ℝ), (∫ γ, (Z r.toNNReal γ i - Z s γ i) ^ 2 ∂μ) := by
          rw [integral_const_mul, hfub]
      _ ≤ (8 * Cb * R + 6 * CA) * ((4 * Cb * R + CA) * ((t : ℝ) - (s : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = (8 * Cb * R + 6 * CA) * (4 * Cb * R + CA) * ((t : ℝ) - (s : ℝ)) ^ 2 := by ring
  refine ⟨hdist_int, ?_⟩
  have hsum_int (i : Fin d) : Integrable (fun γ ↦ (Z t γ i - Z s γ i) ^ 4) μ := by
    refine Integrable.of_bound
      ((((continuous_apply i).measurable.comp (hZ_meas t)).sub
        ((continuous_apply i).measurable.comp (hZ_meas s))).pow_const 4).aestronglyMeasurable
      ((2 * R) ^ 4) (ae_of_all _ fun γ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hd : |Z t γ i - Z s γ i| ≤ 2 * R :=
      (abs_sub _ _).trans (by linarith [hZ_coord_bdd t γ i, hZ_coord_bdd s γ i])
    have hpow := pow_le_pow_left₀ (abs_nonneg _) hd 4
    rwa [← abs_pow, abs_of_nonneg (by positivity)] at hpow
  have hpt_sum (γ : C(ℝ≥0, ℝ × (Fin d → ℝ))) :
      dist (Z t γ) (Z s γ) ^ 4 ≤ ∑ i : Fin d, (Z t γ i - Z s γ i) ^ 4 := by
    rcases eq_or_ne d 0 with rfl | hd
    · have h0 : Z t γ = Z s γ := Subsingleton.elim _ _
      simp [h0]
    · have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun j : Fin d ↦ ‖(Z t γ - Z s γ) j‖₊)
      have hnorm : dist (Z t γ) (Z s γ) = |Z t γ i - Z s γ i| := by
        rw [dist_eq_norm, Pi.norm_def, hi]; simp [Real.norm_eq_abs]
      have hpow : dist (Z t γ) (Z s γ) ^ 4 = (Z t γ i - Z s γ i) ^ 4 := by
        rw [hnorm, show |Z t γ i - Z s γ i| ^ 4 = (|Z t γ i - Z s γ i| ^ 2) ^ 2 by ring,
          sq_abs]; ring
      rw [hpow]
      exact Finset.single_le_sum (f := fun j : Fin d ↦ (Z t γ j - Z s γ j) ^ 4)
        (fun j _ ↦ by positivity) (Finset.mem_univ i)
  have hfin_sum : ∀ S : Finset (Fin d),
      Integrable (fun γ ↦ ∑ i ∈ S, (Z t γ i - Z s γ i) ^ 4) μ ∧
        ∫ γ, (∑ i ∈ S, (Z t γ i - Z s γ i) ^ 4) ∂μ =
          ∑ i ∈ S, ∫ γ, (Z t γ i - Z s γ i) ^ 4 ∂μ := fun S ↦ by
    refine Finset.induction_on S ⟨by simp, by simp⟩ ?_
    intro a S ha ⟨hiS, heqS⟩
    simp only [Finset.sum_insert ha]
    exact ⟨(hsum_int a).add hiS, by rw [integral_add (hsum_int a) hiS, heqS]⟩
  calc ∫ γ, dist (Z t γ) (Z s γ) ^ 4 ∂μ
      ≤ ∫ γ, ∑ i : Fin d, (Z t γ i - Z s γ i) ^ 4 ∂μ :=
        integral_mono hdist_int (hfin_sum Finset.univ).1 hpt_sum
    _ = ∑ i : Fin d, ∫ γ, (Z t γ i - Z s γ i) ^ 4 ∂μ := (hfin_sum Finset.univ).2
    _ ≤ ∑ _i : Fin d, (8 * Cb * R + 6 * CA) * (4 * Cb * R + CA) * ((t : ℝ) - (s : ℝ)) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hcoord4 i
    _ = (d : ℝ) * (8 * Cb * R + 6 * CA) * (4 * Cb * R + CA) * ((t : ℝ) - (s : ℝ)) ^ 2 := by
        simp; ring

/-- **Uniform path-space tightness for bounded-coefficient slow diffusions**: given a sequence of
adapted, a.s. continuous processes `(θ n, Y n)` solving the slow martingale problem over
`CompactSupportC2Domain (Fin d → ℝ)` with globally continuous, uniformly bounded coefficients
`(b, A)`, if the initial laws `(P n).map (Y n 0)` form a tight family on `Fin d → ℝ`, then the
path laws `(P n).map (continuousPathOf (Y n))` form a tight family on `C(ℝ≥0, Fin d → ℝ)`. -/
theorem isTightMeasureSet_slow_paths_of_bounded_drift_cov {d : ℕ}
    {b : ℝ → (Fin d → ℝ) → Fin d → ℝ}
    {A : ℝ → (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    (hb_cont : ∀ i, Continuous (fun p : ℝ × (Fin d → ℝ) ↦ b p.1 p.2 i))
    (hA_cont : ∀ i j, Continuous (fun p : ℝ × (Fin d → ℝ) ↦ A p.1 p.2 i j))
    {Cb CA : ℝ} (hCb : 0 ≤ Cb) (hCA : 0 ≤ CA)
    (hb_bdd : ∀ u y i, |b u y i| ≤ Cb) (hA_bdd : ∀ u y i j, |A u y i j| ≤ CA)
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {ℱ : ∀ n, Filtration ℝ≥0 (mΩ n)}
    {θ : ∀ n, ℝ≥0 → Ω n → ℝ} {Y : ∀ n, ℝ≥0 → Ω n → Fin d → ℝ}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    (hθ_adp : ∀ n, Adapted (ℱ n) (θ n))
    (hθ_cont : ∀ n, ∀ᵐ om ∂(P n), Continuous (fun t ↦ θ n t om))
    (hY_adp : ∀ n, Adapted (ℱ n) (Y n))
    (hY_cont : ∀ n, ∀ᵐ om ∂(P n), Continuous (fun t ↦ Y n t om))
    (hmart : ∀ n, ∀ f ∈ CompactSupportC2Domain (Fin d → ℝ),
      Martingale (fun t om ↦ f (Y n t om) - f (Y n 0 om) -
        ∫ r in (0 : ℝ)..(t : ℝ),
          multivariateDiffusionGenerator (b (θ n r.toNNReal om)) (A (θ n r.toNNReal om))
            f (Y n r.toNNReal om)) (ℱ n) (P n))
    (hinit_tight : IsTightMeasureSet (Set.range fun n ↦ (P n).map (Y n 0))) :
    IsTightMeasureSet (Set.range fun n ↦ (P n).map (continuousPathOf (Y n))) := by
  let X : ∀ n, ℝ≥0 → Ω n → ℝ × (Fin d → ℝ) := fun n t om ↦ (θ n t om, Y n t om)
  have hX_adp (n : ℕ) : Adapted (ℱ n) (X n) := fun t ↦ (hθ_adp n t).prodMk (hY_adp n t)
  have hX_cont (n : ℕ) : ∀ᵐ om ∂(P n), Continuous (fun t ↦ X n t om) :=
    (hθ_cont n).and (hY_cont n) |>.mono fun om ⟨h1, h2⟩ ↦ h1.prodMk h2
  have hX_meas (n : ℕ) : AEMeasurable (continuousPathOf (X n)) (P n) :=
    aemeasurable_continuousPathOf (fun t ↦ (hX_adp n t).mono ((ℱ n).le t) le_rfl) (hX_cont n)
  have hY_meas (n : ℕ) : AEMeasurable (continuousPathOf (Y n)) (P n) :=
    aemeasurable_continuousPathOf (fun t ↦ (hY_adp n t).mono ((ℱ n).le t) le_rfl) (hY_cont n)
  let μ : ℕ → Measure C(ℝ≥0, ℝ × (Fin d → ℝ)) := fun n ↦ (P n).map (continuousPathOf (X n))
  have hμ_prob (n : ℕ) : IsProbabilityMeasure (μ n) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable (hX_meas n) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hμ_mart (n : ℕ) : ∀ f ∈ CompactSupportC2Domain (Fin d → ℝ),
      Martingale (fun t (γ : C(ℝ≥0, ℝ × (Fin d → ℝ))) ↦ f (γ t).2 - f (γ 0).2 -
        ∫ r in (0 : ℝ)..(t : ℝ),
          multivariateDiffusionGenerator (b (γ r.toNNReal).1) (A (γ r.toNNReal).1)
            f (γ r.toNNReal).2)
        (pathFiltration (ℝ × (Fin d → ℝ))) (μ n) := fun f hf ↦ by
    obtain ⟨hg_cont, Mg, hMg⟩ :=
      contDiff_and_bounded_multivariateDiffusionGenerator hb_cont hA_cont hCb hCA hb_bdd hA_bdd hf
    have hf_cont : Continuous f := (mem_compactSupportC2Domain_iff.mp hf).1.continuous
    obtain ⟨Mf, hMf⟩ : ∃ Mf : ℝ, ∀ y, |f y| ≤ Mf := by
      obtain ⟨C, hC⟩ :=
        (mem_compactSupportC2Domain_iff.mp hf).2.exists_bound_of_continuous hf_cont
      exact ⟨C, fun y ↦ (Real.norm_eq_abs _).symm.trans_le (hC y)⟩
    exact canonical_martingale_of_ae_continuous (hX_adp n) (hX_cont n)
      (hf_cont.comp continuous_snd) hg_cont (fun p ↦ hMf p.2) hMg (hmart n f hf)
  let projSnd : C(ℝ≥0, ℝ × (Fin d → ℝ)) → C(ℝ≥0, Fin d → ℝ) :=
    ContinuousMap.comp ⟨Prod.snd, continuous_snd⟩
  have hproj_cont : Continuous projSnd := ContinuousMap.continuous_postcomp _
  have hmap_proj (n : ℕ) : (μ n).map projSnd = (P n).map (continuousPathOf (Y n)) := by
    dsimp only [μ]
    rw [AEMeasurable.map_map_of_aemeasurable hproj_cont.measurable.aemeasurable (hX_meas n)]
    refine Measure.map_congr ((hX_cont n).and (hY_cont n) |>.mono fun om ⟨h1, h2⟩ ↦ ?_)
    ext t
    simp [projSnd, continuousPathOf_apply_of_continuous h1,
      continuousPathOf_apply_of_continuous h2, X]
  refine isTightMeasureSet_continuousMap_nnreal_of_restrict_Icc fun N ↦ ?_
  let toRealIcc : Set.Icc (0 : ℝ) (N : ℝ) → Set.Icc (0 : ℝ≥0) (N : ℝ≥0) :=
    fun t ↦ ⟨t.1.toNNReal, zero_le, Real.toNNReal_le_iff_le_coe.mpr t.2.2⟩
  have htoReal_cont : Continuous toRealIcc :=
    Continuous.subtype_mk (continuous_real_toNNReal.comp continuous_subtype_val) _
  let toNNIcc : Set.Icc (0 : ℝ≥0) (N : ℝ≥0) → Set.Icc (0 : ℝ) (N : ℝ) :=
    fun t ↦ ⟨(t.1 : ℝ), t.1.coe_nonneg, by exact_mod_cast t.2.2⟩
  have htoNN_cont : Continuous toNNIcc :=
    Continuous.subtype_mk (NNReal.continuous_coe.comp continuous_subtype_val) _
  let φ : C(Set.Icc (0 : ℝ) (N : ℝ), Fin d → ℝ) → C(Set.Icc (0 : ℝ≥0) (N : ℝ≥0), Fin d → ℝ) :=
    fun g ↦ g.comp ⟨toNNIcc, htoNN_cont⟩
  have hφ_cont : Continuous φ := ContinuousMap.continuous_precomp _
  let ψ : C(Set.Icc (0 : ℝ≥0) (N : ℝ≥0), Fin d → ℝ) → C(Set.Icc (0 : ℝ) (N : ℝ), Fin d → ℝ) :=
    fun g ↦ g.comp ⟨toRealIcc, htoReal_cont⟩
  have hψ_cont : Continuous ψ := ContinuousMap.continuous_precomp _
  have hφψ (g : C(Set.Icc (0 : ℝ≥0) (N : ℝ≥0), Fin d → ℝ)) : φ (ψ g) = g := by
    ext ⟨t, ht⟩; simp [φ, ψ, toRealIcc, toNNIcc]
  have hrest_eq : ((fun Q : Measure C(ℝ≥0, Fin d → ℝ) ↦
      Q.map (ContinuousMap.restrict (Set.Icc (0 : ℝ≥0) (N : ℝ≥0)))) ''
        Set.range fun n ↦ (P n).map (continuousPathOf (Y n))) =
      (fun Q ↦ Q.map φ) '' Set.range (fun n ↦
        ((P n).map (continuousPathOf (Y n))).map
          (ψ ∘ ContinuousMap.restrict (Set.Icc (0 : ℝ≥0) (N : ℝ≥0)))) := by
    ext Q; constructor
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      refine ⟨_, ⟨n, rfl⟩, ?_⟩
      dsimp only
      rw [Measure.map_map hφ_cont.measurable
        (hψ_cont.measurable.comp (ContinuousMap.continuous_restrict _).measurable)]
      congr 1; funext γ; exact hφψ _
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      refine ⟨_, ⟨n, rfl⟩, ?_⟩
      dsimp only
      rw [Measure.map_map hφ_cont.measurable
        (hψ_cont.measurable.comp (ContinuousMap.continuous_restrict _).measurable)]
      congr 1; funext γ; exact (hφψ _).symm
  rw [hrest_eq]
  refine IsTightMeasureSet.map ?_ hφ_cont
  rw [isTightMeasureSet_continuousMap_Icc_iff_eval_left_and_modulus (Nat.cast_nonneg N)]
  refine ⟨?_, ?_⟩
  · have hev0 : ((fun Q : Measure C(Set.Icc (0 : ℝ) (N : ℝ), Fin d → ℝ) ↦
        Q.map (fun γ ↦ γ ⟨0, Set.left_mem_Icc.mpr (Nat.cast_nonneg N)⟩)) ''
        Set.range (fun n ↦ ((P n).map (continuousPathOf (Y n))).map
          (ψ ∘ ContinuousMap.restrict (Set.Icc (0 : ℝ≥0) (N : ℝ≥0))))) =
        Set.range fun n ↦ (P n).map (Y n 0) := by
      ext ν; constructor
      · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
        refine ⟨n, ?_⟩
        dsimp only
        rw [Measure.map_map (continuous_eval_const _).measurable
            (hψ_cont.measurable.comp (ContinuousMap.continuous_restrict _).measurable),
          AEMeasurable.map_map_of_aemeasurable ((continuous_eval_const _).measurable.comp
            (hψ_cont.measurable.comp (ContinuousMap.continuous_restrict _).measurable)).aemeasurable
            (hY_meas n)]
        exact (Measure.map_congr ((hY_cont n).mono fun om hom ↦ by
          simp [ψ, toRealIcc, continuousPathOf_apply_of_continuous hom])).symm
      · rintro ⟨n, rfl⟩
        refine ⟨_, ⟨n, rfl⟩, ?_⟩
        dsimp only
        rw [Measure.map_map (continuous_eval_const _).measurable
            (hψ_cont.measurable.comp (ContinuousMap.continuous_restrict _).measurable),
          AEMeasurable.map_map_of_aemeasurable ((continuous_eval_const _).measurable.comp
            (hψ_cont.measurable.comp (ContinuousMap.continuous_restrict _).measurable)).aemeasurable
            (hY_meas n)]
        exact Measure.map_congr ((hY_cont n).mono fun om hom ↦ by
          simp [ψ, toRealIcc, continuousPathOf_apply_of_continuous hom])
    rw [hev0]; exact hinit_tight
  · intro η hη ε hε
    rcases eq_or_ne N 0 with rfl | hN_ne
    · refine ⟨1, zero_lt_one, ?_⟩
      rintro _ ⟨n, rfl⟩
      have hsub : {γ : C(Set.Icc (0 : ℝ) ((0 : ℕ) : ℝ), Fin d → ℝ) |
          η ≤ γ.modulusOfContinuity 1} = ∅ := by
        ext γ
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        have h0 : γ.modulusOfContinuity 1 = 0 := by
          refine le_antisymm ?_ (ContinuousMap.modulusOfContinuity_nonneg γ 1)
          rw [ContinuousMap.modulusOfContinuity_def]
          refine Real.sSup_le ?_ le_rfl
          rintro _ ⟨⟨s, t⟩, _, rfl⟩
          have hst : s = t := Subtype.ext (by
            have hs := s.2; have ht := t.2; simp at hs ht; linarith)
          simp [hst]
        linarith
      rw [hsub, measure_empty]; exact zero_le
    · have hN_pos : 0 < N := Nat.pos_of_ne_zero hN_ne
      by_cases hε_top : ε = ⊤
      · subst hε_top; exact ⟨1, zero_lt_one, fun _ _ ↦ le_top⟩
      have hε4 : (0 : ℝ≥0∞) < ε / 4 := ENNReal.div_pos hε.ne' (by norm_num)
      obtain ⟨K₀, hK₀, hK₀_bound⟩ :=
        isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hinit_tight (ε / 4) hε4
      obtain ⟨R₀', hR₀'⟩ := hK₀.isBounded.subset_closedBall (0 : Fin d → ℝ)
      let R₀ : ℝ := max 1 (R₀' + 1)
      have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hinit_tail (n : ℕ) :
          μ n {γ : C(ℝ≥0, ℝ × (Fin d → ℝ)) | R₀ ≤ ‖(γ 0).2‖} ≤ ε / 4 := by
        have hsub : {γ : C(ℝ≥0, ℝ × (Fin d → ℝ)) | R₀ ≤ ‖(γ 0).2‖} ⊆
            (fun γ : C(ℝ≥0, ℝ × (Fin d → ℝ)) ↦ (γ 0).2) ⁻¹' K₀ᶜ := fun γ hγ hmem ↦ by
          simp only [Set.mem_ofPred_eq] at hγ
          have hb := Metric.mem_closedBall.mp (hR₀' hmem)
          rw [dist_zero_right] at hb
          have hle : R₀' + 1 ≤ R₀ := le_max_right _ _
          linarith
        have hmap0 :
            (μ n).map (fun γ : C(ℝ≥0, ℝ × (Fin d → ℝ)) ↦ (γ 0).2) = (P n).map (Y n 0) := by
          dsimp only [μ]
          have hev : Measurable (fun γ : C(ℝ≥0, ℝ × (Fin d → ℝ)) ↦ (γ 0).2) :=
            (continuous_snd.comp (continuous_eval_const 0)).measurable
          rw [AEMeasurable.map_map_of_aemeasurable hev.aemeasurable (hX_meas n)]
          exact Measure.map_congr ((hX_cont n).mono fun om hom ↦ by
            simp [continuousPathOf_apply_of_continuous hom, X])
        calc μ n {γ | R₀ ≤ ‖(γ 0).2‖}
            ≤ μ n ((fun γ : C(ℝ≥0, ℝ × (Fin d → ℝ)) ↦ (γ 0).2) ⁻¹' K₀ᶜ) := measure_mono hsub
          _ = ((μ n).map (fun γ : C(ℝ≥0, ℝ × (Fin d → ℝ)) ↦ (γ 0).2)) K₀ᶜ :=
              (Measure.map_apply (continuous_snd.comp (continuous_eval_const 0)).measurable
                hK₀.isClosed.measurableSet.compl).symm
          _ = (P n).map (Y n 0) K₀ᶜ := by rw [hmap0]
          _ ≤ ε / 4 := hK₀_bound _ ⟨n, rfl⟩
      let K_lyap : ℝ := Real.log (1 + (d : ℝ) * R₀ ^ 2) +
        ((d : ℝ) * Cb + 3 * (d : ℝ) ^ 2 * CA) * (N : ℝ)
      have hε4_pos_real : 0 < (ε / 4).toReal :=
        ENNReal.toReal_pos hε4.ne' (ENNReal.div_lt_top hε_top (by norm_num)).ne
      let R₁ : ℝ := max (R₀ + 1) (Real.exp (max 0 K_lyap / (ε / 4).toReal))
      have hR₀₁ : R₀ < R₁ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hR₁_pos : 0 < R₁ := hR₀_pos.trans hR₀₁
      have hlyap_le : ENNReal.ofReal (K_lyap / Real.log (1 + R₁ ^ 2)) ≤ ε / 4 := by
        have hlog_ge : max 0 K_lyap / (ε / 4).toReal ≤ Real.log (1 + R₁ ^ 2) := by
          have hexp : Real.exp (max 0 K_lyap / (ε / 4).toReal) ≤ R₁ := le_max_right _ _
          have h1 : Real.exp (max 0 K_lyap / (ε / 4).toReal) ≤ 1 + R₁ ^ 2 := by
            nlinarith [sq_nonneg (R₁ - 1)]
          calc max 0 K_lyap / (ε / 4).toReal
              = Real.log (Real.exp (max 0 K_lyap / (ε / 4).toReal)) := (Real.log_exp _).symm
            _ ≤ Real.log (1 + R₁ ^ 2) := Real.log_le_log (Real.exp_pos _) h1
        have hlog_pos : 0 < Real.log (1 + R₁ ^ 2) := Real.log_pos (by nlinarith)
        have hdiv_le : K_lyap / Real.log (1 + R₁ ^ 2) ≤ (ε / 4).toReal := by
          rw [div_le_iff₀ hlog_pos]
          have h1 : max 0 K_lyap ≤ (ε / 4).toReal * Real.log (1 + R₁ ^ 2) :=
            (div_le_iff₀ hε4_pos_real).mp hlog_ge |> fun h ↦ by linarith
          exact (le_max_right 0 K_lyap).trans h1
        calc ENNReal.ofReal (K_lyap / Real.log (1 + R₁ ^ 2))
            ≤ ENNReal.ofReal (ε / 4).toReal := ENNReal.ofReal_le_ofReal hdiv_le
          _ = ε / 4 := ENNReal.ofReal_toReal (ENNReal.div_lt_top hε_top (by norm_num)).ne
      let F : Set (ℝ × (Fin d → ℝ)) := {p | R₁ ≤ ‖p.2‖}
      have hF : IsClosed F := isClosed_le continuous_const continuous_snd.norm
      have hexit_le (n : ℕ) : μ n {γ | firstHittingTime F γ ≤ ((N : ℝ≥0) : ℝ≥0∞)} ≤ ε / 2 := by
        have : IsProbabilityMeasure (μ n) := hμ_prob n
        have hcc := compact_containment_of_canonical_martingales hb_cont hA_cont hCb hCA
          hb_bdd hA_bdd (hμ_mart n) N hR₀_pos hR₀₁
        calc μ n {γ | firstHittingTime F γ ≤ ((N : ℝ≥0) : ℝ≥0∞)}
            ≤ μ n {γ | R₀ ≤ ‖(γ 0).2‖} + ENNReal.ofReal (K_lyap / Real.log (1 + R₁ ^ 2)) := hcc
          _ ≤ ε / 4 + ε / 4 := add_le_add (hinit_tail n) hlyap_le
          _ = ε / 2 := by
              have h42 : ε / 4 = (ε / 2) / 2 := by
                rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
                  ← mul_assoc, ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
                norm_num
              rw [h42, ENNReal.add_halves]
      let K₄ : ℝ := (d : ℝ) * (8 * Cb * R₁ + 6 * CA) * (4 * Cb * R₁ + CA)
      have hK₄_nn : 0 ≤ K₄ := by positivity
      have hε2 : (0 : ℝ≥0∞) < ε / 2 := ENNReal.div_pos hε.ne' (by norm_num)
      obtain ⟨δ, hδ_pos, hδ_bound⟩ :=
        measure_modulusOfContinuity_ge_le_of_fourth_moment (E := Fin d → ℝ) hN_pos hK₄_nn hη hε2
      refine ⟨δ, hδ_pos, ?_⟩
      rintro _ ⟨n, rfl⟩
      have : IsProbabilityMeasure (μ n) := hμ_prob n
      let τ : C(ℝ≥0, ℝ × (Fin d → ℝ)) → ℝ≥0 := clampedStopTime (N : ℝ≥0) (firstHittingTime F)
      let A₀ : Set C(ℝ≥0, ℝ × (Fin d → ℝ)) := {γ | ‖(γ 0).2‖ < R₁}
      have hτ_meas : Measurable τ := measurable_clampedStopTime (measurable_firstHittingTime hF) _
      have hA₀_meas : MeasurableSet A₀ :=
        (isOpen_lt continuous_snd.norm continuous_const).measurableSet.preimage
          (continuous_eval_const 0).measurable
      let Zpath : C(ℝ≥0, ℝ × (Fin d → ℝ)) → C(Set.Icc (0 : ℝ) (N : ℝ), Fin d → ℝ) := fun γ ↦
        if γ ∈ A₀ then
          ⟨fun t ↦ (γ (min t.1.toNNReal (τ γ))).2,
            continuous_snd.comp (γ.continuous.comp
              ((continuous_real_toNNReal.comp continuous_subtype_val).min continuous_const))⟩
        else ContinuousMap.const _ 0
      have hZpath_meas : Measurable Zpath := by
        have h1 : Measurable (fun γ : C(ℝ≥0, ℝ × (Fin d → ℝ)) ↦
            (⟨fun t : Set.Icc (0 : ℝ) (N : ℝ) ↦ (γ (min t.1.toNNReal (τ γ))).2,
              continuous_snd.comp (γ.continuous.comp
                ((continuous_real_toNNReal.comp continuous_subtype_val).min
                  continuous_const))⟩ : C(Set.Icc (0 : ℝ) (N : ℝ), Fin d → ℝ))) := by
          have hpair : Continuous (fun p : C(ℝ≥0, ℝ × (Fin d → ℝ)) × ℝ≥0 ↦
              (⟨fun t : Set.Icc (0 : ℝ) (N : ℝ) ↦ (p.1 (min t.1.toNNReal p.2)).2,
                continuous_snd.comp (p.1.continuous.comp
                  ((continuous_real_toNNReal.comp continuous_subtype_val).min
                    continuous_const))⟩ : C(Set.Icc (0 : ℝ) (N : ℝ), Fin d → ℝ))) :=
            ContinuousMap.continuous_of_continuous_uncurry _
              (continuous_snd.comp (continuous_eval.comp
                ((continuous_fst.comp continuous_fst).prodMk
                  ((continuous_real_toNNReal.comp (continuous_subtype_val.comp continuous_snd)).min
                    (continuous_snd.comp continuous_fst)))))
          exact hpair.measurable.comp (measurable_id.prodMk hτ_meas)
        exact Measurable.ite hA₀_meas h1 measurable_const
      let Qn : Measure C(Set.Icc (0 : ℝ) (N : ℝ), Fin d → ℝ) := (μ n).map Zpath
      have : IsProbabilityMeasure Qn :=
        ⟨by rw [Measure.map_apply hZpath_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      have hQn_4th : ∀ s t : Set.Icc (0 : ℝ) (N : ℝ), (s : ℝ) ≤ (t : ℝ) →
          Integrable (fun g : C(Set.Icc (0 : ℝ) (N : ℝ), Fin d → ℝ) ↦ dist (g t) (g s) ^ 4) Qn ∧
            ∫ g, dist (g t) (g s) ^ 4 ∂Qn ≤ K₄ * ((t : ℝ) - (s : ℝ)) ^ 2 := fun s t hst ↦ by
        have hs_nn : (s.1.toNNReal : ℝ) = s.1 := Real.coe_toNNReal s.1 s.2.1
        have ht_nn : (t.1.toNNReal : ℝ) = t.1 := Real.coe_toNNReal t.1 t.2.1
        have hst_nn : s.1.toNNReal ≤ t.1.toNNReal := by
          rw [← NNReal.coe_le_coe, hs_nn, ht_nn]; exact hst
        have htN_nn : t.1.toNNReal ≤ (N : ℝ≥0) := Real.toNNReal_le_iff_le_coe.mpr t.2.2
        have h4 := stopped_fourth_moment_of_canonical_martingales hb_cont hA_cont hCb hCA
          hb_bdd hA_bdd (hμ_mart n) N hR₁_pos hst_nn htN_nn
        dsimp only at h4
        have hcomp_eq : (fun g : C(Set.Icc (0 : ℝ) (N : ℝ), Fin d → ℝ) ↦ dist (g t) (g s) ^ 4) ∘
            Zpath = fun γ ↦ dist (if γ ∈ A₀ then (γ (min t.1.toNNReal (τ γ))).2 else 0)
              (if γ ∈ A₀ then (γ (min s.1.toNNReal (τ γ))).2 else 0) ^ 4 := by
          ext γ; by_cases hγ : γ ∈ A₀ <;> simp [Zpath, hγ]
        have hcont_f : Continuous (fun g : C(Set.Icc (0 : ℝ) (N : ℝ), Fin d → ℝ) ↦
            dist (g t) (g s) ^ 4) :=
          ((continuous_eval_const t).dist (continuous_eval_const s)).pow 4
        have hintQ : Integrable (fun g ↦ dist (g t) (g s) ^ 4) Qn := by
          rw [integrable_map_measure hcont_f.aestronglyMeasurable hZpath_meas.aemeasurable,
            hcomp_eq]
          exact h4.1
        refine ⟨hintQ, ?_⟩
        rw [integral_map hZpath_meas.aemeasurable hcont_f.aestronglyMeasurable]
        change ∫ γ, ((fun g : C(Set.Icc (0 : ℝ) (N : ℝ), Fin d → ℝ) ↦ dist (g t) (g s) ^ 4) ∘
          Zpath) γ ∂μ n ≤ _
        rw [hcomp_eq]
        have h4r := h4.2
        rw [hs_nn, ht_nn] at h4r
        exact h4r
      have hmod_Z : Qn {g | η ≤ g.modulusOfContinuity δ} ≤ ε / 2 := hδ_bound Qn hQn_4th
      let Rmap : C(ℝ≥0, ℝ × (Fin d → ℝ)) → C(Set.Icc (0 : ℝ) (N : ℝ), Fin d → ℝ) :=
        ψ ∘ ContinuousMap.restrict (Set.Icc (0 : ℝ≥0) (N : ℝ≥0)) ∘ projSnd
      have hRmap_cont : Continuous Rmap :=
        hψ_cont.comp ((ContinuousMap.continuous_restrict _).comp hproj_cont)
      have hmap_eq : ((P n).map (continuousPathOf (Y n))).map
          (ψ ∘ ContinuousMap.restrict (Set.Icc (0 : ℝ≥0) (N : ℝ≥0))) = (μ n).map Rmap := by
        rw [← hmap_proj n, Measure.map_map
          (hψ_cont.measurable.comp (ContinuousMap.continuous_restrict _).measurable)
          hproj_cont.measurable]; rfl
      dsimp only
      rw [hmap_eq]
      have hmeas_mod : MeasurableSet {g : C(Set.Icc (0 : ℝ) (N : ℝ), Fin d → ℝ) |
          η ≤ g.modulusOfContinuity δ} :=
        isClosed_le continuous_const
          (ContinuousMap.continuous_modulusOfContinuity δ) |>.measurableSet
      rw [Measure.map_apply hRmap_cont.measurable hmeas_mod]
      have hsub : Rmap ⁻¹' {g | η ≤ g.modulusOfContinuity δ} ⊆
          {γ | firstHittingTime F γ ≤ ((N : ℝ≥0) : ℝ≥0∞)} ∪
            Zpath ⁻¹' {g | η ≤ g.modulusOfContinuity δ} := by
        intro γ hγ
        by_cases hexit : firstHittingTime F γ ≤ ((N : ℝ≥0) : ℝ≥0∞)
        · exact Or.inl hexit
        · refine Or.inr ?_
          have hgt : ((N : ℝ≥0) : ℝ≥0∞) < firstHittingTime F γ := lt_of_not_ge hexit
          have h0 : γ ∈ A₀ := by
            have h0_lt : ((0 : ℝ≥0) : ℝ≥0∞) < firstHittingTime F γ :=
              lt_of_le_of_lt zero_le hgt
            have hnm : γ 0 ∉ F := not_mem_of_lt_firstHittingTime h0_lt
            simpa [F, A₀] using hnm
          have hτN : τ γ = (N : ℝ≥0) := by
            change (min ((N : ℝ≥0) : ℝ≥0∞) (firstHittingTime F γ)).toNNReal = (N : ℝ≥0)
            rw [min_eq_left hgt.le, ENNReal.toNNReal_coe]
          have hZeq : Zpath γ = Rmap γ := by
            ext t
            have htN' : t.1.toNNReal ≤ (N : ℝ≥0) := Real.toNNReal_le_iff_le_coe.mpr t.2.2
            simp [Zpath, Rmap, h0, hτN, min_eq_left htN', ψ, toRealIcc, projSnd]
          simpa [hZeq] using hγ
      calc μ n (Rmap ⁻¹' {g | η ≤ g.modulusOfContinuity δ})
          ≤ μ n ({γ | firstHittingTime F γ ≤ ((N : ℝ≥0) : ℝ≥0∞)} ∪
              Zpath ⁻¹' {g | η ≤ g.modulusOfContinuity δ}) := measure_mono hsub
        _ ≤ μ n {γ | firstHittingTime F γ ≤ ((N : ℝ≥0) : ℝ≥0∞)} +
              μ n (Zpath ⁻¹' {g | η ≤ g.modulusOfContinuity δ}) := measure_union_le _ _
        _ = μ n {γ | firstHittingTime F γ ≤ ((N : ℝ≥0) : ℝ≥0∞)} +
              Qn {g | η ≤ g.modulusOfContinuity δ} := by
            rw [Measure.map_apply hZpath_meas hmeas_mod]
        _ ≤ ε / 2 + ε / 2 := add_le_add (hexit_le n) hmod_Z
        _ = ε := ENNReal.add_halves ε

end SlowPathTightness

end PaperLib.ProbabilityTheory
