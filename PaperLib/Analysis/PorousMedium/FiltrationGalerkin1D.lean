module

public import PaperLib.Analysis.PorousMedium.FiltrationDistributional1D
public import PaperLib.Analysis.PorousMedium.SineBasis1D
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.ODE.Caratheodory
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Backward Fourier–Sine Galerkin ODE and Time Mollification in 1D

Time-continuity helpers, piecewise-constant time stepping, existence and energy estimates for the
backward time-frozen Fourier–sine Galerkin ODE, and time-mollification passage to the limit for
distributional solutions of the 1D filtration equation.

## Main declarations

- `PorousMedium.stepIdx`, `PorousMedium.stepNode`: piecewise-constant uniform time-grid indexing
  and nodes on `[0, T)`.
- `PorousMedium.exists_backward_galerkin_ode`: Carathéodory existence, `L^∞` bounds, and discrete
  energy identity for the backward Fourier–sine Galerkin ODE.
- `PorousMedium.mollify_galerkin_and_pass_limit`: time-mollification duality identity passing from
  smooth compact test functions to Galerkin solutions.
-/

@[expose] public section

open Filter MeasureTheory Metric Real Set intervalIntegral
open scoped ContDiff Convolution ENNReal NNReal Topology

noncomputable section

namespace PorousMedium

/-! ### 1. Time-Continuity, Uniform `L¹` Approximation, and Sine-Projection Convergence -/

section ParabolicHelpers

private lemma continuousOn_sum {ι α β : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] {s : Finset ι} {f : ι → α → β} {t : Set α}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_sum {ι α β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] {l : Filter α} {s : Finset ι} {f : ι → α → β} {b : ι → β}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- A continuous real function is bounded in absolute value by a nonnegative constant on
`(-L, L]`. -/
theorem continuous_abs_le_on_Ioc {f : ℝ → ℝ} (hf : Continuous f) (L : ℝ) :
    ∃ B ≥ 0, ∀ x ∈ Ioc (-L) L, |f x| ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf.continuousOn (s := Icc (-L) L))
  exact ⟨max B 0, le_max_right _ _, fun x hx ↦
    le_trans (by simpa [Real.norm_eq_abs] using hB x (Ioc_subset_Icc_self hx)) (le_max_left _ _)⟩

/-- An `AEStronglyMeasurable` function bounded a.e. in absolute value on `(-L, L]` is
interval-integrable on `[-L, L]`. -/
theorem intervalIntegrable_of_ae_abs_le {L : ℝ} (hL : -L ≤ L) {f : ℝ → ℝ} {C : ℝ}
    (hmeas : AEStronglyMeasurable f (volume.restrict (Ioc (-L) L)))
    (hbdd : ∀ᵐ x ∂volume.restrict (Ioc (-L) L), |f x| ≤ C) :
    IntervalIntegrable f volume (-L) L := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL]
  exact (integrableOn_const (C := C) (hs := measure_Ioc_lt_top.ne)).mono' hmeas
    (hbdd.mono fun _ h ↦ by simpa [Real.norm_eq_abs] using h)

/-- A continuous function on `ℝ` is bounded on `{r | |r| ≤ M}` by a nonnegative constant. -/
theorem exists_abs_bound_on_Icc {Ψ : ℝ → ℝ} (hΨ : Continuous Ψ) (M : ℝ) :
    ∃ C ≥ 0, ∀ r, |r| ≤ M → |Ψ r| ≤ C := by
  by_cases hM0 : 0 ≤ M
  · obtain ⟨x₀, _, hx₀⟩ := (isCompact_Icc (a := -M) (b := M)).exists_isMaxOn
      ⟨0, by simp [hM0]⟩ hΨ.continuousOn.abs
    exact ⟨max |Ψ x₀| 0, le_max_right _ _, fun r hr ↦
      (hx₀ (abs_le.1 hr)).trans (le_max_left _ _)⟩
  · exact ⟨0, le_rfl, fun r hr ↦ by linarith [abs_nonneg r]⟩

/-- Time-continuity of spatial pairings `t ↦ ∫ x in (-L)..L, h x * v x t` when `h` is essentially
bounded and `v` is continuous in `L¹((-L, L))`. -/
theorem continuousOn_setIntegral_Ioc_mul_of_ae_bdd {L T B : ℝ} (hL : 0 < L)
    {h : ℝ → ℝ} (hh_meas : AEStronglyMeasurable h (volume.restrict (Ioc (-L) L)))
    (hh_bdd : ∀ᵐ x ∂volume.restrict (Ioc (-L) L), |h x| ≤ B)
    {v : ℝ → ℝ → ℝ} (hv_int : ∀ t ∈ Icc 0 T, IntegrableOn (fun x ↦ v x t) (Ioc (-L) L))
    (hv_cont : ∀ t₀ ∈ Icc 0 T,
      Tendsto (fun t ↦ ∫ x in Icc (-L) L, |v x t - v x t₀|) (𝓝[Icc 0 T] t₀) (𝓝 0)) :
    ContinuousOn (fun t ↦ ∫ x in (-L)..L, h x * v x t) (Icc 0 T) := by
  have hB0 : 0 ≤ B := by
    have hne : volume.restrict (Ioc (-L) L) ≠ 0 := by simp [Measure.restrict_eq_zero, hL]
    have : (ae (volume.restrict (Ioc (-L) L))).NeBot := ae_neBot.2 hne
    obtain ⟨x, hx⟩ := hh_bdd.exists
    exact (abs_nonneg _).trans hx
  intro t₀ ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hlim : Tendsto (fun t ↦ B * ∫ x in Icc (-L) L, |v x t - v x t₀|)
      (𝓝[Icc 0 T] t₀) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := B)).mul (hv_cont t₀ ht₀)
  obtain ⟨δ, hδ, hδ_mem⟩ := Metric.mem_nhdsWithin_iff.1 (Metric.tendsto_nhds.1 hlim ε hε)
  refine ⟨δ, hδ, fun t ht hdist ↦ ?_⟩
  have hint_prod : ∀ s ∈ Icc 0 T, IntegrableOn (fun x ↦ h x * v x s) (Ioc (-L) L) := fun s hs ↦
    ((hv_int s hs).norm.const_mul B).mono' (hh_meas.mul (hv_int s hs).aestronglyMeasurable)
      (by
        filter_upwards [hh_bdd] with x hx
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right hx (abs_nonneg _))
  have hint_sub : IntegrableOn (fun x ↦ h x * v x t - h x * v x t₀) (Ioc (-L) L) :=
    (hint_prod t ht).sub (hint_prod t₀ ht₀)
  have hint_dom : IntegrableOn (fun x ↦ B * |v x t - v x t₀|) (Ioc (-L) L) :=
    ((hv_int t ht).sub (hv_int t₀ ht₀)).abs.const_mul B
  rw [Real.dist_eq, intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_of_le (by linarith),
    ← MeasureTheory.integral_sub (hint_prod t ht) (hint_prod t₀ ht₀)]
  calc |∫ x in Ioc (-L) L, (h x * v x t - h x * v x t₀)|
      ≤ ∫ x in Ioc (-L) L, |h x * v x t - h x * v x t₀| := abs_integral_le_integral_abs
    _ ≤ ∫ x in Ioc (-L) L, B * |v x t - v x t₀| := by
        refine setIntegral_mono_ae_restrict hint_sub.abs hint_dom ?_
        filter_upwards [hh_bdd] with x hx
        rw [← mul_sub, abs_mul]
        exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
    _ = B * ∫ x in Ioc (-L) L, |v x t - v x t₀| := MeasureTheory.integral_const_mul _ _
    _ = B * ∫ x in Icc (-L) L, |v x t - v x t₀| := by rw [integral_Icc_eq_integral_Ioc]
    _ < ε := by
        have hnn : 0 ≤ B * ∫ x in Icc (-L) L, |v x t - v x t₀| :=
          mul_nonneg hB0 (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _)
        have htmp := hδ_mem ⟨hdist, ht⟩
        change dist (B * ∫ x in Icc (-L) L, |v x t - v x t₀|) 0 < ε at htmp
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at htmp

/-- Time-continuity of `t ↦ ∫ x in (-L)..L, (g x t)^2` for uniformly bounded `g` continuous in
`L¹((-L, L))`. -/
theorem continuousOn_intervalIntegral_sq {L T M : ℝ} (hL : 0 < L) (hM : 0 ≤ M)
    {g : ℝ → ℝ → ℝ} (hg_meas : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (fun x ↦ g x t) volume)
    (hg_bdd : ∀ t ∈ Icc 0 T, ∀ᵐ x, |g x t| ≤ M)
    (hg_cont : ∀ t₀ ∈ Icc 0 T,
      Tendsto (fun t ↦ ∫ x in Icc (-L) L, |g x t - g x t₀|) (𝓝[Icc 0 T] t₀) (𝓝 0)) :
    ContinuousOn (fun t ↦ ∫ x in (-L)..L, (g x t) ^ 2) (Icc 0 T) := by
  have hg_int : ∀ t ∈ Icc 0 T, IntegrableOn (fun x ↦ g x t) (Ioc (-L) L) := fun t ht ↦
    (integrableOn_const (C := M) (hs := measure_Ioc_lt_top.ne)).mono' (hg_meas t ht).restrict
      (ae_restrict_of_ae ((hg_bdd t ht).mono fun x hx ↦ by simpa [Real.norm_eq_abs] using hx))
  have hi2 : ∀ s ∈ Icc 0 T, IntegrableOn (fun x ↦ (g x s) ^ 2) (Ioc (-L) L) := fun s hs ↦
    ((MemLp.of_bound (hg_meas s hs).restrict M
      (ae_restrict_of_ae (hg_bdd s hs))).integrable_norm_pow' (p := 2)).congr
      (Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs])
  intro t₀ ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hlim : Tendsto (fun t ↦ (2 * M + 1) * ∫ x in Icc (-L) L, |g x t - g x t₀|)
      (𝓝[Icc 0 T] t₀) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := 2 * M + 1)).mul (hg_cont t₀ ht₀)
  obtain ⟨δ, hδ, hδ_mem⟩ := Metric.mem_nhdsWithin_iff.1 (Metric.tendsto_nhds.1 hlim ε hε)
  refine ⟨δ, hδ, fun t ht hdist ↦ ?_⟩
  rw [Real.dist_eq, intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_of_le (by linarith),
    ← MeasureTheory.integral_sub (hi2 t ht) (hi2 t₀ ht₀)]
  calc |∫ x in Ioc (-L) L, ((g x t) ^ 2 - (g x t₀) ^ 2)|
      ≤ ∫ x in Ioc (-L) L, |(g x t) ^ 2 - (g x t₀) ^ 2| := abs_integral_le_integral_abs
    _ ≤ ∫ x in Ioc (-L) L, (2 * M + 1) * |g x t - g x t₀| := by
        refine setIntegral_mono_ae_restrict ((hi2 t ht).sub (hi2 t₀ ht₀)).abs
          (((hg_int t ht).sub (hg_int t₀ ht₀)).abs.const_mul _) ?_
        filter_upwards [ae_restrict_of_ae (hg_bdd t ht),
          ae_restrict_of_ae (hg_bdd t₀ ht₀)] with x hx1 hx2
        rw [show (g x t) ^ 2 - (g x t₀) ^ 2 = (g x t + g x t₀) * (g x t - g x t₀) by ring, abs_mul]
        exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _)
    _ = (2 * M + 1) * ∫ x in Icc (-L) L, |g x t - g x t₀| := by
        rw [MeasureTheory.integral_const_mul, integral_Icc_eq_integral_Ioc]
    _ < ε := by
        have hnn : 0 ≤ (2 * M + 1) * ∫ x in Icc (-L) L, |g x t - g x t₀| :=
          mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _)
        have htmp := hδ_mem ⟨hdist, ht⟩
        change dist ((2 * M + 1) * ∫ x in Icc (-L) L, |g x t - g x t₀|) 0 < ε at htmp
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at htmp

/-- Space-time `L²` convergence of finite Fourier–sine projections for bounded `C([0, T]; L¹)`
functions. -/
theorem tendsto_integral_integral_sq_sub_sineProj {L T M : ℝ} (hL : 0 < L) (hT : 0 ≤ T)
    (hM : 0 ≤ M) {g : ℝ → ℝ → ℝ}
    (hg_meas : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (fun x ↦ g x t) volume)
    (hg_bdd : ∀ t ∈ Icc 0 T, ∀ᵐ x, |g x t| ≤ M)
    (hg_cont : ∀ t₀ ∈ Icc 0 T,
      Tendsto (fun t ↦ ∫ x in Icc (-L) L, |g x t - g x t₀|) (𝓝[Icc 0 T] t₀) (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ ∫ t in (0 : ℝ)..T, ∫ x in (-L)..L,
        (g x t - sineProj L N (fun y ↦ g y t) x) ^ 2) atTop (𝓝 0) := by
  have hg_int : ∀ t ∈ Icc 0 T, IntegrableOn (fun x ↦ g x t) (Ioc (-L) L) := fun t ht ↦
    (integrableOn_const (C := M) (hs := measure_Ioc_lt_top.ne)).mono' (hg_meas t ht).restrict
      (ae_restrict_of_ae ((hg_bdd t ht).mono fun x hx ↦ by simpa [Real.norm_eq_abs] using hx))
  have hg_mem : ∀ t ∈ Icc 0 T, MemLp (fun x ↦ g x t) 2 (volume.restrict (Ioc (-L) L)) :=
    fun t ht ↦ MemLp.of_bound (hg_meas t ht).restrict M (ae_restrict_of_ae (hg_bdd t ht))
  have hsq_cont := continuousOn_intervalIntegral_sq hL hM hg_meas hg_bdd hg_cont
  have hc_cont : ∀ k : ℕ, ContinuousOn (fun t ↦ ∫ x in (-L)..L, g x t * sineBasis L k x)
      (Icc 0 T) := fun k ↦ by
    obtain ⟨Ck, _, hCk⟩ := continuous_abs_le_on_Ioc (continuous_sineBasis L k) L
    exact (continuousOn_setIntegral_Ioc_mul_of_ae_bdd hL (B := Ck)
      (continuous_sineBasis L k).aestronglyMeasurable.restrict
      ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ hCk x hx) hg_int hg_cont).congr
      fun t _ ↦ intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
  let F : ℕ → ℝ → ℝ := fun N t ↦ if t ∈ Icc 0 T then
    (∫ x in (-L)..L, (g x t) ^ 2) -
      ∑ k ∈ Finset.range N, (∫ x in (-L)..L, g x t * sineBasis L k x) ^ 2 else 0
  have hF_eq : ∀ N t, t ∈ Icc 0 T →
      F N t = ∫ x in (-L)..L, (g x t - sineProj L N (fun y ↦ g y t) x) ^ 2 := fun N t ht ↦ by
    simp only [F, ht, ite_true, (integral_sq_sub_sineProj hL N (hg_mem t ht)).symm]
  have hF_meas : ∀ N, AEStronglyMeasurable (F N) (volume.restrict (Ioc 0 T)) := fun N ↦ by
    have hcont := hsq_cont.sub (continuousOn_sum (s := Finset.range N) fun k _ ↦ (hc_cont k).pow 2)
    exact ((hcont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).congr
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ by
        simp only [F, Ioc_subset_Icc_self ht, ite_true, Pi.sub_apply, Pi.pow_apply])
  have hF_bdd : ∀ N, ∀ᵐ t ∂volume.restrict (Ioc 0 T), ‖F N t‖ ≤ 2 * L * M ^ 2 := fun N ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht' := Ioc_subset_Icc_self ht
    have hnn : 0 ≤ F N t := by
      rw [hF_eq N t ht']
      exact intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _
    have hsub_le : F N t ≤ ∫ x in (-L)..L, (g x t) ^ 2 := by
      simp only [F, ht', ite_true]
      linarith [Finset.sum_nonneg (s := Finset.range N) fun k _ ↦
        sq_nonneg (∫ x in (-L)..L, g x t * sineBasis L k x)]
    have hg_sq_le : ∫ x in (-L)..L, (g x t) ^ 2 ≤ 2 * L * M ^ 2 := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      have hi2 : IntegrableOn (fun x ↦ (g x t) ^ 2) (Ioc (-L) L) :=
        ((hg_mem t ht').integrable_norm_pow' (p := 2)).congr
          (Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs])
      calc ∫ x in Ioc (-L) L, (g x t) ^ 2
          ≤ ∫ _ in Ioc (-L) L, M ^ 2 := setIntegral_mono_ae_restrict hi2
            (integrableOn_const (hs := measure_Ioc_lt_top.ne))
            ((ae_restrict_of_ae (hg_bdd t ht')).mono fun _ hx ↦
              sq_le_sq.2 (by rwa [abs_of_nonneg hM]))
        _ = 2 * L * M ^ 2 := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith)]; ring
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact hsub_le.trans hg_sq_le
  have hF_lim : ∀ᵐ t ∂volume.restrict (Ioc 0 T), Tendsto (fun N ↦ F N t) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (tendsto_integral_sq_sub_sineProj hL (hg_mem t (Ioc_subset_Icc_self ht))).congr
      fun N ↦ (hF_eq N t (Ioc_subset_Icc_self ht)).symm
  have htend := tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * L * M ^ 2) hF_meas
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hF_bdd hF_lim
  simp only [MeasureTheory.integral_zero] at htend
  refine htend.congr fun N ↦ ?_
  rw [intervalIntegral.integral_of_le hT]
  exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ hF_eq N t (Ioc_subset_Icc_self ht)

/-- Uniform `L¹([-L, L])` continuity on the compact interval `[0, T]` via `Lp` embedding. -/
theorem uniform_L1_cont_on_Icc {L T : ℝ}
    {v : ℝ → ℝ → ℝ} (hv_int : ∀ t ∈ Icc 0 T, IntegrableOn (fun x ↦ v x t) (Icc (-L) L))
    (hv_cont : ∀ t₀ ∈ Icc 0 T,
      Tendsto (fun t ↦ ∫ x in Icc (-L) L, |v x t - v x t₀|) (𝓝[Icc 0 T] t₀) (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, |t - s| ≤ T / K →
      ∫ x in Icc (-L) L, |v x t - v x s| < η := by
  let μL : Measure ℝ := volume.restrict (Icc (-L) L)
  let Φ : ℝ → Lp ℝ 1 μL := fun t ↦
    if ht : t ∈ Icc 0 T then (hv_int t ht).toL1 (fun x ↦ v x t) else 0
  have hΦ_dist : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      dist (Φ t) (Φ s) = ∫ x in Icc (-L) L, |v x t - v x s| := fun s hs t ht ↦ by
    simp only [Φ, hs, ht, dite_true, dist_eq_norm, L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub ((hv_int t ht).toL1 _) ((hv_int s hs).toL1 _),
      (hv_int t ht).coeFn_toL1, (hv_int s hs).coeFn_toL1] with x hsub h1 h2
    simp only [Pi.sub_apply, Real.norm_eq_abs, hsub, h1, h2]
  have hΦ_cont : ContinuousOn Φ (Icc 0 T) := fun t₀ ht₀ ↦ by
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hδ_mem⟩ := Metric.mem_nhdsWithin_iff.1
      ((Metric.tendsto_nhds.1 (hv_cont t₀ ht₀) ε hε).mono fun t ht ↦ by
        have hnn : 0 ≤ ∫ x in Icc (-L) L, |v x t - v x t₀| :=
          setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _
        simpa [Real.dist_eq, abs_of_nonneg hnn] using ht)
    exact ⟨δ, hδ, fun t ht hdist ↦ (hΦ_dist t₀ ht₀ t ht).symm ▸ hδ_mem ⟨hdist, ht⟩⟩
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hΦ_cont) η hη
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (T / δ)
  refine ⟨max K₀ 1, le_max_right _ _, fun s hs t ht hst ↦ ?_⟩
  have hK_pos : (0 : ℝ) < max K₀ 1 := by
    exact_mod_cast (lt_of_lt_of_le zero_lt_one (le_max_right K₀ 1))
  have hTK : T / (max K₀ 1 : ℕ) < δ := (div_lt_iff₀ hK_pos).2 (by
    simpa [mul_comm] using (div_lt_iff₀ hδ).1 (hK₀.trans_le (by exact_mod_cast le_max_left K₀ 1)))
  rw [← hΦ_dist s hs t ht]
  exact hδ_uc t ht s hs (by simpa [Real.dist_eq] using hst.trans_lt hTK)

/-- Time-integrated Cauchy–Schwarz bound for pointwise `|F t| ≤ √(U t) * √(V t)` on `(0, T)`. -/
theorem abs_integral_le_sqrt_mul_sqrt {T : ℝ} (hT : 0 < T) {F U V : ℝ → ℝ}
    (hF : IntervalIntegrable F volume 0 T)
    (hU : IntervalIntegrable U volume 0 T) (hV : IntervalIntegrable V volume 0 T)
    (hU0 : ∀ t ∈ Ioo 0 T, 0 ≤ U t) (hV0 : ∀ t ∈ Ioo 0 T, 0 ≤ V t)
    (hbd : ∀ t ∈ Ioo 0 T, |F t| ≤ Real.sqrt (U t) * Real.sqrt (V t)) :
    |∫ t in (0 : ℝ)..T, F t| ≤
      Real.sqrt (∫ t in (0 : ℝ)..T, U t) * Real.sqrt (∫ t in (0 : ℝ)..T, V t) := by
  have hUV_meas : AEStronglyMeasurable (fun t ↦ Real.sqrt (U t) * Real.sqrt (V t))
      (volume.restrict (Ioc 0 T)) :=
    (continuous_sqrt.comp_aestronglyMeasurable hU.1.aestronglyMeasurable).mul
      (continuous_sqrt.comp_aestronglyMeasurable hV.1.aestronglyMeasurable)
  have hUV_ii : IntervalIntegrable (fun t ↦ Real.sqrt (U t) * Real.sqrt (V t)) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    refine ((hU.1.abs.add hV.1.abs).div_const 2).mono' hUV_meas (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (Real.sqrt_nonneg _)]
    have hs : ∀ x : ℝ, Real.sqrt x ^ 2 ≤ |x| := fun x ↦ by
      rcases le_total x 0 with h | h
      · rw [Real.sqrt_eq_zero_of_nonpos h]; simp [abs_nonneg]
      · rw [Real.sq_sqrt h]; exact le_abs_self _
    have := hs (U t); have := hs (V t)
    change Real.sqrt (U t) * Real.sqrt (V t) ≤ (|U t| + |V t|) / 2
    nlinarith [sq_nonneg (Real.sqrt (U t) - Real.sqrt (V t))]
  have hne : ({T} : Set ℝ)ᶜ ∈ ae (volume : Measure ℝ) := by
    rw [mem_ae_iff, compl_compl]; exact measure_singleton T
  have h1 : |∫ t in (0 : ℝ)..T, F t| ≤ ∫ t in (0 : ℝ)..T, Real.sqrt (U t) * Real.sqrt (V t) := by
    refine (intervalIntegral.abs_integral_le_integral_abs hT.le).trans ?_
    rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
    refine setIntegral_mono_ae_restrict hF.abs.1 hUV_ii.1 ?_
    change ∀ᵐ t ∂volume.restrict (Ioc 0 T), |F t| ≤ Real.sqrt (U t) * Real.sqrt (V t)
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hne] with t ht hmem
    exact hbd t ⟨hmem.1, lt_of_le_of_ne hmem.2 (by simpa using ht)⟩
  have hae_oo : ∀ᵐ t, t ∈ uIoc 0 T → t ∈ Ioo 0 T := by
    filter_upwards [hne] with t ht hmem
    rw [uIoc_of_le hT.le] at hmem
    exact ⟨hmem.1, lt_of_le_of_ne hmem.2 (by simpa using ht)⟩
  have hae_oo_r : ∀ᵐ t ∂volume.restrict (uIoc 0 T), t ∈ Ioo 0 T := by
    rw [ae_restrict_iff' measurableSet_uIoc]
    exact hae_oo
  have hU_sq : IntervalIntegrable (fun t ↦ Real.sqrt (U t) ^ 2) volume 0 T :=
    hU.congr_ae (hae_oo_r.mono fun t ht ↦ (Real.sq_sqrt (hU0 t ht)).symm)
  have hV_sq : IntervalIntegrable (fun t ↦ Real.sqrt (V t) ^ 2) volume 0 T :=
    hV.congr_ae (hae_oo_r.mono fun t ht ↦ (Real.sq_sqrt (hV0 t ht)).symm)
  have hcs := abs_intervalIntegral_mul_le_sqrt hT.le hU_sq hV_sq hUV_ii
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..T, Real.sqrt (U t) * Real.sqrt (V t) :=
    intervalIntegral.integral_nonneg hT.le fun _ _ ↦ mul_nonneg (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)
  rw [abs_of_nonneg hnn] at hcs
  have hU_eq : ∫ x in (0 : ℝ)..T, Real.sqrt (U x) ^ 2 = ∫ t in (0 : ℝ)..T, U t :=
    intervalIntegral.integral_congr_ae (hae_oo.mono fun t ht hmem ↦ Real.sq_sqrt (hU0 t (ht hmem)))
  have hV_eq : ∫ x in (0 : ℝ)..T, Real.sqrt (V x) ^ 2 = ∫ t in (0 : ℝ)..T, V t :=
    intervalIntegral.integral_congr_ae (hae_oo.mono fun t ht hmem ↦ Real.sq_sqrt (hV0 t (ht hmem)))
  rw [hU_eq, hV_eq] at hcs
  exact h1.trans hcs

/-- Constant-second-factor version of `abs_integral_le_sqrt_mul_sqrt`. -/
theorem abs_integral_le_sqrt_mul_const {T B : ℝ} (hT : 0 < T) (hB : 0 ≤ B) {F U : ℝ → ℝ}
    (hF : IntervalIntegrable F volume 0 T) (hU : IntervalIntegrable U volume 0 T)
    (hU0 : ∀ t ∈ Ioo 0 T, 0 ≤ U t)
    (hbd : ∀ t ∈ Ioo 0 T, |F t| ≤ Real.sqrt (U t) * Real.sqrt B) :
    |∫ t in (0 : ℝ)..T, F t| ≤ Real.sqrt (∫ t in (0 : ℝ)..T, U t) * Real.sqrt (T * B) := by
  have h := abs_integral_le_sqrt_mul_sqrt hT hF hU intervalIntegrable_const hU0
    (fun _ _ ↦ hB) hbd
  rwa [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h

/-- Local `L¹([-L, L])` time-continuity for `w = u₁ - u₂` and `q = Ψ(u₁) - Ψ(u₂)`. -/
theorem tendsto_setIntegral_abs_sub_q {Ψ : ℝ → ℝ} (hΨ : Continuous Ψ)
    {u₁ u₂ : ℝ → ℝ → ℝ} {T L M₁ M₂ CΨ₁ CΨ₂ : ℝ} (hL : 0 < L)
    (hu1_int : ∀ t ∈ Icc 0 T, Integrable (fun x ↦ u₁ x t))
    (hu2_int : ∀ t ∈ Icc 0 T, Integrable (fun x ↦ u₂ x t))
    (hu1_cont : ∀ t₀ ∈ Icc 0 T,
      Tendsto (fun t ↦ ∫ x, |u₁ x t - u₁ x t₀|) (𝓝[Icc 0 T] t₀) (𝓝 0))
    (hu2_cont : ∀ t₀ ∈ Icc 0 T,
      Tendsto (fun t ↦ ∫ x, |u₂ x t - u₂ x t₀|) (𝓝[Icc 0 T] t₀) (𝓝 0))
    (hu1_bdd : ∀ t ∈ Icc 0 T, ∀ᵐ x, |u₁ x t| ≤ M₁)
    (hu2_bdd : ∀ t ∈ Icc 0 T, ∀ᵐ x, |u₂ x t| ≤ M₂)
    (hCΨ₁ : ∀ r, |r| ≤ M₁ → |Ψ r| ≤ CΨ₁) (hCΨ₂ : ∀ r, |r| ≤ M₂ → |Ψ r| ≤ CΨ₂) :
    (∀ t₀ ∈ Icc 0 T, Tendsto (fun t ↦ ∫ x in Icc (-L) L,
        |(u₁ x t - u₂ x t) - (u₁ x t₀ - u₂ x t₀)|) (𝓝[Icc 0 T] t₀) (𝓝 0)) ∧
      (∀ t₀ ∈ Icc 0 T, Tendsto (fun t ↦ ∫ x in Icc (-L) L,
        |(Ψ (u₁ x t) - Ψ (u₂ x t)) - (Ψ (u₁ x t₀) - Ψ (u₂ x t₀))|)
        (𝓝[Icc 0 T] t₀) (𝓝 0)) := by
  refine ⟨fun t₀ ht₀ ↦ squeeze_zero'
    (Eventually.of_forall fun _ ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _)
    (Filter.Eventually.mono self_mem_nhdsWithin fun t ht ↦ ?_)
    ((hu1_cont t₀ ht₀).add (hu2_cont t₀ ht₀) |>.trans_eq (by simp)), fun t₀ ht₀ ↦ ?_⟩
  · refine (setIntegral_le_integral
      (((hu1_int t ht).sub (hu2_int t ht)).sub ((hu1_int t₀ ht₀).sub (hu2_int t₀ ht₀))).abs
      (Eventually.of_forall fun _ ↦ abs_nonneg _)).trans ?_
    have hi1 : Integrable (fun x ↦ |u₁ x t - u₁ x t₀|) volume :=
      ((hu1_int t ht).sub (hu1_int t₀ ht₀)).abs
    have hi2 : Integrable (fun x ↦ |u₂ x t - u₂ x t₀|) volume :=
      ((hu2_int t ht).sub (hu2_int t₀ ht₀)).abs
    have hiw : Integrable (fun x ↦ |(u₁ x t - u₂ x t) - (u₁ x t₀ - u₂ x t₀)|) volume :=
      (((hu1_int t ht).sub (hu2_int t ht)).sub ((hu1_int t₀ ht₀).sub (hu2_int t₀ ht₀))).abs
    exact (integral_mono hiw (hi1.add hi2) fun x ↦ by
      simpa [sub_sub_sub_comm] using abs_sub (u₁ x t - u₁ x t₀) (u₂ x t - u₂ x t₀)).trans_eq
      (MeasureTheory.integral_add hi1 hi2)
  · have hcomp : ∀ (u : ℝ → ℝ → ℝ) (M C : ℝ),
        (∀ t ∈ Icc 0 T, Integrable (fun x ↦ u x t)) →
        (∀ t₀ ∈ Icc 0 T, Tendsto (fun t ↦ ∫ x, |u x t - u x t₀|) (𝓝[Icc 0 T] t₀) (𝓝 0)) →
        (∀ t ∈ Icc 0 T, ∀ᵐ x, |u x t| ≤ M) → (∀ r, |r| ≤ M → |Ψ r| ≤ C) →
        Tendsto (fun t ↦ ∫ x in Icc (-L) L, |Ψ (u x t) - Ψ (u x t₀)|) (𝓝[Icc 0 T] t₀) (𝓝 0) ∧
        (∀ t ∈ Icc 0 T, IntegrableOn (fun x ↦ |Ψ (u x t) - Ψ (u x t₀)|) (Icc (-L) L)) := by
      intro u M C hu_i hu_c hu_b hC
      refine ⟨tendsto_setIntegral_abs_comp_sub hΨ hL
        (Filter.Eventually.mono self_mem_nhdsWithin fun t ht ↦ (hu_i t ht).aestronglyMeasurable)
        (hu_i t₀ ht₀).aestronglyMeasurable
        (Filter.Eventually.mono self_mem_nhdsWithin fun t ht ↦ hu_b t ht) (hu_b t₀ ht₀)
        (squeeze_zero' (Eventually.of_forall fun _ ↦ setIntegral_nonneg measurableSet_Icc
          fun _ _ ↦ abs_nonneg _)
          (Filter.Eventually.mono self_mem_nhdsWithin fun t ht ↦ setIntegral_le_integral
            ((hu_i t ht).sub (hu_i t₀ ht₀)).abs (Eventually.of_forall fun _ ↦ abs_nonneg _))
          (hu_c t₀ ht₀)), fun t ht ↦ ?_⟩
      refine (integrableOn_const (C := 2 * max C 0) (hs := measure_Icc_lt_top.ne)).mono'
        (continuous_abs.comp_aestronglyMeasurable
          ((hΨ.comp_aestronglyMeasurable (hu_i t ht).aestronglyMeasurable).sub
            (hΨ.comp_aestronglyMeasurable (hu_i t₀ ht₀).aestronglyMeasurable))).restrict ?_
      filter_upwards [ae_restrict_of_ae (hu_b t ht),
        ae_restrict_of_ae (hu_b t₀ ht₀)] with x hx1 hx2
      rw [Real.norm_eq_abs, abs_abs]
      exact (abs_sub _ _).trans (by linarith [hC _ hx1, hC _ hx2, le_max_left C 0])
    obtain ⟨h1, hi1⟩ := hcomp u₁ M₁ CΨ₁ hu1_int hu1_cont hu1_bdd hCΨ₁
    obtain ⟨h2, hi2⟩ := hcomp u₂ M₂ CΨ₂ hu2_int hu2_cont hu2_bdd hCΨ₂
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ setIntegral_nonneg measurableSet_Icc
        fun _ _ ↦ abs_nonneg _)
      (Filter.Eventually.mono self_mem_nhdsWithin fun t ht ↦ ?_)
      (by simpa [Icc_def] using h1.add h2)
    have hq_meas : ∀ s ∈ Icc 0 T, AEStronglyMeasurable (fun x ↦ Ψ (u₁ x s) - Ψ (u₂ x s)) volume :=
      fun s hs ↦ (hΨ.comp_aestronglyMeasurable (hu1_int s hs).aestronglyMeasurable).sub
        (hΨ.comp_aestronglyMeasurable (hu2_int s hs).aestronglyMeasurable)
    have hintq : IntegrableOn (fun x ↦ |(Ψ (u₁ x t) - Ψ (u₂ x t)) -
        (Ψ (u₁ x t₀) - Ψ (u₂ x t₀))|) (Icc (-L) L) :=
      (((hi1 t ht).add (hi2 t ht)).mono' (continuous_abs.comp_aestronglyMeasurable
        ((hq_meas t ht).sub (hq_meas t₀ ht₀))).restrict (Eventually.of_forall fun x ↦ by
          simpa [Real.norm_eq_abs, sub_sub_sub_comm] using
            abs_sub (Ψ (u₁ x t) - Ψ (u₁ x t₀)) (Ψ (u₂ x t) - Ψ (u₂ x t₀))))
    rw [← integral_add (hi1 t ht) (hi2 t ht)]
    refine setIntegral_mono_on hintq ((hi1 t ht).add (hi2 t ht)) measurableSet_Icc fun x _ ↦ ?_
    simpa [sub_sub_sub_comm] using abs_sub (Ψ (u₁ x t) - Ψ (u₁ x t₀)) (Ψ (u₂ x t) - Ψ (u₂ x t₀))

/-- Expansion of `∫ x in (-L)..L, a x * (∑ k, ωₖ² vₖ eₖ(x))²` in the sine basis matrix. -/
theorem integral_a_sq_sum_sineBasis {L : ℝ} {N : ℕ} {a : ℝ → ℝ}
    (ha_int : ∀ k j : Fin N,
      IntervalIntegrable (fun x ↦ a x * sineBasis L k x * sineBasis L j x) volume (-L) L)
    (v : Fin N → ℝ) :
    ∫ x in (-L)..L, a x * (∑ k : Fin N, (sineFreq L k) ^ 2 * v k * sineBasis L k x) ^ 2 =
      ∑ j : Fin N, ∑ k : Fin N,
        ((sineFreq L j) ^ 2 * v j * ((sineFreq L k) ^ 2 * v k)) *
        ∫ x in (-L)..L, a x * sineBasis L k x * sineBasis L j x := by
  have hfn : (fun x ↦ a x * (∑ k : Fin N, (sineFreq L k) ^ 2 * v k * sineBasis L k x) ^ 2) =
      fun x ↦ ∑ j : Fin N, ∑ k : Fin N,
        ((sineFreq L j) ^ 2 * v j * ((sineFreq L k) ^ 2 * v k)) *
        (a x * sineBasis L k x * sineBasis L j x) := by
    ext x; simp only [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_; ring
  have hsum_j : ∀ j ∈ (Finset.univ : Finset (Fin N)), IntervalIntegrable
      (fun x ↦ ∑ k : Fin N, ((sineFreq L j) ^ 2 * v j * ((sineFreq L k) ^ 2 * v k)) *
        (a x * sineBasis L k x * sineBasis L j x)) volume (-L) L := fun j _ ↦
    (intervalIntegral_finset_sum
      (f := fun (k : Fin N) x ↦ ((sineFreq L j) ^ 2 * v j * ((sineFreq L k) ^ 2 * v k)) *
        (a x * sineBasis L k x * sineBasis L j x))
      fun k _ ↦ (ha_int k j).const_mul _).1
  rw [hfn, (intervalIntegral_finset_sum hsum_j).2]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(intervalIntegral_finset_sum
    (f := fun (k : Fin N) x ↦ ((sineFreq L j) ^ 2 * v j * ((sineFreq L k) ^ 2 * v k)) *
      (a x * sineBasis L k x * sineBasis L j x))
    fun k _ ↦ (ha_int k j).const_mul _).2]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral.integral_const_mul]

end ParabolicHelpers

/-! ### 2. Piecewise-Constant Stepping, Backward Galerkin ODE, and Mollification Limit -/

section BackwardGalerkin

/-- Uniform `K`-step time-partition index `⌊t K / T⌋` for `t ∈ [0, T)`, and `0` outside. -/
def stepIdx (T : ℝ) (K : ℕ) (t : ℝ) : ℕ :=
  if 0 ≤ t ∧ t < T then Nat.floor (t * K / T) else 0

theorem stepIdx_def (T : ℝ) (K : ℕ) (t : ℝ) :
    stepIdx T K t = if 0 ≤ t ∧ t < T then Nat.floor (t * K / T) else 0 := rfl

/-- Left endpoint `(stepIdx T K t : ℝ) * T / K` of the time subinterval containing `t`. -/
def stepNode (T : ℝ) (K : ℕ) (t : ℝ) : ℝ :=
  (stepIdx T K t : ℝ) * T / K

theorem stepNode_def (T : ℝ) (K : ℕ) (t : ℝ) :
    stepNode T K t = (stepIdx T K t : ℝ) * T / K := rfl

theorem stepIdx_lt {T : ℝ} (hT : 0 < T) {K : ℕ} (hK : 1 ≤ K) (t : ℝ) :
    stepIdx T K t < K := by
  rw [stepIdx_def]
  split_ifs with ht
  · refine (Nat.floor_lt (div_nonneg (mul_nonneg ht.1 (Nat.cast_nonneg _)) hT.le)).2 ?_
    rw [div_lt_iff₀ hT, mul_comm (K : ℝ) T]
    exact mul_lt_mul_of_pos_right ht.2 (by exact_mod_cast hK)
  · exact hK

theorem measurable_stepIdx (T : ℝ) (K : ℕ) : Measurable (stepIdx T K) :=
  Measurable.ite (measurableSet_Ici.inter measurableSet_Iio)
    (Nat.measurable_floor.comp ((measurable_id.mul_const (K : ℝ)).div_const T)) measurable_const

theorem stepNode_dist_le {T : ℝ} (hT : 0 < T) {K : ℕ} (hK : 1 ≤ K)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    |t - stepNode T K t| ≤ T / K := by
  rw [stepNode_def, stepIdx_def]
  simp only [ht.1, ht.2, and_self, ite_true]
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK
  have hnn : 0 ≤ t * K / T := div_nonneg (mul_nonneg ht.1 (Nat.cast_nonneg _)) hT.le
  have h1 : (Nat.floor (t * K / T) : ℝ) * T ≤ t * K := (le_div_iff₀ hT).1 (Nat.floor_le hnn)
  have h2 : t * K < ((Nat.floor (t * K / T) : ℝ) + 1) * T :=
    (div_lt_iff₀ hT).1 (Nat.lt_floor_add_one _)
  have hlo : (Nat.floor (t * K / T) : ℝ) * T / K ≤ t := (div_le_iff₀ hK_pos).2 (by linarith)
  have hhi : t - (Nat.floor (t * K / T) : ℝ) * T / K < T / K := by
    have h2' : t < ((Nat.floor (t * K / T) : ℝ) + 1) * T / K := (lt_div_iff₀ hK_pos).2 (by linarith)
    linarith [show ((Nat.floor (t * K / T) : ℝ) + 1) * T / K =
      (Nat.floor (t * K / T) : ℝ) * T / K + T / K by ring]
  rw [abs_of_nonneg (sub_nonneg.2 hlo)]
  exact hhi.le

/-- Any function matching a finite family of continuous functions `H i` on `(0, T)` according to
`stepIdx T K t` is interval-integrable on `[0, T]`. -/
theorem intervalIntegrable_stepwise {T : ℝ} (hT : 0 < T) {K : ℕ} (hK : 1 ≤ K)
    {H : ℕ → ℝ → ℝ} (hH : ∀ i < K, ContinuousOn (H i) (Icc 0 T))
    {F : ℝ → ℝ} (hF : ∀ t ∈ Ioo 0 T, F t = H (stepIdx T K t) t) :
    IntervalIntegrable F volume 0 T := by
  let G : ℝ → ℝ := ∑ i ∈ Finset.range K, fun t ↦
    if t ∈ Ioo 0 T ∧ stepIdx T K t = i then H i t else 0
  have hG_eq : ∀ t, G t = ∑ i ∈ Finset.range K,
      if t ∈ Ioo 0 T ∧ stepIdx T K t = i then H i t else 0 := fun t ↦ by simp [G]
  have hG_meas : AEStronglyMeasurable G (volume.restrict (Ioc 0 T)) := by
    refine Finset.aestronglyMeasurable_sum (Finset.range K) fun i hi ↦ ?_
    have hiK : i < K := Finset.mem_range.1 hi
    have hset : MeasurableSet {t : ℝ | t ∈ Ioo 0 T ∧ stepIdx T K t = i} :=
      measurableSet_Ioo.inter ((measurable_stepIdx T K) (measurableSet_singleton i))
    have hHm : AEStronglyMeasurable (H i) (volume.restrict (Ioc 0 T)) :=
      ((hH i hiK).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    exact (hHm.indicator hset).congr ((ae_restrict_mem measurableSet_Ioc).mono fun t _ ↦ by
      rw [Set.indicator_apply]
      by_cases ht : t ∈ Ioo 0 T ∧ stepIdx T K t = i
      · simp only [Set.mem_ofPred_eq, ht]
      · simp only [Set.mem_ofPred_eq, ht, ite_false])
  let B : ℕ → ℝ := fun i ↦ if hi : i < K then
    (isCompact_Icc.exists_bound_of_continuousOn (hH i hi)).choose else 0
  let C : ℝ := ∑ i ∈ Finset.range K, max (B i) 0
  have hC : ∀ i < K, ∀ t ∈ Icc 0 T, |H i t| ≤ C := fun i hi t ht ↦ by
    have hBi : |H i t| ≤ B i := by
      simp only [B, hi, dite_true]
      simpa only [Real.norm_eq_abs] using
        (isCompact_Icc.exists_bound_of_continuousOn (hH i hi)).choose_spec t ht
    exact (hBi.trans (le_max_left _ _)).trans
      (Finset.single_le_sum (f := fun j ↦ max (B j) 0) (fun _ _ ↦ le_max_right _ _)
        (Finset.mem_range.2 hi))
  have hG_val : ∀ t ∈ Ioo 0 T, G t = H (stepIdx T K t) t := fun t ht_oo ↦ by
    rw [hG_eq, Finset.sum_eq_single (stepIdx T K t)]
    · simp [ht_oo]
    · intro i _ hi
      simp [hi.symm]
    · intro hmem
      exact (hmem (Finset.mem_range.2 (stepIdx_lt hT hK t))).elim
  have hG_int : IntegrableOn G (Ioc 0 T) := by
    refine (integrableOn_const (C := C) (hs := measure_Ioc_lt_top.ne)).mono' hG_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    by_cases ht_oo : t ∈ Ioo 0 T
    · have hlt : stepIdx T K t < K := stepIdx_lt hT hK t
      rw [Real.norm_eq_abs, hG_val t ht_oo]
      exact hC (stepIdx T K t) hlt t (Ioo_subset_Icc_self ht_oo)
    · have hG0 : G t = 0 := by rw [hG_eq]; simp [ht_oo]
      rw [Real.norm_eq_abs, hG0, abs_zero]
      exact (abs_nonneg _).trans (hC 0 hK 0 ⟨le_rfl, hT.le⟩)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
  refine hG_int.congr ?_
  change ∀ᵐ t ∂volume.restrict (Ioc 0 T), G t = F t
  have hne : ({T} : Set ℝ)ᶜ ∈ ae (volume : Measure ℝ) := by
    rw [mem_ae_iff, compl_compl]; exact measure_singleton T
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [hne] with t ht ht_ioc
  have ht_oo : t ∈ Ioo 0 T := ⟨ht_ioc.1, lt_of_le_of_ne ht_ioc.2 (by simpa using ht)⟩
  rw [hG_val t ht_oo, hF t ht_oo]

/-- Existence, `L^∞` bounds, and discrete `H¹` energy identity for the backward time-frozen
Fourier–sine Galerkin ODE on `[0, T]` with terminal datum `θ_hat`. -/
theorem exists_backward_galerkin_ode {L T ε A : ℝ} (hL : 0 < L) (hT : 0 < T)
    (hε : 0 < ε) (N : ℕ) {K : ℕ} (hK : 1 ≤ K) {a_step : ℕ → ℝ → ℝ}
    (ha_meas : ∀ i, AEStronglyMeasurable (a_step i) (volume.restrict (Ioc (-L) L)))
    (ha_lo : ∀ i, ∀ᵐ x ∂volume.restrict (Ioc (-L) L), ε ≤ a_step i x)
    (ha_hi : ∀ i, ∀ᵐ x ∂volume.restrict (Ioc (-L) L), a_step i x ≤ A)
    (θ_hat : Fin N → ℝ) :
    ∃ (c dc : ℝ → (Fin N → ℝ)), Continuous c ∧ c T = θ_hat ∧
      (∀ t, c t = c 0 + ∫ s in (0 : ℝ)..t, dc s) ∧
      (∀ t ∈ Ioo 0 T, ∀ j : Fin N, dc t j =
        ∑ k : Fin N, (sineFreq L k) ^ 2 *
          (∫ x in (-L)..L, a_step (stepIdx T K t) x * sineBasis L k x * sineBasis L j x) *
          c t k) ∧
      (∃ Bc ≥ 0, ∀ t, ‖c t‖ ≤ Bc) ∧
      (∃ Bdc ≥ 0, ∀ t, ‖dc t‖ ≤ Bdc) ∧ AEStronglyMeasurable dc volume ∧
      ∀ t ∈ Icc 0 T, ∑ j : Fin N, (sineFreq L j) ^ 2 * c t j ^ 2 +
        2 * ∫ s in t..T, ∫ x in (-L)..L, a_step (stepIdx T K s) x *
          (∑ k : Fin N, (sineFreq L k) ^ 2 * c s k * sineBasis L k x) ^ 2 =
        ∑ j : Fin N, (sineFreq L j) ^ 2 * θ_hat j ^ 2 := by
  classical
  have hA : 0 ≤ A := by
    have hne : volume.restrict (Ioc (-L) L) ≠ 0 := by simp [Measure.restrict_eq_zero, hL]
    have : (ae (volume.restrict (Ioc (-L) L))).NeBot := ae_neBot.2 hne
    obtain ⟨x, hx⟩ := ((ha_lo 0).and (ha_hi 0)).exists
    linarith [hx.1, hx.2]
  have ha_int : ∀ i k j : ℕ, IntervalIntegrable
      (fun x ↦ a_step i x * sineBasis L k x * sineBasis L j x) volume (-L) L := fun i k j ↦ by
    obtain ⟨Ck, hCk0, hCk⟩ := continuous_abs_le_on_Ioc (continuous_sineBasis L k) L
    obtain ⟨Cj, hCj0, hCj⟩ := continuous_abs_le_on_Ioc (continuous_sineBasis L j) L
    refine intervalIntegrable_of_ae_abs_le (C := A * Ck * Cj) (by linarith)
      (((ha_meas i).mul (continuous_sineBasis L k).aestronglyMeasurable.restrict).mul
        (continuous_sineBasis L j).aestronglyMeasurable.restrict) ?_
    filter_upwards [ha_lo i, ha_hi i, ae_restrict_mem measurableSet_Ioc] with x hlo hhi hx
    rw [abs_mul, abs_mul, abs_of_nonneg (le_trans hε.le hlo)]
    exact mul_le_mul (mul_le_mul hhi (hCk x hx) (abs_nonneg _) hA) (hCj x hx)
      (abs_nonneg _) (mul_nonneg hA hCk0)
  let M_of : ℕ → (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) := fun i ↦
    ({ toFun := fun v j ↦ ∑ k : Fin N, (sineFreq L k) ^ 2 *
        (∫ x in (-L)..L, a_step i x * sineBasis L k x * sineBasis L j x) * v k
       map_add' := fun u v ↦ by ext j; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
       map_smul' := fun r v ↦ by
         ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
         exact Finset.sum_congr rfl fun k _ ↦ by ring } :
      (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ)).toContinuousLinearMap
  let B_op : ℝ := ∑ i ∈ Finset.range K, ‖M_of i‖
  let Mb : ℝ → (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) := fun s ↦ -M_of (stepIdx T K (T - s))
  have hMb_meas : AEStronglyMeasurable Mb (volume.restrict (Ioo 0 T)) := by
    have hfin : Mb = ∑ i ∈ Finset.range K, fun s ↦
        if stepIdx T K (T - s) = i then (-M_of i) else 0 := by
      ext s v j
      rw [Finset.sum_apply, FunLike.coe_sum, Finset.sum_apply]
      rw [Finset.sum_eq_single (stepIdx T K (T - s))]
      · simp [Mb]
      · intro i _ hi
        simp [hi.symm]
      · intro hmem
        exact (hmem (Finset.mem_range.2 (stepIdx_lt hT hK (T - s)))).elim
    rw [hfin]
    refine Finset.aestronglyMeasurable_sum (Finset.range K) fun i _ ↦ ?_
    have hset : MeasurableSet {s : ℝ | stepIdx T K (T - s) = i} :=
      ((measurable_stepIdx T K).comp (measurable_const.sub measurable_id))
        (measurableSet_singleton i)
    exact ((aestronglyMeasurable_const (b := -M_of i).indicator hset).congr
      (Eventually.of_forall fun s ↦ by
        by_cases hs : stepIdx T K (T - s) = i <;> simp [hs])).restrict
  have hMb_bdd : ∀ᵐ s ∂volume.restrict (Ioo 0 T), ‖Mb s‖ ≤ B_op :=
    Eventually.of_forall fun s ↦ by
      simp only [Mb, norm_neg]
      exact Finset.single_le_sum (f := fun i ↦ ‖M_of i‖) (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_range.2 (stepIdx_lt hT hK (T - s)))
  obtain ⟨y, hy_cont, hy0, hy_eq⟩ := TauCeti.exists_continuousOn_eq_forall_mem_Icc_eq_picard
    (a := (0 : ℝ)) (b := T) (F := fun _ ↦ (0 : Fin N → ℝ)) hMb_meas hMb_bdd
    integrableOn_zero θ_hat
  let c : ℝ → (Fin N → ℝ) := fun t ↦ y (max 0 (min T (T - t)))
  let dc : ℝ → (Fin N → ℝ) := fun t ↦ if t ∈ Ioo 0 T then M_of (stepIdx T K t) (c t) else 0
  have hc_cont : Continuous c :=
    hy_cont.comp_continuous
      (continuous_const.max (continuous_const.min (continuous_const.sub continuous_id)))
      fun t ↦ ⟨le_max_left _ _, max_le hT.le (min_le_left _ _)⟩
  have hc_T : c T = θ_hat := by simp [c, hT.le, hy0]
  have hdc_meas : AEStronglyMeasurable dc volume := by
    have hfin : dc = fun t ↦ ∑ i ∈ Finset.range K,
        if t ∈ Ioo 0 T ∧ stepIdx T K t = i then M_of i (c t) else 0 := by
      ext t j
      rw [Finset.sum_apply]
      by_cases ht : t ∈ Ioo 0 T
      · have hlt := Finset.mem_range.2 (stepIdx_lt hT hK t)
        simp only [dc, ht, ite_true]
        rw [Finset.sum_eq_single (stepIdx T K t)]
        · simp
        · intro i _ hi; simp [hi.symm]
        · intro hmem; exact (hmem hlt).elim
      · simp only [dc, ht, ite_false]
        rw [Finset.sum_eq_zero fun i _ ↦ by
          have : ¬(t ∈ Ioo 0 T ∧ stepIdx T K t = i) := fun h ↦ ht h.1
          simp]
        simp only [Pi.zero_apply]
    rw [hfin]
    refine Finset.aestronglyMeasurable_fun_sum (Finset.range K) fun i _ ↦ ?_
    have hset : MeasurableSet {t : ℝ | t ∈ Ioo 0 T ∧ stepIdx T K t = i} :=
      measurableSet_Ioo.inter ((measurable_stepIdx T K) (measurableSet_singleton i))
    exact (((M_of i).continuous.comp hc_cont).aestronglyMeasurable.indicator hset).congr
      (Eventually.of_forall fun t ↦ by
        rw [Set.indicator_apply]
        dsimp only [Function.comp_apply]
        by_cases ht : t ∈ Ioo 0 T ∧ stepIdx T K t = i
        · simp only [Set.mem_ofPred_eq, ht]
        · simp only [Set.mem_ofPred_eq, ht, ite_false])
  obtain ⟨Bc, hBc⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc_cont.continuousOn (s := Icc 0 T))
  have hdc_bdd : ∀ t, ‖dc t‖ ≤ B_op * max Bc 0 := fun t ↦ by
    by_cases ht : t ∈ Ioo 0 T
    · simp only [dc, ht, ite_true]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
        (Finset.single_le_sum (f := fun i ↦ ‖M_of i‖) (fun _ _ ↦ norm_nonneg _)
          (Finset.mem_range.2 (stepIdx_lt hT hK t)))
        ((hBc t (Ioo_subset_Icc_self ht)).trans (le_max_left _ _))
        (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
    · simp only [dc, ht, ite_false, norm_zero]
      exact mul_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (le_max_right _ _)
  have hdc_ii : ∀ a b : ℝ, IntervalIntegrable dc volume a b := fun a b ↦ by
    rw [intervalIntegrable_iff]
    exact (integrableOn_const (C := B_op * max Bc 0)
      (hs := (measure_mono Set.uIoc_subset_uIcc |>.trans_lt
        isCompact_uIcc.measure_lt_top).ne)).mono'
      hdc_meas.restrict (Eventually.of_forall fun t ↦ hdc_bdd t)
  have hc_int_Icc : ∀ t ∈ Icc 0 T, c t = θ_hat - ∫ s in t..T, dc s := fun t ht ↦ by
    have hTt : T - t ∈ Icc 0 T := ⟨sub_nonneg.2 ht.2, by linarith [ht.1]⟩
    have hy_t := hy_eq (T - t) hTt
    simp only [ODE.picard_apply, add_zero] at hy_t
    have hc_eq : c t = y (T - t) := by
      simp only [c, min_eq_right (by linarith [ht.1] : T - t ≤ T),
        max_eq_right (sub_nonneg.2 ht.2)]
    rw [hc_eq, hy_t]
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun u ↦ Mb (T - u) (y (T - u))) T (a := 0) (b := T - t)
    simp only [sub_zero, sub_sub_cancel] at hcomp
    have hcongr : ∫ u in t..T, Mb (T - u) (y (T - u)) = -∫ u in t..T, dc u := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ({t, T} : Set ℝ)ᶜ ∈ ae (volume : Measure ℝ) := by
        rw [mem_ae_iff, compl_compl]; exact (Set.toFinite {t, T}).measure_zero _
      filter_upwards [hne] with u hu hu_mem
      rw [uIoc_of_le ht.2] at hu_mem
      have hu_Ioo : u ∈ Ioo 0 T := ⟨ht.1.trans_lt hu_mem.1, lt_of_le_of_ne hu_mem.2 fun hEq ↦
        hu (by simp [hEq])⟩
      have hu_Icc : u ∈ Icc 0 T := Ioo_subset_Icc_self hu_Ioo
      have hc_u : c u = y (T - u) := by
        simp only [c, min_eq_right (by linarith [hu_Icc.1] : T - u ≤ T),
          max_eq_right (sub_nonneg.2 hu_Icc.2)]
      simp [Mb, dc, hu_Ioo.1, hu_Ioo.2, hc_u]
    rw [hcomp, hcongr, sub_eq_add_neg]
  have hc_eq_all : ∀ t, c t = c 0 + ∫ s in (0 : ℝ)..t, dc s := fun t ↦ by
    have h0 := hc_int_Icc 0 ⟨le_rfl, hT.le⟩
    rcases le_total t 0 with ht0 | ht0
    · have hct : c t = c 0 := by
        simp only [c, sub_zero, min_self, max_eq_right hT.le, min_eq_left (by linarith : T ≤ T - t)]
      have hz : ∫ s in (0 : ℝ)..t, dc s = 0 := by
        rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le ht0, neg_eq_zero]
        exact setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
          simp [dc, show ¬(0 < s ∧ s < T) from fun h ↦ by linarith [hs.2, h.1]]
      rw [hct, hz, add_zero]
    · rcases le_total t T with htT | htT
      · have hmem : t ∈ uIcc 0 T := by rw [uIcc_of_le hT.le]; exact ⟨ht0, htT⟩
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          ((hdc_ii 0 T).mono_set (uIcc_subset_uIcc_left hmem))
          ((hdc_ii 0 T).mono_set (uIcc_subset_uIcc_right hmem))
        rw [hc_int_Icc t ⟨ht0, htT⟩, h0, ← hsplit]; abel
      · have hct : c t = θ_hat := by
          simp only [c, min_eq_right (by linarith : T - t ≤ T), max_eq_left (sub_nonpos.2 htT), hy0]
        have htail : ∫ s in T..t, dc s = 0 := by
          rw [intervalIntegral.integral_of_le htT]
          exact setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
            simp [dc, show ¬(0 < s ∧ s < T) from fun h ↦ by linarith [hs.1, h.2]]
        have hsplit := intervalIntegral.integral_add_adjacent_intervals (hdc_ii 0 T) (hdc_ii T t)
        rw [hct]
        rw [htail, add_zero] at hsplit
        rw [h0, hsplit]; abel
  have h_energy : ∀ t ∈ Icc 0 T, ∑ j : Fin N, (sineFreq L j) ^ 2 * c t j ^ 2 +
      2 * ∫ s in t..T, ∫ x in (-L)..L, a_step (stepIdx T K s) x *
        (∑ k : Fin N, (sineFreq L k) ^ 2 * c s k * sineBasis L k x) ^ 2 =
      ∑ j : Fin N, (sineFreq L j) ^ 2 * θ_hat j ^ 2 := fun t ht ↦ by
    let Q : (Fin N → ℝ) → ℝ := fun v ↦ ∑ j : Fin N, (sineFreq L j) ^ 2 * v j ^ 2
    have hQ_cd : ContDiff ℝ 1 Q := ContDiff.sum fun j _ ↦
      contDiff_const.mul
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j).contDiff.pow 2)
    have hQ_fderiv : ∀ v w : Fin N → ℝ,
        fderiv ℝ Q v w = ∑ j : Fin N, 2 * (sineFreq L j) ^ 2 * v j * w j := fun v w ↦ by
      have hfd : HasFDerivAt Q
          (∑ j : Fin N, (2 * (sineFreq L j) ^ 2 * v j) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j) v := by
        refine HasFDerivAt.fun_sum fun j _ ↦ ?_
        have hpj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j).hasFDerivAt
          (x := v)
        rw [show (2 * (sineFreq L j) ^ 2 * v j) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j =
            (sineFreq L j) ^ 2 • (2 • ContinuousLinearMap.proj (R := ℝ)
              (φ := fun _ : Fin N ↦ ℝ) j v ^ (2 - 1)) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j from by
          ext u
          simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
          ring]
        exact (hpj.pow 2).const_mul ((sineFreq L j) ^ 2)
      rw [hfd.fderiv]
      simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    have hc_ac : AbsolutelyContinuousOnInterval c t T := by
      have hconst := (LipschitzWith.const (c t)).lipschitzOnWith.absolutelyContinuousOnInterval
        (a := t) (b := T)
      exact (hconst.add ((hdc_ii t T).absolutelyContinuousOnInterval_intervalIntegral'
        (c := t) left_mem_uIcc)).congr fun s _ ↦ by
          have hadd := intervalIntegral.integral_add_adjacent_intervals (hdc_ii 0 t) (hdc_ii t s)
          simp only [Pi.add_apply]
          rw [hc_eq_all s, hc_eq_all t, ← hadd, add_assoc]
    have hc_der : ∀ᵐ s, s ∈ uIoc t T → HasDerivAt c (dc s) s := by
      filter_upwards [(hdc_ii t T).ae_hasDerivAt_integral] with s hs hs_mem
      have hadd := (hasDerivAt_const s (c t)).add (hs (uIoc_subset_uIcc hs_mem) t left_mem_uIcc)
      rw [zero_add] at hadd
      refine hadd.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)
      have hsp := intervalIntegral.integral_add_adjacent_intervals (hdc_ii 0 t) (hdc_ii t u)
      simp only [Pi.add_apply]
      rw [hc_eq_all u, hc_eq_all t, ← hsp, add_assoc]
    have hftc := hc_ac.integral_fderiv_apply_eq_sub hc_der hQ_cd
    rw [hc_T] at hftc
    have h2_eq : ∫ s in t..T, fderiv ℝ Q (c s) (dc s) =
        2 * ∫ s in t..T, ∫ x in (-L)..L, a_step (stepIdx T K s) x *
          (∑ k : Fin N, (sineFreq L k) ^ 2 * c s k * sineBasis L k x) ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ({t, T} : Set ℝ)ᶜ ∈ ae (volume : Measure ℝ) := by
        rw [mem_ae_iff, compl_compl]; exact (Set.toFinite {t, T}).measure_zero _
      filter_upwards [hne] with s hs hs_mem
      rw [uIoc_of_le ht.2] at hs_mem
      have hs_Ioo : s ∈ Ioo 0 T := ⟨ht.1.trans_lt hs_mem.1, lt_of_le_of_ne hs_mem.2 fun hEq ↦
        hs (by simp [hEq])⟩
      rw [hQ_fderiv (c s) (dc s)]
      simp only [dc, hs_Ioo, ite_true, M_of, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk]
      rw [integral_a_sq_sum_sineBasis (fun k j ↦ ha_int (stepIdx T K s) k j) (c s),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h2_eq] at hftc
    dsimp only [Q] at hftc
    linarith
  have hc_bdd : ∀ t, ‖c t‖ ≤ max Bc 0 := fun t ↦ by
    set u : ℝ := max 0 (min T (T - t))
    have hu : u ∈ Icc 0 T := ⟨le_max_left _ _, max_le hT.le (min_le_left _ _)⟩
    have hTs : T - u ∈ Icc 0 T := ⟨sub_nonneg.2 hu.2, by linarith [hu.1]⟩
    rw [show c t = c (T - u) by simp only [c, u, sub_sub_cancel, min_eq_right hu.2,
      max_eq_right hu.1]]
    exact (hBc (T - u) hTs).trans (le_max_left _ _)
  refine ⟨c, dc, hc_cont, hc_T, hc_eq_all, fun t ht j ↦ ?_,
    ⟨max Bc 0, le_max_right _ _, hc_bdd⟩, ⟨B_op * max Bc 0, by positivity, hdc_bdd⟩,
    hdc_meas, h_energy⟩
  simp only [dc, ht, ite_true, M_of, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk]

/-- Time-mollification duality identity for distributional solutions `u₁, u₂` tested against a
cutoff Fourier–sine Galerkin function with coefficients `c`, `dc`. -/
theorem mollify_galerkin_and_pass_limit {Ψ : ℝ → ℝ} (hΨ : Continuous Ψ)
    {u₀ : ℝ → ℝ} {u₁ u₂ : ℝ → ℝ → ℝ} {T R : ℝ} (hT : 0 < T) (hR : 0 < R)
    (hsol₁ : IsDistributionalFiltrationSol1D Ψ u₀ u₁ T)
    (hsol₂ : IsDistributionalFiltrationSol1D Ψ u₀ u₂ T)
    (N : ℕ) {c dc : ℝ → (Fin N → ℝ)} (hc_cont : Continuous c)
    (hc_int : ∀ t, c t = c 0 + ∫ s in (0 : ℝ)..t, dc s)
    {Bc Bdc : ℝ} (hBc0 : 0 ≤ Bc) (hc_bdd : ∀ t, ‖c t‖ ≤ Bc)
    (hBdc0 : 0 ≤ Bdc) (hdc_bdd : ∀ t, ‖dc t‖ ≤ Bdc)
    (hdc_meas : AEStronglyMeasurable dc volume)
    (θ : ℝ → ℝ)
    (hc_T : ∀ k : Fin N, c T k = ∫ x in (-(2 * R))..(2 * R), θ x * sineBasis (2 * R) k x) :
    ∫ x in (-(2 * R))..(2 * R),
        (smoothCutoff R x * (u₁ x T - u₂ x T)) * sineProj (2 * R) N θ x =
      ∫ t in (0 : ℝ)..T,
        ((∑ k : Fin N, dc t k * ∫ x in (-(2 * R))..(2 * R),
            (smoothCutoff R x * (u₁ x t - u₂ x t)) * sineBasis (2 * R) k x) +
          ∑ k : Fin N, c t k * ∫ x in (-(2 * R))..(2 * R),
            (Ψ (u₁ x t) - Ψ (u₂ x t)) *
              deriv (deriv (fun y ↦ smoothCutoff R y * sineBasis (2 * R) k y)) x) := by
  classical
  set L : ℝ := 2 * R
  have hL : 0 < L := by positivity
  rcases hsol₁ with ⟨hu1_int, hu1_cont, ⟨M₁, hu1_bdd⟩, heq₁⟩
  rcases hsol₂ with ⟨hu2_int, hu2_cont, ⟨M₂, hu2_bdd⟩, heq₂⟩
  have hsol₁' : IsDistributionalFiltrationSol1D Ψ u₀ u₁ T :=
    ⟨hu1_int, hu1_cont, ⟨M₁, hu1_bdd⟩, heq₁⟩
  have hsol₂' : IsDistributionalFiltrationSol1D Ψ u₀ u₂ T :=
    ⟨hu2_int, hu2_cont, ⟨M₂, hu2_bdd⟩, heq₂⟩
  let w : ℝ → ℝ → ℝ := fun x t ↦ u₁ x t - u₂ x t
  let q : ℝ → ℝ → ℝ := fun x t ↦ Ψ (u₁ x t) - Ψ (u₂ x t)
  have hw_int : ∀ t ∈ Icc 0 T, Integrable (fun x ↦ w x t) := fun t ht ↦
    (hu1_int t ht).sub (hu2_int t ht)
  have hq_meas : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (fun x ↦ q x t) volume := fun t ht ↦
    (hΨ.comp_aestronglyMeasurable (hu1_int t ht).aestronglyMeasurable).sub
      (hΨ.comp_aestronglyMeasurable (hu2_int t ht).aestronglyMeasurable)
  obtain ⟨CΨ₁, hCΨ₁0, hCΨ₁⟩ := exists_abs_bound_on_Icc hΨ M₁
  obtain ⟨CΨ₂, hCΨ₂0, hCΨ₂⟩ := exists_abs_bound_on_Icc hΨ M₂
  have hq_bdd : ∀ t ∈ Icc 0 T, ∀ᵐ x, |q x t| ≤ CΨ₁ + CΨ₂ := fun t ht ↦ by
    filter_upwards [hu1_bdd t ht, hu2_bdd t ht] with x hx1 hx2
    exact (abs_sub _ _).trans (add_le_add (hCΨ₁ _ hx1) (hCΨ₂ _ hx2))
  obtain ⟨hw_cont_loc, hq_cont_loc⟩ := tendsto_setIntegral_abs_sub_q hΨ hL hu1_int hu2_int
    hu1_cont hu2_cont hu1_bdd hu2_bdd hCΨ₁ hCΨ₂
  let ρ : ℕ → ContDiffBump (0 : ℝ) := fun m ↦ ContDiffBump.shrinking zero_lt_one m
  let c_m : ℕ → Fin N → ℝ → ℝ := fun m k ↦
    (ρ m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun t ↦ c t k)
  let dc_m : ℕ → Fin N → ℝ → ℝ := fun m k ↦
    (ρ m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun t ↦ dc t k)
  have hdc_ii : ∀ a b : ℝ, IntervalIntegrable dc volume a b := fun a b ↦ by
    rw [intervalIntegrable_iff]
    exact (integrableOn_const (C := Bdc)
      (hs := (measure_mono Set.uIoc_subset_uIcc |>.trans_lt
        isCompact_uIcc.measure_lt_top).ne)).mono'
      hdc_meas.restrict (Eventually.of_forall fun t ↦ hdc_bdd t)
  have hc_m_cd : ∀ m k, ContDiff ℝ ∞ (c_m m k) := fun m k ↦
    (ρ m).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (ρ m).contDiff_normed ((continuous_apply k).comp hc_cont).locallyIntegrable
  have hdc_loc_int : ∀ k : Fin N, LocallyIntegrable (fun t ↦ dc t k) volume := fun k ↦
    locallyIntegrable_iff.2 fun K hK ↦
      (integrableOn_const (C := Bdc) (hs := hK.measure_lt_top.ne)).mono'
        ((continuous_apply k).comp_aestronglyMeasurable hdc_meas).restrict
        (Eventually.of_forall fun t ↦ by
          simpa [Real.norm_eq_abs] using (norm_le_pi_norm (dc t) k).trans (hdc_bdd t))
  have hc_m_deriv : ∀ m k t, deriv (c_m m k) t = dc_m m k t := fun m k t ↦ by
    have hloc : LocallyIntegrable (fun s ↦ c s k) (volume : Measure ℝ) :=
      ((continuous_apply k).comp hc_cont).locallyIntegrable
    have h1 := ((ρ m).hasCompactSupport_normed (μ := (volume : Measure ℝ)))
      |>.hasDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (ρ m).contDiff_normed hloc t |>.deriv
    rw [h1]
    have h_rOut_le : (ρ m).rOut ≤ 1 := by
      rw [ContDiffBump.rOut_shrinking]
      exact div_le_self zero_le_one (by linarith : (1 : ℝ) ≤ (m : ℝ) + 1)
    have hsupp_ρ : ∀ y, (2 : ℝ) ≤ |y| → (ρ m).normed volume y = 0 := fun y hy ↦ by
      by_contra hne
      have hy' : y ∈ tsupport ((ρ m).normed volume) := subset_closure hne
      rw [(ρ m).tsupport_normed_eq, Metric.mem_closedBall, Real.dist_eq, sub_zero] at hy'
      linarith
    have hsupp_dρ : ∀ y, (2 : ℝ) ≤ |y| → deriv ((ρ m).normed volume) y = 0 := fun y hy ↦ by
      have hnhds : (ρ m).normed volume =ᶠ[𝓝 y] 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds
          (by linarith : (1 : ℝ) < |y|)] with z hz
        by_contra hne
        have hz' : z ∈ tsupport ((ρ m).normed volume) := subset_closure hne
        rw [(ρ m).tsupport_normed_eq, Metric.mem_closedBall, Real.dist_eq, sub_zero] at hz'
        linarith
      simpa [deriv_const] using hnhds.deriv_eq
    have hconv_Icc : ∀ (f g : ℝ → ℝ), (∀ y, (2 : ℝ) ≤ |y| → f y = 0) →
        (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) t = ∫ y in (-2 : ℝ)..2, f y * g (t - y) :=
      fun f g hf ↦ by
        simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
        rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc,
          ← MeasureTheory.integral_indicator measurableSet_Icc]
        refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        by_cases hy : y ∈ Icc (-2 : ℝ) 2
        · rw [Set.indicator_of_mem hy]
        · rw [Set.indicator_of_notMem hy]
          rw [mem_Icc, not_and_or, not_le, not_le] at hy
          rcases hy with hy | hy
          · dsimp only; rw [hf y (le_trans (by linarith) (neg_le_abs y)), zero_mul]
          · dsimp only; rw [hf y (le_trans (by linarith) (le_abs_self y)), zero_mul]
    have hdc_k_ii : ∀ a b : ℝ, IntervalIntegrable (fun s ↦ dc s k) volume a b := fun a b ↦ by
      rw [intervalIntegrable_iff]
      exact (integrableOn_const (C := Bdc)
        (hs := (measure_mono Set.uIoc_subset_uIcc |>.trans_lt
          isCompact_uIcc.measure_lt_top).ne)).mono'
        ((continuous_apply k).comp_aestronglyMeasurable hdc_meas).restrict
        (Eventually.of_forall fun s ↦ by
          simpa [Real.norm_eq_abs] using (norm_le_pi_norm (dc s) k).trans (hdc_bdd s))
    have hproj_int : ∀ a, c a k = c 0 k + ∫ s in (0 : ℝ)..a, dc s k := fun a ↦ by
      have hproj := congrArg (fun v : Fin N → ℝ ↦ v k) (hc_int a)
      have hcomm :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) k).intervalIntegral_comp_comm
          (hdc_ii 0 a)
      simp only [ContinuousLinearMap.proj_apply] at hcomm
      rw [Pi.add_apply] at hproj
      rw [hproj, ← hcomm]
    have hρ_ac : AbsolutelyContinuousOnInterval ((ρ m).normed volume) (-2) 2 :=
      ((ρ m).contDiff_normed.of_le (n := 1) le_rfl).contDiffOn.absolutelyContinuousOnInterval
    have hc_sub_ii : IntervalIntegrable (fun u ↦ -dc (t - u) k) volume (-2) 2 := by
      have h := ((hdc_k_ii (t - 2) (t - (-2))).comp_sub_left t).neg
      rw [sub_sub_cancel, sub_sub_cancel] at h
      exact h.symm
    have hc_sub_eq : ∀ z, c (t - z) k = c (t - (-2)) k + ∫ u in (-2 : ℝ)..z, (-dc (t - u) k) :=
      fun z ↦ by
        have hadd := intervalIntegral.integral_add_adjacent_intervals (hdc_k_ii 0 (t - (-2)))
          (hdc_k_ii (t - (-2)) (t - z))
        have hcomp_z := intervalIntegral.integral_comp_sub_left
          (fun s ↦ dc s k) t (a := -2) (b := z)
        rw [intervalIntegral.integral_neg, hcomp_z, intervalIntegral.integral_symm]
        linarith [hproj_int (t - z), hproj_int (t - (-2))]
    have hae_sub : ∀ᵐ y, y ∈ uIoc (-2 : ℝ) 2 →
        HasDerivAt (fun z ↦ c (t - z) k) (-dc (t - y) k) y := by
      filter_upwards [hc_sub_ii.ae_hasDerivAt_integral] with y hy hy_mem
      have hadd := (hasDerivAt_const y (c (t - (-2)) k)).add
        (hy (uIoc_subset_uIcc hy_mem) (-2) left_mem_uIcc)
      rw [zero_add] at hadd
      exact hadd.congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ by dsimp only; rw [Pi.add_apply, ← hc_sub_eq z])
    have hc_ac : AbsolutelyContinuousOnInterval (fun z ↦ c (t - z) k) (-2) 2 :=
      ((LipschitzWith.const (c (t - (-2)) k)).lipschitzOnWith.absolutelyContinuousOnInterval.add
        (hc_sub_ii.absolutelyContinuousOnInterval_intervalIntegral' (c := -2) (by simp))).congr
        fun z _ ↦ by rw [Pi.add_apply, ← hc_sub_eq z]
    have hibp := hρ_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hc_ac
      (Eventually.of_forall fun y _ ↦
        (((ρ m).contDiff_normed (n := 1)).differentiable (by simp) y).hasDerivAt) hae_sub
    rw [hsupp_ρ 2 (by norm_num), hsupp_ρ (-2) (by norm_num), zero_mul, zero_mul, sub_self,
      zero_sub] at hibp
    rw [hconv_Icc _ _ hsupp_dρ]
    dsimp only [dc_m]
    rw [hconv_Icc _ _ hsupp_ρ]
    have hneg_eq : ∫ y in (-2 : ℝ)..2, (ρ m).normed volume y * (-dc (t - y) k) =
        -∫ y in (-2 : ℝ)..2, (ρ m).normed volume y * dc (t - y) k := by
      simp_rw [mul_neg, intervalIntegral.integral_neg]
    rw [hneg_eq] at hibp
    linarith
  let W_k : Fin N → ℝ → ℝ := fun k t ↦
    ∫ x in (-L)..L, (smoothCutoff R x * w x t) * sineBasis L k x
  let Q_k : Fin N → ℝ → ℝ := fun k t ↦
    ∫ x in (-L)..L, q x t * deriv (deriv (fun y ↦ smoothCutoff R y * sineBasis L k y)) x
  have hW_cont : ∀ k : Fin N, ContinuousOn (W_k k) (Icc 0 T) := fun k ↦ by
    obtain ⟨Cw, _, hCw⟩ := continuous_abs_le_on_Ioc
      ((contDiff_smoothCutoff R).mul (contDiff_sineBasis L k)).continuous L
    exact (continuousOn_setIntegral_Ioc_mul_of_ae_bdd hL (B := Cw)
      ((contDiff_smoothCutoff R).continuous.mul
        (continuous_sineBasis L k)).aestronglyMeasurable.restrict
      ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ hCw x hx)
      (fun t ht ↦ (hw_int t ht).integrableOn) hw_cont_loc).congr
      fun t _ ↦ intervalIntegral.integral_congr fun x _ ↦ by dsimp; ring
  have hQ_cont : ∀ k : Fin N, ContinuousOn (Q_k k) (Icc 0 T) := fun k ↦ by
    have hbas : ContDiff ℝ ∞
        (fun y ↦ deriv (deriv (fun z ↦ smoothCutoff R z * sineBasis L k z)) y) :=
      contDiff_deriv_of_contDiff_infty
        (contDiff_deriv_of_contDiff_infty ((contDiff_smoothCutoff R).mul (contDiff_sineBasis L k)))
    obtain ⟨Cq, _, hCq⟩ := continuous_abs_le_on_Ioc hbas.continuous L
    exact (continuousOn_setIntegral_Ioc_mul_of_ae_bdd hL (B := Cq)
      hbas.continuous.aestronglyMeasurable.restrict
      ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ hCq x hx)
      (fun t ht ↦ (integrableOn_const (C := CΨ₁ + CΨ₂) (hs := measure_Ioc_lt_top.ne)).mono'
        (hq_meas t ht).restrict
        (ae_restrict_of_ae ((hq_bdd t ht).mono fun x hx ↦ by simpa [Real.norm_eq_abs] using hx)))
      hq_cont_loc).congr fun t _ ↦ intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
  have hii_W : ∀ (t : ℝ) (_ : t ∈ Icc 0 T) (a : Fin N → ℝ), ∀ k ∈ (Finset.univ : Finset (Fin N)),
      IntervalIntegrable (fun x ↦ a k * ((smoothCutoff R x * w x t) * sineBasis L k x))
        volume (-L) L := fun t ht a k _ ↦ by
    obtain ⟨Cw, hCw0, hCw⟩ := continuous_abs_le_on_Ioc
      ((contDiff_smoothCutoff R).continuous.mul (continuous_sineBasis L k)) L
    refine intervalIntegrable_of_ae_abs_le (C := |a k| * (max M₁ 0 + max M₂ 0) * Cw) (by linarith)
      (aestronglyMeasurable_const.mul
        (((contDiff_smoothCutoff R).continuous.aestronglyMeasurable.restrict.mul
          (hw_int t ht).aestronglyMeasurable.restrict).mul
          (continuous_sineBasis L k).aestronglyMeasurable.restrict)) ?_
    filter_upwards [ae_restrict_of_ae (hu1_bdd t ht), ae_restrict_of_ae (hu2_bdd t ht),
      ae_restrict_mem measurableSet_Ioc] with x hx1 hx2 hx
    rw [abs_mul, abs_mul, abs_mul]
    have hw_le : |w x t| ≤ max M₁ 0 + max M₂ 0 :=
      (abs_sub _ _).trans (add_le_add (hx1.trans (le_max_left _ _)) (hx2.trans (le_max_left _ _)))
    calc |a k| * (|smoothCutoff R x| * |w x t| * |sineBasis L k x|)
        = |a k| * (|w x t| * |smoothCutoff R x * sineBasis L k x|) := by rw [abs_mul]; ring
      _ ≤ |a k| * ((max M₁ 0 + max M₂ 0) * Cw) := mul_le_mul_of_nonneg_left
          (mul_le_mul hw_le (hCw x hx) (abs_nonneg _) (by positivity)) (abs_nonneg _)
      _ = |a k| * (max M₁ 0 + max M₂ 0) * Cw := by ring
  have h_id_m : ∀ m : ℕ,
      ∫ t in (0 : ℝ)..T, ∑ k : Fin N, (dc_m m k t * W_k k t + c_m m k t * Q_k k t) =
        ∑ k : Fin N, c_m m k T * W_k k T := fun m ↦ by
    let ψ : ℝ → ℝ → ℝ := fun x t ↦ smoothCutoff R x * ∑ k : Fin N, c_m m k t * sineBasis L k x
    have hψ_cd : ContDiff ℝ ∞ (Function.uncurry ψ) :=
      ((contDiff_smoothCutoff R).comp contDiff_fst).mul
        (ContDiff.sum fun k _ ↦ ((hc_m_cd m k).comp contDiff_snd).mul
          ((contDiff_sineBasis L k).comp contDiff_fst))
    have hψ_supp : ∀ x t, L ≤ |x| → ψ x t = 0 := fun x t hx ↦ by
      dsimp only [ψ]
      rw [smoothCutoff_eq_zero_of_two_mul_le hR hx, zero_mul]
    have hsub := hsol₁'.sub_integral_terminal hΨ hT hsol₂' hψ_cd hL hψ_supp
    have h_int_full : ∀ f : ℝ → ℝ, (∀ x, L < |x| → f x = 0) →
        ∫ x : ℝ, f x = ∫ x in (-L)..L, f x := fun f hf ↦ by
      rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
        ← MeasureTheory.integral_indicator measurableSet_Icc]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ Icc (-L) L
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx]
        rw [mem_Icc, not_and_or, not_le, not_le] at hx
        rcases hx with hx | hx <;> exact hf x (by linarith [neg_le_abs x, le_abs_self x])
    have hRHS : ∫ x : ℝ, w x T * ψ x T = ∑ k : Fin N, c_m m k T * W_k k T := by
      rw [h_int_full _ fun x hx ↦ by rw [hψ_supp x T hx.le, mul_zero]]
      have hfn : (fun x ↦ w x T * ψ x T) = fun x ↦ ∑ k : Fin N,
          c_m m k T * ((smoothCutoff R x * w x T) * sineBasis L k x) := by
        ext x; simp only [ψ, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hfn, (intervalIntegral_finset_sum (hii_W T ⟨hT.le, le_rfl⟩ (fun k ↦ c_m m k T))).2]
      exact Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_const_mul _ _
    have hLHS : ∀ t ∈ Icc 0 T,
        ∫ x : ℝ, (w x t * deriv (fun s ↦ ψ x s) t + q x t * deriv (deriv (fun y ↦ ψ y t)) x) =
          ∑ k : Fin N, (dc_m m k t * W_k k t + c_m m k t * Q_k k t) := fun t ht ↦ by
      have hdt_eq : ∀ x, deriv (fun s ↦ ψ x s) t =
          ∑ k : Fin N, dc_m m k t * (smoothCutoff R x * sineBasis L k x) := fun x ↦ by
        have hd := (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin N))) fun k _ ↦
          (((hc_m_cd m k).differentiable (by simp) t).hasDerivAt).mul_const
            (sineBasis L k x)).const_mul (smoothCutoff R x)
        rw [hd.deriv, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [hc_m_deriv m k t]; ring
      have hdd_eq : ∀ x, deriv (deriv (fun y ↦ ψ y t)) x =
          ∑ k : Fin N, c_m m k t * deriv (deriv (fun y ↦ smoothCutoff R y * sineBasis L k y)) x :=
        fun x ↦ by
          have hbas : ∀ k : Fin N, ContDiff ℝ ∞ (fun y ↦ smoothCutoff R y * sineBasis L k y) :=
            fun k ↦ (contDiff_smoothCutoff R).mul (contDiff_sineBasis L k)
          have h1 : deriv (fun y ↦ ψ y t) = fun y ↦
              ∑ k : Fin N, c_m m k t * deriv (fun z ↦ smoothCutoff R z * sineBasis L k z) y :=
            funext fun y ↦ by
              have hsum : (fun z ↦ ψ z t) = fun z ↦
                  ∑ k : Fin N, c_m m k t * (smoothCutoff R z * sineBasis L k z) := funext fun z ↦ by
                simp only [ψ, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
              rw [hsum]
              exact (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin N))) fun k _ ↦
                (((hbas k).differentiable (by simp) y).hasDerivAt).const_mul (c_m m k t)).deriv
          rw [h1]
          exact (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin N))) fun k _ ↦
            (((contDiff_deriv_of_contDiff_infty (hbas k)).differentiable (by simp)
              x).hasDerivAt).const_mul (c_m m k t)).deriv
      have hsupp_tot : ∀ x, L < |x| →
          w x t * deriv (fun s ↦ ψ x s) t + q x t * deriv (deriv (fun y ↦ ψ y t)) x = 0 :=
        fun x hx ↦ by
          have hdt0 : deriv (fun s ↦ ψ x s) t = 0 := by
            have hnhds : (fun s ↦ ψ x s) =ᶠ[𝓝 t] 0 := Eventually.of_forall fun s ↦ hψ_supp x s hx.le
            simpa [deriv_const] using hnhds.deriv_eq
          have hdd0 : deriv (deriv (fun y ↦ ψ y t)) x = 0 := by
            have hnhds : (fun y ↦ ψ y t) =ᶠ[𝓝 x] 0 := by
              filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hx] with y hy
              exact hψ_supp y t hy.le
            have hd1 : deriv (fun y ↦ ψ y t) =ᶠ[𝓝 x] 0 :=
              hnhds.deriv.mono fun _ hy ↦ by simpa [deriv_const] using hy
            simpa [deriv_const] using hd1.deriv_eq
          rw [hdt0, hdd0, mul_zero, mul_zero, add_zero]
      rw [h_int_full _ hsupp_tot]
      have hi_W := hii_W t ht (fun k ↦ dc_m m k t)
      have hi_Q : ∀ k ∈ (Finset.univ : Finset (Fin N)), IntervalIntegrable
          (fun x ↦ c_m m k t * (q x t *
            deriv (deriv (fun y ↦ smoothCutoff R y * sineBasis L k y)) x)) volume (-L) L :=
        fun k _ ↦ by
          have hbas : ContDiff ℝ ∞
              (fun y ↦ deriv (deriv (fun z ↦ smoothCutoff R z * sineBasis L k z)) y) :=
            contDiff_deriv_of_contDiff_infty (contDiff_deriv_of_contDiff_infty
              ((contDiff_smoothCutoff R).mul (contDiff_sineBasis L k)))
          obtain ⟨Cq, hCq0, hCq⟩ := continuous_abs_le_on_Ioc hbas.continuous L
          refine intervalIntegrable_of_ae_abs_le (C := |c_m m k t| * ((CΨ₁ + CΨ₂) * Cq))
            (by linarith) (aestronglyMeasurable_const.mul
              ((hq_meas t ht).restrict.mul hbas.continuous.aestronglyMeasurable.restrict)) ?_
          filter_upwards [ae_restrict_of_ae (hq_bdd t ht),
            ae_restrict_mem measurableSet_Ioc] with x hqx hx
          rw [abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left (mul_le_mul hqx (hCq x hx)
            (abs_nonneg _) (add_nonneg hCΨ₁0 hCΨ₂0)) (abs_nonneg _)
      have hfn : (fun x ↦ w x t * deriv (fun s ↦ ψ x s) t +
            q x t * deriv (deriv (fun y ↦ ψ y t)) x) =
          fun x ↦ (∑ k : Fin N, dc_m m k t * ((smoothCutoff R x * w x t) * sineBasis L k x)) +
            ∑ k : Fin N, c_m m k t *
              (q x t * deriv (deriv (fun y ↦ smoothCutoff R y * sineBasis L k y)) x) := by
        ext x; rw [hdt_eq x, hdd_eq x, Finset.mul_sum, Finset.mul_sum]
        congr 1 <;> exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hfn, intervalIntegral.integral_add
          (intervalIntegral_finset_sum hi_W).1 (intervalIntegral_finset_sum hi_Q).1,
        (intervalIntegral_finset_sum hi_W).2, (intervalIntegral_finset_sum hi_Q).2,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_congr fun t ht ↦ hLHS t (uIcc_of_le hT.le ▸ ht)] at hsub
    rw [hsub, hRHS]
  have hRHS_lim : Tendsto (fun m ↦ ∑ k : Fin N, c_m m k T * W_k k T) atTop
      (𝓝 (∑ k : Fin N, c T k * W_k k T)) := tendsto_sum fun k _ ↦ by
    have hc_lim : Tendsto (fun m ↦ c_m m k T) atTop (𝓝 (c T k)) :=
      ContDiffBump.convolution_tendsto_right_of_continuous
        (ContDiffBump.tendsto_rOut_shrinking zero_lt_one)
        ((continuous_apply k).comp hc_cont) T
    exact hc_lim.mul tendsto_const_nhds
  have hRHS_eq : ∑ k : Fin N, c T k * W_k k T =
      ∫ x in (-L)..L, (smoothCutoff R x * w x T) * sineProj L N θ x := by
    have hfn : (fun x ↦ (smoothCutoff R x * w x T) * sineProj L N θ x) =
        fun x ↦ ∑ k : Fin N, c T k * ((smoothCutoff R x * w x T) * sineBasis L k x) := by
      ext x
      rw [sineProj_apply, ← Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
        (∫ y in (-L)..L, θ y * sineBasis L k y) * sineBasis L k x) N]
      simp_rw [← hc_T, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hfn, (intervalIntegral_finset_sum (hii_W T ⟨hT.le, le_rfl⟩ (c T))).2]
    exact Finset.sum_congr rfl fun k _ ↦ (intervalIntegral.integral_const_mul _ _).symm
  have h_cm_bdd : ∀ m k t, |c_m m k t| ≤ Bc := fun m k t ↦ by
    simpa only [Real.norm_eq_abs] using ContDiffBump.norm_normed_convolution_le (μ := volume)
      (ρ m) (g := fun s ↦ c s k) (M := Bc)
      (fun s ↦ (norm_le_pi_norm (c s) k).trans (hc_bdd s)) t
  have h_dcm_bdd : ∀ m k t, |dc_m m k t| ≤ Bdc := fun m k t ↦ by
    simpa only [Real.norm_eq_abs] using ContDiffBump.norm_normed_convolution_le (μ := volume)
      (ρ m) (g := fun s ↦ dc s k) (M := Bdc)
      (fun s ↦ (norm_le_pi_norm (dc s) k).trans (hdc_bdd s)) t
  let BW : ℕ → ℝ := fun k ↦ if hk : k < N then
    (isCompact_Icc.exists_bound_of_continuousOn (hW_cont ⟨k, hk⟩)).choose else 0
  let BQ : ℕ → ℝ := fun k ↦ if hk : k < N then
    (isCompact_Icc.exists_bound_of_continuousOn (hQ_cont ⟨k, hk⟩)).choose else 0
  let Btot : ℝ := ∑ k : Fin N, (Bdc * max (BW k) 0 + Bc * max (BQ k) 0)
  have hLHS_lim : Tendsto
      (fun m ↦ ∫ t in (0 : ℝ)..T, ∑ k : Fin N, (dc_m m k t * W_k k t + c_m m k t * Q_k k t))
      atTop
      (𝓝 (∫ t in (0 : ℝ)..T, ∑ k : Fin N, (dc t k * W_k k t + c t k * Q_k k t))) := by
    simp_rw [intervalIntegral.integral_of_le hT.le]
    have h_ae_all : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
        ∀ k : Fin N, Tendsto (fun m ↦ dc_m m k t) atTop (𝓝 (dc t k)) :=
      ae_all_iff.2 fun k ↦ ae_restrict_of_ae
        (ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
          (ContDiffBump.tendsto_rOut_shrinking zero_lt_one)
          (Eventually.of_forall fun m ↦
            (ContDiffBump.rOut_shrinking_eq_two_mul_rIn zero_lt_one m).le)
          (hdc_loc_int k))
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ Btot) ?_
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_ ?_
    · intro m
      have hcont_m : ContinuousOn
          (fun t ↦ ∑ k : Fin N, (dc_m m k t * W_k k t + c_m m k t * Q_k k t)) (Icc 0 T) :=
        continuousOn_sum fun k _ ↦
          (((ρ m).hasCompactSupport_normed.continuous_convolution_left
            (ContinuousLinearMap.lsmul ℝ ℝ) (ρ m).continuous_normed
            (hdc_loc_int k)).continuousOn.mul (hW_cont k)).add
            (((hc_m_cd m k).continuous.continuousOn).mul (hQ_cont k))
      exact (hcont_m.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · intro m
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht' := Ioc_subset_Icc_self ht
      rw [Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      have hWk : |W_k k t| ≤ max (BW k) 0 := by
        have hb : |W_k k t| ≤ BW k := by
          simp only [BW, k.isLt, dite_true]
          simpa only [Real.norm_eq_abs] using
            (isCompact_Icc.exists_bound_of_continuousOn (hW_cont k)).choose_spec t ht'
        exact hb.trans (le_max_left _ _)
      have hQk : |Q_k k t| ≤ max (BQ k) 0 := by
        have hb : |Q_k k t| ≤ BQ k := by
          simp only [BQ, k.isLt, dite_true]
          simpa only [Real.norm_eq_abs] using
            (isCompact_Icc.exists_bound_of_continuousOn (hQ_cont k)).choose_spec t ht'
        exact hb.trans (le_max_left _ _)
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]; exact mul_le_mul (h_dcm_bdd m k t) hWk (abs_nonneg _) hBdc0
      · rw [abs_mul]; exact mul_le_mul (h_cm_bdd m k t) hQk (abs_nonneg _) hBc0
    · filter_upwards [h_ae_all] with t ht_dc
      refine tendsto_sum fun k _ ↦ ?_
      have hc_lim : Tendsto (fun m ↦ c_m m k t) atTop (𝓝 (c t k)) :=
        ContDiffBump.convolution_tendsto_right_of_continuous
          (ContDiffBump.tendsto_rOut_shrinking zero_lt_one)
          ((continuous_apply k).comp hc_cont) t
      exact ((ht_dc k).mul tendsto_const_nhds).add (hc_lim.mul tendsto_const_nhds)
  have heq_lim := tendsto_nhds_unique (hLHS_lim.congr fun m ↦ h_id_m m) hRHS_lim
  rw [hRHS_eq] at heq_lim
  simpa only [Finset.sum_add_distrib] using heq_lim.symm

end BackwardGalerkin

/-! ### 3. Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness for `exists_backward_galerkin_ode`: with terminal datum `0`, the backward
Galerkin solution satisfies the energy identity and vanishes at `t = 1`. -/
theorem backward_galerkin_ode_zero_terminal_witness :
    ∃ (c dc : ℝ → (Fin 1 → ℝ)), Continuous c ∧ c 1 = 0 ∧
      (∀ t, c t = c 0 + ∫ s in (0 : ℝ)..t, dc s) := by
  obtain ⟨c, dc, hc_cont, hc_T, hc_int, _⟩ :=
    exists_backward_galerkin_ode (L := 1) (T := 1) (ε := 1) (A := 1) zero_lt_one zero_lt_one
      zero_lt_one 1 le_rfl (a_step := fun _ _ ↦ 1) (fun _ ↦ aestronglyMeasurable_const)
      (fun _ ↦ Eventually.of_forall fun _ ↦ le_rfl) (fun _ ↦ Eventually.of_forall fun _ ↦ le_rfl) 0
  exact ⟨c, dc, hc_cont, hc_T, hc_int⟩

/-- Negative witness showing the `t ∈ [0, T)` hypothesis in `stepNode_dist_le` is sharp: at the
endpoint `t = T = 1`, `stepNode 1 2 1 = 0`, so `|1 - stepNode 1 2 1| = 1 > 1 / 2`. -/
theorem not_stepNode_dist_le_at_horizon :
    ¬ (|(1 : ℝ) - stepNode 1 2 1| ≤ 1 / (2 : ℕ)) := by
  have h0 : stepIdx 1 2 1 = 0 := by simp [stepIdx_def]
  rw [stepNode_def, h0]
  norm_num

end Witnesses

end PorousMedium
