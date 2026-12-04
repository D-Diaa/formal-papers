/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Topology.ContinuousMap.Compact
public import PaperLib.Analysis.ODE.DifferentialInclusion
public import TauCeti.Analysis.ODE.GlobalSolution

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Disintegration.Basic
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import PaperLib.Analysis.ODE.KrasovskiiFilippov
import PaperLib.MeasureTheory.Constructions.MeasurableSelection
import PaperLib.MeasureTheory.OptimalTransport.GaussianMollificationFlow
import PaperLib.Topology.Compactness.Hemicompact
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Stationary superposition principle and Markov realization for ODEs and differential inclusions

This module proves Ambrosio's stationary superposition principle on a finite-dimensional real inner
product space `E`: any Borel probability measure `π` and bounded measurable drift `b : E → E`
satisfying stationary infinitesimal invariance `∫ x, fderiv ℝ f x (b x) ∂π = 0` for all bounded
`C²` test functions `f` with bounded first and second derivatives admit a shift-invariant Borel
probability measure `P` on the path space `C(ℝ, E)` with marginals `π` concentrated on Lipschitz
integral solutions of `γ' = b ∘ γ`.

Building on this principle via disintegration and measurable selection, the module also establishes
a stationary relaxed-control Markov realization for differential inclusions `γ'(t) ∈ H (γ t)` and
its single-valued graph specialization.

## Main declarations

* `MeasureTheory.pathShift`, `pathShift_apply`, `continuous_pathShift`: time-shift maps on
  `C(ℝ, E)`.
* `MeasureTheory.isCompact_lipschitz_paths`: Arzelà–Ascoli compactness of uniformly Lipschitz
  paths with bounded initial value.
* `MeasureTheory.exists_stationary_pathMeasure_of_infinitesimal_invariance`: Ambrosio's stationary
  superposition principle.
* `MeasureTheory.exists_stationary_relaxedControl_of_infinitesimal_invariance`: stationary
  relaxed-control Markov realization for closed convex upper-semicontinuous differential
  inclusions.
* `MeasureTheory.exists_stationary_graph_of_infinitesimal_invariance`: single-valued graph
  specialization.
-/

public section

open MeasureTheory Set Function Filter Topology Metric ContinuousLinearMap
open scoped ENNReal NNReal BoundedContinuousFunction RealInnerProductSpace ProbabilityTheory

namespace MeasureTheory

section PathShift

variable {E : Type*} [TopologicalSpace E]

/-- Time-shift operator on continuous paths `C(ℝ, E)` translating `γ` by `s : ℝ`. -/
@[expose] def pathShift (s : ℝ) : C(ℝ, E) → C(ℝ, E) :=
  fun γ ↦ γ.comp ⟨fun t : ℝ ↦ t + s, continuous_id.add continuous_const⟩

/-- Definitional formula for `pathShift`. -/
theorem pathShift_def (s : ℝ) :
    pathShift (E := E) s =
      fun γ ↦ γ.comp ⟨fun t : ℝ ↦ t + s, continuous_id.add continuous_const⟩ :=
  rfl

/-- Evaluation of a time-shifted path. -/
@[simp]
theorem pathShift_apply (s : ℝ) (γ : C(ℝ, E)) (t : ℝ) :
    pathShift s γ t = γ (t + s) :=
  rfl

/-- Time shift on `C(ℝ, E)` is continuous for the compact-open topology. -/
theorem continuous_pathShift (s : ℝ) : Continuous (pathShift (E := E) s) := by
  change Continuous (fun γ : C(ℝ, E) ↦
    γ.comp ⟨fun t : ℝ ↦ t + s, continuous_id.add continuous_const⟩)
  exact ContinuousMap.continuous_precomp _

private lemma continuous_pathEval (t : ℝ) :
    Continuous (fun γ : C(ℝ, E) ↦ γ t) :=
  continuous_eval.comp (continuous_id.prodMk continuous_const)

end PathShift

section PathCompactness

variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E]

/-- Compactness in `C(ℝ, E)` of uniformly `M`-Lipschitz paths starting in `closedBall 0 R`. -/
theorem isCompact_lipschitz_paths (R M : ℝ) :
    IsCompact {γ : C(ℝ, E) | ‖γ 0‖ ≤ R ∧ ∀ s t : ℝ, ‖γ t - γ s‖ ≤ M * |t - s|} := by
  let S : Set C(ℝ, E) :=
    {γ : C(ℝ, E) | ‖γ 0‖ ≤ R ∧ ∀ s t : ℝ, ‖γ t - γ s‖ ≤ M * |t - s|}
  have hS_closed : IsClosed S := by
    have h0 : IsClosed {γ : C(ℝ, E) | ‖γ 0‖ ≤ R} :=
      isClosed_le (continuous_norm.comp (continuous_pathEval 0)) continuous_const
    have hst : ∀ s t : ℝ, IsClosed {γ : C(ℝ, E) | ‖γ t - γ s‖ ≤ M * |t - s|} := fun s t ↦
      isClosed_le (continuous_norm.comp ((continuous_pathEval t).sub (continuous_pathEval s)))
        continuous_const
    have hEq : S = {γ : C(ℝ, E) | ‖γ 0‖ ≤ R} ∩
        ⋂ s : ℝ, ⋂ t : ℝ, {γ : C(ℝ, E) | ‖γ t - γ s‖ ≤ M * |t - s|} := by
      ext γ; simp [S]
    rw [hEq]
    exact h0.inter (isClosed_iInter fun s ↦ isClosed_iInter fun t ↦ hst s t)
  have hEqui : Equicontinuous (fun γ : S ↦ (γ : ℝ → E)) := by
    intro t₀
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    let L : ℝ := max M 1
    have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    refine ⟨ε / L, div_pos hε hL, fun t ht γ ↦ ?_⟩
    have hlip := γ.2.2 t t₀
    rw [Real.dist_eq] at ht
    rw [dist_eq_norm]
    calc ‖(γ : C(ℝ, E)) t₀ - (γ : C(ℝ, E)) t‖
        ≤ M * |t₀ - t| := hlip
      _ = M * |t - t₀| := by rw [abs_sub_comm]
      _ ≤ L * |t - t₀| := mul_le_mul_of_nonneg_right (le_max_left M 1) (abs_nonneg _)
      _ < L * (ε / L) := mul_lt_mul_of_pos_left ht hL
      _ = ε := mul_div_cancel₀ ε hL.ne'
  have hTB : ∀ t ∈ (Set.univ : Set ℝ),
      TotallyBounded ((fun γ : C(ℝ, E) ↦ γ t) '' S) := fun t _ ↦ by
    refine (isCompact_closedBall (0 : E) (R + M * |t|)).totallyBounded.subset ?_
    rintro _ ⟨γ, hγ, rfl⟩
    rw [mem_closedBall, dist_zero_right]
    calc ‖γ t‖ = ‖(γ t - γ 0) + γ 0‖ := by simp
      _ ≤ ‖γ t - γ 0‖ + ‖γ 0‖ := norm_add_le _ _
      _ ≤ M * |t - 0| + R := add_le_add (hγ.2 0 t) hγ.1
      _ = R + M * |t| := by simp [add_comm]
  have hClos : IsCompact (closure S) :=
    ArzelaAscoli.isCompact_closure_of_equicontinuous_of_totallyBounded dense_univ hEqui hTB
  simpa [hS_closed.closure_eq] using hClos

end PathCompactness

section StationarySuperposition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma isClosed_lipschitzSet (M : ℝ) :
    IsClosed {γ : C(ℝ, E) | ∀ s t : ℝ, ‖γ t - γ s‖ ≤ M * |t - s|} := by
  have hst : ∀ s t : ℝ, IsClosed {γ : C(ℝ, E) | ‖γ t - γ s‖ ≤ M * |t - s|} := fun s t ↦
    isClosed_le (continuous_norm.comp ((continuous_pathEval t).sub (continuous_pathEval s)))
      continuous_const
  have hEq : {γ : C(ℝ, E) | ∀ s t : ℝ, ‖γ t - γ s‖ ≤ M * |t - s|} =
      ⋂ s : ℝ, ⋂ t : ℝ, {γ : C(ℝ, E) | ‖γ t - γ s‖ ≤ M * |t - s|} := by
    ext γ; simp
  rw [hEq]
  exact isClosed_iInter fun s ↦ isClosed_iInter fun t ↦ hst s t

omit [MeasurableSpace E] [BorelSpace E] in
private lemma continuous_intervalIntegral_comp (c : E →ᵇ E) (s t : ℝ) :
    Continuous (fun γ : C(ℝ, E) ↦ ∫ u in s..t, c (γ u)) := by
  rw [continuous_iff_seqContinuous]
  intro γs γ hγ
  have hlim_set : ∀ a b : ℝ,
      Tendsto (fun n ↦ ∫ u in Set.Ioc a b, c (γs n u)) atTop
        (𝓝 (∫ u in Set.Ioc a b, c (γ u))) := fun a b ↦ by
    have : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) :=
      ⟨by simp [Real.volume_Ioc, ENNReal.ofReal_lt_top]⟩
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖c‖)
      (fun n ↦ (c.continuous.comp (γs n).continuous).aestronglyMeasurable)
      (integrable_const _)
      (fun n ↦ ae_of_all _ fun u ↦ c.norm_coe_le_norm (γs n u))
      (ae_of_all _ fun u ↦ ?_)
    exact (c.continuous.tendsto (γ u)).comp ((continuous_pathEval u).tendsto γ |>.comp hγ)
  rcases le_total s t with hst | hts
  · simp_rw [intervalIntegral.integral_of_le hst]
    exact hlim_set s t
  · simp_rw [intervalIntegral.integral_symm t s, intervalIntegral.integral_of_le hts]
    exact (hlim_set t s).neg

private lemma measurable_intervalIntegral_comp [MeasurableSpace C(ℝ, E)] [BorelSpace C(ℝ, E)]
    {b : E → E} (hb : Measurable b) (s t : ℝ) (hst : s ≤ t) :
    Measurable (fun γ : C(ℝ, E) ↦ ∫ u in s..t, b (γ u)) := by
  have h_eq : (fun γ : C(ℝ, E) ↦ ∫ u in s..t, b (γ u)) =
      fun γ : C(ℝ, E) ↦ ∫ u, b (γ u) ∂(volume.restrict (Set.Ioc s t)) := by
    ext γ; exact intervalIntegral.integral_of_le hst
  rw [h_eq]
  have hm : StronglyMeasurable (fun p : C(ℝ, E) × ℝ ↦ b (p.1 p.2)) :=
    (hb.comp continuous_eval.measurable).stronglyMeasurable
  exact hm.integral_prod_right.measurable

private lemma integral_min_approx_le_of_mollified [MeasurableSpace C(ℝ, E)] [BorelSpace C(ℝ, E)]
    {π : Measure E} [IsProbabilityMeasure π] {M : ℝ} (hM : 0 ≤ M)
    {b : E → E} (hb_meas : Measurable b) (hb_bdd : ∀ x, ‖b x‖ ≤ M)
    (hinv : ∀ f : E → ℝ, ContDiff ℝ 2 f → (∃ C₀, ∀ x, ‖f x‖ ≤ C₀) →
      (∃ C₁, ∀ x, ‖fderiv ℝ f x‖ ≤ C₁) → (∃ C₂, ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ C₂) →
      ∫ x, fderiv ℝ f x (b x) ∂π = 0)
    {ε : ℝ} (hε : 0 < ε) {L : ℝ≥0}
    (hb_lip : LipschitzWith L (gaussianMollifiedVelocity π b ε))
    (c : E →ᵇ E) {s t : ℝ} (hst : s ≤ t) :
    let Ψ : E → C(ℝ, E) := fun x ↦
      ⟨fun r ↦ ODE.globalSolution (gaussianMollifiedVelocity π b ε) hb_lip x r,
        ODE.continuous_globalSolution_apply _ _ x⟩
    ∫ γ, min ((M + ‖c‖) * (t - s) + 1) ‖γ t - γ s - ∫ u in s..t, c (γ u)‖
        ∂((gaussianMollifiedMeasure π ε).map Ψ) ≤
      (t - s) *
        ∫ y, ∫ u, ‖b y - c (y + ε • u)‖ * gaussianMollifier 1 u ∂Measure.addHaar ∂π := by
  have : IsProbabilityMeasure (gaussianMollifiedMeasure π ε) :=
    isProbabilityMeasure_gaussianMollifiedMeasure hε
  let bk : E → E := gaussianMollifiedVelocity π b ε
  let πk : Measure E := gaussianMollifiedMeasure π ε
  let Ψ : E → C(ℝ, E) := fun x ↦
    ⟨fun r ↦ ODE.globalSolution bk hb_lip x r, ODE.continuous_globalSolution_apply _ _ x⟩
  have hΨ_cont : Continuous Ψ := by
    refine ContinuousMap.continuous_of_continuous_uncurry (f := Ψ) ?_
    change Continuous (fun p : E × ℝ ↦ ODE.globalSolution bk hb_lip p.1 p.2)
    exact (ODE.continuous_globalSolution bk hb_lip).comp (continuous_snd.prodMk continuous_fst)
  let F : C(ℝ, E) → ℝ := fun γ ↦
    min ((M + ‖c‖) * (t - s) + 1) ‖γ t - γ s - ∫ u in s..t, c (γ u)‖
  have hF_cont : Continuous F :=
    continuous_const.min
      (continuous_norm.comp (((continuous_pathEval t).sub (continuous_pathEval s)).sub
        (continuous_intervalIntegral_comp c s t)))
  have hF_nonneg : ∀ γ, 0 ≤ F γ := fun γ ↦
    le_min (by positivity) (norm_nonneg _)
  change ∫ γ, F γ ∂(πk.map Ψ) ≤ _
  rw [integral_map hΨ_cont.aemeasurable hF_cont.aestronglyMeasurable]
  have hpt : ∀ x : E,
      F (Ψ x) ≤ ∫ u in s..t, ‖bk (Ψ x u) - c (Ψ x u)‖ := fun x ↦ by
    have hdiff : Ψ x t - Ψ x s = ∫ u in s..t, bk (Ψ x u) := by
      have ht := ODE.globalSolution_eq_integral bk hb_lip x t
      have hs := ODE.globalSolution_eq_integral bk hb_lip x s
      have hsub : Ψ x t - Ψ x s =
          (∫ u in (0 : ℝ)..t, bk (Ψ x u)) - ∫ u in (0 : ℝ)..s, bk (Ψ x u) := by
        change ODE.globalSolution bk hb_lip x t - ODE.globalSolution bk hb_lip x s = _
        rw [ht, hs]
        abel
      rw [hsub]
      have hint_t : IntervalIntegrable (fun u ↦ bk (Ψ x u)) volume 0 t :=
        ((continuous_gaussianMollifiedVelocity hε hb_meas hb_bdd).comp
          (Ψ x).continuous).intervalIntegrable 0 t
      have hint_s : IntervalIntegrable (fun u ↦ bk (Ψ x u)) volume 0 s :=
        ((continuous_gaussianMollifiedVelocity hε hb_meas hb_bdd).comp
          (Ψ x).continuous).intervalIntegrable 0 s
      exact intervalIntegral.integral_interval_sub_left hint_t hint_s
    have hint_bk : IntervalIntegrable (fun u ↦ bk (Ψ x u)) volume s t :=
      ((continuous_gaussianMollifiedVelocity hε hb_meas hb_bdd).comp
        (Ψ x).continuous).intervalIntegrable s t
    have hint_c : IntervalIntegrable (fun u ↦ c (Ψ x u)) volume s t :=
      (c.continuous.comp (Ψ x).continuous).intervalIntegrable s t
    calc F (Ψ x) ≤ ‖Ψ x t - Ψ x s - ∫ u in s..t, c (Ψ x u)‖ := min_le_right _ _
      _ = ‖(∫ u in s..t, bk (Ψ x u)) - ∫ u in s..t, c (Ψ x u)‖ := by rw [hdiff]
      _ = ‖∫ u in s..t, (bk (Ψ x u) - c (Ψ x u))‖ := by
          rw [← intervalIntegral.integral_sub hint_bk hint_c]
      _ ≤ ∫ u in s..t, ‖bk (Ψ x u) - c (Ψ x u)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hst
  have hprod_int : Integrable (fun p : E × ℝ ↦ ‖bk (Ψ p.1 p.2) - c (Ψ p.1 p.2)‖)
      (πk.prod (volume.restrict (Set.Ioc s t))) := by
    have hm : Continuous (fun p : E × ℝ ↦ ‖bk (Ψ p.1 p.2) - c (Ψ p.1 p.2)‖) := by
      have hev : Continuous (fun p : E × ℝ ↦ Ψ p.1 p.2) :=
        (ODE.continuous_globalSolution bk hb_lip).comp (continuous_snd.prodMk continuous_fst)
      exact continuous_norm.comp
        (((continuous_gaussianMollifiedVelocity hε hb_meas hb_bdd).comp hev).sub
          (c.continuous.comp hev))
    have : IsFiniteMeasure (volume.restrict (Set.Ioc s t)) :=
      ⟨by simp [Real.volume_Ioc, ENNReal.ofReal_lt_top]⟩
    refine (integrable_const (M + ‖c‖)).mono' hm.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le _ _).trans
      (add_le_add (norm_gaussianMollifiedVelocity_le hε hb_meas hb_bdd _) (c.norm_coe_le_norm _))
  have hstep1 : ∫ x, F (Ψ x) ∂πk ≤
      ∫ x, (∫ u in s..t, ‖bk (Ψ x u) - c (Ψ x u)‖) ∂πk := by
    refine integral_mono_of_nonneg (ae_of_all _ fun x ↦ hF_nonneg (Ψ x)) ?_ (ae_of_all _ hpt)
    have heq : (fun x ↦ ∫ u in s..t, ‖bk (Ψ x u) - c (Ψ x u)‖) =
        fun x ↦ ∫ u, ‖bk (Ψ x u) - c (Ψ x u)‖ ∂(volume.restrict (Set.Ioc s t)) := by
      ext x; exact intervalIntegral.integral_of_le hst
    rw [heq]
    exact hprod_int.integral_prod_left
  have hstep2 : ∫ x, (∫ u in s..t, ‖bk (Ψ x u) - c (Ψ x u)‖) ∂πk =
      (t - s) * ∫ x, ‖bk x - c x‖ ∂πk := by
    have heq : (fun x ↦ ∫ u in s..t, ‖bk (Ψ x u) - c (Ψ x u)‖) =
        fun x ↦ ∫ u, ‖bk (Ψ x u) - c (Ψ x u)‖ ∂(volume.restrict (Set.Ioc s t)) := by
      ext x; exact intervalIntegral.integral_of_le hst
    rw [heq, integral_integral_swap hprod_int]
    have hinner : ∀ u : ℝ,
        ∫ x, ‖bk (Ψ x u) - c (Ψ x u)‖ ∂πk = ∫ x, ‖bk x - c x‖ ∂πk := fun u ↦ by
      have hcont_u : Continuous (fun x : E ↦ Ψ x u) :=
        (ODE.continuous_globalSolution bk hb_lip).comp (continuous_const.prodMk continuous_id)
      have hmap : πk.map (fun x : E ↦ Ψ x u) = πk :=
        map_globalSolution_gaussianMollifiedMeasure hε hb_meas hb_bdd hinv hb_lip u
      have hnorm_cont : Continuous (fun z : E ↦ ‖bk z - c z‖) :=
        continuous_norm.comp
          ((continuous_gaussianMollifiedVelocity hε hb_meas hb_bdd).sub c.continuous)
      calc ∫ x, ‖bk (Ψ x u) - c (Ψ x u)‖ ∂πk
          = ∫ z, ‖bk z - c z‖ ∂(πk.map (fun x : E ↦ Ψ x u)) :=
            (integral_map hcont_u.aemeasurable hnorm_cont.aestronglyMeasurable).symm
        _ = ∫ z, ‖bk z - c z‖ ∂πk := by rw [hmap]
    simp_rw [hinner, integral_const, measureReal_def, Measure.restrict_apply_univ,
      Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.2 hst), smul_eq_mul]
  calc ∫ x, F (Ψ x) ∂πk
      ≤ (t - s) * ∫ x, ‖bk x - c x‖ ∂πk := hstep1.trans_eq hstep2
    _ ≤ (t - s) *
          ∫ y, ∫ u, ‖b y - c (y + ε • u)‖ * gaussianMollifier 1 u ∂Measure.addHaar ∂π :=
        mul_le_mul_of_nonneg_left
          (integral_norm_gaussianMollifiedVelocity_sub_le hε hb_meas hb_bdd c) (sub_nonneg.2 hst)

/-- **Ambrosio's stationary superposition principle.** Given a compactly supported Borel
probability measure `π` on a finite-dimensional real inner product space `E` and a bounded
measurable vector field `b : E → E` satisfying stationary infinitesimal invariance against bounded
`C²` test functions with bounded first and second derivatives, there exists a shift-invariant
Borel probability measure `P` on `C(ℝ, E)` with time marginals `π` that is concentrated on
Lipschitz integral curves of `b`. -/
theorem exists_stationary_pathMeasure_of_infinitesimal_invariance
    {π : Measure E} [IsProbabilityMeasure π] {R : ℝ}
    (hsupp : π (Metric.closedBall (0 : E) R)ᶜ = 0)
    {b : E → E} {M : ℝ} (hM : 0 ≤ M) (hb_meas : Measurable b) (hb_bdd : ∀ x, ‖b x‖ ≤ M)
    (hinv : ∀ f : E → ℝ, ContDiff ℝ 2 f → (∃ C₀, ∀ x, ‖f x‖ ≤ C₀) →
      (∃ C₁, ∀ x, ‖fderiv ℝ f x‖ ≤ C₁) → (∃ C₂, ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ C₂) →
      ∫ x, fderiv ℝ f x (b x) ∂π = 0) :
    let _ : MeasurableSpace C(ℝ, E) := borel C(ℝ, E)
    ∃ P : Measure C(ℝ, E),
      IsProbabilityMeasure P ∧
      (∀ s : ℝ, P.map (pathShift s) = P) ∧
      (∀ t : ℝ, P.map (fun γ : C(ℝ, E) ↦ γ t) = π) ∧
      (∀ᵐ (γ : C(ℝ, E)) ∂P, (∀ s t : ℝ, ‖γ t - γ s‖ ≤ M * |t - s|) ∧
        (∀ s t : ℝ, γ t - γ s = ∫ u in s..t, b (γ u)) ∧
        (∀ᵐ t : ℝ, HasDerivAt γ (b (γ t)) t)) := by
  let _m : MeasurableSpace C(ℝ, E) := borel C(ℝ, E)
  have _b : BorelSpace C(ℝ, E) := ⟨rfl⟩
  have hOuter : HasOuterApproxClosed C(ℝ, E) := by
    let _ : MetricSpace C(ℝ, E) := TopologicalSpace.metrizableSpaceMetric C(ℝ, E)
    exact inferInstance
  let R₀ : ℝ := max R 0
  have hR₀ : 0 ≤ R₀ := le_max_right R 0
  have hsupp₀ : π (Metric.closedBall (0 : E) R₀)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.2 (Metric.closedBall_subset_closedBall (le_max_left R 0)))
      hsupp
  let ε : ℕ → ℝ := fun k ↦ 1 / (k + 1 : ℝ)
  have hε_pos : ∀ k, 0 < ε k := fun k ↦ by positivity
  have hε_le : ∀ k, ε k ≤ 1 := fun k ↦ div_le_one_of_le₀ (by linarith) (by positivity)
  let πk : ℕ → Measure E := fun k ↦ gaussianMollifiedMeasure π (ε k)
  let bk : ℕ → E → E := fun k ↦ gaussianMollifiedVelocity π b (ε k)
  have : ∀ k, IsProbabilityMeasure (πk k) := fun k ↦
    isProbabilityMeasure_gaussianMollifiedMeasure (hε_pos k)
  have hlip_ex : ∀ k, ∃ L : ℝ≥0, LipschitzWith L (bk k) := fun k ↦
    lipschitzWith_gaussianMollifiedVelocity (hε_pos k) hR₀ hsupp₀ hb_meas hb_bdd
  let L : ℕ → ℝ≥0 := fun k ↦ (hlip_ex k).choose
  have hb_lip : ∀ k, LipschitzWith (L k) (bk k) := fun k ↦ (hlip_ex k).choose_spec
  let Ψ : ℕ → E → C(ℝ, E) := fun k x ↦
    ⟨fun r ↦ ODE.globalSolution (bk k) (hb_lip k) x r,
      ODE.continuous_globalSolution_apply _ _ x⟩
  have hΨ_cont : ∀ k, Continuous (Ψ k) := fun k ↦ by
    refine ContinuousMap.continuous_of_continuous_uncurry (f := Ψ k) ?_
    change Continuous (fun p : E × ℝ ↦ ODE.globalSolution (bk k) (hb_lip k) p.1 p.2)
    exact (ODE.continuous_globalSolution (bk k) (hb_lip k)).comp
      (continuous_snd.prodMk continuous_fst)
  let η : ℕ → Measure C(ℝ, E) := fun k ↦ (πk k).map (Ψ k)
  have : ∀ k, IsProbabilityMeasure (η k) := fun k ↦
    ⟨by rw [Measure.map_apply (hΨ_cont k).measurable MeasurableSet.univ, preimage_univ,
      measure_univ]⟩
  let μSeq : ℕ → ProbabilityMeasure C(ℝ, E) := fun k ↦ (η k).toProbabilityMeasure
  have hη_shift : ∀ k (s : ℝ), (η k).map (pathShift s) = η k := fun k s ↦ by
    have hcomp : pathShift s ∘ Ψ k =
        Ψ k ∘ fun x ↦ ODE.globalSolution (bk k) (hb_lip k) x s := by
      ext x t
      change ODE.globalSolution (bk k) (hb_lip k) x (t + s) =
        ODE.globalSolution (bk k) (hb_lip k) (ODE.globalSolution (bk k) (hb_lip k) x s) t
      rw [add_comm t s, ODE.globalSolution_add]
    have hflow_cont : Continuous (fun x ↦ ODE.globalSolution (bk k) (hb_lip k) x s) :=
      (ODE.continuous_globalSolution (bk k) (hb_lip k)).comp (continuous_const.prodMk continuous_id)
    calc (η k).map (pathShift s)
        = (πk k).map (pathShift s ∘ Ψ k) :=
          Measure.map_map (continuous_pathShift s).measurable (hΨ_cont k).measurable
      _ = (πk k).map (Ψ k ∘ fun x ↦ ODE.globalSolution (bk k) (hb_lip k) x s) := by rw [hcomp]
      _ = ((πk k).map (fun x ↦ ODE.globalSolution (bk k) (hb_lip k) x s)).map (Ψ k) :=
          (Measure.map_map (hΨ_cont k).measurable hflow_cont.measurable).symm
      _ = (πk k).map (Ψ k) := by
          rw [map_globalSolution_gaussianMollifiedMeasure (hε_pos k) hb_meas hb_bdd hinv
            (hb_lip k) s]
  have hη_marg : ∀ k (t : ℝ), (η k).map (fun γ : C(ℝ, E) ↦ γ t) = πk k := fun k t ↦ by
    have hcomp : (fun γ : C(ℝ, E) ↦ γ t) ∘ Ψ k =
        fun x ↦ ODE.globalSolution (bk k) (hb_lip k) x t := rfl
    rw [Measure.map_map (continuous_pathEval t).measurable (hΨ_cont k).measurable, hcomp]
    exact map_globalSolution_gaussianMollifiedMeasure (hε_pos k) hb_meas hb_bdd hinv (hb_lip k) t
  have hΨ_lip : ∀ k x s t, ‖Ψ k x t - Ψ k x s‖ ≤ M * |t - s| := fun k x s t ↦ by
    have hdiff : Ψ k x t - Ψ k x s = ∫ u in s..t, bk k (Ψ k x u) := by
      have ht := ODE.globalSolution_eq_integral (bk k) (hb_lip k) x t
      have hs := ODE.globalSolution_eq_integral (bk k) (hb_lip k) x s
      have hsub : Ψ k x t - Ψ k x s =
          (∫ u in (0 : ℝ)..t, bk k (Ψ k x u)) - ∫ u in (0 : ℝ)..s, bk k (Ψ k x u) := by
        change ODE.globalSolution (bk k) (hb_lip k) x t -
          ODE.globalSolution (bk k) (hb_lip k) x s = _
        rw [ht, hs]; abel
      rw [hsub]
      have hint_t : IntervalIntegrable (fun u ↦ bk k (Ψ k x u)) volume 0 t :=
        ((continuous_gaussianMollifiedVelocity (π := π) (hε_pos k) hb_meas hb_bdd).comp
          (Ψ k x).continuous).intervalIntegrable 0 t
      have hint_s : IntervalIntegrable (fun u ↦ bk k (Ψ k x u)) volume 0 s :=
        ((continuous_gaussianMollifiedVelocity (π := π) (hε_pos k) hb_meas hb_bdd).comp
          (Ψ k x).continuous).intervalIntegrable 0 s
      exact intervalIntegral.integral_interval_sub_left hint_t hint_s
    rw [hdiff]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun u _ ↦
      norm_gaussianMollifiedVelocity_le (hε_pos k) hb_meas hb_bdd (Ψ k x u)
  have htight : IsTightMeasureSet
      {((μ : ProbabilityMeasure C(ℝ, E)) : Measure C(ℝ, E)) | μ ∈ Set.range μSeq} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro δ hδ
    by_cases hδ1 : 1 ≤ δ
    · refine ⟨∅, isCompact_empty, ?_⟩
      rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      simp only [compl_empty, measure_univ]
      exact hδ1
    · push Not at hδ1
      have hδ_pos : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' hδ1.ne_top
      let C₂ : ℝ := ∫ u : E, ‖u‖ ^ 2 * gaussianMollifier 1 u ∂Measure.addHaar
      have hC₂ : 0 ≤ C₂ := integral_nonneg fun u ↦
        mul_nonneg (sq_nonneg _) (gaussianMollifier_nonneg 1 u)
      obtain ⟨r, hr_pos, hr_lt⟩ : ∃ r : ℝ, 0 < r ∧ C₂ / r ^ 2 ≤ δ.toReal := by
        refine ⟨Real.sqrt (C₂ / δ.toReal) + 1, by positivity, ?_⟩
        rw [div_le_iff₀ (by positivity)]
        have hsq : C₂ / δ.toReal ≤ (Real.sqrt (C₂ / δ.toReal) + 1) ^ 2 := by
          nlinarith [Real.sq_sqrt (div_nonneg hC₂ hδ_pos.le),
            Real.sqrt_nonneg (C₂ / δ.toReal)]
        calc C₂ = δ.toReal * (C₂ / δ.toReal) := by field_simp [hδ_pos.ne']
          _ ≤ δ.toReal * (Real.sqrt (C₂ / δ.toReal) + 1) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq hδ_pos.le
      let K : Set C(ℝ, E) :=
        {γ : C(ℝ, E) | ‖γ 0‖ ≤ R₀ + r ∧ ∀ s t : ℝ, ‖γ t - γ s‖ ≤ M * |t - s|}
      refine ⟨K, isCompact_lipschitz_paths (R₀ + r) M, ?_⟩
      rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      have hpre : Ψ k ⁻¹' Kᶜ ⊆ (Metric.closedBall (0 : E) (R₀ + r))ᶜ := by
        intro x hx
        simp only [mem_preimage, mem_compl_iff, K, mem_ofPred_eq, not_and] at hx ⊢
        have hz : Ψ k x 0 = x := ODE.globalSolution_zero (bk k) (hb_lip k) x
        intro hmem
        rw [mem_closedBall, dist_zero_right] at hmem
        have h0 : ‖Ψ k x 0‖ ≤ R₀ + r := by simpa [hz] using hmem
        exact hx h0 (hΨ_lip k x)
      calc (μSeq k : Measure C(ℝ, E)) Kᶜ
          = (πk k) (Ψ k ⁻¹' Kᶜ) := Measure.map_apply (hΨ_cont k).measurable
            (isCompact_lipschitz_paths (R₀ + r) M).isClosed.measurableSet.compl
        _ ≤ πk k (Metric.closedBall (0 : E) (R₀ + r))ᶜ := measure_mono hpre
        _ ≤ ENNReal.ofReal (C₂ / r ^ 2) :=
            gaussianMollifiedMeasure_compl_closedBall_le hsupp₀ (hε_pos k) (hε_le k) hr_pos
        _ ≤ ENNReal.ofReal δ.toReal := ENNReal.ofReal_le_ofReal hr_lt
        _ = δ := ENNReal.ofReal_toReal hδ1.ne_top
  have hcomp_clos : IsCompact (closure (Set.range μSeq)) :=
    isCompact_closure_of_isTightMeasureSet htight
  obtain ⟨Pprob, _, φ, hφ_mono, hφ_lim⟩ :=
    hcomp_clos.isSeqCompact (fun k ↦ subset_closure (mem_range_self k))
  let P : Measure C(ℝ, E) := (Pprob : Measure C(ℝ, E))
  have hP_shift : ∀ s : ℝ, P.map (pathShift s) = P := fun s ↦ by
    have hlim_map := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
      (fun j ↦ μSeq (φ j)) Pprob hφ_lim (continuous_pathShift s)
    have heq : (fun j ↦ (μSeq (φ j)).map (pathShift s)) =
        fun j ↦ μSeq (φ j) := by
      ext j : 1
      apply ProbabilityMeasure.toMeasure_injective
      change (η (φ j)).map (pathShift s) = η (φ j)
      exact hη_shift (φ j) s
    rw [heq] at hlim_map
    exact congr_arg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hlim_map hφ_lim)
  have hP_marg : ∀ t : ℝ, P.map (fun γ : C(ℝ, E) ↦ γ t) = π := fun t ↦ by
    have hlim_map := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
      (fun j ↦ μSeq (φ j)) Pprob hφ_lim (continuous_pathEval t)
    have heq : (fun j ↦ (μSeq (φ j)).map (fun γ : C(ℝ, E) ↦ γ t)) =
        fun j ↦ @Measure.toProbabilityMeasure E _ (πk (φ j))
          (isProbabilityMeasure_gaussianMollifiedMeasure (hε_pos (φ j))) := by
      ext j : 1
      apply ProbabilityMeasure.toMeasure_injective
      change (η (φ j)).map (fun γ : C(ℝ, E) ↦ γ t) = πk (φ j)
      exact hη_marg (φ j) t
    rw [heq] at hlim_map
    have hlim_moll := tendsto_gaussianMollifiedMeasure (π := π) |>.comp hφ_mono.tendsto_atTop
    exact congr_arg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hlim_map hlim_moll)
  have hP_lip : ∀ᵐ γ ∂P, ∀ s t : ℝ, ‖γ t - γ s‖ ≤ M * |t - s| := by
    let LM : Set C(ℝ, E) := {γ : C(ℝ, E) | ∀ s t : ℝ, ‖γ t - γ s‖ ≤ M * |t - s|}
    have hLM_closed : IsClosed LM := isClosed_lipschitzSet M
    have hη_LM : ∀ j, (μSeq (φ j) : Measure C(ℝ, E)) LM = 1 := fun j ↦ by
      have hsub : Set.univ ⊆ Ψ (φ j) ⁻¹' LM := fun x _ ↦ hΨ_lip (φ j) x
      have h1 : (πk (φ j)) (Ψ (φ j) ⁻¹' LM) = 1 :=
        le_antisymm prob_le_one (measure_univ (μ := πk (φ j)) ▸ measure_mono hsub)
      change (πk (φ j)).map (Ψ (φ j)) LM = 1
      rwa [Measure.map_apply (hΨ_cont (φ j)).measurable hLM_closed.measurableSet]
    have hlimsup : atTop.limsup (fun j ↦ (μSeq (φ j) : Measure C(ℝ, E)) LM) ≤ P LM :=
      ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hφ_lim hLM_closed
    simp_rw [hη_LM] at hlimsup
    have hP_LM : P LM = 1 := le_antisymm prob_le_one (by simpa using hlimsup)
    rw [ae_iff]
    change P LMᶜ = 0
    rw [measure_compl hLM_closed.measurableSet (measure_ne_top _ _), hP_LM, measure_univ]
    simp
  have hb_int_curve : ∀ (γ : C(ℝ, E)) (a c : ℝ),
      IntervalIntegrable (fun u ↦ b (γ u)) volume a c := fun γ a c ↦
    (intervalIntegrable_const (c := M)).mono_fun'
      (hb_meas.comp γ.continuous.measurable).aestronglyMeasurable
      (ae_of_all _ fun u ↦ hb_bdd _)
  have hP_eq_of_le : ∀ {s t : ℝ}, s ≤ t →
      ∀ᵐ (γ : C(ℝ, E)) ∂P, γ t - γ s = ∫ u in s..t, b (γ u) := fun {s t} hst ↦ by
    have hb_int_π : Integrable b π :=
      (integrable_const M).mono' hb_meas.aestronglyMeasurable (ae_of_all _ hb_bdd)
    have hint_norm_le : ∀ {δ : ℝ}, 0 < δ →
        ∫ γ, ‖γ t - γ s - ∫ u in s..t, b (γ u)‖ ∂P ≤ 2 * (t - s) * δ := fun {δ} hδ ↦ by
      obtain ⟨c, hc_le, _⟩ := hb_int_π.exists_boundedContinuous_integral_sub_le hδ
      let fc : C(ℝ, E) → ℝ := fun γ ↦
        min ((M + ‖c‖) * (t - s) + 1) ‖γ t - γ s - ∫ u in s..t, c (γ u)‖
      have hfc_cont : Continuous fc :=
        continuous_const.min (continuous_norm.comp
          (((continuous_pathEval t).sub (continuous_pathEval s)).sub
            (continuous_intervalIntegral_comp c s t)))
      have hfc_nonneg : ∀ γ, 0 ≤ fc γ := fun γ ↦ le_min (by positivity) (norm_nonneg _)
      have hfc_le : ∀ γ, fc γ ≤ (M + ‖c‖) * (t - s) + 1 := fun γ ↦ min_le_left _ _
      let Fc : C(ℝ, E) →ᵇ ℝ :=
        ⟨⟨fc, hfc_cont⟩, (M + ‖c‖) * (t - s) + 1, fun γ y ↦ by
          rw [Real.dist_eq, abs_le]
          constructor <;> linarith [hfc_nonneg γ, hfc_nonneg y, hfc_le γ, hfc_le y]⟩
      have hFc_tendsto : Tendsto (fun j ↦ ∫ γ, Fc γ ∂(η (φ j))) atTop (𝓝 (∫ γ, Fc γ ∂P)) :=
        ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hφ_lim Fc
      have hFc_bound : ∀ j : ℕ,
          ∫ γ, Fc γ ∂(η (φ j)) ≤ (t - s) *
            ∫ y, ∫ u, ‖b y - c (y + ε (φ j) • u)‖ *
              gaussianMollifier 1 u ∂Measure.addHaar ∂π := fun j ↦
        integral_min_approx_le_of_mollified hM hb_meas hb_bdd hinv (hε_pos (φ j))
          (hb_lip (φ j)) c hst
      have hrhs_tendsto :
          Tendsto (fun j ↦ (t - s) *
              ∫ y, ∫ u, ‖b y - c (y + ε (φ j) • u)‖ *
                gaussianMollifier 1 u ∂Measure.addHaar ∂π)
            atTop (𝓝 ((t - s) * ∫ y, ‖b y - c y‖ ∂π)) :=
        tendsto_const_nhds.mul
          ((tendsto_integral_norm_sub_comp_gaussianMollifier hb_meas hb_bdd c).comp
            hφ_mono.tendsto_atTop)
      have hFc_P_le : ∫ γ, Fc γ ∂P ≤ (t - s) * δ := by
        have hle := le_of_tendsto_of_tendsto hFc_tendsto hrhs_tendsto
          (Eventually.of_forall hFc_bound)
        exact hle.trans (mul_le_mul_of_nonneg_left hc_le (sub_nonneg.2 hst))
      have hFc_ae : ∀ᵐ (γ : C(ℝ, E)) ∂P, Fc γ = ‖γ t - γ s - ∫ u in s..t, c (γ u)‖ := by
        filter_upwards [hP_lip] with γ hγ
        have h1 : ‖γ t - γ s‖ ≤ M * (t - s) := by
          simpa [abs_of_nonneg (sub_nonneg.2 hst)] using hγ s t
        have h2 : ‖∫ u in s..t, c (γ u)‖ ≤ ‖c‖ * (t - s) := by
          calc ‖∫ u in s..t, c (γ u)‖
              ≤ ‖c‖ * |t - s| :=
                intervalIntegral.norm_integral_le_of_norm_le_const fun u _ ↦ c.norm_coe_le_norm _
            _ = ‖c‖ * (t - s) := by rw [abs_of_nonneg (sub_nonneg.2 hst)]
        have h3 : ‖γ t - γ s - ∫ u in s..t, c (γ u)‖ ≤ (M + ‖c‖) * (t - s) + 1 := by
          calc ‖γ t - γ s - ∫ u in s..t, c (γ u)‖
              ≤ ‖γ t - γ s‖ + ‖∫ u in s..t, c (γ u)‖ := norm_sub_le _ _
            _ ≤ M * (t - s) + ‖c‖ * (t - s) := add_le_add h1 h2
            _ = (M + ‖c‖) * (t - s) := by ring
            _ ≤ (M + ‖c‖) * (t - s) + 1 := by linarith
        exact min_eq_right h3
      have hP_c_le : ∫ γ, ‖γ t - γ s - ∫ u in s..t, c (γ u)‖ ∂P ≤ (t - s) * δ := by
        rwa [← integral_congr_ae hFc_ae]
      have hprod_int_bc : Integrable (fun p : C(ℝ, E) × ℝ ↦ ‖c (p.1 p.2) - b (p.1 p.2)‖)
          (P.prod (volume.restrict (Set.Ioc s t))) := by
        have : IsFiniteMeasure (volume.restrict (Set.Ioc s t)) :=
          ⟨by simp [Real.volume_Ioc, ENNReal.ofReal_lt_top]⟩
        have hm : Measurable (fun p : C(ℝ, E) × ℝ ↦ ‖c (p.1 p.2) - b (p.1 p.2)‖) :=
          ((c.continuous.measurable.comp continuous_eval.measurable).sub
            (hb_meas.comp continuous_eval.measurable)).norm
        refine (integrable_const (‖c‖ + M)).mono' hm.aestronglyMeasurable
          (ae_of_all _ fun p ↦ ?_)
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact (norm_sub_le _ _).trans (add_le_add (c.norm_coe_le_norm _) (hb_bdd _))
      have hP_cb_le : ∫ γ, ‖∫ u in s..t, (c (γ u) - b (γ u))‖ ∂P ≤ (t - s) * δ := by
        have hpt_int : ∀ (γ : C(ℝ, E)), ‖∫ u in s..t, (c (γ u) - b (γ u))‖ ≤
            ∫ u in s..t, ‖c (γ u) - b (γ u)‖ := fun γ ↦
          intervalIntegral.norm_integral_le_integral_norm hst
        have hleft_meas : Measurable (fun γ : C(ℝ, E) ↦ ‖∫ u in s..t, (c (γ u) - b (γ u))‖) := by
          have heq : (fun γ : C(ℝ, E) ↦ ‖∫ u in s..t, (c (γ u) - b (γ u))‖) =
              fun γ : C(ℝ, E) ↦ ‖(∫ u in s..t, c (γ u)) - ∫ u in s..t, b (γ u)‖ := by
            ext γ
            congr 1
            exact intervalIntegral.integral_sub
              ((c.continuous.comp γ.continuous).intervalIntegrable s t)
              (hb_int_curve γ s t)
          rw [heq]
          exact ((continuous_intervalIntegral_comp c s t).measurable.sub
            (measurable_intervalIntegral_comp hb_meas s t hst)).norm
        have hleft_int : Integrable (fun γ ↦ ‖∫ u in s..t, (c (γ u) - b (γ u))‖) P := by
          refine (integrable_const ((‖c‖ + M) * (t - s))).mono' hleft_meas.aestronglyMeasurable
            (ae_of_all _ fun γ ↦ ?_)
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          calc ‖∫ u in s..t, (c (γ u) - b (γ u))‖
              ≤ (‖c‖ + M) * |t - s| :=
                intervalIntegral.norm_integral_le_of_norm_le_const fun u _ ↦
                  (norm_sub_le _ _).trans (add_le_add (c.norm_coe_le_norm _) (hb_bdd _))
            _ = (‖c‖ + M) * (t - s) := by rw [abs_of_nonneg (sub_nonneg.2 hst)]
        have hright_eq : (fun γ : C(ℝ, E) ↦ ∫ u in s..t, ‖c (γ u) - b (γ u)‖) =
            fun γ : C(ℝ, E) ↦ ∫ u, ‖c (γ u) - b (γ u)‖ ∂(volume.restrict (Set.Ioc s t)) := by
          ext γ; exact intervalIntegral.integral_of_le hst
        have hright_int : Integrable (fun γ ↦ ∫ u in s..t, ‖c (γ u) - b (γ u)‖) P := by
          rw [hright_eq]; exact hprod_int_bc.integral_prod_left
        calc ∫ γ, ‖∫ u in s..t, (c (γ u) - b (γ u))‖ ∂P
            ≤ ∫ γ, (∫ u in s..t, ‖c (γ u) - b (γ u)‖) ∂P :=
              integral_mono hleft_int hright_int hpt_int
          _ = ∫ u in s..t, (∫ γ, ‖c (γ u) - b (γ u)‖ ∂P) := by
              rw [hright_eq, integral_integral_swap hprod_int_bc,
                ← intervalIntegral.integral_of_le hst]
          _ = (t - s) * ∫ x, ‖b x - c x‖ ∂π := by
              have hinner : ∀ u : ℝ,
                  ∫ γ, ‖c (γ u) - b (γ u)‖ ∂P = ∫ x, ‖b x - c x‖ ∂π := fun u ↦ by
                have hmeas_cb : Measurable (fun x : E ↦ ‖c x - b x‖) :=
                  (c.continuous.measurable.sub hb_meas).norm
                calc ∫ γ, ‖c (γ u) - b (γ u)‖ ∂P
                    = ∫ x, ‖c x - b x‖ ∂(P.map (fun γ : C(ℝ, E) ↦ γ u)) :=
                      (integral_map (continuous_pathEval u).aemeasurable
                        hmeas_cb.aestronglyMeasurable).symm
                  _ = ∫ x, ‖c x - b x‖ ∂π := by rw [hP_marg u]
                  _ = ∫ x, ‖b x - c x‖ ∂π := by congr 1; ext x; exact norm_sub_rev _ _
              simp_rw [hinner, intervalIntegral.integral_const, smul_eq_mul]
          _ ≤ (t - s) * δ := mul_le_mul_of_nonneg_left hc_le (sub_nonneg.2 hst)
      have hint_P_c : Integrable (fun γ ↦ ‖γ t - γ s - ∫ u in s..t, c (γ u)‖) P := by
        have hm : Measurable (fun γ : C(ℝ, E) ↦ ‖γ t - γ s - ∫ u in s..t, c (γ u)‖) :=
          (continuous_norm.comp
            (((continuous_pathEval t).sub (continuous_pathEval s)).sub
              (continuous_intervalIntegral_comp c s t))).measurable
        refine (integrable_const ((M + ‖c‖) * (t - s))).mono' hm.aestronglyMeasurable ?_
        filter_upwards [hP_lip] with γ hγ
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        calc ‖γ t - γ s - ∫ u in s..t, c (γ u)‖
            ≤ ‖γ t - γ s‖ + ‖∫ u in s..t, c (γ u)‖ := norm_sub_le _ _
          _ ≤ M * (t - s) + ‖c‖ * (t - s) := by
              refine add_le_add ?_ ?_
              · simpa [abs_of_nonneg (sub_nonneg.2 hst)] using hγ s t
              · calc ‖∫ u in s..t, c (γ u)‖ ≤ ‖c‖ * |t - s| :=
                      intervalIntegral.norm_integral_le_of_norm_le_const fun u _ ↦
                        c.norm_coe_le_norm _
                  _ = ‖c‖ * (t - s) := by rw [abs_of_nonneg (sub_nonneg.2 hst)]
          _ = (M + ‖c‖) * (t - s) := by ring
      have hint_P_cb : Integrable (fun γ ↦ ‖∫ u in s..t, (c (γ u) - b (γ u))‖) P := by
        have hm : Measurable (fun γ : C(ℝ, E) ↦ ‖∫ u in s..t, (c (γ u) - b (γ u))‖) := by
          have heq : (fun γ : C(ℝ, E) ↦ ‖∫ u in s..t, (c (γ u) - b (γ u))‖) =
              fun γ : C(ℝ, E) ↦ ‖(∫ u in s..t, c (γ u)) - ∫ u in s..t, b (γ u)‖ := by
            ext γ
            congr 1
            exact intervalIntegral.integral_sub
              ((c.continuous.comp γ.continuous).intervalIntegrable s t)
              (hb_int_curve γ s t)
          rw [heq]
          exact ((continuous_intervalIntegral_comp c s t).measurable.sub
            (measurable_intervalIntegral_comp hb_meas s t hst)).norm
        refine (integrable_const ((‖c‖ + M) * (t - s))).mono' hm.aestronglyMeasurable
          (ae_of_all _ fun γ ↦ ?_)
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        calc ‖∫ u in s..t, (c (γ u) - b (γ u))‖
            ≤ (‖c‖ + M) * |t - s| :=
              intervalIntegral.norm_integral_le_of_norm_le_const fun u _ ↦
                (norm_sub_le _ _).trans (add_le_add (c.norm_coe_le_norm _) (hb_bdd _))
          _ = (‖c‖ + M) * (t - s) := by rw [abs_of_nonneg (sub_nonneg.2 hst)]
      have htri : ∀ γ : C(ℝ, E),
          ‖γ t - γ s - ∫ u in s..t, b (γ u)‖ ≤
            ‖γ t - γ s - ∫ u in s..t, c (γ u)‖ +
              ‖∫ u in s..t, (c (γ u) - b (γ u))‖ := fun γ ↦ by
        have hc_int : IntervalIntegrable (fun u ↦ c (γ u)) volume s t :=
          (c.continuous.comp γ.continuous).intervalIntegrable s t
        have hb_int : IntervalIntegrable (fun u ↦ b (γ u)) volume s t := hb_int_curve γ s t
        have hrew : γ t - γ s - ∫ u in s..t, b (γ u) =
            (γ t - γ s - ∫ u in s..t, c (γ u)) + ∫ u in s..t, (c (γ u) - b (γ u)) := by
          rw [intervalIntegral.integral_sub hc_int hb_int]
          abel
        rw [hrew]
        exact norm_add_le _ _
      calc ∫ γ, ‖γ t - γ s - ∫ u in s..t, b (γ u)‖ ∂P
          ≤ ∫ γ, (‖γ t - γ s - ∫ u in s..t, c (γ u)‖ +
              ‖∫ u in s..t, (c (γ u) - b (γ u))‖) ∂P := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
              (hint_P_c.add hint_P_cb) (ae_of_all _ htri)
        _ = ∫ γ, ‖γ t - γ s - ∫ u in s..t, c (γ u)‖ ∂P +
              ∫ γ, ‖∫ u in s..t, (c (γ u) - b (γ u))‖ ∂P :=
            integral_add hint_P_c hint_P_cb
        _ ≤ (t - s) * δ + (t - s) * δ := add_le_add hP_c_le hP_cb_le
        _ = 2 * (t - s) * δ := by ring
    have hint_P_b : Integrable (fun γ ↦ ‖γ t - γ s - ∫ u in s..t, b (γ u)‖) P := by
      have hm : Measurable (fun γ : C(ℝ, E) ↦ ‖γ t - γ s - ∫ u in s..t, b (γ u)‖) :=
        (((continuous_pathEval t).sub (continuous_pathEval s)).measurable.sub
          (measurable_intervalIntegral_comp hb_meas s t hst)).norm
      refine (integrable_const ((M + M) * (t - s))).mono' hm.aestronglyMeasurable ?_
      filter_upwards [hP_lip] with γ hγ
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      calc ‖γ t - γ s - ∫ u in s..t, b (γ u)‖
          ≤ ‖γ t - γ s‖ + ‖∫ u in s..t, b (γ u)‖ := norm_sub_le _ _
        _ ≤ M * (t - s) + M * (t - s) := by
            refine add_le_add ?_ ?_
            · simpa [abs_of_nonneg (sub_nonneg.2 hst)] using hγ s t
            · calc ‖∫ u in s..t, b (γ u)‖ ≤ M * |t - s| :=
                    intervalIntegral.norm_integral_le_of_norm_le_const fun u _ ↦ hb_bdd _
                _ = M * (t - s) := by rw [abs_of_nonneg (sub_nonneg.2 hst)]
        _ = (M + M) * (t - s) := by ring
    have hzero : ∫ γ, ‖γ t - γ s - ∫ u in s..t, b (γ u)‖ ∂P = 0 := by
      refine le_antisymm ?_ (integral_nonneg fun _ ↦ norm_nonneg _)
      by_contra hpos
      push Not at hpos
      set I := ∫ γ, ‖γ t - γ s - ∫ u in s..t, b (γ u)‖ ∂P
      rcases eq_or_lt_of_le (sub_nonneg.2 hst) with hst_eq | hst_pos
      · have : I ≤ 2 * (t - s) * 1 := hint_norm_le zero_lt_one
        linarith
      · have hδ_pos : 0 < I / (4 * (t - s)) := by positivity
        have hle := hint_norm_le hδ_pos
        have heq : 2 * (t - s) * (I / (4 * (t - s))) = I / 2 := by
          field_simp [hst_pos.ne']
          ring
        linarith
    have hae_zero := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ norm_nonneg _)
      hint_P_b).1 hzero
    filter_upwards [hae_zero] with γ hγ
    exact sub_eq_zero.1 (norm_eq_zero.1 hγ)
  have hP_rat : ∀ᵐ (γ : C(ℝ, E)) ∂P, ∀ p q : ℚ, p ≤ q →
      γ (q : ℝ) - γ (p : ℝ) = ∫ u in (p : ℝ)..(q : ℝ), b (γ u) := by
    rw [ae_all_iff]
    intro p
    rw [ae_all_iff]
    intro q
    by_cases hpq : p ≤ q
    · filter_upwards [hP_eq_of_le (Rat.cast_le.2 hpq)] with γ hγ _
      exact hγ
    · exact ae_of_all _ fun _ h ↦ (hpq h).elim
  refine ⟨P, inferInstance, hP_shift, hP_marg, ?_⟩
  filter_upwards [hP_lip, hP_rat] with γ hγ_lip hγ_rat
  have hγ_int : ∀ s t : ℝ, γ t - γ s = ∫ u in s..t, b (γ u) := by
    have hrat_all : ∀ p q : ℚ, γ (q : ℝ) - γ (p : ℝ) = ∫ u in (p : ℝ)..(q : ℝ), b (γ u) := by
      intro p q
      rcases le_total p q with hpq | hqp
      · exact hγ_rat p q hpq
      · rw [← neg_sub (γ (p : ℝ)) (γ (q : ℝ)), hγ_rat q p hqp,
          intervalIntegral.integral_symm, neg_neg]
    have h0_rat : ∀ q : ℚ, γ (q : ℝ) - γ 0 = ∫ u in (0 : ℝ)..(q : ℝ), b (γ u) := fun q ↦ by
      simpa using hrat_all 0 q
    have h0_all : ∀ r : ℝ, γ r - γ 0 = ∫ u in (0 : ℝ)..r, b (γ u) := fun r ↦ by
      have hcontL : Continuous (fun x : ℝ ↦ γ x - γ 0) := γ.continuous.sub continuous_const
      have hcontR : Continuous (fun x : ℝ ↦ ∫ u in (0 : ℝ)..x, b (γ u)) :=
        intervalIntegral.continuous_primitive (fun a c ↦ hb_int_curve γ a c) 0
      exact congr_fun (Rat.denseRange_cast.equalizer hcontL hcontR (funext h0_rat)) r
    intro s t
    calc γ t - γ s = (γ t - γ 0) - (γ s - γ 0) := by abel
      _ = (∫ u in (0 : ℝ)..t, b (γ u)) - ∫ u in (0 : ℝ)..s, b (γ u) := by
          rw [h0_all t, h0_all s]
      _ = ∫ u in s..t, b (γ u) :=
          intervalIntegral.integral_interval_sub_left (hb_int_curve γ 0 t) (hb_int_curve γ 0 s)
  refine ⟨hγ_lip, hγ_int, ?_⟩
  have hb_loc : LocallyIntegrable (fun u ↦ b (γ u)) volume := by
    intro x
    exact ⟨Set.Icc (x - 1) (x + 1), Icc_mem_nhds (by linarith) (by linarith),
      (integrableOn_const (C := M) (by simp [Real.volume_Icc])).mono'
        (hb_meas.comp γ.continuous.measurable).aestronglyMeasurable
        (ae_of_all _ fun u ↦ hb_bdd _)⟩
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hb_loc] with t ht
  have hderiv := (ht 0).const_add (γ 0)
  have hfun : (fun r ↦ γ 0 + ∫ u in (0 : ℝ)..r, b (γ u)) = γ := by
    ext r
    rw [← hγ_int 0 r]
    abel
  simpa [hfun] using hderiv

private lemma ae_mem_of_marginals [MeasurableSpace C(ℝ, E)] [BorelSpace C(ℝ, E)]
    {P : Measure C(ℝ, E)} [IsProbabilityMeasure P] {π : Measure E}
    (hP_marg : ∀ t : ℝ, P.map (fun γ : C(ℝ, E) ↦ γ t) = π)
    {G₀ : Set E} (hG₀_meas : MeasurableSet G₀) (hG₀_null : π G₀ᶜ = 0) :
    ∀ᵐ (γ : C(ℝ, E)) ∂P, ∀ᵐ u : ℝ, γ u ∈ G₀ := by
  have hIcc_univ : (⋃ n : ℕ, Set.Icc (-(n : ℝ)) n) = Set.univ := by
    ext x
    simp only [mem_iUnion, mem_Icc, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_ge |x|
    exact ⟨n, (abs_le.1 hn).1, (abs_le.1 hn).2⟩
  have hn : ∀ n : ℕ, ∀ᵐ (γ : C(ℝ, E)) ∂P,
      ∀ᵐ u ∂(volume.restrict (Set.Icc (-(n : ℝ)) n)), γ u ∈ G₀ := fun n ↦ by
    have : IsFiniteMeasure (volume.restrict (Set.Icc (-(n : ℝ)) n)) :=
      ⟨by simp [Real.volume_Icc, ENNReal.ofReal_lt_top]⟩
    let S : Set (C(ℝ, E) × ℝ) := {p | p.1 p.2 ∉ G₀}
    have hS_meas : MeasurableSet S := hG₀_meas.compl.preimage continuous_eval.measurable
    have hprod_zero : (P.prod (volume.restrict (Set.Icc (-(n : ℝ)) n))) S = 0 := by
      rw [Measure.prod_apply_symm hS_meas]
      have hinner : ∀ u : ℝ, P ((fun γ : C(ℝ, E) ↦ (γ, u)) ⁻¹' S) = 0 := fun u ↦ by
        change P ((fun γ : C(ℝ, E) ↦ γ u) ⁻¹' G₀ᶜ) = 0
        rw [← Measure.map_apply (continuous_pathEval u).measurable hG₀_meas.compl,
          hP_marg u, hG₀_null]
      simp [hinner]
    have hae_prod : ∀ᵐ p : C(ℝ, E) × ℝ ∂(P.prod (volume.restrict (Set.Icc (-(n : ℝ)) n))),
        p.1 p.2 ∈ G₀ := by
      have hae_S : ∀ᵐ p : C(ℝ, E) × ℝ ∂(P.prod (volume.restrict (Set.Icc (-(n : ℝ)) n))),
          p ∈ Sᶜ := compl_mem_ae_iff.2 hprod_zero
      exact hae_S.mono fun p hp ↦ by simpa [S] using hp
    exact Measure.ae_ae_of_ae_prod hae_prod
  rw [← ae_all_iff] at hn
  filter_upwards [hn] with γ hγ
  have hγ' : ∀ᵐ u ∂(volume.restrict (⋃ n : ℕ, Set.Icc (-(n : ℝ)) n)), γ u ∈ G₀ :=
    (ae_restrict_iUnion_iff (fun n : ℕ ↦ Set.Icc (-(n : ℝ)) n) (fun u ↦ γ u ∈ G₀)).2 hγ
  simpa [hIcc_univ] using hγ'

/-- **Stationary relaxed-control Markov realization for differential inclusions.** Given a
compactly supported Borel probability measure `μStar` on `E × E` concentrated on the graph of a
nonempty closed convex set-valued map `H : E → Set E` with closed graph, satisfying stationary
infinitesimal invariance `∫ p, fderiv ℝ f p.1 p.2 ∂μStar = 0` for all bounded `C²` test functions
`f` with bounded first and second derivatives, there exist a Markov kernel `v : Kernel E E` and a
shift-invariant Borel probability measure `P` on `C(ℝ, E)` such that `v x (H x) = 1` everywhere,
`μStar.fst ⊗ₘ v = μStar`, the time marginals of `P` equal `μStar.fst`, and `P`-a.e. path `γ`
is a Lipschitz integral solution of `γ'(t) = ∫ z, z ∂(v (γ t)) ∈ H (γ t)`. -/
theorem exists_stationary_relaxedControl_of_infinitesimal_invariance
    {μStar : Measure (E × E)} [IsProbabilityMeasure μStar]
    {R M : ℝ} (hM : 0 ≤ M)
    (hsupp : μStar (Metric.closedBall (0 : E) R ×ˢ Metric.closedBall (0 : E) M)ᶜ = 0)
    {H : E → Set E}
    (hH_ne : ∀ x, (H x).Nonempty) (hH_closed : ∀ x, IsClosed (H x))
    (hH_conv : ∀ x, Convex ℝ (H x)) (hH_graph : ODE.HasClosedGraphSetValued H)
    (hgraph : μStar {p : E × E | p.2 ∈ H p.1} = 1)
    (hinv : ∀ f : E → ℝ, ContDiff ℝ 2 f → (∃ C₀, ∀ x, ‖f x‖ ≤ C₀) →
      (∃ C₁, ∀ x, ‖fderiv ℝ f x‖ ≤ C₁) → (∃ C₂, ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ C₂) →
      ∫ p, fderiv ℝ f p.1 p.2 ∂μStar = 0) :
    let _ : MeasurableSpace C(ℝ, E) := borel C(ℝ, E)
    ∃ (v : ProbabilityTheory.Kernel E E) (_ : ProbabilityTheory.IsMarkovKernel v)
      (P : Measure C(ℝ, E)),
      IsProbabilityMeasure P ∧
      (∀ x : E, v x (H x) = 1) ∧
      (μStar.fst ⊗ₘ v = μStar) ∧
      (∀ s : ℝ, P.map (pathShift s) = P) ∧
      (∀ t : ℝ, P.map (fun γ : C(ℝ, E) ↦ γ t) = μStar.fst) ∧
      (∀ t : ℝ, (P.map (fun γ : C(ℝ, E) ↦ γ t)) ⊗ₘ v = μStar) ∧
      (∀ᵐ (γ : C(ℝ, E)) ∂P,
        let b : E → E := fun x ↦ ∫ z, z ∂(v x)
        (∀ s t : ℝ, ‖γ t - γ s‖ ≤ M * |t - s|) ∧
        (∀ s t : ℝ, γ t - γ s = ∫ u in s..t, b (γ u)) ∧
        (∀ᵐ t : ℝ, HasDerivAt γ (b (γ t)) t ∧ b (γ t) ∈ H (γ t))) := by
  let _m : MeasurableSpace C(ℝ, E) := borel C(ℝ, E)
  have _b : BorelSpace C(ℝ, E) := ⟨rfl⟩
  classical
  let κ₀ : ProbabilityTheory.Kernel E E := μStar.condKernel
  have hdis : μStar.fst ⊗ₘ κ₀ = μStar := Measure.disintegrate μStar κ₀
  let sH : E → E := measurableSelection hH_ne hH_closed hH_graph.isEffrosMeasurable
  have hsH_meas : Measurable sH :=
    measurable_measurableSelection hH_ne hH_closed hH_graph.isEffrosMeasurable
  have hsH_mem : ∀ x, sH x ∈ H x :=
    measurableSelection_mem hH_ne hH_closed hH_graph.isEffrosMeasurable
  have hgraph_closed : IsClosed {p : E × E | p.2 ∈ H p.1} :=
    ODE.hasClosedGraphSetValued_iff.1 hH_graph
  have hae_H : ∀ᵐ x ∂μStar.fst, κ₀ x (H x) = 1 := by
    have hcompl_zero : (μStar.fst ⊗ₘ κ₀) {p : E × E | p.2 ∈ H p.1}ᶜ = 0 := by
      rw [hdis, measure_compl hgraph_closed.measurableSet (measure_ne_top _ _), hgraph,
        measure_univ]
      simp
    rw [Measure.compProd_apply hgraph_closed.measurableSet.compl] at hcompl_zero
    have hmeas_int : Measurable (fun x : E ↦ κ₀ x (Prod.mk x ⁻¹' {p : E × E | p.2 ∈ H p.1}ᶜ)) :=
      ProbabilityTheory.Kernel.measurable_kernel_prodMk_left hgraph_closed.measurableSet.compl
    have hae_zero := (lintegral_eq_zero_iff hmeas_int).1 hcompl_zero
    filter_upwards [hae_zero] with x hx
    have hx' : κ₀ x (H x)ᶜ = 0 := by simpa using hx
    have h1 := measure_add_measure_compl (μ := κ₀ x) (hH_closed x).measurableSet
    rw [hx', add_zero, measure_univ] at h1
    exact h1
  have hae_ball : ∀ᵐ x ∂μStar.fst, κ₀ x (Metric.closedBall (0 : E) M) = 1 := by
    let S₂ : Set (E × E) := {p | ‖p.2‖ ≤ M}
    have hS₂_closed : IsClosed S₂ :=
      isClosed_le continuous_snd.norm continuous_const
    have hS₂_compl : μStar S₂ᶜ = 0 := by
      refine measure_mono_null (fun p hp ↦ ?_) hsupp
      simp only [mem_compl_iff, mem_prod, mem_closedBall, dist_zero_right, S₂,
        mem_ofPred_eq, not_and] at hp ⊢
      exact fun _ ↦ hp
    rw [← hdis, Measure.compProd_apply hS₂_closed.measurableSet.compl] at hS₂_compl
    have hmeas_int : Measurable (fun x : E ↦ κ₀ x (Prod.mk x ⁻¹' S₂ᶜ)) :=
      ProbabilityTheory.Kernel.measurable_kernel_prodMk_left hS₂_closed.measurableSet.compl
    have hae_zero := (lintegral_eq_zero_iff hmeas_int).1 hS₂_compl
    filter_upwards [hae_zero] with x hx
    have hx' : κ₀ x (Metric.closedBall (0 : E) M)ᶜ = 0 := by
      simpa [S₂, Metric.closedBall, dist_zero_right] using hx
    have h1 := measure_add_measure_compl (μ := κ₀ x)
      (measurableSet_closedBall (x := (0 : E)) (ε := M))
    rw [hx', add_zero, measure_univ] at h1
    exact h1
  let G : Set E := {x : E | κ₀ x (H x) = 1 ∧ κ₀ x (Metric.closedBall (0 : E) M) = 1}
  have hG_null : μStar.fst Gᶜ = 0 := by
    have hae_G : ∀ᵐ x ∂μStar.fst, x ∈ G := hae_H.and hae_ball
    exact ae_iff.1 hae_G
  let G₀ : Set E := (toMeasurable μStar.fst Gᶜ)ᶜ
  have hG₀_meas : MeasurableSet G₀ := (measurableSet_toMeasurable _ _).compl
  have hG₀_sub : G₀ ⊆ G :=
    fun _ hx ↦ not_not.1 fun hnc ↦ hx (subset_toMeasurable μStar.fst Gᶜ hnc)
  have hG₀_null : μStar.fst G₀ᶜ = 0 := by
    simpa [G₀, measure_toMeasurable] using hG_null
  let v : ProbabilityTheory.Kernel E E :=
    ProbabilityTheory.Kernel.piecewise hG₀_meas κ₀
      (ProbabilityTheory.Kernel.deterministic sH hsH_meas)
  have hv_markov : ProbabilityTheory.IsMarkovKernel v :=
    ⟨fun x ↦ ⟨by rw [ProbabilityTheory.Kernel.piecewise_apply]; split_ifs <;> simp [measure_univ]⟩⟩
  have hv_H : ∀ x : E, v x (H x) = 1 := fun x ↦ by
    rw [ProbabilityTheory.Kernel.piecewise_apply]
    split_ifs with hx
    · exact (hG₀_sub hx).1
    · rw [ProbabilityTheory.Kernel.deterministic_apply, Measure.dirac_apply' _
        (hH_closed x).measurableSet]
      exact Set.indicator_of_mem (hsH_mem x) _
  have hv_eq_ae : v =ᵐ[μStar.fst] κ₀ := by
    have hmem : ∀ᵐ x ∂μStar.fst, x ∈ G₀ := ae_iff.2 hG₀_null
    filter_upwards [hmem] with x hx
    rw [ProbabilityTheory.Kernel.piecewise_apply, ite_eq_left_iff.2 (fun h ↦ (h hx).elim)]
  have hv_compProd : μStar.fst ⊗ₘ v = μStar := by
    rw [Measure.compProd_congr hv_eq_ae, hdis]
  let b : E → E := fun x ↦ ∫ z, z ∂(v x)
  have hb_meas : Measurable b :=
    (stronglyMeasurable_id.integral_kernel (κ := v)).measurable
  let b₀ : E → E := fun x ↦ if x ∈ G₀ then b x else 0
  have hb₀_meas : Measurable b₀ :=
    Measurable.ite hG₀_meas hb_meas measurable_const
  have hb_int_of_mem : ∀ x ∈ G₀, Integrable id (v x) := fun x hx ↦ by
    have hball : v x (Metric.closedBall (0 : E) M) = 1 := by
      simpa [v, ProbabilityTheory.Kernel.piecewise_apply, hx] using (hG₀_sub hx).2
    have hball_ae : ∀ᵐ z ∂(v x), ‖z‖ ≤ M := by
      have h0 : v x (Metric.closedBall (0 : E) M)ᶜ = 0 := by
        rw [measure_compl measurableSet_closedBall (measure_ne_top _ _), hball, measure_univ]
        simp
      have hmem : ∀ᵐ z ∂(v x), z ∈ Metric.closedBall (0 : E) M := ae_iff.2 h0
      exact hmem.mono fun z hz ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    exact (integrable_const M).mono' measurable_id.aestronglyMeasurable
      (hball_ae.mono fun z hz ↦ by simpa using hz)
  have hb₀_bdd : ∀ x : E, ‖b₀ x‖ ≤ M := fun x ↦ by
    dsimp only [b₀]
    split_ifs with hx
    · have hball : v x (Metric.closedBall (0 : E) M) = 1 := by
        simpa [v, ProbabilityTheory.Kernel.piecewise_apply, hx] using (hG₀_sub hx).2
      have hball_ae : ∀ᵐ z ∂(v x), ‖z‖ ≤ M := by
        have h0 : v x (Metric.closedBall (0 : E) M)ᶜ = 0 := by
          rw [measure_compl measurableSet_closedBall (measure_ne_top _ _), hball, measure_univ]
          simp
        have hmem : ∀ᵐ z ∂(v x), z ∈ Metric.closedBall (0 : E) M := ae_iff.2 h0
        exact hmem.mono fun z hz ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      calc ‖b x‖ = ‖∫ z, z ∂(v x)‖ := rfl
        _ ≤ ∫ z, ‖z‖ ∂(v x) := norm_integral_le_integral_norm _
        _ ≤ ∫ _z, M ∂(v x) :=
            integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
              (integrable_const M) hball_ae
        _ = M := by simp
    · simpa using hM
  have hfst_supp : μStar.fst (Metric.closedBall (0 : E) R)ᶜ = 0 := by
    rw [Measure.fst, Measure.map_apply measurable_fst measurableSet_closedBall.compl]
    refine measure_mono_null ?_ hsupp
    intro p hp
    simp only [mem_preimage, mem_compl_iff, mem_closedBall, dist_zero_right, mem_prod] at hp ⊢
    exact fun ⟨hx, _⟩ ↦ hp hx
  have hb₀_inv : ∀ f : E → ℝ, ContDiff ℝ 2 f → (∃ C₀, ∀ x, ‖f x‖ ≤ C₀) →
      (∃ C₁, ∀ x, ‖fderiv ℝ f x‖ ≤ C₁) → (∃ C₂, ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ C₂) →
      ∫ x, fderiv ℝ f x (b₀ x) ∂μStar.fst = 0 := fun f hf hf₀ hf₁ hf₂ ↦ by
    rcases hf₁ with ⟨C₁, hC₁⟩
    have hC₁0 : 0 ≤ C₁ := (norm_nonneg (fderiv ℝ f 0)).trans (hC₁ 0)
    have hμStar_ae_M : ∀ᵐ p : E × E ∂μStar, ‖p.2‖ ≤ M := by
      have h0 : μStar {p : E × E | ‖p.2‖ ≤ M}ᶜ = 0 := by
        refine measure_mono_null (fun p hp ↦ ?_) hsupp
        simp only [mem_compl_iff, mem_ofPred_eq, mem_prod, mem_closedBall,
          dist_zero_right, not_and] at hp ⊢
        exact fun _ ↦ hp
      exact ae_iff.2 h0
    have hint_prod : Integrable (fun p : E × E ↦ fderiv ℝ f p.1 p.2) μStar := by
      have hm : Measurable (fun p : E × E ↦ fderiv ℝ f p.1 p.2) :=
        ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := ℝ)).continuous.measurable.comp
          (((hf.continuous_fderiv (by norm_num)).measurable.comp measurable_fst).prodMk
            measurable_snd))
      refine (integrable_const (C₁ * M)).mono' hm.aestronglyMeasurable ?_
      filter_upwards [hμStar_ae_M] with p hp
      calc ‖fderiv ℝ f p.1 p.2‖ ≤ ‖fderiv ℝ f p.1‖ * ‖p.2‖ := (fderiv ℝ f p.1).le_opNorm p.2
        _ ≤ C₁ * M := mul_le_mul (hC₁ p.1) hp (norm_nonneg _) hC₁0
    have hint_comp : Integrable (fun p : E × E ↦ fderiv ℝ f p.1 p.2) (μStar.fst ⊗ₘ v) := by
      rwa [hv_compProd]
    have hae_eq : (fun x ↦ fderiv ℝ f x (b₀ x)) =ᵐ[μStar.fst]
        fun x ↦ ∫ z, fderiv ℝ f x z ∂(v x) := by
      have hmem : ∀ᵐ x ∂μStar.fst, x ∈ G₀ := ae_iff.2 hG₀_null
      filter_upwards [hmem] with x hx
      have hb₀_eq : b₀ x = ∫ z, z ∂(v x) := ite_eq_left_iff.2 (fun h ↦ (h hx).elim)
      rw [hb₀_eq]
      exact (ContinuousLinearMap.integral_comp_comm (fderiv ℝ f x) (hb_int_of_mem x hx)).symm
    calc ∫ x, fderiv ℝ f x (b₀ x) ∂μStar.fst
        = ∫ x, ∫ z, fderiv ℝ f x z ∂(v x) ∂μStar.fst := integral_congr_ae hae_eq
      _ = ∫ p, fderiv ℝ f p.1 p.2 ∂(μStar.fst ⊗ₘ v) :=
          (Measure.integral_compProd hint_comp).symm
      _ = ∫ p, fderiv ℝ f p.1 p.2 ∂μStar := by rw [hv_compProd]
      _ = 0 := hinv f hf hf₀ ⟨C₁, hC₁⟩ hf₂
  obtain ⟨P, _, hP_shift, hP_marg, hP_ae⟩ :=
    exists_stationary_pathMeasure_of_infinitesimal_invariance hfst_supp hM hb₀_meas hb₀_bdd hb₀_inv
  have hP_compProd : ∀ t : ℝ, (P.map (fun γ : C(ℝ, E) ↦ γ t)) ⊗ₘ v = μStar := fun t ↦ by
    rw [hP_marg t, hv_compProd]
  have hb_mem_H : ∀ x ∈ G₀, b x ∈ H x := fun x hx ↦ by
    have hv_H_x : ∀ᵐ z ∂(v x), z ∈ H x := by
      have h0 : v x (H x)ᶜ = 0 := by
        rw [measure_compl (hH_closed x).measurableSet (measure_ne_top _ _), hv_H x, measure_univ]
        simp
      exact ae_iff.2 h0
    exact (hH_conv x).integral_mem (hH_closed x) hv_H_x (hb_int_of_mem x hx)
  refine ⟨v, hv_markov, P, inferInstance, hv_H, hv_compProd, hP_shift, hP_marg,
    hP_compProd, ?_⟩
  filter_upwards [hP_ae, ae_mem_of_marginals hP_marg hG₀_meas hG₀_null] with γ hγ hγ_G₀
  obtain ⟨hγ_lip, hγ_int, hγ_deriv⟩ := hγ
  have hγ_b_eq : ∀ᵐ u : ℝ, b₀ (γ u) = b (γ u) := by
    filter_upwards [hγ_G₀] with u hu
    exact ite_eq_left_iff.2 (fun h ↦ (h hu).elim)
  have hγ_b_int : ∀ s t : ℝ, γ t - γ s = ∫ u in s..t, b (γ u) := fun s t ↦ by
    rw [hγ_int s t]
    exact intervalIntegral.integral_congr_ae (hγ_b_eq.mono fun u hu _ ↦ hu)
  refine ⟨hγ_lip, hγ_b_int, ?_⟩
  filter_upwards [hγ_deriv, hγ_G₀] with t ht ht_G₀
  have hb₀_eq : b₀ (γ t) = b (γ t) := ite_eq_left_iff.2 (fun h ↦ (h ht_G₀).elim)
  refine ⟨?_, hb_mem_H (γ t) ht_G₀⟩
  change HasDerivAt γ (b (γ t)) t
  rw [← hb₀_eq]
  exact ht

/-- **Single-valued graph specialization.** Under the hypotheses of
`exists_stationary_relaxedControl_of_infinitesimal_invariance`, when `μStar` is supported on the
graph `{p | p.2 = g p.1}` of a measurable vector field `g : E → E`, there exists a shift-invariant
Borel probability measure `P` on `C(ℝ, E)` such that `(γ t, g (γ t))` has marginal law `μStar`
for every `t : ℝ` and `P`-a.e. path `γ` is a Lipschitz integral solution of `γ' = g ∘ γ`. -/
theorem exists_stationary_graph_of_infinitesimal_invariance
    {μStar : Measure (E × E)} [IsProbabilityMeasure μStar]
    {R M : ℝ} (hM : 0 ≤ M)
    (hsupp : μStar (Metric.closedBall (0 : E) R ×ˢ Metric.closedBall (0 : E) M)ᶜ = 0)
    {g : E → E} (hg_meas : Measurable g)
    (hgraph : μStar {p : E × E | p.2 = g p.1} = 1)
    (hinv : ∀ f : E → ℝ, ContDiff ℝ 2 f → (∃ C₀, ∀ x, ‖f x‖ ≤ C₀) →
      (∃ C₁, ∀ x, ‖fderiv ℝ f x‖ ≤ C₁) → (∃ C₂, ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ C₂) →
      ∫ p, fderiv ℝ f p.1 p.2 ∂μStar = 0) :
    let _ : MeasurableSpace C(ℝ, E) := borel C(ℝ, E)
    ∃ P : Measure C(ℝ, E),
      IsProbabilityMeasure P ∧
      (∀ s : ℝ, P.map (pathShift s) = P) ∧
      (∀ t : ℝ, P.map (fun γ : C(ℝ, E) ↦ γ t) = μStar.fst) ∧
      (∀ t : ℝ, P.map (fun γ : C(ℝ, E) ↦ (γ t, g (γ t))) = μStar) ∧
      (∀ᵐ (γ : C(ℝ, E)) ∂P,
        (∀ s t : ℝ, ‖γ t - γ s‖ ≤ M * |t - s|) ∧
        (∀ s t : ℝ, γ t - γ s = ∫ u in s..t, g (γ u)) ∧
        (∀ᵐ t : ℝ, HasDerivAt γ (g (γ t)) t)) := by
  let _m : MeasurableSpace C(ℝ, E) := borel C(ℝ, E)
  have _b : BorelSpace C(ℝ, E) := ⟨rfl⟩
  let G_g : Set E := {x : E | ‖g x‖ ≤ M}
  have hG_g_meas : MeasurableSet G_g :=
    measurableSet_le hg_meas.norm measurable_const
  have hgraph_meas : MeasurableSet {p : E × E | p.2 = g p.1} :=
    measurableSet_eq_fun measurable_snd (hg_meas.comp measurable_fst)
  have hae_eq : ∀ᵐ p : E × E ∂μStar, p.2 = g p.1 := by
    have h0 : μStar {p : E × E | p.2 = g p.1}ᶜ = 0 := by
      rw [measure_compl hgraph_meas (measure_ne_top _ _), hgraph, measure_univ]
      simp
    exact ae_iff.2 h0
  have hG_g_null : μStar.fst G_gᶜ = 0 := by
    have hae_M : ∀ᵐ p : E × E ∂μStar, ‖p.2‖ ≤ M := by
      have h0 : μStar {p : E × E | ‖p.2‖ ≤ M}ᶜ = 0 := by
        refine measure_mono_null (fun p hp ↦ ?_) hsupp
        simp only [mem_compl_iff, mem_ofPred_eq, mem_prod, mem_closedBall,
          dist_zero_right, not_and] at hp ⊢
        exact fun _ ↦ hp
      exact ae_iff.2 h0
    have hae_gM : ∀ᵐ p : E × E ∂μStar, ‖g p.1‖ ≤ M := by
      filter_upwards [hae_eq, hae_M] with p hp hM_p
      simpa [hp] using hM_p
    rw [Measure.fst, Measure.map_apply measurable_fst hG_g_meas.compl]
    change μStar (Prod.fst ⁻¹' G_gᶜ) = 0
    rw [← compl_mem_ae_iff]
    exact hae_gM.mono fun p hp ↦ by simpa [G_g] using hp
  let g₀ : E → E := fun x ↦ if x ∈ G_g then g x else 0
  have hg₀_meas : Measurable g₀ := Measurable.ite hG_g_meas hg_meas measurable_const
  have hg₀_bdd : ∀ x, ‖g₀ x‖ ≤ M := fun x ↦ by
    dsimp only [g₀]
    split_ifs with hx
    · exact hx
    · simpa using hM
  have hfst_supp : μStar.fst (Metric.closedBall (0 : E) R)ᶜ = 0 := by
    rw [Measure.fst, Measure.map_apply measurable_fst measurableSet_closedBall.compl]
    refine measure_mono_null ?_ hsupp
    intro p hp
    simp only [mem_preimage, mem_compl_iff, mem_closedBall, dist_zero_right, mem_prod] at hp ⊢
    exact fun ⟨hx, _⟩ ↦ hp hx
  have hg₀_inv : ∀ f : E → ℝ, ContDiff ℝ 2 f → (∃ C₀, ∀ x, ‖f x‖ ≤ C₀) →
      (∃ C₁, ∀ x, ‖fderiv ℝ f x‖ ≤ C₁) → (∃ C₂, ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ C₂) →
      ∫ x, fderiv ℝ f x (g₀ x) ∂μStar.fst = 0 := fun f hf hf₀ hf₁ hf₂ ↦ by
    have hae_g₀ : ∀ᵐ p : E × E ∂μStar, p.2 = g₀ p.1 := by
      have hae_fst : ∀ᵐ p : E × E ∂μStar, p.1 ∈ G_g := by
        have h0 : μStar (Prod.fst ⁻¹' G_gᶜ) = 0 := by
          rw [← Measure.map_apply measurable_fst hG_g_meas.compl]
          exact hG_g_null
        exact ae_iff.2 h0
      filter_upwards [hae_eq, hae_fst] with p hp hG
      rw [hp]
      exact (ite_eq_left_iff.2 (fun h ↦ (h hG).elim)).symm
    have heq : ∫ x, fderiv ℝ f x (g₀ x) ∂μStar.fst = ∫ p, fderiv ℝ f p.1 (g₀ p.1) ∂μStar := by
      have hm : Measurable (fun x : E ↦ fderiv ℝ f x (g₀ x)) :=
        (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := ℝ)).continuous.measurable.comp
          ((hf.continuous_fderiv (by norm_num)).measurable.prodMk hg₀_meas)
      rw [Measure.fst, integral_map measurable_fst.aemeasurable hm.aestronglyMeasurable]
    rw [heq, ← integral_congr_ae (hae_g₀.mono fun p hp ↦ congr_arg (fderiv ℝ f p.1) hp)]
    exact hinv f hf hf₀ hf₁ hf₂
  obtain ⟨P, _, hP_shift, hP_marg, hP_ae⟩ :=
    exists_stationary_pathMeasure_of_infinitesimal_invariance hfst_supp hM hg₀_meas hg₀_bdd hg₀_inv
  have hP_joint : ∀ t : ℝ, P.map (fun γ : C(ℝ, E) ↦ (γ t, g (γ t))) = μStar := fun t ↦ by
    have hm_pair : Measurable (fun x : E ↦ (x, g x)) := measurable_id.prodMk hg_meas
    have hcomp : (fun γ : C(ℝ, E) ↦ (γ t, g (γ t))) =
        (fun x : E ↦ (x, g x)) ∘ (fun γ : C(ℝ, E) ↦ γ t) := rfl
    rw [hcomp, ← Measure.map_map hm_pair (continuous_pathEval t).measurable, hP_marg t]
    have hpush : (fun p : E × E ↦ (p.1, g p.1)) =ᵐ[μStar] id :=
      hae_eq.mono fun p hp ↦ Prod.ext rfl hp.symm
    calc (μStar.fst).map (fun x ↦ (x, g x))
        = (μStar.map Prod.fst).map (fun x ↦ (x, g x)) := rfl
      _ = μStar.map (fun p : E × E ↦ (p.1, g p.1)) :=
          Measure.map_map hm_pair measurable_fst
      _ = μStar.map id := Measure.map_congr hpush
      _ = μStar := Measure.map_id
  refine ⟨P, inferInstance, hP_shift, hP_marg, hP_joint, ?_⟩
  filter_upwards [hP_ae, ae_mem_of_marginals hP_marg hG_g_meas hG_g_null] with γ hγ hγ_Gg
  obtain ⟨hγ_lip, hγ_int, hγ_deriv⟩ := hγ
  have hγ_g_eq : ∀ᵐ u : ℝ, g₀ (γ u) = g (γ u) := by
    filter_upwards [hγ_Gg] with u hu
    exact ite_eq_left_iff.2 (fun h ↦ (h hu).elim)
  have hγ_int_g : ∀ s t : ℝ, γ t - γ s = ∫ u in s..t, g (γ u) := fun s t ↦ by
    rw [hγ_int s t]
    exact intervalIntegral.integral_congr_ae (hγ_g_eq.mono fun u hu _ ↦ hu)
  refine ⟨hγ_lip, hγ_int_g, ?_⟩
  filter_upwards [hγ_deriv, hγ_Gg] with t ht ht_Gg
  have hg₀_eq : g₀ (γ t) = g (γ t) := ite_eq_left_iff.2 (fun h ↦ (h ht_Gg).elim)
  exact hg₀_eq ▸ ht

end StationarySuperposition

section Witnesses

/-- **Non-vacuity witness:** the uniform probability measure on the unit circle in `ℝ²` together
with the bounded rotational drift satisfies all hypotheses of
`exists_stationary_pathMeasure_of_infinitesimal_invariance`, yielding a non-atomic stationary path
measure charging distinct open balls. -/
theorem exists_nondegenerate_stationary_pathMeasure_circle :
    let _ : MeasurableSpace (EuclideanSpace ℝ (Fin 2)) :=
      borel (EuclideanSpace ℝ (Fin 2))
    let e := EuclideanSpace.basisFun (Fin 2) ℝ
    let γ₀ : ℝ → EuclideanSpace ℝ (Fin 2) := fun θ ↦ Real.cos θ • e 0 + Real.sin θ • e 1
    let μ₀ : Measure ℝ := ENNReal.ofReal (2 * Real.pi)⁻¹ •
      (volume.restrict (Set.Icc 0 (2 * Real.pi)))
    let π : Measure (EuclideanSpace ℝ (Fin 2)) := μ₀.map γ₀
    let b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦
      if ‖x‖ ≤ 1 then -⟪e 1, x⟫ • e 0 + ⟪e 0, x⟫ • e 1 else 0
    let _ : MeasurableSpace C(ℝ, EuclideanSpace ℝ (Fin 2)) :=
      borel C(ℝ, EuclideanSpace ℝ (Fin 2))
    0 < π (Metric.ball (e 0) 1) ∧
    0 < π (Metric.ball (-(e 0)) 1) ∧
    ∃ P : Measure C(ℝ, EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure P ∧
      (∀ s : ℝ, P.map (pathShift s) = P) ∧
      (∀ t : ℝ, P.map (fun γ : C(ℝ, EuclideanSpace ℝ (Fin 2)) ↦ γ t) = π) ∧
      (∀ᵐ (γ : C(ℝ, EuclideanSpace ℝ (Fin 2))) ∂P,
        (∀ s t : ℝ, ‖γ t - γ s‖ ≤ 2 * |t - s|) ∧
        (∀ s t : ℝ, γ t - γ s = ∫ u in s..t, b (γ u)) ∧
        (∀ᵐ t : ℝ, HasDerivAt γ (b (γ t)) t)) := by
  let _mE : MeasurableSpace (EuclideanSpace ℝ (Fin 2)) :=
    borel (EuclideanSpace ℝ (Fin 2))
  have _bE : BorelSpace (EuclideanSpace ℝ (Fin 2)) := ⟨rfl⟩
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let γ₀ : ℝ → EuclideanSpace ℝ (Fin 2) := fun θ ↦ Real.cos θ • e 0 + Real.sin θ • e 1
  let μ₀ : Measure ℝ := ENNReal.ofReal (2 * Real.pi)⁻¹ •
    (volume.restrict (Set.Icc 0 (2 * Real.pi)))
  let π : Measure (EuclideanSpace ℝ (Fin 2)) := μ₀.map γ₀
  let b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦
    if ‖x‖ ≤ 1 then -⟪e 1, x⟫ • e 0 + ⟪e 0, x⟫ • e 1 else 0
  let _m : MeasurableSpace C(ℝ, EuclideanSpace ℝ (Fin 2)) :=
    borel C(ℝ, EuclideanSpace ℝ (Fin 2))
  have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
  have hγ₀_cont : Continuous γ₀ :=
    (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
  have hμ₀_prob : IsProbabilityMeasure μ₀ := by
    refine ⟨?_⟩
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
      ← ENNReal.ofReal_mul (inv_nonneg.2 h2pi.le), inv_mul_cancel₀ h2pi.ne', ENNReal.ofReal_one]
  have hπ_prob : IsProbabilityMeasure π :=
    ⟨by rw [Measure.map_apply hγ₀_cont.measurable MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hγ₀_norm : ∀ θ : ℝ, ‖γ₀ θ‖ = 1 := fun θ ↦ by
    have hsq : ‖γ₀ θ‖ ^ 2 = 1 := by
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      have he0 : ‖e 0‖ = 1 := e.orthonormal.1 0
      have he1 : ‖e 1‖ = 1 := e.orthonormal.1 1
      have hperp01 : ⟪e 0, e 1⟫ = 0 := e.orthonormal.2 h01
      have hperp10 : ⟪e 1, e 0⟫ = 0 := e.orthonormal.2 h10
      rw [norm_sq_eq_re_inner (𝕜 := ℝ)]
      simp only [γ₀, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        conj_trivial, real_inner_self_eq_norm_sq, he0, he1, hperp01, hperp10, RCLike.re_to_real]
      nlinarith [Real.cos_sq_add_sin_sq θ]
    nlinarith [norm_nonneg (γ₀ θ)]
  have hsupp : π (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ = 0 := by
    rw [Measure.map_apply hγ₀_cont.measurable isClosed_closedBall.measurableSet.compl]
    have hempty : γ₀ ⁻¹' (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ = ∅ := by
      ext θ
      simp [Metric.mem_closedBall, dist_zero_right, hγ₀_norm θ]
    rw [hempty, measure_empty]
  have hb_meas : Measurable b := by
    have hm1 : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ≤ 1} :=
      measurableSet_le measurable_norm measurable_const
    have hm2 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
        -⟪e 1, x⟫ • e 0 + ⟪e 0, x⟫ • e 1) :=
      ((Continuous.inner (𝕜 := ℝ) continuous_const continuous_id).neg.smul continuous_const).add
        ((Continuous.inner (𝕜 := ℝ) continuous_const continuous_id).smul continuous_const)
    exact Measurable.ite hm1 hm2.measurable measurable_const
  have hb_bdd : ∀ x : EuclideanSpace ℝ (Fin 2), ‖b x‖ ≤ 2 := fun x ↦ by
    dsimp only [b]
    split_ifs with hx
    · calc ‖-⟪e 1, x⟫ • e 0 + ⟪e 0, x⟫ • e 1‖
          ≤ ‖-⟪e 1, x⟫ • e 0‖ + ‖⟪e 0, x⟫ • e 1‖ := norm_add_le _ _
        _ = |⟪e 1, x⟫| * ‖e 0‖ + |⟪e 0, x⟫| * ‖e 1‖ := by
            simp [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖e 1‖ * ‖x‖ * ‖e 0‖ + ‖e 0‖ * ‖x‖ * ‖e 1‖ := by
            refine add_le_add
              (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _))
              (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _))
        _ ≤ 1 * 1 * 1 + 1 * 1 * 1 := by
            simp only [e.orthonormal.1 0, e.orthonormal.1 1, mul_one, one_mul]
            exact add_le_add hx hx
        _ = 2 := by norm_num
    · norm_num
  have hb_eq : ∀ θ : ℝ, b (γ₀ θ) = -Real.sin θ • e 0 + Real.cos θ • e 1 := fun θ ↦ by
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have he00 : ⟪e 0, e 0⟫ = 1 := by simp [e.orthonormal.1 0]
    have he11 : ⟪e 1, e 1⟫ = 1 := by simp [e.orthonormal.1 1]
    simp only [b, hγ₀_norm θ, le_refl, ↓reduceIte, γ₀, inner_add_right, inner_smul_right,
      e.orthonormal.2 h01, e.orthonormal.2 h10, he00, he11, mul_zero, mul_one, zero_add, add_zero]
  have hb_fderiv : ∀ θ : ℝ,
      HasFDerivAt γ₀
        (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (b (γ₀ θ))) θ := fun θ ↦ by
    have h1 := ((Real.hasDerivAt_cos θ).hasFDerivAt).smul_const (e 0)
    have h2 := ((Real.hasDerivAt_sin θ).hasFDerivAt).smul_const (e 1)
    rw [hb_eq θ]
    convert h1.add h2 using 1
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [neg_smul, smul_add, smul_smul]
  have hinv : ∀ f : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ 2 f →
      (∃ C₀, ∀ x, ‖f x‖ ≤ C₀) → (∃ C₁, ∀ x, ‖fderiv ℝ f x‖ ≤ C₁) →
      (∃ C₂, ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ C₂) →
      ∫ x, fderiv ℝ f x (b x) ∂π = 0 := fun f hf _ _ _ ↦ by
    have hm : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ f x (b x)) :=
      ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 2))
        (F := ℝ)).continuous.measurable.comp
        ((hf.continuous_fderiv (by norm_num)).measurable.prodMk hb_meas))
    have hcont_c : Continuous (fun θ : ℝ ↦ fderiv ℝ f (γ₀ θ) (b (γ₀ θ))) := by
      have hcomp : (fun θ : ℝ ↦ fderiv ℝ f (γ₀ θ) (b (γ₀ θ))) =
          fun θ ↦ fderiv ℝ f (γ₀ θ) (-Real.sin θ • e 0 + Real.cos θ • e 1) := by
        ext θ
        rw [hb_eq θ]
      rw [hcomp]
      exact (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 2))
        (F := ℝ)).continuous.comp
        (((hf.continuous_fderiv (by norm_num)).comp hγ₀_cont).prodMk
          (((Real.continuous_sin.neg).smul continuous_const).add
            (Real.continuous_cos.smul continuous_const)))
    have hderiv_comp : ∀ θ ∈ Set.uIcc 0 (2 * Real.pi),
        HasDerivAt (f ∘ γ₀) (fderiv ℝ f (γ₀ θ) (b (γ₀ θ))) θ := fun θ _ ↦ by
      have hcomp_fd := ((hf.differentiable (by norm_num) (γ₀ θ)).hasFDerivAt).comp θ (hb_fderiv θ)
      simpa using hcomp_fd.hasDerivAt
    have hftc : ∫ θ in (0 : ℝ)..(2 * Real.pi), fderiv ℝ f (γ₀ θ) (b (γ₀ θ)) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_comp
        (hcont_c.intervalIntegrable _ _)]
      have hper : γ₀ (2 * Real.pi) = γ₀ 0 := by
        simp [γ₀, Real.cos_two_pi, Real.sin_two_pi]
      rw [Function.comp_apply, Function.comp_apply, hper, sub_self]
    calc ∫ x, fderiv ℝ f x (b x) ∂π
        = ∫ θ, fderiv ℝ f (γ₀ θ) (b (γ₀ θ)) ∂μ₀ :=
          integral_map hγ₀_cont.aemeasurable hm.aestronglyMeasurable
      _ = (2 * Real.pi)⁻¹ * ∫ θ in Set.Icc 0 (2 * Real.pi),
            fderiv ℝ f (γ₀ θ) (b (γ₀ θ)) := by
          rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.2 h2pi.le), smul_eq_mul]
      _ = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            fderiv ℝ f (γ₀ θ) (b (γ₀ θ)) := by
          rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h2pi.le]
      _ = 0 := by rw [hftc, mul_zero]
  have hball_pos : ∀ {θ₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)},
      θ₀ ∈ Set.Ico 0 (2 * Real.pi) → γ₀ θ₀ = x₀ →
      0 < π (Metric.ball x₀ 1) := fun {θ₀ x₀} hθ₀ hx₀ ↦ by
    have hnhds : γ₀ ⁻¹' Metric.ball x₀ 1 ∈ 𝓝 θ₀ :=
      (hγ₀_cont.continuousAt (x := θ₀)).preimage_mem_nhds
        (Metric.isOpen_ball.mem_nhds (hx₀ ▸ Metric.mem_ball_self zero_lt_one))
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.1 hnhds
    let η := min δ (2 * Real.pi - θ₀)
    have hη_pos : 0 < η := lt_min hδ_pos (sub_pos.2 hθ₀.2)
    have hsub : Set.Ioo θ₀ (θ₀ + η) ⊆ Set.Icc 0 (2 * Real.pi) ∩ γ₀ ⁻¹' Metric.ball x₀ 1 := by
      intro θ hθ
      refine ⟨⟨hθ₀.1.trans hθ.1.le,
        hθ.2.le.trans (by linarith [min_le_right δ (2 * Real.pi - θ₀)])⟩, hδ_sub ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 hθ.1)]
      exact (sub_lt_iff_lt_add'.2 hθ.2).trans_le (min_le_left _ _)
    have hvol_pos :
        0 < (volume.restrict (Set.Icc 0 (2 * Real.pi))) (γ₀ ⁻¹' Metric.ball x₀ 1) := by
      rw [Measure.restrict_apply (Metric.isOpen_ball.measurableSet.preimage hγ₀_cont.measurable)]
      calc 0 < volume (Set.Ioo θ₀ (θ₀ + η)) := by simp [Real.volume_Ioo, hη_pos]
        _ ≤ volume (γ₀ ⁻¹' Metric.ball x₀ 1 ∩ Set.Icc 0 (2 * Real.pi)) :=
            measure_mono (fun θ hθ ↦ ⟨(hsub hθ).2, (hsub hθ).1⟩)
    rw [Measure.map_apply hγ₀_cont.measurable Metric.isOpen_ball.measurableSet]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (inv_pos.2 h2pi)).ne' hvol_pos.ne'
  have hpos1 : 0 < π (Metric.ball (e 0) 1) :=
    hball_pos ⟨le_rfl, h2pi⟩ (by simp [γ₀])
  have hpos2 : 0 < π (Metric.ball (-(e 0)) 1) :=
    hball_pos ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩ (by simp [γ₀])
  obtain ⟨P, hP_prob, hP_shift, hP_marg, hP_ae⟩ :=
    exists_stationary_pathMeasure_of_infinitesimal_invariance
      hsupp (by norm_num) hb_meas hb_bdd hinv
  exact ⟨hpos1, hpos2, P, hP_prob, hP_shift, hP_marg, hP_ae⟩

/-- **Negative sharpness witness:** on `ℝ`, the Dirac mass `Measure.dirac 0` with constant unit
drift `b = fun _ ↦ 1` violates stationary infinitesimal invariance (witnessed by `Real.sin`) and
admits no probability measure on `C(ℝ, ℝ)` with marginals `Measure.dirac 0` concentrated on
integral solutions of `γ' = 1`. -/
theorem not_exists_stationary_pathMeasure_dirac_unit_drift :
    let π : Measure ℝ := Measure.dirac 0
    let b : ℝ → ℝ := fun _ ↦ 1
    let _ : MeasurableSpace C(ℝ, ℝ) := borel C(ℝ, ℝ)
    (∃ f : ℝ → ℝ, ContDiff ℝ 2 f ∧ (∃ C₀, ∀ x, ‖f x‖ ≤ C₀) ∧
      (∃ C₁, ∀ x, ‖fderiv ℝ f x‖ ≤ C₁) ∧ (∃ C₂, ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ C₂) ∧
      ∫ x, fderiv ℝ f x (b x) ∂π ≠ 0) ∧
    ¬ ∃ P : Measure C(ℝ, ℝ),
      IsProbabilityMeasure P ∧
      (∀ t : ℝ, P.map (fun γ : C(ℝ, ℝ) ↦ γ t) = π) ∧
      (∀ᵐ (γ : C(ℝ, ℝ)) ∂P, γ 1 - γ 0 = ∫ u in (0 : ℝ)..1, b (γ u)) := by
  let π : Measure ℝ := Measure.dirac 0
  let b : ℝ → ℝ := fun _ ↦ 1
  let _m : MeasurableSpace C(ℝ, ℝ) := borel C(ℝ, ℝ)
  have _b : BorelSpace C(ℝ, ℝ) := ⟨rfl⟩
  refine ⟨⟨Real.sin, (Real.contDiff_sin : ContDiff ℝ ⊤ Real.sin).of_le (by simp),
    ⟨1, fun x ↦ Real.abs_sin_le_one x⟩,
    ⟨1, fun x ↦ ?_⟩, ⟨1, fun x ↦ ?_⟩, ?_⟩, ?_⟩
  · have hfd : fderiv ℝ Real.sin x = Real.cos x • ContinuousLinearMap.id ℝ ℝ := by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp [(Real.hasDerivAt_sin x).hasFDerivAt.fderiv, smul_eq_mul, mul_comm]
    rw [hfd, norm_smul, norm_id, mul_one, Real.norm_eq_abs]
    exact Real.abs_cos_le_one x
  · refine ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun m ↦ ?_
    have heq : (fun y : ℝ ↦ fderiv ℝ Real.sin y) =
        fun y ↦ Real.cos y • ContinuousLinearMap.id ℝ ℝ := by
      funext y
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp [(Real.hasDerivAt_sin y).hasFDerivAt.fderiv, smul_eq_mul, mul_comm]
    have hd2 : HasDerivAt (fun y : ℝ ↦ fderiv ℝ Real.sin y)
        ((-Real.sin x) • ContinuousLinearMap.id ℝ ℝ) x := by
      rw [heq]
      exact (Real.hasDerivAt_cos x).smul_const (ContinuousLinearMap.id ℝ ℝ)
    rw [iteratedFDeriv_two_apply, hd2.hasFDerivAt.fderiv]
    simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, Real.norm_eq_abs, Fin.prod_univ_two]
    calc |(m 0 * (-Real.sin x * m 1))| = |Real.sin x| * (|m 0| * |m 1|) := by
          rw [abs_mul, abs_mul, abs_neg]; ring
      _ ≤ 1 * (|m 0| * |m 1|) :=
          mul_le_mul_of_nonneg_right (Real.abs_sin_le_one x) (by positivity)
      _ = 1 * (‖m 0‖ * ‖m 1‖) := by simp [Real.norm_eq_abs]
  · change ∫ x, fderiv ℝ Real.sin x (1 : ℝ) ∂(Measure.dirac 0) ≠ 0
    rw [integral_dirac _ 0]
    simp [(Real.hasDerivAt_sin 0).hasFDerivAt.fderiv]
  · rintro ⟨P, hP_prob, hP_marg, hP_ae⟩
    have h0 : ∀ᵐ (γ : C(ℝ, ℝ)) ∂P, γ 0 = 0 := by
      have hmap := hP_marg 0
      have hnull : P {γ : C(ℝ, ℝ) | γ 0 = 0}ᶜ = 0 := by
        change P ((fun γ : C(ℝ, ℝ) ↦ γ 0) ⁻¹' ({0} : Set ℝ)ᶜ) = 0
        rw [← Measure.map_apply (continuous_pathEval 0).measurable
          (MeasurableSet.singleton 0).compl, hmap]
        simp
      exact ae_iff.2 hnull
    have h1 : ∀ᵐ (γ : C(ℝ, ℝ)) ∂P, γ 1 = 0 := by
      have hmap := hP_marg 1
      have hnull : P {γ : C(ℝ, ℝ) | γ 1 = 0}ᶜ = 0 := by
        change P ((fun γ : C(ℝ, ℝ) ↦ γ 1) ⁻¹' ({0} : Set ℝ)ᶜ) = 0
        rw [← Measure.map_apply (continuous_pathEval 1).measurable
          (MeasurableSet.singleton 0).compl, hmap]
        simp
      exact ae_iff.2 hnull
    have hall : ∀ᵐ (γ : C(ℝ, ℝ)) ∂P, False := by
      filter_upwards [h0, h1, hP_ae] with γ hγ0 hγ1 hγ_int
      simp [hγ0, hγ1] at hγ_int
    have hu : P univ = 0 := by simpa using ae_iff.1 hall
    simp at hu

end Witnesses

end MeasureTheory
