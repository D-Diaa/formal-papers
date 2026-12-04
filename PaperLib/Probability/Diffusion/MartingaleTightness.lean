/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Diffusion.EllipticMartingaleUniqueness
public import PaperLib.Probability.Diffusion.FellerDiffusion
public import PaperLib.Probability.Diffusion.Generator
public import PaperLib.Probability.Diffusion.MartingaleProblem
public import PaperLib.Probability.Diffusion.PathSpaceDuhamel
public import PaperLib.Probability.FunctionalLimit.Modulus

import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.DyadicChaining
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Martingale Tightness for Bounded-Coefficient Diffusions

This module develops general continuous-path martingale transfer, stopped sampling, and
fourth-moment tightness criteria for multivariate diffusions with bounded continuous coefficients
(under standard Lean axioms):

1. **Canonical path-space martingale transfer and stopped sampling**:
   `PaperLib.ProbabilityTheory.canonical_martingale_of_ae_continuous`,
   `PaperLib.ProbabilityTheory.integral_mul_stopped_sub_eq_zero`, and
   `PaperLib.ProbabilityTheory.martingale_of_cylinder_integral_eq_zero`.
2. **Fourth-moment dyadic modulus-of-continuity bound**:
   `PaperLib.ProbabilityTheory.measure_modulusOfContinuity_ge_le_of_fourth_moment`.
3. **Smooth product cutoffs and uniform compact containment**:
   `PaperLib.ProbabilityTheory.smoothCutoffFin` and
   `PaperLib.ProbabilityTheory.compact_containment_of_canonical_martingales`.

## Main declarations

* `PaperLib.ProbabilityTheory.canonical_martingale_of_ae_continuous`,
  `PaperLib.ProbabilityTheory.integral_mul_stopped_sub_eq_zero`,
  `PaperLib.ProbabilityTheory.martingale_of_cylinder_integral_eq_zero`.
* `PaperLib.ProbabilityTheory.measure_modulusOfContinuity_ge_le_of_fourth_moment`.
* `PaperLib.ProbabilityTheory.smoothCutoffFin`,
  `PaperLib.ProbabilityTheory.compact_containment_of_canonical_martingales`.

## References

* D. W. Stroock and S. R. S. Varadhan, *Multidimensional Diffusion Processes*, Grundlehren math.
  Wiss. **233**, Springer-Verlag, Berlin–New York, 1979, Ch. 1 and Ch. 6.
* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley
  Series in Probability and Mathematical Statistics, John Wiley & Sons, New York, 1986,
  Ch. 3–4.
* G. A. Pavliotis and A. M. Stuart, *Multiscale Methods: Averaging and Homogenization*, Texts in
  Applied Mathematics **53**, Springer, New York, 2008, Ch. 10 and §17.4.

* `\label{mt:sec}`: section overview.
* `\label{mt:prop-canonical-martingale}`:
  `PaperLib.ProbabilityTheory.canonical_martingale_of_ae_continuous`,
  `PaperLib.ProbabilityTheory.integral_mul_stopped_sub_eq_zero`,
  `PaperLib.ProbabilityTheory.martingale_of_cylinder_integral_eq_zero`.
* `\label{mt:thm-tightness}`:
  `PaperLib.ProbabilityTheory.measure_modulusOfContinuity_ge_le_of_fourth_moment`,
  `PaperLib.ProbabilityTheory.smoothCutoffFin`,
  `PaperLib.ProbabilityTheory.compact_containment_of_canonical_martingales`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal Interval Matrix NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Canonical Path-Space Martingale Criteria and Stopped Sampling -/

section CanonicalMartingale

private lemma continuous_intervalIntegral_eval {S : Type*} [PseudoMetricSpace S]
    {g : S → ℝ} (hg : Continuous g) {M : ℝ} (hM : ∀ x, |g x| ≤ M) (t : ℝ≥0) :
    Continuous (fun γ : C(ℝ≥0, S) ↦ ∫ r in (0 : ℝ)..(t : ℝ), g (γ r.toNNReal)) := by
  let incl : C(Set.Icc (0 : ℝ≥0) t, ℝ≥0) := ⟨Subtype.val, continuous_subtype_val⟩
  let Φ : C(Set.Icc (0 : ℝ≥0) t, S) → ℝ := fun γ ↦
    ∫ r in Set.Ioc (0 : ℝ) (t : ℝ), g (γ ⟨min r.toNNReal t, ⟨zero_le, min_le_right _ _⟩⟩)
  have hΦ_eq (γ : C(ℝ≥0, S)) :
      ∫ r in (0 : ℝ)..(t : ℝ), g (γ r.toNNReal) = Φ (γ.comp incl) := by
    rw [intervalIntegral.integral_of_le t.coe_nonneg]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    have hle : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hr.2
    simp [incl, min_eq_left hle]
  have hΦ_cont : Continuous Φ := by
    refine continuous_iff_seqContinuous.mpr fun u γ hu ↦ ?_
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ M)
      (fun n ↦ ?_) (integrableOn_const (by simp))
      (fun n ↦ ae_of_all _ fun r ↦ (Real.norm_eq_abs _).trans_le (hM _))
      (ae_of_all _ fun r ↦ ?_)
    · have hc : Continuous (fun r : ℝ ↦
          g (u n ⟨min r.toNNReal t, ⟨zero_le, min_le_right _ _⟩⟩)) :=
        hg.comp ((u n).continuous.comp (Continuous.subtype_mk
          (continuous_real_toNNReal.min continuous_const) _))
      exact hc.aestronglyMeasurable
    · let pt : Set.Icc (0 : ℝ≥0) t := ⟨min r.toNNReal t, ⟨zero_le, min_le_right _ _⟩⟩
      exact (hg.tendsto (γ pt)).comp ((continuous_eval_const pt).tendsto γ |>.comp hu)
  have heq : (fun γ : C(ℝ≥0, S) ↦ ∫ r in (0 : ℝ)..(t : ℝ), g (γ r.toNNReal)) =
      Φ ∘ (ContinuousMap.comp · incl) := funext hΦ_eq
  rw [heq]
  exact hΦ_cont.comp (ContinuousMap.continuous_precomp incl)

private lemma stronglyMeasurable_intervalIntegral_pathFiltration {S : Type*}
    [MetricSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    {g : S → ℝ} (hg : Continuous g) {M : ℝ} (hM : ∀ x, |g x| ≤ M) (t : ℝ≥0) :
    StronglyMeasurable[pathFiltration S t]
      (fun γ : C(ℝ≥0, S) ↦ ∫ r in (0 : ℝ)..(t : ℝ), g (γ r.toNNReal)) := by
  have heq : (fun γ : C(ℝ≥0, S) ↦ ∫ r in (0 : ℝ)..(t : ℝ), g (γ r.toNNReal)) =
      (fun γ : C(ℝ≥0, S) ↦ ∫ r in (0 : ℝ)..(t : ℝ), g (γ r.toNNReal)) ∘ pathStop t := by
    ext γ
    simp only [Function.comp_apply]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le t.coe_nonneg] at hr
    have hle : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hr.2
    simp [pathStop_apply, min_eq_left hle]
  rw [heq]
  exact (continuous_intervalIntegral_eval hg hM t).measurable.comp
    (measurable_pathStop_pathFiltration t) |>.stronglyMeasurable

private lemma exists_mem_filtration_ae_eq_preimage_continuousPathOf
    {S Ω : Type*} [TopologicalSpace S] [SecondCountableTopology S] [MetrizableSpace S]
    [MeasurableSpace S] [BorelSpace S] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {X : ℝ≥0 → Ω → S}
    (had : Adapted ℱ X) (hcont : ∀ᵐ om ∂P, Continuous (fun t ↦ X t om))
    {s : ℝ≥0} {E : Set C(ℝ≥0, S)} (hE : MeasurableSet[pathFiltration S s] E) :
    ∃ B : Set Ω, MeasurableSet[ℱ s] B ∧
      (continuousPathOf X ⁻¹' E : Set Ω) =ᵐ[P] B := by
  let m' : MeasurableSpace C(ℝ≥0, S) :=
    { MeasurableSet' := fun E ↦ ∃ B : Set Ω, MeasurableSet[ℱ s] B ∧
        (continuousPathOf X ⁻¹' E : Set Ω) =ᵐ[P] B
      measurableSet_empty := ⟨∅, @MeasurableSet.empty _ (ℱ s), by simp⟩
      measurableSet_compl := fun E ⟨B, hB, hEq⟩ ↦
        ⟨Bᶜ, hB.compl, by
          filter_upwards [hEq] with om hom
          simp only [Set.preimage_compl, Set.mem_compl_iff] at hom ⊢
          exact not_congr hom⟩
      measurableSet_iUnion := fun f hf ↦ by
        choose B hB hEq using hf
        refine ⟨⋃ n, B n, MeasurableSet.iUnion hB, ?_⟩
        filter_upwards [ae_all_iff.mpr hEq] with om hom
        simp only [Set.preimage_iUnion, Set.mem_iUnion]
        exact exists_congr hom }
  have hle : pathFiltration S s ≤ m' := by
    rw [pathFiltration_def]
    refine iSup₂_le fun r hr E hE' ↦ ?_
    rcases hE' with ⟨U, hU, rfl⟩
    refine ⟨X r ⁻¹' U, ℱ.mono hr _ (had r hU), ?_⟩
    filter_upwards [hcont] with om hom
    simp [Set.mem_preimage, continuousPathOf_apply_of_continuous hom]
  exact hle E hE

/-- Pushing an adapted, a.s. continuous Dynkin martingale forward along `continuousPathOf X`
produces a bounded continuous martingale with respect to `pathFiltration S`. -/
theorem canonical_martingale_of_ae_continuous
    {S Ω : Type*} [MetricSpace S] [SecondCountableTopology S]
    [MeasurableSpace S] [BorelSpace S] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → S} (had : Adapted ℱ X)
    (hcont : ∀ᵐ om ∂P, Continuous (fun t ↦ X t om))
    {f g : S → ℝ} (hf : Continuous f) (hg : Continuous g)
    {Mf Mg : ℝ} (hMf : ∀ x, |f x| ≤ Mf) (hMg : ∀ x, |g x| ≤ Mg)
    (hmart : Martingale (fun t om ↦ f (X t om) - f (X 0 om) -
      ∫ r in (0 : ℝ)..(t : ℝ), g (X r.toNNReal om)) ℱ P) :
    Martingale (fun t (γ : C(ℝ≥0, S)) ↦ f (γ t) - f (γ 0) -
      ∫ r in (0 : ℝ)..(t : ℝ), g (γ r.toNNReal))
      (pathFiltration S) (P.map (continuousPathOf X)) := by
  let M : ℝ≥0 → C(ℝ≥0, S) → ℝ := fun t γ ↦
    f (γ t) - f (γ 0) - ∫ r in (0 : ℝ)..(t : ℝ), g (γ r.toNNReal)
  let M₀ : ℝ≥0 → Ω → ℝ := fun t om ↦
    f (X t om) - f (X 0 om) - ∫ r in (0 : ℝ)..(t : ℝ), g (X r.toNNReal om)
  have hX_meas : ∀ t : ℝ≥0, Measurable (X t) := fun t ↦ (had t).mono (ℱ.le t) le_rfl
  have hae_path : AEMeasurable (continuousPathOf X) P :=
    aemeasurable_continuousPathOf hX_meas hcont
  have hM_adp : StronglyAdapted (pathFiltration S) M := fun t ↦ by
    have h1 : StronglyMeasurable[pathFiltration S t] (fun γ : C(ℝ≥0, S) ↦ f (γ t)) :=
      (hf.measurable.comp (measurable_eval_pathFiltration t)).stronglyMeasurable
    have h2 : StronglyMeasurable[pathFiltration S t] (fun γ : C(ℝ≥0, S) ↦ f (γ 0)) :=
      (hf.measurable.comp ((measurable_eval_pathFiltration 0).mono
        ((pathFiltration S).mono zero_le) le_rfl)).stronglyMeasurable
    exact (h1.sub h2).sub (stronglyMeasurable_intervalIntegral_pathFiltration hg hMg t)
  have hM_cont_path (t : ℝ≥0) : Continuous (M t) :=
    ((hf.comp (continuous_eval_const t)).sub (hf.comp (continuous_eval_const 0))).sub
      (continuous_intervalIntegral_eval hg hMg t)
  have hM_bdd (t : ℝ≥0) (γ : C(ℝ≥0, S)) : |M t γ| ≤ 2 * Mf + (t : ℝ) * Mg := by
    have hint : |∫ r in (0 : ℝ)..(t : ℝ), g (γ r.toNNReal)| ≤ Mg * (t : ℝ) := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (t : ℝ))
        (f := fun r ↦ g (γ r.toNNReal)) (C := Mg) fun r _ ↦ (Real.norm_eq_abs _).trans_le (hMg _)
      rwa [Real.norm_eq_abs, sub_zero, abs_of_nonneg t.coe_nonneg] at h1
    have hsub : |f (γ t) - f (γ 0)| ≤ 2 * Mf := by
      calc |f (γ t) - f (γ 0)| ≤ |f (γ t)| + |f (γ 0)| := abs_sub _ _
        _ ≤ Mf + Mf := add_le_add (hMf _) (hMf _)
        _ = 2 * Mf := by ring
    calc |M t γ| ≤ |f (γ t) - f (γ 0)| + |∫ r in (0 : ℝ)..(t : ℝ), g (γ r.toNNReal)| :=
          abs_sub _ _
      _ ≤ 2 * Mf + Mg * (t : ℝ) := add_le_add hsub hint
      _ = 2 * Mf + (t : ℝ) * Mg := by ring
  have : IsProbabilityMeasure (P.map (continuousPathOf X)) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hae_path MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hM_int (t : ℝ≥0) : Integrable (M t) (P.map (continuousPathOf X)) :=
    Integrable.of_bound (hM_cont_path t).aestronglyMeasurable (2 * Mf + (t : ℝ) * Mg)
      (ae_of_all _ fun γ ↦ (Real.norm_eq_abs _).trans_le (hM_bdd t γ))
  refine ⟨hM_adp, fun s t hst ↦ ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((pathFiltration S).le s) (hM_int t)
    (fun E _ _ ↦ (hM_int s).integrableOn) (fun E hE _ ↦ ?_)
    (hM_adp s).aestronglyMeasurable).symm
  have hE_top : MeasurableSet E := (pathFiltration S).le s E hE
  obtain ⟨B, hB, hEqB⟩ := exists_mem_filtration_ae_eq_preimage_continuousPathOf had hcont hE
  have hcomp_eq (u : ℝ≥0) : (fun om ↦ M u (continuousPathOf X om)) =ᵐ[P] M₀ u := by
    filter_upwards [hcont] with om hom
    simp only [M, M₀, continuousPathOf_apply_of_continuous hom]
  have hset_eq (u : ℝ≥0) :
      ∫ γ in E, M u γ ∂(P.map (continuousPathOf X)) = ∫ om in B, M₀ u om ∂P := by
    rw [setIntegral_map hE_top (hM_cont_path u).aestronglyMeasurable hae_path]
    rw [setIntegral_congr_set hEqB]
    exact setIntegral_congr_ae (ℱ.le s B hB) (by
      filter_upwards [hcomp_eq u] with om hom _ using hom)
  rw [hset_eq s, hset_eq t]
  simpa only [M₀] using hmart.setIntegral_eq hst hB

/-- **Shifted stopped-martingale sampling**: if `M` is a bounded continuous `ℱ`-martingale,
`H` is bounded and `ℱ s`-measurable, and `τ ≤ T` is a stopping time, then for every
`s ≤ u ≤ T`, `∫ ω, H ω * (M (min u (τ ω)) ω - M (min s (τ ω)) ω) ∂μ = 0`. -/
theorem integral_mul_stopped_sub_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω} [IsFiniteMeasure μ]
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ μ)
    (hM_cont : ∀ ω, Continuous (fun t ↦ M t ω)) {T C : ℝ≥0}
    (hM_bdd : ∀ t ≤ T + 1, ∀ ω, |M t ω| ≤ (C : ℝ))
    {s u : ℝ≥0} (hsu : s ≤ u) (huT : u ≤ T)
    {H : Ω → ℝ} (hH_meas : StronglyMeasurable[ℱ s] H) {CH : ℝ≥0}
    (hH_bdd : ∀ ω, |H ω| ≤ (CH : ℝ))
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (hτ_le : ∀ ω, τ ω ≤ T) :
    ∫ ω, H ω * (M (min u (τ ω)) ω - M (min s (τ ω)) ω) ∂μ = 0 := by
  let N : ℝ≥0 → Ω → ℝ := fun r ω ↦ H ω * (M (max r s) ω - M s ω)
  have hN_int (r : ℝ≥0) : Integrable (N r) μ := by
    have hdiff : Integrable (fun ω ↦ M (max r s) ω - M s ω) μ :=
      (hM.integrable (max r s)).sub (hM.integrable s)
    exact hdiff.bdd_mul (c := (CH : ℝ)) (hH_meas.mono (ℱ.le s)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ (Real.norm_eq_abs _).trans_le (hH_bdd ω))
  have hN_adp : StronglyAdapted ℱ N := fun r ↦ by
    rcases le_or_gt r s with hrs | hsr
    · have hzero : N r = 0 := funext fun ω ↦ by simp [N, max_eq_right hrs]
      rw [hzero]; exact stronglyMeasurable_zero
    · have hEq : N r = fun ω ↦ H ω * (M r ω - M s ω) := funext fun ω ↦ by
        simp [N, max_eq_left hsr.le]
      rw [hEq]
      exact (hH_meas.mono (ℱ.mono hsr.le)).mul
        ((hM.stronglyAdapted r).sub ((hM.stronglyAdapted s).mono (ℱ.mono hsr.le)))
  have hN_mart : Martingale N ℱ μ := by
    refine ⟨hN_adp, fun r₁ r₂ hr ↦ ?_⟩
    refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le r₁) (hN_int r₂)
      (fun E _ _ ↦ (hN_int r₁).integrableOn) (fun E hE _ ↦ ?_)
      (hN_adp r₁).aestronglyMeasurable).symm
    rcases le_or_gt r₂ s with hr₂s | hsr₂
    · have h1 : N r₁ = 0 := funext fun ω ↦ by simp [N, max_eq_right (hr.trans hr₂s)]
      have h2 : N r₂ = 0 := funext fun ω ↦ by simp [N, max_eq_right hr₂s]
      simp [h1, h2]
    · rcases le_or_gt r₁ s with hr₁s | hsr₁
      · have h1 : N r₁ = 0 := funext fun ω ↦ by simp [N, max_eq_right hr₁s]
        have h2 : N r₂ = fun ω ↦ H ω * (M r₂ ω - M s ω) := funext fun ω ↦ by
          simp [N, max_eq_left hsr₂.le]
        rw [h1, h2]
        simp only [Pi.zero_apply, integral_zero]
        have hEs : MeasurableSet[ℱ s] E := ℱ.mono hr₁s E hE
        have hH_ind : StronglyMeasurable[ℱ s] (E.indicator H) := hH_meas.indicator hEs
        have hce : μ[fun ω ↦ (E.indicator H ω) * (M r₂ ω - M s ω) | ℱ s] =ᵐ[μ]
            fun ω ↦ (E.indicator H ω) * μ[fun ω ↦ M r₂ ω - M s ω | ℱ s] ω := by
          refine condExp_mul_of_stronglyMeasurable_left hH_ind ?_
            ((hM.integrable r₂).sub (hM.integrable s))
          exact ((hM.integrable r₂).sub (hM.integrable s)).bdd_mul (c := (CH : ℝ))
            (hH_ind.mono (ℱ.le s)).aestronglyMeasurable
            (ae_of_all _ fun ω ↦ by
              by_cases hω : ω ∈ E
              · simpa [Set.indicator_of_mem hω, Real.norm_eq_abs] using hH_bdd ω
              · simp [Set.indicator_of_notMem hω])
        have hzero_ce : μ[fun ω ↦ M r₂ ω - M s ω | ℱ s] =ᵐ[μ] 0 := by
          have hs_ce := condExp_of_stronglyMeasurable (ℱ.le s) (hM.stronglyAdapted s)
            (hM.integrable s)
          filter_upwards [condExp_sub (hM.integrable r₂) (hM.integrable s) (ℱ s),
            hM.condExp_ae_eq hsr₂.le] with ω h1 h2
          change μ[M r₂ - M s | ℱ s] ω = 0
          simp [h1, h2, hs_ce]
        have hEq_ind : ∫ ω in E, H ω * (M r₂ ω - M s ω) ∂μ =
            ∫ ω, E.indicator H ω * (M r₂ ω - M s ω) ∂μ := by
          rw [← integral_indicator (ℱ.le r₁ E hE)]
          congr 1; ext ω; by_cases hω : ω ∈ E <;> simp [Set.indicator, hω]
        rw [hEq_ind, ← integral_condExp (ℱ.le s), integral_congr_ae hce]
        have hmul0 : (fun ω ↦ E.indicator H ω * μ[fun ω ↦ M r₂ ω - M s ω | ℱ s] ω) =ᵐ[μ]
            fun _ ↦ 0 := by
          filter_upwards [hzero_ce] with ω hω; simp [hω]
        rw [integral_congr_ae hmul0, integral_zero]
      · have h1 : N r₁ = fun ω ↦ H ω * (M r₁ ω - M s ω) := funext fun ω ↦ by
          simp [N, max_eq_left hsr₁.le]
        have h2 : N r₂ = fun ω ↦ H ω * (M r₂ ω - M s ω) := funext fun ω ↦ by
          simp [N, max_eq_left (hsr₁.le.trans hr)]
        rw [h1, h2]
        have hH_ind : StronglyMeasurable[ℱ r₁] (E.indicator H) :=
          (hH_meas.mono (ℱ.mono hsr₁.le)).indicator hE
        have hce : μ[fun ω ↦ E.indicator H ω * (M r₂ ω - M r₁ ω) | ℱ r₁] =ᵐ[μ]
            fun ω ↦ E.indicator H ω * μ[fun ω ↦ M r₂ ω - M r₁ ω | ℱ r₁] ω := by
          refine condExp_mul_of_stronglyMeasurable_left hH_ind ?_
            ((hM.integrable r₂).sub (hM.integrable r₁))
          exact ((hM.integrable r₂).sub (hM.integrable r₁)).bdd_mul (c := (CH : ℝ))
            (hH_ind.mono (ℱ.le r₁)).aestronglyMeasurable
            (ae_of_all _ fun ω ↦ by
              by_cases hω : ω ∈ E
              · simpa [Set.indicator_of_mem hω, Real.norm_eq_abs] using hH_bdd ω
              · simp [Set.indicator_of_notMem hω])
        have hzero_ce : μ[fun ω ↦ M r₂ ω - M r₁ ω | ℱ r₁] =ᵐ[μ] 0 := by
          have hr₁_ce := condExp_of_stronglyMeasurable (ℱ.le r₁) (hM.stronglyAdapted r₁)
            (hM.integrable r₁)
          filter_upwards [condExp_sub (hM.integrable r₂) (hM.integrable r₁) (ℱ r₁),
            hM.condExp_ae_eq hr] with ω h1 h2
          change μ[M r₂ - M r₁ | ℱ r₁] ω = 0
          simp [h1, h2, hr₁_ce]
        have hdiff0 : ∫ ω in E, H ω * (M r₂ ω - M r₁ ω) ∂μ = 0 := by
          have hEq_ind : ∫ ω in E, H ω * (M r₂ ω - M r₁ ω) ∂μ =
              ∫ ω, E.indicator H ω * (M r₂ ω - M r₁ ω) ∂μ := by
            rw [← integral_indicator (ℱ.le r₁ E hE)]
            congr 1; ext ω; by_cases hω : ω ∈ E <;> simp [Set.indicator, hω]
          rw [hEq_ind, ← integral_condExp (ℱ.le r₁), integral_congr_ae hce]
          have hmul0 : (fun ω ↦ E.indicator H ω * μ[fun ω ↦ M r₂ ω - M r₁ ω | ℱ r₁] ω) =ᵐ[μ]
              fun _ ↦ 0 := by
            filter_upwards [hzero_ce] with ω hω; simp [hω]
          rw [integral_congr_ae hmul0, integral_zero]
        have hsub_int : ∫ ω in E, H ω * (M r₂ ω - M s ω) ∂μ -
            ∫ ω in E, H ω * (M r₁ ω - M s ω) ∂μ = 0 := by
          rw [← integral_sub (by rw [← h2]; exact (hN_int r₂).integrableOn)
            (by rw [← h1]; exact (hN_int r₁).integrableOn)]
          convert hdiff0 using 2
          ext ω; ring
        linarith
  let σ : Ω → ℝ≥0 := fun ω ↦ min u (τ ω)
  have hσ_st : IsStoppingTime ℱ (fun ω ↦ (σ ω : WithTop ℝ≥0)) := by
    have heq : (fun ω ↦ (σ ω : WithTop ℝ≥0)) = fun ω ↦ min (u : WithTop ℝ≥0) (τ ω : WithTop ℝ≥0) :=
      funext fun ω ↦ by simp [σ]
    rw [heq]
    exact (isStoppingTime_const ℱ u).min hτ
  have hσ_le : ∀ ω, σ ω ≤ T := fun ω ↦ (min_le_right u (τ ω)).trans (hτ_le ω)
  have hN0 : ∀ ω, N 0 ω = 0 := fun ω ↦ by simp [N]
  have hN_cont : ∀ ω, Continuous (fun r ↦ N r ω) := fun ω ↦
    continuous_const.mul (((hM_cont ω).comp (continuous_id.max continuous_const)).sub
      continuous_const)
  have hN_bdd : ∀ r ≤ T + 1, ∀ ω, |N r ω| ≤ ((CH * (2 * C) : ℝ≥0) : ℝ) := fun r hr ω ↦ by
    have hmax_le : max r s ≤ T + 1 := max_le hr ((hsu.trans huT).trans (le_self_add))
    have hs_le : s ≤ T + 1 := (hsu.trans huT).trans le_self_add
    have hd : |M (max r s) ω - M s ω| ≤ (2 * C : ℝ≥0) := by
      calc |M (max r s) ω - M s ω| ≤ |M (max r s) ω| + |M s ω| := abs_sub _ _
        _ ≤ (C : ℝ) + (C : ℝ) := add_le_add (hM_bdd _ hmax_le ω) (hM_bdd _ hs_le ω)
        _ = ((2 * C : ℝ≥0) : ℝ) := by push_cast; ring
    calc |N r ω| = |H ω| * |M (max r s) ω - M s ω| := abs_mul _ _
      _ ≤ (CH : ℝ) * ((2 * C : ℝ≥0) : ℝ) := mul_le_mul (hH_bdd ω) hd (abs_nonneg _) CH.coe_nonneg
      _ = ((CH * (2 * C) : ℝ≥0) : ℝ) := by push_cast; ring
  have hstop := integral_stopped_martingale_eq_zero hN_mart hN0 hN_cont hN_bdd hσ_st hσ_le
  have hpt : ∀ ω, N (σ ω) ω = H ω * (M (min u (τ ω)) ω - M (min s (τ ω)) ω) := fun ω ↦ by
    simp only [N, σ]
    rcases le_or_gt (τ ω) s with hτs | hsτ
    · rw [min_eq_right (hτs.trans hsu), min_eq_right hτs, max_eq_right hτs, sub_self, sub_self]
    · rw [max_eq_left (le_min hsu hsτ.le), min_eq_left hsτ.le]
  simpa only [hpt] using hstop

/-- **Cylinder-set martingale criterion on canonical path space**: a bounded, `pathFiltration S`-
adapted process `M` on `C(ℝ≥0, S)` is a martingale under `Q` provided
`∫ γ, G (fun j ↦ γ (t j)) * (M t γ - M s γ) ∂Q = 0` for all `s ≤ t`, finite grids
`t : Fin m → ℝ≥0` with `t j ≤ s`, and bounded continuous `G : (Fin m → S) → ℝ`. -/
theorem martingale_of_cylinder_integral_eq_zero
    {S : Type*} [MetricSpace S] [SecondCountableTopology S]
    [MeasurableSpace S] [BorelSpace S]
    {Q : Measure C(ℝ≥0, S)} [IsProbabilityMeasure Q]
    {M : ℝ≥0 → C(ℝ≥0, S) → ℝ}
    (hM_adp : StronglyAdapted (pathFiltration S) M)
    (hM_bdd : ∀ t, ∃ C : ℝ, ∀ γ, |M t γ| ≤ C)
    (hcyl : ∀ {s t : ℝ≥0}, s ≤ t → ∀ (m : ℕ) (ts : Fin m → ℝ≥0), (∀ j, ts j ≤ s) →
      ∀ (G : (Fin m → S) → ℝ), Continuous G → (∃ CG : ℝ, ∀ x, |G x| ≤ CG) →
        ∫ γ, G (fun j ↦ γ (ts j)) * (M t γ - M s γ) ∂Q = 0) :
    Martingale M (pathFiltration S) Q := by
  have hM_int (t : ℝ≥0) : Integrable (M t) Q := by
    obtain ⟨C, hC⟩ := hM_bdd t
    exact Integrable.of_bound ((hM_adp t).mono ((pathFiltration S).le t)).aestronglyMeasurable
      C (ae_of_all _ fun γ ↦ (Real.norm_eq_abs _).trans_le (hC γ))
  refine ⟨hM_adp, fun s t hst ↦ ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((pathFiltration S).le s) (hM_int t)
    (fun E _ _ ↦ (hM_int s).integrableOn) (fun E hE _ ↦ ?_)
    (hM_adp s).aestronglyMeasurable).symm
  -- It suffices to show `∫ γ in E, (M t γ - M s γ) ∂Q = 0` for all `E ∈ pathFiltration S s`.
  suffices hzero : ∀ E, MeasurableSet[pathFiltration S s] E →
      ∫ γ in E, (M t γ - M s γ) ∂Q = 0 by
    have hz := hzero E hE
    rw [integral_sub (hM_int t).integrableOn (hM_int s).integrableOn] at hz
    linarith
  -- Define the π-system of finite open cylinders at times `≤ s`.
  let 𝒞 : Set (Set C(ℝ≥0, S)) :=
    {E | ∃ (m : ℕ) (ts : Fin m → ℝ≥0) (U : Fin m → Set S),
      (∀ j, ts j ≤ s) ∧ (∀ j, IsOpen (U j)) ∧ E = ⋂ j : Fin m, (fun γ ↦ γ (ts j)) ⁻¹' U j}
  have h𝒞_pi : IsPiSystem 𝒞 := by
    rintro _ ⟨m₁, ts₁, U₁, hts₁, hU₁, rfl⟩ _ ⟨m₂, ts₂, U₂, hts₂, hU₂, rfl⟩ _
    refine ⟨m₁ + m₂, Fin.append ts₁ ts₂, Fin.append U₁ U₂, ?_, ?_, ?_⟩
    · intro j; refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
      · simpa [Fin.append_left] using hts₁ i
      · simpa [Fin.append_right] using hts₂ i
    · intro j; refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
      · simpa [Fin.append_left] using hU₁ i
      · simpa [Fin.append_right] using hU₂ i
    · ext γ
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
      constructor
      · intro ⟨h1, h2⟩ j
        refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
        · simpa [Fin.append_left] using h1 i
        · simpa [Fin.append_right] using h2 i
      · intro h
        exact ⟨fun i ↦ by simpa [Fin.append_left] using h (Fin.castAdd m₂ i),
          fun i ↦ by simpa [Fin.append_right] using h (Fin.natAdd m₁ i)⟩
  have hgen : pathFiltration S s = MeasurableSpace.generateFrom 𝒞 := by
    refine le_antisymm ?_ ?_
    · rw [pathFiltration_def]
      refine iSup₂_le fun r hr ↦ ?_
      dsimp only
      rw [BorelSpace.measurable_eq (α := S), borel, MeasurableSpace.comap_generateFrom]
      refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨U, hU, rfl⟩
      refine MeasurableSpace.measurableSet_generateFrom ⟨1, fun _ ↦ r, fun _ ↦ U,
        fun _ ↦ hr, fun _ ↦ hU, ?_⟩
      ext γ; simp
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨m, ts, U, hts, hU, rfl⟩
      exact MeasurableSet.iInter fun j ↦
        (pathFiltration S).mono (hts j) _
          (measurable_eval_pathFiltration (ts j) (hU j).measurableSet)
  have hzero_𝒞 : ∀ E ∈ 𝒞, ∫ γ in E, (M t γ - M s γ) ∂Q = 0 := by
    rintro _ ⟨m, ts, U, hts, hU, rfl⟩
    let E : Set C(ℝ≥0, S) := ⋂ j : Fin m, (fun γ ↦ γ (ts j)) ⁻¹' U j
    have hE_meas : MeasurableSet E := MeasurableSet.iInter fun j ↦
      (continuous_eval_const (ts j)).measurable (hU j).measurableSet
    -- Approximate `1_{U j}` from below by continuous bounded functions `g k j`.
    let g : ℕ → Fin m → S → ℝ := fun k j x ↦
      if (U j)ᶜ = ∅ then 1 else min 1 (((k : ℝ) + 1) * Metric.infDist x (U j)ᶜ)
    have hg_cont (k : ℕ) (j : Fin m) : Continuous (g k j) := by
      dsimp only [g]
      split_ifs
      · exact continuous_const
      · exact continuous_const.min (continuous_const.mul (Metric.continuous_infDist_pt _))
    have hg_bounds (k : ℕ) (j : Fin m) (x : S) : 0 ≤ g k j x ∧ g k j x ≤ 1 := by
      dsimp only [g]
      split_ifs
      · exact ⟨zero_le_one, le_rfl⟩
      · exact ⟨le_min zero_le_one (mul_nonneg (by positivity) Metric.infDist_nonneg),
          min_le_left _ _⟩
    have hg_lim (j : Fin m) (x : S) :
        Tendsto (fun k ↦ g k j x) atTop (𝓝 ((U j).indicator (fun _ ↦ (1 : ℝ)) x)) := by
      dsimp only [g]
      split_ifs with hne
      · have hx : x ∈ U j := by
          by_contra hnot; exact Set.eq_empty_iff_forall_notMem.mp hne x hnot
        simp [Set.indicator_of_mem hx]
      · have hne' : (U j)ᶜ.Nonempty := Set.nonempty_iff_ne_empty.mpr hne
        by_cases hx : x ∈ U j
        · rw [Set.indicator_of_mem hx]
          have hpos : 0 < Metric.infDist x (U j)ᶜ := by
            have hcl : IsClosed (U j)ᶜ := (hU j).isClosed_compl
            exact lt_of_le_of_ne Metric.infDist_nonneg fun h0 ↦ by
              have hmem : x ∈ (U j)ᶜ := by
                rw [← hcl.closure_eq, Metric.mem_closure_iff_infDist_zero hne']
                exact h0.symm
              exact hmem hx
          refine tendsto_atTop_of_eventually_const (i₀ := ⌈(Metric.infDist x (U j)ᶜ)⁻¹⌉₊)
            fun k hk ↦ ?_
          have hge1 : 1 ≤ ((k : ℝ) + 1) * Metric.infDist x (U j)ᶜ := by
            have hk' : (Metric.infDist x (U j)ᶜ)⁻¹ ≤ (k : ℝ) := Nat.le_of_ceil_le hk
            have h1 : 1 ≤ (k : ℝ) * Metric.infDist x (U j)ᶜ := by
              rw [← inv_mul_cancel₀ hpos.ne']
              exact mul_le_mul_of_nonneg_right hk' hpos.le
            linarith
          exact min_eq_left hge1
        · rw [Set.indicator_of_notMem hx]
          have h0 : Metric.infDist x (U j)ᶜ = 0 := Metric.infDist_zero_of_mem hx
          simp [h0]
    let G : ℕ → (Fin m → S) → ℝ := fun k x ↦ ∏ j : Fin m, g k j (x j)
    have hG_cont (k : ℕ) : Continuous (G k) := by
      dsimp only [G]; fun_prop
    have hG_bdd (k : ℕ) (x : Fin m → S) : |G k x| ≤ 1 := by
      have h01 : 0 ≤ G k x ∧ G k x ≤ 1 :=
        Finset.prod_induction (fun j ↦ g k j (x j)) (fun r : ℝ ↦ 0 ≤ r ∧ r ≤ 1)
          (fun _ _ ha hb ↦ ⟨mul_nonneg ha.1 hb.1, by nlinarith⟩)
          ⟨zero_le_one, le_rfl⟩ (fun j _ ↦ hg_bounds k j _)
      rw [abs_of_nonneg h01.1]
      exact h01.2
    have hG_lim (γ : C(ℝ≥0, S)) :
        Tendsto (fun k ↦ G k (fun j ↦ γ (ts j)) * (M t γ - M s γ)) atTop
          (𝓝 (E.indicator (fun γ ↦ M t γ - M s γ) γ)) := by
      have hprod : Tendsto (fun k ↦ G k (fun j ↦ γ (ts j))) atTop
          (𝓝 (∏ j : Fin m, (U j).indicator (fun _ ↦ (1 : ℝ)) (γ (ts j)))) := by
        have hc : Continuous (fun x : Fin m → ℝ ↦ ∏ j : Fin m, x j) := by fun_prop
        exact (hc.tendsto _).comp (tendsto_pi_nhds.mpr fun j ↦ hg_lim j (γ (ts j)))
      have hind : (∏ j : Fin m, (U j).indicator (fun _ ↦ (1 : ℝ)) (γ (ts j))) * (M t γ - M s γ) =
          E.indicator (fun γ ↦ M t γ - M s γ) γ := by
        by_cases hγ : γ ∈ E
        · have hmem : ∀ j, γ (ts j) ∈ U j := fun j ↦ Set.mem_iInter.mp hγ j
          have hp1 : ∏ j : Fin m, (U j).indicator (fun _ ↦ (1 : ℝ)) (γ (ts j)) = 1 :=
            Finset.prod_eq_one fun j _ ↦ Set.indicator_of_mem (hmem j) _
          rw [hp1, one_mul, Set.indicator_of_mem hγ]
        · rw [Set.indicator_of_notMem hγ]
          have hnot : ∃ j, γ (ts j) ∉ U j := by
            by_contra hall; push Not at hall; exact hγ (Set.mem_iInter.mpr hall)
          obtain ⟨j₀, hj₀⟩ := hnot
          have hp0 : ∏ j : Fin m, (U j).indicator (fun _ ↦ (1 : ℝ)) (γ (ts j)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ j₀) (Set.indicator_of_notMem hj₀ _)
          rw [hp0, zero_mul]
      rw [← hind]
      exact hprod.mul_const _
    obtain ⟨Ct, hCt⟩ := hM_bdd t
    obtain ⟨Cs, hCs⟩ := hM_bdd s
    have hlim_int : Tendsto (fun k ↦ ∫ γ, G k (fun j ↦ γ (ts j)) * (M t γ - M s γ) ∂Q) atTop
        (𝓝 (∫ γ, E.indicator (fun γ ↦ M t γ - M s γ) γ ∂Q)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ Ct + Cs) (fun k ↦ ?_)
        (integrable_const _) (fun k ↦ ae_of_all _ fun γ ↦ ?_) (ae_of_all _ hG_lim)
      · exact ((hG_cont k).comp (continuous_pi fun j ↦ continuous_eval_const (ts j))).measurable
          |>.aestronglyMeasurable.mul
          (((hM_adp t).mono ((pathFiltration S).le t)).sub
            ((hM_adp s).mono ((pathFiltration S).le s))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul]
        calc |G k (fun j ↦ γ (ts j))| * |M t γ - M s γ|
            ≤ 1 * (Ct + Cs) := mul_le_mul (hG_bdd k _)
              ((abs_sub _ _).trans (add_le_add (hCt γ) (hCs γ))) (abs_nonneg _) zero_le_one
          _ = Ct + Cs := one_mul _
    have hconst0 : ∀ k, ∫ γ, G k (fun j ↦ γ (ts j)) * (M t γ - M s γ) ∂Q = 0 := fun k ↦
      hcyl hst m ts hts (G k) (hG_cont k) ⟨1, hG_bdd k⟩
    rw [← integral_indicator hE_meas]
    exact tendsto_nhds_unique hlim_int (by simpa only [hconst0] using tendsto_const_nhds)
  -- Extend from `𝒞` to `pathFiltration S s` by Dynkin's π-λ theorem.
  intro E hE
  refine MeasurableSpace.induction_on_inter hgen h𝒞_pi
    (by simp) hzero_𝒞 (fun A hA hA0 ↦ ?_) (fun f hdisj hf hf0 ↦ ?_) E hE
  · have hA_top : MeasurableSet A := (pathFiltration S).le s A (hgen ▸ hA)
    have huniv : ∫ γ, (M t γ - M s γ) ∂Q = 0 := by
      have h0 := hcyl hst 0 Fin.elim0 (fun j ↦ j.elim0) (fun _ ↦ 1) continuous_const
        ⟨1, fun _ ↦ by norm_num⟩
      simpa using h0
    have hadd := integral_add_compl hA_top ((hM_int t).sub (hM_int s))
    simp only [Pi.sub_apply] at hadd
    linarith
  · have hf_top : ∀ n, MeasurableSet (f n) := fun n ↦ (pathFiltration S).le s (f n) (hgen ▸ hf n)
    have hiu := integral_iUnion hf_top hdisj ((hM_int t).sub (hM_int s)).integrableOn
    simp only [Pi.sub_apply] at hiu
    rw [hiu]
    simp [hf0]

end CanonicalMartingale

/-! ### 2. Fourth-Moment Dyadic Tightness Criterion on `C([0, N], E)` -/

section FourthMomentTightness

private lemma continuous_holder_of_dyadicGridSet {E : Type*} [PseudoMetricSpace E]
    {a b C : ℝ} {γ : ℝ≥0} (hab : a < b) (hγ : 0 < γ)
    {f : C(Set.Icc a b, E)}
    (hdyad : ∀ s ∈ dyadicGridSet a b, ∀ t ∈ dyadicGridSet a b,
      dist (f s) (f t) ≤ C * dist s t ^ (γ : ℝ)) :
    ∀ s t : Set.Icc a b, dist (f s) (f t) ≤ C * dist s t ^ (γ : ℝ) := by
  intro s t
  have hdense : Dense (dyadicGridSet a b) := dense_dyadicGridSet hab.le
  obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp (hdense s)
  obtain ⟨v, hv_mem, hv_lim⟩ := mem_closure_iff_seq_limit.mp (hdense t)
  have hlhs : Tendsto (fun n ↦ dist (f (u n)) (f (v n))) atTop (𝓝 (dist (f s) (f t))) :=
    ((f.continuous.tendsto s).comp hu_lim).dist ((f.continuous.tendsto t).comp hv_lim)
  have hrhs : Tendsto (fun n ↦ C * dist (u n) (v n) ^ (γ : ℝ)) atTop
      (𝓝 (C * dist s t ^ (γ : ℝ))) :=
    tendsto_const_nhds.mul ((hu_lim.dist hv_lim).rpow_const (Or.inr hγ.le))
  exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun n ↦
    hdyad (u n) (hu_mem n) (v n) (hv_mem n))

/-- **Fourth-moment Kolmogorov–Chentsov modulus tail bound on `C([0, N], E)`**: if `0 < N`,
`Q` is a probability measure on `C(Set.Icc (0 : ℝ) N, E)`, and
`∫ γ, dist (γ t) (γ s) ^ 4 ∂Q ≤ K * (t - s) ^ 2` for all `s ≤ t` in `[0, N]`, then for every
`η > 0` and `ε > 0`, there exists `δ > 0` depending only on `K, N, η, ε` such that
`Q {γ | η ≤ γ.modulusOfContinuity δ} ≤ ε`. -/
theorem measure_modulusOfContinuity_ge_le_of_fourth_moment
    {E : Type*} [MetricSpace E]
    {N : ℕ} (hN : 0 < N) {K : ℝ} (hK : 0 ≤ K)
    {η : ℝ} (hη : 0 < η) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (Q : Measure C(Set.Icc (0 : ℝ) (N : ℝ), E)), [IsProbabilityMeasure Q] →
      (∀ s t : Set.Icc (0 : ℝ) (N : ℝ), (s : ℝ) ≤ (t : ℝ) →
        Integrable (fun γ : C(Set.Icc (0 : ℝ) (N : ℝ), E) ↦ dist (γ t) (γ s) ^ 4) Q ∧
          ∫ γ, dist (γ t) (γ s) ^ 4 ∂Q ≤ K * ((t : ℝ) - (s : ℝ)) ^ 2) →
      Q {γ | η ≤ γ.modulusOfContinuity δ} ≤ ε := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let γ₀ : ℝ≥0 := ⟨1 / 8, by norm_num⟩
  have hγ₀_pos : 0 < γ₀ := by change (0 : ℝ) < 1 / 8; norm_num
  have hγ₀_coe : (γ₀ : ℝ) = 1 / 8 := rfl
  let r : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ))
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_lt_one : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt_one
  -- Pick a real tolerance `0 < e0` with `ENNReal.ofReal e0 ≤ ε`.
  obtain ⟨e0, he0_pos, he0_le⟩ : ∃ e0 : ℝ, 0 < e0 ∧ ENNReal.ofReal e0 ≤ ε := by
    by_cases htop : ε = ⊤
    · exact ⟨1, zero_lt_one, by simp [htop]⟩
    · exact ⟨ε.toReal / 2, half_pos (ENNReal.toReal_pos hε.ne' htop),
        (ENNReal.ofReal_le_ofReal (half_le_self ENNReal.toReal_nonneg)).trans
          (by rw [ENNReal.ofReal_toReal htop])⟩
  -- Choose `C₀ > 0` large enough that `(K * N^2 / (1 - r)) / C₀^4 ≤ e0`.
  let S_const : ℝ := (K + 1) * (N : ℝ) ^ 2 / (1 - r)
  have hS_pos : 0 < S_const := by positivity
  let C₀ : ℝ := max 1 ((S_const / e0) ^ (1 / 4 : ℝ))
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hC₀_bound : K * (N : ℝ) ^ 2 / (1 - r) / C₀ ^ 4 ≤ e0 := by
    have hpow4 : S_const / e0 ≤ C₀ ^ 4 := by
      have h1 : (S_const / e0) ^ (1 / 4 : ℝ) ≤ C₀ := le_max_right _ _
      have h2 : ((S_const / e0) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) ≤ C₀ ^ 4 :=
        pow_le_pow_left₀ (by positivity) h1 4
      have h3 : ((S_const / e0) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = S_const / e0 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      linarith
    have hK_le : K * (N : ℝ) ^ 2 / (1 - r) ≤ S_const := by
      dsimp only [S_const]; gcongr; linarith
    rw [div_le_iff₀ (pow_pos hC₀_pos 4)]
    have h4 : S_const ≤ e0 * C₀ ^ 4 := (div_le_iff₀ he0_pos).mp hpow4 |> fun h ↦ by linarith
    linarith
  -- Choose `δ > 0` small enough that the dyadic chaining Hölder bound is `< η`.
  let K_chain : ℝ :=
    2 * (2 : ℝ) ^ (γ₀ : ℝ) / (1 - (2 : ℝ) ^ (-(γ₀ : ℝ))) * C₀ * (N : ℝ) ^ (-(γ₀ : ℝ))
  have h1q : 0 < 1 - (2 : ℝ) ^ (-(γ₀ : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hγ₀_pos))
  have hK_chain_pos : 0 < K_chain := by positivity
  let δ : ℝ := min (N : ℝ) ((η / (2 * K_chain)) ^ (8 : ℕ))
  have hδ_pos : 0 < δ := lt_min hN_pos (pow_pos (by positivity) 8)
  refine ⟨δ, hδ_pos, fun Q _ hmom ↦ ?_⟩
  -- Define the bad dyadic event where some adjacent dyadic increment exceeds `C₀ * 2^(-n/8)`.
  let bad : Set C(Set.Icc (0 : ℝ) (N : ℝ), E) :=
    ⋃ (n : ℕ) (k : Fin (2 ^ n)),
      {γ | C₀ * (2⁻¹ : ℝ) ^ ((n : ℝ) * (γ₀ : ℝ)) <
        dist (γ (TauCeti.dyadicPoint hN_pos.le n ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩))
          (γ (TauCeti.dyadicPoint hN_pos.le n ⟨k.1, Nat.lt_succ_of_lt k.2⟩))}
  have hsub : {γ : C(Set.Icc (0 : ℝ) (N : ℝ), E) | η ≤ γ.modulusOfContinuity δ} ⊆ bad := by
    intro γ hγ
    by_contra hnot
    have hadj : ∀ n, 0 ≤ n → ∀ (k : ℕ) (hk : k < 2 ^ n),
        dist (γ (TauCeti.dyadicPoint hN_pos.le n ⟨k + 1, Nat.succ_lt_succ hk⟩))
          (γ (TauCeti.dyadicPoint hN_pos.le n ⟨k, Nat.lt_succ_of_lt hk⟩)) ≤
          C₀ * (2⁻¹ : ℝ) ^ ((n : ℝ) * (γ₀ : ℝ)) := fun n _ k hk ↦ by
      by_contra hgt
      push Not at hgt
      exact hnot (Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨⟨k, hk⟩, hgt⟩⟩)
    have hdyad : ∀ s ∈ dyadicGridSet (0 : ℝ) (N : ℝ), ∀ t ∈ dyadicGridSet (0 : ℝ) (N : ℝ),
        dist (γ s) (γ t) ≤ K_chain * dist s t ^ (γ₀ : ℝ) := fun s hs t ht ↦ by
      have hst : dist s t ≤ (2⁻¹ : ℝ) ^ (0 : ℕ) * ((N : ℝ) - 0) := by
        simp only [pow_zero, one_mul, sub_zero, Subtype.dist_eq, Real.dist_eq]
        exact abs_le.mpr ⟨by linarith [s.2.1, t.2.2], by linarith [s.2.2, t.2.1]⟩
      have hch := dist_le_of_dyadicPoint_bound_short hN_pos hC₀_pos.le hγ₀_pos hadj hs ht hst
      simpa only [sub_zero, K_chain] using hch
    have hall : ∀ s t : Set.Icc (0 : ℝ) (N : ℝ),
        dist (γ s) (γ t) ≤ K_chain * dist s t ^ (γ₀ : ℝ) :=
      continuous_holder_of_dyadicGridSet hN_pos hγ₀_pos hdyad
    have hmod : γ.modulusOfContinuity δ ≤ η / 2 := by
      refine (γ.modulusOfContinuity_le_iff hδ_pos.le (half_pos hη).le).mpr fun s t hst ↦ ?_
      have h1 : dist s t ^ (γ₀ : ℝ) ≤ δ ^ (γ₀ : ℝ) :=
        Real.rpow_le_rpow dist_nonneg hst hγ₀_pos.le
      have h2 : δ ^ (γ₀ : ℝ) ≤ η / (2 * K_chain) := by
        have hδ_le : δ ≤ (η / (2 * K_chain)) ^ (8 : ℕ) := min_le_right _ _
        calc δ ^ (γ₀ : ℝ) ≤ ((η / (2 * K_chain)) ^ (8 : ℕ)) ^ (γ₀ : ℝ) :=
              Real.rpow_le_rpow hδ_pos.le hδ_le hγ₀_pos.le
          _ = η / (2 * K_chain) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), hγ₀_coe]
              norm_num
      calc dist (γ s) (γ t) ≤ K_chain * dist s t ^ (γ₀ : ℝ) := hall s t
        _ ≤ K_chain * (η / (2 * K_chain)) :=
            mul_le_mul_of_nonneg_left (h1.trans h2) hK_chain_pos.le
        _ = η / 2 := by field_simp [hK_chain_pos.ne']
    have : η ≤ η / 2 := hγ.trans hmod
    linarith
  -- Bound `Q bad` by Markov's inequality and a geometric series.
  have hbad_le : Q bad ≤ ENNReal.ofReal (K * (N : ℝ) ^ 2 / (1 - r) / C₀ ^ 4) := by
    calc Q bad ≤ ∑' n : ℕ, ∑ k : Fin (2 ^ n),
          Q {γ | C₀ * (2⁻¹ : ℝ) ^ ((n : ℝ) * (γ₀ : ℝ)) <
            dist (γ (TauCeti.dyadicPoint hN_pos.le n ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩))
              (γ (TauCeti.dyadicPoint hN_pos.le n ⟨k.1, Nat.lt_succ_of_lt k.2⟩))} := by
          refine (measure_iUnion_le _).trans (tsum_le_tsum fun n ↦ ?_)
          exact measure_iUnion_fintype_le _ _
      _ ≤ ∑' n : ℕ, ENNReal.ofReal (K * (N : ℝ) ^ 2 / C₀ ^ 4 * r ^ n) := by
          refine tsum_le_tsum fun n ↦ ?_
          have hterm : ∀ k : Fin (2 ^ n),
              Q {γ | C₀ * (2⁻¹ : ℝ) ^ ((n : ℝ) * (γ₀ : ℝ)) <
                dist (γ (TauCeti.dyadicPoint hN_pos.le n ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩))
                  (γ (TauCeti.dyadicPoint hN_pos.le n ⟨k.1, Nat.lt_succ_of_lt k.2⟩))} ≤
                ENNReal.ofReal (K * ((N : ℝ) * (2⁻¹ : ℝ) ^ n) ^ 2 /
                  (C₀ * (2⁻¹ : ℝ) ^ ((n : ℝ) * (γ₀ : ℝ))) ^ 4) := fun k ↦ by
            let s := TauCeti.dyadicPoint hN_pos.le n ⟨k.1, Nat.lt_succ_of_lt k.2⟩
            let t := TauCeti.dyadicPoint hN_pos.le n ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩
            let c : ℝ := C₀ * (2⁻¹ : ℝ) ^ ((n : ℝ) * (γ₀ : ℝ))
            have hc_pos : 0 < c := by positivity
            have hst_diff : (t : ℝ) - (s : ℝ) = (N : ℝ) * (2⁻¹ : ℝ) ^ n := by
              dsimp only [s, t]
              rw [TauCeti.coe_dyadicPoint, TauCeti.coe_dyadicPoint]
              push_cast; rw [inv_pow]; ring
            have hst_le : (s : ℝ) ≤ (t : ℝ) := by
              have : 0 ≤ (t : ℝ) - (s : ℝ) := by rw [hst_diff]; positivity
              linarith
            have hsub_pow : {γ : C(Set.Icc (0 : ℝ) (N : ℝ), E) | c < dist (γ t) (γ s)} ⊆
                {γ | ENNReal.ofReal (c ^ 4) ≤ ENNReal.ofReal (dist (γ t) (γ s) ^ 4)} := by
              intro γ hγ
              exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hc_pos.le hγ.le 4)
            have hmeas : AEMeasurable (fun γ : C(Set.Icc (0 : ℝ) (N : ℝ), E) ↦
                ENNReal.ofReal (dist (γ t) (γ s) ^ 4)) Q :=
              (ENNReal.continuous_ofReal.comp
                ((((continuous_eval_const t).dist (continuous_eval_const s)).pow 4))).aemeasurable
            have hmarkov := mul_meas_ge_le_lintegral₀ hmeas (ENNReal.ofReal (c ^ 4))
            have hlint_le : ∫⁻ γ, ENNReal.ofReal (dist (γ t) (γ s) ^ 4) ∂Q ≤
                ENNReal.ofReal (K * ((N : ℝ) * (2⁻¹ : ℝ) ^ n) ^ 2) := by
              rw [← ofReal_integral_eq_lintegral_ofReal (hmom s t hst_le).1
                (ae_of_all _ fun γ ↦ by positivity)]
              exact ENNReal.ofReal_le_ofReal (hst_diff ▸ (hmom s t hst_le).2)
            have hc4_ne : ENNReal.ofReal (c ^ 4) ≠ 0 := by positivity
            have hc4_top : ENNReal.ofReal (c ^ 4) ≠ ⊤ := ENNReal.ofReal_ne_top
            calc Q {γ | c < dist (γ t) (γ s)}
                ≤ Q {γ | ENNReal.ofReal (c ^ 4) ≤ ENNReal.ofReal (dist (γ t) (γ s) ^ 4)} :=
                  measure_mono hsub_pow
              _ ≤ (∫⁻ γ, ENNReal.ofReal (dist (γ t) (γ s) ^ 4) ∂Q) / ENNReal.ofReal (c ^ 4) := by
                  rw [ENNReal.le_div_iff_mul_le (Or.inl hc4_ne) (Or.inl hc4_top), mul_comm]
                  exact hmarkov
              _ ≤ ENNReal.ofReal (K * ((N : ℝ) * (2⁻¹ : ℝ) ^ n) ^ 2) / ENNReal.ofReal (c ^ 4) :=
                  ENNReal.div_le_div_right hlint_le _
              _ = ENNReal.ofReal (K * ((N : ℝ) * (2⁻¹ : ℝ) ^ n) ^ 2 / c ^ 4) := by
                  rw [ENNReal.ofReal_div_of_pos (pow_pos hc_pos 4)]
          calc ∑ k : Fin (2 ^ n), Q {γ | C₀ * (2⁻¹ : ℝ) ^ ((n : ℝ) * (γ₀ : ℝ)) <
                dist (γ (TauCeti.dyadicPoint hN_pos.le n ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩))
                  (γ (TauCeti.dyadicPoint hN_pos.le n ⟨k.1, Nat.lt_succ_of_lt k.2⟩))}
              ≤ ∑ _k : Fin (2 ^ n), ENNReal.ofReal (K * ((N : ℝ) * (2⁻¹ : ℝ) ^ n) ^ 2 /
                  (C₀ * (2⁻¹ : ℝ) ^ ((n : ℝ) * (γ₀ : ℝ))) ^ 4) :=
                Finset.sum_le_sum fun k _ ↦ hterm k
            _ = ENNReal.ofReal (K * (N : ℝ) ^ 2 / C₀ ^ 4 * r ^ n) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                  ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
                congr 1
                have hr_eq : r ^ n = (2 : ℝ) ^ n * ((2⁻¹ : ℝ) ^ n) ^ 2 /
                    ((2⁻¹ : ℝ) ^ ((n : ℝ) * (γ₀ : ℝ))) ^ 4 := by
                  dsimp only [r]
                  rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 2 : ℝ))) n,
                    ← Real.rpow_mul zero_le_two,
                    ← Real.rpow_natCast ((2⁻¹ : ℝ) ^ ((n : ℝ) * (γ₀ : ℝ))) 4,
                    ← Real.rpow_mul (by positivity), hγ₀_coe]
                  have hinv : (2⁻¹ : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]
                  rw [hinv, ← Real.rpow_natCast ((2 : ℝ) ^ (-1 : ℝ)) n,
                    ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast _ 2,
                    ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two,
                    ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_add two_pos,
                    ← Real.rpow_sub two_pos]
                  congr 1; ring
                rw [hr_eq, mul_pow, mul_pow, Nat.cast_pow, Nat.cast_ofNat]
                ring
      _ = ENNReal.ofReal (K * (N : ℝ) ^ 2 / (1 - r) / C₀ ^ 4) := by
          have hsum : HasSum (fun n : ℕ ↦ K * (N : ℝ) ^ 2 / C₀ ^ 4 * r ^ n)
              (K * (N : ℝ) ^ 2 / C₀ ^ 4 * (1 - r)⁻¹) :=
            (hasSum_geometric_of_lt_one hr_nonneg hr_lt_one).mul_left _
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsum.summable, hsum.tsum_eq]
          congr 1; ring
  exact (measure_mono hsub).trans (hbad_le.trans
    ((ENNReal.ofReal_le_ofReal hC₀_bound).trans he0_le))

end FourthMomentTightness

/-! ### 3. Compact Containment, Stopped Moment Bounds, and Path Tightness -/

section SlowPathTightness

/-- Product of 1D smooth bump functions on `Fin d → ℝ`, equal to `1` on
`Metric.closedBall 0 (R + 1)` and supported inside `Metric.closedBall 0 (R + 2)`. -/
def smoothCutoffFin (d : ℕ) (R : ℝ) (hR : 0 < R) (y : Fin d → ℝ) : ℝ :=
  ∏ i : Fin d,
    ({ rIn := R + 1, rOut := R + 2, rIn_pos := by linarith, rIn_lt_rOut := by linarith } :
      ContDiffBump (0 : ℝ)) (y i)

theorem smoothCutoffFin_nonneg {d : ℕ} {R : ℝ} (hR : 0 < R) (y : Fin d → ℝ) :
    0 ≤ smoothCutoffFin d R hR y :=
  Finset.prod_nonneg fun _ _ ↦ ContDiffBump.nonneg _

theorem smoothCutoffFin_le_one {d : ℕ} {R : ℝ} (hR : 0 < R) (y : Fin d → ℝ) :
    smoothCutoffFin d R hR y ≤ 1 :=
  (Finset.prod_induction
    (fun i : Fin d ↦
      ({ rIn := R + 1, rOut := R + 2, rIn_pos := by linarith, rIn_lt_rOut := by linarith } :
        ContDiffBump (0 : ℝ)) (y i))
    (fun r : ℝ ↦ 0 ≤ r ∧ r ≤ 1)
    (fun _ _ ha hb ↦ ⟨mul_nonneg ha.1 hb.1, by nlinarith⟩)
    ⟨zero_le_one, le_rfl⟩
    (fun _ _ ↦ ⟨ContDiffBump.nonneg _, ContDiffBump.le_one _⟩)).2

theorem smoothCutoffFin_eq_one_of_norm_le {d : ℕ} {R : ℝ} (hR : 0 < R) {y : Fin d → ℝ}
    (hy : ‖y‖ ≤ R + 1) :
    smoothCutoffFin d R hR y = 1 := by
  refine Finset.prod_eq_one fun i _ ↦ ?_
  let b : ContDiffBump (0 : ℝ) :=
    { rIn := R + 1, rOut := R + 2, rIn_pos := by linarith, rIn_lt_rOut := by linarith }
  refine b.one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_le_pi_norm y i).trans hy

private lemma smoothCutoffFin_eventuallyEq_one_of_norm_le {d : ℕ} {R : ℝ} (hR : 0 < R)
    {y : Fin d → ℝ} (hy : ‖y‖ ≤ R) :
    smoothCutoffFin d R hR =ᶠ[𝓝 y] fun _ ↦ 1 := by
  have hmem : Metric.ball (0 : Fin d → ℝ) (R + 1) ∈ 𝓝 y :=
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr (by rw [dist_zero_right]; linarith))
  filter_upwards [hmem] with z hz
  have hz' : ‖z‖ ≤ R + 1 := by
    have := Metric.mem_ball.mp hz
    rw [dist_zero_right] at this
    exact this.le
  exact smoothCutoffFin_eq_one_of_norm_le hR hz'

theorem smoothCutoffFin_mem_domain {d : ℕ} {R : ℝ} (hR : 0 < R) :
    smoothCutoffFin d R hR ∈ CompactSupportC2Domain (Fin d → ℝ) := by
  let b : ContDiffBump (0 : ℝ) :=
    { rIn := R + 1, rOut := R + 2, rIn_pos := by linarith, rIn_lt_rOut := by linarith }
  rw [mem_compactSupportC2Domain_iff]
  have hcd : ContDiff ℝ 2 (smoothCutoffFin d R hR) := by
    have hprod : ContDiff ℝ 2
        (∏ i ∈ (Finset.univ : Finset (Fin d)), fun y : Fin d → ℝ ↦ b (y i)) :=
      Finset.prod_induction (fun i (y : Fin d → ℝ) ↦ b (y i)) (fun g ↦ ContDiff ℝ 2 g)
        (fun _ _ hf hg ↦ hf.mul hg) contDiff_const fun i _ ↦
          b.contDiff.comp (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i)
    convert hprod using 1
    ext y
    simp [smoothCutoffFin, b, Finset.prod_apply]
  refine ⟨hcd, HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Fin d → ℝ) (R + 2)) fun y hy ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by linarith)]
  intro i
  have hbi : b (y i) ≠ 0 := fun h0 ↦ hy (Finset.prod_eq_zero (Finset.mem_univ i) h0)
  have hmem : y i ∈ tsupport b := subset_tsupport _ hbi
  rw [b.tsupport_eq, Metric.mem_closedBall, dist_zero_right] at hmem
  exact hmem

theorem mul_smoothCutoffFin_mem_domain {d : ℕ} {R : ℝ} (hR : 0 < R)
    {g : (Fin d → ℝ) → ℝ} (hg : ContDiff ℝ 2 g) :
    (fun y ↦ g y * smoothCutoffFin d R hR y) ∈ CompactSupportC2Domain (Fin d → ℝ) := by
  have hψ := mem_compactSupportC2Domain_iff.mp (smoothCutoffFin_mem_domain (d := d) hR)
  exact mem_compactSupportC2Domain_iff.mpr ⟨hg.mul hψ.1, hψ.2.mul_left⟩

private lemma coordPartial_congr_nhds {d : ℕ} {f₁ f₂ : (Fin d → ℝ) → ℝ} {y : Fin d → ℝ}
    (h : f₁ =ᶠ[𝓝 y] f₂) (j : Fin d) :
    coordPartial j f₁ =ᶠ[𝓝 y] coordPartial j f₂ := by
  obtain ⟨U, hUeq, hUopen, hUy⟩ := eventually_nhds_iff.mp h
  filter_upwards [hUopen.mem_nhds hUy] with z hz
  rw [coordPartial_eq_deriv_update, coordPartial_eq_deriv_update]
  refine Filter.EventuallyEq.deriv_eq ?_
  have hcont : Continuous (fun t : ℝ ↦ Function.update z j t) := by
    refine continuous_pi fun k ↦ ?_
    by_cases hk : k = j
    · subst hk
      have hid : (fun t : ℝ ↦ Function.update z k t k) = id := funext fun t ↦ by simp
      rw [hid]; exact continuous_id
    · have hc : (fun t : ℝ ↦ Function.update z j t k) = fun _ ↦ z k :=
        funext fun t ↦ Function.update_of_ne hk t z
      rw [hc]; exact continuous_const
  have hpre : (fun t : ℝ ↦ Function.update z j t) ⁻¹' U ∈ 𝓝 (z j) :=
    (hUopen.preimage hcont).mem_nhds (by simpa using hz)
  filter_upwards [hpre] with t ht
  exact hUeq _ ht

theorem multivariateDiffusionGenerator_mul_smoothCutoffFin_eq {d : ℕ} {R : ℝ} (hR : 0 < R)
    (b : (Fin d → ℝ) → Fin d → ℝ) (A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    {g : (Fin d → ℝ) → ℝ} {y : Fin d → ℝ} (hy : ‖y‖ ≤ R) :
    multivariateDiffusionGenerator b A (fun z ↦ g z * smoothCutoffFin d R hR z) y =
      multivariateDiffusionGenerator b A g y := by
  have heq : (fun z ↦ g z * smoothCutoffFin d R hR z) =ᶠ[𝓝 y] g := by
    filter_upwards [smoothCutoffFin_eventuallyEq_one_of_norm_le hR hy] with z hz
    simp [hz]
  rw [multivariateDiffusionGenerator_apply, multivariateDiffusionGenerator_apply]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(coordPartial_congr_nhds heq i).eq_of_nhds]
  · congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(coordPartial_congr_nhds (coordPartial_congr_nhds heq j) i).eq_of_nhds]

theorem contDiff_and_bounded_multivariateDiffusionGenerator {d : ℕ}
    {b : ℝ → (Fin d → ℝ) → Fin d → ℝ}
    {A : ℝ → (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    (hb_cont : ∀ i, Continuous (fun p : ℝ × (Fin d → ℝ) ↦ b p.1 p.2 i))
    (hA_cont : ∀ i j, Continuous (fun p : ℝ × (Fin d → ℝ) ↦ A p.1 p.2 i j))
    {Cb CA : ℝ} (hCb : 0 ≤ Cb) (hCA : 0 ≤ CA)
    (hb_bdd : ∀ u y i, |b u y i| ≤ Cb) (hA_bdd : ∀ u y i j, |A u y i j| ≤ CA)
    {f : (Fin d → ℝ) → ℝ} (hf : f ∈ CompactSupportC2Domain (Fin d → ℝ)) :
    Continuous (fun p : ℝ × (Fin d → ℝ) ↦
        multivariateDiffusionGenerator (b p.1) (A p.1) f p.2) ∧
      ∃ M : ℝ, ∀ p : ℝ × (Fin d → ℝ),
        |multivariateDiffusionGenerator (b p.1) (A p.1) f p.2| ≤ M := by
  rw [mem_compactSupportC2Domain_iff] at hf
  have hcp1_eq (i : Fin d) : coordPartial i f = fun y ↦ fderiv ℝ f y (Pi.single i 1) :=
    funext fun y ↦ by
      rw [coordPartial_apply, (hf.1.differentiable two_ne_zero y).lineDeriv_eq_fderiv]
  have hcp1_cont (i : Fin d) : Continuous (coordPartial i f) := by
    rw [hcp1_eq i]
    exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).continuous.comp
      (hf.1.continuous_fderiv two_ne_zero)
  have hcp1_cd (i : Fin d) : ContDiff ℝ 1 (coordPartial i f) := by
    rw [hcp1_eq i]
    exact (hf.1.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hcp2_cont (i j : Fin d) : Continuous (coordPartial i (coordPartial j f)) := by
    have heq : coordPartial i (coordPartial j f) =
        fun y ↦ fderiv ℝ (coordPartial j f) y (Pi.single i 1) :=
      funext fun y ↦ by
        rw [coordPartial_apply, ((hcp1_cd j).differentiable one_ne_zero y).lineDeriv_eq_fderiv]
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).continuous.comp
      ((hcp1_cd j).continuous_fderiv one_ne_zero)
  have hcp1_cs (i : Fin d) : HasCompactSupport (coordPartial i f) := by
    refine HasCompactSupport.of_support_subset_isCompact hf.2 fun y hy ↦ ?_
    by_contra hnot
    have h0 : f =ᶠ[𝓝 y] fun _ ↦ 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hcp0 := (coordPartial_congr_nhds h0 i).eq_of_nhds
    have hzero : coordPartial i f y = 0 := by
      rw [hcp0, coordPartial_eq_deriv_update]; simp
    exact hy hzero
  have hcp2_cs (i j : Fin d) : HasCompactSupport (coordPartial i (coordPartial j f)) := by
    refine HasCompactSupport.of_support_subset_isCompact (hcp1_cs j) fun y hy ↦ ?_
    by_contra hnot
    have h0 : coordPartial j f =ᶠ[𝓝 y] fun _ ↦ 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hcp0 := (coordPartial_congr_nhds h0 i).eq_of_nhds
    have hzero : coordPartial i (coordPartial j f) y = 0 := by
      rw [hcp0, coordPartial_eq_deriv_update]; simp
    exact hy hzero
  have hcont : Continuous (fun p : ℝ × (Fin d → ℝ) ↦
      multivariateDiffusionGenerator (b p.1) (A p.1) f p.2) := by
    simp_rw [multivariateDiffusionGenerator_apply]
    have h1 : Continuous (fun p : ℝ × (Fin d → ℝ) ↦
        ∑ i : Fin d, b p.1 p.2 i * coordPartial i f p.2) := by
      have hsum : Continuous
          (∑ i ∈ (Finset.univ : Finset (Fin d)),
            fun p : ℝ × (Fin d → ℝ) ↦ b p.1 p.2 i * coordPartial i f p.2) :=
        Finset.sum_induction
          (fun i (p : ℝ × (Fin d → ℝ)) ↦ b p.1 p.2 i * coordPartial i f p.2)
          Continuous (fun _ _ ha hb ↦ ha.add hb) continuous_const fun i _ ↦
            (hb_cont i).mul ((hcp1_cont i).comp continuous_snd)
      convert hsum using 1; ext p; simp [Finset.sum_apply]
    have h2 : Continuous (fun p : ℝ × (Fin d → ℝ) ↦
        ∑ i : Fin d, ∑ j : Fin d, A p.1 p.2 i j * coordPartial i (coordPartial j f) p.2) := by
      have hsum : Continuous
          (∑ i ∈ (Finset.univ : Finset (Fin d)),
            fun p : ℝ × (Fin d → ℝ) ↦
              ∑ j : Fin d, A p.1 p.2 i j * coordPartial i (coordPartial j f) p.2) :=
        Finset.sum_induction
          (fun i (p : ℝ × (Fin d → ℝ)) ↦
            ∑ j : Fin d, A p.1 p.2 i j * coordPartial i (coordPartial j f) p.2)
          Continuous (fun _ _ ha hb ↦ ha.add hb) continuous_const fun i _ ↦ by
            have hinner : Continuous
                (∑ j ∈ (Finset.univ : Finset (Fin d)),
                  fun p : ℝ × (Fin d → ℝ) ↦
                    A p.1 p.2 i j * coordPartial i (coordPartial j f) p.2) :=
              Finset.sum_induction
                (fun j (p : ℝ × (Fin d → ℝ)) ↦
                  A p.1 p.2 i j * coordPartial i (coordPartial j f) p.2)
                Continuous (fun _ _ ha hb ↦ ha.add hb) continuous_const fun j _ ↦
                  (hA_cont i j).mul ((hcp2_cont i j).comp continuous_snd)
            convert hinner using 1; ext p; simp [Finset.sum_apply]
      convert hsum using 1; ext p; simp [Finset.sum_apply]
    exact h1.add (continuous_const.mul h2)
  have hbdd1 (i : Fin d) : ∃ M : ℝ, 0 ≤ M ∧ ∀ y, |coordPartial i f y| ≤ M := by
    obtain ⟨C, hC⟩ := (hcp1_cs i).exists_bound_of_continuous (hcp1_cont i)
    exact ⟨max 0 C, le_max_left _ _, fun y ↦
      (Real.norm_eq_abs _).symm.trans_le ((hC y).trans (le_max_right _ _))⟩
  have hbdd2 (i j : Fin d) : ∃ M : ℝ, 0 ≤ M ∧ ∀ y, |coordPartial i (coordPartial j f) y| ≤ M := by
    obtain ⟨C, hC⟩ := (hcp2_cs i j).exists_bound_of_continuous (hcp2_cont i j)
    exact ⟨max 0 C, le_max_left _ _, fun y ↦
      (Real.norm_eq_abs _).symm.trans_le ((hC y).trans (le_max_right _ _))⟩
  choose M1 hM1_nn hM1 using hbdd1
  choose M2 hM2_nn hM2 using hbdd2
  refine ⟨hcont,
    (∑ i : Fin d, Cb * M1 i) + (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, CA * M2 i j, fun p ↦ ?_⟩
  rw [multivariateDiffusionGenerator_apply]
  have h1 : |∑ i : Fin d, b p.1 p.2 i * coordPartial i f p.2| ≤ ∑ i : Fin d, Cb * M1 i :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
      rw [abs_mul]; exact mul_le_mul (hb_bdd _ _ _) (hM1 i _) (abs_nonneg _) hCb)
  have h2 : |(1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
        A p.1 p.2 i j * coordPartial i (coordPartial j f) p.2| ≤
      (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, CA * M2 i j := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]; exact mul_le_mul (hA_bdd _ _ _ _) (hM2 i j _) (abs_nonneg _) hCA)))
      (by positivity)
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- Logarithmic radial Lyapunov function `y ↦ log (1 + ∑_j y_j^2)` on `Fin d → ℝ`. -/
private def logLyap {d : ℕ} (y : Fin d → ℝ) : ℝ :=
  Real.log (1 + ∑ j : Fin d, (y j) ^ 2)

private lemma logLyap_denom_pos {d : ℕ} (y : Fin d → ℝ) :
    0 < 1 + ∑ j : Fin d, (y j) ^ 2 := by
  have hsum : 0 ≤ ∑ j : Fin d, (y j) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

private lemma contDiff_logLyap (d : ℕ) : ContDiff ℝ 2 (logLyap (d := d)) := by
  refine ContDiff.log ?_ fun y ↦ (logLyap_denom_pos y).ne'
  refine contDiff_const.add (ContDiff.sum fun j _ ↦ ?_)
  exact (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) j).pow 2

private lemma hasDerivAt_sum_sq_update {d : ℕ} (y : Fin d → ℝ) (i : Fin d) :
    HasDerivAt (fun t : ℝ ↦ 1 + ∑ j : Fin d, (Function.update y i t j) ^ 2)
      (2 * y i) (y i) := by
  have hfun : (fun t : ℝ ↦ 1 + ∑ j : Fin d, (Function.update y i t j) ^ 2) =
      fun t : ℝ ↦ (1 + ∑ j ∈ Finset.univ.erase i, (y j) ^ 2) + t ^ 2 := by
    ext t
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hrest : ∑ j ∈ Finset.univ.erase i, (Function.update y i t j) ^ 2 =
        ∑ j ∈ Finset.univ.erase i, (y j) ^ 2 :=
      Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [Function.update_self, hrest]; ring
  rw [hfun]
  have hd := (hasDerivAt_const (y i) (1 + ∑ j ∈ Finset.univ.erase i, (y j) ^ 2)).add
    ((hasDerivAt_id (y i)).pow 2)
  convert hd using 1
  · ext t; simp
  · simp

private lemma coordPartial_logLyap {d : ℕ} (i : Fin d) (y : Fin d → ℝ) :
    coordPartial i logLyap y = 2 * y i / (1 + ∑ j : Fin d, (y j) ^ 2) := by
  rw [coordPartial_eq_deriv_update]
  have hd := (hasDerivAt_sum_sq_update y i).log (by
    simpa [Function.update_eq_self] using (logLyap_denom_pos y).ne')
  simpa [logLyap, Function.update_eq_self] using hd.deriv

private lemma coordPartial_coordPartial_logLyap {d : ℕ} (i j : Fin d) (y : Fin d → ℝ) :
    coordPartial i (coordPartial j logLyap) y =
      (if i = j then 2 / (1 + ∑ k : Fin d, (y k) ^ 2) else 0) -
        4 * y i * y j / (1 + ∑ k : Fin d, (y k) ^ 2) ^ 2 := by
  rw [coordPartial_eq_deriv_update]
  have hfun : (fun t : ℝ ↦ coordPartial j logLyap (Function.update y i t)) =
      (fun t : ℝ ↦ 2 * Function.update y i t j) /
        (fun t : ℝ ↦ 1 + ∑ k : Fin d, (Function.update y i t k) ^ 2) :=
    funext fun t ↦ coordPartial_logLyap j _
  rw [hfun]
  have hnum : HasDerivAt (fun t : ℝ ↦ 2 * Function.update y i t j)
      (if i = j then 2 else 0) (y i) := by
    by_cases hij : i = j
    · subst hij
      have hupd : (fun t : ℝ ↦ 2 * Function.update y i t i) = fun t ↦ 2 * t :=
        funext fun t ↦ by simp
      rw [hupd, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
      simpa using (hasDerivAt_id (y i)).const_mul (2 : ℝ)
    · have hc : (fun t : ℝ ↦ 2 * Function.update y i t j) = fun _ ↦ 2 * y j :=
        funext fun t ↦ by rw [Function.update_of_ne (Ne.symm hij)]
      rw [hc]
      simp only [hij, ↓reduceIte]
      exact hasDerivAt_const (y i) _
  have hden := hasDerivAt_sum_sq_update y i
  have hden_ne : 1 + ∑ k : Fin d, (Function.update y i (y i) k) ^ 2 ≠ 0 := by
    simpa [Function.update_eq_self] using (logLyap_denom_pos y).ne'
  have hdiv := (hnum.div hden hden_ne).deriv
  simp only [Function.update_eq_self] at hdiv
  rw [hdiv]
  set S : ℝ := 1 + ∑ k : Fin d, (y k) ^ 2
  have hS : S ≠ 0 := (logLyap_denom_pos y).ne'
  split_ifs <;> field_simp [hS] <;> ring

private lemma abs_multivariateDiffusionGenerator_logLyap_le {d : ℕ}
    {b : (Fin d → ℝ) → Fin d → ℝ} {A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {Cb CA : ℝ} (hCb : 0 ≤ Cb) (hCA : 0 ≤ CA)
    (hb : ∀ y i, |b y i| ≤ Cb) (hA : ∀ y i j, |A y i j| ≤ CA) (y : Fin d → ℝ) :
    |multivariateDiffusionGenerator b A logLyap y| ≤
      (d : ℝ) * Cb + 3 * (d : ℝ) ^ 2 * CA := by
  set S : ℝ := 1 + ∑ k : Fin d, (y k) ^ 2
  have hS1 : 1 ≤ S := by
    have hsum : 0 ≤ ∑ k : Fin d, (y k) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  have hSpos : 0 < S := by linarith
  have hsq_le (i : Fin d) : (y i) ^ 2 ≤ S := by
    have hle : (y i) ^ 2 ≤ ∑ k : Fin d, (y k) ^ 2 :=
      Finset.single_le_sum (fun k _ ↦ sq_nonneg (y k)) (Finset.mem_univ i)
    linarith
  have hcp1 (i : Fin d) : |coordPartial i logLyap y| ≤ 1 := by
    rw [coordPartial_logLyap, abs_div, abs_of_pos hSpos, div_le_one hSpos]
    have h2 : 2 * |y i| ≤ 1 + (y i) ^ 2 := by nlinarith [sq_nonneg (|y i| - 1), sq_abs (y i)]
    have hle : (y i) ^ 2 ≤ ∑ k : Fin d, (y k) ^ 2 :=
      Finset.single_le_sum (fun k _ ↦ sq_nonneg (y k)) (Finset.mem_univ i)
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
    linarith
  have hcp2 (i j : Fin d) : |coordPartial i (coordPartial j logLyap) y| ≤ 6 := by
    rw [coordPartial_coordPartial_logLyap]
    have ha : |if i = j then 2 / S else 0| ≤ 2 := by
      split_ifs
      · rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2), abs_of_pos hSpos]
        exact div_le_self (by positivity) hS1
      · norm_num
    have hb' : |4 * y i * y j / S ^ 2| ≤ 4 := by
      rw [abs_div, abs_of_pos (pow_pos hSpos 2), div_le_iff₀ (pow_pos hSpos 2)]
      have hprod : 2 * |y i| * |y j| ≤ (y i) ^ 2 + (y j) ^ 2 := by
        nlinarith [sq_nonneg (|y i| - |y j|), sq_abs (y i), sq_abs (y j)]
      have h4 : |4 * y i * y j| = 4 * |y i| * |y j| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4)]
      rw [h4]
      nlinarith [hsq_le i, hsq_le j, hS1]
    exact (abs_sub _ _).trans (by linarith)
  rw [multivariateDiffusionGenerator_apply]
  have h1 : |∑ i : Fin d, b y i * coordPartial i logLyap y| ≤ (d : ℝ) * Cb := by
    have hterm (i : Fin d) : |b y i * coordPartial i logLyap y| ≤ Cb := by
      rw [abs_mul]
      calc |b y i| * |coordPartial i logLyap y| ≤ Cb * 1 :=
            mul_le_mul (hb y i) (hcp1 i) (abs_nonneg _) hCb
        _ = Cb := mul_one Cb
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq (by simp [Finset.sum_const]))
  have h2 : |(1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
        A y i j * coordPartial i (coordPartial j logLyap) y| ≤ 3 * (d : ℝ) ^ 2 * CA := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hsum : |∑ i : Fin d, ∑ j : Fin d, A y i j * coordPartial i (coordPartial j logLyap) y| ≤
        ∑ i : Fin d, ∑ j : Fin d, CA * 6 :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]
          exact mul_le_mul (hA y i j) (hcp2 i j) (abs_nonneg _) hCA))
    calc (1 / 2 : ℝ) * |∑ i : Fin d, ∑ j : Fin d,
            A y i j * coordPartial i (coordPartial j logLyap) y|
        ≤ (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, CA * 6 :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 3 * (d : ℝ) ^ 2 * CA := by simp; ring
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

theorem norm_eval_le_of_le_clamped_firstHittingTime {d : ℕ} {R : ℝ} {N : ℕ}
    {γ : C(ℝ≥0, ℝ × (Fin d → ℝ))} (h0 : ‖(γ 0).2‖ < R) {r : ℝ≥0}
    (hr : r ≤ clampedStopTime (N : ℝ≥0)
      (firstHittingTime {p : ℝ × (Fin d → ℝ) | R ≤ ‖p.2‖}) γ) :
    ‖(γ r).2‖ ≤ R := by
  let F : Set (ℝ × (Fin d → ℝ)) := {p | R ≤ ‖p.2‖}
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ r) with hr0 | hr_pos
  · rw [← hr0]; exact h0.le
  · have hle_hit : (r : ℝ≥0∞) ≤ firstHittingTime F γ := by
      have h1 : (r : ℝ≥0∞) ≤ (clampedStopTime (N : ℝ≥0) (firstHittingTime F) γ : ℝ≥0∞) :=
        ENNReal.coe_le_coe.mpr hr
      have h2 : (clampedStopTime (N : ℝ≥0) (firstHittingTime F) γ : ℝ≥0∞) ≤
          firstHittingTime F γ := by
        change ((min ((N : ℝ≥0) : ℝ≥0∞) (firstHittingTime F γ)).toNNReal : ℝ≥0∞) ≤ _
        exact (ENNReal.coe_toNNReal
          (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _))).trans_le (min_le_right _ _)
      exact h1.trans h2
    have hlt_le (n : ℕ) :
        ‖(γ (r * (1 - ((n : ℝ≥0) + 2)⁻¹))).2‖ ≤ R := by
      have hfac_lt : (1 : ℝ≥0) - ((n : ℝ≥0) + 2)⁻¹ < 1 := by
        have hpos : (0 : ℝ≥0) < ((n : ℝ≥0) + 2)⁻¹ := by positivity
        exact tsub_lt_self zero_lt_one hpos
      have hs_lt : r * (1 - ((n : ℝ≥0) + 2)⁻¹) < r := by
        simpa using mul_lt_mul_of_pos_left hfac_lt hr_pos
      have hnot : γ (r * (1 - ((n : ℝ≥0) + 2)⁻¹)) ∉ F :=
        not_mem_of_lt_firstHittingTime (lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr hs_lt) hle_hit)
      exact (not_le.mp hnot).le
    have htend : Tendsto (fun n : ℕ ↦ r * (1 - ((n : ℝ≥0) + 2)⁻¹)) atTop (𝓝 r) := by
      have h0' : Tendsto (fun n : ℕ ↦ ((n : ℝ≥0) + 2)⁻¹) atTop (𝓝 (0 : ℝ≥0)) := by
        have hR : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 2)⁻¹ : ℝ)) atTop (𝓝 (0 : ℝ)) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        exact NNReal.tendsto_coe.mp (by simpa using hR)
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ≥0) - ((n : ℝ≥0) + 2)⁻¹) atTop
          (𝓝 ((1 : ℝ≥0) - 0)) := tendsto_const_nhds.sub h0'
      rw [tsub_zero] at h1
      simpa using tendsto_const_nhds.mul h1
    exact le_of_tendsto (((continuous_snd.norm.comp γ.continuous).tendsto r).comp htend)
      (Eventually.of_forall hlt_le)

/-- **Uniform compact containment via logarithmic radial Lyapunov function**: for a canonical
path-space probability law `μ` solving the bounded-coefficient multivariate diffusion martingale
problem on `CompactSupportC2Domain (Fin d → ℝ)`, the exit probability from `‖y‖ < R₁` up to time
`N` is controlled uniformly in terms of `μ {R₀ ≤ ‖(γ 0).2‖}` and `1 / log (1 + R₁^2)`. -/
theorem compact_containment_of_canonical_martingales {d : ℕ}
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
    (N : ℕ) {R₀ R₁ : ℝ} (hR₀ : 0 < R₀) (hR₀₁ : R₀ < R₁) :
    μ {γ : C(ℝ≥0, ℝ × (Fin d → ℝ)) |
        firstHittingTime {p : ℝ × (Fin d → ℝ) | R₁ ≤ ‖p.2‖} γ ≤ ((N : ℝ≥0) : ℝ≥0∞)} ≤
      μ {γ | R₀ ≤ ‖(γ 0).2‖} +
        ENNReal.ofReal ((Real.log (1 + (d : ℝ) * R₀ ^ 2) +
          ((d : ℝ) * Cb + 3 * (d : ℝ) ^ 2 * CA) * (N : ℝ)) / Real.log (1 + R₁ ^ 2)) := by
  have hR₁ : 0 < R₁ := hR₀.trans hR₀₁
  let F : Set (ℝ × (Fin d → ℝ)) := {p | R₁ ≤ ‖p.2‖}
  have hF : IsClosed F := isClosed_le continuous_const continuous_snd.norm
  let τ : C(ℝ≥0, ℝ × (Fin d → ℝ)) → ℝ≥0 := clampedStopTime (N : ℝ≥0) (firstHittingTime F)
  let h : (Fin d → ℝ) → ℝ := fun y ↦ logLyap y * smoothCutoffFin d R₁ hR₁ y
  have hh_dom : h ∈ CompactSupportC2Domain (Fin d → ℝ) :=
    mul_smoothCutoffFin_mem_domain hR₁ (contDiff_logLyap d)
  let g : ℝ × (Fin d → ℝ) → ℝ := fun p ↦ multivariateDiffusionGenerator (b p.1) (A p.1) h p.2
  obtain ⟨hg_cont, Mg, hMg⟩ :=
    contDiff_and_bounded_multivariateDiffusionGenerator hb_cont hA_cont hCb hCA hb_bdd hA_bdd hh_dom
  have hh_cont : Continuous h := (mem_compactSupportC2Domain_iff.mp hh_dom).1.continuous
  obtain ⟨Mh, hMh⟩ : ∃ Mh : ℝ, ∀ y, |h y| ≤ Mh := by
    obtain ⟨C, hC⟩ :=
      (mem_compactSupportC2Domain_iff.mp hh_dom).2.exists_bound_of_continuous hh_cont
    exact ⟨C, fun y ↦ (Real.norm_eq_abs _).symm.trans_le (hC y)⟩
  let M : ℝ≥0 → C(ℝ≥0, ℝ × (Fin d → ℝ)) → ℝ := fun t γ ↦
    h (γ t).2 - h (γ 0).2 - ∫ r in (0 : ℝ)..(t : ℝ), g (γ r.toNNReal)
  have hM_mart : Martingale M (pathFiltration (ℝ × (Fin d → ℝ))) μ := hmart h hh_dom
  have hM_cont (γ : C(ℝ≥0, ℝ × (Fin d → ℝ))) : Continuous (fun t ↦ M t γ) := by
    have h1 : Continuous (fun t : ℝ≥0 ↦ h (γ t).2 - h (γ 0).2) :=
      (hh_cont.comp (continuous_snd.comp γ.continuous)).sub continuous_const
    have h2 : Continuous (fun t : ℝ≥0 ↦ ∫ r in (0 : ℝ)..(t : ℝ), g (γ r.toNNReal)) :=
      (intervalIntegral.continuous_primitive (fun a b ↦
        (hg_cont.comp (γ.continuous.comp continuous_real_toNNReal)).intervalIntegrable a b) 0).comp
        NNReal.continuous_coe
    exact h1.sub h2
  let CM : ℝ≥0 := (2 * max 0 Mh + ((N : ℝ) + 1) * max 0 Mg).toNNReal
  have hM_bdd : ∀ t ≤ (N : ℝ≥0) + 1, ∀ γ, |M t γ| ≤ (CM : ℝ) := fun t ht γ ↦ by
    have h1 : |h (γ t).2 - h (γ 0).2| ≤ 2 * max 0 Mh := by
      have ha : |h (γ t).2| ≤ max 0 Mh := (hMh _).trans (le_max_right _ _)
      have hb' : |h (γ 0).2| ≤ max 0 Mh := (hMh _).trans (le_max_right _ _)
      exact (abs_sub _ _).trans (by linarith)
    have h2 : |∫ r in (0 : ℝ)..(t : ℝ), g (γ r.toNNReal)| ≤ ((N : ℝ) + 1) * max 0 Mg := by
      have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (t : ℝ))
        (f := fun r ↦ g (γ r.toNNReal)) (C := max 0 Mg) fun r _ ↦
          (Real.norm_eq_abs _).trans_le ((hMg _).trans (le_max_right _ _))
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg t.coe_nonneg] at hi
      have htR : (t : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast ht
      exact hi.trans (by nlinarith [le_max_left (0 : ℝ) Mg])
    have hsum : |M t γ| ≤ 2 * max 0 Mh + ((N : ℝ) + 1) * max 0 Mg :=
      (abs_sub _ _).trans (add_le_add h1 h2)
    exact hsum.trans (Real.le_coe_toNNReal _)
  let A₀ : Set C(ℝ≥0, ℝ × (Fin d → ℝ)) := {γ | ‖(γ 0).2‖ < R₀}
  have hA₀_meas : MeasurableSet[pathFiltration (ℝ × (Fin d → ℝ)) 0] A₀ :=
    (isOpen_lt continuous_snd.norm continuous_const).measurableSet.preimage
      (measurable_eval_pathFiltration 0)
  let H : C(ℝ≥0, ℝ × (Fin d → ℝ)) → ℝ := A₀.indicator (fun _ ↦ 1)
  have hH_meas : StronglyMeasurable[pathFiltration (ℝ × (Fin d → ℝ)) 0] H :=
    stronglyMeasurable_const.indicator hA₀_meas
  have hH_bdd : ∀ γ, |H γ| ≤ ((1 : ℝ≥0) : ℝ) := fun γ ↦ by
    by_cases hγ : γ ∈ A₀ <;> simp [H, hγ]
  have hstop0 := integral_mul_stopped_sub_eq_zero hM_mart hM_cont hM_bdd
    zero_le le_rfl hH_meas hH_bdd
    (isStoppingTime_clamped_firstHittingTime hF (N : ℝ≥0))
    (fun γ ↦ clampedStopTime_le (N : ℝ≥0) _ γ)
  have hτ_le_N (γ : C(ℝ≥0, ℝ × (Fin d → ℝ))) : τ γ ≤ (N : ℝ≥0) :=
    clampedStopTime_le (N : ℝ≥0) _ γ
  have hτ_meas : Measurable τ := measurable_clampedStopTime (measurable_firstHittingTime hF) _
  have hMτ_eq (γ : C(ℝ≥0, ℝ × (Fin d → ℝ))) :
      M (min (N : ℝ≥0) (τ γ)) γ - M (min 0 (τ γ)) γ =
        h (γ (τ γ)).2 - h (γ 0).2 - ∫ r in (0 : ℝ)..(τ γ : ℝ), g (γ r.toNNReal) := by
    rw [min_eq_right (hτ_le_N γ), min_eq_left zero_le]
    simp [M]
  set K : ℝ := (d : ℝ) * Cb + 3 * (d : ℝ) ^ 2 * CA
  have hK_nn : 0 ≤ K := by positivity
  have hpt (γ : C(ℝ≥0, ℝ × (Fin d → ℝ))) :
      A₀.indicator (fun γ ↦ h (γ (τ γ)).2) γ ≤
        Real.log (1 + (d : ℝ) * R₀ ^ 2) + K * (N : ℝ) +
          H γ * (M (min (N : ℝ≥0) (τ γ)) γ - M (min 0 (τ γ)) γ) := by
    rw [hMτ_eq]
    by_cases hγ : γ ∈ A₀
    · have h0_lt : ‖(γ 0).2‖ < R₀ := hγ
      have h0_lt1 : ‖(γ 0).2‖ < R₁ := h0_lt.trans hR₀₁
      have h0_le : h (γ 0).2 ≤ Real.log (1 + (d : ℝ) * R₀ ^ 2) := by
        have hψ0 : smoothCutoffFin d R₁ hR₁ (γ 0).2 = 1 :=
          smoothCutoffFin_eq_one_of_norm_le hR₁ (by linarith)
        have h0_eq : h (γ 0).2 = logLyap (γ 0).2 := by simp [h, hψ0]
        rw [h0_eq]
        refine Real.log_le_log (logLyap_denom_pos _) ?_
        have hsum : ∑ j : Fin d, ((γ 0).2 j) ^ 2 ≤ (d : ℝ) * R₀ ^ 2 := by
          calc ∑ j : Fin d, ((γ 0).2 j) ^ 2
              ≤ ∑ _j : Fin d, R₀ ^ 2 := Finset.sum_le_sum fun j _ ↦ by
                have hj : |(γ 0).2 j| ≤ R₀ :=
                  ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm (γ 0).2 j)).trans h0_lt.le
                nlinarith [sq_abs ((γ 0).2 j), abs_nonneg ((γ 0).2 j)]
            _ = (d : ℝ) * R₀ ^ 2 := by simp
        linarith
      have hg_le : ∫ r in (0 : ℝ)..(τ γ : ℝ), g (γ r.toNNReal) ≤ K * (N : ℝ) := by
        have hle1 : ∫ r in (0 : ℝ)..(τ γ : ℝ), g (γ r.toNNReal) ≤
            ∫ _r in (0 : ℝ)..(τ γ : ℝ), K := by
          refine intervalIntegral.integral_mono_on (τ γ).coe_nonneg
            ((hg_cont.comp (γ.continuous.comp continuous_real_toNNReal)).intervalIntegrable _ _)
            intervalIntegrable_const fun r hr ↦ ?_
          have hr_le : r.toNNReal ≤ τ γ := Real.toNNReal_le_iff_le_coe.mpr hr.2
          have hnorm : ‖(γ r.toNNReal).2‖ ≤ R₁ :=
            norm_eval_le_of_le_clamped_firstHittingTime h0_lt1 hr_le
          have hg_eq : g (γ r.toNNReal) =
              multivariateDiffusionGenerator (b (γ r.toNNReal).1) (A (γ r.toNNReal).1)
                logLyap (γ r.toNNReal).2 :=
            multivariateDiffusionGenerator_mul_smoothCutoffFin_eq hR₁ _ _ hnorm
          rw [hg_eq]
          exact (le_abs_self _).trans (abs_multivariateDiffusionGenerator_logLyap_le hCb hCA
            (hb_bdd _) (hA_bdd _) _)
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle1
        have hτR : (τ γ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hτ_le_N γ
        exact hle1.trans (by nlinarith)
      simp only [Set.indicator_of_mem hγ, H, one_mul]
      linarith
    · simp only [Set.indicator_of_notMem hγ, H, zero_mul, add_zero]
      have hlog_nn : 0 ≤ Real.log (1 + (d : ℝ) * R₀ ^ 2) :=
        Real.log_nonneg (by nlinarith [Nat.cast_nonneg (α := ℝ) d, sq_nonneg R₀])
      linarith [mul_nonneg hK_nn (Nat.cast_nonneg (α := ℝ) N)]
  have hLHS_int : Integrable (A₀.indicator (fun γ ↦ h (γ (τ γ)).2)) μ := by
    have hmeas : Measurable (fun γ : C(ℝ≥0, ℝ × (Fin d → ℝ)) ↦ h (γ (τ γ)).2) :=
      hh_cont.measurable.comp (continuous_snd.measurable.comp
        (continuous_eval.measurable.comp (measurable_id.prodMk hτ_meas)))
    exact (Integrable.of_bound hmeas.aestronglyMeasurable Mh
      (ae_of_all _ fun γ ↦ (Real.norm_eq_abs _).trans_le (hMh _))).indicator
      ((pathFiltration _).le 0 A₀ hA₀_meas)
  have hHM_int :
      Integrable (fun γ ↦ H γ * (M (min (N : ℝ≥0) (τ γ)) γ - M (min 0 (τ γ)) γ)) μ := by
    have hmeas : Measurable (fun γ : C(ℝ≥0, ℝ × (Fin d → ℝ)) ↦
        M (min (N : ℝ≥0) (τ γ)) γ - M (min 0 (τ γ)) γ) := by
      simp_rw [hMτ_eq]
      have h1 : Measurable (fun γ : C(ℝ≥0, ℝ × (Fin d → ℝ)) ↦ h (γ (τ γ)).2) :=
        hh_cont.measurable.comp (continuous_snd.measurable.comp
          (continuous_eval.measurable.comp (measurable_id.prodMk hτ_meas)))
      have h2 : Measurable (fun γ : C(ℝ≥0, ℝ × (Fin d → ℝ)) ↦ h (γ 0).2) :=
        hh_cont.measurable.comp
          (continuous_snd.measurable.comp (continuous_eval_const 0).measurable)
      have h3 : Measurable (fun γ : C(ℝ≥0, ℝ × (Fin d → ℝ)) ↦
          ∫ r in (0 : ℝ)..(τ γ : ℝ), g (γ r.toNNReal)) := by
        have hjoint : Continuous (fun p : C(ℝ≥0, ℝ × (Fin d → ℝ)) × ℝ≥0 ↦
            ∫ r in (0 : ℝ)..(p.2 : ℝ), g (p.1 r.toNNReal)) := by
          refine continuous_iff_seqContinuous.mpr fun u p hu ↦ ?_
          have h1' : Tendsto (fun n ↦ ∫ r in (0 : ℝ)..(p.2 : ℝ), g ((u n).1 r.toNNReal)) atTop
              (𝓝 (∫ r in (0 : ℝ)..(p.2 : ℝ), g (p.1 r.toNNReal))) :=
            (continuous_intervalIntegral_eval hg_cont hMg p.2).tendsto p.1 |>.comp
              (continuous_fst.tendsto p |>.comp hu)
          have h2' : Tendsto (fun n ↦ ∫ r in (p.2 : ℝ)..((u n).2 : ℝ), g ((u n).1 r.toNNReal))
              atTop (𝓝 0) := by
            refine squeeze_zero_norm (a := fun n ↦ max 0 Mg * |((u n).2 : ℝ) - (p.2 : ℝ)|)
              (fun n ↦ ?_) ?_
            · have hi := intervalIntegral.norm_integral_le_of_norm_le_const
                (a := (p.2 : ℝ)) (b := ((u n).2 : ℝ)) (f := fun r ↦ g ((u n).1 r.toNNReal))
                (C := max 0 Mg) fun r _ ↦
                  (Real.norm_eq_abs _).trans_le ((hMg _).trans (le_max_right _ _))
              simpa [mul_comm] using hi
            · have hdiff : Tendsto (fun n ↦ |((u n).2 : ℝ) - (p.2 : ℝ)|) atTop (𝓝 0) := by
                have hcoe := (NNReal.continuous_coe.tendsto p.2).comp
                  ((continuous_snd.tendsto p).comp hu)
                have hsub := hcoe.sub (tendsto_const_nhds (x := (p.2 : ℝ)))
                rw [sub_self] at hsub
                simpa using hsub.abs
              simpa using tendsto_const_nhds.mul hdiff
          have hadd := h1'.add h2'
          rw [add_zero] at hadd
          refine hadd.congr fun n ↦ ?_
          exact intervalIntegral.integral_add_adjacent_intervals
            ((hg_cont.comp ((u n).1.continuous.comp continuous_real_toNNReal)).intervalIntegrable
              _ _)
            ((hg_cont.comp ((u n).1.continuous.comp continuous_real_toNNReal)).intervalIntegrable
              _ _)
        exact hjoint.measurable.comp (measurable_id.prodMk hτ_meas)
      exact (h1.sub h2).sub h3
    refine Integrable.of_bound
      (((hH_meas.mono ((pathFiltration _).le 0)).measurable.mul hmeas).aestronglyMeasurable)
      (2 * (CM : ℝ)) (ae_of_all _ fun γ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hdiff : |M (min (N : ℝ≥0) (τ γ)) γ - M (min 0 (τ γ)) γ| ≤ 2 * (CM : ℝ) := by
      have ha := hM_bdd (min (N : ℝ≥0) (τ γ)) ((min_le_left _ _).trans le_self_add) γ
      have hb' := hM_bdd (min 0 (τ γ)) ((min_le_left _ _).trans zero_le) γ
      exact (abs_sub _ _).trans (by linarith)
    calc |H γ| * |M (min (N : ℝ≥0) (τ γ)) γ - M (min 0 (τ γ)) γ|
        ≤ 1 * (2 * (CM : ℝ)) := mul_le_mul (hH_bdd γ) hdiff (abs_nonneg _) zero_le_one
      _ = 2 * (CM : ℝ) := one_mul _
  have hint_le : ∫ γ, A₀.indicator (fun γ ↦ h (γ (τ γ)).2) γ ∂μ ≤
      Real.log (1 + (d : ℝ) * R₀ ^ 2) + K * (N : ℝ) := by
    have hle := integral_mono hLHS_int ((integrable_const _).add hHM_int) hpt
    simp only [Pi.add_apply] at hle
    rw [integral_add (integrable_const _) hHM_int, integral_const, probReal_univ, one_smul] at hle
    have h0 : ∫ ω, H ω * (M (min (N : ℝ≥0) (τ ω)) ω - M (min 0 (τ ω)) ω) ∂μ = 0 := hstop0
    rw [h0, add_zero] at hle
    exact hle
  have hlog_pos : 0 < Real.log (1 + R₁ ^ 2) := Real.log_pos (by nlinarith)
  let E : Set C(ℝ≥0, ℝ × (Fin d → ℝ)) := {γ | firstHittingTime F γ ≤ ((N : ℝ≥0) : ℝ≥0∞)}
  have hsplit : E ⊆ {γ | R₀ ≤ ‖(γ 0).2‖} ∪ (E ∩ A₀) := fun γ hγ ↦ by
    by_cases h0 : ‖(γ 0).2‖ < R₀
    · exact Or.inr ⟨hγ, h0⟩
    · exact Or.inl (not_lt.mp h0)
  have hEA₀ : μ (E ∩ A₀) ≤ ENNReal.ofReal ((Real.log (1 + (d : ℝ) * R₀ ^ 2) + K * (N : ℝ)) /
      Real.log (1 + R₁ ^ 2)) := by
    have hnn (γ : C(ℝ≥0, ℝ × (Fin d → ℝ))) : 0 ≤ A₀.indicator (fun γ ↦ h (γ (τ γ)).2) γ := by
      by_cases hγ : γ ∈ A₀
      · rw [Set.indicator_of_mem hγ]
        exact mul_nonneg (Real.log_nonneg (by
          have : 0 ≤ ∑ j : Fin d, ((γ (τ γ)).2 j) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          linarith)) (smoothCutoffFin_nonneg hR₁ _)
      · rw [Set.indicator_of_notMem hγ]
    have hsub : E ∩ A₀ ⊆ {γ | ENNReal.ofReal (Real.log (1 + R₁ ^ 2)) ≤
        ENNReal.ofReal (A₀.indicator (fun γ ↦ h (γ (τ γ)).2) γ)} := fun γ ⟨hEγ, hAγ⟩ ↦ by
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Set.indicator_of_mem hAγ]
      have hfin : firstHittingTime F γ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hEγ
      have hτ_eq : τ γ = (firstHittingTime F γ).toNNReal := by
        change (min ((N : ℝ≥0) : ℝ≥0∞) (firstHittingTime F γ)).toNNReal = _
        rw [min_eq_right hEγ]
      have hmemF : R₁ ≤ ‖(γ (τ γ)).2‖ := hτ_eq ▸ eval_firstHittingTime_mem hF hfin
      have hnorm_le : ‖(γ (τ γ)).2‖ ≤ R₁ :=
        norm_eval_le_of_le_clamped_firstHittingTime (hAγ.trans hR₀₁) le_rfl
      have hψ1 : smoothCutoffFin d R₁ hR₁ (γ (τ γ)).2 = 1 :=
        smoothCutoffFin_eq_one_of_norm_le hR₁ (by linarith)
      have hτ_lyap : h (γ (τ γ)).2 = logLyap (γ (τ γ)).2 := by simp [h, hψ1]
      rw [hτ_lyap]
      refine Real.log_le_log (by positivity) ?_
      have hsq : R₁ ^ 2 ≤ ∑ j : Fin d, ((γ (τ γ)).2 j) ^ 2 := by
        rcases eq_or_ne d 0 with rfl | hd
        · exfalso
          have h0 : ‖(γ (τ γ)).2‖ = 0 := by rw [Subsingleton.elim (γ (τ γ)).2 0, norm_zero]
          linarith
        · have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
          obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
            (fun j : Fin d ↦ ‖(γ (τ γ)).2 j‖₊)
          have hnorm_eq : ‖(γ (τ γ)).2‖ = |(γ (τ γ)).2 i| := by
            rw [Pi.norm_def, hi]; simp [Real.norm_eq_abs]
          have h1 : R₁ ^ 2 ≤ ((γ (τ γ)).2 i) ^ 2 := by
            rw [hnorm_eq] at hmemF; nlinarith [sq_abs ((γ (τ γ)).2 i)]
          exact h1.trans (Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i))
      linarith
    have hmarkov := mul_meas_ge_le_lintegral₀
      (hLHS_int.aemeasurable.ennreal_ofReal) (ENNReal.ofReal (Real.log (1 + R₁ ^ 2)))
    have hlint_eq : ∫⁻ γ, ENNReal.ofReal (A₀.indicator (fun γ ↦ h (γ (τ γ)).2) γ) ∂μ =
        ENNReal.ofReal (∫ γ, A₀.indicator (fun γ ↦ h (γ (τ γ)).2) γ ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal hLHS_int (ae_of_all _ hnn)).symm
    have hne : ENNReal.ofReal (Real.log (1 + R₁ ^ 2)) ≠ 0 := by positivity
    calc μ (E ∩ A₀)
        ≤ μ {γ | ENNReal.ofReal (Real.log (1 + R₁ ^ 2)) ≤
            ENNReal.ofReal (A₀.indicator (fun γ ↦ h (γ (τ γ)).2) γ)} := measure_mono hsub
      _ ≤ (∫⁻ γ, ENNReal.ofReal (A₀.indicator (fun γ ↦ h (γ (τ γ)).2) γ) ∂μ) /
            ENNReal.ofReal (Real.log (1 + R₁ ^ 2)) := by
          rw [ENNReal.le_div_iff_mul_le (Or.inl hne) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
          exact hmarkov
      _ ≤ ENNReal.ofReal (Real.log (1 + (d : ℝ) * R₀ ^ 2) + K * (N : ℝ)) /
            ENNReal.ofReal (Real.log (1 + R₁ ^ 2)) := by
          rw [hlint_eq]; exact ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal hint_le) _
      _ = ENNReal.ofReal ((Real.log (1 + (d : ℝ) * R₀ ^ 2) + K * (N : ℝ)) /
            Real.log (1 + R₁ ^ 2)) := (ENNReal.ofReal_div_of_pos hlog_pos).symm
  exact (measure_mono hsplit).trans ((measure_union_le _ _).trans (add_le_add le_rfl hEA₀))

end SlowPathTightness

end PaperLib.ProbabilityTheory
