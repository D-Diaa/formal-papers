/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Diffusion.EllipticMartingaleUniqueness
public import PaperLib.Probability.Diffusion.FellerDiffusion
public import PaperLib.Probability.Diffusion.Generator
public import PaperLib.Probability.Diffusion.MartingaleProblem
public import PaperLib.Probability.FunctionalLimit.PathConvergence

import PaperLib.Probability.Diffusion.CosineAveraging
import PaperLib.Probability.Diffusion.MartingaleTightness
import PaperLib.Probability.Diffusion.PathSpaceDuhamel
import PaperLib.Probability.Diffusion.SlowPathTightness
import PaperLib.Probability.FunctionalLimit.ContinuousMapping
import PaperLib.Probability.MarkovProcess.PathLawFamily
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable
import TauCeti.MeasureTheory.Measure.Prokhorov

/-!
# Path-Space Averaging Convergence from Martingale-Problem Uniqueness

This module combines coefficient clamping to `[0, τ]`, sequential reduction, uniform slow-path
tightness (`SlowPathTightness`), and cosine-mode weak-limit martingale identification
(`CosineAveraging`) to deduce weak path-space convergence `continuousPathOf (Y a) ⇒
continuousPathOf Ybar` on `C(ℝ≥0, Fin d → ℝ)` from uniqueness of the averaged martingale problem
(Pavliotis–Stuart 2008, Ch. 10 & §17.4).

## Main declarations

* `PaperLib.ProbabilityTheory.tendstoInDistribution_averaged_of_fast_slow`

* `\label{ac:sec}`: section overview.
* `\label{ac:thm-averaging-convergence}`:
  `PaperLib.ProbabilityTheory.tendstoInDistribution_averaged_of_fast_slow`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal Interval Matrix NNReal Topology

namespace PaperLib.ProbabilityTheory

private lemma integral_mul_martingale_sub_eq_zero' {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ P)
    {s t : ℝ≥0} (hst : s ≤ t)
    {H : Ω → ℝ} (hH_meas : StronglyMeasurable[ℱ s] H) {CH : ℝ} (hH_bdd : ∀ ω, |H ω| ≤ CH) :
    ∫ ω, H ω * (M t ω - M s ω) ∂P = 0 := by
  have hH_ae : AEStronglyMeasurable H P := (hH_meas.mono (ℱ.le s)).aestronglyMeasurable
  have hH_bound : ∀ᵐ ω ∂P, ‖H ω‖ ≤ CH :=
    ae_of_all _ fun ω ↦ (Real.norm_eq_abs _).trans_le (hH_bdd ω)
  have hHMt : Integrable (fun ω ↦ H ω * M t ω) P := (hM.integrable t).bdd_mul hH_ae hH_bound
  have hHMs : Integrable (fun ω ↦ H ω * M s ω) P := (hM.integrable s).bdd_mul hH_ae hH_bound
  have hce : P[fun ω ↦ H ω * M t ω | ℱ s] =ᵐ[P] fun ω ↦ H ω * M s ω := by
    have h1 := condExp_mul_of_stronglyMeasurable_left hH_meas hHMt (hM.integrable t)
    filter_upwards [h1, hM.condExp_ae_eq hst] with ω hω1 hω2
    change P[H * M t | ℱ s] ω = H ω * M s ω
    rw [hω1, Pi.mul_apply, hω2]
  have heq : ∫ ω, H ω * M t ω ∂P = ∫ ω, H ω * M s ω ∂P := by
    calc ∫ ω, H ω * M t ω ∂P
        = ∫ ω, P[fun ω ↦ H ω * M t ω | ℱ s] ω ∂P := (integral_condExp (ℱ.le s)).symm
      _ = ∫ ω, H ω * M s ω ∂P := integral_congr_ae hce
  have hsub : (fun ω ↦ H ω * (M t ω - M s ω)) = fun ω ↦ H ω * M t ω - H ω * M s ω :=
    funext fun ω ↦ mul_sub _ _ _
  rw [hsub, integral_sub hHMt hHMs, heq, sub_self]

private lemma continuous_intervalIntegral_path' {S : Type*} [TopologicalSpace S]
    [FirstCountableTopology C(ℝ≥0, S)] {g : S → ℝ}
    (hg : Continuous g) {Mg : ℝ} (hMg : ∀ y, |g y| ≤ Mg) (s t : ℝ≥0) :
    Continuous (fun γ : C(ℝ≥0, S) ↦ ∫ r in (s : ℝ)..(t : ℝ), g (γ r.toNNReal)) := by
  rw [continuous_iff_seqContinuous]
  intro v γ hv
  have hdom : IntervalIntegrable (fun _ : ℝ ↦ max 0 Mg) volume (s : ℝ) (t : ℝ) :=
    intervalIntegrable_const
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ max 0 Mg) ?_ ?_ hdom ?_
  · exact Eventually.of_forall fun n ↦
      ((hg.comp ((v n).continuous.comp continuous_real_toNNReal)).aestronglyMeasurable)
  · exact Eventually.of_forall fun n ↦ ae_of_all _ fun r _ ↦
      (Real.norm_eq_abs _).trans_le ((hMg _).trans (le_max_right _ _))
  · exact ae_of_all _ fun r _ ↦
      (hg.tendsto _).comp ((continuous_eval_const r.toNNReal).tendsto γ |>.comp hv)

private lemma stronglyMeasurable_intervalIntegral_path' {S : Type*}
    [MetricSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    {g : S → ℝ} (hg : Continuous g) {Mg : ℝ} (hMg : ∀ y, |g y| ≤ Mg) (t : ℝ≥0) :
    StronglyMeasurable[pathFiltration S t]
      (fun γ : C(ℝ≥0, S) ↦ ∫ r in (0 : ℝ)..(t : ℝ), g (γ r.toNNReal)) := by
  have heq : (fun γ : C(ℝ≥0, S) ↦ ∫ r in (0 : ℝ)..(t : ℝ), g (γ r.toNNReal)) =
      (fun γ : C(ℝ≥0, S) ↦ ∫ r in (0 : ℝ)..(t : ℝ), g (γ r.toNNReal)) ∘
        pathStop t := by
    ext γ
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le t.coe_nonneg] at hr
    have hr_le : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hr.2
    simp [pathStop_apply, min_eq_left hr_le]
  rw [heq]
  exact ((continuous_intervalIntegral_path' hg hMg 0 t).measurable.comp
    (measurable_pathStop_pathFiltration t)).stronglyMeasurable

private lemma canonical_martingale_of_ae_eq {S Ω : Type*}
    [MetricSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → S} (had : Adapted ℱ X)
    (hcont : ∀ᵐ om ∂P, Continuous (fun t ↦ X t om))
    {f g : S → ℝ} (hf : Continuous f) (hg : Continuous g)
    {Mf Mg : ℝ} (hMf : ∀ x, |f x| ≤ Mf) (hMg : ∀ x, |g x| ≤ Mg)
    {M₀ : ℝ≥0 → Ω → ℝ} (hM₀ : Martingale M₀ ℱ P)
    (hM_eq : ∀ t : ℝ≥0, (fun om ↦ f (X t om) - f (X 0 om) -
      ∫ r in (0 : ℝ)..(t : ℝ), g (X r.toNNReal om)) =ᵐ[P] M₀ t) :
    Martingale (fun t (γ : C(ℝ≥0, S)) ↦ f (γ t) - f (γ 0) -
      ∫ r in (0 : ℝ)..(t : ℝ), g (γ r.toNNReal))
      (pathFiltration S) (P.map (continuousPathOf X)) := by
  have hX_ae : AEMeasurable (continuousPathOf X) P :=
    aemeasurable_continuousPathOf (fun t ↦ (had t).mono (ℱ.le t) le_rfl) hcont
  have : IsProbabilityMeasure (P.map (continuousPathOf X)) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hX_ae MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  let M : ℝ≥0 → C(ℝ≥0, S) → ℝ := fun t γ ↦
    f (γ t) - f (γ 0) - ∫ r in (0 : ℝ)..(t : ℝ), g (γ r.toNNReal)
  have hM_adp : StronglyAdapted (pathFiltration S) M := fun t ↦ by
    have h1 : StronglyMeasurable[pathFiltration S t] (fun γ : C(ℝ≥0, S) ↦ f (γ t)) :=
      (hf.measurable.comp (measurable_eval_pathFiltration t)).stronglyMeasurable
    have h2 : StronglyMeasurable[pathFiltration S t] (fun γ : C(ℝ≥0, S) ↦ f (γ 0)) :=
      (hf.measurable.comp ((measurable_eval_pathFiltration 0).mono
        ((pathFiltration S).mono zero_le) le_rfl)).stronglyMeasurable
    exact (h1.sub h2).sub (stronglyMeasurable_intervalIntegral_path' hg hMg t)
  have hM_cont (t : ℝ≥0) : Continuous (M t) :=
    ((hf.comp (continuous_eval_const t)).sub (hf.comp (continuous_eval_const 0))).sub
      (continuous_intervalIntegral_path' hg hMg 0 t)
  have hM_bdd (t : ℝ≥0) : ∃ C : ℝ, ∀ γ, |M t γ| ≤ C := by
    refine ⟨2 * max 0 Mf + max 0 Mg * (t : ℝ), fun γ ↦ ?_⟩
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (t : ℝ))
      (f := fun r ↦ g (γ r.toNNReal)) (C := max 0 Mg)
      fun r _ ↦ (Real.norm_eq_abs _).trans_le ((hMg _).trans (le_max_right _ _))
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg t.coe_nonneg] at hi
    have h1 := (hMf (γ t)).trans (le_max_right 0 Mf)
    have h2 := (hMf (γ 0)).trans (le_max_right 0 Mf)
    exact (abs_sub _ _).trans (by linarith [abs_sub (f (γ t)) (f (γ 0))])
  refine martingale_of_cylinder_integral_eq_zero hM_adp hM_bdd ?_
  intro s t hst m ts hts G hG_cont ⟨CG, hCG⟩
  have hΦ_cont : Continuous (fun γ : C(ℝ≥0, S) ↦ G (fun j ↦ γ (ts j)) * (M t γ - M s γ)) :=
    (hG_cont.comp (continuous_pi fun j ↦ continuous_eval_const (ts j))).mul
      ((hM_cont t).sub (hM_cont s))
  rw [integral_map hX_ae hΦ_cont.aestronglyMeasurable]
  have hae : (fun om ↦ G (fun j ↦ continuousPathOf X om (ts j)) *
      (M t (continuousPathOf X om) - M s (continuousPathOf X om))) =ᵐ[P]
      fun om ↦ G (fun j ↦ X (ts j) om) * (M₀ t om - M₀ s om) := by
    filter_upwards [hcont, hM_eq t, hM_eq s] with om hom hmt hms
    have hMt : M t (continuousPathOf X om) = M₀ t om := by
      rw [← hmt]; simp only [M, continuousPathOf_apply_of_continuous hom]
    have hMs : M s (continuousPathOf X om) = M₀ s om := by
      rw [← hms]; simp only [M, continuousPathOf_apply_of_continuous hom]
    simp only [hMt, hMs, continuousPathOf_apply_of_continuous hom]
  rw [integral_congr_ae hae]
  have hH_meas : StronglyMeasurable[ℱ s] (fun om ↦ G (fun j ↦ X (ts j) om)) := by
    have hpi : Measurable[ℱ s] (fun om j ↦ X (ts j) om) :=
      (@measurable_pi_iff _ _ _ (ℱ s) _ _).mpr fun j ↦
        (had (ts j)).mono (ℱ.mono (hts j)) le_rfl
    exact (hG_cont.measurable.comp hpi).stronglyMeasurable
  exact integral_mul_martingale_sub_eq_zero' hM₀ hst hH_meas (fun om ↦ hCG _)

/-- **Fast–slow diffusion averaging from averaged martingale-problem uniqueness**:
given `(b, A)` continuous and uniformly bounded on `[0, τ] × ℝ^d` (`0 < τ`) with `[0, τ]`-averages
`(b_bar, A_bar)`, if `(θ_a, Y_a)` solves the cosine-mode fast–slow martingale problem eventually as
`a → +∞` with `θ_a ∈ [0, τ]` a.s., `Y_a 0` converges in distribution to `Ybar 0`, and the averaged
martingale problem with initial law `Pbar.map (Ybar 0)` has `Pbar.map (continuousPathOf Ybar)` as
its unique canonical solution, then `continuousPathOf (Y a)` converges in distribution on
`C(ℝ≥0, Fin d → ℝ)` to `continuousPathOf Ybar`. -/
theorem tendstoInDistribution_averaged_of_fast_slow {d : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {b : ℝ → (Fin d → ℝ) → Fin d → ℝ}
    {A : ℝ → (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b_bar : (Fin d → ℝ) → Fin d → ℝ}
    {A_bar : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    (hb_cont : ∀ i, ContinuousOn (fun p : ℝ × (Fin d → ℝ) ↦ b p.1 p.2 i) (Icc 0 τ ×ˢ Set.univ))
    (hA_cont : ∀ i j, ContinuousOn (fun p : ℝ × (Fin d → ℝ) ↦ A p.1 p.2 i j) (Icc 0 τ ×ˢ Set.univ))
    {Cb CA : ℝ} (hCb : 0 ≤ Cb) (hCA : 0 ≤ CA)
    (hb_bdd : ∀ u ∈ Icc 0 τ, ∀ y i, |b u y i| ≤ Cb)
    (hA_bdd : ∀ u ∈ Icc 0 τ, ∀ y i j, |A u y i j| ≤ CA)
    (hb_bar : ∀ y i, b_bar y i = τ⁻¹ * ∫ u in (0 : ℝ)..τ, b u y i)
    (hA_bar : ∀ y i j, A_bar y i j = τ⁻¹ * ∫ u in (0 : ℝ)..τ, A u y i j)
    {Ω : ℝ → Type*} {mΩ : ∀ a, MeasurableSpace (Ω a)}
    {ℱ : ∀ a, Filtration ℝ≥0 (mΩ a)}
    {θ : ∀ a, ℝ≥0 → Ω a → ℝ} {Y : ∀ a, ℝ≥0 → Ω a → (Fin d → ℝ)}
    {P : ∀ a, Measure (Ω a)} [∀ a, IsProbabilityMeasure (P a)]
    (hθ_adp : ∀ᶠ a in atTop, Adapted (ℱ a) (θ a))
    (hθ_cont : ∀ᶠ a in atTop, ∀ᵐ om ∂(P a), Continuous (fun t ↦ θ a t om))
    (hθ_mem : ∀ᶠ a in atTop, ∀ᵐ om ∂(P a), ∀ t : ℝ≥0, θ a t om ∈ Icc 0 τ)
    (hY_adp : ∀ a, Adapted (ℱ a) (Y a))
    (hY_cont : ∀ a, ∀ᵐ om ∂(P a), Continuous (fun t ↦ Y a t om))
    (hmart_cos : ∀ᶠ a in atTop, ∀ k : ℕ, ∀ c ∈ CompactSupportC2Domain (Fin d → ℝ),
      Martingale (fun t om ↦
        Real.cos ((k : ℝ) * Real.pi * θ a t om / τ) * c (Y a t om) -
        Real.cos ((k : ℝ) * Real.pi * θ a 0 om / τ) * c (Y a 0 om) -
        ∫ r in (0 : ℝ)..(t : ℝ),
          (Real.cos ((k : ℝ) * Real.pi * θ a r.toNNReal om / τ) *
            (-(1 / 2 : ℝ) * a ^ 2 * ((k : ℝ) * Real.pi / τ) ^ 2 * c (Y a r.toNNReal om) +
              multivariateDiffusionGenerator (b (θ a r.toNNReal om)) (A (θ a r.toNNReal om))
                c (Y a r.toNNReal om)))) (ℱ a) (P a))
    {Ωbar : Type*} {mΩbar : MeasurableSpace Ωbar}
    {ℱbar : Filtration ℝ≥0 mΩbar}
    {Ybar : ℝ≥0 → Ωbar → (Fin d → ℝ)}
    {Pbar : Measure Ωbar} [IsProbabilityMeasure Pbar]
    (had_bar : Adapted ℱbar Ybar)
    (hcont_bar : ∀ᵐ om ∂Pbar, Continuous (fun t ↦ Ybar t om))
    (hinit : TendstoInDistribution (fun a ↦ Y a 0) atTop (Ybar 0) P Pbar)
    (huniq : ∀ (Q : Measure C(ℝ≥0, Fin d → ℝ)) [IsProbabilityMeasure Q],
      Q.map (fun γ : C(ℝ≥0, Fin d → ℝ) ↦ γ 0) = Pbar.map (Ybar 0) →
      IsMartingaleProblemSolution (multivariateDiffusionGenerator b_bar A_bar)
        (CompactSupportC2Domain (Fin d → ℝ)) (pathFiltration (Fin d → ℝ))
        (fun t (γ : C(ℝ≥0, Fin d → ℝ)) ↦ γ t) Q →
      Q = Pbar.map (continuousPathOf Ybar)) :
    TendstoInDistribution (fun a ↦ continuousPathOf (Y a)) atTop
      (continuousPathOf Ybar) P Pbar := by
  let clamp : ℝ → ℝ := fun u ↦ max 0 (min τ u)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem (u : ℝ) : clamp u ∈ Icc 0 τ :=
    ⟨le_max_left _ _, max_le hτ.le (min_le_left _ _)⟩
  have hclamp_eq {u : ℝ} (hu : u ∈ Icc 0 τ) : clamp u = u := by
    simp only [clamp, min_eq_right hu.2, max_eq_right hu.1]
  let bc : ℝ → (Fin d → ℝ) → Fin d → ℝ := fun u y ↦ b (clamp u) y
  let Ac : ℝ → (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ := fun u y ↦ A (clamp u) y
  have hbc_cont (i : Fin d) : Continuous (fun p : ℝ × (Fin d → ℝ) ↦ bc p.1 p.2 i) :=
    (hb_cont i).comp_continuous (hclamp_cont.prodMap continuous_id) fun p ↦
      ⟨hclamp_mem p.1, Set.mem_univ _⟩
  have hAc_cont (i j : Fin d) : Continuous (fun p : ℝ × (Fin d → ℝ) ↦ Ac p.1 p.2 i j) :=
    (hA_cont i j).comp_continuous (hclamp_cont.prodMap continuous_id) fun p ↦
      ⟨hclamp_mem p.1, Set.mem_univ _⟩
  have hbc_bdd (u : ℝ) (y : Fin d → ℝ) (i : Fin d) : |bc u y i| ≤ Cb :=
    hb_bdd _ (hclamp_mem u) y i
  have hAc_bdd (u : ℝ) (y : Fin d → ℝ) (i j : Fin d) : |Ac u y i j| ≤ CA :=
    hA_bdd _ (hclamp_mem u) y i j
  have hb_bar_c (y : Fin d → ℝ) (i : Fin d) : b_bar y i = τ⁻¹ * ∫ u in (0 : ℝ)..τ, bc u y i := by
    rw [hb_bar]; congr 1; refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le hτ.le] at hu; simp [bc, hclamp_eq hu]
  have hA_bar_c (y : Fin d → ℝ) (i j : Fin d) :
      A_bar y i j = τ⁻¹ * ∫ u in (0 : ℝ)..τ, Ac u y i j := by
    rw [hA_bar]; congr 1; refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le hτ.le] at hu; simp [Ac, hclamp_eq hu]
  have hY_ae (a : ℝ) : AEMeasurable (continuousPathOf (Y a)) (P a) :=
    aemeasurable_continuousPathOf (fun t ↦ (hY_adp a t).mono ((ℱ a).le t) le_rfl) (hY_cont a)
  have hYbar_ae : AEMeasurable (continuousPathOf Ybar) Pbar :=
    aemeasurable_continuousPathOf (fun t ↦ (had_bar t).mono (ℱbar.le t) le_rfl) hcont_bar
  refine ⟨hY_ae, hYbar_ae, Filter.tendsto_iff_seq_tendsto.mpr fun seq hseq ↦ ?_⟩
  have hev_all : ∀ᶠ n : ℕ in atTop,
      Adapted (ℱ (seq n)) (θ (seq n)) ∧
      (∀ᵐ om ∂(P (seq n)), Continuous (fun t ↦ θ (seq n) t om)) ∧
      (∀ᵐ om ∂(P (seq n)), ∀ t : ℝ≥0, θ (seq n) t om ∈ Icc 0 τ) ∧
      ∀ k : ℕ, ∀ c ∈ CompactSupportC2Domain (Fin d → ℝ),
        Martingale (fun t om ↦
          Real.cos ((k : ℝ) * Real.pi * θ (seq n) t om / τ) * c (Y (seq n) t om) -
          Real.cos ((k : ℝ) * Real.pi * θ (seq n) 0 om / τ) * c (Y (seq n) 0 om) -
          ∫ r in (0 : ℝ)..(t : ℝ),
            (Real.cos ((k : ℝ) * Real.pi * θ (seq n) r.toNNReal om / τ) *
              (-(1 / 2 : ℝ) * (seq n) ^ 2 * ((k : ℝ) * Real.pi / τ) ^ 2 *
                  c (Y (seq n) r.toNNReal om) +
                multivariateDiffusionGenerator (b (θ (seq n) r.toNNReal om))
                  (A (θ (seq n) r.toNNReal om)) c (Y (seq n) r.toNNReal om))))
          (ℱ (seq n)) (P (seq n)) :=
    (hseq.eventually hθ_adp).and ((hseq.eventually hθ_cont).and
      ((hseq.eventually hθ_mem).and (hseq.eventually hmart_cos)))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev_all
  rw [← tendsto_add_atTop_iff_nat N₀]
  let an : ℕ → ℝ := fun n ↦ seq (n + N₀)
  have han_top : Tendsto an atTop atTop := hseq.comp (tendsto_add_atTop_nat N₀)
  have hn_ok (n : ℕ) := hN₀ (n + N₀) (Nat.le_add_left N₀ n)
  let Xn : ∀ n, ℝ≥0 → Ω (an n) → ℝ × (Fin d → ℝ) := fun n t om ↦ (θ (an n) t om, Y (an n) t om)
  have hXn_adp (n : ℕ) : Adapted (ℱ (an n)) (Xn n) := fun t ↦
    ((hn_ok n).1 t).prodMk (hY_adp (an n) t)
  have hXn_cont (n : ℕ) : ∀ᵐ om ∂(P (an n)), Continuous (fun t ↦ Xn n t om) :=
    ((hn_ok n).2.1.and (hY_cont (an n))).mono fun _ ⟨h1, h2⟩ ↦ h1.prodMk h2
  have hXn_ae (n : ℕ) : AEMeasurable (continuousPathOf (Xn n)) (P (an n)) :=
    aemeasurable_continuousPathOf (fun t ↦ (hXn_adp n t).mono ((ℱ (an n)).le t) le_rfl)
      (hXn_cont n)
  let μ : ℕ → Measure C(ℝ≥0, ℝ × (Fin d → ℝ)) := fun n ↦ (P (an n)).map (continuousPathOf (Xn n))
  have : ∀ n, IsProbabilityMeasure (μ n) := fun n ↦
    ⟨by rw [Measure.map_apply_of_aemeasurable (hXn_ae n) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  let θc : ℝ≥0 → C(ℝ≥0, ℝ × (Fin d → ℝ)) → ℝ := fun t γ ↦ (γ t).1
  let Yc : ℝ≥0 → C(ℝ≥0, ℝ × (Fin d → ℝ)) → (Fin d → ℝ) := fun t γ ↦ (γ t).2
  have hθc_adp : Adapted (pathFiltration (ℝ × (Fin d → ℝ))) θc := fun t ↦
    continuous_fst.measurable.comp (measurable_eval_pathFiltration t)
  have hYc_adp : Adapted (pathFiltration (ℝ × (Fin d → ℝ))) Yc := fun t ↦
    continuous_snd.measurable.comp (measurable_eval_pathFiltration t)
  have hθc_cont : ∀ γ : C(ℝ≥0, ℝ × (Fin d → ℝ)), Continuous (fun t ↦ θc t γ) := fun γ ↦
    continuous_fst.comp γ.continuous
  have hYc_cont : ∀ γ : C(ℝ≥0, ℝ × (Fin d → ℝ)), Continuous (fun t ↦ Yc t γ) := fun γ ↦
    continuous_snd.comp γ.continuous
  have hθc_mem (n : ℕ) : ∀ᵐ γ ∂(μ n), ∀ t : ℝ≥0, θc t γ ∈ Icc 0 τ := by
    have hclosed : IsClosed {γ : C(ℝ≥0, ℝ × (Fin d → ℝ)) | ∀ t : ℝ≥0, θc t γ ∈ Icc 0 τ} := by
      have heq : {γ : C(ℝ≥0, ℝ × (Fin d → ℝ)) | ∀ t : ℝ≥0, θc t γ ∈ Icc 0 τ} =
          ⋂ t : ℝ≥0, (fun γ ↦ θc t γ) ⁻¹' Icc 0 τ := by ext γ; simp
      rw [heq]
      exact isClosed_iInter fun t ↦ isClosed_Icc.preimage
        (continuous_fst.comp (continuous_eval_const t))
    rw [ae_iff]
    change ((P (an n)).map (continuousPathOf (Xn n))) {γ | ∀ t, θc t γ ∈ Icc 0 τ}ᶜ = 0
    rw [Measure.map_apply_of_aemeasurable (hXn_ae n) hclosed.measurableSet.compl]
    have hsub : (continuousPathOf (Xn n) ⁻¹' {γ | ∀ t, θc t γ ∈ Icc 0 τ}ᶜ) ⊆
        {om | Continuous (fun t ↦ Xn n t om) ∧ ∀ t, θ (an n) t om ∈ Icc 0 τ}ᶜ := by
      intro om hom ⟨hco, hme⟩
      exact hom fun t ↦ by
        simpa [θc, Xn, continuousPathOf_apply_of_continuous hco] using hme t
    exact measure_mono_null hsub (ae_iff.mp ((hXn_cont n).and (hn_ok n).2.2.1))
  have hmap_Yc (n : ℕ) : (μ n).map (continuousPathOf Yc) =
      (P (an n)).map (continuousPathOf (Y (an n))) := by
    have hYc_m : Measurable (continuousPathOf Yc) :=
      measurable_continuousPathOf (fun t ↦ (hYc_adp t).mono ((pathFiltration _).le t) le_rfl)
        hYc_cont
    rw [AEMeasurable.map_map_of_aemeasurable hYc_m.aemeasurable (hXn_ae n)]
    refine Measure.map_congr (((hXn_cont n).and (hY_cont (an n))).mono fun om ⟨h1, h2⟩ ↦ ?_)
    ext t
    simp [Yc, Xn, continuousPathOf_apply_of_continuous (hYc_cont _),
      continuousPathOf_apply_of_continuous h1, continuousPathOf_apply_of_continuous h2]
  have hmap_Yc0 (n : ℕ) : (μ n).map (Yc 0) = (P (an n)).map (Y (an n) 0) := by
    have hYc0_m : Measurable (Yc 0) :=
      (continuous_snd.comp (continuous_eval_const (0 : ℝ≥0))).measurable
    dsimp only [μ]
    rw [AEMeasurable.map_map_of_aemeasurable hYc0_m.aemeasurable (hXn_ae n)]
    exact Measure.map_congr ((hXn_cont n).mono fun om hom ↦ by
      simp [Yc, Xn, continuousPathOf_apply_of_continuous hom])
  have hmart_c (n k : ℕ) (c : (Fin d → ℝ) → ℝ) (hc : c ∈ CompactSupportC2Domain (Fin d → ℝ)) :
      Martingale (fun t (γ : C(ℝ≥0, ℝ × (Fin d → ℝ))) ↦
        Real.cos ((k : ℝ) * Real.pi * θc t γ / τ) * c (Yc t γ) -
        Real.cos ((k : ℝ) * Real.pi * θc 0 γ / τ) * c (Yc 0 γ) -
        ∫ r in (0 : ℝ)..(t : ℝ),
          (Real.cos ((k : ℝ) * Real.pi * θc r.toNNReal γ / τ) *
            (-(1 / 2 : ℝ) * (an n) ^ 2 * ((k : ℝ) * Real.pi / τ) ^ 2 * c (Yc r.toNNReal γ) +
              multivariateDiffusionGenerator (bc (θc r.toNNReal γ)) (Ac (θc r.toNNReal γ))
                c (Yc r.toNNReal γ)))) (pathFiltration (ℝ × (Fin d → ℝ))) (μ n) := by
    have hc_cont : Continuous c := (mem_compactSupportC2Domain_iff.mp hc).1.continuous
    obtain ⟨Mc, hMc⟩ : ∃ Mc : ℝ, ∀ y, |c y| ≤ Mc := by
      obtain ⟨C, hC⟩ := (mem_compactSupportC2Domain_iff.mp hc).2.exists_bound_of_continuous hc_cont
      exact ⟨C, fun y ↦ (Real.norm_eq_abs _).symm.trans_le (hC y)⟩
    obtain ⟨hLc_cont, MLc, hMLc⟩ := contDiff_and_bounded_multivariateDiffusionGenerator
      hbc_cont hAc_cont hCb hCA hbc_bdd hAc_bdd hc
    let fc : ℝ × (Fin d → ℝ) → ℝ := fun p ↦
      Real.cos ((k : ℝ) * Real.pi * p.1 / τ) * c p.2
    let gc : ℝ × (Fin d → ℝ) → ℝ := fun p ↦
      Real.cos ((k : ℝ) * Real.pi * p.1 / τ) *
        (-(1 / 2 : ℝ) * (an n) ^ 2 * ((k : ℝ) * Real.pi / τ) ^ 2 * c p.2 +
          multivariateDiffusionGenerator (bc p.1) (Ac p.1) c p.2)
    have hfc_cont : Continuous fc :=
      (Real.continuous_cos.comp ((continuous_const.mul continuous_fst).div_const τ)).mul
        (hc_cont.comp continuous_snd)
    have hgc_cont : Continuous gc :=
      (Real.continuous_cos.comp ((continuous_const.mul continuous_fst).div_const τ)).mul
        ((continuous_const.mul (hc_cont.comp continuous_snd)).add hLc_cont)
    have hfc_bdd (p : ℝ × (Fin d → ℝ)) : |fc p| ≤ max 0 Mc := by
      rw [show fc p = Real.cos _ * c p.2 from rfl, abs_mul]
      calc |Real.cos _| * |c p.2| ≤ 1 * max 0 Mc :=
            mul_le_mul (Real.abs_cos_le_one _) ((hMc _).trans (le_max_right _ _))
              (abs_nonneg _) zero_le_one
        _ = max 0 Mc := one_mul _
    have hgc_bdd (p : ℝ × (Fin d → ℝ)) :
        |gc p| ≤ |(1 / 2 : ℝ) * (an n) ^ 2 * ((k : ℝ) * Real.pi / τ) ^ 2| * max 0 Mc +
          max 0 MLc := by
      rw [show gc p = Real.cos _ * _ from rfl, abs_mul]
      have h2 : |-(1 / 2 : ℝ) * (an n) ^ 2 * ((k : ℝ) * Real.pi / τ) ^ 2 * c p.2 +
          multivariateDiffusionGenerator (bc p.1) (Ac p.1) c p.2| ≤
          |(1 / 2 : ℝ) * (an n) ^ 2 * ((k : ℝ) * Real.pi / τ) ^ 2| * max 0 Mc + max 0 MLc := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ((hMLc p).trans (le_max_right _ _)))
        rw [show -(1 / 2 : ℝ) * (an n) ^ 2 * ((k : ℝ) * Real.pi / τ) ^ 2 * c p.2 =
          -((1 / 2 : ℝ) * (an n) ^ 2 * ((k : ℝ) * Real.pi / τ) ^ 2) * c p.2 by ring,
          abs_mul, abs_neg]
        exact mul_le_mul_of_nonneg_left ((hMc _).trans (le_max_right _ _)) (abs_nonneg _)
      calc |Real.cos _| * _ ≤ 1 * _ :=
            mul_le_mul (Real.abs_cos_le_one _) h2 (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
    refine canonical_martingale_of_ae_eq (hXn_adp n) (hXn_cont n) hfc_cont hgc_cont
      hfc_bdd hgc_bdd ((hn_ok n).2.2.2 k c hc) fun t ↦ ?_
    filter_upwards [(hn_ok n).2.2.1] with om hmem
    dsimp only [fc, gc, Xn]
    congr 1
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    have hcl := hclamp_eq (hmem r.toNNReal)
    simp only [bc, Ac, an, hcl]
  have hinit_seq : Tendsto (fun n ↦ ((P (an n)).map (Y (an n) 0)).toProbabilityMeasure)
      atTop (𝓝 (Pbar.map (Ybar 0)).toProbabilityMeasure) :=
    hinit.tendsto.comp han_top
  have hinit_tight : IsTightMeasureSet (Set.range fun n ↦ (μ n).map (Yc 0)) := by
    have hEq : (Set.range fun n ↦ (μ n).map (Yc 0)) =
        Set.range fun n ↦ (((P (an n)).map (Y (an n) 0)).toProbabilityMeasure :
          Measure (Fin d → ℝ)) := by
      ext ν; simp [hmap_Yc0]
    rw [hEq]
    exact TauCeti.isTightMeasureSet_range_of_tendsto hinit_seq
  have hmart0 (n : ℕ) (f : (Fin d → ℝ) → ℝ) (hf : f ∈ CompactSupportC2Domain (Fin d → ℝ)) :
      Martingale (fun t (γ : C(ℝ≥0, ℝ × (Fin d → ℝ))) ↦ f (Yc t γ) - f (Yc 0 γ) -
        ∫ r in (0 : ℝ)..(t : ℝ),
          multivariateDiffusionGenerator (bc (θc r.toNNReal γ)) (Ac (θc r.toNNReal γ))
            f (Yc r.toNNReal γ)) (pathFiltration (ℝ × (Fin d → ℝ))) (μ n) := by
    simpa [zero_pow (by norm_num : 2 ≠ 0)] using hmart_c n 0 f hf
  have htight_Yc := isTightMeasureSet_slow_paths_of_bounded_drift_cov hbc_cont hAc_cont hCb hCA
    hbc_bdd hAc_bdd (fun _ ↦ hθc_adp) (fun _ ↦ ae_of_all _ hθc_cont)
    (fun _ ↦ hYc_adp) (fun _ ↦ ae_of_all _ hYc_cont) hmart0 hinit_tight
  have htight : IsTightMeasureSet (Set.range fun n ↦
      (((P (an n)).map (continuousPathOf (Y (an n)))).toProbabilityMeasure :
        Measure C(ℝ≥0, Fin d → ℝ))) := by
    have hEq : (Set.range fun n ↦ (((P (an n)).map
        (continuousPathOf (Y (an n)))).toProbabilityMeasure : Measure C(ℝ≥0, Fin d → ℝ))) =
        Set.range fun n ↦ (μ n).map (continuousPathOf Yc) := by
      ext ν; simp [hmap_Yc]
    rw [hEq]; exact htight_Yc
  refine ProbabilityMeasure.tendsto_of_isTightMeasureSet_of_subseq_tendsto htight
    fun φ ν hφ hν ↦ ProbabilityMeasure.toMeasure_injective ?_
  have hν' : Tendsto (fun m ↦
      ((P (an (φ m))).map (continuousPathOf (Y (an (φ m))))).toProbabilityMeasure)
      atTop (𝓝 ν) := by
    have heq : (fun m ↦
        ((P (an (φ m))).map (continuousPathOf (Y (an (φ m))))).toProbabilityMeasure) =
        ((fun n ↦ ((fun n ↦ ((P n).map (continuousPathOf (Y n))).toProbabilityMeasure) ∘
          seq) (n + N₀)) ∘ φ) :=
      funext fun m ↦ ProbabilityMeasure.toMeasure_injective (by simp [an])
    rw [heq]; exact hν
  have hweak_φ : Tendsto (fun m ↦ ((μ (φ m)).map (continuousPathOf Yc)).toProbabilityMeasure)
      atTop (𝓝 (ν : Measure C(ℝ≥0, Fin d → ℝ)).toProbabilityMeasure) := by
    simpa [hmap_Yc] using hν'
  have hsol_ν := isMartingaleProblemSolution_averaged_of_weak_limit hτ hbc_cont hAc_cont hCb hCA
    hbc_bdd hAc_bdd hb_bar_c hA_bar_c (han_top.comp hφ.tendsto_atTop)
    (fun _ ↦ hθc_adp) (fun _ ↦ ae_of_all _ hθc_cont) (fun m ↦ hθc_mem (φ m))
    (fun _ ↦ hYc_adp) (fun _ ↦ ae_of_all _ hYc_cont) (fun m k c hc ↦ hmart_c (φ m) k c hc)
    hweak_φ
  have hinit_ν : (ν : Measure C(ℝ≥0, Fin d → ℝ)).map (fun γ ↦ γ 0) = Pbar.map (Ybar 0) := by
    have hev0 : Continuous (fun γ : C(ℝ≥0, Fin d → ℝ) ↦ γ 0) := continuous_eval_const 0
    have ht1 : Tendsto (fun m ↦ ((P (an (φ m))).map (Y (an (φ m)) 0)).toProbabilityMeasure)
        atTop (𝓝 (((ν : Measure C(ℝ≥0, Fin d → ℝ)).map (fun γ ↦ γ 0)).toProbabilityMeasure)) := by
      rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
      intro g
      have hcomp := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν')
        (g.compContinuous ⟨fun γ : C(ℝ≥0, Fin d → ℝ) ↦ γ 0, hev0⟩)
      have h1 (m : ℕ) : (∫ x, g x ∂((P (an (φ m))).map (Y (an (φ m)) 0))) =
          ∫ γ, g (γ 0) ∂((P (an (φ m))).map (continuousPathOf (Y (an (φ m))))) := by
        have hg0 : AEStronglyMeasurable (fun γ : C(ℝ≥0, Fin d → ℝ) ↦ g (γ 0))
            ((P (an (φ m))).map (continuousPathOf (Y (an (φ m))))) :=
          (g.continuous.comp hev0).aestronglyMeasurable
        rw [integral_map ((hY_adp (an (φ m)) 0).mono ((ℱ (an (φ m))).le 0) le_rfl).aemeasurable
            g.continuous.aestronglyMeasurable,
          integral_map (hY_ae (an (φ m))) hg0]
        exact integral_congr_ae ((hY_cont (an (φ m))).mono fun om hom ↦ by
          dsimp only; rw [continuousPathOf_apply_of_continuous hom 0])
      have h2 : (∫ x, g x ∂((ν : Measure C(ℝ≥0, Fin d → ℝ)).map (fun γ ↦ γ 0))) =
          ∫ γ, g (γ 0) ∂(ν : Measure C(ℝ≥0, Fin d → ℝ)) :=
        integral_map hev0.measurable.aemeasurable g.continuous.aestronglyMeasurable
      simpa only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk,
        Measure.coe_toProbabilityMeasure, h1, h2] using hcomp
    have ht2 : Tendsto (fun m ↦ ((P (an (φ m))).map (Y (an (φ m)) 0)).toProbabilityMeasure)
        atTop (𝓝 (Pbar.map (Ybar 0)).toProbabilityMeasure) :=
      hinit_seq.comp hφ.tendsto_atTop
    exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique ht1 ht2)
  exact huniq (ν : Measure C(ℝ≥0, Fin d → ℝ)) hinit_ν hsol_ν

end PaperLib.ProbabilityTheory
