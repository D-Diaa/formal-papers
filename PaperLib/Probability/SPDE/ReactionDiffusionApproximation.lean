/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.SPDE.ReactionDiffusionTruncation

import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.MetricSpace.Polish
import PaperLib.InformationTheory.KullbackLeibler.WeakLowerSemicontinuity
import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.MildConvolutionFactorization
import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.SingularMildBdg
import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.SingularMildKernel
import PaperLib.Probability.SPDE.MildMomentGronwall
import PaperLib.Probability.SPDE.RdMildTransport
import PaperLib.Probability.StochasticPartialDifferentialEquation.ConvolutionCompactness
import PaperLib.Probability.VariationalSPDE.CylindricalStop
import PaperLib.Probability.VariationalSPDE.CylindricalWiener

/-!
# Feedback Approximation, Weak Convergence, and Duhamel KL Limit Passage for Semilinear SPDEs

Defines finite-horizon semilinear feedback mild solutions in spectral Hilbert spaces and establishes
in-probability and weak convergence on `C(Set.Icc (0 : ℝ) T, H)` under $L^2((0, T); H)$
in-probability convergence of feedback drifts (including bounded norm-truncation approximations for
reaction–diffusion systems on `RDL2Space r`). Also proves weak-convergence Kullback–Leibler
lower semicontinuity and Duhamel pushforward invariance transferring `liminf` $L^2$ path-law
entropy bounds to the Duhamel-remainder path laws on `C(Set.Icc (0 : ℝ) T, RDStateSpace r)`.

## Main definitions

- `PaperLib.ProbabilityTheory.IsSemilinearFeedbackMildSolutionOn`

## Main results

- `PaperLib.ProbabilityTheory.isSemilinearFeedbackMildSolutionOn_def`
- `PaperLib.ProbabilityTheory.isSemilinearFeedbackMildSolutionOn_iff`
- `PaperLib.ProbabilityTheory.tendsto_inProb_semilinearFeedback`
- `PaperLib.ProbabilityTheory.tendsto_integral_bcf_pathLawOn_semilinearFeedback`
- `PaperLib.ProbabilityTheory.tendsto_inProb_truncated_rdFeedback`
- `PaperLib.ProbabilityTheory.tendsto_integral_bcf_pathLawOn_truncated_rdFeedback`
- `PaperLib.ProbabilityTheory.klDiv_duhamel_le_liminf_of_tendsto_integral_bcf`
- `PaperLib.ProbabilityTheory.klDiv_duhamel_le_of_truncated_klDiv`

## References

- S. Cerrai, "Stochastic reaction-diffusion systems with multiplicative noise and non-Lipschitz
  reaction term", *Probability Theory and Related Fields* 125(2), 271–304 (2003),
  DOI `10.1007/s00440-002-0230-6`.
- G. Da Prato and J. Zabczyk, *Stochastic Equations in Infinite Dimensions*, 2nd ed., Cambridge
  University Press, 2014, DOI `10.1017/CBO9781107295513`.
- P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley, 1999,
  ISBN `978-0-471-19745-4`, DOI `10.1002/9780470316962`.
-/

public section

noncomputable section

universe u v

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Semilinear Feedback Mild Solutions on `[0, T]` -/

section SemilinearFeedbackMildSolution

variable {Ω H H₀ : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]

/-- Semilinear feedback mild solution on `[0, T]` in a spectral Hilbert space `H` for
$\mathrm{d}Y_t = A Y_t\,\mathrm{d}t + (b(t, Y_t) + h_t)\,\mathrm{d}t +
\sigma(t, Y_t)\,\mathrm{d}W_t$. -/
def IsSemilinearFeedbackMildSolutionOn (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (β : ℕ → ℝ≥0 → Ω → ℝ) (b : HilbertBasis ℕ ℝ H) (ev : ℕ → ℝ) (hev : ∀ k, 0 ≤ ev k)
    (e₀ : ℕ → H₀) (bDrift : ℝ → H → H) (σ : ℝ → H → (H₀ →L[ℝ] H))
    (h : ℝ≥0 → Ω → H) (x₀ : H) (T : ℝ) (Y : ℝ≥0 → Ω → H) : Prop :=
  IsNormalCylindricalBrownian ℱ β P ∧ StronglyAdapted ℱ Y ∧
    (∀ ω, Continuous (fun t : ℝ≥0 ↦ Y t ω)) ∧
    ∃ I : ℝ≥0 → Ω → H,
      IsMildStochasticConv ℱ P β b ev e₀ 0 (fun s ω ↦ σ (s : ℝ) (Y s ω)) I ∧
      ∀ t : ℝ≥0, (t : ℝ) ≤ T → ∀ᵐ ω ∂P,
        Y t ω = b.spectralSemigroupOp ev hev (t : ℝ) x₀ +
          (∫ s in Ioo (0 : ℝ) (t : ℝ),
            b.spectralSemigroupOp ev hev ((t : ℝ) - s)
              (bDrift s (Y s.toNNReal ω) + h s.toNNReal ω)) + I t ω

/-- Unapplied unfolding equation for `IsSemilinearFeedbackMildSolutionOn`. -/
theorem isSemilinearFeedbackMildSolutionOn_def (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (β : ℕ → ℝ≥0 → Ω → ℝ) (b : HilbertBasis ℕ ℝ H) (ev : ℕ → ℝ) (hev : ∀ k, 0 ≤ ev k)
    (e₀ : ℕ → H₀) (bDrift : ℝ → H → H) (σ : ℝ → H → (H₀ →L[ℝ] H))
    (h : ℝ≥0 → Ω → H) (x₀ : H) (T : ℝ) (Y : ℝ≥0 → Ω → H) :
    IsSemilinearFeedbackMildSolutionOn ℱ P β b ev hev e₀ bDrift σ h x₀ T Y =
      (IsNormalCylindricalBrownian ℱ β P ∧ StronglyAdapted ℱ Y ∧
        (∀ ω, Continuous (fun t : ℝ≥0 ↦ Y t ω)) ∧
        ∃ I : ℝ≥0 → Ω → H,
          IsMildStochasticConv ℱ P β b ev e₀ 0 (fun s ω ↦ σ (s : ℝ) (Y s ω)) I ∧
          ∀ t : ℝ≥0, (t : ℝ) ≤ T → ∀ᵐ ω ∂P,
            Y t ω = b.spectralSemigroupOp ev hev (t : ℝ) x₀ +
              (∫ s in Ioo (0 : ℝ) (t : ℝ),
                b.spectralSemigroupOp ev hev ((t : ℝ) - s)
                  (bDrift s (Y s.toNNReal ω) + h s.toNNReal ω)) + I t ω) := by rfl

/-- Logical characterization of `IsSemilinearFeedbackMildSolutionOn`. -/
theorem isSemilinearFeedbackMildSolutionOn_iff {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {β : ℕ → ℝ≥0 → Ω → ℝ} {b : HilbertBasis ℕ ℝ H} {ev : ℕ → ℝ} {hev : ∀ k, 0 ≤ ev k}
    {e₀ : ℕ → H₀} {bDrift : ℝ → H → H} {σ : ℝ → H → (H₀ →L[ℝ] H)}
    {h : ℝ≥0 → Ω → H} {x₀ : H} {T : ℝ} {Y : ℝ≥0 → Ω → H} :
    IsSemilinearFeedbackMildSolutionOn ℱ P β b ev hev e₀ bDrift σ h x₀ T Y ↔
      IsNormalCylindricalBrownian ℱ β P ∧ StronglyAdapted ℱ Y ∧
        (∀ ω, Continuous (fun t : ℝ≥0 ↦ Y t ω)) ∧
        ∃ I : ℝ≥0 → Ω → H,
          IsMildStochasticConv ℱ P β b ev e₀ 0 (fun s ω ↦ σ (s : ℝ) (Y s ω)) I ∧
          ∀ t : ℝ≥0, (t : ℝ) ≤ T → ∀ᵐ ω ∂P,
            Y t ω = b.spectralSemigroupOp ev hev (t : ℝ) x₀ +
              (∫ s in Ioo (0 : ℝ) (t : ℝ),
                b.spectralSemigroupOp ev hev ((t : ℝ) - s)
                  (bDrift s (Y s.toNNReal ω) + h s.toNNReal ω)) + I t ω := by rfl

end SemilinearFeedbackMildSolution

/-! ### 2. Path Measurability and Stopped $L^p$ Analytic Estimates -/

section AnalyticHelpers

private lemma measurable_path_of_stronglyMeasurable {H Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
    (b : HilbertBasis ℕ ℝ H) {Y : ℝ≥0 → Ω → H}
    (hY_meas : ∀ t : ℝ≥0, StronglyMeasurable (Y t))
    (hY_cont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ Y t ω)) :
    Measurable (fun ω ↦ (⟨fun t ↦ Y t ω, hY_cont ω⟩ : C(ℝ≥0, H))) := by
  have : SecondCountableTopology H := secondCountableTopology_of_hilbertBasis b
  let _ : MeasurableSpace H := borel H; have _ : BorelSpace H := ⟨rfl⟩
  rw [ContinuousMap.measurable_iff_eval]; exact fun t ↦ (hY_meas t).measurable

private lemma measurable_path_of_stronglyAdapted_hilbert {H Ω : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} (b : HilbertBasis ℕ ℝ H) {Y : ℝ≥0 → Ω → H}
    (hY_ad : StronglyAdapted ℱ Y) (hY_cont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ Y t ω)) :
    Measurable (fun ω ↦ (⟨fun t ↦ Y t ω, hY_cont ω⟩ : C(ℝ≥0, H))) :=
  measurable_path_of_stronglyMeasurable b (fun t ↦ (hY_ad t).mono (ℱ.le t)) hY_cont

private lemma measurable_path_rdEmbedL2 {r : ℕ} (hr : 0 < r) {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ≥0 → Ω → RDStateSpace r} (hX_meas : ∀ t : ℝ≥0, StronglyMeasurable (X t))
    (hX_cont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ rdEmbedL2 r (X t ω))) :
    Measurable (fun ω ↦ (⟨fun t ↦ rdEmbedL2 r (X t ω), hX_cont ω⟩ : C(ℝ≥0, RDL2Space r))) :=
  measurable_path_of_stronglyMeasurable (rdSineBasis r hr)
    (fun t ↦ (rdEmbedL2 r).continuous.comp_stronglyMeasurable (hX_meas t)) hX_cont

private lemma isProbabilityMeasure_pathLawOn_of_measurable {H Ω : Type*}
    [NormedAddCommGroup H] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (T : ℝ) {Y : ℝ≥0 → Ω → H}
    (hY_cont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ Y t ω))
    (hm : Measurable (fun ω ↦ (⟨fun t ↦ Y t ω, hY_cont ω⟩ : C(ℝ≥0, H)))) :
    IsProbabilityMeasure (pathLawOn T P Y hY_cont) :=
  ⟨by rw [pathLawOn_def, pathLaw_def, Measure.map_apply (measurable_pathRestrict (S := H) T)
    MeasurableSet.univ, preimage_univ, Measure.map_apply hm MeasurableSet.univ, preimage_univ,
    measure_univ]⟩

private lemma cs_integral_Ioo_sq_le {a : ℝ} (ha : 0 ≤ a) {g : ℝ → ℝ}
    (hg_nn : ∀ s, 0 ≤ g s) (hg_m : AEStronglyMeasurable g (volume.restrict (Ioo 0 a)))
    (hg_sq : IntegrableOn (fun s ↦ g s ^ 2) (Ioo 0 a) volume) :
    (∫ s in Ioo 0 a, g s) ^ 2 ≤ a * ∫ s in Ioo 0 a, g s ^ 2 := by
  have hmem2 : MemLp g (ENNReal.ofReal 2) (volume.restrict (Ioo 0 a)) := by
    rw [← integrable_norm_rpow_iff hg_m (by simp) (by simp), ENNReal.toReal_ofReal (by norm_num)]
    exact hg_sq.congr_fun (fun s _ ↦ by
      rw [Real.norm_of_nonneg (hg_nn s), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]) measurableSet_Ioo
  have hmul := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall fun _ ↦ zero_le_one) (Eventually.of_forall hg_nn) (memLp_const 1) hmem2
  rw [show ∫ _ in Ioo 0 a, (1 : ℝ) ^ (2 : ℝ) = a by simp [ha],
    show ∫ s in Ioo 0 a, g s ^ (2 : ℝ) = ∫ s in Ioo 0 a, g s ^ 2 from
      setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]] at hmul
  have hpow := pow_le_pow_left₀ (setIntegral_nonneg measurableSet_Ioo fun s _ ↦ hg_nn s)
    (by simpa only [one_mul] using hmul) 2
  have hsq : ∀ {x : ℝ}, 0 ≤ x → (x ^ (1 / 2 : ℝ)) ^ 2 = x := fun hx ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
  rwa [mul_pow, hsq ha,
    hsq (setIntegral_nonneg measurableSet_Ioo fun s _ ↦ sq_nonneg (g s))] at hpow

private lemma integrableOn_norm_of_sq {H : Type*} [NormedAddCommGroup H] {T : ℝ} {f : ℝ → H}
    (hf_m : AEStronglyMeasurable f (volume.restrict (Ioo 0 T)))
    (hf_sq : IntegrableOn (fun s ↦ ‖f s‖ ^ 2) (Ioo 0 T) volume) :
    IntegrableOn (fun s ↦ ‖f s‖) (Ioo 0 T) volume :=
  ((integrableOn_const (C := (1 : ℝ)) (by simp)).add hf_sq).mono' hf_m.norm
    (Eventually.of_forall fun s ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _), Pi.add_apply]; nlinarith [sq_nonneg (‖f s‖ - 1)])

private lemma rpow_add_three_le {p a b c : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a + b + c) ^ p ≤ 3 ^ p * (a ^ p + b ^ p + c ^ p) := by
  let m := max a (max b c); have hm : 0 ≤ m := le_trans ha (le_max_left _ _)
  have hsum : a + b + c ≤ 3 * m := by
    have := le_max_left a (max b c); have := (le_max_left b c).trans (le_max_right a (max b c))
    have := (le_max_right b c).trans (le_max_right a (max b c)); linarith
  have hmax : m ^ p ≤ a ^ p + b ^ p + c ^ p := by
    have := Real.rpow_nonneg ha p; have := Real.rpow_nonneg hb p; have := Real.rpow_nonneg hc p
    dsimp [m]; rcases max_cases a (max b c) with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [h1]; linarith
    · rw [h1]; rcases max_cases b c with ⟨h2, _⟩ | ⟨h2, _⟩ <;> [rw [h2]; rw [h2]] <;> linarith
  exact ((Real.rpow_le_rpow (by linarith) hsum (by linarith)).trans_eq
    (Real.mul_rpow (by norm_num) hm)).trans (mul_le_mul_of_nonneg_left hmax (by positivity))

private lemma integrableOn_diff_sq {H Ω : Type*} [NormedAddCommGroup H] {T : ℝ}
    {h₁ h₂ : ℝ≥0 → Ω → H} {ω : Ω}
    (hh₁_int : IntegrableOn (fun s : ℝ ↦ ‖h₁ s.toNNReal ω‖ ^ 2) (Ioo 0 T) volume)
    (hh₂_int : IntegrableOn (fun s : ℝ ↦ ‖h₂ s.toNNReal ω‖ ^ 2) (Ioo 0 T) volume)
    (hh₁_m : AEStronglyMeasurable (fun s : ℝ ↦ h₁ s.toNNReal ω) (volume.restrict (Ioo 0 T)))
    (hh₂_m : AEStronglyMeasurable (fun s : ℝ ↦ h₂ s.toNNReal ω) (volume.restrict (Ioo 0 T))) :
    IntegrableOn (fun s : ℝ ↦ ‖h₁ s.toNNReal ω - h₂ s.toNNReal ω‖ ^ 2) (Ioo 0 T) volume :=
  ((hh₁_int.add hh₂_int).const_mul 2).mono' ((hh₁_m.sub hh₂_m).norm.pow 2)
    (Eventually.of_forall fun s ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
      have hsq := pow_le_pow_left₀ (norm_nonneg _)
        (norm_sub_le (h₁ s.toNNReal ω) (h₂ s.toNNReal ω)) 2
      nlinarith [sq_nonneg (‖h₁ s.toNNReal ω‖ - ‖h₂ s.toNNReal ω‖)])

private lemma stronglyMeasurable_diffEnergy_at {H Ω : Type*} [NormedAddCommGroup H]
    [mU : MeasurableSpace Ω] {u : ℝ≥0} {h₁ h₂ : ℝ≥0 → Ω → H}
    (hh₁_u : StronglyMeasurable (fun p : Iic u × Ω ↦ h₁ p.1.1 p.2))
    (hh₂_u : StronglyMeasurable (fun p : Iic u × Ω ↦ h₂ p.1.1 p.2)) :
    StronglyMeasurable (fun ω ↦ ∫ s in Ioo (0 : ℝ) (u : ℝ),
      ‖h₁ s.toNNReal ω - h₂ s.toNNReal ω‖ ^ 2) := by
  let g : Iic u × Ω → ℝ := fun p ↦ ‖h₁ p.1.1 p.2 - h₂ p.1.1 p.2‖ ^ 2
  let f : ℝ × Ω → ℝ := fun q ↦
    if q.1 ∈ Ioo (0 : ℝ) (u : ℝ) then g (⟨min q.1.toNNReal u, min_le_right _ _⟩, q.2) else 0
  have hf_sm : StronglyMeasurable f := StronglyMeasurable.ite (measurable_fst measurableSet_Ioo)
    (((hh₁_u.sub hh₂_u).norm.pow 2).comp_measurable
      (((continuous_real_toNNReal.measurable.comp measurable_fst).min
        measurable_const).subtype_mk.prodMk measurable_snd)) stronglyMeasurable_const
  rw [show (fun ω ↦ ∫ s in Ioo (0 : ℝ) (u : ℝ), ‖h₁ s.toNNReal ω - h₂ s.toNNReal ω‖ ^ 2) =
      fun ω ↦ ∫ s, f (s, ω) ∂(volume.restrict (Ioo (0 : ℝ) (u : ℝ))) from funext fun ω ↦
    (setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
      dsimp only [f, g]; rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hs hnot,
        min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hs.2.le)]).symm]
  exact hf_sm.integral_prod_left'

private lemma stronglyAdapted_diffEnergy {H Ω : Type*} [NormedAddCommGroup H]
    [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ} (hT : 0 < T)
    {h₁ h₂ : ℝ≥0 → Ω → H} (hh₁_prog : IsStronglyProgressiveOn ℱ T.toNNReal h₁)
    (hh₂_prog : IsStronglyProgressiveOn ℱ T.toNNReal h₂)
    {G : Set Ω} (hG_meas : MeasurableSet[ℱ 0] G) :
    let _ : DecidablePred (· ∈ G) := Classical.decPred _
    StronglyAdapted ℱ (fun t ω ↦
      if ω ∈ G then ∫ s in Ioo (0 : ℝ) (min (t : ℝ) T),
        ‖h₁ s.toNNReal ω - h₂ s.toNNReal ω‖ ^ 2 else 0) := by
  intro _ t; let u : ℝ≥0 := min t T.toNNReal
  have hu_coe : (u : ℝ) = min (t : ℝ) T := by rw [NNReal.coe_min, Real.coe_toNNReal T hT.le]
  exact StronglyMeasurable.ite (ℱ.mono bot_le G hG_meas)
    (by
      rw [← hu_coe]; exact (@stronglyMeasurable_diffEnergy_at H Ω _ (ℱ u) u h₁ h₂
        (hh₁_prog u (min_le_right _ _)) (hh₂_prog u (min_le_right _ _))).mono
        (ℱ.mono (min_le_left _ _)))
    stronglyMeasurable_const

private lemma continuous_diffEnergy {H Ω : Type*} [NormedAddCommGroup H] {T : ℝ} (hT : 0 < T)
    {h₁ h₂ : ℝ≥0 → Ω → H} {G : Set Ω} [DecidablePred (· ∈ G)]
    (hh₁_int : ∀ ω ∈ G, IntegrableOn (fun s : ℝ ↦ ‖h₁ s.toNNReal ω‖ ^ 2) (Ioo 0 T) volume)
    (hh₂_int : ∀ ω ∈ G, IntegrableOn (fun s : ℝ ↦ ‖h₂ s.toNNReal ω‖ ^ 2) (Ioo 0 T) volume)
    (hh₁_meas : ∀ ω, AEStronglyMeasurable (fun s : ℝ ↦ h₁ s.toNNReal ω)
      (volume.restrict (Ioo 0 T)))
    (hh₂_meas : ∀ ω, AEStronglyMeasurable (fun s : ℝ ↦ h₂ s.toNNReal ω)
      (volume.restrict (Ioo 0 T))) (ω : Ω) :
    Continuous (fun t : ℝ≥0 ↦
      if ω ∈ G then ∫ s in Ioo (0 : ℝ) (min (t : ℝ) T),
        ‖h₁ s.toNNReal ω - h₂ s.toNNReal ω‖ ^ 2 else 0) := by
  by_cases hω : ω ∈ G
  · simp only [hω, ↓reduceIte]
    have hcont_iv : ContinuousOn (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u,
        ‖h₁ s.toNNReal ω - h₂ s.toNNReal ω‖ ^ 2) (Icc 0 T) :=
      (intervalIntegral.continuousOn_primitive_interval'
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr
          (integrableOn_diff_sq (hh₁_int ω hω) (hh₂_int ω hω) (hh₁_meas ω) (hh₂_meas ω)))
        left_mem_uIcc).mono (by rw [Set.uIcc_of_le hT.le])
    rw [show (fun t : ℝ≥0 ↦ ∫ s in Ioo (0 : ℝ) (min (t : ℝ) T),
          ‖h₁ s.toNNReal ω - h₂ s.toNNReal ω‖ ^ 2) =
        fun t : ℝ≥0 ↦ ∫ s in (0 : ℝ)..(min (t : ℝ) T),
          ‖h₁ s.toNNReal ω - h₂ s.toNNReal ω‖ ^ 2 from funext fun t ↦ by
      rw [← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (le_min t.coe_nonneg hT.le)]]
    exact hcont_iv.comp_continuous (NNReal.continuous_coe.min continuous_const)
      fun t ↦ ⟨le_min t.coe_nonneg hT.le, min_le_right _ _⟩
  · simp only [hω, ↓reduceIte]; exact continuous_const

private lemma integrableOn_spectralSemigroup_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H]
    (b : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ} (hev : ∀ k, 0 ≤ ev k) {u : ℝ} {f : ℝ → H}
    (hf_m : AEStronglyMeasurable f (volume.restrict (Ioo 0 u)))
    (hf_int : IntegrableOn (fun s ↦ ‖f s‖) (Ioo 0 u) volume) :
    IntegrableOn (fun s ↦ b.spectralSemigroupOp ev hev (u - s) (f s)) (Ioo 0 u) volume :=
  hf_int.mono' ((continuous_spectralSemigroupOp_joint b ev hev).comp_aestronglyMeasurable
    (((continuous_const.sub continuous_id : Continuous (fun s : ℝ ↦ u - s)).aestronglyMeasurable
      ).prodMk hf_m)) (Eventually.of_forall fun s ↦
    ((b.spectralSemigroupOp ev hev (u - s)).le_opNorm (f s)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (b.norm_spectralSemigroupOp_le_one ev hev _)))

private lemma approx_stopped_diff_pointwise_bound {H : Type u} {Ω : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [mΩ : MeasurableSpace Ω]
    (b : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ} (hev : ∀ k, 0 ≤ ev k)
    {T M_b L_b δ p η : ℝ} (hT : 0 < T) (hMb : 0 ≤ M_b) (hδ : 0 < δ)
    (hp : 1 < p) (hη_lo : 1 / p < η)
    {bDrift : ℝ → H → H} (hb_meas : Measurable (Function.uncurry bDrift))
    (hb_grow : ∀ t > 0, ∀ x : H, ‖bDrift t x‖ ≤ M_b * (1 + ‖x‖))
    (hbL : IsGloballyLipschitzInState L_b bDrift)
    {Y₁ Y₂ I₁ I₂ I_σ Z_σ h₁ h₂ : ℝ≥0 → Ω → H} {σ_M : Ω → ℝ≥0} {M_n : ℝ → Ω → ℝ}
    (hY₁_cont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ Y₁ t ω))
    (hY₂_cont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ Y₂ t ω))
    (hh₁_meas : ∀ ω, AEStronglyMeasurable (fun s : ℝ ↦ h₁ s.toNNReal ω) (volume.restrict (Ioo 0 T)))
    (hh₂_meas : ∀ ω, AEStronglyMeasurable (fun s : ℝ ↦ h₂ s.toNNReal ω) (volume.restrict (Ioo 0 T)))
    (hM_n_eq : ∀ t ∈ Icc (0 : ℝ) T, ∀ ω,
      M_n t ω = sSup ((fun u : ℝ≥0 ↦ ‖Y₁ u ω - Y₂ u ω‖) '' Iic (min t.toNNReal (σ_M ω))))
    (hM_n_nn : ∀ t ω, 0 ≤ M_n t ω) (hM_n_prod_meas : Measurable (fun q : ℝ × Ω ↦ M_n q.1 q.2))
    (hZ_s_meas : ∀ ω, AEStronglyMeasurable (fun s : ℝ ↦ Z_σ s.toNNReal ω)
      (volume.restrict (Ioo 0 T))) {ω : Ω}
    (hh₁_int : IntegrableOn (fun s : ℝ ↦ ‖h₁ s.toNNReal ω‖ ^ 2) (Ioo 0 T) volume)
    (hh₂_int : IntegrableOn (fun s : ℝ ↦ ‖h₂ s.toNNReal ω‖ ^ 2) (Ioo 0 T) volume) {x₀ : H}
    (hmild₁ : ∀ t ∈ Icc (0 : ℝ) T, Y₁ t.toNNReal ω = b.spectralSemigroupOp ev hev t x₀ +
      (∫ s in Ioo (0 : ℝ) t, b.spectralSemigroupOp ev hev (t - s)
        (bDrift s (Y₁ s.toNNReal ω) + h₁ s.toNNReal ω)) + I₁ t.toNNReal ω)
    (hmild₂ : ∀ t ∈ Icc (0 : ℝ) T, Y₂ t.toNNReal ω = b.spectralSemigroupOp ev hev t x₀ +
      (∫ s in Ioo (0 : ℝ) t, b.spectralSemigroupOp ev hev (t - s)
        (bDrift s (Y₂ s.toNNReal ω) + h₂ s.toNNReal ω)) + I₂ t.toNNReal ω)
    (hA_le : ∀ u : ℝ≥0, u ≤ σ_M ω →
      ∫ s in Ioo (0 : ℝ) (u : ℝ), ‖h₁ s.toNNReal ω - h₂ s.toNNReal ω‖ ^ 2 ≤ δ ^ 2)
    (hI_eq : ∀ u : ℝ≥0, u ≤ σ_M ω → I₁ u ω - I₂ u ω = I_σ u ω)
    (hI_fac : ∀ t ∈ Icc (0 : ℝ) T, I_σ t.toNNReal ω = (Real.sin (η * Real.pi) /
      Real.pi) • factorizationOp b ev hev η 0 (fun s ↦ Z_σ s.toNNReal ω) t)
    (hZ_lp : IntegrableOn (fun s : ℝ ↦ ‖Z_σ s.toNNReal ω‖ ^ p) (Ioo 0 T) volume)
    (hM_bd : ∀ t ∈ Icc (0 : ℝ) T, M_n t ω ≤ 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    let C_drift : ℝ := T ^ (p * 1 - 1) / (((1 - 1) * (p / (p - 1)) + 1) ^ (p - 1))
    let C_fac : ℝ := |Real.sin (η * Real.pi) / Real.pi| ^ p *
      (T ^ (p * η - 1) / (((η - 1) * (p / (p - 1)) + 1) ^ (p - 1)))
    M_n t ω ^ p ≤ 3 ^ p * (Real.sqrt T * δ) ^ p +
      3 ^ p * C_drift * L_b ^ p * (∫ s in Ioo 0 t, M_n s ω ^ p) +
      3 ^ p * C_fac * (∫ s in Ioo 0 t, ‖Z_σ s.toNNReal ω‖ ^ p) := by
  intro C_drift C_fac
  have : TopologicalSpace.SeparableSpace H := separableSpace_of_hilbertBasis b
  have hp_pos : (0 : ℝ) < p := by linarith
  have hLb_nn : 0 ≤ L_b := (isGloballyLipschitzInState_iff.mp hbL).1
  have hT_coe : (T.toNNReal : ℝ) = T := Real.coe_toNNReal T hT.le
  have hpη : 0 < p * η - 1 := by
    have := (div_lt_iff₀ hp_pos).mp hη_lo; linarith [mul_comm η p]
  have hden_fac_pos : 0 < ((η - 1) * (p / (p - 1)) + 1) ^ (p - 1) :=
    Real.rpow_pos_of_pos (by
      have hp1 : 0 < p - 1 := sub_pos.mpr hp
      rw [show (η - 1) * (p / (p - 1)) + 1 = (p * η - 1) / (p - 1) by field_simp; ring]
      exact div_pos hpη hp1) _
  have hC_fac_nn : 0 ≤ C_fac := mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    (div_nonneg (Real.rpow_nonneg hT.le (p * η - 1)) hden_fac_pos.le)
  have hM_int_t : IntegrableOn (fun s ↦ M_n s ω ^ p) (Ioo 0 t) volume :=
    (integrableOn_const (C := (1 : ℝ)) (by simp)).mono'
      (((hM_n_prod_meas.comp (measurable_id.prodMk measurable_const)).pow_const p
        ).aestronglyMeasurable) ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hM_n_nn s ω) p)]
        exact (Real.rpow_le_rpow (hM_n_nn s ω) (hM_bd s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
          hp_pos.le).trans_eq (Real.one_rpow p))
  have hsg_int : ∀ (Y h : ℝ≥0 → Ω → H) (_ : ∀ ω, Continuous (fun t : ℝ≥0 ↦ Y t ω))
      (_ : AEStronglyMeasurable (fun s : ℝ ↦ h s.toNNReal ω) (volume.restrict (Ioo 0 T)))
      (_ : IntegrableOn (fun s : ℝ ↦ ‖h s.toNNReal ω‖ ^ 2) (Ioo 0 T) volume) {u : ℝ},
      u ∈ Icc (0 : ℝ) T → IntegrableOn (fun s : ℝ ↦ b.spectralSemigroupOp ev hev (u - s)
        (bDrift s (Y s.toNNReal ω) + h s.toNNReal ω)) (Ioo 0 u) volume :=
    fun Y h hYc hhm hh2 u hu ↦ by
    have hKb := ((isCompact_Iic_nnreal T.toNNReal).image (hYc ω).norm).bddAbove
    have hsum_m := (((hb_meas.comp (measurable_id.prodMk ((hYc ω).measurable.comp
      continuous_real_toNNReal.measurable))).aestronglyMeasurable.add hhm).mono_set
      (Ioo_subset_Ioo_right hu.2))
    exact integrableOn_spectralSemigroup_apply b hev hsum_m (((integrableOn_const
      (C := M_b * (1 + sSup ((fun v : ℝ≥0 ↦ ‖Y v ω‖) '' Iic T.toNNReal))) (by simp)).add
      ((integrableOn_norm_of_sq hhm hh2).mono_set (Ioo_subset_Ioo_right hu.2))).mono' hsum_m.norm
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact (norm_add_le _ _).trans (add_le_add_left ((hb_grow s hs.1 _).trans
          (mul_le_mul_of_nonneg_left (add_le_add_right (le_csSup hKb ⟨s.toNNReal,
            Real.toNNReal_le_iff_le_coe.mpr (hs.2.le.trans (hu.2.trans_eq hT_coe.symm)), rfl⟩)
            1) hMb)) _)))
  let Δb : ℝ → H := fun s ↦ bDrift s (Y₁ s.toNNReal ω) - bDrift s (Y₂ s.toNNReal ω)
  let Δh : ℝ → H := fun s ↦ h₁ s.toNNReal ω - h₂ s.toNNReal ω
  have hΔb_meas_all : AEStronglyMeasurable Δb (volume.restrict (Ioo 0 T)) :=
    ((hb_meas.comp (measurable_id.prodMk ((hY₁_cont ω).measurable.comp
      continuous_real_toNNReal.measurable))).sub (hb_meas.comp (measurable_id.prodMk
      ((hY₂_cont ω).measurable.comp continuous_real_toNNReal.measurable)))).aestronglyMeasurable
  let B : ℝ := 3 ^ p * (Real.sqrt T * δ) ^ p +
    3 ^ p * C_drift * L_b ^ p * (∫ s in Ioo 0 t, M_n s ω ^ p) +
    3 ^ p * C_fac * (∫ s in Ioo 0 t, ‖Z_σ s.toNNReal ω‖ ^ p)
  have hu_bound : ∀ u : ℝ≥0, u ≤ min t.toNNReal (σ_M ω) → ‖Y₁ u ω - Y₂ u ω‖ ^ p ≤ B := fun u hu ↦ by
    have hu_le_t : (u : ℝ) ≤ t := by
      simpa [Real.coe_toNNReal t ht.1] using NNReal.coe_le_coe.mpr (hu.trans (min_le_left _ _))
    have hu_mem : (u : ℝ) ∈ Icc 0 T := ⟨u.coe_nonneg, hu_le_t.trans ht.2⟩
    have hu_σ : u ≤ σ_M ω := hu.trans (min_le_right _ _)
    have hm₁ := hmild₁ (u : ℝ) hu_mem; have hm₂ := hmild₂ (u : ℝ) hu_mem
    rw [Real.toNNReal_coe] at hm₁ hm₂
    have hΔb_meas := hΔb_meas_all.mono_set (Ioo_subset_Ioo_right hu_mem.2)
    have hΔh_meas : AEStronglyMeasurable Δh (volume.restrict (Ioo 0 (u : ℝ))) :=
      ((hh₁_meas ω).sub (hh₂_meas ω)).mono_set (Ioo_subset_Ioo_right hu_mem.2)
    have hΔh_sq : IntegrableOn (fun s ↦ ‖Δh s‖ ^ 2) (Ioo 0 (u : ℝ)) volume :=
      (integrableOn_diff_sq hh₁_int hh₂_int (hh₁_meas ω) (hh₂_meas ω)).mono_set
        (Ioo_subset_Ioo_right hu_mem.2)
    have hΔh_1 := integrableOn_norm_of_sq hΔh_meas hΔh_sq
    have hΔh_int := integrableOn_spectralSemigroup_apply b hev hΔh_meas hΔh_1
    have hΔb_int : IntegrableOn (fun s ↦ b.spectralSemigroupOp ev hev ((u : ℝ) - s) (Δb s))
        (Ioo 0 (u : ℝ)) volume := by
      have hKb := ((isCompact_Iic_nnreal T.toNNReal).image
        ((hY₁_cont ω).sub (hY₂_cont ω)).norm).bddAbove
      exact integrableOn_spectralSemigroup_apply b hev hΔb_meas ((integrableOn_const
        (C := L_b * sSup ((fun v : ℝ≥0 ↦ ‖Y₁ v ω - Y₂ v ω‖) '' Iic T.toNNReal)) (by simp)).mono'
        hΔb_meas.norm ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact ((isGloballyLipschitzInState_iff.mp hbL).2 s hs.1 _ _).trans
            (mul_le_mul_of_nonneg_left (le_csSup hKb ⟨s.toNNReal, Real.toNNReal_le_iff_le_coe.mpr
              (hs.2.le.trans (hu_mem.2.trans_eq hT_coe.symm)), rfl⟩) hLb_nn)))
    have hdiff_eq : Y₁ u ω - Y₂ u ω = factorizationOp b ev hev 1 0 Δb (u : ℝ) +
        (∫ s in Ioo 0 (u : ℝ), b.spectralSemigroupOp ev hev ((u : ℝ) - s) (Δh s)) +
        (Real.sin (η * Real.pi) / Real.pi) •
          factorizationOp b ev hev η 0 (fun s ↦ Z_σ s.toNNReal ω) (u : ℝ) := by
      have hsub : (∫ s in Ioo 0 (u : ℝ), b.spectralSemigroupOp ev hev ((u : ℝ) - s)
            (bDrift s (Y₁ s.toNNReal ω) + h₁ s.toNNReal ω)) -
          (∫ s in Ioo 0 (u : ℝ), b.spectralSemigroupOp ev hev ((u : ℝ) - s)
            (bDrift s (Y₂ s.toNNReal ω) + h₂ s.toNNReal ω)) =
          factorizationOp b ev hev 1 0 Δb (u : ℝ) +
            ∫ s in Ioo 0 (u : ℝ), b.spectralSemigroupOp ev hev ((u : ℝ) - s) (Δh s) := by
        rw [← integral_sub (hsg_int Y₁ h₁ hY₁_cont (hh₁_meas ω) hh₁_int hu_mem)
          (hsg_int Y₂ h₂ hY₂_cont (hh₂_meas ω) hh₂_int hu_mem), factorizationOp_apply,
          ← integral_add (hΔb_int.congr_fun (fun s _ ↦ by simp) measurableSet_Ioo) hΔh_int]
        refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
        simp only [sub_self, Real.rpow_zero, one_smul, neg_zero, zero_mul, Real.exp_zero, ← map_sub]
        rw [← map_add]; congr 1; dsimp [Δb, Δh]; abel
      have hI_eq' := hI_fac (u : ℝ) hu_mem; rw [Real.toNNReal_coe] at hI_eq'; rw [hm₁, hm₂]
      calc _ = ((∫ s in Ioo 0 (u : ℝ), b.spectralSemigroupOp ev hev ((u : ℝ) - s)
              (bDrift s (Y₁ s.toNNReal ω) + h₁ s.toNNReal ω)) -
            (∫ s in Ioo 0 (u : ℝ), b.spectralSemigroupOp ev hev ((u : ℝ) - s)
              (bDrift s (Y₂ s.toNNReal ω) + h₂ s.toNNReal ω))) + (I₁ u ω - I₂ u ω) := by abel
        _ = _ := by rw [hsub, hI_eq u hu_σ, hI_eq', add_assoc]
    have hΔb_pt : ∀ s ∈ Ioo (0 : ℝ) (u : ℝ), ‖Δb s‖ ^ p ≤ L_b ^ p * M_n s ω ^ p := fun s hs ↦ by
      have hnd : ‖Y₁ s.toNNReal ω - Y₂ s.toNNReal ω‖ ≤ M_n s ω := by
        rw [hM_n_eq s ⟨hs.1.le, hs.2.le.trans (hu_le_t.trans ht.2)⟩ ω]
        exact le_csSup ((isCompact_Iic_nnreal _).image ((hY₁_cont ω).sub (hY₂_cont ω)).norm
          ).bddAbove ⟨s.toNNReal, mem_Iic.mpr (le_min le_rfl ((Real.toNNReal_le_iff_le_coe.mpr
            hs.2.le).trans hu_σ)), rfl⟩
      exact (Real.rpow_le_rpow (norm_nonneg _) (((isGloballyLipschitzInState_iff.mp hbL).2 s hs.1
        _ _).trans (mul_le_mul_of_nonneg_left hnd hLb_nn)) hp_pos.le).trans_eq
        (Real.mul_rpow hLb_nn (hM_n_nn s ω))
    have hΔb_lp : IntegrableOn (fun s ↦ ‖Δb s‖ ^ p) (Ioo 0 (u : ℝ)) volume :=
      ((hM_int_t.mono_set (Ioo_subset_Ioo_right hu_le_t)).const_mul (L_b ^ p)).mono'
        (rpow_aestronglyMeasurable hΔb_meas.norm p) ((ae_restrict_mem measurableSet_Ioo).mono
          fun s hs ↦ by
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]; exact hΔb_pt s hs)
    have hterm1 : ‖factorizationOp b ev hev 1 0 Δb (u : ℝ)‖ ^ p ≤
        C_drift * L_b ^ p * ∫ s in Ioo 0 t, M_n s ω ^ p :=
      ((norm_factorizationOp_rpow_le b hev (α := 1) (lam := 0) (p := p) (T := (u : ℝ))
        (t := (u : ℝ)) hp ((div_lt_one hp_pos).mpr hp) le_rfl u.coe_nonneg le_rfl hΔb_meas
        hΔb_lp).trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (Real.rpow_le_rpow
          u.coe_nonneg (hu_le_t.trans ht.2) (by linarith)) (by positivity))
          (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _))
      ).trans (((mul_le_mul_of_nonneg_left (((setIntegral_mono_on hΔb_lp
        ((hM_int_t.mono_set (Ioo_subset_Ioo_right hu_le_t)).const_mul _) measurableSet_Ioo
        hΔb_pt).trans_eq (integral_const_mul _ _)).trans (mul_le_mul_of_nonneg_left
          (setIntegral_mono_set hM_int_t (Eventually.of_forall fun s ↦
            Real.rpow_nonneg (hM_n_nn s ω) p) (ae_subset.mpr (by
              rw [Set.sdiff_eq_empty.mpr (Ioo_subset_Ioo_right hu_le_t)]; simp)))
          (Real.rpow_nonneg hLb_nn p))) (show 0 ≤ C_drift by dsimp [C_drift]; positivity)
      ).trans_eq (by ring)))
    have hterm2 : ‖∫ s in Ioo 0 (u : ℝ), b.spectralSemigroupOp ev hev ((u : ℝ) - s) (Δh s)‖ ^ p ≤
        (Real.sqrt T * δ) ^ p :=
      Real.rpow_le_rpow (norm_nonneg _) ((norm_integral_le_integral_norm _).trans
        ((setIntegral_mono_on hΔh_int.norm hΔh_1 measurableSet_Ioo fun s _ ↦
          ((b.spectralSemigroupOp ev hev ((u : ℝ) - s)).le_opNorm (Δh s)).trans
            (mul_le_of_le_one_left (norm_nonneg _) (b.norm_spectralSemigroupOp_le_one ev hev _))
          ).trans (le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg T) hδ.le)
            ((cs_integral_Ioo_sq_le u.coe_nonneg (fun s ↦ norm_nonneg (Δh s))
              hΔh_meas.norm hΔh_sq).trans ((mul_le_mul hu_mem.2 (hA_le u hu_σ)
                (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _) hT.le).trans_eq
                (by rw [mul_pow, Real.sq_sqrt hT.le])))))) hp_pos.le
    have hterm3 : ‖(Real.sin (η * Real.pi) / Real.pi) •
        factorizationOp b ev hev η 0 (fun s ↦ Z_σ s.toNNReal ω) (u : ℝ)‖ ^ p ≤
        C_fac * ∫ s in Ioo 0 t, ‖Z_σ s.toNNReal ω‖ ^ p := by
      rw [norm_smul, Real.norm_eq_abs, Real.mul_rpow (abs_nonneg _) (norm_nonneg _)]
      exact (mul_le_mul_of_nonneg_left ((norm_factorizationOp_rpow_le b hev (α := η) (lam := 0)
        (p := p) (T := t) (t := (u : ℝ)) hp hη_lo le_rfl u.coe_nonneg hu_le_t
        ((hZ_s_meas ω).mono_set (Ioo_subset_Ioo_right ht.2))
        (hZ_lp.mono_set (Ioo_subset_Ioo_right ht.2))).trans (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (Real.rpow_le_rpow ht.1 ht.2 hpη.le) hden_fac_pos.le)
          (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)))
        (Real.rpow_nonneg (abs_nonneg _) p)).trans_eq (by dsimp [C_fac]; ring)
    have h0 : ‖Y₁ u ω - Y₂ u ω‖ ≤ ‖factorizationOp b ev hev 1 0 Δb (u : ℝ)‖ +
        ‖∫ s in Ioo 0 (u : ℝ), b.spectralSemigroupOp ev hev ((u : ℝ) - s) (Δh s)‖ +
        ‖(Real.sin (η * Real.pi) / Real.pi) •
          factorizationOp b ev hev η 0 (fun s ↦ Z_σ s.toNNReal ω) (u : ℝ)‖ := by
      rw [hdiff_eq]; exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    exact ((Real.rpow_le_rpow (norm_nonneg _) h0 hp_pos.le).trans (rpow_add_three_le hp.le
      (norm_nonneg _) (norm_nonneg _) (norm_nonneg _))).trans (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add hterm1 hterm2) hterm3) (Real.rpow_nonneg (by norm_num) p)) |>.trans_eq
      (by ring)
  have hB_nn : 0 ≤ B := add_nonneg (add_nonneg (by positivity) (mul_nonneg (by
    dsimp [C_drift]; positivity) (setIntegral_nonneg measurableSet_Ioo fun s _ ↦
      Real.rpow_nonneg (hM_n_nn s ω) p))) (mul_nonneg (mul_nonneg (by positivity) hC_fac_nn)
        (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p))
  exact (Real.rpow_le_rpow (hM_n_nn t ω) (show M_n t ω ≤ B ^ (1 / p) by
    rw [hM_n_eq t ht ω]; refine csSup_le ⟨‖Y₁ 0 ω - Y₂ 0 ω‖, 0, mem_Iic.mpr bot_le, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    exact (show ‖Y₁ u ω - Y₂ u ω‖ = (‖Y₁ u ω - Y₂ u ω‖ ^ p) ^ (1 / p) by
      rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]).trans_le
      (Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) (hu_bound u hu) (by positivity)))
    hp_pos.le).trans_eq (by
      rw [← Real.rpow_mul hB_nn, one_div_mul_cancel hp_pos.ne', Real.rpow_one])

private lemma approx_stopped_diff_bdg_integral_bound {H H₀ : Type u} {Ω : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {b : HilbertBasis ℕ ℝ H} {ev : ℕ → ℝ} {c η₀ M₀ : ℝ} {ι : H₀ →L[ℝ] H} {e₀ : ℕ → H₀}
    (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀)
    {L_σ T C_bdg p η r_exp γ C_hs : ℝ} (hL : 0 ≤ L_σ) (hT : 0 < T) (hC_bdg : 0 < C_bdg)
    (hp : 2 < p) (hγ_pos : 0 < γ) (hγ_eq : γ = 1 - 2 * η - r_exp) (hC_hs : 0 < C_hs)
    (hexp_bound : ∀ {u : ℝ}, 0 < u →
      Summable (fun k ↦ Real.exp (-2 * (ev k + 0) * u)) ∧
      M₀ ^ 2 * (∑' k, Real.exp (-2 * (ev k + 0) * u)) ≤ C_hs * u ^ (-r_exp))
    {Φ_τ : ℝ≥0 → Ω → (H₀ →L[ℝ] H)} {Z_τ : ℝ≥0 → Ω → H} {M_n : ℝ → Ω → ℝ}
    (hΦ_symm : ∀ (s : ℝ≥0) ω, 0 < (s : ℝ) → (s : ℝ) ≤ T → IsSymmetricOnBasis b e₀ (Φ_τ s ω))
    (hZ_prod_int : Integrable (fun q : ℝ × Ω ↦ ‖Z_τ q.1.toNNReal q.2‖ ^ p)
      ((volume.restrict (Ioo 0 T)).prod P))
    (hZ_bdg : ∀ s ∈ Icc (0 : ℝ) T,
      Integrable (fun ω ↦ (∫ r' in Ioo 0 s, (s - r') ^ (-2 * η) *
        ∑' j, ‖Real.exp (-0 * (s - r')) • b.spectralSemigroupOp ev
          (isSpectralEmbedding_iff.mp hemb).1.nonneg_at (s - r')
          (Φ_τ r'.toNNReal ω (e₀ j))‖ ^ 2) ^ (p / 2)) P ∧
      ∫ ω, ‖Z_τ s.toNNReal ω‖ ^ p ∂P ≤ C_bdg *
        ∫ ω, (∫ r' in Ioo 0 s, (s - r') ^ (-2 * η) *
          ∑' j, ‖Real.exp (-0 * (s - r')) • b.spectralSemigroupOp ev
            (isSpectralEmbedding_iff.mp hemb).1.nonneg_at (s - r')
            (Φ_τ r'.toNNReal ω (e₀ j))‖ ^ 2) ^ (p / 2) ∂P)
    (hΦ_lip : ∀ᵐ ω ∂P, ∀ r' ∈ Ioo (0 : ℝ) T, ‖Φ_τ r'.toNNReal ω‖ ≤ L_σ * M_n r' ω)
    (hM_n_nn : ∀ t ω, 0 ≤ M_n t ω) (hM_n_prod_meas : Measurable (fun q : ℝ × Ω ↦ M_n q.1 q.2))
    (hM_bd : ∀ᵐ ω ∂P, ∀ t ∈ Icc (0 : ℝ) T, M_n t ω ≤ 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ∫ ω, (∫ s in Ioo 0 t, ‖Z_τ s.toNNReal ω‖ ^ p) ∂P ≤
      C_bdg * (C_hs * (T ^ γ / γ)) ^ (p / 2) * L_σ ^ p *
        ∫ r' in Ioo 0 t, (∫ ω, M_n r' ω ^ p ∂P) := by
  have hp_pos : (0 : ℝ) < p := by linarith
  let hev := (isSpectralEmbedding_iff.mp hemb).1.nonneg_at
  have hZ_sub : Integrable (fun q : ℝ × Ω ↦ ‖Z_τ q.1.toNNReal q.2‖ ^ p)
      ((volume.restrict (Ioo 0 t)).prod P) := hZ_prod_int.mono_measure
    (Measure.prod_mono (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl) le_rfl)
  rw [← integral_prod_symm _ hZ_sub, integral_prod _ hZ_sub]
  have hM_prod : Integrable (fun q : ℝ × Ω ↦ M_n q.1 q.2 ^ p)
      ((volume.restrict (Ioo 0 t)).prod P) :=
    (integrable_const (1 : ℝ)).mono' (hM_n_prod_meas.pow_const p).aestronglyMeasurable
      ((ae_prod_fst_mem_Ioo.and (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
        hM_bd)).mono fun q ⟨hq1, hq2⟩ ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hM_n_nn q.1 q.2) p)]
        exact (Real.rpow_le_rpow (hM_n_nn q.1 q.2)
          (hq2 q.1 ⟨hq1.1.le, hq1.2.le.trans ht.2⟩) hp_pos.le).trans_eq (Real.one_rpow p))
  let H_n : ℝ × Ω → ℝ := fun q ↦
    (∫ s in Ioo 0 q.1, (q.1 - s) ^ (γ - 1) * (L_σ * M_n s q.2) ^ 2) ^ (p / 2)
  have hkern_slice : ∀ {r' : ℝ} {ω : Ω}, r' ∈ Icc 0 T → (∀ s ∈ Icc 0 T, M_n s ω ≤ 1) →
      IntegrableOn (fun s ↦ (r' - s) ^ (γ - 1) * (L_σ * M_n s ω) ^ 2) (Ioo 0 r') volume ∧
      ∫ s in Ioo 0 r', (r' - s) ^ (γ - 1) * (L_σ * M_n s ω) ^ 2 ≤ (T ^ γ / γ) * L_σ ^ 2 :=
    fun {r' ω} hr' hω ↦ by
      have hdom := (show IntegrableOn (fun s : ℝ ↦ (r' - s) ^ (γ - 1)) (Ioo 0 r') volume by
        simpa only [show -(1 - γ) = γ - 1 by ring] using
          (integrableOn_rpow_sub_Ioo (α := 1 - γ) (by linarith) hr'.1).1).mul_const (L_σ ^ 2)
      have hpt : ∀ s ∈ Ioo 0 r', (r' - s) ^ (γ - 1) * (L_σ * M_n s ω) ^ 2 ≤
          (r' - s) ^ (γ - 1) * L_σ ^ 2 := fun s hs ↦ mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg hL (hM_n_nn s ω)) (by
          simpa using mul_le_mul_of_nonneg_left (hω s ⟨hs.1.le, hs.2.le.trans hr'.2⟩) hL) 2)
        (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
      have hint : IntegrableOn (fun s ↦ (r' - s) ^ (γ - 1) * (L_σ * M_n s ω) ^ 2)
          (Ioo 0 r') volume := hdom.mono'
        (((measurable_const.sub measurable_id).pow_const (γ - 1)).mul
          ((measurable_const.mul (hM_n_prod_meas.comp (measurable_id.prodMk measurable_const))
            ).pow_const 2)).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
            (sq_nonneg _))]; exact hpt s hs)
      refine ⟨hint, (setIntegral_mono_on hint hdom measurableSet_Ioo hpt).trans ?_⟩
      have hval : ∫ s in Ioo 0 r', (r' - s) ^ (γ - 1) = r' ^ γ / γ := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr'.1]
        have hsub := intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ (γ - 1)) r'
          (a := 0) (b := r')
        rw [sub_self, sub_zero] at hsub
        rw [hsub, integral_rpow (Or.inl (by linarith : (-1 : ℝ) < γ - 1))]
        simp [sub_add_cancel, Real.zero_rpow hγ_pos.ne']
      rw [integral_mul_const, hval]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (Real.rpow_le_rpow hr'.1 hr'.2 hγ_pos.le) hγ_pos.le) (sq_nonneg _)
  have hH_n_sm : AEStronglyMeasurable H_n ((volume.restrict (Ioo 0 t)).prod P) := by
    let G2 : (ℝ × Ω) × ℝ → ℝ := fun q ↦
      if q.2 < q.1.1 then (q.1.1 - q.2) ^ (γ - 1) * (L_σ * M_n q.2 q.1.2) ^ 2 else 0
    have hG2_meas : Measurable G2 :=
      Measurable.ite (measurableSet_lt measurable_snd (measurable_fst.comp measurable_fst))
        ((by fun_prop : Measurable fun q : (ℝ × Ω) × ℝ ↦ (q.1.1 - q.2) ^ (γ - 1)).mul
          ((measurable_const.mul (hM_n_prod_meas.comp (measurable_snd.prodMk
            (measurable_snd.comp measurable_fst)))).pow_const 2)) measurable_const
    refine (rpow_aestronglyMeasurable (hG2_meas.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioo 0 t)) |>.aestronglyMeasurable) (p / 2)).congr
      (ae_prod_fst_mem_Ioo.mono fun ⟨r', ω⟩ hr' ↦ ?_)
    have hsub : Ioo 0 t ∩ Iio r' = Ioo 0 r' := by
      ext s; simp only [mem_inter_iff, mem_Ioo, mem_Iio]
      exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans hr'.2⟩, h2⟩⟩
    change (∫ s in Ioo 0 t, G2 ((r', ω), s)) ^ (p / 2) = H_n (r', ω); dsimp [H_n]
    rw [show (fun s ↦ G2 ((r', ω), s)) =
        (Iio r').indicator (fun s ↦ (r' - s) ^ (γ - 1) * (L_σ * M_n s ω) ^ 2) from
      funext fun s ↦ by dsimp [G2]; by_cases h : s < r' <;> simp [h],
      setIntegral_indicator measurableSet_Iio, hsub]
  have hH_n_prod_int : Integrable H_n ((volume.restrict (Ioo 0 t)).prod P) :=
    (integrable_const (((T ^ γ / γ) * L_σ ^ 2) ^ (p / 2))).mono' hH_n_sm
      ((ae_prod_fst_mem_Ioo.and (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
        hM_bd)).mono fun ⟨r', ω⟩ ⟨hr', hω⟩ ↦ by
        have hnn : 0 ≤ ∫ s in Ioo 0 r', (r' - s) ^ (γ - 1) * (L_σ * M_n s ω) ^ 2 :=
          setIntegral_nonneg measurableSet_Ioo fun s hs ↦
            mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) (sq_nonneg _)
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hnn _)]
        exact Real.rpow_le_rpow hnn (hkern_slice ⟨hr'.1.le, hr'.2.le.trans ht.2⟩ hω).2
          (by positivity))
  have hslice_bd : ∀ᵐ r' ∂(volume.restrict (Ioo (0 : ℝ) t)),
      ∫ ω, ‖Z_τ r'.toNNReal ω‖ ^ p ∂P ≤ (C_bdg * C_hs ^ (p / 2)) * ∫ ω, H_n (r', ω) ∂P := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hH_n_prod_int.prod_right_ae]
      with r' hr' hHr_int
    have hrT : r' ∈ Icc (0 : ℝ) T := ⟨hr'.1.le, hr'.2.le.trans ht.2⟩
    have hbdg := hZ_bdg r' hrT
    refine hbdg.2.trans ?_; rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ hC_bdg.le
    rw [← integral_const_mul]
    refine integral_mono_ae hbdg.1 (hHr_int.const_mul (C_hs ^ (p / 2))) ?_
    filter_upwards [hΦ_lip, hM_bd] with ω hω_lip hω_bd
    rw [← Real.mul_rpow hC_hs.le (setIntegral_nonneg measurableSet_Ioo fun s hs ↦
      mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) (sq_nonneg _))]
    refine Real.rpow_le_rpow (setIntegral_nonneg measurableSet_Ioo fun s hs ↦
      mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) (tsum_nonneg fun _ ↦ sq_nonneg _))
      ?_ (by positivity)
    rw [← integral_const_mul]
    by_cases hint_lhs : IntegrableOn (fun s ↦ (r' - s) ^ (-2 * η) *
        ∑' j, ‖Real.exp (-0 * (r' - s)) • b.spectralSemigroupOp ev hev (r' - s)
          (Φ_τ s.toNNReal ω (e₀ j))‖ ^ 2) (Ioo 0 r') volume
    · refine setIntegral_mono_on hint_lhs ((hkern_slice hrT hω_bd).1.const_mul C_hs)
        measurableSet_Ioo fun s hs ↦ ?_
      have hcoe : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.1.le
      exact singular_hs_pointwise_le (hev := hev) (r_exp := r_exp) (C_hs := C_hs)
        (fun j ↦ (isSpectralEmbedding_iff.mp hemb).2.2.2.2 j)
        hγ_eq hC_hs hexp_bound (hΦ_symm s.toNNReal ω (by rw [hcoe]; exact hs.1)
          (by rw [hcoe]; exact hs.2.le.trans hrT.2)) hs.2 (hω_lip s ⟨hs.1, hs.2.trans_le hrT.2⟩)
    · rw [integral_undef hint_lhs]
      exact setIntegral_nonneg measurableSet_Ioo fun s hs ↦ mul_nonneg hC_hs.le
        (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) (sq_nonneg _))
  have hH_n_step : ∫ r' in Ioo 0 t, (∫ ω, H_n (r', ω) ∂P) ≤
      (T ^ γ / γ) ^ (p / 2) * L_σ ^ p * ∫ s in Ioo 0 t, (∫ ω, M_n s ω ^ p ∂P) := by
    rw [integral_integral_swap (f := fun r' ω ↦ H_n (r', ω)) hH_n_prod_int,
      integral_integral_swap (f := fun s ω ↦ M_n s ω ^ p) hM_prod, ← integral_const_mul]
    refine integral_mono_ae hH_n_prod_int.swap.integral_prod_left
      (hM_prod.swap.integral_prod_left.const_mul _) (hM_bd.mono fun ω hω ↦ ?_)
    refine (integral_rpow_kernel_holder_fubini (q := p / 2) (γ := γ) (T := T) (t := t)
      (R := L_σ ^ 2) (f := fun s ↦ (L_σ * M_n s ω) ^ 2) (by linarith : 1 < p / 2)
      hγ_pos hT ht.2 (sq_nonneg _) ((measurable_const.mul (hM_n_prod_meas.comp
        (measurable_id.prodMk measurable_const))).pow_const (2 : ℕ)) (fun _ ↦ sq_nonneg _)
      (fun s hs ↦ pow_le_pow_left₀ (mul_nonneg hL (hM_n_nn s ω))
        (by simpa using mul_le_mul_of_nonneg_left (hω s ⟨hs.1.le, hs.2.le⟩) hL) 2)).trans_eq ?_
    dsimp only; rw [mul_assoc]; congr 1; rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    rw [← Real.rpow_natCast (L_σ * M_n s ω) 2, ← Real.rpow_mul (mul_nonneg hL (hM_n_nn s ω)),
      show ((2 : ℕ) : ℝ) * (p / 2) = p by push_cast; ring, Real.mul_rpow hL (hM_n_nn s ω)]
  exact (((integral_mono_ae hZ_sub.integral_prod_left
    (hH_n_prod_int.integral_prod_left.const_mul _) hslice_bd).trans_eq
    (integral_const_mul _ _)).trans (mul_le_mul_of_nonneg_left hH_n_step
    (mul_nonneg hC_bdg.le (Real.rpow_nonneg hC_hs.le _)))).trans_eq (by
      rw [Real.mul_rpow hC_hs.le (div_nonneg (Real.rpow_nonneg hT.le γ) hγ_pos.le)]; ring)

private lemma measurableSet_l2Good {H Ω : Type*} [NormedAddCommGroup H]
    [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {T : ℝ} (hT : 0 < T) {h : ℝ≥0 → Ω → H}
    (hh_prog : IsStronglyProgressiveOn ℱ T.toNNReal h)
    (hh_meas : ∀ ω, AEStronglyMeasurable (fun s : ℝ ↦ h s.toNNReal ω) (volume.restrict (Ioo 0 T)))
    (hh_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖h s.toNNReal ω‖ ^ 2) (Ioo 0 T) volume) :
    MeasurableSet[ℱ 0] {ω | IntegrableOn (fun s : ℝ ↦ ‖h s.toNNReal ω‖ ^ 2) (Ioo 0 T) volume} := by
  let G : Set Ω := {ω | IntegrableOn (fun s : ℝ ↦ ‖h s.toNNReal ω‖ ^ 2) (Ioo 0 T) volume}
  have hlint_m : @Measurable Ω ℝ≥0∞ (ℱ T.toNNReal) _
      (fun ω ↦ ∫⁻ s in Ioo 0 T, ENNReal.ofReal (‖h s.toNNReal ω‖ ^ 2)) := by
    let _ : MeasurableSpace Ω := ℱ T.toNNReal
    let f : ℝ × Ω → ℝ≥0∞ := fun q ↦
      if q.1 ∈ Ioo 0 T then ENNReal.ofReal (‖h (min q.1.toNNReal T.toNNReal) q.2‖ ^ 2) else 0
    have hf_m : Measurable f := Measurable.ite (measurable_fst measurableSet_Ioo)
      (ENNReal.measurable_ofReal.comp (((hh_prog T.toNNReal le_rfl).norm.pow 2).measurable.comp
        (((continuous_real_toNNReal.measurable.comp measurable_fst).min
          measurable_const).subtype_mk.prodMk measurable_snd :
          Measurable fun q : ℝ × Ω ↦
            ((⟨min q.1.toNNReal T.toNNReal, min_le_right _ _⟩ : Iic T.toNNReal), q.2))))
      measurable_const
    rw [show (fun ω ↦ ∫⁻ s in Ioo 0 T, ENNReal.ofReal (‖h s.toNNReal ω‖ ^ 2)) =
        fun ω ↦ ∫⁻ s, f (s, ω) ∂(volume.restrict (Ioo 0 T)) from funext fun ω ↦
      setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
        dsimp only [f]; rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hs hnot, min_eq_left
          (Real.toNNReal_le_iff_le_coe.mpr (hs.2.le.trans_eq (Real.coe_toNNReal T hT.le).symm))]]
    exact hf_m.lintegral_prod_left'
  have hG_mΩ : MeasurableSet[mΩ] G := by
    rw [show G = (fun ω ↦ ∫⁻ s in Ioo 0 T, ENNReal.ofReal (‖h s.toNNReal ω‖ ^ 2)) ⁻¹' Iio ⊤ from by
      ext ω; exact ⟨fun hint ↦ (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦
          sq_nonneg _)).mp hint.hasFiniteIntegral, fun hlt ↦ ⟨(hh_meas ω).norm.pow 2,
          (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _)).mpr hlt⟩⟩]
    exact ℱ.le T.toNNReal _ (hlint_m measurableSet_Iio)
  change MeasurableSet[ℱ 0] G; rw [← compl_compl G]
  exact (hβ.2.2.2.2.1 hG_mΩ.compl (ae_iff.mp hh_ae)).compl

private lemma semilinear_step_lp_bound {H H₀ : Type u} {Ω : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
    [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ}
    {b : HilbertBasis ℕ ℝ H} {ev : ℕ → ℝ} {c η₀ M₀ : ℝ} {ι : H₀ →L[ℝ] H} {e₀ : ℕ → H₀}
    (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀)
    {M_b L_b L_σ T : ℝ} (hT : 0 < T) (hMb : 0 ≤ M_b)
    {bDrift : ℝ → H → H} {σ : ℝ → H → (H₀ →L[ℝ] H)}
    (hb_meas : Measurable (Function.uncurry bDrift))
    (hb_grow : ∀ t > 0, ∀ x : H, ‖bDrift t x‖ ≤ M_b * (1 + ‖x‖))
    (hbL : IsGloballyLipschitzInState L_b bDrift)
    (hσ_meas : ∀ j : ℕ, Measurable (fun q : ℝ × H ↦ σ q.1 q.2 (e₀ j)))
    (hσL : IsGloballyLipschitzInState L_σ σ)
    (hsymm : ∀ t > 0, ∀ x : H, IsSymmetricOnBasis b e₀ (σ t x)) :
    let hev := (isSpectralEmbedding_iff.mp hemb).1.nonneg_at
    let p : ℝ := 4 / η₀
    ∃ C_gr : ℝ, 0 < C_gr ∧ ∀ (δ : ℝ), 0 < δ →
      ∀ {x₀ : H} {h₁ h₂ Y₁ Y₂ : ℝ≥0 → Ω → H},
        IsStronglyProgressiveOn ℱ T.toNNReal h₁ →
        IsStronglyProgressiveOn ℱ T.toNNReal h₂ →
        (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖h₁ s.toNNReal ω‖ ^ 2) (Ioo 0 T) volume) →
        (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖h₂ s.toNNReal ω‖ ^ 2) (Ioo 0 T) volume) →
        IsSemilinearFeedbackMildSolutionOn ℱ P β b ev hev e₀ bDrift σ h₁ x₀ T Y₁ →
        IsSemilinearFeedbackMildSolutionOn ℱ P β b ev hev e₀ bDrift σ h₂ x₀ T Y₂ →
        let G : Set Ω := {ω | IntegrableOn (fun s : ℝ ↦ ‖h₁ s.toNNReal ω‖ ^ 2) (Ioo 0 T) volume ∧
          IntegrableOn (fun s : ℝ ↦ ‖h₂ s.toNNReal ω‖ ^ 2) (Ioo 0 T) volume}
        let _ : DecidablePred (· ∈ G) := Classical.decPred _
        let E : ℝ≥0 → Ω → ℝ := fun t ω ↦ if ω ∈ G then
          ∫ s in Ioo (0 : ℝ) (min (t : ℝ) T), ‖h₁ s.toNNReal ω - h₂ s.toNNReal ω‖ ^ 2 else 0
        let τ_hit : Ω → ℝ≥0 := firstHitTime T.toNNReal 1 (fun t ω ↦ Y₁ t ω - Y₂ t ω)
        let τ_E : Ω → ℝ≥0 := firstHitTime T.toNNReal (δ ^ 2) E
        let σ_stop : Ω → ℝ≥0 := fun ω ↦ min (τ_hit ω) (τ_E ω)
        let M : Ω → ℝ := fun ω ↦ sSup ((fun u : ℝ≥0 ↦ ‖Y₁ u ω - Y₂ u ω‖) ''
          Iic (min T.toNNReal (σ_stop ω)))
        Integrable (fun ω ↦ M ω ^ p) P ∧ ∫ ω, M ω ^ p ∂P ≤ C_gr * δ ^ p := by
  intro hev p; have hgap := (isSpectralEmbedding_iff.mp hemb).1
  have hη₀_pos : 0 < η₀ := hgap.2.1; have hη₀_lt1 : η₀ < 1 := hgap.2.2.1
  have hM₀_pos : 0 < M₀ := (isSpectralEmbedding_iff.mp hemb).2.2.1
  have : TopologicalSpace.SeparableSpace H := separableSpace_of_hilbertBasis b
  have : SecondCountableTopology H := secondCountableTopology_of_hilbertBasis b
  have hLb_nn : 0 ≤ L_b := (isGloballyLipschitzInState_iff.mp hbL).1
  have hLσ_nn : 0 ≤ L_σ := (isGloballyLipschitzInState_iff.mp hσL).1
  let η : ℝ := 3 * η₀ / 8; let η' : ℝ := 7 * η₀ / 8
  let r_exp : ℝ := 1 - η'; let γ : ℝ := 1 - 2 * η - r_exp
  have hp_gt2 : 2 < p := by dsimp only [p]; rw [lt_div_iff₀ hη₀_pos]; linarith
  have hp_gt1 : 1 < p := by linarith
  have hp_pos : 0 < p := by linarith
  have hη_lo : 1 / p < η := by dsimp only [p, η]; rw [one_div_div]; linarith
  have hη_hi_half : η < η₀ / 2 := by dsimp only [η]; linarith
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hr_pos : 0 < r_exp := by dsimp only [r_exp, η']; linarith
  have hγ_pos : 0 < γ := by dsimp only [γ, r_exp, η, η']; linarith
  have hsum_ev := hgap.2.2.2.2 η' ⟨by dsimp only [η']; positivity, by dsimp only [η']; linarith⟩
  let Kr : ℝ := (r_exp / (2 * Real.exp 1)) ^ r_exp
  let C_hs : ℝ := M₀ ^ 2 * Kr * ∑' k, (ev k) ^ (-r_exp)
  have hC_hs_pos : 0 < C_hs := mul_pos (mul_pos (sq_pos_of_pos hM₀_pos)
    (Real.rpow_pos_of_pos (div_pos hr_pos (by positivity)) r_exp))
    (hsum_ev.tsum_pos (fun k ↦ Real.rpow_nonneg (hev k) _) 0
      (Real.rpow_pos_of_pos (hgap.pos_at 0) _))
  have hexp_bound : ∀ {u : ℝ}, 0 < u → Summable (fun k ↦ Real.exp (-2 * (ev k + 0) * u)) ∧
      M₀ ^ 2 * (∑' k, Real.exp (-2 * (ev k + 0) * u)) ≤ C_hs * u ^ (-r_exp) := fun {u} hu ↦ by
    have hpt : ∀ k, Real.exp (-2 * (ev k + 0) * u) ≤ (Kr * u ^ (-r_exp)) * (ev k) ^ (-r_exp) :=
      fun k ↦ by
        have hrp := exp_neg_two_mul_le_rpow hr_pos (mul_pos (hgap.pos_at k) hu)
        rw [Real.mul_rpow (hgap.pos_at k).le hu.le] at hrp
        simpa only [add_zero, mul_assoc] using hrp.trans_eq (by dsimp [Kr]; ring)
    have hsumm := Summable.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) hpt (hsum_ev.mul_left _)
    exact ⟨hsumm, (mul_le_mul_of_nonneg_left (hsumm.tsum_le_tsum hpt (hsum_ev.mul_left _))
      (sq_nonneg _)).trans_eq (by rw [tsum_mul_left]; dsimp [C_hs]; ring)⟩
  let C_drift : ℝ := T ^ (p * 1 - 1) / (((1 - 1) * (p / (p - 1)) + 1) ^ (p - 1))
  let C_fac : ℝ := |Real.sin (η * Real.pi) / Real.pi| ^ p *
    (T ^ (p * η - 1) / (((η - 1) * (p / (p - 1)) + 1) ^ (p - 1)))
  let C_stoch : ℝ := hilbertBdgConst p * (C_hs * (T ^ γ / γ)) ^ (p / 2) * L_σ ^ p
  let K_gr : ℝ := 3 ^ p * C_drift * L_b ^ p + 3 ^ p * C_fac * C_stoch
  have hden_fac_pos : 0 < ((η - 1) * (p / (p - 1)) + 1) ^ (p - 1) := Real.rpow_pos_of_pos (by
    have : 1 < p * η := by dsimp only [p, η]; field_simp [hη₀_pos.ne']; norm_num
    rw [show (η - 1) * (p / (p - 1)) + 1 = (p * η - 1) / (p - 1) by
      field_simp [(sub_pos.mpr hp_gt1).ne']; ring]
    exact div_pos (by linarith) (sub_pos.mpr hp_gt1)) _
  have hC_fac_nn : 0 ≤ C_fac := mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    (div_nonneg (Real.rpow_nonneg hT.le (p * η - 1)) hden_fac_pos.le)
  have hK_gr_nn : 0 ≤ K_gr := by
    dsimp only [K_gr, C_drift, C_stoch]
    exact add_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
        (Real.rpow_nonneg hLb_nn p))
      (mul_nonneg (mul_nonneg (by positivity) hC_fac_nn) (mul_nonneg (mul_nonneg
        (hilbertBdgConst_pos p).le (Real.rpow_nonneg (mul_nonneg hC_hs_pos.le
          (div_nonneg (Real.rpow_nonneg hT.le γ) hγ_pos.le)) _)) (Real.rpow_nonneg hLσ_nn p)))
  refine ⟨3 ^ p * (Real.sqrt T) ^ p * Real.exp (K_gr * T), by positivity, ?_⟩
  intro δ hδ x₀ h₁ h₂ Y₁ Y₂ hh₁_prog hh₂_prog hh₁_ae hh₂_ae hY₁ hY₂ G _ E τ_hit τ_E σ_stop M
  have hY₁' := isSemilinearFeedbackMildSolutionOn_iff.mp hY₁
  have hY₂' := isSemilinearFeedbackMildSolutionOn_iff.mp hY₂
  have hβ := hY₁'.1; have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have hh₁_meas := (isStronglyProgressiveOn_aestronglyMeasurable_prod (P := P) hh₁_prog).2
  have hh₂_meas := (isStronglyProgressiveOn_aestronglyMeasurable_prod (P := P) hh₂_prog).2
  have hG_meas : MeasurableSet[ℱ 0] G := (measurableSet_l2Good hβ hT hh₁_prog hh₁_meas hh₁_ae).inter
    (measurableSet_l2Good hβ hT hh₂_prog hh₂_meas hh₂_ae)
  have hE_adapt := stronglyAdapted_diffEnergy hT hh₁_prog hh₂_prog hG_meas
  have hE_cont := continuous_diffEnergy hT (G := G) (fun _ hω ↦ hω.1) (fun _ hω ↦ hω.2)
    hh₁_meas hh₂_meas
  let D : ℝ≥0 → Ω → H := fun t ω ↦ Y₁ t ω - Y₂ t ω
  have hD_adapt : StronglyAdapted ℱ D := fun t ↦ (hY₁'.2.1 t).sub (hY₂'.2.1 t)
  have hD_cont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ D t ω) := fun ω ↦ (hY₁'.2.2.1 ω).sub (hY₂'.2.2.1 ω)
  have hσ_le : ∀ ω, σ_stop ω ≤ T.toNNReal := fun ω ↦
    (min_le_left _ _).trans (firstHitTime_le _ _ _ _)
  have hσ_stop : ∀ t ≤ T.toNNReal, MeasurableSet[ℱ t] {ω | σ_stop ω ≤ t} := fun t ht ↦
    measurableSet_min_stop_le ht (fun s hs ↦ measurableSet_firstHitTime_le hs 1
      (fun u _ ↦ hD_adapt u) (fun ω ↦ (hD_cont ω).continuousOn)) (fun s hs ↦
      measurableSet_firstHitTime_le hs (δ ^ 2) (fun u _ ↦ hE_adapt u)
        (fun ω ↦ (hE_cont ω).continuousOn))
  have hb_lg1 : HasLinearGrowth (M_b + 1) bDrift := hasLinearGrowth_iff.mpr ⟨by linarith,
    fun t ht x ↦ (hb_grow t ht x).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))⟩
  have hrpow2 : ∀ {h : ℝ≥0 → Ω → H},
      (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖h s.toNNReal ω‖ ^ 2) (Ioo 0 T) volume) →
      ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖h s.toNNReal ω‖ ^ (2 : ℝ)) (Ioo 0 T) volume :=
    fun hae ↦ hae.mono fun ω hω ↦ hω.congr_fun (fun s _ ↦ by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]) measurableSet_Ioo
  obtain ⟨I₁, hI₁_conv, hI₁_mild⟩ := hY₁'.2.2.2; obtain ⟨I₂, hI₂_conv, hI₂_mild⟩ := hY₂'.2.2.2
  have hmild₁_ae := feedbackMild_Icc_of_rat b hgap (by linarith : 0 < M_b + 1) hT hb_meas hb_lg1
    hY₁'.2.2.1 (isMildStochasticConv_iff.mp hI₁_conv).2.1 hh₁_meas (hrpow2 hh₁_ae) hI₁_mild
  have hmild₂_ae := feedbackMild_Icc_of_rat b hgap (by linarith : 0 < M_b + 1) hT hb_meas hb_lg1
    hY₂'.2.2.1 (isMildStochasticConv_iff.mp hI₂_conv).2.1 hh₂_meas (hrpow2 hh₂_ae) hI₂_mild
  let D_σ : ℝ≥0 → Ω → H := fun u ω ↦ D (min u (σ_stop ω)) ω
  have hD_σ_cont : ∀ ω, Continuous (fun u : ℝ≥0 ↦ D_σ u ω) := fun ω ↦
    (hD_cont ω).comp (continuous_id.min continuous_const)
  let M_n : ℝ → Ω → ℝ := fun t ω ↦
    sSup ((fun u : ℝ≥0 ↦ ‖D_σ u ω‖) '' Iic (min t.toNNReal T.toNNReal))
  have hT_coe : (T.toNNReal : ℝ) = T := Real.coe_toNNReal T hT.le
  have hM_n_eq : ∀ t ∈ Icc (0 : ℝ) T, ∀ ω,
      M_n t ω = sSup ((fun u : ℝ≥0 ↦ ‖D u ω‖) '' Iic (min t.toNNReal (σ_stop ω))) :=
    fun t ht ω ↦ by
      dsimp [M_n, D_σ]
      rw [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr (ht.2.trans_eq hT_coe.symm))]
      congr 1; ext y; constructor
      · rintro ⟨u, hu, rfl⟩; exact ⟨min u (σ_stop ω), min_le_min_right (σ_stop ω) hu, rfl⟩
      · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv.trans (min_le_left _ _),
          congr_arg (fun z ↦ ‖D z ω‖) (min_eq_left (hv.trans (min_le_right _ _)))⟩
  have hM_n_nn : ∀ t ω, 0 ≤ M_n t ω := fun t ω ↦ (norm_nonneg (D_σ 0 ω)).trans
    (le_csSup ((isCompact_Iic_nnreal _).image (hD_σ_cont ω).norm).bddAbove
      ⟨0, mem_Iic.mpr bot_le, rfl⟩)
  have hM_n_prod_meas : Measurable (fun q : ℝ × Ω ↦ M_n q.1 q.2) :=
    @measurable_runningSup_prod Ω H mΩ _ T hT D_σ (measurable_stopped_process_norm
      (isStronglyProgressiveOn_of_continuousOn (fun t _ ↦ hD_adapt t)
        (fun ω ↦ (hD_cont ω).continuousOn)) hσ_le
      ((measurable_firstHitTime 1 hD_adapt hD_cont).min
        (measurable_firstHitTime (δ ^ 2) hE_adapt hE_cont))) hD_σ_cont
  have hD_le1_ae := norm_le_of_le_firstHitTime_ae hT (by simp : ‖(0 : H)‖ < 1) hD_cont (by
    filter_upwards [hmild₁_ae, hmild₂_ae] with ω h1 h2
    have h10 := h1 0 ⟨le_rfl, hT.le⟩; have h20 := h2 0 ⟨le_rfl, hT.le⟩
    simp only [Real.toNNReal_zero, (isMildStochasticConv_iff.mp hI₁_conv).2.2.1 ω,
      (isMildStochasticConv_iff.mp hI₂_conv).2.2.1 ω, Ioo_self, Measure.restrict_empty,
      integral_zero_measure, add_zero] at h10 h20
    simp [D, h10, h20])
  have hE_le_ae : ∀ᵐ ω ∂P, ∀ u : ℝ≥0, u ≤ τ_E ω → ‖E u ω‖ ≤ δ ^ 2 := norm_le_of_le_firstHitTime_ae
    hT (show ‖(0 : ℝ)‖ < δ ^ 2 by rw [norm_zero]; exact sq_pos_of_pos hδ) hE_cont
    (Eventually.of_forall fun ω ↦ by dsimp [E]; split_ifs <;> simp)
  have hM_n_bd_ae : ∀ᵐ ω ∂P, ∀ t ∈ Icc (0 : ℝ) T, M_n t ω ≤ 1 := hD_le1_ae.mono fun ω hω t ht ↦ by
    rw [hM_n_eq t ht ω]; refine csSup_le ⟨‖D 0 ω‖, 0, mem_Iic.mpr bot_le, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩; exact hω u ((hu.trans (min_le_right _ _)).trans (min_le_left _ _))
  let Φ_τ : ℝ≥0 → Ω → (H₀ →L[ℝ] H) := fun s ω ↦
    if s ≤ σ_stop ω then σ (s : ℝ) (Y₁ s ω) - σ (s : ℝ) (Y₂ s ω) else 0
  have hΦ_prog : ∀ j : ℕ, IsStronglyProgressiveOn ℱ T.toNNReal (fun s ω ↦ Φ_τ s ω (e₀ j)) :=
    fun j ↦ by
      have hσ_p : ∀ (Y : ℝ≥0 → Ω → H), StronglyAdapted ℱ Y → (∀ ω, Continuous (fun t ↦ Y t ω)) →
          IsStronglyProgressiveOn ℱ T.toNNReal (fun s ω ↦ σ (s : ℝ) (Y s ω) (e₀ j)) :=
        fun Y hYa hYc u hu ↦ ((hσ_meas j).comp (((NNReal.continuous_coe.measurable.comp
          continuous_subtype_val.measurable).comp (@measurable_fst _ _ Subtype.instMeasurableSpace
            (ℱ u))).prodMk (isStronglyProgressiveOn_of_continuousOn (fun s _ ↦ hYa s)
              (fun ω ↦ (hYc ω).continuousOn) u hu).measurable)).stronglyMeasurable
      rw [show (fun s ω ↦ Φ_τ s ω (e₀ j)) = fun s ω ↦
          if s ≤ σ_stop ω then σ (s : ℝ) (Y₁ s ω) (e₀ j) - σ (s : ℝ) (Y₂ s ω) (e₀ j) else 0 from
        funext fun s ↦ funext fun ω ↦ by dsimp [Φ_τ]; split_ifs <;> simp]
      exact isStronglyProgressiveOn_indicator_le_stop (fun u hu ↦
        (hσ_p Y₁ hY₁'.2.1 hY₁'.2.2.1 u hu).sub (hσ_p Y₂ hY₂'.2.1 hY₂'.2.2.1 u hu)) hσ_stop
  have hΦ_symm : ∀ (s : ℝ≥0) ω, 0 < (s : ℝ) → (s : ℝ) ≤ T →
      IsSymmetricOnBasis b e₀ (Φ_τ s ω) := fun s ω hs0 _ ↦ by
    dsimp [Φ_τ]; split_ifs
    · exact (hsymm (s : ℝ) hs0 (Y₁ s ω)).sub (hsymm (s : ℝ) hs0 (Y₂ s ω))
    · exact isSymmetricOnBasis_zero b e₀
  have hΦ_lip : ∀ᵐ ω ∂P, ∀ r' ∈ Ioo (0 : ℝ) T, ‖Φ_τ r'.toNNReal ω‖ ≤ L_σ * M_n r' ω :=
    Eventually.of_forall fun ω r' hr' ↦ by
      dsimp [Φ_τ]; split_ifs with hle
      · rw [max_eq_left hr'.1.le]
        refine ((isGloballyLipschitzInState_iff.mp hσL).2 r' hr'.1 _ _).trans
          (mul_le_mul_of_nonneg_left ?_ hLσ_nn)
        rw [hM_n_eq r' ⟨hr'.1.le, hr'.2.le⟩ ω]
        exact le_csSup ((isCompact_Iic_nnreal _).image (hD_cont ω).norm).bddAbove
          ⟨r'.toNNReal, mem_Iic.mpr (le_min le_rfl hle), rfl⟩
      · rw [norm_zero]; exact mul_nonneg hLσ_nn (hM_n_nn r' ω)
  have hΦ_bd : ∀ᵐ ω ∂P, ∀ s ∈ Ioc (0 : ℝ) T, ‖Φ_τ s.toNNReal ω‖ ≤ L_σ :=
    hD_le1_ae.mono fun ω hω s hs ↦ by
      dsimp [Φ_τ]; split_ifs with hle
      · rw [max_eq_left hs.1.le]
        exact ((isGloballyLipschitzInState_iff.mp hσL).2 s hs.1 _ _).trans
          (mul_le_of_le_one_right hLσ_nn (hω s.toNNReal (hle.trans (min_le_left _ _))))
      · simpa using hLσ_nn
  obtain ⟨Z_τ, hZ_prog, hZ_conv, hZ_s_meas, hZ_ae_int, hZ_prod_int, hZ_bdg⟩ :=
    exists_stronglyProgressive_singularMildStochasticConv_bdg hemb hp_gt2.le hβ
      ⟨hη_pos, hη_hi_half⟩ le_rfl hT hΦ_prog hΦ_symm (fun _ ↦ hLσ_nn) (integrable_const _) hΦ_bd
  obtain ⟨I_τ, hI_τ_conv, hI_τ_fac⟩ :=
    mildConvFactorization_of_isStronglyProgressiveOn hemb hp_gt2.le hβ ⟨hη_lo, hη_hi_half⟩
      le_rfl hT hΦ_prog hΦ_symm (fun _ ↦ hLσ_nn) (integrable_const _) hΦ_bd hZ_prog hZ_conv
  have hI_eq := isMildStochasticConv_ae_eq_stopped hβ hT hσ_le hσ_stop
    (isMildStochasticConv_sub hβ hI₁_conv hI₂_conv) hI_τ_conv
  let g_n : ℝ → ℝ := fun t ↦ ∫ ω, M_n t ω ^ p ∂P
  have hM_t_int : ∀ t ∈ Icc (0 : ℝ) T, Integrable (fun ω ↦ M_n t ω ^ p) P := fun t ht ↦
    (integrable_const (1 : ℝ)).mono' ((hM_n_prod_meas.comp
      (measurable_const.prodMk measurable_id)).pow_const p).aestronglyMeasurable
      (hM_n_bd_ae.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hM_n_nn t ω) p)]
        exact (Real.rpow_le_rpow (hM_n_nn t ω) (hω t ht) hp_pos.le).trans_eq (Real.one_rpow p))
  have hM_prod_all : Integrable (fun q : ℝ × Ω ↦ M_n q.1 q.2 ^ p)
      ((volume.restrict (Ioo 0 T)).prod P) :=
    (integrable_const (1 : ℝ)).mono' (hM_n_prod_meas.pow_const p).aestronglyMeasurable
      ((ae_prod_fst_mem_Ioo.and (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
        hM_n_bd_ae)).mono fun q ⟨hq1, hq2⟩ ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hM_n_nn q.1 q.2) p)]
        exact (Real.rpow_le_rpow (hM_n_nn q.1 q.2) (hq2 q.1 ⟨hq1.1.le, hq1.2.le⟩)
          hp_pos.le).trans_eq (Real.one_rpow p))
  have hgr_ineq : ∀ t ∈ Icc (0 : ℝ) T,
      g_n t ≤ 3 ^ p * (Real.sqrt T * δ) ^ p + K_gr * ∫ s in Ioo 0 t, g_n s := fun t ht ↦ by
    have hM_sub := hM_prod_all.mono_measure
      (Measure.prod_mono (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl) le_rfl)
    have hZ_sub := hZ_prod_int.mono_measure
      (Measure.prod_mono (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl) le_rfl)
    have hpt_ae : ∀ᵐ ω ∂P, M_n t ω ^ p ≤ 3 ^ p * (Real.sqrt T * δ) ^ p +
        3 ^ p * C_drift * L_b ^ p * (∫ s in Ioo 0 t, M_n s ω ^ p) +
        3 ^ p * C_fac * (∫ s in Ioo 0 t, ‖Z_τ s.toNNReal ω‖ ^ p) := by
      filter_upwards [hh₁_ae, hh₂_ae, hmild₁_ae, hmild₂_ae, hE_le_ae, hI_eq, hI_τ_fac,
        hZ_ae_int, hM_n_bd_ae] with ω hω1 hω2 h1 h2 hE hIe hIf hZl hM_bd
      refine approx_stopped_diff_pointwise_bound b hev hT hMb hδ hp_gt1 hη_lo hb_meas
        hb_grow hbL hY₁'.2.2.1 hY₂'.2.2.1 hh₁_meas hh₂_meas hM_n_eq hM_n_nn hM_n_prod_meas
        hZ_s_meas hω1 hω2 h1 h2 (fun u hu ↦ by
          have hEu := hE u (hu.trans (min_le_right _ _))
          have hnn : 0 ≤ E u ω := by
            dsimp [E]; split_ifs
            · exact setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
            · exact le_rfl
          rw [Real.norm_of_nonneg hnn] at hEu
          have huT : (u : ℝ) ≤ T := (NNReal.coe_le_coe.mpr ((hu.trans (min_le_right _ _)).trans
            (firstHitTime_le _ _ _ _))).trans_eq hT_coe
          have hωG' : ω ∈ G := ⟨hω1, hω2⟩; dsimp [E] at hEu
          rwa [ite_eq_left_iff.mpr fun hnot ↦ absurd hωG' hnot, min_eq_left huT] at hEu)
        hIe hIf hZl hM_bd ht
    have hM_int_w : Integrable (fun ω ↦ 3 ^ p * C_drift * L_b ^ p *
        ∫ s in Ioo 0 t, M_n s ω ^ p) P := by
      simpa only [Function.comp_apply, Prod.swap_prod_mk] using
        hM_sub.swap.integral_prod_left.const_mul (3 ^ p * C_drift * L_b ^ p)
    have h1_int : Integrable (fun ω ↦ 3 ^ p * (Real.sqrt T * δ) ^ p +
        3 ^ p * C_drift * L_b ^ p * ∫ s in Ioo 0 t, M_n s ω ^ p) P :=
      (integrable_const _).add hM_int_w
    have h2_int : Integrable (fun ω ↦
        3 ^ p * C_fac * ∫ s in Ioo 0 t, ‖Z_τ s.toNNReal ω‖ ^ p) P := by
      simpa only [Function.comp_apply, Prod.swap_prod_mk] using
        hZ_sub.swap.integral_prod_left.const_mul (3 ^ p * C_fac)
    have hstep1 := integral_mono_ae (hM_t_int t ht) (h1_int.add h2_int) hpt_ae
    dsimp only [Pi.add_apply] at hstep1
    rw [integral_add h1_int h2_int, integral_add (integrable_const _) hM_int_w, integral_const,
      smul_eq_mul, probReal_univ, one_mul, integral_const_mul, integral_const_mul,
      ← integral_prod_symm _ hM_sub, integral_prod _ hM_sub] at hstep1
    have hZ_bd := approx_stopped_diff_bdg_integral_bound hemb hLσ_nn hT (hilbertBdgConst_pos p)
      hp_gt2 hγ_pos rfl hC_hs_pos hexp_bound hΦ_symm hZ_prod_int
      (fun s hs ↦ ⟨(hZ_bdg s hs).2.1, (hZ_bdg s hs).2.2⟩) hΦ_lip hM_n_nn hM_n_prod_meas
      hM_n_bd_ae ht
    refine hstep1.trans ((add_le_add_right (mul_le_mul_of_nonneg_left hZ_bd
      (mul_nonneg (by positivity) hC_fac_nn)) _).trans_eq ?_)
    dsimp only [K_gr, C_stoch]; rw [add_mul, add_assoc, mul_assoc (3 ^ p * C_fac)]
  have hM_eq_T : M = M_n T := funext fun ω ↦ (hM_n_eq T ⟨hT.le, le_rfl⟩ ω).symm
  simp only [hM_eq_T]
  refine ⟨hM_t_int T ⟨hT.le, le_rfl⟩, (gronwall_integrable_Ioo hT hK_gr_nn
    hM_prod_all.integral_prod_left hgr_ineq T ⟨hT.le, le_rfl⟩).trans_eq ?_⟩
  rw [Real.mul_rpow (Real.sqrt_nonneg T) hδ.le, ← mul_assoc, mul_right_comm _ (δ ^ p)]

private lemma tendsto_setIntegral_Ioo_zero_of_dom {T : ℝ} {F : ℕ → ℝ → ℝ} {bound : ℝ → ℝ}
    (hF_m : ∀ N, AEStronglyMeasurable (F N) (volume.restrict (Ioo 0 T)))
    (hb_int : IntegrableOn bound (Ioo 0 T) volume)
    (h_bd : ∀ N, ∀ᵐ s ∂(volume.restrict (Ioo 0 T)), ‖F N s‖ ≤ bound s)
    (h_pt : ∀ᵐ s ∂(volume.restrict (Ioo 0 T)), Tendsto (fun N ↦ F N s) atTop (𝓝 0)) :
    Tendsto (fun N ↦ ∫ s in Ioo 0 T, F N s) atTop (𝓝 0) := by
  have hlim := tendsto_integral_of_dominated_convergence bound hF_m hb_int h_bd h_pt
  rwa [integral_zero] at hlim

private lemma trunc_energy_ae_tendsto_zero {r : ℕ} {Ω : Type*} {T : ℝ}
    {h : ℝ≥0 → Ω → RDL2Space r} {ω : Ω}
    (hh_meas : AEStronglyMeasurable (fun s : ℝ ↦ h s.toNNReal ω) (volume.restrict (Ioo 0 T)))
    (hN_meas : ∀ N : ℕ, AEStronglyMeasurable (fun s : ℝ ↦ rdTruncFeedback T N h s.toNNReal ω)
      (volume.restrict (Ioo 0 T)))
    (hω : IntegrableOn (fun s : ℝ ↦ ‖h s.toNNReal ω‖ ^ 2) (Ioo 0 T) volume) :
    Tendsto (fun N : ℕ ↦ ∫ s in Ioo (0 : ℝ) T,
      ‖rdTruncFeedback T N h s.toNNReal ω - h s.toNNReal ω‖ ^ 2) atTop (𝓝 0) :=
  tendsto_setIntegral_Ioo_zero_of_dom (fun N ↦ ((hN_meas N).sub hh_meas).norm.pow 2)
    (hω.const_mul 4)
    (fun N ↦ Eventually.of_forall fun s ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 : ‖rdTruncFeedback T N h s.toNNReal ω - h s.toNNReal ω‖ ≤ 2 * ‖h s.toNNReal ω‖ :=
        (norm_sub_le _ _).trans ((add_le_add (norm_rdTruncFeedback_le_norm T N h _ _)
          le_rfl).trans_eq (by ring))
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (by ring))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      obtain ⟨N₀, hN₀⟩ := exists_nat_ge ‖h s.toNNReal ω‖
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩)
      have hsT : (s.toNNReal : ℝ) ≤ T := by rw [Real.coe_toNNReal s hs.1.le]; exact hs.2.le
      dsimp only
      rw [rdTruncFeedback_apply, ite_eq_left_iff.mpr fun hnot ↦
        absurd ⟨hsT, hN₀.trans (Nat.cast_le.mpr hN)⟩ hnot, sub_self, norm_zero,
        zero_pow two_ne_zero])

private lemma trunc_energy_tendsto_zero {r : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {T : ℝ} (hT : 0 < T)
    {h : ℝ≥0 → Ω → RDL2Space r} (hh_prog : IsStronglyProgressiveOn ℱ T.toNNReal h)
    (hh_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖h s.toNNReal ω‖ ^ 2) (Ioo 0 T) volume)
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun N : ℕ ↦ P {ω | c ≤
      ∫ s in Ioo (0 : ℝ) T, ‖rdTruncFeedback T N h s.toNNReal ω - h s.toNNReal ω‖ ^ 2})
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have hh_meas := (isStronglyProgressiveOn_aestronglyMeasurable_prod (P := P) hh_prog).2
  let G : Set Ω := {ω | IntegrableOn (fun s : ℝ ↦ ‖h s.toNNReal ω‖ ^ 2) (Ioo 0 T) volume}
  let _ : DecidablePred (· ∈ G) := Classical.decPred _
  let E : ℕ → Ω → ℝ := fun N ω ↦ if ω ∈ G then
    ∫ s in Ioo (0 : ℝ) T, ‖rdTruncFeedback T N h s.toNNReal ω - h s.toNNReal ω‖ ^ 2 else 0
  have hE_nn : ∀ N ω, 0 ≤ E N ω := fun N ω ↦ by
    dsimp only [E]; split_ifs; exacts [setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _,
      le_rfl]
  have hE_meas : ∀ N : ℕ, AEStronglyMeasurable (E N) P := fun N ↦
    (((stronglyAdapted_diffEnergy hT (isStronglyProgressiveOn_rdTruncFeedback hT.le N hh_prog
      T.toNNReal) hh_prog (measurableSet_l2Good hβ hT hh_prog hh_meas hh_ae) T.toNNReal).mono
      (ℱ.le T.toNNReal)).aestronglyMeasurable).congr (Eventually.of_forall fun ω ↦ by
        dsimp only [E]; split_ifs <;> simp [Real.coe_toNNReal T hT.le])
  refine ((tendstoInMeasure_of_tendsto_ae hE_meas (hh_ae.mono fun ω hω ↦ by
    have hωG : ω ∈ G := hω
    rw [show (fun N : ℕ ↦ E N ω) = fun N ↦ ∫ s in Ioo (0 : ℝ) T,
        ‖rdTruncFeedback T N h s.toNNReal ω - h s.toNNReal ω‖ ^ 2 from
      funext fun _ ↦ by dsimp only [E]; exact ite_eq_left_iff.mpr fun hnot ↦ absurd hωG hnot]
    exact trunc_energy_ae_tendsto_zero (hh_meas ω) (fun N ↦
      (isStronglyProgressiveOn_aestronglyMeasurable_prod (P := P)
        ((isStronglyProgressiveOn_rdTruncFeedback hT.le N hh_prog) T.toNNReal)).2 ω) hω))
    (ENNReal.ofReal c) (ENNReal.ofReal_pos.mpr hc)).congr fun N ↦ measure_congr ?_
  filter_upwards [hh_ae] with ω hω; have hωG : ω ∈ G := hω
  change (ENNReal.ofReal c ≤ edist (E N ω) 0) ↔
    (c ≤ ∫ s in Ioo (0 : ℝ) T, ‖rdTruncFeedback T N h s.toNNReal ω - h s.toNNReal ω‖ ^ 2)
  rw [edist_dist, Real.dist_eq, sub_zero, abs_of_nonneg (hE_nn N ω),
    ENNReal.ofReal_le_ofReal_iff (hE_nn N ω)]
  dsimp only [E]; rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hωG hnot]

end AnalyticHelpers

/-! ### 3. Convergence in Probability and Weak Convergence for Semilinear Feedback SPDEs -/

section SemilinearFeedbackConvergence

section GeneralHilbert

variable {H H₀ : Type u} {Ω : Type v}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
  [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ}
  {b : HilbertBasis ℕ ℝ H} {ev : ℕ → ℝ} {c η₀ M₀ : ℝ} {ι : H₀ →L[ℝ] H} {e₀ : ℕ → H₀}
  (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀)
  {M_b L_b L_σ T : ℝ} (hT : 0 < T) (hMb : 0 ≤ M_b)
  {bDrift : ℝ → H → H} {σ : ℝ → H → (H₀ →L[ℝ] H)}
  (hb_meas : Measurable (Function.uncurry bDrift))
  (hb_grow : ∀ t > 0, ∀ x : H, ‖bDrift t x‖ ≤ M_b * (1 + ‖x‖))
  (hbL : IsGloballyLipschitzInState L_b bDrift)
  (hσ_meas : ∀ j : ℕ, Measurable (fun q : ℝ × H ↦ σ q.1 q.2 (e₀ j)))
  (hσL : IsGloballyLipschitzInState L_σ σ)
  (hsymm : ∀ t > 0, ∀ x : H, IsSymmetricOnBasis b e₀ (σ t x))
  {x₀ : H} {h : ℝ≥0 → Ω → H} {h_N : ℕ → ℝ≥0 → Ω → H}
  (hh_prog : IsStronglyProgressiveOn ℱ T.toNNReal h)
  (hh_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖h s.toNNReal ω‖ ^ 2) (Ioo 0 T) volume)
  (hhN_prog : ∀ N : ℕ, IsStronglyProgressiveOn ℱ T.toNNReal (h_N N))
  (hhN_ae : ∀ N : ℕ, ∀ᵐ ω ∂P,
    IntegrableOn (fun s : ℝ ↦ ‖h_N N s.toNNReal ω‖ ^ 2) (Ioo 0 T) volume)
  (hhN_tend : ∀ a : ℝ, 0 < a → Tendsto (fun N : ℕ ↦
    P {ω | a ≤ ∫ s in Ioo (0 : ℝ) T, ‖h_N N s.toNNReal ω - h s.toNNReal ω‖ ^ 2}) atTop (𝓝 0))
  {Y : ℝ≥0 → Ω → H} {Y_N : ℕ → ℝ≥0 → Ω → H}
  (hY : IsSemilinearFeedbackMildSolutionOn ℱ P β b ev
    (isSpectralEmbedding_iff.mp hemb).1.nonneg_at e₀ bDrift σ h x₀ T Y)
  (hY_N : ∀ N : ℕ, IsSemilinearFeedbackMildSolutionOn ℱ P β b ev
    (isSpectralEmbedding_iff.mp hemb).1.nonneg_at e₀ bDrift σ (h_N N) x₀ T (Y_N N))
include hT hMb hb_meas hb_grow hbL hσ_meas hσL hsymm hh_prog hh_ae hhN_prog hhN_ae hhN_tend

/-- **Convergence in probability on `C([0, T], H)`** for semilinear feedback mild solutions `Y_N`
approximating `Y` under $L^2((0, T); H)$ in-probability convergence of the feedback drifts
`h_N → h`. -/
theorem tendsto_inProb_semilinearFeedback {ρ : ℝ} (hρ : 0 < ρ) :
    let hYN_cont : ∀ N ω, Continuous (fun t : ℝ≥0 ↦ Y_N N t ω) :=
      fun N ↦ (isSemilinearFeedbackMildSolutionOn_iff.mp (hY_N N)).2.2.1
    let hY_cont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ Y t ω) :=
      (isSemilinearFeedbackMildSolutionOn_iff.mp hY).2.2.1
    Tendsto (fun N : ℕ ↦ P {ω | ρ ≤ dist
      (pathRestrict T ⟨fun t ↦ Y_N N t ω, hYN_cont N ω⟩)
      (pathRestrict T ⟨fun t ↦ Y t ω, hY_cont ω⟩)}) atTop (𝓝 0) := by
  intro hYN_cont hY_cont; have hY' := isSemilinearFeedbackMildSolutionOn_iff.mp hY
  have : IsProbabilityMeasure P := hY'.1.isProbabilityMeasure
  have hη₀_pos : 0 < η₀ := (isSpectralEmbedding_iff.mp hemb).1.2.1
  let p : ℝ := 4 / η₀; have hp_pos : 0 < p := by dsimp only [p]; positivity
  have hh_meas := (isStronglyProgressiveOn_aestronglyMeasurable_prod (P := P) hh_prog).2
  obtain ⟨C_gr, hC_gr_pos, hstep⟩ := semilinear_step_lp_bound (ℱ := ℱ) (P := P) (β := β) hemb hT
    hMb hb_meas hb_grow hbL hσ_meas hσL hsymm
  rw [ENNReal.tendsto_atTop_zero]; intro ε hε
  rcases eq_or_lt_of_le (le_top : ε ≤ ⊤) with rfl | hε_lt
  · exact ⟨0, fun _ _ ↦ le_top⟩
  let ε₀ : ℝ := min (ε.toReal) 1
  have hε₀_pos : 0 < ε₀ := lt_min (ENNReal.toReal_pos hε.ne' hε_lt.ne) zero_lt_one
  let ρ₁ : ℝ := min ρ 1; have hρ₁_pos : 0 < ρ₁ := lt_min hρ zero_lt_one
  let δ : ℝ := (ε₀ * ρ₁ ^ p / (4 * C_gr)) ^ (1 / p); have hδ_pos : 0 < δ := by positivity
  have hδ_pow : C_gr * δ ^ p = ε₀ * ρ₁ ^ p / 4 := by
    dsimp only [δ]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp_pos.ne',
      Real.rpow_one]; field_simp
  obtain ⟨N₀, hN₀⟩ := (ENNReal.tendsto_atTop_zero.mp (hhN_tend (δ ^ 2 / 2) (by positivity)))
    (ENNReal.ofReal (ε₀ / 2)) (ENNReal.ofReal_pos.mpr (by positivity))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  let G : Set Ω := {ω | IntegrableOn (fun s : ℝ ↦ ‖h_N N s.toNNReal ω‖ ^ 2) (Ioo 0 T) volume ∧
    IntegrableOn (fun s : ℝ ↦ ‖h s.toNNReal ω‖ ^ 2) (Ioo 0 T) volume}
  let _ : DecidablePred (· ∈ G) := Classical.decPred _
  let E_N : ℝ≥0 → Ω → ℝ := fun t ω ↦ if ω ∈ G then
    ∫ s in Ioo (0 : ℝ) (min (t : ℝ) T), ‖h_N N s.toNNReal ω - h s.toNNReal ω‖ ^ 2 else 0
  let τ_hit : Ω → ℝ≥0 := firstHitTime T.toNNReal 1 (fun t ω ↦ Y_N N t ω - Y t ω)
  let τ_E : Ω → ℝ≥0 := firstHitTime T.toNNReal (δ ^ 2) E_N
  let σ_stop : Ω → ℝ≥0 := fun ω ↦ min (τ_hit ω) (τ_E ω)
  let M_N : Ω → ℝ := fun ω ↦ sSup ((fun u : ℝ≥0 ↦ ‖Y_N N u ω - Y u ω‖) ''
    Iic (min T.toNNReal (σ_stop ω)))
  have hN_meas := (isStronglyProgressiveOn_aestronglyMeasurable_prod (P := P) (hhN_prog N)).2
  have hE_cont := continuous_diffEnergy hT (G := G) (fun _ hω ↦ hω.1) (fun _ hω ↦ hω.2)
    hN_meas hh_meas
  have hD_cont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ Y_N N t ω - Y t ω) := fun ω ↦
    (hYN_cont N ω).sub (hY_cont ω)
  have hM_nn : ∀ ω, 0 ≤ M_N ω := fun ω ↦ (norm_nonneg _).trans (le_csSup
    ((isCompact_Iic_nnreal _).image (hD_cont ω).norm).bddAbove ⟨0, mem_Iic.mpr bot_le, rfl⟩)
  have hsub_set : {ω | ρ ≤ dist (pathRestrict T ⟨fun t ↦ Y_N N t ω, hYN_cont N ω⟩)
      (pathRestrict T ⟨fun t ↦ Y t ω, hY_cont ω⟩)} ⊆
      ({ω | δ ^ 2 / 2 ≤ ∫ s in Ioo (0 : ℝ) T, ‖h_N N s.toNNReal ω - h s.toNNReal ω‖ ^ 2} ∪
      {ω | ω ∉ G}) ∪ {ω | ρ₁ ≤ M_N ω} := by
    intro ω hω; by_cases hωG : ω ∈ G
    · by_cases hE_le : δ ^ 2 / 2 ≤
          ∫ s in Ioo (0 : ℝ) T, ‖h_N N s.toNNReal ω - h s.toNNReal ω‖ ^ 2
      · exact Or.inl (Or.inl hE_le)
      · refine Or.inr ?_; push Not at hE_le
        have hτE_eq : τ_E ω = T.toNNReal :=
          firstHitTime_eq_of_sSup_lt (T := T.toNNReal) (M := δ ^ 2) (hE_cont ω).continuousOn <|
            (csSup_le (Set.Nonempty.image (fun t ↦ ‖E_N t ω‖) ⟨0, mem_Iic.mpr bot_le⟩) <| by
              rintro _ ⟨t, _, rfl⟩
              dsimp only [E_N]; rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hωG hnot,
                Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _)]
              exact setIntegral_mono_set (integrableOn_diff_sq hωG.1 hωG.2 (hN_meas ω) (hh_meas ω))
                (Eventually.of_forall fun _ ↦ sq_nonneg _)
                (ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr (Ioo_subset_Ioo_right
                  (min_le_right _ _))]; simp))).trans_lt (by nlinarith [sq_pos_of_pos hδ_pos])
        by_contra hlt_not; have hlt : M_N ω < ρ₁ := not_le.mp hlt_not
        have hlt1 : M_N ω < 1 := hlt.trans_le (min_le_right _ _)
        have hτ_hit_eq : τ_hit ω = T.toNNReal := by
          by_contra hne
          have hltT : τ_hit ω < T.toNNReal := lt_of_le_of_ne (firstHitTime_le _ _ _ _) hne
          rcases firstHitTime_mem_of_continuousOn (T := T.toNNReal) (M := 1)
              (X := fun t ω ↦ Y_N N t ω - Y t ω) (hD_cont ω).continuousOn with ⟨_, hge1⟩ | hEq
          · linarith [hge1.trans (le_csSup ((isCompact_Iic_nnreal _).image (hD_cont ω).norm
              ).bddAbove ⟨τ_hit ω, mem_Iic.mpr (le_min (firstHitTime_le _ _ _ _)
                (le_min le_rfl (hltT.le.trans_eq hτE_eq.symm))), rfl⟩)]
          · exact absurd hEq hltT.ne
        have hσ_eq : σ_stop ω = T.toNNReal := by simp [σ_stop, hτ_hit_eq, hτE_eq]
        have hdist_le : dist (pathRestrict T ⟨fun t ↦ Y_N N t ω, hYN_cont N ω⟩)
            (pathRestrict T ⟨fun t ↦ Y t ω, hY_cont ω⟩) ≤ M_N ω := by
          rw [ContinuousMap.dist_le (hM_nn ω)]; intro t
          simp only [pathRestrict_apply, ContinuousMap.coe_mk, dist_eq_norm]
          have ht_le : (t : ℝ).toNNReal ≤ T.toNNReal :=
            Real.toNNReal_le_iff_le_coe.mpr (t.2.2.trans (Real.le_coe_toNNReal T))
          exact le_csSup ((isCompact_Iic_nnreal _).image (hD_cont ω).norm).bddAbove
            ⟨(t : ℝ).toNNReal, mem_Iic.mpr (le_min ht_le (by rw [hσ_eq]; exact ht_le)), rfl⟩
        exact absurd ((hω : ρ ≤ _).trans hdist_le) (not_le.mpr (hlt.trans_le (min_le_left _ _)))
    · exact Or.inl (Or.inr hωG)
  have hmarkov : P {ω | ρ₁ ≤ M_N ω} ≤ ENNReal.ofReal (ε₀ / 4) := by
    obtain ⟨hM_int, hM_bd⟩ := hstep δ hδ_pos (hhN_prog N) hh_prog (hhN_ae N) hh_ae (hY_N N) hY
    have hset_eq : {ω | ρ₁ ≤ M_N ω} = {ω | ρ₁ ^ p ≤ M_N ω ^ p} := by
      ext ω; simp only [mem_ofPred_eq]
      exact ⟨fun hle ↦ Real.rpow_le_rpow hρ₁_pos.le hle hp_pos.le, fun hpow ↦ by
        have := Real.rpow_le_rpow (Real.rpow_nonneg hρ₁_pos.le p) hpow (by positivity : 0 ≤ 1 / p)
        rwa [← Real.rpow_mul hρ₁_pos.le, ← Real.rpow_mul (hM_nn ω),
          mul_one_div_cancel hp_pos.ne', Real.rpow_one, Real.rpow_one] at this⟩
    have hreal_le : P.real {ω | ρ₁ ≤ M_N ω} ≤ ε₀ / 4 := by
      rw [hset_eq]
      have h1 := (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω ↦
        Real.rpow_nonneg (hM_nn ω) p) hM_int (ρ₁ ^ p)).trans hM_bd
      rw [hδ_pow] at h1
      exact (le_div_iff₀' (Real.rpow_pos_of_pos hρ₁_pos p)).mpr h1 |>.trans_eq (by field_simp)
    rw [measureReal_def] at hreal_le
    exact (ENNReal.ofReal_toReal (measure_ne_top P _)).symm.le.trans
      (ENNReal.ofReal_le_ofReal hreal_le)
  have hGc_zero : P {ω | ω ∉ G} = 0 := ae_iff.mp ((hhN_ae N).and hh_ae)
  exact ((measure_mono hsub_set).trans ((measure_union_le _ _).trans (add_le_add
    ((measure_union_le _ _).trans (add_le_add (hN₀ N hN) (by rw [hGc_zero]))) hmarkov))).trans <|
    (show ENNReal.ofReal (ε₀ / 2) + 0 + ENNReal.ofReal (ε₀ / 4) ≤ ENNReal.ofReal ε₀ by
      rw [add_zero, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith)).trans
      (ENNReal.ofReal_le_of_le_toReal (min_le_left _ _))

/-- **Weak convergence of finite-horizon path laws** on `C([0, T], H)` for semilinear feedback
mild approximations `Y_N` converging to `Y` under $L^2((0, T); H)$ in-probability convergence of
feedback drifts `h_N → h`. -/
theorem tendsto_integral_bcf_pathLawOn_semilinearFeedback
    (F : BoundedContinuousFunction (C(Icc (0 : ℝ) T, H)) ℝ) :
    Tendsto (fun N : ℕ ↦ ∫ γ, F γ ∂(pathLawOn T P (Y_N N)
      (isSemilinearFeedbackMildSolutionOn_iff.mp (hY_N N)).2.2.1)) atTop
      (𝓝 (∫ γ, F γ ∂(pathLawOn T P Y
        (isSemilinearFeedbackMildSolutionOn_iff.mp hY).2.2.1))) := by
  have hY' := isSemilinearFeedbackMildSolutionOn_iff.mp hY
  have : IsProbabilityMeasure P := hY'.1.isProbabilityMeasure
  let γ_N : ℕ → Ω → C(Icc (0 : ℝ) T, H) := fun N ω ↦
    pathRestrict T ⟨fun t ↦ Y_N N t ω, (isSemilinearFeedbackMildSolutionOn_iff.mp (hY_N N)).2.2.1 ω⟩
  let γ_lim : Ω → C(Icc (0 : ℝ) T, H) := fun ω ↦ pathRestrict T ⟨fun t ↦ Y t ω, hY'.2.2.1 ω⟩
  have hm : ∀ (Z : ℝ≥0 → Ω → H) (_ : StronglyAdapted ℱ Z) (hZc : ∀ ω, Continuous (fun t ↦ Z t ω)),
      Measurable (fun ω ↦ pathRestrict T ⟨fun t ↦ Z t ω, hZc ω⟩) := fun Z hZa hZc ↦
    (measurable_pathRestrict T).comp (measurable_path_of_stronglyAdapted_hilbert b hZa hZc)
  have heq : ∀ (Z : ℝ≥0 → Ω → H) (hZa : StronglyAdapted ℱ Z)
      (hZc : ∀ ω, Continuous (fun t ↦ Z t ω)),
      ∫ γ, F γ ∂(pathLawOn T P Z hZc) = ∫ ω, F (pathRestrict T ⟨fun t ↦ Z t ω, hZc ω⟩) ∂P :=
    fun Z hZa hZc ↦ by
      rw [pathLawOn_def, pathLaw_def, Measure.map_map (measurable_pathRestrict T)
        (measurable_path_of_stronglyAdapted_hilbert b hZa hZc)]
      exact integral_map (hm Z hZa hZc).aemeasurable F.continuous.aestronglyMeasurable
  simp_rw [heq (Y_N _) (isSemilinearFeedbackMildSolutionOn_iff.mp (hY_N _)).2.1
    (isSemilinearFeedbackMildSolutionOn_iff.mp (hY_N _)).2.2.1, heq Y hY'.2.1 hY'.2.2.1]
  exact PaperLib.InformationTheory.tendsto_integral_bcf_of_tendsto_inProb P γ_N γ_lim
    (fun N ↦ hm (Y_N N) (isSemilinearFeedbackMildSolutionOn_iff.mp (hY_N N)).2.1 _)
    (hm Y hY'.2.1 hY'.2.2.1) (fun ε hε ↦ tendsto_inProb_semilinearFeedback hemb hT hMb hb_meas
      hb_grow hbL hσ_meas hσL hsymm hh_prog hh_ae hhN_prog hhN_ae hhN_tend hY hY_N hε) F

end GeneralHilbert

section TruncatedReactionDiffusion

variable {r : ℕ} {Ω : Type u} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {β : ℕ → ℝ≥0 → Ω → ℝ} [MeasurableSpace (RDL2Space r)] [BorelSpace (RDL2Space r)]
  (hr : 0 < r) {M_b L_b L_σ T : ℝ} (hT : 0 < T) (hMb : 0 ≤ M_b)
  {bDrift : ℝ → RDL2Space r → RDL2Space r}
  {σ : ℝ → RDL2Space r → (RDStateSpace r →L[ℝ] RDL2Space r)}
  (hb_meas : Measurable (Function.uncurry bDrift))
  (hb_grow : ∀ t > 0, ∀ x : RDL2Space r, ‖bDrift t x‖ ≤ M_b * (1 + ‖x‖))
  (hbL : IsGloballyLipschitzInState L_b bDrift)
  (hσ_meas : ∀ j : ℕ, Measurable (fun q : ℝ × RDL2Space r ↦ σ q.1 q.2 (rdSineLiftedBasis r hr j)))
  (hσL : IsGloballyLipschitzInState L_σ σ)
  (hsymm : ∀ t > 0, ∀ x : RDL2Space r,
    IsSymmetricOnBasis (rdSineBasis r hr) (rdSineLiftedBasis r hr) (σ t x))
  {x₀ : RDL2Space r} {h : ℝ≥0 → Ω → RDL2Space r}
  (hh_prog : IsStronglyProgressiveOn ℱ T.toNNReal h)
  (hh_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖h s.toNNReal ω‖ ^ 2) (Ioo 0 T) volume)
  {Y : ℝ≥0 → Ω → RDL2Space r} {Y_N : ℕ → ℝ≥0 → Ω → RDL2Space r}
  (hY : IsSemilinearFeedbackMildSolutionOn ℱ P β (rdSineBasis r hr) (rdSineEigenvalue r hr)
    (hasSpectralSummabilityGap_rdSineEigenvalue r hr).nonneg_at (rdSineLiftedBasis r hr)
    bDrift σ h x₀ T Y)
  (hY_N : ∀ N : ℕ, IsSemilinearFeedbackMildSolutionOn ℱ P β (rdSineBasis r hr)
    (rdSineEigenvalue r hr) (hasSpectralSummabilityGap_rdSineEigenvalue r hr).nonneg_at
    (rdSineLiftedBasis r hr) bDrift σ (rdTruncFeedback T N h) x₀ T (Y_N N))
include hT hMb hb_meas hb_grow hbL hσ_meas hσL hsymm hh_prog hh_ae

/-- **Convergence in probability on `C([0, T], RDL2Space r)`** for norm-truncated feedback
semilinear mild approximations `Y_N` converging to `Y` on `RDL2Space r`. -/
theorem tendsto_inProb_truncated_rdFeedback {ρ : ℝ} (hρ : 0 < ρ) :
    let hYN_cont : ∀ N ω, Continuous (fun t : ℝ≥0 ↦ Y_N N t ω) :=
      fun N ↦ (isSemilinearFeedbackMildSolutionOn_iff.mp (hY_N N)).2.2.1
    let hY_cont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ Y t ω) :=
      (isSemilinearFeedbackMildSolutionOn_iff.mp hY).2.2.1
    Tendsto (fun N : ℕ ↦ P {ω | ρ ≤ dist
      (pathRestrict T ⟨fun t ↦ Y_N N t ω, hYN_cont N ω⟩)
      (pathRestrict T ⟨fun t ↦ Y t ω, hY_cont ω⟩)}) atTop (𝓝 0) := by
  have hβ := (isSemilinearFeedbackMildSolutionOn_iff.mp hY).1
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  exact tendsto_inProb_semilinearFeedback (isSpectralEmbedding_rdSine r hr) hT hMb hb_meas hb_grow
    hbL hσ_meas hσL hsymm hh_prog hh_ae
    (fun N ↦ isStronglyProgressiveOn_rdTruncFeedback hT.le N hh_prog T.toNNReal)
    (fun N ↦ (integrable_rdTruncFeedback_sq (P := P) hT.le N hh_prog).1)
    (fun a ha ↦ trunc_energy_tendsto_zero hβ hT hh_prog hh_ae ha) hY hY_N hρ

/-- **Weak convergence of finite-horizon path laws** on `C([0, T], RDL2Space r)` for
norm-truncated feedback semilinear mild approximations `Y_N` converging to `Y`. -/
theorem tendsto_integral_bcf_pathLawOn_truncated_rdFeedback
    (F : BoundedContinuousFunction (C(Icc (0 : ℝ) T, RDL2Space r)) ℝ) :
    Tendsto (fun N : ℕ ↦ ∫ γ, F γ ∂(pathLawOn T P (Y_N N)
      (isSemilinearFeedbackMildSolutionOn_iff.mp (hY_N N)).2.2.1)) atTop
      (𝓝 (∫ γ, F γ ∂(pathLawOn T P Y
        (isSemilinearFeedbackMildSolutionOn_iff.mp hY).2.2.1))) := by
  have hβ := (isSemilinearFeedbackMildSolutionOn_iff.mp hY).1
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  exact tendsto_integral_bcf_pathLawOn_semilinearFeedback (isSpectralEmbedding_rdSine r hr) hT hMb
    hb_meas hb_grow hbL hσ_meas hσL hsymm hh_prog hh_ae
    (fun N ↦ isStronglyProgressiveOn_rdTruncFeedback hT.le N hh_prog T.toNNReal)
    (fun N ↦ (integrable_rdTruncFeedback_sq (P := P) hT.le N hh_prog).1)
    (fun a ha ↦ trunc_energy_tendsto_zero hβ hT hh_prog hh_ae ha) hY hY_N F

end TruncatedReactionDiffusion

end SemilinearFeedbackConvergence

/-! ### 4. Weak-Convergence KL Lower Semicontinuity and Duhamel Pushforward Invariance -/

section DuhamelKLLimitPassage

private lemma klDiv_le_liminf_of_tendsto_integral_bcf {E : Type*} [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ_n : ℕ → Measure E) (μ ν : Measure E)
    [∀ n, IsProbabilityMeasure (μ_n n)] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (htend : ∀ f : BoundedContinuousFunction E ℝ,
      Tendsto (fun n ↦ ∫ x, f x ∂(μ_n n)) atTop (𝓝 (∫ x, f x ∂μ))) :
    _root_.InformationTheory.klDiv μ ν ≤
      Filter.liminf (fun n ↦ _root_.InformationTheory.klDiv (μ_n n) ν) atTop := by
  set L : ℝ≥0∞ := Filter.liminf (fun n ↦ _root_.InformationTheory.klDiv (μ_n n) ν) atTop
  by_cases hL : L = ⊤
  · rw [hL]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  obtain ⟨φ, hφ_mono, hφ_lt⟩ := Filter.extraction_of_frequently_atTop
    (Filter.frequently_lt_of_liminf_lt (by isBoundedDefault)
      (ENNReal.lt_add_right hL (ENNReal.coe_pos.mpr hδ).ne'))
  have hB_eq : ENNReal.ofReal (L.toReal + (δ : ℝ)) = L + (δ : ℝ≥0∞) := by
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg δ.coe_nonneg, ENNReal.ofReal_toReal hL,
      ENNReal.ofReal_coe_nnreal]
  rw [← hB_eq]
  exact PaperLib.InformationTheory.klDiv_le_of_tendsto_integral_bcf (fun k ↦ μ_n (φ k)) μ ν
    (add_nonneg ENNReal.toReal_nonneg δ.coe_nonneg)
    (fun f ↦ (htend f).comp hφ_mono.tendsto_atTop) fun k ↦ (hφ_lt k).le.trans_eq hB_eq.symm

/-- **Weak-convergence KL lower semicontinuity and Duhamel pushforward invariance**: if `μ_N` on
`C([0, T], RDL2Space r)` converge weakly to the embedded $L^2$ path law of `Y`, then the Duhamel KL
divergence between `Y` and `X` on `C([0, T], RDStateSpace r)` is at most
`liminf_N klDiv (μ_N N) (pathLawOn T P (J_r ∘ X))`. -/
theorem klDiv_duhamel_le_liminf_of_tendsto_integral_bcf {r : ℕ} (hr : 0 < r) {Ω : Type u}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (T : ℝ) (y₀ : RDStateSpace r)
    {X Y : ℝ≥0 → Ω → RDStateSpace r}
    (hX_meas : ∀ t : ℝ≥0, StronglyMeasurable (X t))
    (hY_meas : ∀ t : ℝ≥0, StronglyMeasurable (Y t))
    (hX_diff : ∀ ω, Continuous (fun t : ℝ≥0 ↦ X t ω - rdHeatSemigroupMap r (t : ℝ) y₀))
    (hY_diff : ∀ ω, Continuous (fun t : ℝ≥0 ↦ Y t ω - rdHeatSemigroupMap r (t : ℝ) y₀))
    (hX_l2 : ∀ ω, Continuous (fun t : ℝ≥0 ↦ rdEmbedL2 r (X t ω)))
    (hY_l2 : ∀ ω, Continuous (fun t : ℝ≥0 ↦ rdEmbedL2 r (Y t ω)))
    (μ_N : ℕ → Measure (C(Icc (0 : ℝ) T, RDL2Space r))) [∀ N, IsProbabilityMeasure (μ_N N)]
    (htend : ∀ F : BoundedContinuousFunction (C(Icc (0 : ℝ) T, RDL2Space r)) ℝ,
      Tendsto (fun N : ℕ ↦ ∫ γ, F γ ∂(μ_N N)) atTop
        (𝓝 (∫ γ, F γ ∂(pathLawOn T P (fun t ω ↦ rdEmbedL2 r (Y t ω)) hY_l2)))) :
    _root_.InformationTheory.klDiv
      (pathLawOn T P (fun t ω ↦ Y t ω - rdHeatSemigroupMap r (t : ℝ) y₀) hY_diff)
      (pathLawOn T P (fun t ω ↦ X t ω - rdHeatSemigroupMap r (t : ℝ) y₀) hX_diff) ≤
      Filter.liminf (fun N : ℕ ↦ _root_.InformationTheory.klDiv (μ_N N)
        (pathLawOn T P (fun t ω ↦ rdEmbedL2 r (X t ω)) hX_l2)) atTop := by
  rw [klDiv_pathLawOn_duhamel_eq_rdEmbedL2 hr T P y₀ hX_meas hY_meas hX_diff hY_diff hX_l2 hY_l2]
  have := secondCountableTopology_of_hilbertBasis (rdSineBasis r hr)
  have := isProbabilityMeasure_pathLawOn_of_measurable (P := P) T hY_l2
    (measurable_path_rdEmbedL2 hr hY_meas hY_l2)
  have := isProbabilityMeasure_pathLawOn_of_measurable (P := P) T hX_l2
    (measurable_path_rdEmbedL2 hr hX_meas hX_l2)
  exact klDiv_le_liminf_of_tendsto_integral_bcf μ_N _ _ htend

/-- **Duhamel KL `liminf` bound from truncated-feedback $L^2$ approximations**: combines
`tendsto_integral_bcf_pathLawOn_truncated_rdFeedback` with weak lower semicontinuity of
`InformationTheory.klDiv` and Duhamel pushforward invariance. -/
theorem klDiv_duhamel_le_of_truncated_klDiv {r : ℕ} (hr : 0 < r) {Ω : Type u}
    [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ}
    [MeasurableSpace (RDL2Space r)] [BorelSpace (RDL2Space r)]
    {M_b L_b L_σ T : ℝ} (hT : 0 < T) (hMb : 0 ≤ M_b)
    {bDrift : ℝ → RDL2Space r → RDL2Space r}
    {σ : ℝ → RDL2Space r → (RDStateSpace r →L[ℝ] RDL2Space r)}
    (hb_meas : Measurable (Function.uncurry bDrift))
    (hb_grow : ∀ t > 0, ∀ x : RDL2Space r, ‖bDrift t x‖ ≤ M_b * (1 + ‖x‖))
    (hbL : IsGloballyLipschitzInState L_b bDrift)
    (hσ_meas : ∀ j : ℕ, Measurable (fun q : ℝ × RDL2Space r ↦ σ q.1 q.2 (rdSineLiftedBasis r hr j)))
    (hσL : IsGloballyLipschitzInState L_σ σ)
    (hsymm : ∀ t > 0, ∀ x : RDL2Space r,
      IsSymmetricOnBasis (rdSineBasis r hr) (rdSineLiftedBasis r hr) (σ t x))
    {y₀ : RDStateSpace r} {X Y : ℝ≥0 → Ω → RDStateSpace r} {h : ℝ≥0 → Ω → RDL2Space r}
    (hX_meas : ∀ t : ℝ≥0, StronglyMeasurable (X t))
    (hY_meas : ∀ t : ℝ≥0, StronglyMeasurable (Y t))
    (hX_diff : ∀ ω, Continuous (fun t : ℝ≥0 ↦ X t ω - rdHeatSemigroupMap r (t : ℝ) y₀))
    (hY_diff : ∀ ω, Continuous (fun t : ℝ≥0 ↦ Y t ω - rdHeatSemigroupMap r (t : ℝ) y₀))
    (hX_l2 : ∀ ω, Continuous (fun t : ℝ≥0 ↦ rdEmbedL2 r (X t ω)))
    (hh_prog : IsStronglyProgressiveOn ℱ T.toNNReal h)
    (hh_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖h s.toNNReal ω‖ ^ 2) (Ioo 0 T) volume)
    (hY : IsSemilinearFeedbackMildSolutionOn ℱ P β (rdSineBasis r hr) (rdSineEigenvalue r hr)
      (hasSpectralSummabilityGap_rdSineEigenvalue r hr).nonneg_at (rdSineLiftedBasis r hr)
      bDrift σ h (rdEmbedL2 r y₀) T (fun t ω ↦ rdEmbedL2 r (Y t ω)))
    {Y_N : ℕ → ℝ≥0 → Ω → RDL2Space r}
    (hY_N : ∀ N : ℕ, IsSemilinearFeedbackMildSolutionOn ℱ P β (rdSineBasis r hr)
      (rdSineEigenvalue r hr) (hasSpectralSummabilityGap_rdSineEigenvalue r hr).nonneg_at
      (rdSineLiftedBasis r hr) bDrift σ (rdTruncFeedback T N h) (rdEmbedL2 r y₀) T (Y_N N)) :
    _root_.InformationTheory.klDiv
      (pathLawOn T P (fun t ω ↦ Y t ω - rdHeatSemigroupMap r (t : ℝ) y₀) hY_diff)
      (pathLawOn T P (fun t ω ↦ X t ω - rdHeatSemigroupMap r (t : ℝ) y₀) hX_diff) ≤
      Filter.liminf (fun N : ℕ ↦
        _root_.InformationTheory.klDiv
          (pathLawOn T P (Y_N N) (isSemilinearFeedbackMildSolutionOn_iff.mp (hY_N N)).2.2.1)
          (pathLawOn T P (fun t ω ↦ rdEmbedL2 r (X t ω)) hX_l2)) atTop := by
  have hY' := isSemilinearFeedbackMildSolutionOn_iff.mp hY
  have : IsProbabilityMeasure P := hY'.1.isProbabilityMeasure
  have : ∀ N, IsProbabilityMeasure (pathLawOn T P (Y_N N)
      (isSemilinearFeedbackMildSolutionOn_iff.mp (hY_N N)).2.2.1) := fun N ↦
    isProbabilityMeasure_pathLawOn_of_measurable T _ (measurable_path_of_stronglyAdapted_hilbert
      (rdSineBasis r hr) (isSemilinearFeedbackMildSolutionOn_iff.mp (hY_N N)).2.1
      (isSemilinearFeedbackMildSolutionOn_iff.mp (hY_N N)).2.2.1)
  exact klDiv_duhamel_le_liminf_of_tendsto_integral_bcf hr T y₀ hX_meas hY_meas hX_diff hY_diff
    hX_l2 hY'.2.2.1 _ (fun F ↦ tendsto_integral_bcf_pathLawOn_truncated_rdFeedback hr hT hMb
      hb_meas hb_grow hbL hσ_meas hσL hsymm hh_prog hh_ae hY hY_N F)

end DuhamelKLLimitPassage

/-! ### 5. Unconditional Non-Degeneracy Witness -/

section Witness

private lemma witness_rdApproximation :
    let hr : 0 < 1 := zero_lt_one; let b := rdSineBasis 1 hr
    let ev := rdSineEigenvalue 1 hr
    let hev := (hasSpectralSummabilityGap_rdSineEigenvalue 1 hr).nonneg_at
    let e₀ := rdSineLiftedBasis 1 hr
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ) (P : @Measure Ω mΩ)
      (β : ℕ → ℝ≥0 → Ω → ℝ) (h Y : ℝ≥0 → Ω → RDL2Space 1) (Y_N : ℕ → ℝ≥0 → Ω → RDL2Space 1),
      @IsStronglyProgressiveOn Ω (RDL2Space 1) mΩ _ ℱ (1 : ℝ).toNNReal h ∧
      (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖h s.toNNReal ω‖ ^ 2) (Ioo 0 1) volume) ∧
      @IsSemilinearFeedbackMildSolutionOn Ω (RDL2Space 1) (RDStateSpace 1) mΩ _ _ _ _ _
        ℱ P β b ev hev e₀ 0 0 h 0 1 Y ∧
      (∀ N : ℕ, @IsSemilinearFeedbackMildSolutionOn Ω (RDL2Space 1) (RDStateSpace 1) mΩ _ _ _ _ _
        ℱ P β b ev hev e₀ 0 0 (rdTruncFeedback 1 N h) 0 1 (Y_N N)) ∧
      (∀ ω, h 0 ω ≠ 0) ∧ (∀ ω, Y_N 0 1 ω ≠ Y 1 ω) := by
  intro hr b ev hev e₀
  obtain ⟨Ω, mΩ, _, P, ℱ, β, hβ⟩ := exists_isNormalCylindricalBrownian ℕ
  let _ : MeasurableSpace Ω := mΩ
  let h : ℝ≥0 → Ω → RDL2Space 1 := fun _ _ ↦ (2 : ℝ) • b 0; let c₀ : ℝ := ev 0
  have hc₀_pos : 0 < c₀ := (hasSpectralSummabilityGap_rdSineEigenvalue 1 hr).pos_at 0
  let φ : ℝ≥0 → ℝ := fun t ↦ (2 : ℝ) * ((1 - Real.exp (-c₀ * (t : ℝ))) / c₀)
  have hφ_cont : Continuous φ := continuous_const.mul ((continuous_const.sub
    (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe))).div_const c₀)
  let Y : ℝ≥0 → Ω → RDL2Space 1 := fun t _ ↦ φ t • b 0
  let Y_N : ℕ → ℝ≥0 → Ω → RDL2Space 1 := fun N t ω ↦ if 2 ≤ N then Y t ω else 0
  have hnorm_h : ‖(2 : ℝ) • b 0‖ = 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), b.orthonormal.1 0, mul_one]
  have hsg_b0 : ∀ u : ℝ, 0 ≤ u → b.spectralSemigroupOp ev hev u ((2 : ℝ) • b 0) =
      (2 * Real.exp (-c₀ * u)) • b 0 := fun u hu ↦ by
    apply b.repr.injective; ext k
    rw [b.repr_spectralSemigroupOp, max_eq_left hu, map_smul, map_smul, lp.coeFn_smul,
      lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    by_cases hk : k = 0
    · subst hk; dsimp only [c₀]; ring
    · simp [b.repr_self, lp.single_apply, hk]
  have hint_b0 : ∀ t : ℝ≥0,
      ∫ s in Ioo (0 : ℝ) (t : ℝ), b.spectralSemigroupOp ev hev ((t : ℝ) - s) ((2 : ℝ) • b 0) =
        φ t • b 0 := fun t ↦ by
    rw [setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
      hsg_b0 ((t : ℝ) - s) (sub_nonneg.mpr hs.2.le), integral_smul_const,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le t.coe_nonneg,
      intervalIntegral.integral_const_mul]; congr 1
    have hsub := intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ Real.exp (-c₀ * x)) (t : ℝ)
      (a := 0) (b := (t : ℝ))
    have hmul := intervalIntegral.integral_comp_mul_left (fun x : ℝ ↦ Real.exp x)
      (neg_ne_zero.mpr hc₀_pos.ne') (a := (0 : ℝ)) (b := (t : ℝ))
    rw [sub_self, sub_zero] at hsub; rw [mul_zero, integral_exp, Real.exp_zero, smul_eq_mul] at hmul
    rw [hsub, hmul]; dsimp only [φ]; field_simp [hc₀_pos.ne']; ring
  refine ⟨Ω, mΩ, ℱ, P, β, h, Y, Y_N, isStronglyProgressiveOn_const ℱ _ _,
    Eventually.of_forall fun _ ↦ integrableOn_const (C := ‖(2 : ℝ) • b 0‖ ^ 2) (by simp),
    isSemilinearFeedbackMildSolutionOn_iff.mpr ⟨hβ, fun _ ↦ stronglyMeasurable_const,
      fun _ ↦ hφ_cont.smul continuous_const, 0, isMildStochasticConv_zero hβ b ev e₀ 0,
      fun t _ ↦ Eventually.of_forall fun _ ↦ by
        simp only [map_zero, zero_add, Pi.zero_apply, add_zero]; exact (hint_b0 t).symm⟩,
    fun N ↦ isSemilinearFeedbackMildSolutionOn_iff.mpr ⟨hβ,
      fun _ ↦ by dsimp [Y_N]; split_ifs <;> exact stronglyMeasurable_const,
      fun _ ↦ by dsimp [Y_N]; split_ifs; exacts [hφ_cont.smul continuous_const, continuous_const],
      0, isMildStochasticConv_zero hβ b ev e₀ 0, fun t ht ↦ Eventually.of_forall fun ω ↦ ?_⟩,
    fun _ h0 ↦ by have := congr_arg norm h0; simp [h, hnorm_h] at this,
    fun _ h0 ↦ by
      have h0' : (0 : RDL2Space 1) = φ 1 • b 0 := by simpa [Y_N, Y] using h0
      have h1 : φ 1 = 0 := by
        have h' := congr_arg norm h0'.symm
        rwa [norm_smul, b.orthonormal.1 0, mul_one, norm_zero, Real.norm_eq_abs, abs_eq_zero] at h'
      have hpos : 0 < φ 1 := mul_pos zero_lt_two (div_pos (sub_pos.mpr
        (Real.exp_lt_one_iff.mpr (by simp [hc₀_pos]))) hc₀_pos)
      linarith⟩
  by_cases hN2 : 2 ≤ N <;>
    simp only [Y_N, hN2, ↓reduceIte, map_zero, zero_add, Pi.zero_apply, add_zero]
  · rw [setIntegral_congr_fun measurableSet_Ioo
      (g := fun s ↦ b.spectralSemigroupOp ev hev ((t : ℝ) - s) ((2 : ℝ) • b 0)) fun s hs ↦ by
        rw [rdTruncFeedback_apply, ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨by
          rw [Real.coe_toNNReal s hs.1.le]; exact hs.2.le.trans ht,
          by rw [hnorm_h]; exact_mod_cast hN2⟩ hnot], hint_b0 t]
  · simp [rdTruncFeedback_apply, h, hnorm_h, hN2]

end Witness

end PaperLib.ProbabilityTheory

end
