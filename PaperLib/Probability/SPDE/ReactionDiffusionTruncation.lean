/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import PaperLib.Probability.SPDE.ReactionDiffusionLifting

import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.Metrizable.Urysohn
import PaperLib.InformationTheory.KullbackLeibler.WeakLowerSemicontinuity
import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.DirichletDuhamelFubini
import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.DirichletHeatSemigroup
import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.SingularMildBdg
import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.SingularMildKernel
import PaperLib.Probability.StochasticPartialDifferentialEquation.ConvolutionCompactness
import PaperLib.Probability.VariationalSPDE.CylindricalStop
import PaperLib.Probability.VariationalSPDE.CylindricalWiener

/-!
# KL Invariance, Truncation, and Simultaneous $L^2$ Mild Equations for Reaction–Diffusion SPDEs

Establishes named adaptedness and continuity accessors for feedback and unperturbed mild solutions,
general path-space measurability and finite/probability path-law lemmas in second-countable
regular spaces, pushforward invariance of `InformationTheory.klDiv` between the `RDStateSpace r`
Duhamel path laws and the `RDL2Space r` embedded path laws, bounded strongly progressive feedback
truncations `rdTruncFeedback`, shared linear-growth and global Lipschitz bounds for `rdL2Drift` and
`rdL2Diffusion`, and the simultaneous `[0, T]` $L^2$-mild equation for `[0, T]`-square-integrable
feedback solutions.

## Main definitions

- `PaperLib.ProbabilityTheory.rdTruncFeedback`

## Main results

- `PaperLib.ProbabilityTheory.IsFeedbackBurgersMildSolution.stronglyAdapted`,
  `PaperLib.ProbabilityTheory.IsFeedbackBurgersMildSolution.continuous_path`,
  `PaperLib.ProbabilityTheory.IsReactionDiffusionFeedbackSolution.stronglyAdapted`,
  `PaperLib.ProbabilityTheory.IsReactionDiffusionFeedbackSolution.continuous_rdEmbedL2`,
  `PaperLib.ProbabilityTheory.IsReactionDiffusionMildSolution.stronglyAdapted`,
  `PaperLib.ProbabilityTheory.IsReactionDiffusionMildSolution.continuous_rdEmbedL2`
- `PaperLib.ProbabilityTheory.measurable_path_of_stronglyAdapted`,
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_pathLaw`,
  `PaperLib.ProbabilityTheory.isFiniteMeasure_pathLawOn`,
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_pathLawOn`,
  `PaperLib.ProbabilityTheory.klDiv_duhamel_eq_klDiv_rdEmbedL2`
- `PaperLib.ProbabilityTheory.rdTruncFeedback_apply`,
  `PaperLib.ProbabilityTheory.norm_rdTruncFeedback_le`,
  `PaperLib.ProbabilityTheory.norm_rdTruncFeedback_le_norm`,
  `PaperLib.ProbabilityTheory.isStronglyProgressiveOn_rdTruncFeedback`,
  `PaperLib.ProbabilityTheory.integrable_rdTruncFeedback_sq`,
  `PaperLib.ProbabilityTheory.rdL2_lipschitz_growth_bounds`
- `PaperLib.ProbabilityTheory.feedbackMild_Icc_of_rat`,
  `PaperLib.ProbabilityTheory.rdEmbedL2_reactionDiffusionFeedbackSolution_ae_forall_Icc`

## References

- S. Cerrai, "Stochastic reaction-diffusion systems with multiplicative noise and non-Lipschitz
  reaction term", *Probability Theory and Related Fields* 125(2), 271–304 (2003),
  DOI `10.1007/s00440-002-0230-6`.
- G. Da Prato and J. Zabczyk, *Stochastic Equations in Infinite Dimensions*, 2nd ed., Cambridge
  University Press, 2014, DOI `10.1017/CBO9781107295513`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Accessors, Path Laws, and KL Divergence Invariance -/

section KLInvariance

/-- Strong adaptedness of any `IsFeedbackBurgersMildSolution`. -/
theorem IsFeedbackBurgersMildSolution.stronglyAdapted {Ω H H₀ : Type*}
    {mΩ : MeasurableSpace Ω} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ}
    {b : HilbertBasis ℕ ℝ H} {ev : ℕ → ℝ} {hev : ∀ k, 0 ≤ ev k} {e₀ : ℕ → H₀}
    {ϑ : ℝ} {bDrift FDrift : ℝ → H → H} {σ : ℝ → H → (H₀ →L[ℝ] H)}
    {h : ℝ≥0 → Ω → H} {x₀ : H} {Y : ℝ≥0 → Ω → H}
    (hY : IsFeedbackBurgersMildSolution ℱ P β b ev hev e₀ ϑ bDrift FDrift σ h x₀ Y) :
    StronglyAdapted ℱ Y :=
  (isFeedbackBurgersMildSolution_iff.mp hY).2.1

/-- Sample-path continuity of any `IsFeedbackBurgersMildSolution`. -/
theorem IsFeedbackBurgersMildSolution.continuous_path {Ω H H₀ : Type*}
    {mΩ : MeasurableSpace Ω} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ}
    {b : HilbertBasis ℕ ℝ H} {ev : ℕ → ℝ} {hev : ∀ k, 0 ≤ ev k} {e₀ : ℕ → H₀}
    {ϑ : ℝ} {bDrift FDrift : ℝ → H → H} {σ : ℝ → H → (H₀ →L[ℝ] H)}
    {h : ℝ≥0 → Ω → H} {x₀ : H} {Y : ℝ≥0 → Ω → H}
    (hY : IsFeedbackBurgersMildSolution ℱ P β b ev hev e₀ ϑ bDrift FDrift σ h x₀ Y)
    (ω : Ω) :
    Continuous (fun t : ℝ≥0 ↦ Y t ω) :=
  (isFeedbackBurgersMildSolution_iff.mp hY).2.2.1 ω

/-- Strong adaptedness of any `IsReactionDiffusionFeedbackSolution`. -/
theorem IsReactionDiffusionFeedbackSolution.stronglyAdapted {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {r : ℕ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : Fin r → ℕ → ℝ≥0 → Ω → ℝ}
    {f g : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    {fb : ℝ≥0 → Ω → RDStateSpace r} {x₀ : RDStateSpace r} {X : ℝ≥0 → Ω → RDStateSpace r}
    (h : IsReactionDiffusionFeedbackSolution ℱ P W f g fb x₀ X) :
    StronglyAdapted ℱ X :=
  (isReactionDiffusionFeedbackSolution_iff.mp h).2.1

/-- Sample-path continuity in `RDL2Space r` of `t ↦ rdEmbedL2 r (X t ω)` for any
`IsReactionDiffusionFeedbackSolution`. -/
theorem IsReactionDiffusionFeedbackSolution.continuous_rdEmbedL2 {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {r : ℕ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : Fin r → ℕ → ℝ≥0 → Ω → ℝ}
    {f g : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    {fb : ℝ≥0 → Ω → RDStateSpace r} {x₀ : RDStateSpace r} {X : ℝ≥0 → Ω → RDStateSpace r}
    (h : IsReactionDiffusionFeedbackSolution ℱ P W f g fb x₀ X) (ω : Ω) :
    Continuous (fun t : ℝ≥0 ↦ rdEmbedL2 r (X t ω)) :=
  (isReactionDiffusionFeedbackSolution_iff.mp h).2.2.1 ω

/-- Strong adaptedness of any unperturbed `IsReactionDiffusionMildSolution`. -/
theorem IsReactionDiffusionMildSolution.stronglyAdapted {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {r : ℕ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : Fin r → ℕ → ℝ≥0 → Ω → ℝ}
    {f g : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    {x₀ : RDStateSpace r} {X : ℝ≥0 → Ω → RDStateSpace r}
    (h : IsReactionDiffusionMildSolution ℱ P W f g x₀ X) :
    StronglyAdapted ℱ X :=
  IsReactionDiffusionFeedbackSolution.stronglyAdapted
    (isReactionDiffusionMildSolution_iff.mp h)

/-- Sample-path continuity in `RDL2Space r` of `t ↦ rdEmbedL2 r (X t ω)` for any unperturbed
`IsReactionDiffusionMildSolution`. -/
theorem IsReactionDiffusionMildSolution.continuous_rdEmbedL2 {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {r : ℕ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : Fin r → ℕ → ℝ≥0 → Ω → ℝ}
    {f g : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    {x₀ : RDStateSpace r} {X : ℝ≥0 → Ω → RDStateSpace r}
    (h : IsReactionDiffusionMildSolution ℱ P W f g x₀ X) (ω : Ω) :
    Continuous (fun t : ℝ≥0 ↦ rdEmbedL2 r (X t ω)) :=
  IsReactionDiffusionFeedbackSolution.continuous_rdEmbedL2
    (isReactionDiffusionMildSolution_iff.mp h) ω

private lemma isProbabilityMeasure_map_of_measurable {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → β} (hf : Measurable f) : IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- Measurability of the continuous-path map `ω ↦ (t ↦ X t ω)` into `C(ℝ≥0, S)` for any
strongly adapted continuous-path process in a second-countable regular space `S`. -/
theorem measurable_path_of_stronglyAdapted {S Ω : Type*}
    [TopologicalSpace S] [SecondCountableTopology S] [RegularSpace S]
    [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → S} (hX_ad : StronglyAdapted ℱ X)
    (hX_cont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ X t ω)) :
    Measurable (fun ω ↦ (⟨fun t ↦ X t ω, hX_cont ω⟩ : C(ℝ≥0, S))) := by
  have : TopologicalSpace.PseudoMetrizableSpace S :=
    TopologicalSpace.PseudoMetrizableSpace.of_regularSpace_secondCountableTopology S
  let _ : MeasurableSpace S := borel S
  have : BorelSpace S := ⟨rfl⟩
  rw [ContinuousMap.measurable_iff_eval]
  exact fun t ↦ ((hX_ad t).mono (ℱ.le t)).measurable

/-- The full continuous-path law `pathLaw P X hX_cont` on `C(ℝ≥0, S)` is a Borel probability
measure whenever `X` is strongly adapted under a probability measure `P` and `S` is
second-countable and regular. -/
theorem isProbabilityMeasure_pathLaw {S Ω : Type*}
    [TopologicalSpace S] [SecondCountableTopology S] [RegularSpace S]
    [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → S} (hX_ad : StronglyAdapted ℱ X)
    (hX_cont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ X t ω)) :
    IsProbabilityMeasure (pathLaw P X hX_cont) := by
  rw [pathLaw_def]
  exact isProbabilityMeasure_map_of_measurable (measurable_path_of_stronglyAdapted hX_ad hX_cont)

/-- The finite-horizon continuous-path law `pathLawOn T P X hX_cont` on `C(Icc 0 T, S)` is a
finite measure whenever `P` is finite. -/
theorem isFiniteMeasure_pathLawOn {S Ω : Type*} [TopologicalSpace S]
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] (T : ℝ)
    {X : ℝ≥0 → Ω → S} (hX_cont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ X t ω)) :
    IsFiniteMeasure (pathLawOn T P X hX_cont) := by
  have : IsFiniteMeasure (pathLaw P X hX_cont) := by
    rw [pathLaw_def]
    exact Measure.isFiniteMeasure_map _ _
  rw [pathLawOn_def]
  exact Measure.isFiniteMeasure_map _ _

/-- The finite-horizon continuous-path law `pathLawOn T P X hX_cont` on `C(Icc 0 T, S)` is a
Borel probability measure whenever `X` is strongly adapted under a probability measure `P` and
`S` is second-countable and regular. -/
theorem isProbabilityMeasure_pathLawOn {S Ω : Type*}
    [TopologicalSpace S] [SecondCountableTopology S] [RegularSpace S]
    [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (T : ℝ) {X : ℝ≥0 → Ω → S} (hX_ad : StronglyAdapted ℱ X)
    (hX_cont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ X t ω)) :
    IsProbabilityMeasure (pathLawOn T P X hX_cont) := by
  rw [pathLawOn_def]
  have : IsProbabilityMeasure (pathLaw P X hX_cont) :=
    isProbabilityMeasure_pathLaw hX_ad hX_cont
  exact isProbabilityMeasure_map_of_measurable (measurable_pathRestrict (S := S) T)

private noncomputable def rdDuhamelToL2Map {r : ℕ} (hr : 0 < r) (T : ℝ)
    (y₀ : RDStateSpace r) (γ : C(Icc (0 : ℝ) T, RDStateSpace r)) :
    C(Icc (0 : ℝ) T, RDL2Space r) :=
  ⟨fun t : Icc (0 : ℝ) T ↦ rdEmbedL2 r (γ t) + (rdSineBasis r hr).spectralSemigroupOp
      (rdSineEigenvalue r hr) (hasSpectralSummabilityGap_rdSineEigenvalue r hr).nonneg_at
      (t : ℝ) (rdEmbedL2 r y₀),
    ((rdEmbedL2 r).continuous.comp γ.continuous).add
      (((rdSineBasis r hr).continuous_spectralSemigroupOp_real_apply (rdSineEigenvalue r hr)
        (hasSpectralSummabilityGap_rdSineEigenvalue r hr).nonneg_at (rdEmbedL2 r y₀)).comp
        continuous_subtype_val)⟩

private lemma continuous_rdDuhamelToL2Map {r : ℕ} (hr : 0 < r) (T : ℝ) (y₀ : RDStateSpace r) :
    Continuous (rdDuhamelToL2Map hr T y₀) :=
  ContinuousMap.continuous_of_continuous_uncurry (rdDuhamelToL2Map hr T y₀)
    (((rdEmbedL2 r).continuous.comp continuous_eval).add
    (((rdSineBasis r hr).continuous_spectralSemigroupOp_real_apply (rdSineEigenvalue r hr)
      (hasSpectralSummabilityGap_rdSineEigenvalue r hr).nonneg_at (rdEmbedL2 r y₀)).comp
      (continuous_subtype_val.comp continuous_snd)))

private lemma injective_rdDuhamelToL2Map {r : ℕ} (hr : 0 < r) (T : ℝ) (y₀ : RDStateSpace r) :
    Function.Injective (rdDuhamelToL2Map hr T y₀) := fun γ₁ γ₂ hγ ↦ by
  ext1 t; exact injective_rdEmbedL2 (add_right_cancel (ContinuousMap.congr_fun hγ t))

private lemma measurable_path_rdEmbedL2 {r : ℕ} (hr : 0 < r) {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → RDStateSpace r} (hX_ad : StronglyAdapted ℱ X)
    (hX_cont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ rdEmbedL2 r (X t ω))) :
    Measurable (fun ω ↦ (⟨fun t ↦ rdEmbedL2 r (X t ω), hX_cont ω⟩ : C(ℝ≥0, RDL2Space r))) := by
  have : SecondCountableTopology (RDL2Space r) :=
    secondCountableTopology_of_hilbertBasis (rdSineBasis r hr)
  exact measurable_path_of_stronglyAdapted
    (fun t ↦ (rdEmbedL2 r).continuous.comp_stronglyMeasurable (hX_ad t)) hX_cont

private lemma measurable_path_duhamel {r : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {y₀ : RDStateSpace r} {X : ℝ≥0 → Ω → RDStateSpace r}
    (hX_ad : StronglyAdapted ℱ X)
    (hX_cont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ X t ω - rdHeatSemigroupMap r (t : ℝ) y₀)) :
    Measurable (fun ω ↦ (⟨fun t ↦ X t ω - rdHeatSemigroupMap r (t : ℝ) y₀, hX_cont ω⟩ :
      C(ℝ≥0, RDStateSpace r))) := by
  have : SecondCountableTopology (RDStateSpace r) := secondCountableTopology_rdStateSpace r
  exact measurable_path_of_stronglyAdapted
    (fun t ↦ (hX_ad t).sub stronglyMeasurable_const) hX_cont

private lemma pathLawOn_rdEmbedL2_eq_map {r : ℕ} (hr : 0 < r) (T : ℝ) (y₀ : RDStateSpace r)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} (P : Measure Ω)
    (Z : ℝ≥0 → Ω → RDStateSpace r) (hZ_ad : StronglyAdapted ℱ Z)
    (hZ_diff : ∀ ω, Continuous (fun t : ℝ≥0 ↦ Z t ω - rdHeatSemigroupMap r (t : ℝ) y₀))
    (hZ_l2 : ∀ ω, Continuous (fun t : ℝ≥0 ↦ rdEmbedL2 r (Z t ω))) :
    (pathLawOn T P (fun t ω ↦ Z t ω - rdHeatSemigroupMap r (t : ℝ) y₀) hZ_diff).map
      (rdDuhamelToL2Map hr T y₀) =
      pathLawOn T P (fun t ω ↦ rdEmbedL2 r (Z t ω)) hZ_l2 := by
  have : SecondCountableTopology (RDStateSpace r) := secondCountableTopology_rdStateSpace r
  have : SecondCountableTopology (RDL2Space r) :=
    secondCountableTopology_of_hilbertBasis (rdSineBasis r hr)
  rw [pathLawOn_def, pathLaw_def, pathLawOn_def, pathLaw_def,
    Measure.map_map (continuous_rdDuhamelToL2Map hr T y₀).measurable
      (measurable_pathRestrict T),
    Measure.map_map ((continuous_rdDuhamelToL2Map hr T y₀).measurable.comp
      (measurable_pathRestrict T)) (measurable_path_duhamel hZ_ad hZ_diff),
    Measure.map_map (measurable_pathRestrict T) (measurable_path_rdEmbedL2 hr hZ_ad hZ_l2)]
  congr 1; ext ω : 1; ext1 t
  simp only [Function.comp_apply, rdDuhamelToL2Map, pathRestrict_apply, ContinuousMap.coe_mk]
  rw [map_sub, Real.coe_toNNReal (t : ℝ) t.2.1, rdEmbedL2_rdHeatSemigroupMap_eq hr t.2.1 y₀,
    sub_add_cancel]

/-- **Pushforward invariance of Kullback–Leibler divergence** between the finite-horizon Duhamel
path laws on `C(Icc 0 T, RDStateSpace r)` and the embedded $L^2$ path laws on
`C(Icc 0 T, RDL2Space r)` for any two strongly adapted `RDStateSpace r`-valued processes `X` and
`Y` with continuous Duhamel and `rdEmbedL2`-embedded sample paths. -/
theorem klDiv_duhamel_eq_klDiv_rdEmbedL2 {r : ℕ} (hr : 0 < r)
    {Ω₁ Ω₂ : Type*} [mΩ₁ : MeasurableSpace Ω₁] [mΩ₂ : MeasurableSpace Ω₂]
    {ℱ₁ : Filtration ℝ≥0 mΩ₁} {ℱ₂ : Filtration ℝ≥0 mΩ₂}
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsFiniteMeasure P₁] [IsFiniteMeasure P₂]
    (T : ℝ) (y₀ : RDStateSpace r)
    {X : ℝ≥0 → Ω₁ → RDStateSpace r} {Y : ℝ≥0 → Ω₂ → RDStateSpace r}
    (hX_ad : StronglyAdapted ℱ₁ X) (hY_ad : StronglyAdapted ℱ₂ Y)
    (hX_duhamel : ∀ ω, Continuous fun t : ℝ≥0 ↦ X t ω - rdHeatSemigroupMap r (t : ℝ) y₀)
    (hY_duhamel : ∀ ω, Continuous fun t : ℝ≥0 ↦ Y t ω - rdHeatSemigroupMap r (t : ℝ) y₀)
    (hX_l2 : ∀ ω, Continuous fun t : ℝ≥0 ↦ rdEmbedL2 r (X t ω))
    (hY_l2 : ∀ ω, Continuous fun t : ℝ≥0 ↦ rdEmbedL2 r (Y t ω)) :
    _root_.InformationTheory.klDiv
      (pathLawOn T P₂ (fun t ω ↦ Y t ω - rdHeatSemigroupMap r (t : ℝ) y₀) hY_duhamel)
      (pathLawOn T P₁ (fun t ω ↦ X t ω - rdHeatSemigroupMap r (t : ℝ) y₀) hX_duhamel) =
    _root_.InformationTheory.klDiv
      (pathLawOn T P₂ (fun t ω ↦ rdEmbedL2 r (Y t ω)) hY_l2)
      (pathLawOn T P₁ (fun t ω ↦ rdEmbedL2 r (X t ω)) hX_l2) := by
  have : SecondCountableTopology (RDStateSpace r) := secondCountableTopology_rdStateSpace r
  have : SecondCountableTopology (RDL2Space r) :=
    secondCountableTopology_of_hilbertBasis (rdSineBasis r hr)
  have : IsFiniteMeasure
      (pathLawOn T P₂ (fun t ω ↦ Y t ω - rdHeatSemigroupMap r (t : ℝ) y₀) hY_duhamel) :=
    isFiniteMeasure_pathLawOn T hY_duhamel
  have : IsFiniteMeasure
      (pathLawOn T P₁ (fun t ω ↦ X t ω - rdHeatSemigroupMap r (t : ℝ) y₀) hX_duhamel) :=
    isFiniteMeasure_pathLawOn T hX_duhamel
  rw [← pathLawOn_rdEmbedL2_eq_map hr T y₀ P₂ Y hY_ad hY_duhamel hY_l2,
    ← pathLawOn_rdEmbedL2_eq_map hr T y₀ P₁ X hX_ad hX_duhamel hX_l2]
  exact (PaperLib.InformationTheory.klDiv_map_eq_of_continuous_injective_standardBorel
    (continuous_rdDuhamelToL2Map hr T y₀) (injective_rdDuhamelToL2Map hr T y₀)
    (pathLawOn T P₂ (fun t ω ↦ Y t ω - rdHeatSemigroupMap r (t : ℝ) y₀) hY_duhamel)
    (pathLawOn T P₁ (fun t ω ↦ X t ω - rdHeatSemigroupMap r (t : ℝ) y₀) hX_duhamel)).symm

end KLInvariance

/-! ### 2. Bounded Strongly Progressive Feedback Truncation -/

section Truncation

/-- Bounded truncation of a normed-group-valued process `h` on `[0, T]` at norm threshold `N`. -/
noncomputable def rdTruncFeedback {E Ω : Type*} [NormedAddCommGroup E] (T : ℝ) (N : ℕ)
    (h : ℝ≥0 → Ω → E) (s : ℝ≥0) (ω : Ω) : E :=
  if (s : ℝ) ≤ T ∧ ‖h s ω‖ ≤ (N : ℝ) then h s ω else 0

/-- Evaluation formula for `rdTruncFeedback`. -/
theorem rdTruncFeedback_apply {E Ω : Type*} [NormedAddCommGroup E] (T : ℝ) (N : ℕ)
    (h : ℝ≥0 → Ω → E) (s : ℝ≥0) (ω : Ω) :
    rdTruncFeedback T N h s ω = if (s : ℝ) ≤ T ∧ ‖h s ω‖ ≤ (N : ℝ) then h s ω else 0 := by
  rfl

/-- Uniform `N` norm bound for `rdTruncFeedback`. -/
theorem norm_rdTruncFeedback_le {E Ω : Type*} [NormedAddCommGroup E] (T : ℝ) (N : ℕ)
    (h : ℝ≥0 → Ω → E) (s : ℝ≥0) (ω : Ω) :
    ‖rdTruncFeedback T N h s ω‖ ≤ (N : ℝ) := by
  dsimp only [rdTruncFeedback]; split_ifs with hs <;> [exact hs.2; simp]

/-- Pointwise dominance `‖rdTruncFeedback T N h s ω‖ ≤ ‖h s ω‖`. -/
theorem norm_rdTruncFeedback_le_norm {E Ω : Type*} [NormedAddCommGroup E] (T : ℝ) (N : ℕ)
    (h : ℝ≥0 → Ω → E) (s : ℝ≥0) (ω : Ω) :
    ‖rdTruncFeedback T N h s ω‖ ≤ ‖h s ω‖ := by
  dsimp only [rdTruncFeedback]; split_ifs <;> [exact le_rfl; simp]

/-- Strong progressivity of `rdTruncFeedback T N h` on `[0, R]` for every horizon `R : ℝ≥0`,
whenever `h` is strongly progressive on `[0, T.toNNReal]` and `0 ≤ T`. -/
theorem isStronglyProgressiveOn_rdTruncFeedback {E Ω : Type*} [NormedAddCommGroup E]
    [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ} (hT : 0 ≤ T) (N : ℕ)
    {h : ℝ≥0 → Ω → E} (hh : IsStronglyProgressiveOn ℱ T.toNNReal h) :
    ∀ R : ℝ≥0, IsStronglyProgressiveOn ℱ R (rdTruncFeedback T N h) := by
  intro R t _
  let u : ℝ≥0 := min t T.toNNReal
  let mT : MeasurableSpace (Iic t × Ω) := Subtype.instMeasurableSpace.prod (ℱ t)
  let mU' : MeasurableSpace (Iic u × Ω) := Subtype.instMeasurableSpace.prod (ℱ t)
  have hhu : StronglyMeasurable[mU'] (fun p : Iic u × Ω ↦ h p.1.1 p.2) :=
    (hh u (min_le_right _ _)).mono (MeasurableSpace.prod_mono le_rfl (ℱ.mono (min_le_left _ _)))
  have hm_map : @Measurable (Iic t × Ω) (Iic u × Ω) mT mU'
      (fun p ↦ (⟨min p.1.1 u, min_le_right _ _⟩, p.2)) :=
    @Measurable.prodMk (Iic t × Ω) mT (Iic u) Ω Subtype.instMeasurableSpace (ℱ t) _ _
      (Measurable.subtype_mk (((@measurable_fst (Iic t) Ω Subtype.instMeasurableSpace
        (ℱ t)).subtype_val).min measurable_const))
      (@measurable_snd (Iic t) Ω Subtype.instMeasurableSpace (ℱ t))
  let g : Iic t × Ω → E := fun p ↦ h (min p.1.1 u) p.2
  have hg_sm : StronglyMeasurable[mT] g := hhu.comp_measurable hm_map
  let S : Set (Iic t × Ω) := {p | (p.1.1 : ℝ) ≤ T ∧ ‖g p‖ ≤ (N : ℝ)}
  have hS_meas : MeasurableSet[mT] S :=
    ((NNReal.continuous_coe.measurable.comp (@measurable_fst (Iic t) Ω Subtype.instMeasurableSpace
      (ℱ t)).subtype_val) measurableSet_Iic).inter (hg_sm.norm.measurable measurableSet_Iic)
  have heq : (fun p : Iic t × Ω ↦ rdTruncFeedback T N h p.1.1 p.2) =
      fun p ↦ if p ∈ S then g p else 0 := by
    ext p; have hcoe : (T.toNNReal : ℝ) = T := Real.coe_toNNReal T hT
    by_cases hpT : (p.1.1 : ℝ) ≤ T
    · have hmin : min p.1.1 u = p.1.1 :=
        min_eq_left (le_min p.1.2 (NNReal.coe_le_coe.mp (hpT.trans_eq hcoe.symm)))
      have hgp : g p = h p.1.1 p.2 := by dsimp only [g]; rw [hmin]
      dsimp only [rdTruncFeedback, S]
      by_cases hn : ‖h p.1.1 p.2‖ ≤ (N : ℝ) <;> simp [hpT, hgp, hn]
    · dsimp only [rdTruncFeedback, S]; simp [hpT]
  rw [heq]; exact StronglyMeasurable.ite hS_meas hg_sm stronglyMeasurable_const

/-- Sample-path and expected $L^2((0, T))$ integrability of `rdTruncFeedback T N h`. -/
theorem integrable_rdTruncFeedback_sq {E Ω : Type*} [NormedAddCommGroup E]
    [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    {T : ℝ} (hT : 0 ≤ T) (N : ℕ) {h : ℝ≥0 → Ω → E}
    (hh : IsStronglyProgressiveOn ℱ T.toNNReal h) :
    (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖rdTruncFeedback T N h s.toNNReal ω‖ ^ 2)
      (Ioo 0 T) volume) ∧
    Integrable (fun ω ↦ ∫ s in Ioo 0 T, ‖rdTruncFeedback T N h s.toNNReal ω‖ ^ 2) P := by
  have hN_prog := isStronglyProgressiveOn_rdTruncFeedback hT N hh T.toNNReal
  have hN_prod : Integrable (fun q : ℝ × Ω ↦ ‖rdTruncFeedback T N h q.1.toNNReal q.2‖ ^ 2)
      ((volume.restrict (Ioo 0 T)).prod P) :=
    (integrable_const ((N : ℝ) ^ 2)).mono'
      ((isStronglyProgressiveOn_aestronglyMeasurable_prod (P := P) hN_prog).1.norm.pow 2)
      (Eventually.of_forall fun q ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_rdTruncFeedback_le T N h _ _) 2)
  refine ⟨Eventually.of_forall fun ω ↦ (integrableOn_const (C := (N : ℝ) ^ 2)
      (hs := by simp)).mono' ((isStronglyProgressiveOn_aestronglyMeasurable_prod (P := P)
      hN_prog).2 ω |>.norm.pow 2) (Eventually.of_forall fun s ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_rdTruncFeedback_le T N h _ _) 2), ?_⟩
  simpa only [Function.comp_apply, Prod.swap_prod_mk] using hN_prod.swap.integral_prod_left

/-- Shared linear-growth and global state-Lipschitz regularity package for
`(rdL2Drift f, rdL2Diffusion g)` under dissipative polynomial-growth and global Lipschitz
reaction–diffusion hypotheses. -/
theorem rdL2_lipschitz_growth_bounds {r : ℕ}
    {f g h : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    {k : Fin r → ℝ → unitInterval → ℝ → ℝ} {C₂ C₃ C₄ : ℝ} {m : ℕ} {C₅ L : ℝ}
    (hdiss : IsDissipativePolyRDCoeffs f g h k C₂ C₃ C₄ m C₅)
    (hlip : IsGloballyLipschitzRDCoeffs f g L) :
    ∃ M_g : ℝ, 0 < M_g ∧ 0 ≤ Real.sqrt r * L ∧
      HasLinearGrowth M_g (rdL2Drift f) ∧
      HasLinearGrowth M_g (rdL2Diffusion g) ∧
      IsGloballyLipschitzInState (Real.sqrt r * L) (rdL2Drift f) ∧
      IsGloballyLipschitzInState (Real.sqrt r * L) (rdL2Diffusion g) := by
  have hL : 0 ≤ Real.sqrt r * L :=
    mul_nonneg (Real.sqrt_nonneg r) (isGloballyLipschitzRDCoeffs_iff.mp hlip).1
  obtain ⟨M_b, hMb_pos, hMb⟩ := hasLinearGrowth_rdL2Drift hdiss hlip
  refine ⟨max M_b (C₂ + 1), lt_of_lt_of_le hMb_pos (le_max_left _ _), hL,
    hasLinearGrowth_iff.mpr ⟨lt_of_lt_of_le hMb_pos (le_max_left _ _), fun t ht x ↦
      ((hasLinearGrowth_iff.mp hMb).2 t ht x).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩,
    hasLinearGrowth_iff.mpr ⟨lt_of_lt_of_le hMb_pos (le_max_left _ _), fun t ht x ↦
      ((hasLinearGrowth_iff.mp (hasLinearGrowth_rdL2Diffusion hdiss)).2 t ht x).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩,
    isGloballyLipschitzInState_rdL2Drift hdiss hlip,
    isGloballyLipschitzInState_rdL2Diffusion hdiss hlip⟩

end Truncation

/-! ### 3. Simultaneous `[0, T]` $L^2$-Mild Equation for $L^2$-Integrable Feedback -/

section L2FeedbackMildEquation

private lemma rdSineEigenvalue_rdIndexEquiv {r : ℕ} (hr : 0 < r) (i : Fin r) (k : ℕ) :
    rdSineEigenvalue r hr (rdIndexEquiv r hr (i, k)) = dirichletEigenvalue k := by
  let proj01 : ℝ → unitInterval := Set.projIcc (0 : ℝ) 1 zero_le_one
  let x₀ : RDStateSpace r := WithLp.toLp 2 fun j : Fin r ↦
    if j = i then ⟨dirichletSineMode k, continuous_dirichletSineMode k⟩ else 0
  have hx₀ : rdEmbedL2 r x₀ = rdSineBasis r hr (rdIndexEquiv r hr (i, k)) := by
    apply Lp.ext; filter_upwards [rdEmbedL2_ae_eq r x₀, rdSineBasis_ae_eq hr i k] with ξ h1 h2
    rw [h1, h2]; ext j; dsimp only [x₀]; by_cases hj : j = i <;> simp [hj]
  have h1 : ⟪rdEmbedL2 r (rdHeatSemigroupMap r 1 x₀),
      rdSineBasis r hr (rdIndexEquiv r hr (i, k))⟫_ℝ =
      Real.exp (-rdSineEigenvalue r hr (rdIndexEquiv r hr (i, k))) := by
    rw [rdEmbedL2_rdHeatSemigroupMap_eq hr zero_le_one x₀, real_inner_comm,
      ← (rdSineBasis r hr).repr_apply_apply, (rdSineBasis r hr).repr_spectralSemigroupOp,
      hx₀, (rdSineBasis r hr).repr_self, lp.single_apply_self]; simp
  have h2 : ⟪rdEmbedL2 r (rdHeatSemigroupMap r 1 x₀),
      rdSineBasis r hr (rdIndexEquiv r hr (i, k))⟫_ℝ = Real.exp (-dirichletEigenvalue k) := by
    rw [inner_rdEmbedL2_rdSineBasis hr]
    have hpt : (fun ξ : ℝ ↦ (rdHeatSemigroupMap r 1 x₀).ofLp i (proj01 ξ) *
          dirichletSineMode k (proj01 ξ)) = fun ξ : ℝ ↦ (∫ η in Ioo (0 : ℝ) 1,
          dirichletHeatKernel 1 (proj01 ξ) (proj01 η) * dirichletSineMode k (proj01 η)) *
          dirichletSineMode k (proj01 ξ) := by
      ext ξ; rw [rdHeatSemigroupMap_apply, rdHeatSemigroup_def,
        ite_eq_left_iff.mpr fun h ↦ absurd zero_lt_one h]; dsimp only [x₀]; simp [proj01]
    have hker : ∀ ξ : ℝ, (∫ η in Ioo (0 : ℝ) 1, dirichletHeatKernel 1 (proj01 ξ) (proj01 η) *
        dirichletSineMode k (proj01 η)) =
        Real.exp (-dirichletEigenvalue k) * dirichletSineMode k (proj01 ξ) := fun ξ ↦ by
      rw [show (fun η : ℝ ↦ dirichletHeatKernel 1 (proj01 ξ) (proj01 η) *
          dirichletSineMode k (proj01 η)) = fun η ↦ dirichletSineMode k (proj01 η) *
          dirichletHeatKernel 1 (proj01 η) (proj01 ξ) from
        funext fun η ↦ by rw [mul_comm, dirichletHeatKernel_symm]]
      simpa [mul_one, proj01] using
        integral_dirichletSineMode_mul_heatKernel k zero_lt_one (proj01 ξ)
    change ∫ ξ in Ioo (0 : ℝ) 1, (rdHeatSemigroupMap r 1 x₀).ofLp i (proj01 ξ) *
        dirichletSineMode k (proj01 ξ) = _
    rw [hpt]; simp_rw [hker]
    calc ∫ ξ in Ioo (0 : ℝ) 1, Real.exp (-dirichletEigenvalue k) *
          dirichletSineMode k (proj01 ξ) * dirichletSineMode k (proj01 ξ)
        = Real.exp (-dirichletEigenvalue k) * ∫ ξ in Ioo (0 : ℝ) 1,
            dirichletSineMode k (proj01 ξ) * dirichletSineMode k (proj01 ξ) := by
          simp_rw [mul_assoc]; exact integral_const_mul _ _
      _ = Real.exp (-dirichletEigenvalue k) := by
          rw [show ∫ ξ in Ioo (0 : ℝ) 1, dirichletSineMode k (proj01 ξ) *
              dirichletSineMode k (proj01 ξ) = 1 from by
            simpa [proj01] using integral_dirichletSineMode_mul k k, mul_one]
  exact neg_inj.mp (Real.exp_injective (h1.symm.trans h2))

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
  have h1_int : ∫ _ in Ioo 0 a, (1 : ℝ) ^ (2 : ℝ) = a := by simp [ha]
  have h2_eq : ∫ s in Ioo 0 a, g s ^ (2 : ℝ) = ∫ s in Ioo 0 a, g s ^ 2 :=
    setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h2_nn : 0 ≤ ∫ s in Ioo 0 a, g s ^ 2 :=
    setIntegral_nonneg measurableSet_Ioo fun s _ ↦ sq_nonneg (g s)
  rw [h1_int, h2_eq] at hmul
  have hpow := pow_le_pow_left₀ (setIntegral_nonneg measurableSet_Ioo fun s _ ↦ hg_nn s)
    (by simpa only [one_mul] using hmul) 2
  have hsq : ∀ {x : ℝ}, 0 ≤ x → (x ^ (1 / 2 : ℝ)) ^ 2 = x := fun hx ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
  rw [mul_pow, hsq ha, hsq h2_nn] at hpow; exact hpow

private lemma norm_rdEmbedL2_coord_integral_le {r : ℕ} (u : RDStateSpace r) (i : Fin r) :
    (∫ η in Ioo (0 : ℝ) 1,
      |u.ofLp i (Set.projIcc (0 : ℝ) 1 zero_le_one η)|) ≤ ‖rdEmbedL2 r u‖ := by
  have hcont : Continuous (fun η : ℝ ↦ u.ofLp i (Set.projIcc (0 : ℝ) 1 zero_le_one η)) :=
    (u.ofLp i).continuous.comp (continuous_projIcc (h := zero_le_one))
  have hint2 : IntegrableOn (fun η : ℝ ↦
      |u.ofLp i (Set.projIcc (0 : ℝ) 1 zero_le_one η)| ^ 2) (Ioo (0 : ℝ) 1) volume :=
    (hcont.abs.pow 2).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hcs := cs_integral_Ioo_sq_le zero_le_one (fun η ↦ abs_nonneg _)
    hcont.abs.aestronglyMeasurable hint2
  rw [one_mul] at hcs
  have h_l2_sq : ∫ η in Ioo (0 : ℝ) 1,
      |u.ofLp i (Set.projIcc (0 : ℝ) 1 zero_le_one η)| ^ 2 ≤ ‖rdEmbedL2 r u‖ ^ 2 := by
    have heq_sq : ‖rdEmbedL2 r u‖ ^ 2 = ∫ η in Ioo (0 : ℝ) 1, ∑ j : Fin r,
          (u.ofLp j (Set.projIcc (0 : ℝ) 1 zero_le_one η)) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, integral_congr_ae (show (fun η ↦
          ⟪(rdEmbedL2 r u : ℝ → EuclideanSpace ℝ (Fin r)) η,
            (rdEmbedL2 r u : ℝ → EuclideanSpace ℝ (Fin r)) η⟫_ℝ) =ᵐ[
            volume.restrict (Icc (0 : ℝ) 1)] fun η ↦ ∑ j : Fin r,
              (u.ofLp j (Set.projIcc (0 : ℝ) 1 zero_le_one η)) ^ 2 by
            filter_upwards [rdEmbedL2_ae_eq r u] with η hη
            rw [hη, PiLp.inner_apply]; exact Finset.sum_congr rfl fun j _ ↦ by simp [sq]),
        setIntegral_congr_set Ioo_ae_eq_Icc.symm]
    rw [heq_sq]
    have hint_sum : IntegrableOn (fun η : ℝ ↦ ∑ j : Fin r,
        (u.ofLp j (Set.projIcc (0 : ℝ) 1 zero_le_one η)) ^ 2) (Ioo (0 : ℝ) 1) volume := by
      induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact ((((u.ofLp a).continuous.comp (continuous_projIcc (h := zero_le_one))).pow 2
          ).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self).add ih
    refine setIntegral_mono_on hint2 hint_sum measurableSet_Ioo fun η _ ↦ ?_
    rw [sq_abs]
    exact Finset.single_le_sum (f := fun j : Fin r ↦
      (u.ofLp j (Set.projIcc (0 : ℝ) 1 zero_le_one η)) ^ 2) (fun j _ ↦ sq_nonneg _)
      (Finset.mem_univ i)
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) (hcs.trans h_l2_sq)

private lemma integral_duhamel_dirichletSineMode_of_l2 {r : ℕ} {t : ℝ} (_ : 0 ≤ t)
    (i : Fin r) (k : ℕ) {X fb : ℝ → RDStateSpace r}
    (hX_m : AEStronglyMeasurable (fun s ↦ X s) (volume.restrict (Ioo 0 t)))
    (hfb_m : AEStronglyMeasurable (fun s ↦ fb s) (volume.restrict (Ioo 0 t)))
    {f : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    (hf_meas : Measurable (fun p : ℝ × unitInterval × EuclideanSpace ℝ (Fin r) ↦
      f i p.1 p.2.1 p.2.2))
    {C_f : ℝ} (hC_f : 0 ≤ C_f)
    (hf_bd : ∀ s ∈ Ioo 0 t, ∀ η : unitInterval, |rdNemytskiiEval f s (X s) i η| ≤ C_f)
    (hfb_int : IntegrableOn (fun s ↦ ‖rdEmbedL2 r (fb s)‖) (Ioo 0 t) volume) :
    let G : ℝ → ℝ → ℝ := fun s η ↦
      rdNemytskiiEval f s (X s) i (Set.projIcc (0 : ℝ) 1 zero_le_one η) +
        (fb s).ofLp i (Set.projIcc (0 : ℝ) 1 zero_le_one η)
    IntegrableOn (fun ξ : ℝ ↦ (∫ s in Ioo 0 t, ∫ η in Ioo (0 : ℝ) 1,
        dirichletHeatKernel (t - s) (Set.projIcc (0 : ℝ) 1 zero_le_one ξ)
          (Set.projIcc (0 : ℝ) 1 zero_le_one η) * G s η) *
      dirichletSineMode k (Set.projIcc (0 : ℝ) 1 zero_le_one ξ)) (Ioo (0 : ℝ) 1) volume ∧
    (∫ ξ in Ioo (0 : ℝ) 1, (∫ s in Ioo 0 t, ∫ η in Ioo (0 : ℝ) 1,
        dirichletHeatKernel (t - s) (Set.projIcc (0 : ℝ) 1 zero_le_one ξ)
          (Set.projIcc (0 : ℝ) 1 zero_le_one η) * G s η) *
      dirichletSineMode k (Set.projIcc (0 : ℝ) 1 zero_le_one ξ)) =
      ∫ s in Ioo 0 t, Real.exp (-dirichletEigenvalue k * (t - s)) * (∫ η in Ioo (0 : ℝ) 1,
        G s η * dirichletSineMode k (Set.projIcc (0 : ℝ) 1 zero_le_one η)) := by
  intro G
  let proj01 : ℝ → unitInterval := Set.projIcc (0 : ℝ) 1 zero_le_one
  have hproj_c : Continuous proj01 := continuous_projIcc (h := zero_le_one)
  let μξ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let μs : Measure ℝ := volume.restrict (Ioo 0 t)
  let μη : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have hG_m : AEStronglyMeasurable (Function.uncurry G) (μs.prod μη) := by
    have hev_m : AEStronglyMeasurable (fun q : ℝ × ℝ ↦
        WithLp.toLp 2 fun j : Fin r ↦ (X q.1).ofLp j (proj01 q.2)) (μs.prod μη) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin r ↦ ℝ)).comp_aestronglyMeasurable
        ((aemeasurable_pi_iff.mpr fun j ↦ ((continuous_eval.comp ((PiLp.continuous_apply 2 _
          j).prodMap continuous_id)).comp_aestronglyMeasurable (hX_m.comp_fst.prodMk
          (hproj_c.measurable.comp measurable_snd).aestronglyMeasurable)).aemeasurable
          ).aestronglyMeasurable)
    have hf_m : AEStronglyMeasurable (fun q : ℝ × ℝ ↦
        rdNemytskiiEval f q.1 (X q.1) i (proj01 q.2)) (μs.prod μη) := by
      rw [show (fun q : ℝ × ℝ ↦ rdNemytskiiEval f q.1 (X q.1) i (proj01 q.2)) = fun q ↦
          f i q.1 (proj01 q.2) (WithLp.toLp 2 fun j : Fin r ↦ (X q.1).ofLp j (proj01 q.2)) from
        funext fun q ↦ rdNemytskiiEval_apply f q.1 (X q.1) i (proj01 q.2)]
      exact (hf_meas.comp_aemeasurable (measurable_fst.aemeasurable.prodMk
        ((hproj_c.measurable.comp measurable_snd).aemeasurable.prodMk
          hev_m.aemeasurable))).aestronglyMeasurable
    exact hf_m.add ((continuous_eval.comp ((PiLp.continuous_apply 2 _ i).prodMap continuous_id)
      ).comp_aestronglyMeasurable (hfb_m.comp_fst.prodMk
        (hproj_c.measurable.comp measurable_snd).aestronglyMeasurable))
  let K : ℝ × (ℝ × ℝ) → ℝ := fun q ↦
    (if 0 < t - q.2.1 then dirichletHeatKernel (t - q.2.1) (proj01 q.1) (proj01 q.2.2) else 0) *
      G q.2.1 q.2.2 * dirichletSineMode k (proj01 q.1)
  have hK_meas : AEStronglyMeasurable K (μξ.prod (μs.prod μη)) :=
    ((measurable_dirichletHeatKernel_pos.comp ((measurable_const.sub measurable_snd.fst).prodMk
      ((hproj_c.measurable.comp measurable_fst).prodMk (hproj_c.measurable.comp
        measurable_snd.snd)))).aestronglyMeasurable.mul hG_m.comp_snd).mul
      (((continuous_dirichletSineMode k).comp hproj_c).measurable.comp
        measurable_fst).aestronglyMeasurable
  have hμ_mem : ∀ᵐ p ∂(μs.prod μη), p.1 ∈ Ioo 0 t ∧ p.2 ∈ Ioo (0 : ℝ) 1 := by
    dsimp only [μs, μη]; rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
  have hG_int_prod : Integrable (fun p : ℝ × ℝ ↦ Real.sqrt 2 * |G p.1 p.2|) (μs.prod μη) := by
    have hsm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ Real.sqrt 2 * |G p.1 p.2|) (μs.prod μη) :=
      aestronglyMeasurable_const.mul (continuous_abs.comp_aestronglyMeasurable hG_m)
    refine ⟨hsm, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hsm.aemeasurable.eNorm]
    have hpt : ∀ s ∈ Ioo 0 t, (∫⁻ η, ‖Real.sqrt 2 * |G s η|‖ₑ ∂μη) ≤
        ENNReal.ofReal (Real.sqrt 2 * (C_f + ‖rdEmbedL2 r (fb s)‖)) := fun s hs ↦ by
      have hfb_η : Integrable (fun η : ℝ ↦ |(fb s).ofLp i (proj01 η)|) μη :=
        (((fb s).ofLp i).continuous.comp hproj_c).abs.continuousOn.integrableOn_Icc.mono_set
          Ioo_subset_Icc_self
      have hint_s' : Integrable (fun η : ℝ ↦
          Real.sqrt 2 * C_f + Real.sqrt 2 * |(fb s).ofLp i (proj01 η)|) μη :=
        (integrableOn_const (hs := by simp)).add (hfb_η.const_mul (Real.sqrt 2))
      calc (∫⁻ η, ‖Real.sqrt 2 * |G s η|‖ₑ ∂μη)
          ≤ ∫⁻ η, ENNReal.ofReal
              (Real.sqrt 2 * C_f + Real.sqrt 2 * |(fb s).ofLp i (proj01 η)|) ∂μη :=
            lintegral_mono fun η ↦ by
              rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2), abs_abs]
              refine ENNReal.ofReal_le_ofReal ?_
              have hG_bd : |G s η| ≤ C_f + |(fb s).ofLp i (proj01 η)| :=
                (abs_add_le _ _).trans (add_le_add (hf_bd s hs (proj01 η)) le_rfl)
              nlinarith [Real.sqrt_nonneg 2]
        _ = ENNReal.ofReal (∫ η,
              (Real.sqrt 2 * C_f + Real.sqrt 2 * |(fb s).ofLp i (proj01 η)|) ∂μη) :=
            (ofReal_integral_eq_lintegral_ofReal hint_s'
              (Eventually.of_forall fun _ ↦ by positivity)).symm
        _ ≤ ENNReal.ofReal (Real.sqrt 2 * (C_f + ‖rdEmbedL2 r (fb s)‖)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [integral_add (integrableOn_const (hs := by simp))
              (hfb_η.const_mul (Real.sqrt 2))]
            simp_rw [integral_const_mul]
            have h2 := norm_rdEmbedL2_coord_integral_le (fb s) i
            dsimp only [μη] at *; have h1' : (∫ _ in Ioo (0 : ℝ) 1, C_f) = C_f := by simp
            rw [h1']; nlinarith [Real.sqrt_nonneg 2]
    have hdom : Integrable (fun s : ℝ ↦ Real.sqrt 2 * (C_f + ‖rdEmbedL2 r (fb s)‖)) μs :=
      ((integrableOn_const (hs := by simp)).add hfb_int).const_mul (Real.sqrt 2)
    exact (lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono hpt)).trans_lt
      ((lintegral_mono fun s ↦ by
        rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)).trans_lt
        hdom.hasFiniteIntegral)
  have hK_int : Integrable K (μξ.prod (μs.prod μη)) := by
    refine ⟨hK_meas, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod_symm _ hK_meas.aemeasurable.eNorm]
    have h_inner : ∀ᵐ p ∂(μs.prod μη),
        (∫⁻ ξ, ‖K (ξ, p)‖ₑ ∂μξ) ≤ ENNReal.ofReal (Real.sqrt 2 * |G p.1 p.2|) := by
      filter_upwards [hμ_mem] with p ⟨hs, _⟩
      have hts : 0 < t - p.1 := sub_pos.mpr hs.2
      have hnn_g : 0 ≤ Real.sqrt 2 * |G p.1 p.2| := mul_nonneg (Real.sqrt_nonneg 2) (abs_nonneg _)
      have hker_int : ∫ ξ in Ioo (0 : ℝ) 1,
          dirichletHeatKernel (t - p.1) (proj01 ξ) (proj01 p.2) ≤ 1 := by
        rw [show (fun ξ ↦ dirichletHeatKernel (t - p.1) (proj01 ξ) (proj01 p.2)) = fun ξ ↦
            dirichletHeatKernel (t - p.1) (proj01 p.2) (proj01 ξ) from
          funext fun ξ ↦ dirichletHeatKernel_symm _ _ _]
        exact integral_dirichletHeatKernel_le_one hts (proj01 p.2)
      have hk_int : Integrable (fun ξ ↦ dirichletHeatKernel (t - p.1) (proj01 ξ) (proj01 p.2) *
          (Real.sqrt 2 * |G p.1 p.2|)) μξ :=
        ((continuousOn_dirichletHeatKernel_Ioi.comp_continuous (continuous_const.prodMk
          (hproj_c.prodMk continuous_const)) fun _ ↦ ⟨hts, mem_univ _⟩).mul
          continuous_const).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      calc (∫⁻ ξ, ‖K (ξ, p)‖ₑ ∂μξ)
          ≤ ∫⁻ ξ, ENNReal.ofReal (dirichletHeatKernel (t - p.1) (proj01 ξ) (proj01 p.2) *
              (Real.sqrt 2 * |G p.1 p.2|)) ∂μξ :=
            lintegral_mono fun ξ ↦ by
              dsimp only [K]
              rw [ite_eq_left_iff.mpr fun h ↦ absurd hts h, Real.eNorm_eq_ofReal_abs,
                ENNReal.ofReal_le_ofReal_iff
                  (mul_nonneg (dirichletHeatKernel_nonneg hts _ _) hnn_g),
                abs_mul, abs_mul, abs_of_nonneg (dirichletHeatKernel_nonneg hts _ _)]
              have h1 := mul_le_mul_of_nonneg_left (abs_dirichletSineMode_le k (proj01 ξ))
                (abs_nonneg (G p.1 p.2))
              nlinarith [dirichletHeatKernel_nonneg hts (proj01 ξ) (proj01 p.2)]
        _ = ENNReal.ofReal (∫ ξ, dirichletHeatKernel (t - p.1) (proj01 ξ) (proj01 p.2) *
              (Real.sqrt 2 * |G p.1 p.2|) ∂μξ) :=
            (ofReal_integral_eq_lintegral_ofReal hk_int (Eventually.of_forall fun ξ ↦
              mul_nonneg (dirichletHeatKernel_nonneg hts _ _) hnn_g)).symm
        _ ≤ ENNReal.ofReal (Real.sqrt 2 * |G p.1 p.2|) := by
            refine ENNReal.ofReal_le_ofReal ?_
            change (∫ ξ in Ioo (0 : ℝ) 1, dirichletHeatKernel (t - p.1) (proj01 ξ) (proj01 p.2) *
              (Real.sqrt 2 * |G p.1 p.2|)) ≤ _
            rw [integral_mul_const]; exact mul_le_of_le_one_left hnn_g hker_int
    exact (lintegral_mono_ae h_inner).trans_lt ((lintegral_mono fun p ↦ by
      rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)).trans_lt
      hG_int_prod.hasFiniteIntegral)
  have hlhs_ae : (fun ξ : ℝ ↦ ∫ p, K (ξ, p) ∂(μs.prod μη)) =ᵐ[μξ] fun ξ ↦
      (∫ s in Ioo 0 t, ∫ η in Ioo (0 : ℝ) 1,
        dirichletHeatKernel (t - s) (proj01 ξ) (proj01 η) * G s η) *
        dirichletSineMode k (proj01 ξ) := by
    filter_upwards [hK_int.prod_right_ae] with ξ hξ
    rw [integral_prod _ hξ, ← integral_mul_const]
    refine setIntegral_congr_ae measurableSet_Ioo (Eventually.of_forall fun s hs ↦ ?_)
    rw [← integral_mul_const]
    exact setIntegral_congr_ae measurableSet_Ioo (Eventually.of_forall fun η _ ↦ by
      dsimp only [K]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (sub_pos.mpr hs.2) h])
  refine ⟨hK_int.integral_prod_left.congr hlhs_ae, ?_⟩
  rw [← integral_congr_ae hlhs_ae, integral_integral_swap hK_int]
  have hrhs_ae : (fun p : ℝ × ℝ ↦ ∫ ξ, K (ξ, p) ∂μξ) =ᵐ[μs.prod μη] fun p : ℝ × ℝ ↦
      Real.exp (-dirichletEigenvalue k * (t - p.1)) *
        (G p.1 p.2 * dirichletSineMode k (proj01 p.2)) := by
    filter_upwards [hμ_mem] with p ⟨hs, _⟩
    have hts : 0 < t - p.1 := sub_pos.mpr hs.2
    rw [show (fun ξ ↦ K (ξ, p)) = fun ξ ↦ G p.1 p.2 * (dirichletSineMode k (proj01 ξ) *
        dirichletHeatKernel (t - p.1) (proj01 ξ) (proj01 p.2)) from
      funext fun ξ ↦ by dsimp only [K]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hts h]; ring,
      integral_const_mul]
    dsimp only [μξ]; rw [integral_dirichletSineMode_mul_heatKernel k hts (proj01 p.2)]; ring
  rw [integral_congr_ae hrhs_ae, integral_prod _ (hK_int.swap.integral_prod_left.congr hrhs_ae)]
  exact integral_congr_ae (Eventually.of_forall fun s ↦ by dsimp only; exact integral_const_mul _ _)

private lemma integrableOn_norm_of_sq {r : ℕ} {T : ℝ} {f : ℝ → RDL2Space r}
    (hf_m : AEStronglyMeasurable f (volume.restrict (Ioo 0 T)))
    (hf_sq : IntegrableOn (fun s ↦ ‖f s‖ ^ 2) (Ioo 0 T) volume) :
    IntegrableOn (fun s ↦ ‖f s‖) (Ioo 0 T) volume :=
  ((integrableOn_const (C := (1 : ℝ)) (by simp)).add hf_sq).mono' hf_m.norm
    (Eventually.of_forall fun s ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _), Pi.add_apply]; nlinarith [sq_nonneg (‖f s‖ - 1)])

private lemma abs_f_le_linear_rd {r : ℕ}
    {f g h : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    {k : Fin r → ℝ → unitInterval → ℝ → ℝ} {C₂ C₃ C₄ : ℝ} {m : ℕ} {C₅ L : ℝ}
    (hdiss : IsDissipativePolyRDCoeffs f g h k C₂ C₃ C₄ m C₅)
    (hlip : IsGloballyLipschitzRDCoeffs f g L)
    {t : ℝ} (ht : 0 < t) (i : Fin r) (ξ : unitInterval) (v : EuclideanSpace ℝ (Fin r)) :
    |f i t ξ v| ≤ (C₃ + C₄) + L * ‖v‖ := by
  rcases isDissipativePolyRDCoeffs_iff.mp hdiss with
    ⟨_, _, _, _, hm1, _, _, _, _, _, _, _, _, hdecomp, hh_bd, hk_bd, _⟩
  have h0 : |f i t ξ 0| ≤ C₃ + C₄ := by
    rw [hdecomp i t ξ 0]
    exact (abs_add_le _ _).trans (add_le_add
      (by simpa only [WithLp.ofLp_zero, Pi.zero_apply, norm_zero, add_zero, mul_one] using
        hh_bd i t ξ 0 ht)
      (by simpa only [WithLp.ofLp_zero, Pi.zero_apply, norm_zero, zero_pow (by omega : m ≠ 0),
        add_zero, mul_one] using hk_bd i t ξ 0 ht))
  have hdiff := ((isGloballyLipschitzRDCoeffs_iff.mp hlip).2 i t ξ v 0 ht).1
  rw [sub_zero] at hdiff
  linarith [show |f i t ξ v| ≤ |f i t ξ v - f i t ξ 0| + |f i t ξ 0| from by
    simpa [sub_add_cancel] using abs_add_le (f i t ξ v - f i t ξ 0) (f i t ξ 0)]

private lemma measurable_f_rd {r : ℕ}
    {f g h : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    {k : Fin r → ℝ → unitInterval → ℝ → ℝ} {C₂ C₃ C₄ : ℝ} {m : ℕ} {C₅ : ℝ}
    (hdiss : IsDissipativePolyRDCoeffs f g h k C₂ C₃ C₄ m C₅) (i : Fin r) :
    Measurable (fun p : ℝ × unitInterval × EuclideanSpace ℝ (Fin r) ↦ f i p.1 p.2.1 p.2.2) := by
  rcases isDissipativePolyRDCoeffs_iff.mp hdiss with
    ⟨_, _, _, _, _, _, hh_m, hk_m, _, _, _, _, _, hdecomp, _⟩
  rw [show (fun p : ℝ × unitInterval × EuclideanSpace ℝ (Fin r) ↦ f i p.1 p.2.1 p.2.2) = fun p ↦
      h i p.1 p.2.1 p.2.2 + k i p.1 p.2.1 (p.2.2.ofLp i) from
    funext fun p ↦ hdecomp i p.1 p.2.1 p.2.2]
  exact (hh_m i).add ((hk_m i).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd
    |>.prodMk ((PiLp.continuous_apply 2 (fun _ : Fin r ↦ ℝ) i).measurable.comp
      (measurable_snd.comp measurable_snd)))))

private lemma rdEmbedL2_reactionDiffusionFeedbackSolution_at {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {r : ℕ}
    {f g h : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    {k : Fin r → ℝ → unitInterval → ℝ → ℝ} {C₂ C₃ C₄ : ℝ} {m : ℕ} {C₅ L : ℝ}
    (hdiss : IsDissipativePolyRDCoeffs f g h k C₂ C₃ C₄ m C₅)
    (hlip : IsGloballyLipschitzRDCoeffs f g L) {fb : ℝ≥0 → Ω → RDStateSpace r}
    {T : ℝ} (hT : 0 < T) (hfb_prog : IsStronglyProgressiveOn ℱ T.toNNReal fb)
    (hfb_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖rdEmbedL2 r (fb s.toNNReal ω)‖ ^ 2)
      (Ioo 0 T) volume) {y₀ : RDStateSpace r} {Y Γ : ℝ≥0 → Ω → RDStateSpace r}
    (hY_cont : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ Y t ω) (Ioi 0))
    (hY_bdd : ∀ ω (R : ℝ≥0), ∃ B : ℝ, ∀ t ≤ R, ‖Y t ω‖ ≤ B)
    (hmild : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, ∀ (i : Fin r) (ξ : unitInterval),
      (Y t ω).ofLp i ξ = rdHeatSemigroup r (t : ℝ) y₀ i ξ +
        (∫ s in Ioo (0 : ℝ) (t : ℝ), ∫ η in Ioo (0 : ℝ) 1,
          dirichletHeatKernel ((t : ℝ) - s) ξ (Set.projIcc (0 : ℝ) 1 zero_le_one η) *
            (rdNemytskiiEval f s (Y s.toNNReal ω) i (Set.projIcc (0 : ℝ) 1 zero_le_one η) +
              (fb s.toNNReal ω).ofLp i (Set.projIcc (0 : ℝ) 1 zero_le_one η))) +
        (Γ t ω).ofLp i ξ) :
    let hr := (isDissipativePolyRDCoeffs_iff.mp hdiss).left
    let hev := (hasSpectralSummabilityGap_rdSineEigenvalue r hr).nonneg_at
    ∀ t : ℝ≥0, (t : ℝ) ≤ T → ∀ᵐ ω ∂P, rdEmbedL2 r (Y t ω) =
      (rdSineBasis r hr).spectralSemigroupOp (rdSineEigenvalue r hr) hev (t : ℝ) (rdEmbedL2 r y₀) +
      (∫ s in Ioo (0 : ℝ) (t : ℝ), (rdSineBasis r hr).spectralSemigroupOp (rdSineEigenvalue r hr)
        hev ((t : ℝ) - s) (rdL2Drift f s (rdEmbedL2 r (Y s.toNNReal ω)) +
          rdEmbedL2 r (fb s.toNNReal ω))) + rdEmbedL2 r (Γ t ω) := by
  intro hr hev t htT; have _ := hT
  rcases isDissipativePolyRDCoeffs_iff.mp hdiss with
    ⟨_, _, hC3, hC4, _, _, _, _, _, hh_c, hk_c, _, _, hdecomp, _⟩
  have hl := isGloballyLipschitzRDCoeffs_iff.mp hlip
  have hfb_meas := (isStronglyProgressiveOn_aestronglyMeasurable_prod (P := P) hfb_prog).2
  filter_upwards [hmild t, hfb_ae] with ω hω hω_fb
  let proj01 : ℝ → unitInterval := Set.projIcc (0 : ℝ) 1 zero_le_one
  have hproj_c : Continuous proj01 := continuous_projIcc (h := zero_le_one)
  obtain ⟨B, hB⟩ := hY_bdd ω t; have hB0 : 0 ≤ B := (norm_nonneg (Y 0 ω)).trans (hB 0 bot_le)
  have hX_meas : AEStronglyMeasurable (fun s : ℝ ↦ Y s.toNNReal ω)
      (volume.restrict (Ioo 0 (t : ℝ))) :=
    ((hY_cont ω).comp continuous_real_toNNReal.continuousOn fun s hs ↦ by
      simpa [Real.coe_toNNReal s hs.1.le] using hs.1).aestronglyMeasurable measurableSet_Ioo
  have hfb_m_t := (hfb_meas ω).mono_set (Ioo_subset_Ioo_right htT)
  have hfb_l2_int := (integrableOn_norm_of_sq ((rdEmbedL2 r).continuous.comp_aestronglyMeasurable
    (hfb_meas ω)) hω_fb).mono_set (Ioo_subset_Ioo_right htT)
  have : SecondCountableTopology (RDL2Space r) :=
    secondCountableTopology_of_hilbertBasis (rdSineBasis r hr)
  let _ : MeasurableSpace (RDL2Space r) := borel (RDL2Space r)
  have _ : BorelSpace (RDL2Space r) := ⟨rfl⟩
  have hS_meas : AEStronglyMeasurable (fun s : ℝ ↦ (rdSineBasis r hr).spectralSemigroupOp
      (rdSineEigenvalue r hr) hev ((t : ℝ) - s)
      (rdL2Drift f s (rdEmbedL2 r (Y s.toNNReal ω)) + rdEmbedL2 r (fb s.toNNReal ω)))
      (volume.restrict (Ioo 0 (t : ℝ))) :=
    (continuous_spectralSemigroupOp_joint (rdSineBasis r hr) (rdSineEigenvalue r hr) hev
      ).comp_aestronglyMeasurable ((continuous_const.sub continuous_id).aestronglyMeasurable.prodMk
        (((measurable_uncurry_rdL2Drift hdiss hlip).comp_aemeasurable (aemeasurable_id.prodMk
          ((rdEmbedL2 r).continuous.measurable.comp_aemeasurable
            hX_meas.aemeasurable))).aestronglyMeasurable.add
          ((rdEmbedL2 r).continuous.comp_aestronglyMeasurable hfb_m_t)))
  obtain ⟨M_b, hMb_pos, hMb⟩ := hasLinearGrowth_rdL2Drift hdiss hlip
  have hS_int : IntegrableOn (fun s : ℝ ↦ (rdSineBasis r hr).spectralSemigroupOp
      (rdSineEigenvalue r hr) hev ((t : ℝ) - s)
      (rdL2Drift f s (rdEmbedL2 r (Y s.toNNReal ω)) + rdEmbedL2 r (fb s.toNNReal ω)))
      (Ioo 0 (t : ℝ)) volume :=
    ((integrableOn_const (C := M_b * (1 + B)) (hs := by simp)).add hfb_l2_int).mono' hS_meas
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦
        ((((rdSineBasis r hr).spectralSemigroupOp (rdSineEigenvalue r hr) hev ((t : ℝ) - s)
          ).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _)
          ((rdSineBasis r hr).norm_spectralSemigroupOp_le_one _ hev _))).trans
          ((norm_add_le _ _).trans (add_le_add_left (((hasLinearGrowth_iff.mp hMb).2 s hs.1 _
            ).trans (mul_le_mul_of_nonneg_left (add_le_add_right ((norm_rdEmbedL2_apply_le _).trans
              (hB s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2.le))) 1) hMb_pos.le)) _)))
  apply (rdSineBasis r hr).repr.injective; ext n
  obtain ⟨⟨i, k₀⟩, rfl⟩ := (rdIndexEquiv r hr).surjective n
  simp only [(rdSineBasis r hr).repr_apply_apply]
  conv_lhs => rw [real_inner_comm]
  conv_rhs => rw [real_inner_comm, inner_add_left, inner_add_left]
  rw [inner_rdEmbedL2_rdSineBasis hr, ← rdEmbedL2_rdHeatSemigroupMap_eq hr (NNReal.coe_nonneg t) y₀,
    inner_rdEmbedL2_rdSineBasis hr, inner_rdEmbedL2_rdSineBasis hr]
  have hcomm :=
    (innerSL ℝ (rdSineBasis r hr (rdIndexEquiv r hr (i, k₀)))).integral_comp_comm hS_int
  simp only [innerSL_apply_apply] at hcomm
  rw [← show (∫ s in Ioo (0 : ℝ) (t : ℝ), ⟪((rdSineBasis r hr).spectralSemigroupOp
      (rdSineEigenvalue r hr) hev ((t : ℝ) - s)) (rdL2Drift f s (rdEmbedL2 r (Y s.toNNReal ω)) +
      rdEmbedL2 r (fb s.toNNReal ω)), rdSineBasis r hr (rdIndexEquiv r hr (i, k₀))⟫_ℝ) =
      ⟪∫ s in Ioo (0 : ℝ) (t : ℝ), ((rdSineBasis r hr).spectralSemigroupOp (rdSineEigenvalue r hr)
        hev ((t : ℝ) - s)) (rdL2Drift f s (rdEmbedL2 r (Y s.toNNReal ω)) +
        rdEmbedL2 r (fb s.toNNReal ω)), rdSineBasis r hr (rdIndexEquiv r hr (i, k₀))⟫_ℝ from by
    simp_rw [real_inner_comm (_ : RDL2Space r) (rdSineBasis r hr _)] at hcomm ⊢; exact hcomm]
  have hlin : (fun ξ : ℝ ↦ (Y t ω).ofLp i (proj01 ξ) * dirichletSineMode k₀ (proj01 ξ)) =
      fun ξ : ℝ ↦ rdHeatSemigroup r (t : ℝ) y₀ i (proj01 ξ) * dirichletSineMode k₀ (proj01 ξ) +
        (∫ s in Ioo (0 : ℝ) (t : ℝ), ∫ η in Ioo (0 : ℝ) 1,
          dirichletHeatKernel ((t : ℝ) - s) (proj01 ξ) (proj01 η) *
            (rdNemytskiiEval f s (Y s.toNNReal ω) i (proj01 η) +
              (fb s.toNNReal ω).ofLp i (proj01 η))) * dirichletSineMode k₀ (proj01 ξ) +
        (Γ t ω).ofLp i (proj01 ξ) * dirichletSineMode k₀ (proj01 ξ) := by
    ext ξ; rw [hω i (proj01 ξ)]; dsimp only [proj01]; ring
  change (∫ ξ in Ioo (0 : ℝ) 1, (Y t ω).ofLp i (proj01 ξ) * dirichletSineMode k₀ (proj01 ξ)) =
    (∫ ξ in Ioo (0 : ℝ) 1,
      (rdHeatSemigroupMap r (t : ℝ) y₀).ofLp i (proj01 ξ) * dirichletSineMode k₀ (proj01 ξ)) + _ +
    (∫ ξ in Ioo (0 : ℝ) 1, (Γ t ω).ofLp i (proj01 ξ) * dirichletSineMode k₀ (proj01 ξ))
  rw [hlin]
  have hint_heat : IntegrableOn (fun ξ : ℝ ↦ rdHeatSemigroup r (t : ℝ) y₀ i (proj01 ξ) *
      dirichletSineMode k₀ (proj01 ξ)) (Ioo (0 : ℝ) 1) volume :=
    (((continuous_rdHeatSemigroup r (t : ℝ) y₀ i).mul (continuous_dirichletSineMode k₀)).comp
      hproj_c).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hint_Γ : IntegrableOn (fun ξ : ℝ ↦ (Γ t ω).ofLp i (proj01 ξ) *
      dirichletSineMode k₀ (proj01 ξ)) (Ioo (0 : ℝ) 1) volume :=
    ((((Γ t ω).ofLp i).continuous.mul (continuous_dirichletSineMode k₀)).comp
      hproj_c).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hf_bd : ∀ s ∈ Ioo 0 (t : ℝ), ∀ η : unitInterval,
      |rdNemytskiiEval f s (Y s.toNNReal ω) i η| ≤ (C₃ + C₄) + L * B := fun s hs η ↦ by
    rw [rdNemytskiiEval_apply]
    have h1 := abs_f_le_linear_rd hdiss hlip hs.1 i η
      (WithLp.toLp 2 fun j : Fin r ↦ (Y s.toNNReal ω).ofLp j η)
    have h2 := (norm_rdEvalVec_le (Y s.toNNReal ω) η).trans
      (hB s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2.le))
    linarith [mul_le_mul_of_nonneg_left h2 hl.1]
  obtain ⟨hint_du0, hdu_eq0⟩ := integral_duhamel_dirichletSineMode_of_l2 (NNReal.coe_nonneg t) i k₀
    hX_meas hfb_m_t (measurable_f_rd hdiss i)
    (add_nonneg (add_nonneg hC3.le hC4.le) (mul_nonneg hl.1 hB0)) hf_bd hfb_l2_int
  have hint_du : IntegrableOn (fun ξ : ℝ ↦
      (∫ s in Ioo 0 (t : ℝ), ∫ η in Ioo (0 : ℝ) 1,
        dirichletHeatKernel ((t : ℝ) - s) (proj01 ξ) (proj01 η) *
          (rdNemytskiiEval f s (Y s.toNNReal ω) i (proj01 η) +
            (fb s.toNNReal ω).ofLp i (proj01 η))) * dirichletSineMode k₀ (proj01 ξ))
      (Ioo (0 : ℝ) 1) volume := hint_du0
  have hdu_eq : (∫ ξ in Ioo (0 : ℝ) 1,
      (∫ s in Ioo 0 (t : ℝ), ∫ η in Ioo (0 : ℝ) 1,
        dirichletHeatKernel ((t : ℝ) - s) (proj01 ξ) (proj01 η) *
          (rdNemytskiiEval f s (Y s.toNNReal ω) i (proj01 η) +
            (fb s.toNNReal ω).ofLp i (proj01 η))) * dirichletSineMode k₀ (proj01 ξ)) =
      ∫ s in Ioo 0 (t : ℝ), Real.exp (-dirichletEigenvalue k₀ * ((t : ℝ) - s)) *
        ∫ η in Ioo (0 : ℝ) 1, (rdNemytskiiEval f s (Y s.toNNReal ω) i (proj01 η) +
          (fb s.toNNReal ω).ofLp i (proj01 η)) * dirichletSineMode k₀ (proj01 η) := hdu_eq0
  have hint_hdu : IntegrableOn (fun ξ : ℝ ↦
      rdHeatSemigroup r (t : ℝ) y₀ i (proj01 ξ) * dirichletSineMode k₀ (proj01 ξ) +
      (∫ s in Ioo 0 (t : ℝ), ∫ η in Ioo (0 : ℝ) 1,
        dirichletHeatKernel ((t : ℝ) - s) (proj01 ξ) (proj01 η) *
          (rdNemytskiiEval f s (Y s.toNNReal ω) i (proj01 η) +
            (fb s.toNNReal ω).ofLp i (proj01 η))) * dirichletSineMode k₀ (proj01 ξ))
      (Ioo (0 : ℝ) 1) volume := hint_heat.add hint_du
  rw [integral_add hint_hdu hint_Γ, integral_add hint_heat hint_du, hdu_eq]
  simp_rw [rdHeatSemigroupMap_apply]; congr 1; congr 1
  refine integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)
  dsimp only; have hts : 0 < (t : ℝ) - s := sub_pos.mpr hs.2
  rw [real_inner_comm (rdSineBasis r hr (rdIndexEquiv r hr (i, k₀))),
    ← (rdSineBasis r hr).repr_apply_apply, (rdSineBasis r hr).repr_spectralSemigroupOp,
    (rdSineBasis r hr).repr_apply_apply, real_inner_comm, max_eq_left hts.le,
    rdSineEigenvalue_rdIndexEquiv hr i k₀]
  congr 1; rw [inner_add_left, inner_rdL2Space_rdSineBasis hr, inner_rdEmbedL2_rdSineBasis hr]
  change _ = (∫ η in Ioo (0 : ℝ) 1,
    ((rdL2Drift f s (rdEmbedL2 r (Y s.toNNReal ω)) : ℝ → EuclideanSpace ℝ (Fin r)) η).ofLp i *
      dirichletSineMode k₀ (proj01 η)) +
    ∫ η in Ioo (0 : ℝ) 1, (fb s.toNNReal ω).ofLp i (proj01 η) * dirichletSineMode k₀ (proj01 η)
  have h_ae : (fun η : ℝ ↦
      ((rdL2Drift f s (rdEmbedL2 r (Y s.toNNReal ω)) : ℝ → EuclideanSpace ℝ (Fin r)) η).ofLp i *
        dirichletSineMode k₀ (proj01 η)) =ᶠ[ae (volume.restrict (Ioo (0 : ℝ) 1))]
      fun η : ℝ ↦ rdNemytskiiEval f s (Y s.toNNReal ω) i (proj01 η) *
        dirichletSineMode k₀ (proj01 η) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
      (rdL2Drift_rdEmbedL2_ae_eq hdiss hlip hs.1 (Y s.toNNReal ω))] with η hη
    rw [hη, WithLp.ofLp_toLp]
  rw [integral_congr_ae h_ae]
  have hf_cont : Continuous fun p : unitInterval × EuclideanSpace ℝ (Fin r) ↦ f i s p.1 p.2 := by
    rw [show (fun p : unitInterval × EuclideanSpace ℝ (Fin r) ↦ f i s p.1 p.2) = fun p ↦
        h i s p.1 p.2 + k i s p.1 (p.2.ofLp i) from funext fun p ↦ hdecomp i s p.1 p.2]
    exact (hh_c i s hs.1).add ((hk_c i s hs.1).comp
      (continuous_fst.prodMk ((PiLp.continuous_apply 2 (fun _ : Fin r ↦ ℝ) i).comp continuous_snd)))
  have hi1 : IntegrableOn (fun η : ℝ ↦ rdNemytskiiEval f s (Y s.toNNReal ω) i (proj01 η) *
      dirichletSineMode k₀ (proj01 η)) (Ioo (0 : ℝ) 1) volume :=
    (((continuous_rdNemytskiiEval hf_cont (Y s.toNNReal ω)).mul
      (continuous_dirichletSineMode k₀)).comp hproj_c).continuousOn.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hi2 : IntegrableOn (fun η : ℝ ↦ (fb s.toNNReal ω).ofLp i (proj01 η) *
      dirichletSineMode k₀ (proj01 η)) (Ioo (0 : ℝ) 1) volume :=
    ((((fb s.toNNReal ω).ofLp i).continuous.mul
      (continuous_dirichletSineMode k₀)).comp hproj_c).continuousOn.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  rw [← integral_add hi1 hi2]
  exact integral_congr_ae (Eventually.of_forall fun η ↦ by ring)

/-- Simultaneous `[0, T]` mild equation upgrade from countable rational times for spectral
feedback mild processes with `[0, T]`-square-integrable drift perturbations. -/
theorem feedbackMild_Icc_of_rat {H Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
    [MeasurableSpace Ω] {P : Measure Ω} (b : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ} {c η₀ : ℝ}
    (hgap : HasSpectralSummabilityGap ev c η₀) {M_g T : ℝ} (hM : 0 < M_g) (hT : 0 < T)
    {bDrift : ℝ → H → H} (hb_meas : Measurable (Function.uncurry bDrift))
    (hb : HasLinearGrowth M_g bDrift) {h : ℝ≥0 → Ω → H} {x₀ : H} {Y I_proc : ℝ≥0 → Ω → H}
    (hY_cont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ Y t ω))
    (hI_cont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ I_proc t ω))
    (hh_meas : ∀ ω, AEStronglyMeasurable (fun s : ℝ ↦ h s.toNNReal ω)
      (volume.restrict (Ioo 0 T)))
    (hh_ae_int : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖h s.toNNReal ω‖ ^ (2 : ℝ))
      (Ioo 0 T) volume)
    (hmild : ∀ t : ℝ≥0, (t : ℝ) ≤ T → ∀ᵐ ω ∂P,
      Y t ω = b.spectralSemigroupOp ev hgap.nonneg_at (t : ℝ) x₀ +
        (∫ s in Ioo (0 : ℝ) (t : ℝ), b.spectralSemigroupOp ev hgap.nonneg_at ((t : ℝ) - s)
          (bDrift s (Y s.toNNReal ω) + h s.toNNReal ω)) + I_proc t ω) :
    ∀ᵐ ω ∂P, ∀ t ∈ Icc (0 : ℝ) T,
      Y t.toNNReal ω = b.spectralSemigroupOp ev hgap.nonneg_at t x₀ +
        (∫ s in Ioo (0 : ℝ) t, b.spectralSemigroupOp ev hgap.nonneg_at (t - s)
          (bDrift s (Y s.toNNReal ω) + h s.toNNReal ω)) + I_proc t.toNNReal ω := by
  have : TopologicalSpace.SeparableSpace H := separableSpace_of_hilbertBasis b
  have hev := hgap.nonneg_at
  let Q := {r : ℚ // 0 ≤ (r : ℝ) ∧ (r : ℝ) ≤ T}
  have hQ : ∀ᵐ ω ∂P, ∀ q : Q, Y (q.1 : ℝ).toNNReal ω = b.spectralSemigroupOp ev hev (q.1 : ℝ) x₀ +
      (∫ s in Ioo (0 : ℝ) (q.1 : ℝ), b.spectralSemigroupOp ev hev ((q.1 : ℝ) - s)
        (bDrift s (Y s.toNNReal ω) + h s.toNNReal ω)) + I_proc (q.1 : ℝ).toNNReal ω :=
    ae_all_iff.mpr fun q ↦ by
      filter_upwards [hmild (q.1 : ℝ).toNNReal (by rw [Real.coe_toNNReal _ q.2.1]; exact q.2.2)]
        with ω hω; simpa only [Real.coe_toNNReal _ q.2.1] using hω
  have hT_coe : (T.toNNReal : ℝ) = T := Real.coe_toNNReal T hT.le
  filter_upwards [hQ, hmild T.toNNReal hT_coe.le, hh_ae_int] with ω hω hωT hω_h2
  let K := (fun u : ℝ≥0 ↦ ‖Y u ω‖) '' Iic T.toNNReal
  have hK_bdd : BddAbove K :=
    ((by rw [← Set.Icc_bot]; exact isCompact_Icc : IsCompact (Iic T.toNNReal)).image
      (hY_cont ω).norm).bddAbove
  have hbY_meas : AEStronglyMeasurable (fun s : ℝ ↦ bDrift s (Y s.toNNReal ω))
      (volume.restrict (Ioo 0 T)) :=
    (hb_meas.comp (measurable_id.prodMk
      ((hY_cont ω).measurable.comp continuous_real_toNNReal.measurable))).aestronglyMeasurable
  have hb_int2 : IntegrableOn (fun s : ℝ ↦ ‖bDrift s (Y s.toNNReal ω) + h s.toNNReal ω‖ ^ (2 : ℝ))
      (Ioo 0 T) volume := by
    have hb2 := (integrableOn_const (C := (M_g * (1 + sSup K)) ^ (2 : ℝ))
      (hs := by simp)).mono'
      ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2)).comp_aestronglyMeasurable
        hbY_meas.norm) ((ae_restrict_mem measurableSet_Ioo).mono
        fun s hs ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          exact Real.rpow_le_rpow (norm_nonneg _) (((hasLinearGrowth_iff.mp hb).2 s hs.1 _).trans
            (mul_le_mul_of_nonneg_left (add_le_add_right (le_csSup hK_bdd ⟨s.toNNReal,
              Real.toNNReal_le_iff_le_coe.mpr (hs.2.le.trans (Real.le_coe_toNNReal T)), rfl⟩) 1)
              hM.le)) (by norm_num))
    refine ((hb2.add hω_h2).const_mul ((2 : ℝ) ^ (2 : ℝ))).mono'
      ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2)).comp_aestronglyMeasurable
        (hbY_meas.add (hh_meas ω)).norm) (Eventually.of_forall fun s ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        dsimp only [Pi.add_apply]
        have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
        rw [h2, Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast]
        push_cast
        have htri := norm_add_le (bDrift s (Y s.toNNReal ω)) (h s.toNNReal ω)
        nlinarith [sq_nonneg (‖bDrift s (Y s.toNNReal ω)‖ - ‖h s.toNNReal ω‖),
          norm_nonneg (bDrift s (Y s.toNNReal ω)), norm_nonneg (h s.toNNReal ω),
          norm_nonneg (bDrift s (Y s.toNNReal ω) + h s.toNNReal ω)])
  have hRHS_cont : ContinuousOn (fun r : ℝ ↦ b.spectralSemigroupOp ev hev r x₀ +
        (∫ s in Ioo (0 : ℝ) r, b.spectralSemigroupOp ev hev (r - s)
          (bDrift s (Y s.toNNReal ω) + h s.toNNReal ω)) + I_proc r.toNNReal ω) (Icc 0 T) :=
    (((b.continuous_spectralSemigroupOp_real_apply ev hev x₀).continuousOn).add
      ((continuousOn_factorizationOp b hev hgap.tendsto_atTop (p := 2) (η := 1)
        (T := T) (lam := 0) (by norm_num) (by norm_num) le_rfl hT le_rfl
        (f := fun s ↦ bDrift s (Y s.toNNReal ω) + h s.toNNReal ω)
        (hbY_meas.add (hh_meas ω)) hb_int2).congr fun r _ ↦ by
          rw [factorizationOp_apply]; exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
            simp)).add ((hI_cont ω).comp continuous_real_toNNReal).continuousOn
  have hLHS_cont : ContinuousOn (fun r : ℝ ↦ Y r.toNNReal ω) (Icc 0 T) :=
    ((hY_cont ω).comp continuous_real_toNNReal).continuousOn
  intro t ht
  rcases eq_or_lt_of_le ht.2 with htT | ht_lt
  · rw [htT]; simpa [hT_coe] using hωT
  · choose q hq1 hq2 using fun n : ℕ ↦
      exists_rat_btwn (lt_min ht_lt (lt_add_of_pos_right t (by positivity : (0 : ℝ) < 1 / (n + 1))))
    have hq_mem : ∀ n, (q n : ℝ) ∈ Icc 0 T := fun n ↦
      ⟨ht.1.trans (hq1 n).le, (hq2 n).le.trans (min_le_left _ _)⟩
    have hq_within := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [add_zero, one_div] using
          tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
        (fun n ↦ (hq1 n).le) (fun n ↦ (hq2 n).le.trans (min_le_right _ _)))
      (Eventually.of_forall hq_mem)
    exact tendsto_nhds_unique ((hLHS_cont t ht).tendsto.comp hq_within)
      (((hRHS_cont t ht).tendsto.comp hq_within).congr fun n ↦ (hω ⟨q n, hq_mem n⟩).symm)

/-- **Simultaneous `[0, T]` $L^2$-mild equation** for a reaction–diffusion feedback solution `Y`
whose feedback drift `fb` is strongly progressive on `[0, T]` and has `[0, T]`-square-integrable
$L^2$-embedding almost surely. -/
theorem rdEmbedL2_reactionDiffusionFeedbackSolution_ae_forall_Icc {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {r : ℕ}
    {W : Fin r → ℕ → ℝ≥0 → Ω → ℝ}
    {f g h : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    {k : Fin r → ℝ → unitInterval → ℝ → ℝ} {C₂ C₃ C₄ : ℝ} {m : ℕ} {C₅ L : ℝ}
    (hdiss : IsDissipativePolyRDCoeffs f g h k C₂ C₃ C₄ m C₅)
    (hlip : IsGloballyLipschitzRDCoeffs f g L)
    {fb : ℝ≥0 → Ω → RDStateSpace r} {T : ℝ} (hT : 0 < T)
    (hfb_prog : IsStronglyProgressiveOn ℱ T.toNNReal fb)
    (hfb_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖rdEmbedL2 r (fb s.toNNReal ω)‖ ^ 2)
      (Ioo 0 T) volume)
    {y₀ : RDStateSpace r} {Y : ℝ≥0 → Ω → RDStateSpace r}
    (hY : IsReactionDiffusionFeedbackSolution ℱ P W f g fb y₀ Y) :
    let hr := (isDissipativePolyRDCoeffs_iff.mp hdiss).left
    let hev := (hasSpectralSummabilityGap_rdSineEigenvalue r hr).nonneg_at
    ∃ I_proc : ℝ≥0 → Ω → RDL2Space r,
      IsMildStochasticConv ℱ P (rdBrownianNat hr W) (rdSineBasis r hr)
        (rdSineEigenvalue r hr) (rdSineLiftedBasis r hr) 0
        (fun s ω ↦ rdL2Diffusion g (s : ℝ) (rdEmbedL2 r (Y s ω))) I_proc ∧
      ∀ᵐ ω ∂P, ∀ t ∈ Icc (0 : ℝ) T,
        rdEmbedL2 r (Y t.toNNReal ω) =
          (rdSineBasis r hr).spectralSemigroupOp (rdSineEigenvalue r hr) hev t (rdEmbedL2 r y₀) +
          (∫ s in Ioo (0 : ℝ) t,
            (rdSineBasis r hr).spectralSemigroupOp (rdSineEigenvalue r hr) hev (t - s)
              (rdL2Drift f s (rdEmbedL2 r (Y s.toNNReal ω)) +
                rdEmbedL2 r (fb s.toNNReal ω))) +
          I_proc t.toNNReal ω := by
  intro hr hev
  have hY' := isReactionDiffusionFeedbackSolution_iff.mp hY
  obtain ⟨G_proc, Γ, hG, hΓ, hmild⟩ := hY'.2.2.2.2.2.2
  have hconv := isMildStochasticConv_rdEmbedL2_of_rdMildConv hdiss hY'.1 hG hΓ
  refine ⟨fun t ω ↦ rdEmbedL2 r (Γ t ω), hconv, ?_⟩
  have hgap := hasSpectralSummabilityGap_rdSineEigenvalue r hr
  obtain ⟨M_b, hMb_pos, hMb⟩ := hasLinearGrowth_rdL2Drift hdiss hlip
  have : SecondCountableTopology (RDL2Space r) :=
    secondCountableTopology_of_hilbertBasis (rdSineBasis r hr)
  let _ : MeasurableSpace (RDL2Space r) := borel (RDL2Space r)
  have _ : BorelSpace (RDL2Space r) := ⟨rfl⟩
  exact feedbackMild_Icc_of_rat (rdSineBasis r hr) hgap hMb_pos hT
    (measurable_uncurry_rdL2Drift hdiss hlip) hMb (h := fun s ω ↦ rdEmbedL2 r (fb s ω))
    (x₀ := rdEmbedL2 r y₀) (Y := fun t ω ↦ rdEmbedL2 r (Y t ω))
    (I_proc := fun t ω ↦ rdEmbedL2 r (Γ t ω))
    (IsReactionDiffusionFeedbackSolution.continuous_rdEmbedL2 hY)
    (isMildStochasticConv_iff.mp hconv).2.1
    (fun ω ↦ (rdEmbedL2 r).continuous.comp_aestronglyMeasurable
      ((isStronglyProgressiveOn_aestronglyMeasurable_prod (P := P) hfb_prog).2 ω))
    (hfb_ae.mono fun ω hω ↦ hω.congr_fun (fun s _ ↦ by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]) measurableSet_Ioo)
    (rdEmbedL2_reactionDiffusionFeedbackSolution_at hdiss hlip hT hfb_prog hfb_ae
      hY'.2.2.2.1 hY'.2.2.2.2.2.1 hmild)

end L2FeedbackMildEquation

end PaperLib.ProbabilityTheory

end
