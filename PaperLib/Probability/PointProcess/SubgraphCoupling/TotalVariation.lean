module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.PointProcess.Poisson.Construction

import PaperLib.Probability.PointProcess.SubgraphCoupling.IntensitySubgraph
import PaperLib.Probability.PointProcess.SubgraphCoupling.OverlapCoupling
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Giry-Law Total Variation Stability and Affine Haar Mapping for Poisson Random Measures

This module derives intrinsic Giry-law total-variation stability bounds for Poisson random measures
from the three-component overlap coupling, proves `L¹`-density stability even for intensities of
infinite total mass, establishes an exact sharpness witness on `ℝ`, and proves Jacobian intensity
scaling for homogeneous Poisson random measures under invertible affine transformations of
finite-dimensional real normed spaces.

## Main declarations

- `TauCeti.Probability.etvDist_poissonLaw_le_two_mul_one_sub_expNeg`,
  `TauCeti.Probability.etvDist_poissonLaw_le_two_mul_add`,
  `TauCeti.Probability.etvDist_poissonLaw_le_two_mul_one_sub_expNeg_etvDist`,
  `TauCeti.Probability.etvDist_map_restrict_le_two_mul_one_sub_expNeg`,
  `TauCeti.Probability.tvDist_map_restrict_le_two_mul_one_sub_exp`,
  `TauCeti.Probability.abs_measureReal_restrict_preimage_sub_le`,
  `TauCeti.Probability.abs_measureReal_preimage_sub_le_tvDist_intensity`: intrinsic Giry-law
  total-variation and eventwise disparity bounds across arbitrary sigma-finite and finite
  intensities.
- `TauCeti.Probability.sigmaFinite_withDensity_ofReal`,
  `TauCeti.Probability.tvDist_poissonLaw_withDensity_ofReal_le`,
  `TauCeti.Probability.abs_measureReal_preimage_withDensity_ofReal_sub_le`: `L¹` density
  total-variation stability for real nonnegative densities with integrable difference.
- `TauCeti.Probability.etvDist_poissonLaw_restrict_Icc_zero_one`,
  `TauCeti.Probability.tvDist_poissonLaw_restrict_Icc_zero_one`: exact sharpness and non-vacuity
  witness on `ℝ`.
- `MeasureTheory.Measure.map_linearMap_add_smul_addHaar`,
  `MeasureTheory.Measure.map_continuousLinearEquiv_add_smul_addHaar`,
  `TauCeti.Probability.IsPoissonRandomMeasure.map_linearMap_add_smul_addHaar`,
  `TauCeti.Probability.IsPoissonRandomMeasure.map_continuousLinearEquiv_add_smul_addHaar`,
  `TauCeti.Probability.IsPoissonRandomMeasure.map_add_const_smul_addHaar`: invertible affine Haar
  intensity pushforward and translation invariance on finite-dimensional real normed spaces.
-/

public section

noncomputable section

open Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal

/-! ### Intrinsic Giry-law total-variation bounds and sharpness on `ℝ` -/

namespace TauCeti.Probability

section GiryTotalVariation

variable {X : Type*} [MeasurableSpace X]

private lemma sub_inf_univ_add_eq_etvDist {Λ₁ Λ₂ : Measure X} [IsFiniteMeasure Λ₁]
    [IsFiniteMeasure Λ₂] :
    (Λ₁ - (Λ₁ ⊓ Λ₂)) univ + (Λ₂ - (Λ₁ ⊓ Λ₂)) univ = etvDist Λ₁ Λ₂ := by
  simpa only [Measure.restrict_univ] using
    sub_inf_apply_add_eq_etvDist_restrict MeasurableSet.univ
      (measure_lt_top Λ₁ univ) (measure_lt_top Λ₂ univ)

private lemma add_sub_cancel_sigmaFinite (μ ν : Measure X) [SigmaFinite ν] :
    μ + ν - ν = μ := by
  rw [← sum_restrict_disjointed_spanningSets (μ + ν - ν) ν]
  nth_rw 2 [← sum_restrict_disjointed_spanningSets μ ν]
  refine congrArg Measure.sum (funext fun n ↦ ?_)
  have : IsFiniteMeasure (ν.restrict (disjointed (spanningSets ν) n)) :=
    isFiniteMeasure_restrict.mpr
      ((measure_mono (disjointed_subset _ _)).trans_lt (measure_spanningSets_lt_top ν n)).ne
  rw [Measure.restrict_sub_eq_restrict_sub_restrict (.disjointed (measurableSet_spanningSets ν) n),
    Measure.restrict_add, Measure.add_sub_cancel]

private lemma etvDist_map_le_two_mul_measure_ne {Ω Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Y] {P : Measure Ω} [IsProbabilityMeasure P] {ξ η : Ω → Y}
    (hξ : Measurable ξ) (hη : Measurable η) :
    etvDist (P.map ξ) (P.map η) ≤ 2 * P {ω | ξ ω ≠ η ω} := by
  have : IsProbabilityMeasure (P.map ξ) :=
    (Measure.isProbabilityMeasure_map_iff hξ.aemeasurable).mpr ‹_›
  have : IsProbabilityMeasure (P.map η) :=
    (Measure.isProbabilityMeasure_map_iff hη.aemeasurable).mpr ‹_›
  rw [etvDist_le_two_mul_iff (by simp)]
  intro E hE
  rw [Measure.map_apply hξ hE, Measure.map_apply hη hE]
  refine (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
  by_cases heq : ξ ω = η ω
  · exact Or.inl (by simpa [heq] using hω)
  · exact Or.inr heq

/-- **Intrinsic Giry-law total-variation bound (`poissonLaw`, exponential form)**: for any
sigma-finite measures `Λ₁, Λ₂ : Measure X`, the extended total variation distance between
`Λ₁.poissonLaw` and `Λ₂.poissonLaw` is at most
`2 * (1 - ENNReal.expNeg ((Λ₁ - (Λ₁ ⊓ Λ₂)) Set.univ + (Λ₂ - (Λ₁ ⊓ Λ₂)) Set.univ))`. -/
theorem etvDist_poissonLaw_le_two_mul_one_sub_expNeg (Λ₁ Λ₂ : Measure X)
    [SigmaFinite Λ₁] [SigmaFinite Λ₂] :
    etvDist Λ₁.poissonLaw Λ₂.poissonLaw ≤
      2 * (1 - (ENNReal.expNeg ((Λ₁ - (Λ₁ ⊓ Λ₂)) univ + (Λ₂ - (Λ₁ ⊓ Λ₂)) univ) : ℝ≥0∞)) := by
  rw [← (isPoissonRandomMeasure_poissonOverlapLeft Λ₁ Λ₂).map_eq_poissonLaw,
    ← (isPoissonRandomMeasure_poissonOverlapRight Λ₁ Λ₂).map_eq_poissonLaw]
  refine (etvDist_map_le_two_mul_measure_ne
    (isPoissonRandomMeasure_poissonOverlapLeft Λ₁ Λ₂).measurable
    (isPoissonRandomMeasure_poissonOverlapRight Λ₁ Λ₂).measurable).trans ?_
  gcongr
  simpa only [Measure.restrict_univ] using
    poissonOverlapSampleLaw_restrict_ne_le_one_sub_expNeg Λ₁ Λ₂ MeasurableSet.univ

/-- **Intrinsic Giry-law total-variation bound (`poissonLaw`, linear form)**. -/
theorem etvDist_poissonLaw_le_two_mul_add (Λ₁ Λ₂ : Measure X)
    [SigmaFinite Λ₁] [SigmaFinite Λ₂] :
    etvDist Λ₁.poissonLaw Λ₂.poissonLaw ≤
      2 * ((Λ₁ - (Λ₁ ⊓ Λ₂)) univ + (Λ₂ - (Λ₁ ⊓ Λ₂)) univ) :=
  (etvDist_poissonLaw_le_two_mul_one_sub_expNeg Λ₁ Λ₂).trans
    (by gcongr; exact ENNReal.one_sub_expNeg_le _)

/-- For finite intensity measures `Λ₁, Λ₂ : Measure X`,
`etvDist Λ₁.poissonLaw Λ₂.poissonLaw ≤ 2 * (1 - ENNReal.expNeg (etvDist Λ₁ Λ₂))`. -/
theorem etvDist_poissonLaw_le_two_mul_one_sub_expNeg_etvDist (Λ₁ Λ₂ : Measure X)
    [IsFiniteMeasure Λ₁] [IsFiniteMeasure Λ₂] :
    etvDist Λ₁.poissonLaw Λ₂.poissonLaw ≤ 2 * (1 - (ENNReal.expNeg (etvDist Λ₁ Λ₂) : ℝ≥0∞)) := by
  simpa only [sub_inf_univ_add_eq_etvDist] using
    etvDist_poissonLaw_le_two_mul_one_sub_expNeg Λ₁ Λ₂

/-- **Window-restricted Giry-law total-variation bound** between arbitrary sigma-finite Poisson
random measures on possibly distinct sample spaces. -/
theorem etvDist_map_restrict_le_two_mul_one_sub_expNeg
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {N₁ : Ω₁ → Measure X} {N₂ : Ω₂ → Measure X}
    {Λ₁ Λ₂ : Measure X} [SigmaFinite Λ₁] [SigmaFinite Λ₂]
    (h₁ : IsPoissonRandomMeasure P₁ N₁ Λ₁) (h₂ : IsPoissonRandomMeasure P₂ N₂ Λ₂)
    {W : Set X} (hW : MeasurableSet W) :
    etvDist (P₁.map fun ω₁ ↦ (N₁ ω₁).restrict W) (P₂.map fun ω₂ ↦ (N₂ ω₂).restrict W) ≤
      2 * (1 - (ENNReal.expNeg ((Λ₁ - (Λ₁ ⊓ Λ₂)) W + (Λ₂ - (Λ₁ ⊓ Λ₂)) W) : ℝ≥0∞)) := by
  have hM₁ := (isPoissonRandomMeasure_poissonOverlapLeft Λ₁ Λ₂).restrict hW
  have hM₂ := (isPoissonRandomMeasure_poissonOverlapRight Λ₁ Λ₂).restrict hW
  rw [((h₁.restrict hW).identDistrib hM₁).map_eq, ((h₂.restrict hW).identDistrib hM₂).map_eq]
  refine (etvDist_map_le_two_mul_measure_ne hM₁.measurable hM₂.measurable).trans ?_
  gcongr
  exact poissonOverlapSampleLaw_restrict_ne_le_one_sub_expNeg Λ₁ Λ₂ hW

private lemma toReal_one_sub_expNeg {x : ℝ≥0∞} (hx : x ≠ ∞) :
    (1 - (ENNReal.expNeg x : ℝ≥0∞)).toReal = 1 - Real.exp (-x.toReal) := by
  rw [(ENNReal.coe_toNNReal hx).symm, ENNReal.expNeg_coe,
    ENNReal.toReal_sub_of_le (ENNReal.coe_le_one_iff.mpr (by simp)) ENNReal.one_ne_top]
  simp [Real.coe_toNNReal _ (Real.exp_nonneg _)]

/-- Real-valued Giry-law total-variation bound on a window `W` when the residual mass sum on `W`
is finite. -/
theorem tvDist_map_restrict_le_two_mul_one_sub_exp
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {N₁ : Ω₁ → Measure X} {N₂ : Ω₂ → Measure X}
    {Λ₁ Λ₂ : Measure X} [SigmaFinite Λ₁] [SigmaFinite Λ₂]
    (h₁ : IsPoissonRandomMeasure P₁ N₁ Λ₁) (h₂ : IsPoissonRandomMeasure P₂ N₂ Λ₂)
    {W : Set X} (hW : MeasurableSet W)
    (hfin : (Λ₁ - (Λ₁ ⊓ Λ₂)) W + (Λ₂ - (Λ₁ ⊓ Λ₂)) W ≠ ∞) :
    tvDist (P₁.map fun ω₁ ↦ (N₁ ω₁).restrict W) (P₂.map fun ω₂ ↦ (N₂ ω₂).restrict W) ≤
      2 * (1 - Real.exp (-((Λ₁ - (Λ₁ ⊓ Λ₂)) W + (Λ₂ - (Λ₁ ⊓ Λ₂)) W).toReal)) := by
  have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self))
    (etvDist_map_restrict_le_two_mul_one_sub_expNeg h₁ h₂ hW)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat, toReal_one_sub_expNeg hfin, ← tvDist] at hle

/-- **Eventwise probability disparity bound** between arbitrary sigma-finite Poisson random
measures restricted to `W` for any Giry-measurable event `E : Set (Measure X)`. -/
theorem abs_measureReal_restrict_preimage_sub_le
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {N₁ : Ω₁ → Measure X} {N₂ : Ω₂ → Measure X}
    {Λ₁ Λ₂ : Measure X} [SigmaFinite Λ₁] [SigmaFinite Λ₂]
    (h₁ : IsPoissonRandomMeasure P₁ N₁ Λ₁) (h₂ : IsPoissonRandomMeasure P₂ N₂ Λ₂)
    {W : Set X} (hW : MeasurableSet W)
    (hfin : (Λ₁ - (Λ₁ ⊓ Λ₂)) W + (Λ₂ - (Λ₁ ⊓ Λ₂)) W ≠ ∞)
    {E : Set (Measure X)} (hE : MeasurableSet E) :
    |P₁.real ((fun ω₁ ↦ (N₁ ω₁).restrict W) ⁻¹' E) -
        P₂.real ((fun ω₂ ↦ (N₂ ω₂).restrict W) ⁻¹' E)| ≤
      1 - Real.exp (-((Λ₁ - (Λ₁ ⊓ Λ₂)) W + (Λ₂ - (Λ₁ ⊓ Λ₂)) W).toReal) := by
  let := h₁.isProbabilityMeasure
  let := h₂.isProbabilityMeasure
  have hm₁ := (h₁.restrict hW).measurable
  have hm₂ := (h₂.restrict hW).measurable
  have : IsProbabilityMeasure (P₁.map fun ω₁ ↦ (N₁ ω₁).restrict W) :=
    (Measure.isProbabilityMeasure_map_iff hm₁.aemeasurable).mpr ‹_›
  have : IsProbabilityMeasure (P₂.map fun ω₂ ↦ (N₂ ω₂).restrict W) :=
    (Measure.isProbabilityMeasure_map_iff hm₂.aemeasurable).mpr ‹_›
  have hc_ne : 1 - (ENNReal.expNeg ((Λ₁ - (Λ₁ ⊓ Λ₂)) W + (Λ₂ - (Λ₁ ⊓ Λ₂)) W) : ℝ≥0∞) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have h12 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, hc_ne⟩) <|
    (etvDist_le_two_mul_iff (by simp)).mp
      (etvDist_map_restrict_le_two_mul_one_sub_expNeg h₁ h₂ hW) E hE
  have hetv21 := etvDist_map_restrict_le_two_mul_one_sub_expNeg h₂ h₁ hW
  rw [inf_comm, add_comm ((Λ₂ - (Λ₁ ⊓ Λ₂)) W)] at hetv21
  have h21 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, hc_ne⟩) <|
    (etvDist_le_two_mul_iff (by simp)).mp hetv21 E hE
  rw [ENNReal.toReal_add (measure_ne_top _ _) hc_ne, toReal_one_sub_expNeg hfin,
    ← measureReal_def, ← measureReal_def,
    map_measureReal_apply hm₁ hE, map_measureReal_apply hm₂ hE] at h12
  rw [ENNReal.toReal_add (measure_ne_top _ _) hc_ne, toReal_one_sub_expNeg hfin,
    ← measureReal_def, ← measureReal_def,
    map_measureReal_apply hm₂ hE, map_measureReal_apply hm₁ hE] at h21
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Eventwise probability disparity bound for Poisson random measures with finite intensities
`Λ₁, Λ₂` in terms of `tvDist Λ₁ Λ₂`. -/
theorem abs_measureReal_preimage_sub_le_tvDist_intensity
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {N₁ : Ω₁ → Measure X} {N₂ : Ω₂ → Measure X}
    {Λ₁ Λ₂ : Measure X} [IsFiniteMeasure Λ₁] [IsFiniteMeasure Λ₂]
    (h₁ : IsPoissonRandomMeasure P₁ N₁ Λ₁) (h₂ : IsPoissonRandomMeasure P₂ N₂ Λ₂)
    {E : Set (Measure X)} (hE : MeasurableSet E) :
    |P₁.real (N₁ ⁻¹' E) - P₂.real (N₂ ⁻¹' E)| ≤ 1 - Real.exp (-tvDist Λ₁ Λ₂) ∧
      |P₁.real (N₁ ⁻¹' E) - P₂.real (N₂ ⁻¹' E)| ≤ tvDist Λ₁ Λ₂ := by
  have hfin : (Λ₁ - (Λ₁ ⊓ Λ₂)) univ + (Λ₂ - (Λ₁ ⊓ Λ₂)) univ ≠ ∞ := by
    rw [sub_inf_univ_add_eq_etvDist]; exact etvDist_ne_top Λ₁ Λ₂
  have hbound := abs_measureReal_restrict_preimage_sub_le h₁ h₂ MeasurableSet.univ hfin hE
  simp only [Measure.restrict_univ, sub_inf_univ_add_eq_etvDist] at hbound
  rw [← tvDist] at hbound
  exact ⟨hbound, hbound.trans (by linarith [Real.add_one_le_exp (-tvDist Λ₁ Λ₂)])⟩

private lemma withDensity_inf_eq (μ : Measure X) {f g : X → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    μ.withDensity f ⊓ μ.withDensity g = μ.withDensity (f ⊓ g) := by
  refine le_antisymm (Measure.le_iff.mpr fun A hA ↦ ?_)
    (le_inf (withDensity_mono (ae_of_all _ fun _ ↦ min_le_left _ _))
      (withDensity_mono (ae_of_all _ fun _ ↦ min_le_right _ _)))
  have hS : MeasurableSet {x | f x ≤ g x} := measurableSet_le hf hg
  rw [withDensity_apply _ hA, ← measure_inter_add_sdiff A hS]
  have h1 : (μ.withDensity f ⊓ μ.withDensity g) (A ∩ {x | f x ≤ g x}) ≤
      ∫⁻ x in A ∩ {x | f x ≤ g x}, (f ⊓ g) x ∂μ :=
    (Measure.measure_mono_left inf_le_left _).trans_eq <|
      (withDensity_apply f (hA.inter hS)).trans
        (setLIntegral_congr_fun (hA.inter hS) fun _ hx ↦ (inf_of_le_left hx.2).symm)
  have h2 : (μ.withDensity f ⊓ μ.withDensity g) (A \ {x | f x ≤ g x}) ≤
      ∫⁻ x in A \ {x | f x ≤ g x}, (f ⊓ g) x ∂μ :=
    (Measure.measure_mono_left inf_le_right _).trans_eq <|
      (withDensity_apply g (hA.diff hS)).trans
        (setLIntegral_congr_fun (hA.diff hS) fun _ hx ↦
          (inf_of_le_right (le_of_not_ge hx.2)).symm)
  refine (add_le_add h1 h2).trans_eq ?_
  rw [← withDensity_apply _ (hA.inter hS), ← withDensity_apply _ (hA.diff hS),
    measure_inter_add_sdiff A hS, withDensity_apply _ hA]

private lemma sub_inf_add_withDensity_apply (μ : Measure X)
    {f g : X → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    [SigmaFinite (μ.withDensity (f ⊓ g))] {W : Set X} (hW : MeasurableSet W) :
    (μ.withDensity f - (μ.withDensity f ⊓ μ.withDensity g)) W +
      (μ.withDensity g - (μ.withDensity f ⊓ μ.withDensity g)) W =
      ∫⁻ x in W, edist (f x) (g x) ∂μ := by
  have hm_min : Measurable (f ⊓ g) := hf.min hg
  have hsub : ∀ {u : X → ℝ≥0∞}, Measurable u → f ⊓ g ≤ u →
      μ.withDensity u - μ.withDensity (f ⊓ g) = μ.withDensity (u - (f ⊓ g)) := by
    intro u hu hle
    have hadd : μ.withDensity (u - (f ⊓ g)) + μ.withDensity (f ⊓ g) = μ.withDensity u := by
      rw [← withDensity_add_left (hu.sub hm_min)]
      exact withDensity_congr_ae (ae_of_all _ fun x ↦ tsub_add_cancel_of_le (hle x))
    nth_rw 1 [← hadd]; exact add_sub_cancel_sigmaFinite _ _
  rw [withDensity_inf_eq μ hf hg, hsub hf inf_le_left, hsub hg inf_le_right,
    ← add_apply, ← withDensity_add_left (hf.sub hm_min), withDensity_apply _ hW]
  refine setLIntegral_congr_fun hW fun x _ ↦ ?_
  change (f x - min (f x) (g x)) + (g x - min (f x) (g x)) = edist (f x) (g x)
  rw [ENNReal.edist_eq_max]
  rcases le_total (f x) (g x) with hfg | hgf
  · simp [min_eq_left hfg, tsub_eq_zero_of_le hfg]
  · simp [min_eq_right hgf, tsub_eq_zero_of_le hgf]

/-- Any measurable real density `f : X → ℝ` with respect to a sigma-finite measure `μ` induces a
sigma-finite measure `μ.withDensity (fun x ↦ ENNReal.ofReal (f x))`. -/
theorem sigmaFinite_withDensity_ofReal (μ : Measure X) [SigmaFinite μ]
    {f : X → ℝ} (hf : Measurable f) :
    SigmaFinite (μ.withDensity fun x ↦ ENNReal.ofReal (f x)) := by
  let e : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
  refine ⟨⟨{
    set := fun n ↦ spanningSets μ (e n).1 ∩ {x : X | f x ≤ ((e n).2 : ℝ)}
    set_mem := fun _ ↦ trivial
    finite := fun n ↦ by
      have hm : MeasurableSet (spanningSets μ (e n).1 ∩ {x : X | f x ≤ ((e n).2 : ℝ)}) :=
        (measurableSet_spanningSets μ (e n).1).inter (measurableSet_le hf measurable_const)
      rw [withDensity_apply _ hm]
      refine (setLIntegral_mono' hm fun _ hx ↦ ENNReal.ofReal_le_ofReal hx.2).trans_lt ?_
      rw [setLIntegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        ((measure_mono inter_subset_left).trans_lt (measure_spanningSets_lt_top μ _))
    spanning := by
      ext x; simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, mem_univ, iff_true]
      obtain ⟨k, hk⟩ := mem_iUnion.mp (iUnion_spanningSets μ ▸ mem_univ x)
      obtain ⟨m, hm⟩ := exists_nat_ge (f x)
      exact ⟨e.symm (k, m), by simpa only [Equiv.apply_symm_apply] using ⟨hk, hm⟩⟩ }⟩⟩

private lemma residual_univ_withDensity_ofReal_eq (μ : Measure X) [SigmaFinite μ]
    {f₁ f₂ : X → ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hf₁_nn : ∀ x, 0 ≤ f₁ x) (hf₂_nn : ∀ x, 0 ≤ f₂ x)
    (hint : Integrable (fun x ↦ f₁ x - f₂ x) μ) :
    ((μ.withDensity fun x ↦ ENNReal.ofReal (f₁ x)) -
        ((μ.withDensity fun x ↦ ENNReal.ofReal (f₁ x)) ⊓
          μ.withDensity fun x ↦ ENNReal.ofReal (f₂ x))) univ +
      ((μ.withDensity fun x ↦ ENNReal.ofReal (f₂ x)) -
        ((μ.withDensity fun x ↦ ENNReal.ofReal (f₁ x)) ⊓
          μ.withDensity fun x ↦ ENNReal.ofReal (f₂ x))) univ =
      ENNReal.ofReal (∫ x, |f₁ x - f₂ x| ∂μ) := by
  let g₁ : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (f₁ x)
  let g₂ : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (f₂ x)
  have : SigmaFinite (μ.withDensity g₁) := sigmaFinite_withDensity_ofReal μ hf₁
  have : SigmaFinite (μ.withDensity (g₁ ⊓ g₂)) :=
    Measure.sigmaFinite_of_le (μ.withDensity g₁)
      (withDensity_mono (ae_of_all _ fun x ↦ (inf_le_left : (g₁ ⊓ g₂) x ≤ g₁ x)))
  change (μ.withDensity g₁ - (μ.withDensity g₁ ⊓ μ.withDensity g₂)) univ +
      (μ.withDensity g₂ - (μ.withDensity g₁ ⊓ μ.withDensity g₂)) univ = _
  rw [sub_inf_add_withDensity_apply μ hf₁.ennreal_ofReal hf₂.ennreal_ofReal .univ,
    Measure.restrict_univ,
    lintegral_congr (g := fun x ↦ ENNReal.ofReal |f₁ x - f₂ x|) fun x ↦ by
      rw [ENNReal.ofReal_eq_coe_nnreal (hf₁_nn x), ENNReal.ofReal_eq_coe_nnreal (hf₂_nn x),
        ENNReal.edist_coe, edist_dist, NNReal.dist_eq]; rfl,
    ← ofReal_integral_eq_lintegral_ofReal hint.abs (ae_of_all _ fun _ ↦ abs_nonneg _)]

/-- **Giry-law `L¹` density total-variation stability**: for a sigma-finite reference measure `μ`
and measurable nonnegative densities `f₁, f₂ : X → ℝ` with `f₁ - f₂` `μ`-integrable, the real-valued
total variation distance between the canonical Poisson laws of `μ.withDensity (ENNReal.ofReal ∘ f₁)`
and `μ.withDensity (ENNReal.ofReal ∘ f₂)` satisfies both the sharp exponential bound
`2 * (1 - Real.exp (-∫ x, |f₁ x - f₂ x| ∂μ))` and the linear `L¹` bound
`2 * ∫ x, |f₁ x - f₂ x| ∂μ`. -/
theorem tvDist_poissonLaw_withDensity_ofReal_le (μ : Measure X) [SigmaFinite μ]
    {f₁ f₂ : X → ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hf₁_nn : ∀ x, 0 ≤ f₁ x) (hf₂_nn : ∀ x, 0 ≤ f₂ x)
    (hint : Integrable (fun x ↦ f₁ x - f₂ x) μ) :
    let : SigmaFinite (μ.withDensity fun x ↦ ENNReal.ofReal (f₁ x)) :=
      sigmaFinite_withDensity_ofReal μ hf₁
    let : SigmaFinite (μ.withDensity fun x ↦ ENNReal.ofReal (f₂ x)) :=
      sigmaFinite_withDensity_ofReal μ hf₂
    tvDist (μ.withDensity fun x ↦ ENNReal.ofReal (f₁ x)).poissonLaw
        (μ.withDensity fun x ↦ ENNReal.ofReal (f₂ x)).poissonLaw ≤
      2 * (1 - Real.exp (-∫ x, |f₁ x - f₂ x| ∂μ)) ∧
    tvDist (μ.withDensity fun x ↦ ENNReal.ofReal (f₁ x)).poissonLaw
        (μ.withDensity fun x ↦ ENNReal.ofReal (f₂ x)).poissonLaw ≤
      2 * ∫ x, |f₁ x - f₂ x| ∂μ := by
  let : SigmaFinite (μ.withDensity fun x ↦ ENNReal.ofReal (f₁ x)) :=
    sigmaFinite_withDensity_ofReal μ hf₁
  let : SigmaFinite (μ.withDensity fun x ↦ ENNReal.ofReal (f₂ x)) :=
    sigmaFinite_withDensity_ofReal μ hf₂
  have hetv := etvDist_poissonLaw_le_two_mul_one_sub_expNeg
    (μ.withDensity fun x ↦ ENNReal.ofReal (f₁ x)) (μ.withDensity fun x ↦ ENNReal.ofReal (f₂ x))
  rw [residual_univ_withDensity_ofReal_eq μ hf₁ hf₂ hf₁_nn hf₂_nn hint] at hetv
  have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)) hetv
  have hnn : 0 ≤ ∫ x, |f₁ x - f₂ x| ∂μ := integral_nonneg fun _ ↦ abs_nonneg _
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    toReal_one_sub_expNeg ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hnn, ← tvDist] at hle
  exact ⟨hle, hle.trans (by linarith [Real.add_one_le_exp (-∫ x, |f₁ x - f₂ x| ∂μ)])⟩

/-- Eventwise probability disparity bound for Poisson random measures with real nonnegative
densities `f₁, f₂ : X → ℝ` with respect to a sigma-finite measure `μ`, even when each individual
intensity has infinite total mass (provided `f₁ - f₂` is `μ`-integrable). -/
theorem abs_measureReal_preimage_withDensity_ofReal_sub_le (μ : Measure X) [SigmaFinite μ]
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {N₁ : Ω₁ → Measure X} {N₂ : Ω₂ → Measure X}
    {f₁ f₂ : X → ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hf₁_nn : ∀ x, 0 ≤ f₁ x) (hf₂_nn : ∀ x, 0 ≤ f₂ x)
    (h₁ : IsPoissonRandomMeasure P₁ N₁ (μ.withDensity fun x ↦ ENNReal.ofReal (f₁ x)))
    (h₂ : IsPoissonRandomMeasure P₂ N₂ (μ.withDensity fun x ↦ ENNReal.ofReal (f₂ x)))
    (hint : Integrable (fun x ↦ f₁ x - f₂ x) μ)
    {E : Set (Measure X)} (hE : MeasurableSet E) :
    |P₁.real (N₁ ⁻¹' E) - P₂.real (N₂ ⁻¹' E)| ≤
      1 - Real.exp (-∫ x, |f₁ x - f₂ x| ∂μ) ∧
    |P₁.real (N₁ ⁻¹' E) - P₂.real (N₂ ⁻¹' E)| ≤
      ∫ x, |f₁ x - f₂ x| ∂μ := by
  have : SigmaFinite (μ.withDensity fun x ↦ ENNReal.ofReal (f₁ x)) :=
    sigmaFinite_withDensity_ofReal μ hf₁
  have : SigmaFinite (μ.withDensity fun x ↦ ENNReal.ofReal (f₂ x)) :=
    sigmaFinite_withDensity_ofReal μ hf₂
  have hmass := residual_univ_withDensity_ofReal_eq μ hf₁ hf₂ hf₁_nn hf₂_nn hint
  have hfin := hmass ▸ (ENNReal.ofReal_ne_top : ENNReal.ofReal (∫ x, |f₁ x - f₂ x| ∂μ) ≠ ∞)
  have hbound := abs_measureReal_restrict_preimage_sub_le h₁ h₂ MeasurableSet.univ hfin hE
  have hnn : 0 ≤ ∫ x, |f₁ x - f₂ x| ∂μ := integral_nonneg fun _ ↦ abs_nonneg _
  rw [hmass, ENNReal.toReal_ofReal hnn] at hbound
  simp only [Measure.restrict_univ] at hbound
  exact ⟨hbound, hbound.trans (by linarith [Real.add_one_le_exp (-∫ x, |f₁ x - f₂ x| ∂μ)])⟩

/-- **Exact sharpness witness on `ℝ` (`etvDist`)**: for `Λ₁ = volume.restrict (Set.Icc 0 1)` and
`Λ₂ = 0`, the extended total variation distance `etvDist Λ₁.poissonLaw Λ₂.poissonLaw` equals
`2 * (1 - ENNReal.expNeg 1)`, attaining the upper bound of
`etvDist_poissonLaw_le_two_mul_one_sub_expNeg` with exact equality. -/
theorem etvDist_poissonLaw_restrict_Icc_zero_one :
    etvDist ((volume : Measure ℝ).restrict (Icc 0 1)).poissonLaw (0 : Measure ℝ).poissonLaw =
      2 * (1 - (ENNReal.expNeg 1 : ℝ≥0∞)) := by
  let Λ : Measure ℝ := (volume : Measure ℝ).restrict (Icc 0 1)
  have : IsFiniteMeasure Λ := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Icc])
  rw [etvDist_comm, Measure.poissonLaw_zero, etvDist_dirac_left]
  have hsing : ({0} : Set (Measure ℝ)) = {ν : Measure ℝ | id ν univ = 0} := by
    ext ν; simp [Measure.measure_univ_eq_zero]
  have hprm : IsPoissonRandomMeasure Λ.poissonLaw id Λ := isPoissonRandomMeasure_poissonLaw _
  have hΛ : Λ univ = 1 := by simp [Λ, Real.volume_Icc]
  rw [hsing, ← Measure.voidProb_def _ id, hprm.voidProb_eq MeasurableSet.univ, hΛ]

/-- **Real-valued sharpness and non-vacuity witness on `ℝ` (`tvDist`)**:
`tvDist ((volume.restrict (Set.Icc 0 1)).poissonLaw) (0 : Measure ℝ).poissonLaw =
  2 * (1 - Real.exp (-1))`, which lies strictly in `(0, 2)`. -/
theorem tvDist_poissonLaw_restrict_Icc_zero_one :
    tvDist ((volume : Measure ℝ).restrict (Icc 0 1)).poissonLaw (0 : Measure ℝ).poissonLaw =
      2 * (1 - Real.exp (-1)) ∧
    0 < tvDist ((volume : Measure ℝ).restrict (Icc 0 1)).poissonLaw (0 : Measure ℝ).poissonLaw ∧
    tvDist ((volume : Measure ℝ).restrict (Icc 0 1)).poissonLaw (0 : Measure ℝ).poissonLaw < 2 := by
  have heq : tvDist ((volume : Measure ℝ).restrict (Icc 0 1)).poissonLaw
      (0 : Measure ℝ).poissonLaw = 2 * (1 - Real.exp (-1)) := by
    rw [tvDist, etvDist_poissonLaw_restrict_Icc_zero_one, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
      toReal_one_sub_expNeg ENNReal.one_ne_top]
    simp
  have hexp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos _
  exact ⟨heq, by linarith, by linarith⟩

end GiryTotalVariation

end TauCeti.Probability

/-! ### Finite-dimensional Haar affine pushforward of homogeneous Poisson random measures -/

namespace MeasureTheory.Measure

section AffineHaar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Pushing a scaled additive Haar measure `c • μ` on a finite-dimensional real normed space
forward along an invertible affine transformation `x ↦ L x + b` (`LinearMap.det L ≠ 0`) rescales
the intensity to `(c / ENNReal.ofReal |LinearMap.det L|) • μ`. -/
theorem map_linearMap_add_smul_addHaar (μ : Measure E) [μ.IsAddHaarMeasure]
    (c : ℝ≥0∞) {L : E →ₗ[ℝ] E} (hL : LinearMap.det L ≠ 0) (b : E) :
    (c • μ).map (fun x ↦ L x + b) = (c / ENNReal.ofReal |LinearMap.det L|) • μ := by
  have hcont : Continuous L := L.continuous_of_finiteDimensional
  have hcomp : (fun x : E ↦ L x + b) = (fun y : E ↦ y + b) ∘ L := rfl
  rw [hcomp, ← Measure.map_map (measurable_add_const b) hcont.measurable,
    Measure.map_smul _ hcont.measurable.aemeasurable,
    μ.map_linearMap_addHaar_eq_smul_addHaar hL, smul_smul,
    Measure.map_smul _ (measurable_add_const b).aemeasurable, map_add_right_eq_self,
    abs_inv, ENNReal.ofReal_inv_of_pos (abs_pos.mpr hL), div_eq_mul_inv]

/-- Continuous-linear-equivalence version of `map_linearMap_add_smul_addHaar`. -/
theorem map_continuousLinearEquiv_add_smul_addHaar (μ : Measure E) [μ.IsAddHaarMeasure]
    (c : ℝ≥0∞) (L : E ≃L[ℝ] E) (b : E) :
    (c • μ).map (fun x ↦ L x + b) = (c / ENNReal.ofReal |(L : E →L[ℝ] E).det|) • μ :=
  map_linearMap_add_smul_addHaar μ c ((L : E ≃ₗ[ℝ] E).isUnit_det').ne_zero b

end AffineHaar

end MeasureTheory.Measure

namespace TauCeti.Probability

section AffinePoisson

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {P : Measure Ω} {N : Ω → Measure E}

/-- **Invertible affine mapping theorem for homogeneous Haar Poisson random measures
(`LinearMap`)**: if `N` is a Poisson random measure on a finite-dimensional real normed space `E`
with intensity `c • μ` for an additive Haar measure `μ`, `L : E →ₗ[ℝ] E` satisfies
`LinearMap.det L ≠ 0`, and `b : E`, then pushing `N` forward along `x ↦ L x + b` yields a Poisson
random measure with intensity `(c / ENNReal.ofReal |LinearMap.det L|) • μ`. -/
theorem IsPoissonRandomMeasure.map_linearMap_add_smul_addHaar
    (μ : Measure E) [μ.IsAddHaarMeasure] {c : ℝ≥0∞}
    (h : IsPoissonRandomMeasure P N (c • μ))
    {L : E →ₗ[ℝ] E} (hL : LinearMap.det L ≠ 0) (b : E) :
    IsPoissonRandomMeasure P (fun ω ↦ (N ω).map (fun x ↦ L x + b))
      ((c / ENNReal.ofReal |LinearMap.det L|) • μ) := by
  have hm : Measurable fun x : E ↦ L x + b :=
    L.continuous_of_finiteDimensional.measurable.add_const b
  simpa only [Measure.map_linearMap_add_smul_addHaar μ c hL b] using h.map hm

/-- **Invertible affine mapping theorem for homogeneous Haar Poisson random measures
(`ContinuousLinearEquiv`)**: pushing a Poisson random measure of intensity `c • μ` forward along
`x ↦ L x + b` for `L : E ≃L[ℝ] E` and `b : E` yields a Poisson random measure of intensity
`(c / ENNReal.ofReal |(L : E →L[ℝ] E).det|) • μ`. -/
theorem IsPoissonRandomMeasure.map_continuousLinearEquiv_add_smul_addHaar
    (μ : Measure E) [μ.IsAddHaarMeasure] {c : ℝ≥0∞}
    (h : IsPoissonRandomMeasure P N (c • μ)) (L : E ≃L[ℝ] E) (b : E) :
    IsPoissonRandomMeasure P (fun ω ↦ (N ω).map (fun x ↦ L x + b))
      ((c / ENNReal.ofReal |(L : E →L[ℝ] E).det|) • μ) :=
  h.map_linearMap_add_smul_addHaar μ ((L : E ≃ₗ[ℝ] E).isUnit_det').ne_zero b

/-- **Translation invariance of homogeneous Haar Poisson random measures**: translating a Poisson
random measure of Haar intensity `c • μ` by `b : E` preserves its intensity `c • μ`. -/
theorem IsPoissonRandomMeasure.map_add_const_smul_addHaar
    (μ : Measure E) [μ.IsAddHaarMeasure] {c : ℝ≥0∞}
    (h : IsPoissonRandomMeasure P N (c • μ)) (b : E) :
    IsPoissonRandomMeasure P (fun ω ↦ (N ω).map (fun x ↦ x + b)) (c • μ) := by
  simpa [LinearMap.det_id] using
    h.map_linearMap_add_smul_addHaar μ (L := LinearMap.id) (by simp) b

end AffinePoisson

end TauCeti.Probability
