/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Probability.LargeDeviations.Basic
public import TauCeti.Probability.LargeDeviations.Contraction
public import TauCeti.Probability.LargeDeviations.Dirac
public import PaperLib.Probability.LargeDeviations.BanachCramerConvex
public import PaperLib.Probability.LargeDeviations.BanachCramerRate
public import PaperLib.Probability.LargeDeviations.Varadhan

/-!
# Rate Functions, Contraction Principle, Banach–Cramér Duality, and Varadhan Laplace Bounds

This module provides a unified interoperability layer connecting the foundational large-deviation
structures in `TauCeti.Probability.LargeDeviations.{Basic,Contraction,Dirac}` with the
Banach-space Cramér theory and Varadhan integral machinery in
`PaperLib.Probability.LargeDeviations.{BanachCramerRate,BanachCramerConvex,Varadhan}`.

## Main definitions

* `ProbabilityTheory.LdpMartingaleInterop.diracIndicatorRate`: the canonical indicator rate
  function taking value `0` at `x₀` and `∞` on `{x₀}ᶜ`.

## Main results

* `ProbabilityTheory.LdpMartingaleInterop.goodRateFunction_infimum_attained_on_closed` and
  `ProbabilityTheory.LdpMartingaleInterop.goodRateFunction_infimum_zero_attained`: attainment of
  finite infima on closed sets and attainment of minimum `0` for good rate functions.
* `ProbabilityTheory.LdpMartingaleInterop.contraction_preserves_goodRateFunction`,
  `ProbabilityTheory.LdpMartingaleInterop.contractedRate_comp`, and
  `ProbabilityTheory.LdpMartingaleInterop.hasLDP_banachSampleLaw_map_continuous`: functoriality
  of contracted rate functions and pushforward LDPs for Banach sample means.
* `ProbabilityTheory.LdpMartingaleInterop.dirac_ldp_indicatorRate_equiv`: bidirectional
  characterization of the rate function of a constant Dirac family on a regular `T1` space.
* `ProbabilityTheory.LdpMartingaleInterop.banachCramerRate_isGoodRate_bridge`: unified bridge
  between `banachCramerRate`, `TauCeti.fenchelConjugate`, `TauCeti.Probability.IsGoodRateFunction`,
  and `TauCeti.Probability.HasLDP`.
* `ProbabilityTheory.LdpMartingaleInterop.varadhan_bounded_integral_upper_le`,
  `ProbabilityTheory.LdpMartingaleInterop.varadhan_bounded_integral_lower_ge`, and
  `ProbabilityTheory.LdpMartingaleInterop.varadhanDual_contractedRate`: Varadhan's Laplace
  upper and lower bounds for bounded continuous potentials and contraction invariance of the
  Varadhan dual.

## References

* A. Dembo and O. Zeitouni, *Large Deviations Techniques and Applications*, 2nd ed., Springer,
  1998, §§1.2, 4.2, 4.3, and 6.1.
* F. den Hollander, *Large Deviations*, Fields Institute Monographs, AMS, 2000, Ch. III.
-/

public section

open Filter Topology MeasureTheory Set TauCeti.Probability
open scoped ENNReal NNReal BoundedContinuousFunction

namespace ProbabilityTheory.LdpMartingaleInterop

/-! ### Good rate functions and infimum attainment -/

section GoodRateFunction

variable {X Y : Type*}

/-- Every sublevel set `{x | I x ≤ α}` of a good rate function is closed. -/
theorem goodRateFunction_isClosed_sublevel [TopologicalSpace X] {I : X → ℝ≥0∞}
    (hI : IsGoodRateFunction I) (α : ℝ≥0∞) :
    IsClosed {x : X | I x ≤ α} :=
  lowerSemicontinuous_iff_isClosed_preimage.mp hI.lowerSemicontinuous α

/-- A good rate function attains its infimum on any closed set `F` where the infimum is finite. -/
theorem goodRateFunction_infimum_attained_on_closed [TopologicalSpace X] {I : X → ℝ≥0∞}
    (hI : IsGoodRateFunction I) {F : Set X} (hF : IsClosed F)
    (hfin : (⨅ x ∈ F, I x) ≠ ∞) :
    ∃ x₀ ∈ F, I x₀ = ⨅ x ∈ F, I x := by
  obtain ⟨x₁, hx₁F, hx₁lt⟩ : ∃ x₁ ∈ F, I x₁ < ∞ := by
    simpa only [iInf_lt_iff, exists_prop] using lt_top_iff_ne_top.mpr hfin
  set K : Set X := {x | I x ≤ I x₁} ∩ F
  have hK : IsCompact K := (hI.isCompact_sublevel (I x₁) hx₁lt.ne).inter_right hF
  have hKne : K.Nonempty := ⟨x₁, show I x₁ ≤ I x₁ from le_rfl, hx₁F⟩
  obtain ⟨x₀, ⟨hx₀I, hx₀F⟩, hx₀min⟩ :=
    (hI.lowerSemicontinuous.lowerSemicontinuousOn K).exists_isMinOn hKne hK
  refine ⟨x₀, hx₀F, le_antisymm (le_iInf₂ fun x hxF => ?_) (biInf_le I hx₀F)⟩
  by_cases hle : I x ≤ I x₁
  · exact hx₀min ⟨hle, hxF⟩
  · exact hx₀I.trans (not_le.mp hle).le

/-- A good rate function whose global infimum is `0` attains the minimum value `0` at some point. -/
theorem goodRateFunction_infimum_zero_attained [TopologicalSpace X] {I : X → ℝ≥0∞}
    (hI : IsGoodRateFunction I) (hinf : sInf (Set.range I) = 0) :
    ∃ x₀ : X, I x₀ = 0 := by
  have hbi : (⨅ x ∈ (Set.univ : Set X), I x) = 0 := by
    simpa [sInf_range] using hinf
  have hfin : (⨅ x ∈ (Set.univ : Set X), I x) ≠ ∞ := by
    rw [hbi]
    exact ENNReal.zero_ne_top
  obtain ⟨x₀, -, hx₀⟩ := goodRateFunction_infimum_attained_on_closed hI isClosed_univ hfin
  exact ⟨x₀, hx₀.trans hbi⟩

/-- If a family of probability measures satisfies an LDP with a good rate function `I`, then `I`
attains `0` at some point. -/
theorem hasLDP_exists_rate_zero {ι : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0} {μ : ι → Measure X}
    [∀ i, IsProbabilityMeasure (μ i)] {I : X → ℝ≥0∞}
    (h : HasLDP l ε μ I) (hI : IsGoodRateFunction I) :
    ∃ x₀ : X, I x₀ = 0 :=
  goodRateFunction_infimum_zero_attained hI h.sInf_range_eq_zero

/-- Any lower semicontinuous function dominating a good rate function is itself a good rate
function. -/
theorem isGoodRateFunction_mono_of_lsc [TopologicalSpace X] {I₁ I₂ : X → ℝ≥0∞}
    (hI₁ : IsGoodRateFunction I₁) (hI₂ : LowerSemicontinuous I₂) (hle : ∀ x, I₁ x ≤ I₂ x) :
    IsGoodRateFunction I₂ := by
  refine ⟨hI₂, fun α hα => ?_⟩
  have hsub : {x : X | I₂ x ≤ α} ⊆ {x : X | I₁ x ≤ α} := fun x hx => (hle x).trans hx
  have hclosed : IsClosed {x : X | I₂ x ≤ α} :=
    lowerSemicontinuous_iff_isClosed_preimage.mp hI₂ α
  exact (hI₁.isCompact_sublevel α hα).of_isClosed_subset hclosed hsub

/-- Shifting a good rate function upward by any constant `c : ℝ≥0∞` preserves goodness. -/
theorem isGoodRateFunction_add_const [TopologicalSpace X] {I : X → ℝ≥0∞}
    (hI : IsGoodRateFunction I) (c : ℝ≥0∞) :
    IsGoodRateFunction (fun x => I x + c) := by
  by_cases hc : c = ∞
  · subst hc
    have hconst : (fun x : X => I x + ∞) = fun _ => ∞ := by funext x; simp
    rw [hconst]
    refine ⟨lowerSemicontinuous_const, fun α hα => ?_⟩
    have hempty : {x : X | (∞ : ℝ≥0∞) ≤ α} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hle
      exact hα (top_unique hle)
    rw [hempty]
    exact isCompact_empty
  · have hlsc : LowerSemicontinuous (fun x => I x + c) := by
      rw [lowerSemicontinuous_iff_isClosed_preimage]
      intro α
      change IsClosed {x : X | I x + c ≤ α}
      by_cases hα : c ≤ α
      · have heq : {x : X | I x + c ≤ α} = {x : X | I x ≤ α - c} := by
          ext x
          simp only [Set.mem_ofPred_eq]
          constructor
          · intro hx
            exact ENNReal.le_sub_of_add_le_right hc hx
          · intro hx
            calc
              I x + c ≤ (α - c) + c := add_le_add_left hx c
              _ = α := tsub_add_cancel_of_le hα
        rw [heq]
        exact goodRateFunction_isClosed_sublevel hI (α - c)
      · have hempty : {x : X | I x + c ≤ α} = ∅ := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro hx
          exact hα (le_add_self.trans hx)
        rw [hempty]
        exact isClosed_empty
    exact isGoodRateFunction_mono_of_lsc hI hlsc fun _ => le_self_add

/-- Precomposing a good rate function with a closed embedding yields a good rate function. -/
theorem isGoodRateFunction_comp_isClosedEmbedding [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {J : Y → ℝ≥0∞} (hJ : IsGoodRateFunction J)
    (hf : Topology.IsClosedEmbedding f) :
    IsGoodRateFunction (J ∘ f) := by
  refine ⟨hJ.lowerSemicontinuous.comp hf.continuous, fun α hα => ?_⟩
  have hsub : {x : X | (J ∘ f) x ≤ α} = f ⁻¹' {y : Y | J y ≤ α} := rfl
  rw [hsub]
  exact hf.isCompact_preimage (hJ.isCompact_sublevel α hα)

end GoodRateFunction

/-! ### Contraction principle functoriality and Banach sample-law pushforwards -/

section Contraction

variable {ι X Y Z : Type*}

/-- Pushing a good rate function forward along a continuous map into a Hausdorff space preserves
goodness. -/
theorem contraction_preserves_goodRateFunction [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {f : X → Y} {I : X → ℝ≥0∞} (hI : IsGoodRateFunction I) (hf : Continuous f) :
    IsGoodRateFunction (contractedRate f I) :=
  hI.contractedRate hf

/-- Contracting along the identity map leaves any rate function unchanged. -/
theorem contractedRate_id (I : X → ℝ≥0∞) : contractedRate id I = I := by
  funext x
  rw [contractedRate_apply]
  simp

/-- Functoriality of contracted rate functions under composition of maps. -/
theorem contractedRate_comp (g : Y → Z) (f : X → Y) (I : X → ℝ≥0∞) :
    contractedRate (g ∘ f) I = contractedRate g (contractedRate f I) := by
  funext z
  rw [contractedRate_apply, contractedRate_apply, iInf_contractedRate]
  rfl

/-- Contraction is monotone in the underlying rate function. -/
theorem contractedRate_mono_rate (f : X → Y) {I₁ I₂ : X → ℝ≥0∞} (hle : ∀ x, I₁ x ≤ I₂ x) :
    ∀ y, contractedRate f I₁ y ≤ contractedRate f I₂ y := fun y => by
  rw [contractedRate_apply, contractedRate_apply]
  exact iInf₂_mono fun x _ => hle x

/-- Outside the range of `f`, the contracted rate function equals `∞`. -/
theorem contractedRate_eq_top_of_notMem_range {f : X → Y} {I : X → ℝ≥0∞} {y : Y}
    (hy : y ∉ Set.range f) :
    contractedRate f I y = ∞ := by
  rw [contractedRate_apply]
  have hempty : f ⁻¹' {y} = ∅ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    intro hfx
    exact hy ⟨x, hfx⟩
  simp [hempty]

/-- Along an injective map `f`, the contracted rate recovers `I` on `Set.range f`. -/
theorem contractedRate_eq_of_injective {f : X → Y} (hf : Function.Injective f)
    (I : X → ℝ≥0∞) (x : X) :
    contractedRate f I (f x) = I x := by
  refine le_antisymm contractedRate_le ?_
  rw [le_contractedRate_iff]
  intro x' hx'
  rw [hf hx']

/-- Contracting along an equivalence `e : X ≃ Y` acts by precomposition with `e.symm`. -/
theorem contractedRate_equiv_apply (e : X ≃ Y) (I : X → ℝ≥0∞) (y : Y) :
    contractedRate e I y = I (e.symm y) := by
  have h := contractedRate_eq_of_injective e.injective I (e.symm y)
  simpa using h

/-- Contraction preserves the global infimum of a rate function. -/
theorem sInf_range_contractedRate (f : X → Y) (I : X → ℝ≥0∞) :
    sInf (Set.range (contractedRate f I)) = sInf (Set.range I) := by
  have h := iInf_contractedRate f I Set.univ
  simpa [sInf_range] using h

/-- If `I x₀ = 0`, then the contracted rate vanishes at `f x₀`. -/
theorem contractedRate_zero_at_image (f : X → Y) {I : X → ℝ≥0∞} {x₀ : X} (hx₀ : I x₀ = 0) :
    contractedRate f I (f x₀) = 0 :=
  le_antisymm (contractedRate_le.trans hx₀.le) bot_le

/-- Bundled contraction principle: continuous pushforward of a family satisfying an LDP with a
good rate function yields both the pushforward LDP and goodness of the contracted rate. -/
theorem contraction_hasLDP_and_goodRate [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [OpensMeasurableSpace X] [BorelSpace Y] [T2Space Y]
    {l : Filter ι} {ε : ι → ℝ≥0} {μ : ι → Measure X} {I : X → ℝ≥0∞} {f : X → Y}
    (h : HasLDP l ε μ I) (hI : IsGoodRateFunction I) (hf : Continuous f) :
    HasLDP l ε (fun i => (μ i).map f) (contractedRate f I) ∧
      IsGoodRateFunction (contractedRate f I) :=
  ⟨h.map hI hf, contraction_preserves_goodRateFunction hI hf⟩

/-- Continuous pushforward LDP for empirical means on a separable Banach space under exponential
integrability of all multiples of the norm. -/
theorem hasLDP_banachSampleLaw_map_continuous
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [T2Space Y]
    (μ : Measure E) [IsProbabilityMeasure μ]
    (hexp : ∀ σ : ℝ, 0 < σ → Integrable (fun x : E => Real.exp (σ * ‖x‖)) μ)
    {f : E → Y} (hf : Continuous f) :
    HasLDP atTop (fun n : ℕ => ((n : ℝ≥0))⁻¹)
      (fun n => (banachSampleLaw μ n).map f) (contractedRate f (banachCramerRate μ)) ∧
      IsGoodRateFunction (contractedRate f (banachCramerRate μ)) :=
  contraction_hasLDP_and_goodRate
    (hasLDP_banachSampleLaw μ hexp)
    (isGoodRateFunction_banachCramerRate_of_forall_integrable_exp μ hexp)
    hf

/-- Continuous linear pushforward LDP for Banach sample means. -/
theorem hasLDP_banachSampleLaw_continuousLinearMap
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    (μ : Measure E) [IsProbabilityMeasure μ]
    (hexp : ∀ σ : ℝ, 0 < σ → Integrable (fun x : E => Real.exp (σ * ‖x‖)) μ)
    (L : E →L[ℝ] F) :
    HasLDP atTop (fun n : ℕ => ((n : ℝ≥0))⁻¹)
      (fun n => (banachSampleLaw μ n).map L) (contractedRate L (banachCramerRate μ)) ∧
      IsGoodRateFunction (contractedRate L (banachCramerRate μ)) :=
  hasLDP_banachSampleLaw_map_continuous μ hexp L.continuous

end Contraction

/-! ### Dirac LDP and indicator rate equivalence -/

section Dirac

variable {ι X Y : Type*}

/-- The canonical indicator rate function of a point mass at `x₀`: equal to `0` at `x₀` and `∞`
everywhere else. -/
noncomputable def diracIndicatorRate (x₀ : X) (x : X) : ℝ≥0∞ :=
  Set.indicator ({x₀}ᶜ) (fun _ => (∞ : ℝ≥0∞)) x

/-- Definitional unfolding of `diracIndicatorRate`. -/
theorem diracIndicatorRate_def (x₀ : X) :
    diracIndicatorRate x₀ = Set.indicator ({x₀}ᶜ) (fun _ => (∞ : ℝ≥0∞)) := by rfl

/-- Pointwise evaluation of `diracIndicatorRate`. -/
theorem diracIndicatorRate_apply (x₀ x : X) :
    diracIndicatorRate x₀ x = Set.indicator ({x₀}ᶜ) (fun _ => (∞ : ℝ≥0∞)) x := by rfl

/-- The Dirac indicator rate vanishes at its center `x₀`. -/
@[simp]
theorem diracIndicatorRate_self (x₀ : X) : diracIndicatorRate x₀ x₀ = 0 := by
  simp [diracIndicatorRate_apply]

/-- The Dirac indicator rate equals `∞` away from `x₀`. -/
@[simp]
theorem diracIndicatorRate_of_ne {x₀ x : X} (hx : x ≠ x₀) : diracIndicatorRate x₀ x = ∞ := by
  simp [diracIndicatorRate_apply, hx]

/-- Equivalence between `diracIndicatorRate` and the `if`-expression used in
`TauCeti.Probability.hasLDP_dirac`. -/
theorem diracIndicatorRate_eq_ite [DecidableEq X] (x₀ x : X) :
    diracIndicatorRate x₀ x = if x = x₀ then 0 else ∞ := by
  by_cases hx : x = x₀
  · simp [hx]
  · simp [hx]

/-- Every finite sublevel set of `diracIndicatorRate x₀` is the singleton `{x₀}`. -/
@[simp]
theorem diracIndicatorRate_sublevel (x₀ : X) {α : ℝ≥0∞} (hα : α ≠ ∞) :
    {x : X | diracIndicatorRate x₀ x ≤ α} = {x₀} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro hx
    by_contra hne
    rw [diracIndicatorRate_of_ne hne] at hx
    exact hα (top_unique hx)
  · rintro rfl
    simp

/-- `diracIndicatorRate x₀` is a good rate function on every `T1` topological space. -/
theorem isGoodRateFunction_diracIndicatorRate [TopologicalSpace X] [T1Space X] (x₀ : X) :
    IsGoodRateFunction (diracIndicatorRate x₀) := by
  refine ⟨?_, fun α hα => ?_⟩
  · rw [diracIndicatorRate_def]
    exact isClosed_singleton.isOpen_compl.lowerSemicontinuous_indicator bot_le
  · rw [diracIndicatorRate_sublevel x₀ hα]
    exact isCompact_singleton

/-- Contracting the Dirac indicator rate at `x₀` along `f` produces the Dirac indicator rate at
`f x₀`. -/
@[simp]
theorem contractedRate_diracIndicatorRate (f : X → Y) (x₀ : X) :
    contractedRate f (diracIndicatorRate x₀) = diracIndicatorRate (f x₀) := by
  funext y
  by_cases hy : y = f x₀
  · subst hy
    rw [diracIndicatorRate_self]
    exact contractedRate_zero_at_image f (diracIndicatorRate_self x₀)
  · rw [diracIndicatorRate_of_ne hy]
    refine le_antisymm le_top ?_
    rw [le_contractedRate_iff]
    intro x hfx
    have hx : x ≠ x₀ := fun h => hy (hfx.symm.trans (congrArg f h))
    rw [diracIndicatorRate_of_ne hx]

/-- **Dirac LDP Indicator-Rate Characterization**: on a regular `T1` space, a constant family of
Dirac measures `Measure.dirac x₀` satisfies an LDP at an eventually positive speed with rate
function `I` if and only if `I = diracIndicatorRate x₀`. -/
theorem dirac_ldp_indicatorRate_equiv [TopologicalSpace X] [RegularSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [T1Space X]
    {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0} (hε : ∀ᶠ i in l, 0 < ε i)
    (x₀ : X) (I : X → ℝ≥0∞) :
    HasLDP l ε (fun _ => Measure.dirac x₀) I ↔ I = diracIndicatorRate x₀ := by
  classical
  have hdirac : HasLDP l ε (fun _ => Measure.dirac x₀) (diracIndicatorRate x₀) := by
    have h := hasLDP_dirac l hε x₀
    have heq : (fun x : X => if x = x₀ then (0 : ℝ≥0∞) else ∞) = diracIndicatorRate x₀ := by
      funext x
      exact (diracIndicatorRate_eq_ite x₀ x).symm
    rwa [heq] at h
  constructor
  · intro hI
    exact hI.rate_unique hdirac
  · rintro rfl
    exact hdirac

/-- On any real normed space with measurable singletons, the Banach–Cramér rate function of a
Dirac mass coincides identically with `diracIndicatorRate`. -/
theorem banachCramerRate_dirac_eq_diracIndicatorRate
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [MeasurableSingletonClass E] (x₀ : E) :
    banachCramerRate (Measure.dirac x₀) = diracIndicatorRate x₀ := by
  classical
  funext x
  rw [banachCramerRate_dirac x₀ x, diracIndicatorRate_eq_ite x₀ x]

/-- A constant Dirac family on a real normed space satisfies an LDP with its Banach–Cramér rate
function. -/
theorem hasLDP_dirac_banachCramerRate
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSingletonClass E]
    {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0} (hε : ∀ᶠ i in l, 0 < ε i) (x₀ : E) :
    HasLDP l ε (fun _ => Measure.dirac x₀) (banachCramerRate (Measure.dirac x₀)) := by
  rw [banachCramerRate_dirac_eq_diracIndicatorRate x₀]
  exact (dirac_ldp_indicatorRate_equiv hε x₀ (diracIndicatorRate x₀)).mpr rfl

end Dirac

/-! ### Banach–Cramér Fenchel–Legendre rate bridge -/

section BanachCramerBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- Exponential integrability of `σ * ‖x‖` for all `σ > 0` implies Bochner integrability of the
identity map on a separable real normed space. -/
theorem integrable_id_of_forall_integrable_exp_norm
    [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    (μ : Measure E)
    (hexp : ∀ σ : ℝ, 0 < σ → Integrable (fun x : E => Real.exp (σ * ‖x‖)) μ) :
    Integrable (id : E → E) μ := by
  have h1 : Integrable (fun x : E => Real.exp (1 * ‖x‖)) μ := hexp 1 one_pos
  refine h1.mono' continuous_id.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [id_eq, one_mul]
  exact (Real.add_one_le_exp ‖x‖).trans' (by linarith)

/-- Under full exponential integrability of the norm on a separable Banach space, the
Banach–Cramér rate function vanishes at the Bochner mean of `μ`. -/
theorem banachCramerRate_zero_at_mean_of_forall_integrable_exp
    [CompleteSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    (μ : Measure E) [IsProbabilityMeasure μ]
    (hexp : ∀ σ : ℝ, 0 < σ → Integrable (fun x : E => Real.exp (σ * ‖x‖)) μ) :
    banachCramerRate μ (∫ x, x ∂μ) = 0 :=
  banachCramerRate_integral_eq_zero (integrable_id_of_forall_integrable_exp_norm μ hexp)

/-- **Banach–Cramér Good-Rate and Fenchel–Legendre Bridge**: under exponential integrability of
all multiples of the norm on a separable Banach space, `banachCramerRate μ` is simultaneously a
good rate function in `TauCeti`'s sense, equal as an extended-real function to the
Fenchel–Legendre conjugate `TauCeti.fenchelConjugate (topDualPairing ℝ E) (banachLogMgf μ)`, and
the exact LDP rate function of the empirical mean laws `banachSampleLaw μ`. -/
theorem banachCramerRate_isGoodRate_bridge
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure E) [IsProbabilityMeasure μ]
    (hexp : ∀ σ : ℝ, 0 < σ → Integrable (fun x : E => Real.exp (σ * ‖x‖)) μ) :
    IsGoodRateFunction (banachCramerRate μ) ∧
      (fun x => (banachCramerRate μ x : EReal)) =
        TauCeti.fenchelConjugate (topDualPairing ℝ E) (banachLogMgf μ) ∧
      HasLDP atTop (fun n : ℕ => ((n : ℝ≥0))⁻¹) (banachSampleLaw μ) (banachCramerRate μ) :=
  ⟨isGoodRateFunction_banachCramerRate_of_forall_integrable_exp μ hexp,
    banachCramerRate_ereal_eq_fenchelConjugate μ,
    hasLDP_banachSampleLaw μ hexp⟩

/-- Explicit variational characterization of `banachCramerRate μ` via the Fenchel–Legendre dual of
`banachLogMgf μ`. -/
theorem banachCramerRate_le_iff_fenchel
    [MeasurableSpace E] [OpensMeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] (x : E) (t : EReal) :
    (banachCramerRate μ x : EReal) ≤ t ↔
      ∀ φ : StrongDual ℝ E, ((φ x : ℝ) : EReal) - banachLogMgf μ φ ≤ t := by
  have hfc := congrFun (banachCramerRate_ereal_eq_fenchelConjugate μ) x
  rw [hfc, TauCeti.fenchelConjugate_le_iff]
  simp only [topDualPairing_apply]

/-- Under a map `f : E → Y`, the contracted Banach–Cramér rate vanishes at the image of the
Bochner mean. -/
theorem banachCramerRate_contraction_mean_zero
    {Y : Type*} [CompleteSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E]
    (μ : Measure E) [IsProbabilityMeasure μ]
    (hexp : ∀ σ : ℝ, 0 < σ → Integrable (fun x : E => Real.exp (σ * ‖x‖)) μ)
    (f : E → Y) :
    contractedRate f (banachCramerRate μ) (f (∫ x, x ∂μ)) = 0 :=
  contractedRate_zero_at_image f
    (banachCramerRate_zero_at_mean_of_forall_integrable_exp μ hexp)

/-- Sharpness witness: the Cauchy distribution lacks exponential moments and its Banach–Cramér
rate function fails to be a good rate function. -/
theorem not_isGoodRateFunction_banachCramerRate_cauchyMeasure (x₀ : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0) :
    ¬ IsGoodRateFunction (banachCramerRate (cauchyMeasure x₀ γ)) := fun hgood =>
  not_isCompact_sublevel_banachCramerRate_cauchyMeasure x₀ hγ 0
    (hgood.isCompact_sublevel 0 ENNReal.zero_ne_top)

end BanachCramerBridge

/-! ### Varadhan's Laplace-principle bounds and contraction invariance -/

section Varadhan

variable {ι X Y : Type*}

/-- **Contraction invariance of the Varadhan dual**: for any map `f : X → Y`, rate function
`I : X → ℝ≥0∞`, and potential `ψ : Y → ℝ`, the Varadhan dual of `ψ` against `contractedRate f I`
equals the Varadhan dual of `ψ ∘ f` against `I`. -/
theorem varadhanDual_contractedRate (f : X → Y) (I : X → ℝ≥0∞) (ψ : Y → ℝ) :
    varadhanDual (contractedRate f I) ψ = varadhanDual I (ψ ∘ f) := by
  rw [varadhanDual_eq_sSup_range, varadhanDual_eq_sSup_range]
  refine le_antisymm ?_ ?_
  · refine sSup_le ?_
    rintro _ ⟨y, rfl⟩
    dsimp only [Function.comp_apply]
    by_cases htop : contractedRate f I y = ∞
    · simp [htop]
    · have hle_fib : ∀ x : X, f x = y →
          ((ψ y : ℝ) : EReal) - (I x : EReal) ≤
            sSup (Set.range fun z : X => ((ψ (f z) : ℝ) : EReal) - (I z : EReal)) := by
        intro x hfx
        rw [← hfx]
        exact le_sSup ⟨x, rfl⟩
      generalize hS :
        sSup (Set.range fun z : X => ((ψ (f z) : ℝ) : EReal) - (I z : EReal)) = S at hle_fib ⊢
      induction S using EReal.rec with
      | bot =>
        obtain ⟨x, hfx, hlt⟩ : ∃ x ∈ f ⁻¹' {y}, I x < ∞ := by
          simpa only [contractedRate_apply, iInf_lt_iff, exists_prop] using
            lt_top_iff_ne_top.mpr htop
        have hxS := hle_fib x hfx
        have hI_coe : (I x : EReal) = ((I x).toReal : EReal) := by
          rw [← ENNReal.ofReal_toReal hlt.ne, EReal.coe_ennreal_ofReal,
            max_eq_left ENNReal.toReal_nonneg, ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
        have hne_bot : ((ψ y : ℝ) : EReal) - (I x : EReal) ≠ ⊥ := by
          rw [hI_coe, ← EReal.coe_sub]
          exact EReal.coe_ne_bot _
        exact False.elim (hne_bot (le_bot_iff.mp hxS))
      | top => exact le_top
      | coe s =>
        have hfin_real : ∀ x : X, f x = y → ψ y - s ≤ (I x).toReal ∨ I x = ∞ := by
          intro x hfx
          by_cases hxtop : I x = ∞
          · exact Or.inr hxtop
          · left
            have hxS := hle_fib x hfx
            have hI_coe : (I x : EReal) = ((I x).toReal : EReal) := by
              rw [← ENNReal.ofReal_toReal hxtop, EReal.coe_ennreal_ofReal,
                max_eq_left ENNReal.toReal_nonneg, ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
            rw [hI_coe] at hxS
            have hxS' : ((ψ y - (I x).toReal : ℝ) : EReal) ≤ (s : EReal) := by
              simpa [EReal.coe_sub] using hxS
            have hreal : ψ y - (I x).toReal ≤ s := EReal.coe_le_coe_iff.mp hxS'
            linarith
        have hle_enn : ENNReal.ofReal (ψ y - s) ≤ contractedRate f I y := by
          rw [le_contractedRate_iff]
          intro x hfx
          rcases hfin_real x hfx with hle | hxtop
          · exact (ENNReal.ofReal_le_ofReal hle).trans ENNReal.ofReal_toReal_le
          · rw [hxtop]; exact le_top
        have hreal_le : ψ y - s ≤ (contractedRate f I y).toReal := by
          by_cases hneg : ψ y - s ≤ 0
          · exact hneg.trans ENNReal.toReal_nonneg
          · have hmono := ENNReal.toReal_mono htop hle_enn
            rwa [ENNReal.toReal_ofReal (le_of_not_ge hneg)] at hmono
        have hc_coe : (contractedRate f I y : EReal) = ((contractedRate f I y).toReal : EReal) := by
          rw [← ENNReal.ofReal_toReal htop, EReal.coe_ennreal_ofReal,
            max_eq_left ENNReal.toReal_nonneg, ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
        rw [hc_coe]
        have hgoal : ((ψ y - (contractedRate f I y).toReal : ℝ) : EReal) ≤ (s : EReal) :=
          EReal.coe_le_coe_iff.mpr (by linarith)
        simpa [EReal.coe_sub] using hgoal
  · refine sSup_le ?_
    rintro _ ⟨x, rfl⟩
    have hle : (contractedRate f I (f x) : EReal) ≤ (I x : EReal) :=
      EReal.coe_ennreal_le_coe_ennreal_iff.mpr contractedRate_le
    refine (EReal.sub_le_sub (le_refl ((ψ (f x) : ℝ) : EReal)) hle).trans ?_
    exact le_sSup ⟨f x, rfl⟩

/-- The Varadhan dual against a Dirac indicator rate evaluates the potential at `x₀`. -/
@[simp]
theorem varadhanDual_diracIndicatorRate (x₀ : X) (φ : X → ℝ) :
    varadhanDual (diracIndicatorRate x₀) φ = (φ x₀ : EReal) := by
  rw [diracIndicatorRate_def]
  exact varadhanDual_indicator_compl_singleton x₀ φ

/-- Auxiliary Bochner-to-Lebesgue exponential integral equality for bounded continuous potentials
and probability measures. -/
private lemma ofReal_integral_exp_eq_lintegral [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
    (φ : X →ᵇ ℝ) (r : ℝ) :
    ENNReal.ofReal (∫ x, Real.exp (φ x / r) ∂ν) =
      ∫⁻ x, ENNReal.ofReal (Real.exp (φ x / r)) ∂ν := by
  have hint : Integrable (fun x => Real.exp (φ x / r)) ν :=
    (integrable_const (Real.exp (‖φ‖ / |r|))).mono'
      (Real.continuous_exp.comp (φ.continuous.div_const r)).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]
        exact (le_abs_self _).trans ((abs_div _ _).trans_le
          (div_le_div_of_nonneg_right (φ.norm_coe_le_norm x) (abs_nonneg _))))
  exact ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => Real.exp_nonneg _)

/-- **Varadhan's Laplace-Principle Upper Bound** for bounded continuous potentials and probability
measures satisfying an LDP. -/
theorem varadhan_bounded_integral_upper_le
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0}
    (hε : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < ε i)
    {μ : ι → Measure X} [∀ i, IsProbabilityMeasure (μ i)] {I : X → ℝ≥0∞}
    (h : HasLDP l ε μ I) (φ : X →ᵇ ℝ) :
    limsup (fun i => ((ε i : ℝ) : EReal) *
      ENNReal.log (ENNReal.ofReal (∫ x, Real.exp (φ x / (ε i : ℝ)) ∂μ i))) l ≤
      varadhanDual I φ :=
  (h.tendsto_varadhan_integral_boundedContinuous hε hε_pos φ).limsup_eq.le

/-- **Varadhan's Laplace-Principle Lower Bound** for bounded continuous potentials and probability
measures satisfying an LDP (requiring only eventually positive speed, without `ε → 0`). -/
theorem varadhan_bounded_integral_lower_ge
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {l : Filter ι} {ε : ι → ℝ≥0} (hε_pos : ∀ᶠ i in l, 0 < ε i)
    {μ : ι → Measure X} [∀ i, IsProbabilityMeasure (μ i)] {I : X → ℝ≥0∞}
    (h : HasLDP l ε μ I) (φ : X →ᵇ ℝ) :
    varadhanDual I φ ≤
      liminf (fun i => ((ε i : ℝ) : EReal) *
        ENNReal.log (ENNReal.ofReal (∫ x, Real.exp (φ x / (ε i : ℝ)) ∂μ i))) l := by
  have hlow := h.varadhan_lower_bound hε_pos φ.continuous.lowerSemicontinuous
  refine hlow.trans_eq (liminf_congr (Eventually.of_forall fun i => ?_))
  rw [ofReal_integral_exp_eq_lintegral (μ i) φ (ε i : ℝ)]

/-- Combined Varadhan Laplace-principle limit for pushed-forward measures along a continuous
contraction map `f : X → Y`. -/
theorem varadhan_contraction_boundedContinuous
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace X] [MeasurableSpace Y] [OpensMeasurableSpace X] [BorelSpace Y]
    {l : Filter ι} [l.NeBot] {ε : ι → ℝ≥0}
    (hε : Tendsto ε l (𝓝 0)) (hε_pos : ∀ᶠ i in l, 0 < ε i)
    {μ : ι → Measure X} [∀ i, IsProbabilityMeasure (μ i)] {I : X → ℝ≥0∞}
    (h : HasLDP l ε μ I) (hI : IsGoodRateFunction I) {f : X → Y} (hf : Continuous f)
    (ψ : Y →ᵇ ℝ) :
    Tendsto (fun i => ((ε i : ℝ) : EReal) *
      ENNReal.log (ENNReal.ofReal (∫ y, Real.exp (ψ y / (ε i : ℝ)) ∂(μ i).map f))) l
      (𝓝 (varadhanDual I (ψ ∘ f))) := by
  have : ∀ i, IsProbabilityMeasure ((μ i).map f) := fun i =>
    (Measure.isProbabilityMeasure_map_iff hf.measurable.aemeasurable).mpr inferInstance
  have hlim := (h.map hI hf).tendsto_varadhan_integral_boundedContinuous hε hε_pos ψ
  rwa [varadhanDual_contractedRate f I ψ] at hlim

/-- Varadhan's Laplace principle for empirical means on a separable Banach space. -/
theorem varadhan_banachSampleLaw_boundedContinuous
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure E) [IsProbabilityMeasure μ]
    (hexp : ∀ σ : ℝ, 0 < σ → Integrable (fun x : E => Real.exp (σ * ‖x‖)) μ)
    (φ : E →ᵇ ℝ) :
    Tendsto (fun n : ℕ => ((((n : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) *
      ENNReal.log (ENNReal.ofReal
        (∫ x, Real.exp (φ x / ((((n : ℝ≥0))⁻¹ : ℝ≥0) : ℝ)) ∂banachSampleLaw μ n)))
      atTop (𝓝 (varadhanDual (banachCramerRate μ) φ)) := by
  have hε_tendsto : Tendsto (fun n : ℕ => ((n : ℝ≥0))⁻¹) atTop (𝓝 (0 : ℝ≥0)) := by
    rw [← NNReal.tendsto_coe]
    simpa [Function.comp_def] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hε_pos : ∀ᶠ n : ℕ in atTop, (0 : ℝ≥0) < ((n : ℝ≥0))⁻¹ := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact inv_pos.mpr (by exact_mod_cast hn)
  exact (hasLDP_banachSampleLaw μ hexp).tendsto_varadhan_integral_boundedContinuous
    hε_tendsto hε_pos φ

end Varadhan

/-! ### Concrete non-vacuity witnesses -/

section Witnesses

/-- Concrete non-vacuity witness on `ℝ` exercising `diracIndicatorRate`,
`isGoodRateFunction_diracIndicatorRate`, `contraction_preserves_goodRateFunction`,
`dirac_ldp_indicatorRate_equiv`, and `varadhanDual_contractedRate` with a non-identity affine
contraction and non-constant bounded continuous potential. -/
theorem exists_nontrivial_dirac_contraction_varadhan_witness :
    ∃ (x₀ : ℝ) (f : ℝ → ℝ) (φ : ℝ →ᵇ ℝ),
      f x₀ ≠ x₀ ∧
      IsGoodRateFunction (diracIndicatorRate x₀) ∧
      IsGoodRateFunction (contractedRate f (diracIndicatorRate x₀)) ∧
      HasLDP atTop (fun n : ℕ => ((n + 1 : ℝ≥0))⁻¹)
        (fun _ => Measure.dirac (f x₀)) (contractedRate f (diracIndicatorRate x₀)) ∧
      varadhanDual (contractedRate f (diracIndicatorRate x₀)) φ = (φ (f x₀) : EReal) ∧
      φ (f x₀) ≠ φ x₀ := by
  let f : ℝ → ℝ := fun x => 2 * x + 1
  let φ : ℝ →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun x => Real.arctan x, Real.continuous_arctan⟩ Real.pi fun x y => by
        rw [Real.dist_eq]
        have hx : |Real.arctan x| ≤ Real.pi / 2 :=
          abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan x).le, (Real.arctan_lt_pi_div_two x).le⟩
        have hy : |Real.arctan y| ≤ Real.pi / 2 :=
          abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan y).le, (Real.arctan_lt_pi_div_two y).le⟩
        calc
          |Real.arctan x - Real.arctan y| ≤ |Real.arctan x| + |Real.arctan y| :=
            abs_sub _ _
          _ ≤ Real.pi / 2 + Real.pi / 2 := add_le_add hx hy
          _ = Real.pi := by ring
  have hf_cont : Continuous f := by fun_prop
  have hε_pos : ∀ᶠ n : ℕ in atTop, (0 : ℝ≥0) < ((n + 1 : ℝ≥0))⁻¹ :=
    Eventually.of_forall fun n => inv_pos.mpr (by positivity)
  refine ⟨1, f, φ, ?_, isGoodRateFunction_diracIndicatorRate 1,
    contraction_preserves_goodRateFunction (isGoodRateFunction_diracIndicatorRate 1) hf_cont,
    ?_, ?_, ?_⟩
  · norm_num [f]
  · rw [contractedRate_diracIndicatorRate]
    exact (dirac_ldp_indicatorRate_equiv hε_pos (f 1) (diracIndicatorRate (f 1))).mpr rfl
  · rw [varadhanDual_contractedRate, varadhanDual_diracIndicatorRate]
    rfl
  · have hlt : (1 : ℝ) < f 1 := by norm_num [f]
    exact (Real.arctan_strictMono hlt).ne'

/-- Concrete non-vacuity witness for `banachCramerRate` on `EuclideanSpace ℝ (Fin 1)` with a
standard Gaussian law: the rate vanishes at `0`, is strictly positive at `1`, and is finite. -/
theorem exists_nontrivial_gaussian_banachCramer_witness :
    ∃ (μ : Measure (EuclideanSpace ℝ (Fin 1))) (x₀ x₁ : EuclideanSpace ℝ (Fin 1)),
      IsProbabilityMeasure μ ∧
      x₁ ≠ x₀ ∧
      banachCramerRate μ x₀ = 0 ∧
      0 < banachCramerRate μ x₁ ∧
      banachCramerRate μ x₁ < ∞ := by
  let μ : Measure (EuclideanSpace ℝ (Fin 1)) :=
    (gaussianReal (0 : ℝ) (1 : ℝ≥0)).map euclideanFinOneEquiv
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff
      euclideanFinOneEquiv.continuous.measurable.aemeasurable).mpr inferInstance
  let x₀ : EuclideanSpace ℝ (Fin 1) := euclideanFinOneEquiv (0 : ℝ)
  let x₁ : EuclideanSpace ℝ (Fin 1) := euclideanFinOneEquiv (1 : ℝ)
  have hrate : ∀ x : EuclideanSpace ℝ (Fin 1),
      banachCramerRate μ x = ENNReal.ofReal ((x 0 - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) :=
    fun x => banachCramerRate_euclideanFinOne_gaussianReal 0 one_ne_zero x
  refine ⟨μ, x₀, x₁, inferInstance, ?_, ?_, ?_, ?_⟩
  · intro h
    have h10 : (1 : ℝ) = 0 := euclideanFinOneEquiv.injective h
    norm_num at h10
  · rw [hrate x₀]
    simp [x₀]
  · rw [hrate x₁]
    rw [show x₁ 0 = 1 from euclideanFinOneEquiv_apply 1 0]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  · rw [hrate x₁]
    exact ENNReal.ofReal_lt_top

end Witnesses

end ProbabilityTheory.LdpMartingaleInterop
