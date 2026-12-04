/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import TauCeti.MeasureTheory.Measure.Regular

import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.UrysohnsLemma

/-!
# The cone topology on positive regular Borel measures

Let `X` be a locally compact Hausdorff space with its Borel σ-algebra. Denote by
`PaperLib.MeasureTheory.RegularPosMeasure X` the cone `M⁺(X)` of finite nonnegative regular Borel
measures on `X`.

The **cone topology** on `RegularPosMeasure X` is the weakest topology making `μ ↦ ∫ f dμ`
continuous for every nonnegative `f : C_c(X, ℝ)` together with the total mass functional
`μ ↦ μ.toMeasure.real Set.univ`. A classical theorem of Jewett shows that convergence in the cone
topology implies convergence of `∫ g dμ` for every bounded continuous function `g : X →ᵇ ℝ` (and
`g : X →ᵇ ℂ`), so the cone topology coincides with the narrow (weak) topology inherited from
`MeasureTheory.FiniteMeasure X`. Furthermore, finite `ℝ≥0`-linear combinations of Dirac measures
are dense in `RegularPosMeasure X`, and pushforward along any continuous map `C(X, Y)` is
continuous in the cone topology.

## Main declarations

* `PaperLib.MeasureTheory.RegularPosMeasure`: the cone `M⁺(X)` of finite nonnegative regular
  Borel measures, equipped with `AddCommMonoid`, `Module ℝ≥0`, `RegularPosMeasure.dirac`, and the
  cone topology.
* `PaperLib.MeasureTheory.RegularPosMeasure.tendsto_iff`: convergence in the cone topology in
  terms of nonnegative compactly supported continuous functions and total mass.
* `PaperLib.MeasureTheory.RegularPosMeasure.tendsto_integral_boundedContinuousFunction`: cone
  convergence implies convergence of integrals of all bounded continuous real (and complex)
  functions.
* `PaperLib.MeasureTheory.RegularPosMeasure.isEmbedding_toFiniteMeasure`: the cone topology
  coincides with the subspace topology inherited from `MeasureTheory.FiniteMeasure X`.
* `PaperLib.MeasureTheory.RegularPosMeasure.dense_diracCombinations`: finite `ℝ≥0`-linear
  combinations of Dirac measures are dense in `RegularPosMeasure X`.
* `PaperLib.MeasureTheory.RegularPosMeasure.map`: continuous pushforward along a continuous map
  `C(X, Y)`.
* `PaperLib.MeasureTheory.RegularPosMeasure.eq_dirac_iff_support_eq_singleton`: a regular
  probability measure equals `dirac x` iff its topological support is `{x}`.

## References

* R. I. Jewett, *Spaces with an abstract convolution of measures*, Adv. Math. 18 (1975), 1–101,
  §2.2.
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology BoundedContinuousFunction
open scoped ENNReal NNReal CompactlySupported Function

namespace PaperLib.MeasureTheory

/-! ### Positive finite regular Borel measures -/

/-- The cone `M⁺(X)` of finite nonnegative regular Borel measures on a topological measurable space
`X`. -/
@[ext]
structure RegularPosMeasure (X : Type*) [TopologicalSpace X] [MeasurableSpace X] where
  /-- The underlying nonnegative Borel measure. -/
  toMeasure : Measure X
  /-- Finiteness of the underlying measure. -/
  isFinite : IsFiniteMeasure toMeasure
  /-- Regularity of the underlying measure. -/
  regular : toMeasure.Regular

namespace RegularPosMeasure

section Basic

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- Every `RegularPosMeasure X` has a finite underlying measure. -/
@[expose]
instance instIsFiniteMeasureToMeasure (μ : RegularPosMeasure X) :
    IsFiniteMeasure μ.toMeasure := μ.isFinite

/-- Every `RegularPosMeasure X` has a regular underlying measure. -/
@[expose]
instance instRegularToMeasure (μ : RegularPosMeasure X) : μ.toMeasure.Regular := μ.regular

/-- Coercion from `RegularPosMeasure X` to `Measure X`. -/
instance : CoeOut (RegularPosMeasure X) (Measure X) := ⟨toMeasure⟩

theorem toMeasure_injective : Function.Injective (toMeasure (X := X)) :=
  fun _ _ h ↦ RegularPosMeasure.ext h

/-- The zero regular positive measure. -/
instance : Zero (RegularPosMeasure X) where
  zero := ⟨0, inferInstance, inferInstance⟩

@[simp]
theorem toMeasure_zero : (0 : RegularPosMeasure X).toMeasure = 0 := rfl

/-- Default inhabitant `0 : RegularPosMeasure X`. -/
instance : Inhabited (RegularPosMeasure X) := ⟨0⟩

/-- Scalar multiplication of a regular positive measure by `c : ℝ≥0`. -/
instance : SMul ℝ≥0 (RegularPosMeasure X) where
  smul c μ := ⟨c • μ.toMeasure, inferInstance, inferInstance⟩

@[simp]
theorem toMeasure_smul (c : ℝ≥0) (μ : RegularPosMeasure X) :
    (c • μ).toMeasure = c • μ.toMeasure := rfl

/-- The total mass `μ(X)` as a real number. -/
@[expose]
def mass (μ : RegularPosMeasure X) : ℝ := μ.toMeasure.real Set.univ

theorem mass_def (μ : RegularPosMeasure X) : μ.mass = μ.toMeasure.real Set.univ := rfl

@[simp]
theorem mass_zero : (0 : RegularPosMeasure X).mass = 0 := by
  simp [mass]

theorem mass_nonneg (μ : RegularPosMeasure X) : 0 ≤ μ.mass :=
  measureReal_nonneg

@[simp]
theorem mass_smul (c : ℝ≥0) (μ : RegularPosMeasure X) : (c • μ).mass = c * μ.mass := by
  simp [mass, measureReal_def, ENNReal.toReal_mul]

/-- Natural coercion to `FiniteMeasure X`. -/
@[expose]
def toFiniteMeasure (μ : RegularPosMeasure X) : FiniteMeasure X :=
  ⟨μ.toMeasure, μ.isFinite⟩

@[simp]
theorem toMeasure_toFiniteMeasure (μ : RegularPosMeasure X) :
    (μ.toFiniteMeasure : Measure X) = μ.toMeasure := rfl

theorem toFiniteMeasure_injective : Function.Injective (toFiniteMeasure (X := X)) :=
  fun _ _ h ↦ RegularPosMeasure.ext <| congrArg FiniteMeasure.toMeasure h

@[simp]
theorem toFiniteMeasure_zero : (0 : RegularPosMeasure X).toFiniteMeasure = 0 := rfl

@[simp]
theorem toFiniteMeasure_smul (c : ℝ≥0) (μ : RegularPosMeasure X) :
    (c • μ).toFiniteMeasure = c • μ.toFiniteMeasure := rfl

end Basic

section Algebra

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [R1Space X]

/-- Addition of two finite regular measures on an `R₁` Borel space is finite and regular. -/
instance : Add (RegularPosMeasure X) where
  add μ ν :=
    have : (μ.toMeasure + ν.toMeasure).InnerRegularCompactLTTop := inferInstance
    ⟨μ.toMeasure + ν.toMeasure, inferInstance, inferInstance⟩

@[simp]
theorem toMeasure_add (μ ν : RegularPosMeasure X) :
    (μ + ν).toMeasure = μ.toMeasure + ν.toMeasure := rfl

@[simp]
theorem mass_add (μ ν : RegularPosMeasure X) : (μ + ν).mass = μ.mass + ν.mass := by
  simp [mass, measureReal_add_apply]

@[simp]
theorem toFiniteMeasure_add (μ ν : RegularPosMeasure X) :
    (μ + ν).toFiniteMeasure = μ.toFiniteMeasure + ν.toFiniteMeasure := rfl

/-- Natural-number scalar multiplication on `RegularPosMeasure X`. -/
instance : SMul ℕ (RegularPosMeasure X) where
  smul n μ := (n : ℝ≥0) • μ

omit [BorelSpace X] [R1Space X] in
@[simp]
theorem toMeasure_nsmul (n : ℕ) (μ : RegularPosMeasure X) :
    (n • μ).toMeasure = n • μ.toMeasure := by
  change ((n : ℝ≥0) • μ.toMeasure) = n • μ.toMeasure
  ext s _
  simp [nsmul_eq_mul]

/-- `RegularPosMeasure X` forms a commutative additive monoid. -/
instance : AddCommMonoid (RegularPosMeasure X) where
  add_assoc μ ν ρ := RegularPosMeasure.ext (add_assoc μ.toMeasure ν.toMeasure ρ.toMeasure)
  zero_add μ := RegularPosMeasure.ext (zero_add μ.toMeasure)
  add_zero μ := RegularPosMeasure.ext (add_zero μ.toMeasure)
  nsmul n μ := n • μ
  nsmul_zero μ := RegularPosMeasure.ext (by simp)
  nsmul_succ n μ := RegularPosMeasure.ext (by simp [succ_nsmul])
  add_comm μ ν := RegularPosMeasure.ext (add_comm μ.toMeasure ν.toMeasure)

/-- `RegularPosMeasure X` is an `ℝ≥0`-semimodule (convex cone). -/
instance : Module ℝ≥0 (RegularPosMeasure X) where
  one_smul μ := RegularPosMeasure.ext (one_smul ℝ≥0 μ.toMeasure)
  mul_smul a b μ := RegularPosMeasure.ext (mul_smul a b μ.toMeasure)
  smul_zero c := RegularPosMeasure.ext (smul_zero c)
  smul_add c μ ν := RegularPosMeasure.ext (smul_add c μ.toMeasure ν.toMeasure)
  add_smul a b μ := RegularPosMeasure.ext (add_smul a b μ.toMeasure)
  zero_smul μ := RegularPosMeasure.ext (zero_smul ℝ≥0 μ.toMeasure)

@[simp]
theorem toMeasure_sum {ι : Type*} (s : Finset ι) (f : ι → RegularPosMeasure X) :
    (∑ i ∈ s, f i).toMeasure = ∑ i ∈ s, (f i).toMeasure := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[simp]
theorem mass_sum {ι : Type*} (s : Finset ι) (f : ι → RegularPosMeasure X) :
    (∑ i ∈ s, f i).mass = ∑ i ∈ s, (f i).mass := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

theorem integral_sum {ι : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (ν : ι → RegularPosMeasure X) {f : X → E}
    (hf : ∀ i ∈ s, Integrable f (ν i).toMeasure) :
    ∫ x, f x ∂(∑ i ∈ s, ν i).toMeasure = ∑ i ∈ s, ∫ x, f x ∂(ν i).toMeasure := by
  classical
  have hint : ∀ t : Finset ι, (∀ i ∈ t, Integrable f (ν i).toMeasure) →
      Integrable f (∑ i ∈ t, ν i).toMeasure := fun t ht ↦ by
    induction t using Finset.induction with
    | empty => simp [integrable_zero_measure]
    | insert a t ha iht =>
      rw [Finset.sum_insert ha, toMeasure_add]
      exact (ht a (Finset.mem_insert_self a t)).add_measure
        (iht fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, toMeasure_add, integral_add_measure]
    · rw [ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]
    · exact hf a (Finset.mem_insert_self a s)
    · exact hint s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)

/-- The Dirac point-mass measure `δₓ` as an element of `RegularPosMeasure X`. -/
@[expose]
def dirac (x : X) : RegularPosMeasure X :=
  ⟨Measure.dirac x, inferInstance, inferInstance⟩

@[simp]
theorem toMeasure_dirac (x : X) : (dirac x).toMeasure = Measure.dirac x := rfl

@[simp]
theorem mass_dirac (x : X) : (dirac x).mass = 1 := by
  simp [mass]

theorem integral_dirac {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (x : X) {f : X → E} (hf : StronglyMeasurable f) :
    ∫ y, f y ∂(dirac x).toMeasure = f x :=
  integral_dirac' f x hf

theorem integral_dirac_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E] (x : X) {f : X → E} (hf : Continuous f) :
    ∫ y, f y ∂(dirac x).toMeasure = f x :=
  integral_dirac x hf.stronglyMeasurable

end Algebra

/-! ### Support lemmas for regular positive measures -/

section Support

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- Every nonzero regular positive measure has nonempty topological support. -/
theorem support_nonempty_of_ne_zero {μ : RegularPosMeasure X} (hμ : μ ≠ 0) :
    μ.toMeasure.support.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have h0 : μ.toMeasure Set.univ = 0 := by
    simpa [h] using Measure.measure_compl_support_of_regular (μ := μ.toMeasure)
  exact hμ (RegularPosMeasure.ext (Measure.measure_univ_eq_zero.mp h0))

/-- Every regular probability measure has nonempty topological support. -/
theorem support_nonempty_of_isProbabilityMeasure (μ : RegularPosMeasure X)
    [IsProbabilityMeasure μ.toMeasure] : μ.toMeasure.support.Nonempty :=
  support_nonempty_of_ne_zero fun h ↦ by
    have h1 := measure_univ (μ := μ.toMeasure)
    rw [h, toMeasure_zero] at h1
    simp at h1

/-- A regular probability measure on a `T1` Borel space equals `dirac x` if and only if its
topological support is `{x}`. -/
theorem eq_dirac_iff_support_eq_singleton [T1Space X] [BorelSpace X] [R1Space X]
    (μ : RegularPosMeasure X) [IsProbabilityMeasure μ.toMeasure] (x : X) :
    μ = dirac x ↔ μ.toMeasure.support = {x} := by
  constructor
  · rintro rfl
    ext y
    rw [toMeasure_dirac, Measure.mem_support_iff_forall, Set.mem_singleton_iff]
    constructor
    · intro hy
      by_contra hyx
      have hU : ({x}ᶜ : Set X) ∈ 𝓝 y := isClosed_singleton.isOpen_compl.mem_nhds hyx
      have hpos := hy {x}ᶜ hU
      rw [Measure.dirac_apply' x isClosed_singleton.isOpen_compl.measurableSet] at hpos
      simp at hpos
    · rintro rfl U hU
      have hyU : y ∈ U := mem_of_mem_nhds hU
      calc (0 : ℝ≥0∞) < 1 := zero_lt_one
        _ = Measure.dirac y {y} := by simp
        _ ≤ Measure.dirac y U := measure_mono (Set.singleton_subset_iff.mpr hyU)
  · intro hsupp
    ext s hs
    rw [toMeasure_dirac]
    have hcompl : μ.toMeasure {x}ᶜ = 0 := by
      rw [← hsupp]
      exact Measure.measure_compl_support_of_regular
    have hsing : μ.toMeasure {x} = 1 := by
      have hsum := measure_add_measure_compl (μ := μ.toMeasure) (MeasurableSet.singleton x)
      rw [hcompl, add_zero, measure_univ] at hsum
      exact hsum
    by_cases hx : x ∈ s
    · rw [Measure.dirac_apply' x hs, Set.indicator_of_mem hx, Pi.one_apply]
      refine le_antisymm ((measure_mono (Set.subset_univ s)).trans_eq measure_univ) ?_
      rw [← hsing]
      exact measure_mono (Set.singleton_subset_iff.mpr hx)
    · rw [Measure.dirac_apply' x hs, Set.indicator_of_notMem hx]
      exact measure_mono_null (Set.subset_compl_singleton_iff.mpr hx) hcompl

end Support

/-! ### The cone topology -/

section ConeTopology

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- The cone topology on `RegularPosMeasure X`: the coarsest topology making
`μ ↦ ∫ x, f x ∂μ.toMeasure` continuous for every nonnegative `f : C_c(X, ℝ)` and making
`μ ↦ μ.toMeasure.real Set.univ` continuous. -/
instance instTopologicalSpace : TopologicalSpace (RegularPosMeasure X) :=
  TopologicalSpace.induced
    (fun μ : RegularPosMeasure X ↦
      ((fun f : {f : C_c(X, ℝ) // 0 ≤ f} ↦ ∫ x, f.1 x ∂μ.toMeasure), μ.toMeasure.real Set.univ))
    inferInstance

/-- Convergence in the cone topology is equivalent to convergence of integrals against all
nonnegative compactly supported continuous functions together with convergence of total mass. -/
theorem tendsto_iff {ι : Type*} {l : Filter ι} {μs : ι → RegularPosMeasure X}
    {μ : RegularPosMeasure X} :
    Tendsto μs l (𝓝 μ) ↔
      (∀ f : C_c(X, ℝ), 0 ≤ f →
        Tendsto (fun i ↦ ∫ x, f x ∂(μs i).toMeasure) l (𝓝 (∫ x, f x ∂μ.toMeasure))) ∧
      Tendsto (fun i ↦ (μs i).toMeasure.real Set.univ) l (𝓝 (μ.toMeasure.real Set.univ)) := by
  rw [nhds_induced, tendsto_comap_iff, Prod.tendsto_iff, tendsto_pi_nhds]
  simp only [Function.comp_def, Subtype.forall]

/-- Continuity into `RegularPosMeasure X` is characterized by continuity of all nonnegative
compactly supported integrals and total mass. -/
theorem continuous_iff {Z : Type*} [TopologicalSpace Z] {g : Z → RegularPosMeasure X} :
    Continuous g ↔
      (∀ f : C_c(X, ℝ), 0 ≤ f → Continuous fun z ↦ ∫ x, f x ∂(g z).toMeasure) ∧
      Continuous fun z ↦ (g z).toMeasure.real Set.univ := by
  simp only [continuous_iff_continuousAt, ContinuousAt, tendsto_iff, forall_and]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun f hf z ↦ h1 z f hf, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun z f hf ↦ h1 f hf z, h2⟩

/-- Total mass is continuous in the cone topology. -/
@[fun_prop]
theorem continuous_mass : Continuous (mass (X := X)) :=
  (continuous_iff.mp continuous_id).2

/-- Integration of a nonnegative compactly supported continuous function is continuous in the cone
topology. -/
theorem continuous_integral_of_nonneg (f : C_c(X, ℝ)) (hf : 0 ≤ f) :
    Continuous fun μ : RegularPosMeasure X ↦ ∫ x, f x ∂μ.toMeasure :=
  (continuous_iff.mp continuous_id).1 f hf

/-- Cone convergence implies convergence of integrals against every compactly supported continuous
real function. -/
theorem tendsto_integral_compactlySupported [OpensMeasurableSpace X]
    {ι : Type*} {l : Filter ι} {μs : ι → RegularPosMeasure X} {μ : RegularPosMeasure X}
    (h : Tendsto μs l (𝓝 μ)) (f : C_c(X, ℝ)) :
    Tendsto (fun i ↦ ∫ x, f x ∂(μs i).toMeasure) l (𝓝 (∫ x, f x ∂μ.toMeasure)) := by
  let fpos : C_c(X, ℝ) :=
    ⟨⟨fun x ↦ (f.nnrealPart x : ℝ), NNReal.continuous_coe.comp f.nnrealPart.continuous⟩,
      f.nnrealPart.hasCompactSupport.comp_left NNReal.coe_zero⟩
  let fneg : C_c(X, ℝ) :=
    ⟨⟨fun x ↦ ((-f).nnrealPart x : ℝ), NNReal.continuous_coe.comp (-f).nnrealPart.continuous⟩,
      (-f).nnrealPart.hasCompactSupport.comp_left NNReal.coe_zero⟩
  have hfpos_nonneg : (0 : C_c(X, ℝ)) ≤ fpos := fun x ↦ NNReal.coe_nonneg _
  have hfneg_nonneg : (0 : C_c(X, ℝ)) ≤ fneg := fun x ↦ NNReal.coe_nonneg _
  have hsplit : ∀ ν : RegularPosMeasure X,
      ∫ x, f x ∂ν.toMeasure = ∫ x, fpos x ∂ν.toMeasure - ∫ x, fneg x ∂ν.toMeasure := fun ν ↦ by
    have hfun : (f : X → ℝ) = fun x ↦ fpos x - fneg x := by
      ext x
      simp [fpos, fneg, CompactlySupportedContinuousMap.nnrealPart_apply,
        Real.coe_toNNReal', max_zero_sub_max_neg_zero_eq_self]
    rw [hfun, integral_sub fpos.integrable fneg.integrable]
  simp_rw [hsplit]
  exact ((tendsto_iff.mp h).1 fpos hfpos_nonneg).sub ((tendsto_iff.mp h).1 fneg hfneg_nonneg)

/-- Integration of any compactly supported continuous real function is continuous in the cone
topology. -/
@[fun_prop]
theorem continuous_integral_compactlySupported [OpensMeasurableSpace X] (f : C_c(X, ℝ)) :
    Continuous fun μ : RegularPosMeasure X ↦ ∫ x, f x ∂μ.toMeasure :=
  continuous_iff_continuousAt.mpr fun _ ↦
    tendsto_integral_compactlySupported continuous_id.continuousAt f

/-- **Jewett's bounded continuous convergence lemma (real case).** Convergence in the cone topology
on a locally compact Hausdorff space implies convergence of integrals against every bounded
continuous real function. -/
theorem tendsto_integral_boundedContinuousFunction [T2Space X] [LocallyCompactSpace X]
    [BorelSpace X] {ι : Type*} {l : Filter ι} {μs : ι → RegularPosMeasure X}
    {μ : RegularPosMeasure X} (h : Tendsto μs l (𝓝 μ)) (g : X →ᵇ ℝ) :
    Tendsto (fun i ↦ ∫ x, g x ∂(μs i).toMeasure) l (𝓝 (∫ x, g x ∂μ.toMeasure)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set M : ℝ := ‖g‖ + 1
  have hM_pos : 0 < M := by positivity
  have hδ_pos : 0 < ε / (6 * M) := by positivity
  have hδ_ne : ENNReal.ofReal (ε / (6 * M)) ≠ 0 := (ENNReal.ofReal_pos.mpr hδ_pos).ne'
  obtain ⟨K, -, hKcomp, hKdiff⟩ :=
    MeasurableSet.univ.exists_isCompact_sdiff_lt (measure_ne_top μ.toMeasure Set.univ) hδ_ne
  obtain ⟨χ, hχone, hχcomp, -, hχrange⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hKcomp isOpen_univ (Set.subset_univ _)
  let χc : C_c(X, ℝ) := ⟨χ, hχcomp⟩
  have hχc_nonneg : (0 : C_c(X, ℝ)) ≤ χc := fun x ↦ (hχrange x).1
  let χg : C_c(X, ℝ) := ⟨χ * g.toContinuousMap, HasCompactSupport.mul_right hχcomp⟩
  have hμ_tail : μ.toMeasure.real Set.univ - ∫ x, χc x ∂μ.toMeasure < ε / (6 * M) := by
    have hint : ∫ x, (1 - χc x) ∂μ.toMeasure =
        μ.toMeasure.real Set.univ - ∫ x, χc x ∂μ.toMeasure := by
      rw [integral_sub (integrable_const (1 : ℝ)) χc.integrable, integral_const, smul_eq_mul,
        mul_one]
    rw [← hint]
    have hle : ∫ x, (1 - χc x) ∂μ.toMeasure ≤ ∫ x, (Set.univ \ K).indicator (1 : X → ℝ) x
        ∂μ.toMeasure := by
      refine integral_mono ((integrable_const (1 : ℝ)).sub χc.integrable)
        ((integrable_const (1 : ℝ)).indicator (MeasurableSet.univ.diff hKcomp.measurableSet)) ?_
      intro x
      by_cases hx : x ∈ K
      · have h1 : χc x = 1 := hχone hx
        have hnot : x ∉ Set.univ \ K := fun h ↦ h.2 hx
        simp [h1, Set.indicator_of_notMem hnot]
      · have hmem : x ∈ Set.univ \ K := ⟨Set.mem_univ x, hx⟩
        rw [Set.indicator_of_mem hmem, Pi.one_apply]
        have h0 : 0 ≤ χc x := (hχrange x).1
        linarith
    have hind : ∫ x, (Set.univ \ K).indicator (1 : X → ℝ) x ∂μ.toMeasure =
        μ.toMeasure.real (Set.univ \ K) :=
      integral_indicator_one (MeasurableSet.univ.diff hKcomp.measurableSet)
    calc ∫ x, (1 - χc x) ∂μ.toMeasure
        ≤ μ.toMeasure.real (Set.univ \ K) := by rwa [hind] at hle
      _ < ε / (6 * M) := by
        rw [measureReal_def]
        exact (ENNReal.toReal_lt_of_lt_ofReal hKdiff)
  have htail_lim : Tendsto (fun i ↦ (μs i).toMeasure.real Set.univ - ∫ x, χc x ∂(μs i).toMeasure) l
      (𝓝 (μ.toMeasure.real Set.univ - ∫ x, χc x ∂μ.toMeasure)) :=
    (tendsto_iff.mp h).2.sub ((tendsto_iff.mp h).1 χc hχc_nonneg)
  have hev_tail : ∀ᶠ i in l,
      (μs i).toMeasure.real Set.univ - ∫ x, χc x ∂(μs i).toMeasure < ε / (3 * M) := by
    have hlt : μ.toMeasure.real Set.univ - ∫ x, χc x ∂μ.toMeasure < ε / (3 * M) := by
      linarith [hμ_tail, show ε / (6 * M) < ε / (3 * M) by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith]
    exact htail_lim.eventually (gt_mem_nhds hlt)
  have hev_main : ∀ᶠ i in l,
      |∫ x, χg x ∂(μs i).toMeasure - ∫ x, χg x ∂μ.toMeasure| < ε / 3 := by
    have hlim := tendsto_integral_compactlySupported h χg
    rw [Metric.tendsto_nhds] at hlim
    filter_upwards [hlim (ε / 3) (by positivity)] with i hi
    simpa [Real.dist_eq] using hi
  have hrem_bound : ∀ ν : RegularPosMeasure X,
      |∫ x, g x ∂ν.toMeasure - ∫ x, χg x ∂ν.toMeasure| ≤
        M * (ν.toMeasure.real Set.univ - ∫ x, χc x ∂ν.toMeasure) := fun ν ↦ by
    have hg_int : Integrable (fun x ↦ g x) ν.toMeasure :=
      BoundedContinuousFunction.integrable ν.toFiniteMeasure g
    rw [← integral_sub hg_int χg.integrable]
    have hpoint : ∀ x, |g x - χg x| ≤ M * (1 - χc x) := fun x ↦ by
      have hfactor : g x - χg x = (1 - χc x) * g x := by
        change g x - χ x * g x = (1 - χ x) * g x
        ring
      have hnonneg : 0 ≤ 1 - χc x := sub_nonneg.mpr (hχrange x).2
      rw [hfactor, abs_mul, abs_of_nonneg hnonneg]
      have hgx : |g x| ≤ M := by
        calc |g x| = ‖g x‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖g‖ := g.norm_coe_le_norm x
          _ ≤ M := by linarith
      calc (1 - χc x) * |g x| ≤ (1 - χc x) * M := mul_le_mul_of_nonneg_left hgx hnonneg
        _ = M * (1 - χc x) := mul_comm _ _
    have hint1 : Integrable (fun x ↦ M * (1 - χc x)) ν.toMeasure :=
      ((integrable_const (1 : ℝ)).sub χc.integrable).const_mul M
    calc |∫ x, (g x - χg x) ∂ν.toMeasure|
        ≤ ∫ x, |g x - χg x| ∂ν.toMeasure := abs_integral_le_integral_abs
      _ ≤ ∫ x, M * (1 - χc x) ∂ν.toMeasure :=
          integral_mono (hg_int.sub χg.integrable).abs hint1 hpoint
      _ = M * ∫ x, (1 - χc x) ∂ν.toMeasure := integral_const_mul M _
      _ = M * (ν.toMeasure.real Set.univ - ∫ x, χc x ∂ν.toMeasure) := by
          rw [integral_sub (integrable_const (1 : ℝ)) χc.integrable, integral_const, smul_eq_mul,
            mul_one]
  filter_upwards [hev_tail, hev_main] with i hi_tail hi_main
  rw [Real.dist_eq]
  have h1 := hrem_bound (μs i)
  have h2 := hrem_bound μ
  have h1' : M * ((μs i).toMeasure.real Set.univ - ∫ x, χc x ∂(μs i).toMeasure) < ε / 3 := by
    calc M * ((μs i).toMeasure.real Set.univ - ∫ x, χc x ∂(μs i).toMeasure)
        < M * (ε / (3 * M)) := mul_lt_mul_of_pos_left hi_tail hM_pos
      _ = ε / 3 := by field_simp
  have h2' : M * (μ.toMeasure.real Set.univ - ∫ x, χc x ∂μ.toMeasure) < ε / 3 := by
    calc M * (μ.toMeasure.real Set.univ - ∫ x, χc x ∂μ.toMeasure)
        < M * (ε / (6 * M)) := mul_lt_mul_of_pos_left hμ_tail hM_pos
      _ = ε / 6 := by field_simp
      _ < ε / 3 := by linarith
  have htri : |∫ x, g x ∂(μs i).toMeasure - ∫ x, g x ∂μ.toMeasure| ≤
      |∫ x, g x ∂(μs i).toMeasure - ∫ x, χg x ∂(μs i).toMeasure| +
      |∫ x, χg x ∂(μs i).toMeasure - ∫ x, χg x ∂μ.toMeasure| +
      |∫ x, g x ∂μ.toMeasure - ∫ x, χg x ∂μ.toMeasure| := by
    have hrew : ∫ x, g x ∂(μs i).toMeasure - ∫ x, g x ∂μ.toMeasure =
        (∫ x, g x ∂(μs i).toMeasure - ∫ x, χg x ∂(μs i).toMeasure) +
        (∫ x, χg x ∂(μs i).toMeasure - ∫ x, χg x ∂μ.toMeasure) -
        (∫ x, g x ∂μ.toMeasure - ∫ x, χg x ∂μ.toMeasure) := by ring
    rw [hrew]
    calc |(∫ x, g x ∂(μs i).toMeasure - ∫ x, χg x ∂(μs i).toMeasure) +
            (∫ x, χg x ∂(μs i).toMeasure - ∫ x, χg x ∂μ.toMeasure) -
            (∫ x, g x ∂μ.toMeasure - ∫ x, χg x ∂μ.toMeasure)|
        ≤ |(∫ x, g x ∂(μs i).toMeasure - ∫ x, χg x ∂(μs i).toMeasure) +
            (∫ x, χg x ∂(μs i).toMeasure - ∫ x, χg x ∂μ.toMeasure)| +
            |∫ x, g x ∂μ.toMeasure - ∫ x, χg x ∂μ.toMeasure| := abs_sub _ _
      _ ≤ |∫ x, g x ∂(μs i).toMeasure - ∫ x, χg x ∂(μs i).toMeasure| +
            |∫ x, χg x ∂(μs i).toMeasure - ∫ x, χg x ∂μ.toMeasure| +
            |∫ x, g x ∂μ.toMeasure - ∫ x, χg x ∂μ.toMeasure| := by
            gcongr
            exact abs_add_le _ _
  linarith

/-- **Jewett's bounded continuous convergence lemma (complex case).** Convergence in the cone
topology implies convergence of integrals against every bounded continuous complex function. -/
theorem tendsto_integral_boundedContinuousFunction_complex [T2Space X] [LocallyCompactSpace X]
    [BorelSpace X] {ι : Type*} {l : Filter ι} {μs : ι → RegularPosMeasure X}
    {μ : RegularPosMeasure X} (h : Tendsto μs l (𝓝 μ)) (g : X →ᵇ ℂ) :
    Tendsto (fun i ↦ ∫ x, g x ∂(μs i).toMeasure) l (𝓝 (∫ x, g x ∂μ.toMeasure)) := by
  let gre : X →ᵇ ℝ := g.comp Complex.re Complex.reCLM.lipschitzWith
  let gim : X →ᵇ ℝ := g.comp Complex.im Complex.imCLM.lipschitzWith
  have hre := tendsto_integral_boundedContinuousFunction h gre
  have him := tendsto_integral_boundedContinuousFunction h gim
  have hsplit : ∀ ν : RegularPosMeasure X,
      ∫ x, g x ∂ν.toMeasure =
        ((∫ x, gre x ∂ν.toMeasure : ℝ) : ℂ) +
        ((∫ x, gim x ∂ν.toMeasure : ℝ) : ℂ) * Complex.I := fun ν ↦ by
    have hint : Integrable (fun x ↦ g x) ν.toMeasure :=
      BoundedContinuousFunction.integrable ν.toFiniteMeasure g
    exact (integral_re_add_im hint).symm
  simp_rw [hsplit]
  exact ((Complex.continuous_ofReal.tendsto _).comp hre).add
    (((Complex.continuous_ofReal.tendsto _).comp him).mul_const Complex.I)

/-- Integration of any bounded continuous real function is continuous in the cone topology. -/
@[fun_prop]
theorem continuous_integral_boundedContinuousFunction [T2Space X] [LocallyCompactSpace X]
    [BorelSpace X] (g : X →ᵇ ℝ) :
    Continuous fun μ : RegularPosMeasure X ↦ ∫ x, g x ∂μ.toMeasure :=
  continuous_iff_continuousAt.mpr fun _ ↦
    tendsto_integral_boundedContinuousFunction continuous_id.continuousAt g

/-- Integration of any bounded continuous complex function is continuous in the cone topology. -/
@[fun_prop]
theorem continuous_integral_boundedContinuousFunction_complex [T2Space X] [LocallyCompactSpace X]
    [BorelSpace X] (g : X →ᵇ ℂ) :
    Continuous fun μ : RegularPosMeasure X ↦ ∫ x, g x ∂μ.toMeasure :=
  continuous_iff_continuousAt.mpr fun _ ↦
    tendsto_integral_boundedContinuousFunction_complex continuous_id.continuousAt g

/-- The cone topology on `RegularPosMeasure X` coincides with the narrow (weak) topology inherited
from `FiniteMeasure X`. -/
theorem isEmbedding_toFiniteMeasure [T2Space X] [LocallyCompactSpace X] [BorelSpace X] :
    IsEmbedding (toFiniteMeasure (X := X)) := by
  refine ⟨⟨?_⟩, toFiniteMeasure_injective⟩
  apply le_antisymm
  · rw [← continuous_iff_le_induced, continuous_iff_continuousAt]
    intro μ
    rw [ContinuousAt, FiniteMeasure.tendsto_iff_forall_integral_tendsto]
    intro g
    exact tendsto_integral_boundedContinuousFunction continuous_id.continuousAt g
  · have hF : Continuous fun μ : FiniteMeasure X ↦
        ((fun f : {f : C_c(X, ℝ) // 0 ≤ f} ↦ ∫ x, f.1 x ∂(μ : Measure X)),
          (μ : Measure X).real Set.univ) := by
      refine Continuous.prodMk ?_ ?_
      · refine continuous_pi fun f ↦ ?_
        let fb : X →ᵇ ℝ := f.1.toBoundedContinuousFunction
        exact FiniteMeasure.continuous_integral_boundedContinuousFunction fb
      · have hm : Continuous fun μ : FiniteMeasure X ↦ ∫ x, (1 : X →ᵇ ℝ) x ∂(μ : Measure X) :=
          FiniteMeasure.continuous_integral_boundedContinuousFunction 1
        have hm' : (fun μ : FiniteMeasure X ↦ ∫ x, (1 : X →ᵇ ℝ) x ∂(μ : Measure X)) =
            fun μ : FiniteMeasure X ↦ (μ : Measure X).real Set.univ := by
          ext μ
          simp
        rwa [hm'] at hm
    have hcomp : TopologicalSpace.induced toFiniteMeasure inferInstance ≤
        TopologicalSpace.induced
          ((fun μ : FiniteMeasure X ↦
            ((fun f : {f : C_c(X, ℝ) // 0 ≤ f} ↦ ∫ x, f.1 x ∂(μ : Measure X)),
              (μ : Measure X).real Set.univ)) ∘ toFiniteMeasure) inferInstance := by
      rw [← induced_compose]
      exact induced_mono (continuous_iff_le_induced.mp hF)
    exact hcomp

/-- On a locally compact Hausdorff space, the cone topology on `RegularPosMeasure X` is
Hausdorff. -/
@[expose]
instance t2Space [T2Space X] [LocallyCompactSpace X] [BorelSpace X] :
    T2Space (RegularPosMeasure X) := by
  have huniq : Function.Injective (fun μ : RegularPosMeasure X ↦
      ((fun f : {f : C_c(X, ℝ) // 0 ≤ f} ↦ ∫ x, f.1 x ∂μ.toMeasure),
        μ.toMeasure.real Set.univ)) := by
    intro μ ν h
    have h1 : ∀ f : C_c(X, ℝ), 0 ≤ f → ∫ x, f x ∂μ.toMeasure = ∫ x, f x ∂ν.toMeasure :=
      fun f hf ↦ congrFun (Prod.mk.inj h).1 ⟨f, hf⟩
    refine RegularPosMeasure.ext (Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_)
    let fpos : C_c(X, ℝ) :=
      ⟨⟨fun x ↦ (f.nnrealPart x : ℝ), NNReal.continuous_coe.comp f.nnrealPart.continuous⟩,
        f.nnrealPart.hasCompactSupport.comp_left NNReal.coe_zero⟩
    let fneg : C_c(X, ℝ) :=
      ⟨⟨fun x ↦ ((-f).nnrealPart x : ℝ), NNReal.continuous_coe.comp (-f).nnrealPart.continuous⟩,
        (-f).nnrealPart.hasCompactSupport.comp_left NNReal.coe_zero⟩
    have hfun : (f : X → ℝ) = fun x ↦ fpos x - fneg x := by
      ext x
      simp [fpos, fneg, CompactlySupportedContinuousMap.nnrealPart_apply,
        Real.coe_toNNReal', max_zero_sub_max_neg_zero_eq_self]
    rw [hfun, integral_sub fpos.integrable fneg.integrable,
      integral_sub fpos.integrable fneg.integrable,
      h1 fpos (fun x ↦ NNReal.coe_nonneg _), h1 fneg (fun x ↦ NNReal.coe_nonneg _)]
  exact IsEmbedding.t2Space ⟨⟨rfl⟩, huniq⟩

/-- Addition of regular positive measures is jointly continuous in the cone topology. -/
@[expose]
instance continuousAdd [BorelSpace X] [R1Space X] : ContinuousAdd (RegularPosMeasure X) where
  continuous_add := by
    rw [continuous_iff]
    refine ⟨fun f hf ↦ ?_, ?_⟩
    · have heq : (fun p : RegularPosMeasure X × RegularPosMeasure X ↦
          ∫ x, f x ∂(p.1 + p.2).toMeasure) =
          fun p ↦ ∫ x, f x ∂p.1.toMeasure + ∫ x, f x ∂p.2.toMeasure := by
        ext p
        exact integral_add_measure f.integrable f.integrable
      rw [heq]
      exact ((continuous_integral_of_nonneg f hf).comp continuous_fst).add
        ((continuous_integral_of_nonneg f hf).comp continuous_snd)
    · have heq : (fun p : RegularPosMeasure X × RegularPosMeasure X ↦
          (p.1 + p.2).toMeasure.real Set.univ) =
          fun p ↦ p.1.toMeasure.real Set.univ + p.2.toMeasure.real Set.univ := by
        ext p
        exact measureReal_add_apply
      rw [heq]
      exact (continuous_mass.comp continuous_fst).add (continuous_mass.comp continuous_snd)

/-- Scalar multiplication by `ℝ≥0` is jointly continuous in the cone topology. -/
@[expose]
instance continuousSMul : ContinuousSMul ℝ≥0 (RegularPosMeasure X) where
  continuous_smul := by
    rw [continuous_iff]
    refine ⟨fun f hf ↦ ?_, ?_⟩
    · have heq : (fun p : ℝ≥0 × RegularPosMeasure X ↦ ∫ x, f x ∂(p.1 • p.2).toMeasure) =
          fun p ↦ (p.1 : ℝ) * ∫ x, f x ∂p.2.toMeasure := by
        ext p
        simp [integral_smul_nnreal_measure, NNReal.smul_def]
      rw [heq]
      exact (NNReal.continuous_coe.comp continuous_fst).mul
        ((continuous_integral_of_nonneg f hf).comp continuous_snd)
    · have heq : (fun p : ℝ≥0 × RegularPosMeasure X ↦ (p.1 • p.2).toMeasure.real Set.univ) =
          fun p ↦ (p.1 : ℝ) * p.2.toMeasure.real Set.univ := by
        ext p
        exact mass_smul p.1 p.2
      rw [heq]
      exact (NNReal.continuous_coe.comp continuous_fst).mul (continuous_mass.comp continuous_snd)

/-- The Dirac embedding `x ↦ δₓ` is continuous in the cone topology. -/
@[fun_prop]
theorem continuous_dirac [BorelSpace X] [R1Space X] : Continuous (dirac (X := X)) := by
  rw [continuous_iff]
  refine ⟨fun f _ ↦ ?_, ?_⟩
  · have heq : (fun x : X ↦ ∫ y, f y ∂(dirac x).toMeasure) = fun x ↦ f x := by
      ext x
      exact integral_dirac_continuous x f.continuous
    rw [heq]
    exact f.continuous
  · have heq : (fun x : X ↦ (dirac x).toMeasure.real Set.univ) = fun _ ↦ (1 : ℝ) := by
      ext x
      exact mass_dirac x
    rw [heq]
    exact continuous_const

/-- On a locally compact Hausdorff space, `x ↦ δₓ` is a topological embedding into
`RegularPosMeasure X`. -/
theorem isEmbedding_dirac [T2Space X] [LocallyCompactSpace X] [BorelSpace X] :
    IsEmbedding (dirac (X := X)) := by
  refine ⟨⟨?_⟩, fun x y hxy ↦ ?_⟩
  · refine le_antisymm continuous_dirac.le_induced ?_
    intro U hU
    rw [@isOpen_iff_forall_mem_open X (TopologicalSpace.induced dirac inferInstance)]
    intro x hxU
    obtain ⟨f, hf1, hfc, hfsupp, hfrange⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen isCompact_singleton hU
        (Set.singleton_subset_iff.mpr hxU)
    let fc : C_c(X, ℝ) := ⟨f, hfc⟩
    have hfc_nonneg : (0 : C_c(X, ℝ)) ≤ fc := fun z ↦ (hfrange z).1
    let V : Set (RegularPosMeasure X) := {μ | (1 / 2 : ℝ) < ∫ z, fc z ∂μ.toMeasure}
    have hVopen : IsOpen V :=
      isOpen_lt continuous_const (continuous_integral_of_nonneg fc hfc_nonneg)
    refine ⟨dirac ⁻¹' V, ?_, ⟨V, hVopen, rfl⟩, ?_⟩
    · intro z hz
      have hgz : (1 / 2 : ℝ) < f z := by
        have h' : (1 / 2 : ℝ) < ∫ w, f w ∂(dirac z).toMeasure := hz
        rwa [integral_dirac_continuous z f.continuous] at h'
      have hne : f z ≠ 0 := by linarith
      exact hfsupp (subset_closure (Function.mem_support.mpr hne))
    · have h1 : f x = 1 := hf1 (Set.mem_singleton x)
      change (1 / 2 : ℝ) < ∫ w, f w ∂(dirac x).toMeasure
      rw [integral_dirac_continuous x f.continuous, h1]
      norm_num
  · by_contra hne
    have hmeas : MeasurableSet ({x} : Set X) := isClosed_singleton.measurableSet
    have h1 := congrArg (fun μ : RegularPosMeasure X ↦ μ.toMeasure {x}) hxy
    simp only [toMeasure_dirac, Measure.dirac_apply' _ hmeas, Set.indicator_of_mem
      (Set.mem_singleton x), Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr (Ne.symm hne))]
      at h1
    exact one_ne_zero h1

end ConeTopology

/-! ### Continuous pushforward of regular positive measures -/

section Map

variable {X Y Z : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [R1Space Y]

/-- Pushforward of a finite regular Borel measure along a continuous map `φ : C(X, Y)`. -/
@[expose]
def map (φ : C(X, Y)) (μ : RegularPosMeasure X) : RegularPosMeasure Y :=
  have : IsFiniteMeasure (μ.toMeasure.map φ) := μ.toMeasure.isFiniteMeasure_map φ
  have : (μ.toMeasure.map φ).InnerRegularCompactLTTop :=
    Measure.InnerRegularCompactLTTop.map_of_continuous φ.continuous
  ⟨μ.toMeasure.map φ, inferInstance, inferInstance⟩

@[simp]
theorem toMeasure_map (φ : C(X, Y)) (μ : RegularPosMeasure X) :
    (μ.map φ).toMeasure = μ.toMeasure.map φ := rfl

@[simp]
theorem map_zero (φ : C(X, Y)) : (0 : RegularPosMeasure X).map φ = 0 := by
  ext s _
  simp

@[simp]
theorem map_add [R1Space X] (φ : C(X, Y)) (μ ν : RegularPosMeasure X) :
    (μ + ν).map φ = μ.map φ + ν.map φ := by
  ext s _
  simp [Measure.map_add _ _ φ.continuous.measurable]

@[simp]
theorem map_smul (φ : C(X, Y)) (c : ℝ≥0) (μ : RegularPosMeasure X) :
    (c • μ).map φ = c • (μ.map φ) := by
  ext s hs
  rw [toMeasure_map, toMeasure_smul, toMeasure_smul, toMeasure_map,
    Measure.map_apply φ.continuous.measurable hs, smul_apply, smul_apply,
    Measure.map_apply φ.continuous.measurable hs]

@[simp]
theorem map_dirac [R1Space X] (φ : C(X, Y)) (x : X) :
    (dirac x).map φ = dirac (φ x) := by
  ext s _
  simp [Measure.map_dirac' φ.continuous.measurable]

@[simp]
theorem map_id [R1Space X] (μ : RegularPosMeasure X) :
    μ.map (ContinuousMap.id X) = μ := by
  ext s _
  simp

theorem map_comp [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z] [R1Space Z]
    (ψ : C(Y, Z)) (φ : C(X, Y)) (μ : RegularPosMeasure X) :
    μ.map (ψ.comp φ) = (μ.map φ).map ψ := by
  ext s _
  simp [Measure.map_map ψ.continuous.measurable φ.continuous.measurable]

@[simp]
theorem mass_map (φ : C(X, Y)) (μ : RegularPosMeasure X) :
    (μ.map φ).mass = μ.mass := by
  simp [mass, measureReal_def, Measure.map_apply φ.continuous.measurable MeasurableSet.univ]

/-- Pushforward along a continuous map as an `ℝ≥0`-linear map. -/
@[expose]
def mapLinear [R1Space X] (φ : C(X, Y)) : RegularPosMeasure X →ₗ[ℝ≥0] RegularPosMeasure Y where
  toFun := map φ
  map_add' := fun μ ν ↦ map_add φ μ ν
  map_smul' := fun c μ ↦ map_smul φ c μ

@[simp]
theorem mapLinear_apply [R1Space X] (φ : C(X, Y)) (μ : RegularPosMeasure X) :
    mapLinear φ μ = μ.map φ := rfl

/-- Pushforward along a continuous map is continuous in the cone topology. -/
@[fun_prop]
theorem continuous_map [T2Space X] [LocallyCompactSpace X] (φ : C(X, Y)) :
    Continuous (map φ) := by
  rw [continuous_iff]
  refine ⟨fun f _ ↦ ?_, ?_⟩
  · let g : X →ᵇ ℝ := f.toBoundedContinuousFunction.compContinuous φ
    have heq : (fun μ : RegularPosMeasure X ↦ ∫ y, f y ∂(μ.map φ).toMeasure) =
        fun μ ↦ ∫ x, g x ∂μ.toMeasure := by
      ext μ
      rw [toMeasure_map, integral_map φ.continuous.aemeasurable
        (map_continuous f).aestronglyMeasurable]
      rfl
    rw [heq]
    exact continuous_integral_boundedContinuousFunction g
  · have heq : (fun μ : RegularPosMeasure X ↦ (μ.map φ).toMeasure.real Set.univ) =
        fun μ ↦ μ.toMeasure.real Set.univ := by
      ext μ
      exact mass_map φ μ
    rw [heq]
    exact continuous_mass

end Map

/-! ### Density of finite nonnegative linear combinations of Dirac measures -/

/-- The set `M_F⁺(X)` of finite `ℝ≥0`-linear combinations of Dirac measures. -/
@[expose]
def diracCombinations (X : Type*) [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [R1Space X] : Set (RegularPosMeasure X) :=
  {μ | ∃ (s : Finset X) (c : X → ℝ≥0), μ = ∑ x ∈ s, c x • dirac x}

section Density

variable {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]

theorem zero_mem_diracCombinations : (0 : RegularPosMeasure X) ∈ diracCombinations X :=
  ⟨∅, fun _ ↦ 0, by simp⟩

theorem dirac_mem_diracCombinations (x : X) : dirac x ∈ diracCombinations X :=
  ⟨{x}, fun _ ↦ 1, by simp⟩

/-- Auxiliary lemma: given finitely many compactly supported continuous functions
`f : Fin k → C_c(X, ℝ)` and `ε > 0`, every `μ : RegularPosMeasure X` can be approximated within `ε`
on each `f j` with exact total mass by a finite `ℝ≥0`-linear combination of Dirac measures. -/
private theorem exists_diracCombination_approx (μ : RegularPosMeasure X) {k : ℕ}
    (f : Fin k → C_c(X, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ ν ∈ diracCombinations X,
      ν.toMeasure.real Set.univ = μ.toMeasure.real Set.univ ∧
      ∀ j : Fin k, |∫ x, f j x ∂ν.toMeasure - ∫ x, f j x ∂μ.toMeasure| < ε := by
  classical
  let K : Set X := ⋃ j : Fin k, tsupport (f j)
  have hK : IsCompact K := isCompact_iUnion fun j ↦ (f j).hasCompactSupport
  set M : ℝ := μ.toMeasure.real Set.univ + 1
  have hM_pos : 0 < M := by
    have : 0 ≤ μ.toMeasure.real Set.univ := measureReal_nonneg
    linarith
  set η : ℝ := ε / (2 * M) with hη_def
  have hη_pos : 0 < η := by positivity
  have hnbhd : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, ∀ j : Fin k, |f j y - f j x| < η := fun x ↦ by
    let U : Set X := ⋂ j : Fin k, (f j) ⁻¹' Metric.ball (f j x) η
    refine ⟨U, isOpen_iInter_of_finite fun j ↦ Metric.isOpen_ball.preimage (f j).continuous,
      Set.mem_iInter.mpr fun j ↦ Metric.mem_ball_self hη_pos, fun y hy j ↦ ?_⟩
    simpa [Real.dist_eq] using Set.mem_iInter.mp hy j
  choose U hU_open hxU hU_osc using hnbhd
  obtain ⟨t, ht_cov⟩ := hK.elim_finite_subcover U hU_open fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxU x⟩
  let n : ℕ := t.card
  let e : Fin n ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
  let a : Fin n → X := fun i ↦ (e i : X)
  let A : Fin n → Set X := fun i ↦ K ∩ U (a i)
  let E : Fin n → Set X := fun i ↦ A i \ ⋃ l : Fin n, ⋃ (_ : l < i), A l
  have hA_meas : ∀ i, MeasurableSet (A i) := fun i ↦
    hK.measurableSet.inter (hU_open (a i)).measurableSet
  have hE_meas : ∀ i, MeasurableSet (E i) := fun i ↦
    (hA_meas i).diff (MeasurableSet.iUnion fun l ↦ MeasurableSet.iUnion fun _ ↦ hA_meas l)
  have hE_sub_A : ∀ i, E i ⊆ A i := fun _ ↦ Set.sdiff_subset
  have hE_sub_K : ∀ i, E i ⊆ K := fun i ↦ (hE_sub_A i).trans Set.inter_subset_left
  have hE_disj : Pairwise (Disjoint on E) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hxj.2 (Set.mem_iUnion₂.mpr ⟨i, hlt, hxi.1⟩)
    · exact hxi.2 (Set.mem_iUnion₂.mpr ⟨j, hgt, hxj.1⟩)
  have hE_union : (⋃ i : Fin n, E i) = K := by
    refine Set.Subset.antisymm (Set.iUnion_subset hE_sub_K) fun x hxK ↦ ?_
    have hex : ∃ i : Fin n, x ∈ A i := by
      obtain ⟨y, hy⟩ := Set.mem_iUnion₂.mp (ht_cov hxK)
      obtain ⟨hy_mem, hxUy⟩ := hy
      refine ⟨e.symm ⟨y, hy_mem⟩, hxK, ?_⟩
      simpa [a] using hxUy
    let i0 : Fin n := Fin.find (fun i ↦ x ∈ A i) hex
    have hi0 : x ∈ A i0 := Fin.find_spec (p := fun i ↦ x ∈ A i) hex
    refine Set.mem_iUnion.mpr ⟨i0, hi0, ?_⟩
    intro hmem
    obtain ⟨l, hlt, hxl⟩ := Set.mem_iUnion₂.mp hmem
    exact Fin.find_min (p := fun i ↦ x ∈ A i) hex hlt hxl
  let p : Fin n → X := fun i ↦ if h : (E i).Nonempty then h.choose else a i
  have hp_mem : ∀ i, (E i).Nonempty → p i ∈ E i := fun i h ↦ by simp [p, h, h.choose_spec]
  have hp_osc : ∀ i, ∀ y ∈ E i, ∀ j : Fin k, |f j y - f j (p i)| < 2 * η := fun i y hy j ↦ by
    have hne : (E i).Nonempty := ⟨y, hy⟩
    have hpy : p i ∈ E i := hp_mem i hne
    have hyU : y ∈ U (a i) := (hE_sub_A i hy).2
    have hpU : p i ∈ U (a i) := (hE_sub_A i hpy).2
    have h1 := hU_osc (a i) y hyU j
    have h2 := hU_osc (a i) (p i) hpU j
    calc |f j y - f j (p i)|
        = |(f j y - f j (a i)) - (f j (p i) - f j (a i))| := by ring_nf
      _ ≤ |f j y - f j (a i)| + |f j (p i) - f j (a i)| := abs_sub _ _
      _ < η + η := add_lt_add h1 h2
      _ = 2 * η := by ring
  let w : Fin n → ℝ≥0 := fun i ↦ (μ.toMeasure (E i)).toNNReal
  have hw_coe : ∀ i, (w i : ℝ) = μ.toMeasure.real (E i) := fun _ ↦ rfl
  let ν0 : RegularPosMeasure X := ∑ i : Fin n, w i • dirac (p i)
  have hν0_mem : ν0 ∈ diracCombinations X := by
    let s : Finset X := Finset.univ.image p
    refine ⟨s, fun x ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ p i = x), w i, ?_⟩
    have hsum : ∑ x ∈ s, (∑ i ∈ Finset.univ.filter (fun i ↦ p i = x), w i) • dirac x =
        ∑ x ∈ s, ∑ i ∈ Finset.univ.filter (fun i ↦ p i = x), w i • dirac (p i) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [(Finset.mem_filter.mp hi).2]
    rw [hsum]
    exact (Finset.sum_fiberwise_of_maps_to
      (fun i _ ↦ Finset.mem_image_of_mem p (Finset.mem_univ i))
      (fun i ↦ w i • dirac (p i))).symm
  have hν0_int : ∀ j : Fin k, ∫ x, f j x ∂ν0.toMeasure = ∑ i : Fin n, (w i : ℝ) * f j (p i) := by
    intro j
    rw [show ν0 = ∑ i : Fin n, w i • dirac (p i) from rfl,
      integral_sum Finset.univ (fun i ↦ w i • dirac (p i)) (fun i _ ↦ (f j).integrable)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [toMeasure_smul, integral_smul_nnreal_measure,
      integral_dirac_continuous (p i) (map_continuous (f j))]
    simp [NNReal.smul_def]
  have hbound : ∀ j : Fin k,
      |∑ i : Fin n, (w i : ℝ) * f j (p i) - ∑ i : Fin n, ∫ x in E i, f j x ∂μ.toMeasure| < ε := by
    intro j
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ i : Fin n,
        |(w i : ℝ) * f j (p i) - ∫ x in E i, f j x ∂μ.toMeasure| ≤
          (2 * η) * μ.toMeasure.real (E i) := fun i ↦ by
      by_cases hne : (E i).Nonempty
      · have hconst : (w i : ℝ) * f j (p i) = ∫ _ in E i, f j (p i) ∂μ.toMeasure := by
          rw [setIntegral_const, smul_eq_mul, hw_coe]
        rw [hconst, ← integral_sub (integrableOn_const (hs := measure_ne_top _ _))
          (f j).integrable.integrableOn]
        calc |∫ x in E i, (f j (p i) - f j x) ∂μ.toMeasure|
            ≤ ∫ x in E i, |f j (p i) - f j x| ∂μ.toMeasure := abs_integral_le_integral_abs
          _ ≤ ∫ _ in E i, (2 * η) ∂μ.toMeasure := by
              refine setIntegral_mono_on
                ((integrableOn_const (hs := measure_ne_top _ _)).sub
                  (f j).integrable.integrableOn).abs
                (integrableOn_const (hs := measure_ne_top _ _)) (hE_meas i) fun y hy ↦ ?_
              rw [abs_sub_comm]
              exact (hp_osc i y hy j).le
          _ = (2 * η) * μ.toMeasure.real (E i) := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
      · have hempty : E i = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
        simp [hw_coe, hempty]
    have hsum_E : ∑ i : Fin n, μ.toMeasure.real (E i) ≤ μ.toMeasure.real Set.univ := by
      rw [← measureReal_iUnion_fintype hE_disj hE_meas, hE_union]
      exact measureReal_mono (Set.subset_univ K)
    calc |∑ i : Fin n, ((w i : ℝ) * f j (p i) - ∫ x in E i, f j x ∂μ.toMeasure)|
        ≤ ∑ i : Fin n, |(w i : ℝ) * f j (p i) - ∫ x in E i, f j x ∂μ.toMeasure| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, (2 * η) * μ.toMeasure.real (E i) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (2 * η) * ∑ i : Fin n, μ.toMeasure.real (E i) := by rw [← Finset.mul_sum]
      _ ≤ (2 * η) * μ.toMeasure.real Set.univ :=
          mul_le_mul_of_nonneg_left hsum_E (by positivity)
      _ < (2 * η) * M := mul_lt_mul_of_pos_left (by linarith) (by positivity)
      _ = ε := by simp only [hη_def]; field_simp
  have hint_μ : ∀ j : Fin k,
      ∫ x, f j x ∂μ.toMeasure = ∑ i : Fin n, ∫ x in E i, f j x ∂μ.toMeasure := by
    intro j
    have hsupp : ∫ x, f j x ∂μ.toMeasure = ∫ x in K, f j x ∂μ.toMeasure := by
      rw [← setIntegral_univ, ← Set.union_compl_self K,
        setIntegral_union disjoint_compl_right hK.measurableSet.compl
          (f j).integrable.integrableOn (f j).integrable.integrableOn]
      have hzero : ∫ x in Kᶜ, f j x ∂μ.toMeasure = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
        exact image_eq_zero_of_notMem_tsupport fun h ↦ hx (Set.mem_iUnion.mpr ⟨j, h⟩)
      rw [hzero, add_zero]
    rw [hsupp, ← hE_union,
      integral_iUnion_fintype hE_meas hE_disj fun _ ↦ (f j).integrable.integrableOn]
  have hν0_mass_eq : ν0.toMeasure.real Set.univ = ∑ i : Fin n, μ.toMeasure.real (E i) := by
    change ν0.mass = _
    rw [show ν0 = ∑ i : Fin n, w i • dirac (p i) from rfl, mass_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mass_smul, mass_dirac, mul_one, hw_coe]
  by_cases hKc : Kᶜ.Nonempty
  · obtain ⟨x0, hx0⟩ := hKc
    let w0 : ℝ≥0 := (μ.toMeasure Kᶜ).toNNReal
    have hw0_coe : (w0 : ℝ) = μ.toMeasure.real Kᶜ := rfl
    let ν : RegularPosMeasure X := ν0 + w0 • dirac x0
    have hν_mem : ν ∈ diracCombinations X := by
      obtain ⟨s0, c0, hs0⟩ := hν0_mem
      refine ⟨insert x0 s0, fun x ↦ (if x ∈ s0 then c0 x else 0) + (if x = x0 then w0 else 0),
        ?_⟩
      rw [show ν = ν0 + w0 • dirac x0 from rfl, hs0]
      simp_rw [add_smul]
      rw [Finset.sum_add_distrib]
      congr 1
      · by_cases hx0s : x0 ∈ s0
        · rw [Finset.insert_eq_of_mem hx0s]
          exact (Finset.sum_congr rfl fun x hx ↦ by simp [hx]).symm
        · rw [Finset.sum_insert hx0s, ite_eq_right hx0s, zero_smul, zero_add]
          exact (Finset.sum_congr rfl fun x hx ↦ by simp [hx]).symm
      · rw [Finset.sum_eq_single x0]
        · simp
        · intro x _ hxne
          simp [hxne]
        · intro hnot
          exact absurd (Finset.mem_insert_self x0 s0) hnot
    have hν_mass : ν.toMeasure.real Set.univ = μ.toMeasure.real Set.univ := by
      have hsum_E : ∑ i : Fin n, μ.toMeasure.real (E i) = μ.toMeasure.real K := by
        rw [← hE_union, measureReal_iUnion_fintype hE_disj hE_meas]
      have hK_add : μ.toMeasure.real K + μ.toMeasure.real Kᶜ = μ.toMeasure.real Set.univ := by
        rw [← measureReal_union disjoint_compl_right hK.measurableSet.compl, Set.union_compl_self]
      calc ν.toMeasure.real Set.univ
          = ν0.toMeasure.real Set.univ + (w0 : ℝ) * (dirac x0).mass := by
            rw [show ν = ν0 + w0 • dirac x0 from rfl, toMeasure_add, measureReal_add_apply]
            congr 1
            exact mass_smul w0 (dirac x0)
        _ = μ.toMeasure.real K + μ.toMeasure.real Kᶜ := by
            rw [hν0_mass_eq, hsum_E, hw0_coe, mass_dirac, mul_one]
        _ = μ.toMeasure.real Set.univ := hK_add
    refine ⟨ν, hν_mem, hν_mass, fun j ↦ ?_⟩
    have hfx0 : f j x0 = 0 := by
      have hnot : x0 ∉ tsupport (f j) := fun h ↦ hx0 (Set.mem_iUnion.mpr ⟨j, h⟩)
      exact image_eq_zero_of_notMem_tsupport hnot
    have hint_ν : ∫ x, f j x ∂ν.toMeasure = ∑ i : Fin n, (w i : ℝ) * f j (p i) := by
      rw [show ν = ν0 + w0 • dirac x0 from rfl, toMeasure_add,
        integral_add_measure (f j).integrable (f j).integrable, hν0_int j, toMeasure_smul,
        integral_smul_nnreal_measure,
        integral_dirac_continuous x0 (map_continuous (f j)), hfx0]
      simp
    rw [hint_ν, hint_μ j]
    exact hbound j
  · have hK_univ : K = Set.univ := by
      rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hKc
      exact hKc
    have hν0_mass : ν0.toMeasure.real Set.univ = μ.toMeasure.real Set.univ := by
      rw [hν0_mass_eq, ← measureReal_iUnion_fintype hE_disj hE_meas, hE_union, hK_univ]
    refine ⟨ν0, hν0_mem, hν0_mass, fun j ↦ ?_⟩
    rw [hν0_int j, hint_μ j]
    exact hbound j

/-- Finite `ℝ≥0`-linear combinations of Dirac measures are dense in `RegularPosMeasure X` under the
cone topology. -/
theorem dense_diracCombinations : Dense (diracCombinations X) := by
  classical
  rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
  intro μ
  rw [mem_closure_iff_nhds]
  intro U hU
  rw [nhds_induced, Filter.mem_comap] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hV
  obtain ⟨V1, hV1, V2, hV2, hV12⟩ := hV
  rw [nhds_pi, Filter.mem_pi] at hV1
  obtain ⟨I, hI_fin, t, ht, hIt⟩ := hV1
  let F : Finset {f : C_c(X, ℝ) // 0 ≤ f} := hI_fin.toFinset
  have hε : ∀ g ∈ F, ∃ r > 0, Metric.ball (∫ x, g.1 x ∂μ.toMeasure) r ⊆ t g := fun g _ ↦
    Metric.mem_nhds_iff.mp (ht g)
  choose r hr_pos hr_sub using hε
  obtain ⟨r0, hr0_pos, hr0_sub⟩ := Metric.mem_nhds_iff.mp hV2
  let rs : Finset ℝ := F.attach.image (fun g ↦ r g.1 g.2)
  let ε : ℝ := if h : rs.Nonempty then min r0 (rs.min' h) else r0
  have hε_pos : 0 < ε := by
    by_cases h : rs.Nonempty
    · simp only [ε, dite_eq_left h, lt_min_iff, hr0_pos, true_and]
      have hmem := Finset.min'_mem rs h
      obtain ⟨g, -, hrg⟩ := Finset.mem_image.mp hmem
      rw [← hrg]
      exact hr_pos g.1 g.2
    · simp only [ε, dite_eq_right h]
      exact hr0_pos
  have hε_le_r : ∀ g (hg : g ∈ F), ε ≤ r g hg := fun g hg ↦ by
    have hmem : r g hg ∈ rs := Finset.mem_image.mpr ⟨⟨g, hg⟩, Finset.mem_attach _ _, rfl⟩
    have hne : rs.Nonempty := ⟨_, hmem⟩
    simp only [ε, dite_eq_left hne]
    exact (min_le_right _ _).trans (Finset.min'_le _ _ hmem)
  let e : Fin F.card ≃ F := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
  let fs : Fin F.card → C_c(X, ℝ) := fun j ↦ (e j).1.1
  obtain ⟨ν, hν_mem, hν_mass, hν_approx⟩ := exists_diracCombination_approx μ fs hε_pos
  refine ⟨ν, hVU (hV12 ⟨hIt fun g hg ↦ ?_, hr0_sub ?_⟩), hν_mem⟩
  · have hgF : g ∈ F := hI_fin.mem_toFinset.mpr hg
    have hball : dist (∫ x, g.1 x ∂ν.toMeasure) (∫ x, g.1 x ∂μ.toMeasure) < r g hgF := by
      have hj := hν_approx (e.symm ⟨g, hgF⟩)
      have heq : fs (e.symm ⟨g, hgF⟩) = g.1 := by simp [fs]
      rw [heq, ← Real.dist_eq] at hj
      exact hj.trans_le (hε_le_r g hgF)
    exact hr_sub g hgF hball
  · rw [Metric.mem_ball]
    dsimp only
    rw [hν_mass, dist_self]
    exact hr0_pos

end Density

end RegularPosMeasure

end PaperLib.MeasureTheory
