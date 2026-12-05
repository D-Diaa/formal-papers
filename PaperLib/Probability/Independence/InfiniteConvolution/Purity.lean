module

public import PaperLib.MeasureTheory.Constructions.CantorMeasure
public import PaperLib.Probability.Independence.InfiniteConvolution.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import TauCeti.MeasureTheory.Group.Convolution.Power
public import TauCeti.MeasureTheory.Measure.Decomposition.Atomic

import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.Probability.Independence.ZeroOne

/-!
# Purity of Infinite Convolutions, Jessen–Wintner Trichotomy, and Singular Examples

Purely atomic measures, convolution preservation of atomlessness and Lebesgue singularity, the
Jessen–Wintner purity trichotomy on $\mathbb{R}$, the Riemann–Lebesgue singularity criterion, and
explicit continuous-singular infinite convolutions (Cantor convolution powers and the factorial
Bernoulli convolution).

## Main declarations

* `MeasureTheory.IsPurelyAtomicMeasure`, `MeasureTheory.NullSingletonClass.conv_right`,
  `MeasureTheory.NullSingletonClass.conv_left`,
  `MeasureTheory.Measure.MutuallySingular.conv_of_isPurelyAtomicMeasure_right`.
* `MeasureTheory.HasInfiniteConv.jessenWintner_purity`,
  `MeasureTheory.tendsto_charFun_cocompact_of_absolutelyContinuous`,
  `MeasureTheory.HasInfiniteConv.mutuallySingular_volume_of_not_tendsto_charFun`.
* `MeasureTheory.cantorDigitMeasure`, `MeasureTheory.cantorMeasure_eq_infiniteConv`,
  `MeasureTheory.cantorMeasure_convolutionPower_mutuallySingular_volume`.
* `MeasureTheory.symBernoulli`, `MeasureTheory.factorialBernoulliSeq`,
  `MeasureTheory.factorialBernoulliMeasure`,
  `MeasureTheory.mutuallySingular_factorialBernoulliMeasure_volume`.
* `MeasureTheory.rademacherDigitMeasure`, `MeasureTheory.volume_restrict_Icc_eq_infiniteConv`,
  `MeasureTheory.exists_jessenWintner_three_types_witnesses`.
-/

public section
noncomputable section

open ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal MeasureTheory FourierTransform RealInnerProductSpace Finset

namespace MeasureTheory

/-! ### Purely Atomic Measures and Convolution Atomlessness / Singularity -/

section PurelyAtomic
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- A measure `μ` is purely atomic if `μ Sᶜ = 0` for some countable set `S`. -/
def IsPurelyAtomicMeasure (μ : Measure α) : Prop := ∃ S : Set α, S.Countable ∧ μ Sᶜ = 0

/-- Definitional unfolding of `MeasureTheory.IsPurelyAtomicMeasure`. -/
theorem isPurelyAtomicMeasure_def (μ : Measure α) :
    IsPurelyAtomicMeasure μ = ∃ S : Set α, S.Countable ∧ μ Sᶜ = 0 := by rfl

/-- Logical equivalence characterizing `MeasureTheory.IsPurelyAtomicMeasure`. -/
@[simp, grind =]
theorem isPurelyAtomicMeasure_iff {μ : Measure α} :
    IsPurelyAtomicMeasure μ ↔ ∃ S : Set α, S.Countable ∧ μ Sᶜ = 0 := by rfl

/-- The zero measure is purely atomic. -/
theorem isPurelyAtomicMeasure_zero : IsPurelyAtomicMeasure (0 : Measure α) :=
  ⟨∅, countable_empty, by simp⟩

/-- Every Dirac measure on a space with measurable singletons is purely atomic. -/
theorem isPurelyAtomicMeasure_dirac [MeasurableSingletonClass α] (x : α) :
    IsPurelyAtomicMeasure (Measure.dirac x) := ⟨{x}, countable_singleton x, by simp⟩

/-- Scaling a purely atomic measure preserves pure atomicity. -/
theorem isPurelyAtomicMeasure_smul (c : ℝ≥0∞) {μ : Measure α} (hμ : IsPurelyAtomicMeasure μ) :
    IsPurelyAtomicMeasure (c • μ) :=
  let ⟨S, hSc, hS0⟩ := isPurelyAtomicMeasure_iff.mp hμ; ⟨S, hSc, by simp [hS0]⟩

/-- The sum of two purely atomic measures is purely atomic. -/
theorem isPurelyAtomicMeasure_add {μ ν : Measure α}
    (hμ : IsPurelyAtomicMeasure μ) (hν : IsPurelyAtomicMeasure ν) :
    IsPurelyAtomicMeasure (μ + ν) := by
  obtain ⟨S₁, c₁, h₁⟩ := isPurelyAtomicMeasure_iff.mp hμ
  obtain ⟨S₂, c₂, h₂⟩ := isPurelyAtomicMeasure_iff.mp hν
  refine ⟨S₁ ∪ S₂, c₁.union c₂, ?_⟩
  rw [add_apply, measure_mono_null (compl_subset_compl.mpr subset_union_left) h₁,
    measure_mono_null (compl_subset_compl.mpr subset_union_right) h₂, zero_add]

/-- A countable sum of purely atomic measures is purely atomic. -/
theorem isPurelyAtomicMeasure_sum {ι : Type*} [Countable ι] {μ : ι → Measure α}
    (hμ : ∀ i, IsPurelyAtomicMeasure (μ i)) : IsPurelyAtomicMeasure (Measure.sum μ) := by
  choose S hSc hS0 using fun i ↦ isPurelyAtomicMeasure_iff.mp (hμ i)
  refine ⟨⋃ i, S i, countable_iUnion hSc, ?_⟩
  rw [Measure.sum_apply_of_countable, tsum_eq_zero_iff]
  exact fun i ↦ measure_mono_null (compl_subset_compl.mpr (subset_iUnion S i)) (hS0 i)

/-- Absolute continuity preserves pure atomicity. -/
theorem IsPurelyAtomicMeasure.absolutelyContinuous {μ ν : Measure α}
    (hνμ : ν ≪ μ) (hμ : IsPurelyAtomicMeasure μ) : IsPurelyAtomicMeasure ν :=
  let ⟨S, hSc, hS0⟩ := isPurelyAtomicMeasure_iff.mp hμ; ⟨S, hSc, hνμ hS0⟩

/-- Domination by a purely atomic measure preserves pure atomicity. -/
theorem IsPurelyAtomicMeasure.mono {μ ν : Measure α}
    (hle : ν ≤ μ) (hμ : IsPurelyAtomicMeasure μ) : IsPurelyAtomicMeasure ν :=
  hμ.absolutelyContinuous hle.absolutelyContinuous

/-- Pushforward along a measurable map into a space with measurable singletons is purely atomic.
-/
theorem isPurelyAtomicMeasure_map [MeasurableSingletonClass β] {f : α → β} (hf : Measurable f)
    {μ : Measure α} (hμ : IsPurelyAtomicMeasure μ) : IsPurelyAtomicMeasure (μ.map f) := by
  obtain ⟨S, hSc, hS0⟩ := isPurelyAtomicMeasure_iff.mp hμ
  refine ⟨f '' S, hSc.image f, ?_⟩
  rw [Measure.map_apply hf (hSc.image f).measurableSet.compl]
  exact measure_mono_null (t := Sᶜ) (fun _ hx hxs ↦ hx (mem_image_of_mem f hxs)) hS0

/-- An s-finite measure is purely atomic if and only if its diffuse part vanishes. -/
theorem isPurelyAtomicMeasure_iff_diffusePart_eq_zero [MeasurableSingletonClass α]
    (μ : Measure α) [SFinite μ] : IsPurelyAtomicMeasure μ ↔ Measure.diffusePart μ = 0 := by
  refine ⟨fun hμ ↦ ?_, fun hdiff ↦ ⟨Measure.positiveSingletons μ,
      Measure.countable_positiveSingletons μ, ?_⟩⟩
  · obtain ⟨S, hSc, hS0⟩ := isPurelyAtomicMeasure_iff.mp hμ
    rw [← Measure.measure_univ_eq_zero, ← union_compl_self S]
    exact le_antisymm ((measure_union_le S Sᶜ).trans (by rw [hSc.measure_zero _, measure_mono_null
      Subset.rfl (Measure.diffusePart_absolutelyContinuous μ hS0), add_zero])) zero_le
  · calc μ (Measure.positiveSingletons μ)ᶜ
        = (Measure.atomicPart μ + Measure.diffusePart μ) (Measure.positiveSingletons μ)ᶜ := by
          rw [Measure.atomicPart_add_diffusePart]
      _ = 0 := by rw [hdiff, add_zero, Measure.atomicPart_apply_compl]

/-- A purely atomic s-finite measure equals its atomic part. -/
theorem IsPurelyAtomicMeasure.eq_atomicPart [MeasurableSingletonClass α] {μ : Measure α}
    [SFinite μ] (hμ : IsPurelyAtomicMeasure μ) : μ = Measure.atomicPart μ := by
  have h := Measure.atomicPart_add_diffusePart μ
  rwa [(isPurelyAtomicMeasure_iff_diffusePart_eq_zero μ).mp hμ, add_zero, eq_comm] at h

/-- Only the zero measure is both purely atomic and atomless (`NullSingletonClass`). -/
theorem eq_zero_of_isPurelyAtomicMeasure_of_nullSingletonClass {μ : Measure α}
    (h1 : IsPurelyAtomicMeasure μ) (h2 : NullSingletonClass μ) : μ = 0 := by
  obtain ⟨S, hSc, hS0⟩ := isPurelyAtomicMeasure_iff.mp h1
  rw [← Measure.measure_univ_eq_zero, ← union_compl_self S]
  exact le_antisymm ((measure_union_le S Sᶜ).trans (by rw [hSc.measure_zero μ, hS0, add_zero]))
    zero_le

/-- A purely atomic measure and an atomless measure are mutually singular. -/
theorem IsPurelyAtomicMeasure.mutuallySingular_of_nullSingletonClass {μ ν : Measure α}
    (hμ : IsPurelyAtomicMeasure μ) (hν : NullSingletonClass ν) : μ ⟂ₘ ν :=
  let ⟨S, hSc, hS0⟩ := isPurelyAtomicMeasure_iff.mp hμ
  Measure.MutuallySingular.mk (s := Sᶜ) (t := S) hS0 (hSc.measure_zero ν)
    (by rw [compl_union_self])

end PurelyAtomic

section AtomicAndAtomlessConvolution

/-- Convolution of two purely atomic measures (the second s-finite) is purely atomic. -/
theorem isPurelyAtomicMeasure_conv {G : Type*} [AddMonoid G] [MeasurableSpace G]
    [MeasurableAdd₂ G] [MeasurableSingletonClass G] {μ ν : Measure G} [SFinite ν]
    (hμ : IsPurelyAtomicMeasure μ) (hν : IsPurelyAtomicMeasure ν) :
    IsPurelyAtomicMeasure (μ ∗ ν) := by
  obtain ⟨S₁, c₁, h₁⟩ := isPurelyAtomicMeasure_iff.mp hμ
  obtain ⟨S₂, c₂, h₂⟩ := isPurelyAtomicMeasure_iff.mp hν
  let S : Set G := (fun p : G × G ↦ p.1 + p.2) '' (S₁ ×ˢ S₂)
  have hSm : MeasurableSet S := ((c₁.prod c₂).image _).measurableSet
  refine ⟨S, (c₁.prod c₂).image _, ?_⟩
  rw [← lintegral_indicator_one hSm.compl,
    Measure.lintegral_conv (measurable_one.indicator hSm.compl)]
  refine (lintegral_eq_zero_iff' ((measurable_one.indicator hSm.compl).comp
    measurable_add).lintegral_prod_right'.aemeasurable).mpr ?_
  filter_upwards [ae_iff.mpr h₁] with x hx
  refine (lintegral_eq_zero_iff' ((measurable_one.indicator hSm.compl).comp
    (measurable_const_add x)).aemeasurable).mpr ?_
  filter_upwards [ae_iff.mpr h₂] with y hy
  simp [show x + y ∈ S from ⟨(x, y), ⟨hx, hy⟩, rfl⟩]

/-- Finite sequential convolutions of purely atomic s-finite measures are purely atomic. -/
theorem isPurelyAtomicMeasure_seqConv {G : Type*} [AddCommMonoid G] [MeasurableSpace G]
    [MeasurableAdd₂ G] [MeasurableSingletonClass G] {η : ℕ → Measure G} [∀ k, SFinite (η k)]
    (hη : ∀ k, IsPurelyAtomicMeasure (η k)) : ∀ n : ℕ, IsPurelyAtomicMeasure (seqConv η n)
  | 0 => by rw [seqConv_zero]; exact isPurelyAtomicMeasure_dirac 0
  | n + 1 => by
      rw [seqConv_succ]
      exact isPurelyAtomicMeasure_conv (isPurelyAtomicMeasure_seqConv hη n) (hη n)

/-- Every convolution power of a purely atomic s-finite measure is purely atomic. -/
theorem isPurelyAtomicMeasure_convolutionPower {G : Type*} [AddMonoid G] [MeasurableSpace G]
    [MeasurableAdd₂ G] [MeasurableSingletonClass G] {μ : Measure G} [SFinite μ]
    (hμ : IsPurelyAtomicMeasure μ) : ∀ n : ℕ, IsPurelyAtomicMeasure (μ.convolutionPower n)
  | 0 => by rw [Measure.convolutionPower_zero]; exact isPurelyAtomicMeasure_dirac 0
  | n + 1 => by
      rw [Measure.convolutionPower_succ]
      exact isPurelyAtomicMeasure_conv (isPurelyAtomicMeasure_convolutionPower hμ n) hμ

/-- Convolution on the right with an atomless s-finite measure is atomless. -/
theorem NullSingletonClass.conv_right {G : Type*} [AddGroup G] [MeasurableSpace G]
    [MeasurableAdd₂ G] [MeasurableSingletonClass G] (μ ν : Measure G)
    [SFinite ν] [NullSingletonClass ν] : NullSingletonClass (μ ∗ ν) := ⟨fun x ↦ by
  rw [← lintegral_indicator_one (measurableSet_singleton x),
    Measure.lintegral_conv (measurable_one.indicator (measurableSet_singleton x))]
  have hinner (a : G) : ∫⁻ b : G, ({x} : Set G).indicator (1 : G → ℝ≥0∞) (a + b) ∂ν = 0 := by
    have hind : (fun b : G ↦ ({x} : Set G).indicator (1 : G → ℝ≥0∞) (a + b)) =
        ({-a + x} : Set G).indicator 1 := by
      ext b; by_cases h : b = -a + x
      · subst h; simp
      · simp [h, show a + b ≠ x from fun hab ↦ h (eq_neg_add_iff_add_eq.mpr hab)]
    rw [hind, lintegral_indicator_one (measurableSet_singleton _), measure_singleton]
  simp_rw [hinner, lintegral_zero]⟩

/-- Convolution on the left with an atomless s-finite measure is atomless. -/
theorem NullSingletonClass.conv_left {G : Type*} [AddGroup G] [MeasurableSpace G]
    [MeasurableAdd₂ G] [MeasurableSingletonClass G] (μ ν : Measure G)
    [SFinite μ] [SFinite ν] [NullSingletonClass μ] : NullSingletonClass (μ ∗ ν) := ⟨fun x ↦ by
  have hf : Measurable fun p : G × G ↦ ({x} : Set G).indicator (1 : G → ℝ≥0∞) (p.1 + p.2) :=
    (measurable_one.indicator (measurableSet_singleton x)).comp measurable_add
  rw [← lintegral_indicator_one (measurableSet_singleton x), Measure.conv,
    lintegral_map (measurable_one.indicator (measurableSet_singleton x)) measurable_add,
    lintegral_prod_symm _ hf.aemeasurable]
  have hinner (b : G) : ∫⁻ a : G, ({x} : Set G).indicator (1 : G → ℝ≥0∞) (a + b) ∂μ = 0 := by
    have hind : (fun a : G ↦ ({x} : Set G).indicator (1 : G → ℝ≥0∞) (a + b)) =
        ({x - b} : Set G).indicator 1 := by
      ext a; by_cases h : a = x - b
      · subst h; simp
      · simp [h, show a + b ≠ x from fun hab ↦ h (eq_sub_iff_add_eq.mpr hab)]
    rw [hind, lintegral_indicator_one (measurableSet_singleton _), measure_singleton]
  simp_rw [hinner, lintegral_zero]⟩

/-- Every successor convolution power of an atomless s-finite measure is atomless. -/
theorem nullSingletonClass_convolutionPower_succ {G : Type*} [AddGroup G] [MeasurableSpace G]
    [MeasurableAdd₂ G] [MeasurableSingletonClass G] (μ : Measure G)
    [SFinite μ] [NullSingletonClass μ] (n : ℕ) :
    NullSingletonClass (μ.convolutionPower (n + 1)) :=
  Measure.convolutionPower_succ μ n ▸ NullSingletonClass.conv_right (μ.convolutionPower n) μ

/-- Every positive convolution power (`n ≥ 1`) of an atomless s-finite measure is atomless. -/
theorem nullSingletonClass_convolutionPower {G : Type*} [AddGroup G] [MeasurableSpace G]
    [MeasurableAdd₂ G] [MeasurableSingletonClass G] (μ : Measure G)
    [SFinite μ] [NullSingletonClass μ] {n : ℕ} (hn : 1 ≤ n) :
    NullSingletonClass (μ.convolutionPower n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact nullSingletonClass_convolutionPower_succ μ m

/-- If some factor `η k` with `k < n` is atomless, then `seqConv η n` is atomless. -/
theorem nullSingletonClass_seqConv_of_mem {G : Type*} [AddCommGroup G] [MeasurableSpace G]
    [MeasurableAdd₂ G] [MeasurableSingletonClass G] {η : ℕ → Measure G} [∀ i, SFinite (η i)]
    {k n : ℕ} (hkn : k < n) (hk : NullSingletonClass (η k)) :
    NullSingletonClass (seqConv η n) := by
  induction n with
  | zero => exact (Nat.not_lt_zero k hkn).elim
  | succ m ih =>
      rw [seqConv_succ]; rcases Nat.lt_succ_iff_lt_or_eq.mp hkn with hlt | rfl
      · have := ih hlt; exact NullSingletonClass.conv_left (seqConv η m) (η m)
      · exact NullSingletonClass.conv_right (seqConv η k) (η k)

/-- If an infinite convolution has an atomless factor, then its limit measure is atomless. -/
theorem nullSingletonClass_of_hasInfiniteConv_factor {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {η : ℕ → Measure E} {μ : Measure E} (hconv : HasInfiniteConv η μ)
    {k : ℕ} (hk : NullSingletonClass (η k)) : NullSingletonClass μ := by
  have := hconv.isProbabilityMeasure_factor
  obtain ⟨μ_tail, htail, hfac⟩ := hconv.exists_tail (k + 1)
  have := htail.isProbabilityMeasure_limit
  have := nullSingletonClass_seqConv_of_mem (Nat.lt_succ_self k) hk
  rw [hfac]; exact NullSingletonClass.conv_left (seqConv η (k + 1)) μ_tail

/-- Convolution on the right with a purely atomic measure preserves mutual singularity with
respect to any right-translation-invariant measure. -/
theorem Measure.MutuallySingular.conv_of_isPurelyAtomicMeasure_right {G : Type*} [AddGroup G]
    [MeasurableSpace G] [MeasurableAdd₂ G] {μ ν ρ : Measure G}
    [SFinite ν] [ρ.IsAddRightInvariant] (hμ : μ ⟂ₘ ρ) (hν : IsPurelyAtomicMeasure ν) :
    μ ∗ ν ⟂ₘ ρ := by
  obtain ⟨A, hAm, hμA, hρAc⟩ := hμ
  obtain ⟨S, hSc, hνSc⟩ := isPurelyAtomicMeasure_iff.mp hν
  have := hSc.to_subtype
  let T : Set G := ⋃ y : S, (fun z : G ↦ z + -(y : G)) ⁻¹' Aᶜ
  have hTm : MeasurableSet T :=
    MeasurableSet.iUnion fun y ↦ hAm.compl.preimage (measurable_id.add_const (-(y : G)))
  have hρT : ρ T = 0 := measure_iUnion_null fun y ↦ by
    rw [measure_preimage_add_right ρ (-(y : G)) Aᶜ]; exact hρAc
  have hae₁ : ∀ᵐ x ∂μ, x ∈ Aᶜ := ae_iff.mpr (by simpa using hμA)
  refine Measure.MutuallySingular.symm ⟨T, hTm, hρT, ?_⟩
  rw [← lintegral_indicator_one hTm.compl,
    Measure.lintegral_conv (measurable_one.indicator hTm.compl)]
  refine (lintegral_eq_zero_iff' ((measurable_one.indicator hTm.compl).comp
    measurable_add).lintegral_prod_right'.aemeasurable).mpr ?_
  filter_upwards [hae₁] with x hx
  refine (lintegral_eq_zero_iff' ((measurable_one.indicator hTm.compl).comp
    (measurable_const_add x)).aemeasurable).mpr ?_
  filter_upwards [ae_iff.mpr hνSc] with y hy
  have hmem : x + y ∈ T := mem_iUnion.mpr ⟨⟨y, hy⟩, by simpa [add_assoc] using hx⟩
  simp [hmem]

/-- Convolution on the left with a purely atomic measure preserves mutual singularity with
respect to any left-translation-invariant measure. -/
theorem Measure.MutuallySingular.conv_of_isPurelyAtomicMeasure_left {G : Type*} [AddGroup G]
    [MeasurableSpace G] [MeasurableAdd₂ G] {μ ν ρ : Measure G}
    [SFinite μ] [SFinite ν] [ρ.IsAddLeftInvariant]
    (hμ : IsPurelyAtomicMeasure μ) (hν : ν ⟂ₘ ρ) : μ ∗ ν ⟂ₘ ρ := by
  obtain ⟨A, hAm, hνA, hρAc⟩ := hν
  obtain ⟨S, hSc, hμSc⟩ := isPurelyAtomicMeasure_iff.mp hμ
  have := hSc.to_subtype
  let T : Set G := ⋃ x : S, (fun z : G ↦ -(x : G) + z) ⁻¹' Aᶜ
  have hTm : MeasurableSet T :=
    MeasurableSet.iUnion fun x ↦ hAm.compl.preimage (measurable_const_add (-(x : G)))
  have hρT : ρ T = 0 := measure_iUnion_null fun x ↦ by
    rw [measure_preimage_add ρ (-(x : G)) Aᶜ]; exact hρAc
  have hae₂ : ∀ᵐ y ∂ν, y ∈ Aᶜ := ae_iff.mpr (by simpa using hνA)
  refine Measure.MutuallySingular.symm ⟨T, hTm, hρT, ?_⟩
  have hf : Measurable fun p : G × G ↦ Tᶜ.indicator (1 : G → ℝ≥0∞) (p.1 + p.2) :=
    (measurable_one.indicator hTm.compl).comp measurable_add
  rw [← lintegral_indicator_one hTm.compl, Measure.conv,
    lintegral_map (measurable_one.indicator hTm.compl) measurable_add,
    lintegral_prod_symm _ hf.aemeasurable]
  refine (lintegral_eq_zero_iff' ((measurable_one.indicator hTm.compl).comp
    measurable_add).lintegral_prod_left'.aemeasurable).mpr ?_
  filter_upwards [hae₂] with y hy
  refine (lintegral_eq_zero_iff' ((measurable_one.indicator hTm.compl).comp
    (measurable_add_const y)).aemeasurable).mpr ?_
  filter_upwards [ae_iff.mpr hμSc] with x hx
  have hmem : x + y ∈ T := mem_iUnion.mpr ⟨⟨x, hx⟩, by simpa [neg_add_cancel_left] using hy⟩
  simp [hmem]

end AtomicAndAtomlessConvolution

/-! ### Jessen–Wintner Purity Law and Riemann–Lebesgue Singularity Criterion -/

section JessenWintnerPurity

private lemma countable_addSubgroup_closure {G : Type*} [AddGroup G] {s : Set G}
    (hs : s.Countable) : (AddSubgroup.closure s : Set G).Countable := by
  have := hs.to_subtype
  let φ : List (s × Bool) → G := fun l ↦ (l.map fun p ↦ if p.2 then (p.1 : G) else -(p.1 : G)).sum
  have hrev (l : List (s × Bool)) : φ (l.map fun p ↦ (p.1, !p.2)).reverse = -φ l := by
    induction l with
    | nil => simp [φ]
    | cons a t ih =>
        simp only [φ, List.map_cons, List.sum_cons, neg_add_rev, List.reverse_cons,
          List.map_append, List.sum_append]
        rw [← ih]; cases a.2 <;> simp [φ]
  exact (countable_range φ).mono fun g hg ↦ AddSubgroup.closure_induction
    (p := fun x _ ↦ x ∈ Set.range φ) (fun x hx ↦ ⟨[(⟨x, hx⟩, true)], by simp [φ]⟩)
    ⟨[], by simp [φ]⟩ (fun _ _ _ _ ⟨l₁, h₁⟩ ⟨l₂, h₂⟩ ↦ ⟨l₁ ++ l₂, by simp [φ, ← h₁, ← h₂]⟩)
    (fun _ _ ⟨l, hl⟩ ↦ ⟨_, hl ▸ hrev l⟩) hg

private lemma tendsto_charFun_one_of_hasInfiniteConv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {η : ℕ → Measure E} {μ : Measure E} (hconv : HasInfiniteConv η μ) (t : E) :
    Tendsto (fun k ↦ charFun (η k) t) atTop (𝓝 1) := by
  have := hconv.isProbabilityMeasure_factor
  let P := Measure.infinitePi η
  have hX (k : ℕ) : AEMeasurable (fun ω : ℕ → E ↦ ω k) P := (measurable_pi_apply k).aemeasurable
  have hind : iIndepFun (fun k (ω : ℕ → E) ↦ ω k) P :=
    iIndepFun_infinitePi (X := fun _ (x : E) ↦ x) (fun _ ↦ measurable_id)
  have hmap (k : ℕ) : P.map (fun ω : ℕ → E ↦ ω k) = η k := Measure.infinitePi_map_eval η k
  have hω0 : ∀ᵐ ω ∂P, Tendsto (fun k ↦ Complex.exp (⟪ω k, t⟫ * Complex.I)) atTop (𝓝 1) := by
    filter_upwards [ae_exists_tendsto_of_hasInfiniteConv hX hind hmap hconv] with ω ⟨s, hs⟩
    have hzero : Tendsto (fun k ↦ ω k) atTop (𝓝 0) := by
      simpa [Finset.sum_range_succ, sub_self] using (hs.comp (tendsto_add_atTop_nat 1)).sub hs
    rw [show (1 : ℂ) = Complex.exp (⟪(0 : E), t⟫ * Complex.I) by simp]
    exact ((by fun_prop : Continuous fun x : E ↦ Complex.exp (⟪x, t⟫ * Complex.I)).tendsto
      0).comp hzero
  simp_rw [fun k ↦ show charFun (η k) t = ∫ ω : ℕ → E, Complex.exp (⟪ω k, t⟫ * Complex.I) ∂P from
    by rw [← hmap k, charFun_apply, integral_map (hX k) (by fun_prop)]]
  rw [show (1 : ℂ) = ∫ _ : ℕ → E, (1 : ℂ) ∂P by simp]
  exact tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun k ↦ (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      ((continuous_apply k).inner continuous_const)).mul continuous_const)).aestronglyMeasurable)
    (integrable_const _) (fun _ ↦ ae_of_all _ fun ω ↦ by rw [Complex.norm_exp_ofReal_mul_I]) hω0

private lemma norm_pow_sub_one_le {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ∀ r : ℕ, ‖z ^ r - 1‖ ≤ (r : ℝ) * ‖z - 1‖
  | 0 => by simp
  | r + 1 => by
      calc ‖z ^ (r + 1) - 1‖ = ‖z ^ r * (z - 1) + (z ^ r - 1)‖ := by ring_nf
        _ ≤ ‖z ^ r‖ * ‖z - 1‖ + ‖z ^ r - 1‖ := (norm_add_le _ _).trans_eq (by rw [norm_mul])
        _ ≤ 1 * ‖z - 1‖ + (r : ℝ) * ‖z - 1‖ := add_le_add (mul_le_mul_of_nonneg_right
            (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg z) hz) (norm_nonneg _))
            (norm_pow_sub_one_le hz r)
        _ = ((r + 1 : ℕ) : ℝ) * ‖z - 1‖ := by push_cast; ring

/-- Interleaving a convergent infinite convolution sequence `n` times (`n ≥ 1`) converges to the
`n`-th convolution power `μ.convolutionPower n`. -/
theorem HasInfiniteConv.convolutionPower {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {η : ℕ → Measure E} {μ : Measure E} (hconv : HasInfiniteConv η μ) {n : ℕ} (hn : 1 ≤ n) :
    HasInfiniteConv (fun k ↦ η (k / n)) (μ.convolutionPower n) := by
  have hη := hconv.isProbabilityMeasure_factor
  have hμ := hconv.isProbabilityMeasure_limit
  rw [hasInfiniteConv_iff_tendsto_prod_charFun]
  refine ⟨fun k ↦ hη (k / n), inferInstance, fun t ↦ ?_⟩
  have hconst (q r : ℕ) (hr : r ≤ n) : ∀ k ∈ Finset.Ico (n * q) (n * q + r),
      charFun (η (k / n)) t = charFun (η q) t := fun k hk ↦ by
    have hk' := Finset.mem_Ico.mp hk
    obtain ⟨i, hi, rfl⟩ : ∃ i < r, k = n * q + i := ⟨k - n * q, by omega, by omega⟩
    rw [Nat.mul_add_div hn, Nat.div_eq_of_lt (hi.trans_le hr), add_zero]
  have hblock (q : ℕ) : ∏ k ∈ Finset.range (n * q), charFun (η (k / n)) t =
      (∏ j ∈ Finset.range q, charFun (η j) t) ^ n := by
    induction q with
    | zero => simp
    | succ q ih =>
        rw [Nat.mul_succ, ← Finset.prod_range_mul_prod_Ico _ (Nat.le_add_right (n * q) n), ih,
          Finset.prod_congr rfl (hconst q n le_rfl), Finset.prod_const, Nat.card_Ico,
          Nat.add_sub_cancel_left, Finset.prod_range_succ, mul_pow]
  have hdiv : Tendsto (fun N : ℕ ↦ N / n) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b * n, fun N hN ↦ (Nat.le_div_iff_mul_le hn).mpr hN⟩
  have hmain : Tendsto (fun N : ℕ ↦ (∏ j ∈ Finset.range (N / n), charFun (η j) t) ^ n)
      atTop (𝓝 (charFun (μ.convolutionPower n) t)) := by
    rw [Measure.charFun_convolutionPower μ n t]
    exact ((hconv.tendsto_prod_charFun t).comp hdiv).pow n
  have hrem : Tendsto (fun N : ℕ ↦ charFun (η (N / n)) t ^ (N % n)) atTop (𝓝 1) := by
    have h1 := (tendsto_charFun_one_of_hasInfiniteConv hconv t).comp hdiv
    rw [tendsto_iff_norm_sub_tendsto_zero] at h1 ⊢
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦
      (norm_pow_sub_one_le (norm_charFun_le_one (μ := η (N / n)) t) (N % n)).trans
        (mul_le_mul_of_nonneg_right (show ((N % n : ℕ) : ℝ) ≤ (n : ℝ) from
          by exact_mod_cast (Nat.mod_lt N hn).le) (norm_nonneg _)))
      (by simpa using h1.const_mul (n : ℝ))
  have hprod_eq (N : ℕ) : ∏ k ∈ Finset.range N, charFun (η (k / n)) t =
      (∏ j ∈ Finset.range (N / n), charFun (η j) t) ^ n * charFun (η (N / n)) t ^ (N % n) := by
    conv_lhs => rw [← Nat.div_add_mod N n,
      ← Finset.prod_range_mul_prod_Ico _ (Nat.le_add_right (n * (N / n)) (N % n)), hblock]
    rw [Finset.prod_congr rfl (hconst (N / n) (N % n) (Nat.mod_lt N hn).le), Finset.prod_const,
      Nat.card_Ico, Nat.add_sub_cancel_left]
  simp_rw [hprod_eq]; simpa only [mul_one] using hmain.mul hrem

private lemma measurable_sum_tail {Ω : Type*} {_ : MeasurableSpace Ω}
    (Y : ℕ → Ω → ℝ) (hY : ∀ j, Measurable (Y j)) (m : ℕ) :
    Measurable (fun ω ↦ ∑ j ∈ Finset.range m, Y j ω) :=
  Finset.measurable_sum (Finset.range m) fun j _ ↦ hY j

private lemma measurable_limUnder_tail {Ω : Type*} {_ : MeasurableSpace Ω}
    (S : ℕ → Ω → ℝ) (hS : ∀ m, Measurable (S m)) :
    MeasurableSet {ω | ∃ c, Tendsto (fun m ↦ S m ω) atTop (𝓝 c)} ∧
      Measurable (fun ω ↦ limUnder atTop (fun m ↦ S m ω)) :=
  ⟨StronglyMeasurable.measurableSet_exists_tendsto fun m ↦ (hS m).stronglyMeasurable,
   (StronglyMeasurable.limUnder fun m ↦ (hS m).stronglyMeasurable).measurable⟩

/-- **Kolmogorov 0–1 Law for Shift-Invariant Borel Sets**: every Borel set invariant under
translation by the countable subgroup generated by `⋃ k, positiveSingletons (η k)` has
`μ`-measure `0` or `1`. -/
theorem HasInfiniteConv.measure_eq_zero_or_one_of_invariant_positiveSingletons
    {η : ℕ → Measure ℝ} {μ : Measure ℝ} (hη : ∀ k, IsPurelyAtomicMeasure (η k))
    (hconv : HasInfiniteConv η μ) {B : Set ℝ} (hBm : MeasurableSet B)
    (hBinv : ∀ g ∈ AddSubgroup.closure (⋃ k : ℕ, Measure.positiveSingletons (η k)),
      ∀ x : ℝ, x + g ∈ B ↔ x ∈ B) : μ B = 0 ∨ μ B = 1 := by
  have := hconv.isProbabilityMeasure_factor
  have := hconv.isProbabilityMeasure_limit
  let S : ℕ → Set ℝ := fun k ↦ Measure.positiveSingletons (η k)
  let G : AddSubgroup ℝ := AddSubgroup.closure (⋃ k : ℕ, S k)
  have hSk_count (k : ℕ) : (S k).Countable := Measure.countable_positiveSingletons (η k)
  have hSk_compl (k : ℕ) : η k (S k)ᶜ = 0 := by
    conv_lhs => rw [(hη k).eq_atomicPart]
    exact Measure.atomicPart_apply_compl (η k)
  let Ω := ℕ → ℝ; let P : Measure Ω := Measure.infinitePi η
  let X : ℕ → Ω → ℝ := fun k ω ↦ ω k
  have hX_meas (k : ℕ) : Measurable (X k) := measurable_pi_apply k
  have hind : iIndepFun X P :=
    iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id)
  have hmap (k : ℕ) : P.map (X k) = η k := Measure.infinitePi_map_eval η k
  let s : ℕ → MeasurableSpace Ω := fun k ↦ MeasurableSpace.comap (X k) inferInstance
  let mTail : ℕ → MeasurableSpace Ω := fun n ↦ ⨆ i ≥ n, s i
  have hmTail_le {m n : ℕ} (hmn : m ≤ n) : mTail n ≤ mTail m :=
    iSup₂_le fun i hi ↦ le_iSup₂ (f := fun i (_ : m ≤ i) ↦ s i) i (hmn.trans hi)
  let S_tail : ℕ → ℕ → Ω → ℝ := fun n m ω ↦ ∑ j ∈ Finset.range m, ω (n + j)
  have htail_split (a d r : ℕ) (ω : Ω) :
      S_tail a (d + r) ω = (∑ j ∈ Finset.range d, ω (a + j)) + S_tail (a + d) r ω := by
    simp only [S_tail, ← Finset.sum_range_add_sum_Ico _ (Nat.le_add_right d r),
      Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [Nat.add_assoc]
  have hS_tail_meas (n m : ℕ) : Measurable[mTail n] (S_tail n m) :=
    @measurable_sum_tail Ω (mTail n) (fun j ↦ X (n + j)) (fun j ↦
      (comap_measurable (X (n + j))).mono
        (le_iSup₂ (f := fun i (_ : n ≤ i) ↦ s i) (n + j) (Nat.le_add_right n j)) le_rfl) m
  have hCL (n : ℕ) := @measurable_limUnder_tail Ω (mTail n) (S_tail n) (hS_tail_meas n)
  let C_tail : ℕ → Set Ω := fun n ↦ {ω | ∃ c : ℝ, Tendsto (fun m ↦ S_tail n m ω) atTop (𝓝 c)}
  let L_tail : ℕ → Ω → ℝ := fun n ω ↦ limUnder atTop (fun m ↦ S_tail n m ω)
  let E_tail : ℕ → Set Ω := fun n ↦
    (⋂ k : {k : ℕ // n ≤ k}, X k.1 ⁻¹' S k.1) ∩ C_tail n ∩ L_tail n ⁻¹' B
  have hE_tail_meas (n : ℕ) : MeasurableSet[mTail n] (E_tail n) :=
    ((MeasurableSet.iInter fun k ↦ (le_iSup₂ (f := fun i (_ : n ≤ i) ↦ s i) k.1 k.2) _
      ((comap_measurable (X k.1)) (hSk_count k.1).measurableSet)).inter (hCL n).1).inter
      ((hCL n).2 hBm)
  have hE_mono {m n : ℕ} (hmn : m ≤ n) : E_tail m ⊆ E_tail n := fun ω ⟨⟨hSω, ⟨c, hc⟩⟩, hBω⟩ ↦ by
    have hSω' (k : ℕ) (hk : m ≤ k) : ω k ∈ S k := mem_iInter.mp hSω ⟨k, hk⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    let pref : ℝ := ∑ j ∈ Finset.range d, ω (m + j)
    have htend : Tendsto (fun r ↦ S_tail (m + d) r ω) atTop (𝓝 (c - pref)) :=
      ((hc.comp ((tendsto_add_atTop_nat d).congr fun r ↦ add_comm r d)).sub_const pref).congr
        fun r ↦ by dsimp only [Function.comp_def]; rw [htail_split m d r ω]; ring
    have hprefG : pref ∈ G := AddSubgroup.sum_mem G fun j _ ↦
      AddSubgroup.subset_closure (mem_iUnion.mpr ⟨m + j, hSω' (m + j) (Nat.le_add_right m j)⟩)
    refine ⟨⟨mem_iInter.mpr fun k ↦ hSω' k.1 (hmn.trans k.2), ⟨c - pref, htend⟩⟩, ?_⟩
    change L_tail (m + d) ω ∈ B; dsimp only [L_tail]; rw [htend.limUnder_eq]
    change L_tail m ω ∈ B at hBω; dsimp only [L_tail] at hBω; rw [hc.limUnder_eq] at hBω
    exact (hBinv pref hprefG (c - pref)).mp (by simpa [sub_add_cancel] using hBω)
  let t : Set Ω := ⋃ n : ℕ, E_tail n
  have ht_tail : MeasurableSet[limsup s atTop] t := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat, MeasurableSpace.measurableSet_iInf]; intro N
    have ht_eq : t = ⋃ n : {n : ℕ // N ≤ n}, E_tail n.1 := by
      ext ω; simp only [t, mem_iUnion, Subtype.exists]
      exact ⟨fun ⟨n, hn⟩ ↦ ⟨max n N, le_max_right n N, hE_mono (le_max_left n N) hn⟩,
        fun ⟨n, _, hn⟩ ↦ ⟨n, hn⟩⟩
    rw [ht_eq]; exact MeasurableSet.iUnion fun n ↦ hmTail_le n.2 _ (hE_tail_meas n.1)
  have hzero_one := ProbabilityTheory.measure_zero_or_one_of_measurableSet_limsup_atTop
    (fun k ↦ (hX_meas k).comap_le) hind.iIndep ht_tail
  have hlaw : HasLaw (L_tail 0) μ P := by
    simpa [L_tail, S_tail, X] using
      hasLaw_limUnder_of_hasInfiniteConv (fun k ↦ (hX_meas k).aemeasurable) hind hmap hconv
  have hae_S : ∀ᵐ ω ∂P, ∀ k : ℕ, ω k ∈ S k := ae_all_iff.mpr fun k ↦ ae_iff.mpr (by
    rw [show {a : Ω | a k ∉ S k} = X k ⁻¹' (S k)ᶜ from rfl,
      ← Measure.map_apply (hX_meas k) (hSk_count k).measurableSet.compl, hmap k]
    exact hSk_compl k)
  have hae_conv : ∀ᵐ ω ∂P, ∃ c : ℝ, Tendsto (fun m ↦ S_tail 0 m ω) atTop (𝓝 c) := by
    simpa [S_tail, X] using
      ae_exists_tendsto_of_hasInfiniteConv (fun k ↦ (hX_meas k).aemeasurable) hind hmap hconv
  have hae_eq : (L_tail 0 ⁻¹' B : Set Ω) =ᵐ[P] t := by
    filter_upwards [hae_S, hae_conv] with ω hSω ⟨c, hc⟩
    change L_tail 0 ω ∈ B ↔ ω ∈ t
    refine ⟨fun hB ↦ mem_iUnion.mpr ⟨0, ⟨⟨mem_iInter.mpr fun k ↦ hSω k.1, ⟨c, hc⟩⟩, hB⟩⟩,
      fun ht ↦ ?_⟩
    rcases mem_iUnion.mp ht with ⟨n, ⟨⟨_, ⟨cn, hcn⟩⟩, hBn⟩⟩
    let pref : ℝ := ∑ j ∈ Finset.range n, ω j
    have heq_c : c = pref + cn := tendsto_nhds_unique ((hc.comp ((tendsto_add_atTop_nat n).congr
      fun r ↦ add_comm r n)).congr fun r ↦ by
        dsimp only [Function.comp_def]; simpa [pref] using htail_split 0 n r ω)
      (tendsto_const_nhds.add hcn)
    have hprefG : pref ∈ G := AddSubgroup.sum_mem G fun j _ ↦
      AddSubgroup.subset_closure (mem_iUnion.mpr ⟨j, hSω j⟩)
    dsimp only [L_tail]; rw [hc.limUnder_eq, heq_c, add_comm]
    change L_tail n ω ∈ B at hBn; dsimp only [L_tail] at hBn; rw [hcn.limUnder_eq] at hBn
    exact (hBinv pref hprefG cn).mpr hBn
  rwa [← hlaw.map_eq, Measure.map_apply_of_aemeasurable hlaw.aemeasurable hBm,
    measure_congr hae_eq]

/-- **Jessen–Wintner Atomic vs. Atomless Dichotomy**. -/
theorem HasInfiniteConv.isPurelyAtomicMeasure_or_nullSingletonClass
    {η : ℕ → Measure ℝ} {μ : Measure ℝ} (hη : ∀ k, IsPurelyAtomicMeasure (η k))
    (hconv : HasInfiniteConv η μ) : IsPurelyAtomicMeasure μ ∨ NullSingletonClass μ := by
  have := hconv.isProbabilityMeasure_limit
  let G : AddSubgroup ℝ := AddSubgroup.closure (⋃ k : ℕ, Measure.positiveSingletons (η k))
  have hGc : (G : Set ℝ).Countable := countable_addSubgroup_closure (countable_iUnion fun k ↦
    have := hconv.isProbabilityMeasure_factor k; Measure.countable_positiveSingletons (η k))
  let B : Set ℝ := (fun p : ℝ × ℝ ↦ p.1 + p.2) '' (Measure.positiveSingletons μ ×ˢ (G : Set ℝ))
  have hBc : B.Countable := ((Measure.countable_positiveSingletons μ).prod hGc).image _
  have hBinv : ∀ g ∈ G, ∀ x : ℝ, x + g ∈ B ↔ x ∈ B := fun g hg x ↦
    ⟨fun ⟨⟨a, h⟩, ⟨ha, hh⟩, heq⟩ ↦
        ⟨(a, h - g), ⟨ha, G.sub_mem hh hg⟩, by dsimp at heq ⊢; linarith⟩,
     fun ⟨⟨a, h⟩, ⟨ha, hh⟩, heq⟩ ↦
        ⟨(a, h + g), ⟨ha, G.add_mem hh hg⟩, by dsimp at heq ⊢; linarith⟩⟩
  rcases hconv.measure_eq_zero_or_one_of_invariant_positiveSingletons hη hBc.measurableSet hBinv
    with h0 | h1
  · refine Or.inr ⟨fun x ↦ by_contra fun hx ↦ ?_⟩
    exact hx (measure_mono_null (singleton_subset_iff.mpr (show x ∈ B from
      ⟨(x, 0), ⟨(Measure.mem_positiveSingletons_iff μ x).mpr hx, G.zero_mem⟩, add_zero x⟩)) h0)
  · exact Or.inl ⟨B, hBc, by rw [measure_compl hBc.measurableSet (measure_ne_top μ B), h1,
      measure_univ, tsub_self]⟩

/-- **Jessen–Wintner Singularity vs. Absolute Continuity Dichotomy**. -/
theorem HasInfiniteConv.mutuallySingular_or_absolutelyContinuous_volume
    {η : ℕ → Measure ℝ} {μ : Measure ℝ} (hη : ∀ k, IsPurelyAtomicMeasure (η k))
    (hconv : HasInfiniteConv η μ) : μ ⟂ₘ volume ∨ μ ≪ volume := by
  have := hconv.isProbabilityMeasure_limit
  let G : AddSubgroup ℝ := AddSubgroup.closure (⋃ k : ℕ, Measure.positiveSingletons (η k))
  have hGc : (G : Set ℝ).Countable := countable_addSubgroup_closure (countable_iUnion fun k ↦
    have := hconv.isProbabilityMeasure_factor k; Measure.countable_positiveSingletons (η k))
  have := hGc.to_subtype
  obtain ⟨E₀, hE₀m, hsingE₀, hvolE₀c⟩ := Measure.mutuallySingular_singularPart μ volume
  let B : Set ℝ := ⋃ g : G, (fun x : ℝ ↦ x - (g : ℝ)) ⁻¹' E₀ᶜ
  have hBm : MeasurableSet B :=
    MeasurableSet.iUnion fun g ↦ hE₀m.compl.preimage (measurable_id.sub_const (g : ℝ))
  have hvolB : volume B = 0 := measure_iUnion_null fun g ↦ by
    rw [show ((fun x : ℝ ↦ x - (g : ℝ)) ⁻¹' E₀ᶜ) = (fun x : ℝ ↦ x + -(g : ℝ)) ⁻¹' E₀ᶜ from
      by ext x; simp [sub_eq_add_neg], measure_preimage_add_right volume (-(g : ℝ)) E₀ᶜ]
    exact hvolE₀c
  have hBinv : ∀ h ∈ G, ∀ x : ℝ, x + h ∈ B ↔ x ∈ B := fun h hh x ↦ by
    simp only [B, mem_iUnion, mem_preimage, Subtype.exists]
    exact ⟨fun ⟨g, hg, hm⟩ ↦ ⟨g - h, G.sub_mem hg hh,
        by rwa [show x - (g - h) = x + h - g by ring]⟩,
      fun ⟨g, hg, hm⟩ ↦ ⟨g + h, G.add_mem hg hh, by rwa [show x + h - (g + h) = x - g by ring]⟩⟩
  rcases hconv.measure_eq_zero_or_one_of_invariant_positiveSingletons hη hBm hBinv with h0 | h1
  · right; rw [← Measure.singularPart_eq_zero μ volume, ← Measure.measure_univ_eq_zero]
    have hsing_S₀ : μ.singularPart volume E₀ᶜ = 0 := measure_mono_null
      (fun x hx ↦ mem_iUnion.mpr ⟨⟨0, G.zero_mem⟩, by simpa using hx⟩)
      (le_antisymm ((Measure.singularPart_le μ volume B).trans_eq h0) zero_le)
    rw [← union_compl_self E₀ᶜ]
    exact le_antisymm ((measure_union_le E₀ᶜ (E₀ᶜ)ᶜ).trans (by
      rw [hsing_S₀, zero_add]; simpa using hsingE₀)) zero_le
  · left; exact ⟨Bᶜ, hBm.compl,
      by rw [measure_compl hBm (measure_ne_top μ B), h1, measure_univ, tsub_self],
      by simpa using hvolB⟩

/-- **Jessen–Wintner Purity Trichotomy**: an infinite convolution `μ` of purely atomic probability
measures on `ℝ` is purely atomic, continuous singular, or absolutely continuous. -/
theorem HasInfiniteConv.jessenWintner_purity
    {η : ℕ → Measure ℝ} {μ : Measure ℝ} (hη : ∀ k, IsPurelyAtomicMeasure (η k))
    (hconv : HasInfiniteConv η μ) :
    IsPurelyAtomicMeasure μ ∨ (NullSingletonClass μ ∧ μ ⟂ₘ volume) ∨ μ ≪ volume := by
  rcases hconv.isPurelyAtomicMeasure_or_nullSingletonClass hη with hat | hnull
  · exact Or.inl hat
  · rcases hconv.mutuallySingular_or_absolutelyContinuous_volume hη with hsing | hac
    · exact Or.inr (Or.inl ⟨hnull, hsing⟩)
    · exact Or.inr (Or.inr hac)

/-- **Riemann–Lebesgue lemma**: if `μ ≪ volume` is finite on `ℝ`, `charFun μ t → 0` at `∞`. -/
theorem tendsto_charFun_cocompact_of_absolutelyContinuous (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : μ ≪ volume) : Tendsto (charFun μ) (cocompact ℝ) (𝓝 0) := by
  let f : ℝ → ℂ := fun x ↦ ((μ.rnDeriv volume x).toReal : ℂ)
  have hchar (t : ℝ) : charFun μ t =
      ∫ v : ℝ, Real.fourierChar (-(v * (-(2 * Real.pi)⁻¹ * t))) • f v := by
    have hdec : μ = volume.withDensity (μ.rnDeriv volume) := by
      have h := Measure.haveLebesgueDecomposition_add μ volume
      rwa [Measure.singularPart_eq_zero_of_ac hμ, zero_add] at h
    rw [charFun_apply_real, hdec, integral_withDensity_eq_integral_toReal_smul
      (Measure.measurable_rnDeriv μ volume) (Measure.rnDeriv_lt_top μ volume)]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, Complex.real_smul]
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero
    have hexp : Complex.exp ((2 * Real.pi * -(v * (-(2 * Real.pi)⁻¹ * t)) : ℝ) * Complex.I) =
        Complex.exp ((t : ℂ) * (v : ℂ) * Complex.I) := by congr 1; push_cast; field_simp [hpi]
    dsimp only [f]; rw [hexp, mul_comm]
  rw [show charFun μ = _ from funext hchar]
  have hne : -(2 * Real.pi)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero two_ne_zero
    Real.pi_ne_zero))
  exact (Real.tendsto_integral_exp_smul_cocompact f).comp
    (Homeomorph.mulLeft₀ (-(2 * Real.pi)⁻¹) hne).toCocompactMap.cocompact_tendsto'

/-- **Riemann–Lebesgue Singularity Criterion**: if an infinite convolution `μ` of purely atomic
probability measures has `¬ Tendsto (charFun μ) (cocompact ℝ) (𝓝 0)`, then `μ ⟂ₘ volume`. -/
theorem HasInfiniteConv.mutuallySingular_volume_of_not_tendsto_charFun
    {η : ℕ → Measure ℝ} {μ : Measure ℝ} (hη : ∀ k, IsPurelyAtomicMeasure (η k))
    (hconv : HasInfiniteConv η μ) (hnot : ¬ Tendsto (charFun μ) (cocompact ℝ) (𝓝 0)) :
    μ ⟂ₘ volume := by
  have := hconv.isProbabilityMeasure_limit
  rcases hconv.mutuallySingular_or_absolutelyContinuous_volume hη with hsing | hac
  · exact hsing
  · exact absurd (tendsto_charFun_cocompact_of_absolutelyContinuous μ hac) hnot

/-- **Continuous-Singular Riemann–Lebesgue Criterion**. -/
theorem HasInfiniteConv.mutuallySingular_volume_and_nullSingletonClass_of_not_tendsto_charFun
    {η : ℕ → Measure ℝ} {μ : Measure ℝ} (hη : ∀ k, IsPurelyAtomicMeasure (η k))
    (hconv : HasInfiniteConv η μ) (hnull : NullSingletonClass μ)
    (hnot : ¬ Tendsto (charFun μ) (cocompact ℝ) (𝓝 0)) : μ ⟂ₘ volume ∧ NullSingletonClass μ :=
  ⟨hconv.mutuallySingular_volume_of_not_tendsto_charFun hη hnot, hnull⟩

end JessenWintnerPurity

/-! ### Shared Riemann-Partition and Finite-Sum Convolution Helpers -/

section SharedHelpers

private lemma finsetSum_conv {G ι : Type*} [AddMonoid G] [MeasurableSpace G] [MeasurableAdd₂ G]
    (s : Finset ι) (μ : ι → Measure G) (ν : Measure G) [∀ i, SFinite (μ i)] [SFinite ν] :
    (∑ i ∈ s, μ i) ∗ ν = ∑ i ∈ s, (μ i ∗ ν) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      have : SFinite (∑ x ∈ s, μ x) := Finset.sum_induction _ (fun m ↦ SFinite m)
        (fun _ _ _ _ ↦ inferInstance) inferInstance fun _ _ ↦ inferInstance
      rw [Finset.sum_insert hi, Finset.sum_insert hi, Measure.add_conv, ih]

private lemma seqConv_twoPoint_step {ι : Type*} (s : Finset ι) (f : ι → ℝ) (n : ℕ) (c : ℝ) :
    (((2 : ℝ≥0∞) ^ n)⁻¹ • ∑ i ∈ s, Measure.dirac (f i)) ∗
      ((1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac c) =
    ((2 : ℝ≥0∞) ^ (n + 1))⁻¹ •
      ((∑ i ∈ s, Measure.dirac (f i)) + ∑ i ∈ s, Measure.dirac (f i + c)) := by
  have hs : SFinite (∑ i ∈ s, Measure.dirac (f i)) :=
    Finset.sum_induction _ (fun m ↦ SFinite m) (fun _ _ _ _ ↦ inferInstance) inferInstance
      fun _ _ ↦ inferInstance
  rw [Measure.conv_smul_left, Measure.conv_add, Measure.conv_smul_right, Measure.conv_smul_right,
    finsetSum_conv, finsetSum_conv]
  simp_rw [Measure.dirac_conv_dirac, add_zero]
  rw [← smul_add, smul_smul, one_div, ← ENNReal.mul_inv (Or.inl (by positivity))
    (Or.inr (by positivity)), ← pow_succ]

private lemma hasInfiniteConv_of_partition_Icc {ι : ℕ → Type*} {η : ℕ → Measure ℝ}
    (hη : ∀ k, IsProbabilityMeasure (η k)) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (s : ∀ n, Finset (ι n)) (I : ∀ n, ι n → Set ℝ) (x : ∀ n, ι n → ℝ) (r : ℕ → ℝ)
    (hr : Tendsto r atTop (𝓝 0)) (hIm : ∀ n i, MeasurableSet (I n i))
    (hIsub : ∀ n, ∀ i ∈ s n, I n i ⊆ Set.Icc 0 1) (hxsub : ∀ n, ∀ i ∈ s n, x n i ∈ Set.Icc 0 1)
    (hdisj : ∀ n, (s n : Set (ι n)).PairwiseDisjoint (I n))
    (hcov : ∀ n, μ (⋃ i ∈ s n, I n i)ᶜ = 0)
    (hdist : ∀ n, ∀ i ∈ s n, ∀ y ∈ I n i, |x n i - y| ≤ r n)
    (hint : ∀ (n : ℕ) (f : BoundedContinuousFunction ℝ ℝ),
      ∫ y, f y ∂seqConv η n = ∑ i ∈ s n, μ.real (I n i) * f (x n i)) :
    HasInfiniteConv η μ := by
  rw [hasInfiniteConv_iff_tendsto_integral]
  refine ⟨hη, inferInstance, fun f ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  have huc : UniformContinuousOn f (Set.Icc 0 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous f.continuous.continuousOn
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := (hr.eventually (gt_mem_nhds hδ_pos)).exists_forall_of_atTop
  refine ⟨N, fun n hn ↦ ?_⟩
  have hae (n : ℕ) : (⋃ i ∈ s n, I n i) =ᵐ[μ] Set.univ :=
    MeasureTheory.ae_eq_set.mpr ⟨by simp, by simpa [Set.compl_eq_univ_sdiff] using hcov n⟩
  have hsplit_int : ∫ y, f y ∂μ = ∑ i ∈ s n, ∫ y in I n i, f y ∂μ := by
    rw [← setIntegral_univ, ← setIntegral_congr_set (hae n)]
    exact integral_biUnion_finset (s n) (fun i _ ↦ hIm n i) (hdisj n)
      (fun i _ ↦ (f.integrable μ).integrableOn)
  have hseq_int : ∫ y, f y ∂seqConv η n = ∑ i ∈ s n, ∫ _ in I n i, f (x n i) ∂μ := by
    rw [hint n f]; exact Finset.sum_congr rfl fun i _ ↦ by rw [setIntegral_const, smul_eq_mul]
  have hsum_one : ∑ i ∈ s n, μ.real (I n i) = 1 := by
    rw [← measureReal_biUnion_finset (hdisj n) (fun i _ ↦ hIm n i), measureReal_congr (hae n),
      probReal_univ]
  rw [Real.dist_eq, hseq_int, hsplit_int, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ((Finset.sum_le_sum fun i hi ↦ ?_).trans_lt
    (by rw [← Finset.sum_mul, hsum_one, one_mul]; exact half_lt_self hε))
  rw [← integral_sub (integrable_const _ |>.integrableOn) ((f.integrable μ).integrableOn)]
  have hnorm : |∫ y in I n i, (f (x n i) - f y) ∂μ| ≤ ∫ y in I n i, |f (x n i) - f y| ∂μ := by
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (μ := μ.restrict (I n i)) (fun y ↦ f (x n i) - f y)
  have hpt : ∫ y in I n i, |f (x n i) - f y| ∂μ ≤ ∫ _ in I n i, (ε / 2) ∂μ := by
    refine setIntegral_mono_on
      ((continuous_const.sub f.continuous).abs.continuousOn.integrableOn_Icc.mono_set
        (hIsub n i hi)) (integrable_const _ |>.integrableOn) (hIm n i) fun y hy ↦ ?_
    have hfx := hδ (x n i) (hxsub n i hi) y (hIsub n i hi hy)
      ((Real.dist_eq _ _).symm ▸ (hdist n i hi y hy).trans_lt (hN n hn))
    exact (Real.dist_eq _ _ ▸ hfx).le
  rw [setIntegral_const, smul_eq_mul] at hpt; exact hnorm.trans hpt

end SharedHelpers

/-! ### Continuous Singularity of All Positive Cantor Convolution Powers -/

section CantorPowers

/-- The `k`-th ternary Cantor digit measure `(1/2) δ_0 + (1/2) δ_{2 / 3^{k+1}}`. -/
def cantorDigitMeasure (k : ℕ) : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac (2 / (3 : ℝ) ^ (k + 1))

/-- Definitional unfolding of `MeasureTheory.cantorDigitMeasure`. -/
theorem cantorDigitMeasure_def (k : ℕ) : cantorDigitMeasure k =
    (1 / 2 : ℝ≥0∞) • Measure.dirac 0 +
      (1 / 2 : ℝ≥0∞) • Measure.dirac (2 / (3 : ℝ) ^ (k + 1)) := by rfl

/-- Each ternary Cantor digit measure is a probability measure. -/
instance instIsProbabilityMeasureCantorDigitMeasure (k : ℕ) :
    IsProbabilityMeasure (cantorDigitMeasure k) where
  measure_univ := by rw [cantorDigitMeasure_def]; simp [ENNReal.inv_two_add_inv_two]

/-- Each ternary Cantor digit measure is purely atomic. -/
theorem isPurelyAtomicMeasure_cantorDigitMeasure (k : ℕ) :
    IsPurelyAtomicMeasure (cantorDigitMeasure k) :=
  cantorDigitMeasure_def k ▸ isPurelyAtomicMeasure_add
    (isPurelyAtomicMeasure_smul _ (isPurelyAtomicMeasure_dirac 0))
    (isPurelyAtomicMeasure_smul _ (isPurelyAtomicMeasure_dirac _))

/-- Characteristic function of the `k`-th ternary Cantor digit measure. -/
theorem charFun_cantorDigitMeasure (k : ℕ) (t : ℝ) :
    charFun (cantorDigitMeasure k) t =
      (1 + Complex.exp (((2 / (3 : ℝ) ^ (k + 1) * t : ℝ) : ℂ) * Complex.I)) / 2 := by
  rw [cantorDigitMeasure_def, charFun_apply_real,
    integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
      ((integrable_dirac (by simp)).smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp only [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat, Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_ofNat, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, mul_comm (t : ℂ)]
  push_cast; ring

private lemma cantorWordVal_snoc {n : ℕ} (w : Fin n → Bool) (b : Bool) :
    cantorWordVal (Fin.snoc w b) =
      cantorWordVal w + (if b then (2 : ℝ) else 0) / (3 : ℝ) ^ (n + 1) := by
  rw [cantorWordVal_def, cantorWordVal_def, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.snoc_castSucc, Fin.val_last, Fin.snoc_last]

/-- Sequential convolution of `cantorDigitMeasure` is uniform on level-`n` endpoints. -/
theorem seqConv_cantorDigitMeasure :
    ∀ n : ℕ, seqConv cantorDigitMeasure n =
      ((2 : ℝ≥0∞) ^ n)⁻¹ • ∑ w : Fin n → Bool, Measure.dirac (cantorWordVal w)
  | 0 => by
      rw [seqConv_zero, pow_zero, inv_one, one_smul]
      have hw0 : (Fin.elim0 : Fin 0 → Bool) = default := Subsingleton.elim _ _
      rw [Finset.univ_unique, Finset.sum_singleton, cantorWordVal_zero]
  | n + 1 => by
      rw [seqConv_succ, seqConv_cantorDigitMeasure n, cantorDigitMeasure_def,
        seqConv_twoPoint_step]
      congr 1
      let e : (Fin n → Bool) × Bool ≃ (Fin (n + 1) → Bool) :=
        ⟨fun p ↦ Fin.snoc p.1 p.2, fun w ↦ (Fin.init w, w (Fin.last n)),
          fun ⟨w, b⟩ ↦ by simp, Fin.snoc_init_self⟩
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      simp_rw [e, Equiv.coe_fn_mk, Fintype.sum_bool, Finset.sum_add_distrib]
      rw [add_comm]; congr 1
      · exact Finset.sum_congr rfl fun w _ ↦ by simp [cantorWordVal_snoc]
      · exact Finset.sum_congr rfl fun w _ ↦ by simp [cantorWordVal_snoc]

/-- The Cantor–Lebesgue measure is the infinite convolution of `cantorDigitMeasure`. -/
theorem cantorMeasure_eq_infiniteConv :
    HasInfiniteConv cantorDigitMeasure TauCeti.cantorStieltjesFunction.measure := by
  refine hasInfiniteConv_of_partition_Icc (fun _ ↦ inferInstance)
    (fun _ ↦ Finset.univ) (fun _ ↦ cantorCylinder) (fun _ ↦ cantorWordVal)
    (fun n ↦ ((3 : ℝ) ^ n)⁻¹) ?_ (fun _ ↦ measurableSet_cantorCylinder)
    (fun _ w _ ↦ cantorCylinder_subset_Icc w)
    (fun _ w _ ↦ cantorCylinder_subset_Icc w (cantorWordVal_mem_cantorCylinder w))
    (fun _ w₁ _ w₂ _ hne ↦ disjoint_cantorCylinder_of_ne hne) (fun n ↦ ?_)
    (fun _ w _ y hy ↦ abs_sub_le_inv_three_pow_of_mem_cantorCylinder
      (cantorWordVal_mem_cantorCylinder w) hy)
    (fun n f ↦ ?_)
  · simpa only [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3 : ℝ)⁻¹)
      (by norm_num) (by norm_num)
  · refine measure_mono_null (compl_subset_compl.mpr fun x hx ↦ ?_)
      TauCeti.cantorStieltjesFunction_measure_compl_cantorSet
    obtain ⟨w, hw⟩ := mem_iUnion.mp (cantorSet_subset_iUnion_cantorCylinder n hx)
    exact mem_iUnion₂.mpr ⟨w, Finset.mem_univ w, hw⟩
  · rw [seqConv_cantorDigitMeasure n, integral_smul_measure,
      integral_finsetSum_measure (fun _ _ ↦ integrable_dirac (by simp))]
    simp_rw [integral_dirac, cantorMeasureReal_cantorCylinder, ENNReal.toReal_inv,
      ENNReal.toReal_pow, ENNReal.toReal_ofNat, smul_eq_mul, Finset.mul_sum]

/-- Self-similarity equation for the Cantor measure characteristic function. -/
theorem charFun_cantorMeasure_three_mul (t : ℝ) :
    charFun TauCeti.cantorStieltjesFunction.measure (3 * t) =
      ((1 + Complex.exp (2 * (t : ℂ) * Complex.I)) / 2) *
        charFun TauCeti.cantorStieltjesFunction.measure t := by
  have hconv := cantorMeasure_eq_infiniteConv
  have h0 : charFun (cantorDigitMeasure 0) (3 * t) =
      (1 + Complex.exp (2 * (t : ℂ) * Complex.I)) / 2 := by
    rw [charFun_cantorDigitMeasure, show 2 / (3 : ℝ) ^ (0 + 1) * (3 * t) = 2 * t by ring]
    push_cast; rfl
  have hprod (n : ℕ) : ∏ k ∈ Finset.range (n + 1), charFun (cantorDigitMeasure k) (3 * t) =
      ((1 + Complex.exp (2 * (t : ℂ) * Complex.I)) / 2) *
        ∏ k ∈ Finset.range n, charFun (cantorDigitMeasure k) t := by
    rw [Finset.prod_range_succ', h0, mul_comm _ ((1 + _) / 2)]
    refine congrArg _ (Finset.prod_congr rfl fun k _ ↦ ?_)
    rw [charFun_cantorDigitMeasure, charFun_cantorDigitMeasure,
      show 2 / (3 : ℝ) ^ (k + 1 + 1) * (3 * t) = 2 / (3 : ℝ) ^ (k + 1) * t by
        rw [pow_succ]; field_simp]
  have hrhs := (hconv.tendsto_prod_charFun t).const_mul
    ((1 + Complex.exp (2 * (t : ℂ) * Complex.I)) / 2)
  simp_rw [← hprod] at hrhs
  exact tendsto_nhds_unique ((hconv.tendsto_prod_charFun (3 * t)).comp (tendsto_add_atTop_nat 1))
    hrhs

/-- Invariance of the Cantor characteristic function along `3 ^ m * π`. -/
theorem charFun_cantorMeasure_three_pow_mul_pi :
    ∀ m : ℕ, charFun TauCeti.cantorStieltjesFunction.measure ((3 : ℝ) ^ m * Real.pi) =
      charFun TauCeti.cantorStieltjesFunction.measure Real.pi
  | 0 => by simp
  | m + 1 => by
      rw [pow_succ', mul_assoc, charFun_cantorMeasure_three_mul,
        charFun_cantorMeasure_three_pow_mul_pi m,
        show 2 * (((3 : ℝ) ^ m * Real.pi : ℝ) : ℂ) * Complex.I =
            ((3 ^ m : ℕ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_nat_mul_two_pi_mul_I]
      ring

/-- Lower bound `1 / 8 ≤ (charFun μC π).im`, proving `charFun μC π ≠ 0`. -/
theorem one_eighth_le_im_charFun_cantorMeasure_pi :
    (1 / 8 : ℝ) ≤ (charFun TauCeti.cantorStieltjesFunction.measure Real.pi).im := by
  let μC := TauCeti.cantorStieltjesFunction.measure
  have him : (charFun μC Real.pi).im = ∫ x : ℝ, Real.sin (Real.pi * x) ∂μC := by
    rw [charFun_apply_real]
    have hint : Integrable (fun x : ℝ ↦ Complex.exp ((Real.pi : ℂ) * (x : ℂ) * Complex.I)) μC :=
      (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x ↦ by
        rw [show (Real.pi : ℂ) * (x : ℂ) * Complex.I = ((Real.pi * x : ℝ) : ℂ) * Complex.I by
          push_cast; rfl, Complex.norm_exp_ofReal_mul_I])
    refine (Complex.imCLM.integral_comp_comm hint).symm.trans
      (integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp; rw [show (Real.pi : ℂ) * (x : ℂ) * Complex.I =
          ((Real.pi * x : ℝ) : ℂ) * Complex.I by push_cast; rfl, Complex.exp_ofReal_mul_I_im]))
  let w : Fin 2 → Bool := ![false, true]
  have hw_cyl : cantorCylinder w = Set.Icc (2 / 9 : ℝ) (1 / 3) := by
    have hval : cantorWordVal w = 2 / 9 := by
      rw [cantorWordVal_def, Fin.sum_univ_two]; norm_num [w]
    rw [cantorCylinder_def, hval]; congr 1; norm_num
  have hIcc : ∫ x : ℝ, Real.sin (Real.pi * x) ∂μC =
      ∫ x in Set.Icc (0 : ℝ) 1, Real.sin (Real.pi * x) ∂μC := by
    rw [← setIntegral_univ]
    refine (setIntegral_congr_set (MeasureTheory.ae_eq_set.mpr ⟨by simp, ?_⟩)).symm
    rw [← Set.compl_eq_univ_sdiff]
    exact measure_mono_null (compl_subset_compl.mpr cantorSet_subset_unitInterval)
      TauCeti.cantorStieltjesFunction_measure_compl_cantorSet
  have hbound1 : (1 / 8 : ℝ) ≤ ∫ x in cantorCylinder w, Real.sin (Real.pi * x) ∂μC := by
    rw [show (1 / 8 : ℝ) = ∫ _ in cantorCylinder w, (1 / 2 : ℝ) ∂μC by
      rw [setIntegral_const, smul_eq_mul, cantorMeasureReal_cantorCylinder w]; norm_num]
    refine setIntegral_mono_on (integrable_const _ |>.integrableOn)
      ((Real.continuous_sin.comp
        (continuous_const.mul continuous_id)).continuousOn.integrableOn_Icc.mono_set
        (cantorCylinder_subset_Icc w)) (measurableSet_cantorCylinder w) fun x hx ↦ ?_
    rw [hw_cyl, Set.mem_Icc] at hx; have hpi := Real.pi_pos; rw [← Real.sin_pi_div_six]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by nlinarith [hx.2])
      (by nlinarith [hx.1])
  have hbound2 : ∫ x in cantorCylinder w, Real.sin (Real.pi * x) ∂μC ≤
      ∫ x in Set.Icc (0 : ℝ) 1, Real.sin (Real.pi * x) ∂μC :=
    setIntegral_mono_set
      ((Real.continuous_sin.comp
        (continuous_const.mul continuous_id)).continuousOn.integrableOn_Icc)
      (ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦
        Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hx.1)
          (mul_le_of_le_one_right Real.pi_pos.le hx.2))
      (Eventually.of_forall (cantorCylinder_subset_Icc w))
  rw [him, hIcc]; exact hbound1.trans hbound2

/-- Along `3 ^ m * π`, `‖charFun (μC.convolutionPower n) (3 ^ m * π)‖` is positive. -/
theorem norm_charFun_cantorMeasure_convolutionPower_three_pow_mul_pi (n m : ℕ) :
    ‖charFun (TauCeti.cantorStieltjesFunction.measure.convolutionPower n)
        ((3 : ℝ) ^ m * Real.pi)‖ =
      ‖charFun TauCeti.cantorStieltjesFunction.measure Real.pi‖ ^ n ∧
    0 < ‖charFun TauCeti.cantorStieltjesFunction.measure Real.pi‖ ^ n := by
  rw [Measure.charFun_convolutionPower, charFun_cantorMeasure_three_pow_mul_pi, norm_pow]
  refine ⟨rfl, pow_pos ?_ n⟩
  linarith [one_eighth_le_im_charFun_cantorMeasure_pi.trans
    ((le_abs_self _).trans (Complex.abs_im_le_norm _))]

/-- The characteristic function of `μC.convolutionPower n` does not tend to `0` at infinity. -/
theorem not_tendsto_charFun_cantorMeasure_convolutionPower_cocompact (n : ℕ) :
    ¬ Tendsto (charFun (TauCeti.cantorStieltjesFunction.measure.convolutionPower n))
      (cocompact ℝ) (𝓝 0) := by
  intro hlim
  have hscale : Tendsto (fun m : ℕ ↦ (3 : ℝ) ^ m * Real.pi) atTop (cocompact ℝ) :=
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3)).atTop_mul_const
      Real.pi_pos).mono_right atTop_le_cocompact
  have hsub : Tendsto (fun m : ℕ ↦
      ‖charFun (TauCeti.cantorStieltjesFunction.measure.convolutionPower n)
        ((3 : ℝ) ^ m * Real.pi)‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, norm_zero] using (hlim.comp hscale).norm
  exact (norm_charFun_cantorMeasure_convolutionPower_three_pow_mul_pi n 0).2.ne'
    (tendsto_nhds_unique tendsto_const_nhds (hsub.congr fun m ↦
      (norm_charFun_cantorMeasure_convolutionPower_three_pow_mul_pi n m).1))

/-- **Continuous Singularity of Cantor Convolution Powers**: for every `n ≥ 1`, `μC^{*n}` is
continuous singular. -/
theorem cantorMeasure_convolutionPower_mutuallySingular_volume {n : ℕ} (hn : 1 ≤ n) :
    TauCeti.cantorStieltjesFunction.measure.convolutionPower n ⟂ₘ volume ∧
      NullSingletonClass (TauCeti.cantorStieltjesFunction.measure.convolutionPower n) :=
  (cantorMeasure_eq_infiniteConv.convolutionPower
    hn).mutuallySingular_volume_and_nullSingletonClass_of_not_tendsto_charFun
    (fun k ↦ isPurelyAtomicMeasure_cantorDigitMeasure (k / n))
    (nullSingletonClass_convolutionPower _ hn)
    (not_tendsto_charFun_cantorMeasure_convolutionPower_cocompact n)

end CantorPowers

/-! ### Infinite Factorial Bernoulli Convolution -/

section FactorialBernoulli

/-- Symmetric two-point Bernoulli measure `(1/2) δ_{-a} + (1/2) δ_a` on `ℝ`. -/
def symBernoulli (a : ℝ) : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (-a) + (1 / 2 : ℝ≥0∞) • Measure.dirac a

/-- Definitional unfolding of `MeasureTheory.symBernoulli`. -/
theorem symBernoulli_def (a : ℝ) : symBernoulli a =
    (1 / 2 : ℝ≥0∞) • Measure.dirac (-a) + (1 / 2 : ℝ≥0∞) • Measure.dirac a := by rfl

/-- Every symmetric Bernoulli measure is a probability measure. -/
instance instIsProbabilityMeasureSymBernoulli (a : ℝ) :
    IsProbabilityMeasure (symBernoulli a) where
  measure_univ := by rw [symBernoulli_def]; simp [ENNReal.inv_two_add_inv_two]

/-- Every symmetric Bernoulli measure is purely atomic. -/
theorem isPurelyAtomicMeasure_symBernoulli (a : ℝ) : IsPurelyAtomicMeasure (symBernoulli a) :=
  symBernoulli_def a ▸ isPurelyAtomicMeasure_add
    (isPurelyAtomicMeasure_smul _ (isPurelyAtomicMeasure_dirac (-a)))
    (isPurelyAtomicMeasure_smul _ (isPurelyAtomicMeasure_dirac a))

/-- Characteristic function of `symBernoulli a`: `charFun (symBernoulli a) t = cos (t * a)`. -/
theorem charFun_symBernoulli (a t : ℝ) :
    charFun (symBernoulli a) t = (Real.cos (t * a) : ℂ) := by
  rw [symBernoulli_def, charFun_apply_real,
    integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
      ((integrable_dirac (by simp)).smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp only [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat, Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_ofNat, Complex.ofReal_neg, mul_neg]
  have h1 := Complex.exp_mul_I (-(t * a : ℝ) : ℂ)
  have h2 := Complex.exp_mul_I ((t * a : ℝ) : ℂ)
  simp only [Complex.cos_neg, Complex.sin_neg] at h1
  simp only [Complex.ofReal_mul] at h1 h2 ⊢
  rw [h1, h2, ← Complex.ofReal_mul, ← Complex.ofReal_cos]; ring

/-- The `k`-th factorial Bernoulli step measure `symBernoulli (1 / (k + 1)!)`. -/
def factorialBernoulliSeq (k : ℕ) : Measure ℝ := symBernoulli (((k + 1).factorial : ℝ)⁻¹)

/-- Definitional unfolding of `MeasureTheory.factorialBernoulliSeq`. -/
theorem factorialBernoulliSeq_def (k : ℕ) :
    factorialBernoulliSeq k = symBernoulli (((k + 1).factorial : ℝ)⁻¹) := by rfl

/-- Each factorial Bernoulli factor is a probability measure. -/
instance instIsProbabilityMeasureFactorialBernoulliSeq (k : ℕ) :
    IsProbabilityMeasure (factorialBernoulliSeq k) := by
  rw [factorialBernoulliSeq_def]; infer_instance

/-- Each factorial Bernoulli factor is purely atomic. -/
theorem isPurelyAtomicMeasure_factorialBernoulliSeq (k : ℕ) :
    IsPurelyAtomicMeasure (factorialBernoulliSeq k) :=
  factorialBernoulliSeq_def k ▸ isPurelyAtomicMeasure_symBernoulli _

private lemma two_pow_le_factorial_succ : ∀ k : ℕ, 2 ^ k ≤ (k + 1).factorial
  | 0 => by simp
  | k + 1 => by
      rw [pow_succ, Nat.factorial_succ, mul_comm (k + 1 + 1)]
      exact Nat.mul_le_mul (two_pow_le_factorial_succ k) (by omega)

private lemma ae_mem_factorialBernoulli_support :
    Measure.infinitePi factorialBernoulliSeq
      {ω : ℕ → ℝ | ∀ k : ℕ, ω k = -(((k + 1).factorial : ℝ)⁻¹) ∨
        ω k = (((k + 1).factorial : ℝ)⁻¹)}ᶜ = 0 := by
  let r : ℕ → ℝ := fun k ↦ ((k + 1).factorial : ℝ)⁻¹
  rw [show {ω : ℕ → ℝ | ∀ k : ℕ, ω k = -(r k) ∨ ω k = r k}ᶜ =
      ⋃ k : ℕ, (fun ω : ℕ → ℝ ↦ ω k) ⁻¹' ({-(r k), r k}ᶜ) from by ext ω; simp [not_or],
    measure_iUnion_null_iff]
  intro k
  rw [← Measure.map_apply (measurable_pi_apply k)
    (Set.Finite.insert _ (Set.finite_singleton _)).measurableSet.compl,
    Measure.infinitePi_map_eval, factorialBernoulliSeq_def, symBernoulli_def, add_apply,
    smul_apply, smul_apply, Measure.dirac_apply, Measure.dirac_apply]
  simp [r]

private lemma inv_factorial_succ_le_half_pow (k : ℕ) :
    (((k + 1).factorial : ℝ)⁻¹) ≤ (2⁻¹ : ℝ) ^ k := by
  have h2 : ((2 : ℝ) ^ k)⁻¹ = (2⁻¹ : ℝ) ^ k := (inv_pow (2 : ℝ) k).symm
  rw [← h2]; exact inv_anti₀ (by positivity) (by exact_mod_cast two_pow_le_factorial_succ k)

private lemma summable_of_mem_factorialBernoulli_support {ω : ℕ → ℝ}
    (hω : ∀ k : ℕ, ω k = -(((k + 1).factorial : ℝ)⁻¹) ∨ ω k = (((k + 1).factorial : ℝ)⁻¹)) :
    Summable ω := by
  refine Summable.of_norm_bounded (g := fun k : ℕ ↦ (2⁻¹ : ℝ) ^ k)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)) fun k ↦ ?_
  have hrk : (0 : ℝ) < ((k + 1).factorial : ℝ)⁻¹ := by positivity
  rw [Real.norm_eq_abs]; rcases hω k with h | h <;> rw [h]
  · simpa [abs_neg, abs_of_pos hrk] using inv_factorial_succ_le_half_pow k
  · simpa [abs_of_pos hrk] using inv_factorial_succ_le_half_pow k

/-- Existence of the infinite factorial Bernoulli convolution. -/
theorem infiniteConvExists_factorialBernoulliSeq : InfiniteConvExists factorialBernoulliSeq := by
  rw [infiniteConvExists_iff_ae_exists_tendsto_infinitePi]
  filter_upwards [ae_iff.mpr ae_mem_factorialBernoulli_support] with ω hω
  exact ⟨∑' k, ω k, (summable_of_mem_factorialBernoulli_support hω).hasSum.tendsto_sum_nat⟩

/-- The infinite factorial Bernoulli convolution `F_s = ∗_{k≥1} B(k! ·)`. -/
def factorialBernoulliMeasure : Measure ℝ := infiniteConv factorialBernoulliSeq

/-- Definitional unfolding of `MeasureTheory.factorialBernoulliMeasure`. -/
theorem factorialBernoulliMeasure_def :
    factorialBernoulliMeasure = infiniteConv factorialBernoulliSeq := by rfl

/-- `factorialBernoulliMeasure` satisfies `HasInfiniteConv factorialBernoulliSeq`. -/
theorem hasInfiniteConv_factorialBernoulliMeasure :
    HasInfiniteConv factorialBernoulliSeq factorialBernoulliMeasure :=
  hasInfiniteConv_infiniteConv infiniteConvExists_factorialBernoulliSeq

/-- `factorialBernoulliMeasure` is a Borel probability measure on `ℝ`. -/
instance instIsProbabilityMeasureFactorialBernoulliMeasure :
    IsProbabilityMeasure factorialBernoulliMeasure :=
  hasInfiniteConv_factorialBernoulliMeasure.isProbabilityMeasure_limit

/-- Characteristic function infinite product formula for `factorialBernoulliMeasure`. -/
theorem charFun_factorialBernoulliMeasure (t : ℝ) :
    Tendsto (fun N : ℕ ↦ ∏ k ∈ Finset.range N, (Real.cos (t / ((k + 1).factorial : ℝ)) : ℂ))
      atTop (𝓝 (charFun factorialBernoulliMeasure t)) := by
  refine (hasInfiniteConv_factorialBernoulliMeasure.tendsto_prod_charFun t).congr fun N ↦
    Finset.prod_congr rfl fun k _ ↦ ?_
  rw [factorialBernoulliSeq_def, charFun_symBernoulli, div_eq_mul_inv]

private lemma tsum_inv_factorial_tail_le (i : ℕ) :
    ∑' j : ℕ, (((i + 2 + j).factorial : ℝ)⁻¹) ≤ (3 / 4 : ℝ) * (((i + 1).factorial : ℝ)⁻¹) := by
  have hfac (j : ℕ) : 2 * (i + 1).factorial * 3 ^ j ≤ (i + 2 + j).factorial := by
    induction j with
    | zero =>
        rw [pow_zero, mul_one, add_zero, show i + 2 = (i + 1) + 1 by omega,
          Nat.factorial_succ (i + 1)]
        exact Nat.mul_le_mul_right _ (by omega)
    | succ j ih =>
        rw [pow_succ, ← mul_assoc, show i + 2 + (j + 1) = (i + 2 + j) + 1 by omega,
          Nat.factorial_succ (i + 2 + j), mul_comm (i + 2 + j + 1)]
        exact Nat.mul_le_mul ih (by omega)
  have hterm (j : ℕ) : (((i + 2 + j).factorial : ℝ)⁻¹) ≤
      (2 * ((i + 1).factorial : ℝ))⁻¹ * (3⁻¹ : ℝ) ^ j := by
    have h3 : ((3 : ℝ) ^ j)⁻¹ = (3⁻¹ : ℝ) ^ j := (inv_pow (3 : ℝ) j).symm
    rw [← h3, ← mul_inv]; exact inv_anti₀ (by positivity) (by exact_mod_cast hfac j)
  have hgeom : Summable fun j : ℕ ↦ (2 * ((i + 1).factorial : ℝ))⁻¹ * (3⁻¹ : ℝ) ^ j :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hle := (Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm hgeom).tsum_le_tsum hterm
    hgeom
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hle
  refine hle.trans_eq ?_
  have hfac_pos : ((i + 1).factorial : ℝ) ≠ 0 := by positivity
  field_simp [hfac_pos]; norm_num

private lemma factorialBernoulli_injOn :
    Set.InjOn (fun ω : ℕ → ℝ ↦ limUnder atTop (fun n ↦ ∑ k ∈ Finset.range n, ω k))
      {ω : ℕ → ℝ | ∀ k : ℕ, ω k = -(((k + 1).factorial : ℝ)⁻¹) ∨
        ω k = (((k + 1).factorial : ℝ)⁻¹)} := by
  classical
  intro ω₁ hω₁ ω₂ hω₂ hL; by_contra hne
  let i := Nat.find (Function.ne_iff.mp hne)
  have hi : ω₁ i ≠ ω₂ i := Nat.find_spec (Function.ne_iff.mp hne)
  have hmin : ∀ k < i, ω₁ k = ω₂ k := fun k hk ↦
    by_contra fun hkne ↦ Nat.find_min (Function.ne_iff.mp hne) hk hkne
  have hs1 := summable_of_mem_factorialBernoulli_support hω₁
  have hs2 := summable_of_mem_factorialBernoulli_support hω₂
  dsimp only at hL
  have hdiff_sum : (ω₁ i - ω₂ i) + ∑' j : ℕ, (ω₁ (i + 1 + j) - ω₂ (i + 1 + j)) = 0 := by
    have h1 : ∑' k : ℕ, (ω₁ k - ω₂ k) = 0 := by
      rw [hs1.tsum_sub hs2, ← hs1.hasSum.tendsto_sum_nat.limUnder_eq,
        ← hs2.hasSum.tendsto_sum_nat.limUnder_eq, hL, sub_self]
    have h2 := (hs1.sub hs2).sum_add_tsum_nat_add (i + 1)
    rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun k hk ↦ by
        rw [hmin k (Finset.mem_range.mp hk), sub_self]), zero_add,
      tsum_congr (fun j ↦ by rw [add_comm j (i + 1)]), h1] at h2
    exact h2
  have hri : 0 < ((i + 1).factorial : ℝ)⁻¹ := by positivity
  have hnorm_head : |ω₁ i - ω₂ i| = 2 * ((i + 1).factorial : ℝ)⁻¹ := by
    rcases hω₁ i with h1 | h1 <;> rcases hω₂ i with h2 | h2
    · exact absurd (h1.trans h2.symm) hi
    · rw [h1, h2, abs_of_nonpos (by linarith)]; ring
    · rw [h1, h2, abs_of_nonneg (by linarith)]; ring
    · exact absurd (h1.trans h2.symm) hi
  have hbd (k : ℕ) : |ω₁ k - ω₂ k| ≤ 2 * ((k + 1).factorial : ℝ)⁻¹ := by
    have hrk : (0 : ℝ) < ((k + 1).factorial : ℝ)⁻¹ := by positivity
    have h1 : |ω₁ k| ≤ ((k + 1).factorial : ℝ)⁻¹ := by
      rcases hω₁ k with h | h <;> rw [h] <;> simp [abs_of_pos hrk]
    have h2 : |ω₂ k| ≤ ((k + 1).factorial : ℝ)⁻¹ := by
      rcases hω₂ k with h | h <;> rw [h] <;> simp [abs_of_pos hrk]
    exact (abs_sub _ _).trans (by linarith)
  have hsumm_tail : Summable fun j : ℕ ↦ 2 * ((i + 2 + j).factorial : ℝ)⁻¹ :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ by
      rw [← pow_add]; exact mul_le_mul_of_nonneg_left (by
        simpa only [show i + 1 + j + 1 = i + 2 + j by omega] using
          inv_factorial_succ_le_half_pow (i + 1 + j)) (by norm_num))
      (((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left
        ((2⁻¹ : ℝ) ^ (i + 1))).mul_left 2)
  have hsumm_diff : Summable fun j : ℕ ↦ ‖ω₁ (i + 1 + j) - ω₂ (i + 1 + j)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ by
      simpa only [Real.norm_eq_abs, show i + 1 + j + 1 = i + 2 + j by omega] using
        hbd (i + 1 + j)) hsumm_tail
  have hnorm_tail : |∑' j : ℕ, (ω₁ (i + 1 + j) - ω₂ (i + 1 + j))| ≤
      2 * (3 / 4 * ((i + 1).factorial : ℝ)⁻¹) :=
    (Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm hsumm_diff).trans
      ((hsumm_diff.tsum_le_tsum (fun j ↦ by
        simpa only [Real.norm_eq_abs, show i + 1 + j + 1 = i + 2 + j by omega] using
          hbd (i + 1 + j)) hsumm_tail).trans
        ((tsum_mul_left.trans_le (mul_le_mul_of_nonneg_left (tsum_inv_factorial_tail_le i)
          (by norm_num)))))
  have heq_abs : |ω₁ i - ω₂ i| = |∑' j : ℕ, (ω₁ (i + 1 + j) - ω₂ (i + 1 + j))| := by
    rw [show ω₁ i - ω₂ i = - ∑' j : ℕ, (ω₁ (i + 1 + j) - ω₂ (i + 1 + j)) by
      linarith only [hdiff_sum], abs_neg]
  linarith only [hnorm_head, hnorm_tail, hri, heq_abs]

/-- `factorialBernoulliMeasure` has no atoms (`NullSingletonClass`). -/
theorem nullSingletonClass_factorialBernoulliMeasure :
    NullSingletonClass factorialBernoulliMeasure := ⟨fun x₀ ↦ by
  classical
  let P := Measure.infinitePi factorialBernoulliSeq
  let r : ℕ → ℝ := fun k ↦ ((k + 1).factorial : ℝ)⁻¹
  let A : Set (ℕ → ℝ) := {ω | ∀ k : ℕ, ω k = -(r k) ∨ ω k = r k}
  have hAc : P Aᶜ = 0 := ae_mem_factorialBernoulli_support
  let L : (ℕ → ℝ) → ℝ := fun ω ↦ limUnder atTop (fun n ↦ ∑ k ∈ Finset.range n, ω k)
  have hlaw : HasLaw L factorialBernoulliMeasure P :=
    hasLaw_limUnder_of_hasInfiniteConv (fun k ↦ (measurable_pi_apply k).aemeasurable)
      (iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id))
      (fun k ↦ Measure.infinitePi_map_eval factorialBernoulliSeq k)
      hasInfiniteConv_factorialBernoulliMeasure
  rw [← hlaw.map_eq, Measure.map_apply_of_aemeasurable hlaw.aemeasurable
    (measurableSet_singleton x₀)]
  by_cases hex : ∃ ω₀ ∈ A, L ω₀ = x₀
  · obtain ⟨ω₀, hω₀A, hLω₀⟩ := hex
    have hN (N : ℕ) : P (L ⁻¹' {x₀}) ≤ (1 / 2 : ℝ≥0∞) ^ N := by
      have hsub : L ⁻¹' {x₀} ⊆
          Aᶜ ∪ ⋂ k ∈ Finset.range N, (fun ω : ℕ → ℝ ↦ ω k) ⁻¹' {ω₀ k} :=
        fun ω hω ↦ if hωA : ω ∈ A then
          Or.inr (by simp [factorialBernoulli_injOn hωA hω₀A (hω.trans hLω₀.symm)])
        else Or.inl hωA
      have hind : iIndepFun (fun k (ω : ℕ → ℝ) ↦ ω k) P :=
        iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id)
      have hmeas_int : P (⋂ k ∈ Finset.range N, (fun ω : ℕ → ℝ ↦ ω k) ⁻¹' {ω₀ k}) =
          (1 / 2 : ℝ≥0∞) ^ N := by
        rw [hind.meas_biInter (fun k _ ↦ ⟨{ω₀ k}, measurableSet_singleton _, rfl⟩)]
        have hterm (k : ℕ) : P ((fun ω : ℕ → ℝ ↦ ω k) ⁻¹' {ω₀ k}) = (1 / 2 : ℝ≥0∞) := by
          rw [← Measure.map_apply (measurable_pi_apply k) (measurableSet_singleton _),
            Measure.infinitePi_map_eval, factorialBernoulliSeq_def, symBernoulli_def, add_apply,
            smul_apply, smul_apply, Measure.dirac_apply, Measure.dirac_apply]
          have hne_neg : -(r k) ≠ r k := (neg_lt_self (by positivity : 0 < r k)).ne
          rcases hω₀A k with h | h <;> rw [h]
          · simp [r, hne_neg, one_div]
          · simp [r, hne_neg.symm, one_div]
        rw [Finset.prod_congr rfl fun k _ ↦ hterm k, Finset.prod_const, Finset.card_range]
      exact (measure_mono hsub).trans
        ((measure_union_le _ _).trans_eq (by rw [hAc, zero_add, hmeas_int]))
    exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ≥0∞)) (by norm_num))
      (Eventually.of_forall hN)) zero_le
  · push Not at hex; exact measure_mono_null (t := Aᶜ) (fun ω hω hωA ↦ hex ω hωA hω) hAc⟩

/-- Typeclass instance for `nullSingletonClass_factorialBernoulliMeasure`. -/
instance instNullSingletonClassFactorialBernoulliMeasure :
    NullSingletonClass factorialBernoulliMeasure := nullSingletonClass_factorialBernoulliMeasure

private lemma prod_one_sub_ge_one_sub_sum {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1) :
    ∀ M : ℕ, 1 - ∑ j ∈ Finset.range M, a j ≤ ∏ j ∈ Finset.range M, (1 - a j) ∧
      ∏ j ∈ Finset.range M, (1 - a j) ≤ 1
  | 0 => by simp
  | M + 1 => by
      obtain ⟨hge, hle⟩ := prod_one_sub_ge_one_sub_sum ha M
      have haM := ha M; rw [Finset.sum_range_succ, Finset.prod_range_succ]
      exact ⟨by nlinarith, by nlinarith⟩

/-- Along `π * (2 * n)!`, `charFun factorialBernoulliMeasure` tends to `-1`. -/
theorem tendsto_charFun_factorialBernoulliMeasure_pi_mul_two_mul_factorial :
    Tendsto (fun n : ℕ ↦
      charFun factorialBernoulliMeasure (Real.pi * ((2 * n).factorial : ℝ))) atTop (𝓝 (-1)) := by
  have hbound (n : ℕ) (hn : 1 ≤ n) :
      ‖charFun factorialBernoulliMeasure (Real.pi * ((2 * n).factorial : ℝ)) - (-1)‖ ≤
        (2 * Real.pi ^ 2 / 3) / (((2 * n + 1 : ℕ) : ℝ) ^ 2) := by
    let t : ℝ := Real.pi * ((2 * n).factorial : ℝ)
    let f : ℕ → ℂ := fun k ↦ (Real.cos (t / ((k + 1).factorial : ℝ)) : ℂ)
    have hhead : ∏ k ∈ Finset.range (2 * n), f k = -1 := by
      have h2n_pos : 0 < 2 * n := by omega
      have hfirst : ∏ k ∈ Finset.range (2 * n - 1), f k = 1 := Finset.prod_eq_one fun k hk ↦ by
        have hlt : k + 1 < 2 * n := by have := Finset.mem_range.mp hk; omega
        obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial (by omega : k + 1 ≤ 2 * n - 1)
        have hdiv : (2 * n).factorial = (k + 1).factorial * (2 * n * q) := by
          have hfac : (2 * n).factorial = (2 * n) * (2 * n - 1).factorial := by
            conv_lhs => rw [← Nat.sub_add_cancel h2n_pos, Nat.factorial_succ,
              Nat.sub_add_cancel h2n_pos]
          rw [hfac, hq]; ring
        have harg : t / ((k + 1).factorial : ℝ) = ((n * q : ℕ) : ℝ) * (2 * Real.pi) := by
          have hden : ((k + 1).factorial : ℝ) ≠ 0 := by positivity
          have hcast : ((2 * n).factorial : ℝ) = ((k + 1).factorial : ℝ) * (2 * n * q) := by
            exact_mod_cast hdiv
          simp only [t, hcast, Nat.cast_mul]; field_simp [hden]
        simp only [f, harg, Real.cos_nat_mul_two_pi, Complex.ofReal_one]
      have hlast : f (2 * n - 1) = -1 := by
        simp only [f, Nat.sub_add_cancel h2n_pos, t]
        rw [mul_div_cancel_right₀ _ (by positivity), Real.cos_pi, Complex.ofReal_neg,
          Complex.ofReal_one]
      conv_lhs =>
        rw [← Nat.sub_add_cancel h2n_pos, Finset.prod_range_succ, hfirst, hlast, one_mul]
    let a : ℕ → ℝ := fun j ↦ 1 - Real.cos (t / ((2 * n + 1 + j).factorial : ℝ))
    have hfac_tail (j : ℕ) : (2 * n).factorial * (2 * n + 1) * 2 ^ j ≤
        (2 * n + 1 + j).factorial := by
      induction j with
      | zero => rw [pow_zero, mul_one, add_zero, Nat.factorial_succ, mul_comm]
      | succ j ih =>
          rw [pow_succ, ← mul_assoc, show 2 * n + 1 + (j + 1) = (2 * n + 1 + j) + 1 by omega,
            Nat.factorial_succ, mul_comm (2 * n + 1 + j + 1)]
          exact Nat.mul_le_mul ih (by omega)
    have ha_bounds (j : ℕ) : 0 ≤ a j ∧ a j ≤ 1 := by
      have hden_ge : 2 * (2 * n).factorial ≤ (2 * n + 1 + j).factorial :=
        (mul_comm _ _).trans_le ((Nat.mul_le_mul_left _ (by omega)).trans
          ((Nat.le_mul_of_pos_right _ (by positivity)).trans (hfac_tail j)))
      have harg_le : t / ((2 * n + 1 + j).factorial : ℝ) ≤ Real.pi / 2 := by
        calc t / ((2 * n + 1 + j).factorial : ℝ)
            ≤ t / (2 * ((2 * n).factorial : ℝ)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity)
                (by exact_mod_cast hden_ge)
          _ = Real.pi / 2 := by
              simp only [t]; field_simp [(by positivity : ((2 * n).factorial : ℝ) ≠ 0)]
      have hcos0 := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos,
        show 0 ≤ t / ((2 * n + 1 + j).factorial : ℝ) by positivity], harg_le⟩
      exact ⟨sub_nonneg.mpr (Real.cos_le_one _), by linarith⟩
    have ha_le (j : ℕ) :
        a j ≤ (Real.pi ^ 2 / (2 * ((2 * n + 1 : ℕ) : ℝ) ^ 2)) * (1 / 4 : ℝ) ^ j := by
      have hcos := Real.one_sub_sq_div_two_le_cos (x := t / ((2 * n + 1 + j).factorial : ℝ))
      have hdiv_le : t / ((2 * n + 1 + j).factorial : ℝ) ≤
          Real.pi / (((2 * n + 1 : ℕ) : ℝ) * 2 ^ j) := by
        calc t / ((2 * n + 1 + j).factorial : ℝ)
            ≤ t / (((2 * n).factorial : ℝ) * ((2 * n + 1 : ℕ) : ℝ) * 2 ^ j) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity)
                (by exact_mod_cast hfac_tail j)
          _ = Real.pi / (((2 * n + 1 : ℕ) : ℝ) * 2 ^ j) := by
              simp only [t]; field_simp [(by positivity : ((2 * n).factorial : ℝ) ≠ 0)]
      have hsq : (t / ((2 * n + 1 + j).factorial : ℝ)) ^ 2 / 2 ≤
          (Real.pi / (((2 * n + 1 : ℕ) : ℝ) * 2 ^ j)) ^ 2 / 2 :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hdiv_le 2) (by norm_num)
      refine (by linarith : a j ≤ (t / ((2 * n + 1 + j).factorial : ℝ)) ^ 2 / 2).trans
        (hsq.trans_eq ?_)
      have hpow4 : (2 ^ j : ℝ) ^ 2 = (4 : ℝ) ^ j := by
        rw [← pow_mul, mul_comm j 2, pow_mul]; norm_num
      rw [div_pow, mul_pow, hpow4, one_div, inv_pow]; ring
    have htail_norm (M : ℕ) : ‖∏ k ∈ Finset.range (2 * n + M), f k - (-1)‖ ≤
        (2 * Real.pi ^ 2 / 3) / (((2 * n + 1 : ℕ) : ℝ) ^ 2) := by
      rw [← Finset.prod_range_mul_prod_Ico f (Nat.le_add_right (2 * n) M), hhead]
      have hico : ∏ k ∈ Finset.Ico (2 * n) (2 * n + M), f k =
          ((∏ j ∈ Finset.range M, (1 - a j) : ℝ) : ℂ) := by
        rw [Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel_left, Complex.ofReal_prod]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        simp only [f, a, sub_sub_cancel, show 2 * n + j + 1 = 2 * n + 1 + j by omega]
      rw [hico, show (-1 : ℂ) * ((∏ j ∈ Finset.range M, (1 - a j) : ℝ) : ℂ) - (-1) =
          (((1 - ∏ j ∈ Finset.range M, (1 - a j) : ℝ) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs]
      obtain ⟨hge, hle⟩ := prod_one_sub_ge_one_sub_sum ha_bounds M
      rw [abs_of_nonneg (by linarith)]
      calc 1 - ∏ j ∈ Finset.range M, (1 - a j)
          ≤ ∑ j ∈ Finset.range M, a j := by linarith
        _ ≤ ∑ j ∈ Finset.range M,
              (Real.pi ^ 2 / (2 * ((2 * n + 1 : ℕ) : ℝ) ^ 2)) * (1 / 4 : ℝ) ^ j :=
            Finset.sum_le_sum fun j _ ↦ ha_le j
        _ ≤ (Real.pi ^ 2 / (2 * ((2 * n + 1 : ℕ) : ℝ) ^ 2)) * ∑' j : ℕ, (1 / 4 : ℝ) ^ j := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left ((summable_geometric_of_lt_one (by norm_num)
              (by norm_num)).sum_le_tsum (Finset.range M) fun _ _ ↦ by positivity) (by positivity)
        _ = (2 * Real.pi ^ 2 / 3) / (((2 * n + 1 : ℕ) : ℝ) ^ 2) := by
            rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
    exact le_of_tendsto (((charFun_factorialBernoulliMeasure t).comp
      ((tendsto_add_atTop_nat (2 * n)).congr fun M ↦ add_comm M (2 * n))).sub_const (-1)).norm
      (Eventually.of_forall htail_norm)
  rw [Metric.tendsto_atTop]; intro ε hε
  have hzero : Tendsto (fun n : ℕ ↦ (2 * Real.pi ^ 2 / 3) / (((2 * n + 1 : ℕ) : ℝ) ^ 2))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def] using
      (tendsto_const_nhds (x := (2 * Real.pi ^ 2 / 3 : ℝ))).div_atTop
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
          (tendsto_natCast_atTop_atTop.comp
            (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩)))
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hzero) ε hε
  refine ⟨max 1 N, fun n hn ↦ ?_⟩
  have hlt := hN n (le_trans (le_max_right _ _) hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
  rw [dist_eq_norm]; exact (hbound n (le_trans (le_max_left _ _) hn)).trans_lt hlt

/-- The characteristic function of `factorialBernoulliMeasure` does not vanish at infinity. -/
theorem not_tendsto_charFun_factorialBernoulliMeasure_cocompact :
    ¬ Tendsto (charFun factorialBernoulliMeasure) (cocompact ℝ) (𝓝 0) := by
  intro hlim
  have hscale : Tendsto (fun n : ℕ ↦ Real.pi * ((2 * n).factorial : ℝ)) atTop (cocompact ℝ) :=
    ((tendsto_natCast_atTop_atTop.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦
      hn.trans ((by omega : n ≤ 2 * n).trans (Nat.self_le_factorial (2 * n)))⟩)).const_mul_atTop
      Real.pi_pos).mono_right atTop_le_cocompact
  have h0 : (-1 : ℂ) = 0 := tendsto_nhds_unique
    tendsto_charFun_factorialBernoulliMeasure_pi_mul_two_mul_factorial (hlim.comp hscale)
  norm_num at h0

/-- **Continuous Singularity of the Factorial Bernoulli Convolution**. -/
theorem mutuallySingular_factorialBernoulliMeasure_volume :
    factorialBernoulliMeasure ⟂ₘ volume ∧ NullSingletonClass factorialBernoulliMeasure :=
  hasInfiniteConv_factorialBernoulliMeasure
    |>.mutuallySingular_volume_and_nullSingletonClass_of_not_tendsto_charFun
      isPurelyAtomicMeasure_factorialBernoulliSeq nullSingletonClass_factorialBernoulliMeasure
      not_tendsto_charFun_factorialBernoulliMeasure_cocompact

end FactorialBernoulli

/-! ### Rademacher Uniform Infinite Convolution and Trichotomy Witnesses -/

section TrichotomyWitnesses

/-- The `k`-th Rademacher binary digit measure `(1/2) δ_0 + (1/2) δ_{2^{-(k+1)}}`. -/
def rademacherDigitMeasure (k : ℕ) : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac ((2 : ℝ) ^ (k + 1))⁻¹

/-- Definitional unfolding of `MeasureTheory.rademacherDigitMeasure`. -/
theorem rademacherDigitMeasure_def (k : ℕ) : rademacherDigitMeasure k =
    (1 / 2 : ℝ≥0∞) • Measure.dirac 0 +
      (1 / 2 : ℝ≥0∞) • Measure.dirac ((2 : ℝ) ^ (k + 1))⁻¹ := by rfl

/-- Each Rademacher binary digit measure is a probability measure. -/
instance instIsProbabilityMeasureRademacherDigitMeasure (k : ℕ) :
    IsProbabilityMeasure (rademacherDigitMeasure k) where
  measure_univ := by rw [rademacherDigitMeasure_def]; simp [ENNReal.inv_two_add_inv_two]

/-- Each Rademacher binary digit measure is purely atomic. -/
theorem isPurelyAtomicMeasure_rademacherDigitMeasure (k : ℕ) :
    IsPurelyAtomicMeasure (rademacherDigitMeasure k) :=
  rademacherDigitMeasure_def k ▸ isPurelyAtomicMeasure_add
    (isPurelyAtomicMeasure_smul _ (isPurelyAtomicMeasure_dirac 0))
    (isPurelyAtomicMeasure_smul _ (isPurelyAtomicMeasure_dirac _))

/-- Sequential convolution of `rademacherDigitMeasure` is uniform on `{m / 2 ^ n | m < 2 ^ n}`. -/
theorem seqConv_rademacherDigitMeasure :
    ∀ n : ℕ, seqConv rademacherDigitMeasure n =
      ((2 : ℝ≥0∞) ^ n)⁻¹ • ∑ m ∈ Finset.range (2 ^ n), Measure.dirac ((m : ℝ) / (2 : ℝ) ^ n)
  | 0 => by simp [seqConv_zero]
  | n + 1 => by
      rw [seqConv_succ, seqConv_rademacherDigitMeasure n, rademacherDigitMeasure_def,
        seqConv_twoPoint_step]
      congr 1
      let e : Fin (2 ^ n) × Fin 2 ≃ Fin (2 ^ (n + 1)) :=
        ⟨fun p ↦ ⟨2 * p.1.1 + p.2.1, by have := p.1.2; have := p.2.2; rw [pow_succ']; omega⟩,
          fun m ↦ (⟨m.1 / 2, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq m.2 (pow_succ' 2 n))⟩,
            ⟨m.1 % 2, Nat.mod_lt _ (by norm_num)⟩),
          fun p ↦ Prod.ext (Fin.ext (by have := p.2.2; dsimp; omega))
            (Fin.ext (by have := p.2.2; dsimp; omega)),
          fun m ↦ Fin.ext (by dsimp; omega)⟩
      symm
      rw [← Fin.sum_univ_eq_sum_range (fun m ↦ Measure.dirac ((m : ℝ) / (2 : ℝ) ^ (n + 1))),
        ← Equiv.sum_comp e, Fintype.sum_prod_type]
      simp_rw [Fin.sum_univ_two, Finset.sum_add_distrib]
      congr 1 <;> rw [← Fin.sum_univ_eq_sum_range] <;>
        refine Finset.sum_congr rfl fun m _ ↦ congrArg _ ?_
      · simp only [e, Equiv.coe_fn_mk, Fin.val_zero, add_zero, Nat.cast_mul, Nat.cast_ofNat,
          pow_succ']; field_simp
      · simp only [e, Equiv.coe_fn_mk, Fin.val_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
          Nat.cast_one, pow_succ']; field_simp

/-- The uniform Lebesgue measure on `[0, 1]` is the infinite convolution of
`rademacherDigitMeasure`. -/
theorem volume_restrict_Icc_eq_infiniteConv :
    HasInfiniteConv rademacherDigitMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  let μ01 : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hprob : IsProbabilityMeasure μ01 := ⟨by simp [μ01, Real.volume_Icc]⟩
  let I : ℕ → ℕ → Set ℝ := fun n m ↦
    Set.Ico ((m : ℝ) / (2 : ℝ) ^ n) (((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n)
  have hunion (n : ℕ) : (⋃ m ∈ Finset.range (2 ^ n), I n m) = Set.Ico (0 : ℝ) 1 := by
    ext x; simp only [I, mem_iUnion, Finset.mem_range, mem_Ico, exists_prop]
    refine ⟨fun ⟨m, hm, hx1, hx2⟩ ↦ ⟨(div_nonneg (Nat.cast_nonneg m) (by positivity)).trans hx1,
      hx2.trans_le ((div_le_one (by positivity)).mpr (by exact_mod_cast hm))⟩,
      fun ⟨hx0, hx1⟩ ↦ ?_⟩
    let m := Nat.floor (x * (2 : ℝ) ^ n)
    have hm_lt : m < 2 ^ n := (Nat.floor_lt (mul_nonneg hx0 (by positivity))).mpr (by
      simpa [Nat.cast_pow, Nat.cast_ofNat] using
        mul_lt_mul_of_pos_right hx1 (by positivity : (0 : ℝ) < (2 : ℝ) ^ n))
    refine ⟨m, hm_lt, (div_le_iff₀ (by positivity)).mpr (Nat.floor_le
      (mul_nonneg hx0 (by positivity))), (lt_div_iff₀ (by positivity)).mpr ?_⟩
    simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (x * (2 : ℝ) ^ n)
  have hIsub (n m : ℕ) (hm : m ∈ Finset.range (2 ^ n)) : I n m ⊆ Set.Icc (0 : ℝ) 1 := fun x hx ↦
    let hx' : x ∈ Set.Ico (0 : ℝ) 1 := (hunion n) ▸ mem_iUnion₂.mpr ⟨m, hm, hx⟩
    ⟨hx'.1, hx'.2.le⟩
  refine hasInfiniteConv_of_partition_Icc (fun _ ↦ inferInstance) (fun n ↦ Finset.range (2 ^ n))
    I (fun n m ↦ (m : ℝ) / (2 : ℝ) ^ n) (fun n ↦ ((2 : ℝ) ^ n)⁻¹) ?_
    (fun _ _ ↦ measurableSet_Ico) hIsub (fun n m hm ↦ ⟨div_nonneg (Nat.cast_nonneg m)
      (by positivity), (div_le_one (by positivity)).mpr
        (by exact_mod_cast (Finset.mem_range.mp hm).le)⟩)
    (fun n m₁ _ m₂ _ hne ↦ ?_) (fun n ↦ ?_) (fun n m _ y hy ↦ ?_) (fun n f ↦ ?_)
  · simpa only [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹)
      (by norm_num) (by norm_num)
  · rcases lt_trichotomy m₁ m₂ with hlt | rfl | hlt
    · refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
      have hdiv : ((m₁ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n ≤ (m₂ : ℝ) / (2 : ℝ) ^ n :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) (by positivity)
      linarith [hx₁.2, hx₂.1]
    · exact absurd rfl hne
    · refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
      have hdiv : ((m₂ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n ≤ (m₁ : ℝ) / (2 : ℝ) ^ n :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) (by positivity)
      linarith [hx₂.2, hx₁.1]
  · rw [hunion n, Measure.restrict_apply₀ measurableSet_Ico.compl.nullMeasurableSet]
    have hinter : (Set.Ico (0 : ℝ) 1)ᶜ ∩ Set.Icc (0 : ℝ) 1 = {1} := by
      ext x; simp only [mem_inter_iff, mem_compl_iff, mem_Ico, mem_Icc, mem_singleton_iff]
      exact ⟨fun ⟨hx, h0, h1⟩ ↦ le_antisymm h1 (not_lt.mp fun hlt ↦ hx ⟨h0, hlt⟩),
        fun h ↦ by subst h; norm_num⟩
    rw [hinter, Real.volume_singleton]
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hy.1)]
    have := hy.2
    have heq : (((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) - (m : ℝ) / (2 : ℝ) ^ n = ((2 : ℝ) ^ n)⁻¹ := by
      push_cast; ring
    linarith
  · rw [seqConv_rademacherDigitMeasure n, integral_smul_measure,
      integral_finsetSum_measure (fun _ _ ↦ integrable_dirac (by simp))]
    simp_rw [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
      smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [measureReal_def, Measure.restrict_apply measurableSet_Ico,
      inter_eq_left.mpr (hIsub n m hm), Real.volume_Ico, ENNReal.toReal_ofReal
      (sub_nonneg.mpr (div_le_div_of_nonneg_right (by push_cast; linarith) (by positivity)))]
    push_cast; ring_nf

/-- Explicit witnesses showing that all three pure regimes of the Jessen–Wintner trichotomy are
realized by infinite convolutions of purely atomic probability measures on `ℝ`. -/
theorem exists_jessenWintner_three_types_witnesses :
    (∃ (η₁ : ℕ → Measure ℝ) (μ₁ : Measure ℝ),
      (∀ k, IsPurelyAtomicMeasure (η₁ k)) ∧ HasInfiniteConv η₁ μ₁ ∧
      IsPurelyAtomicMeasure μ₁ ∧ ¬ NullSingletonClass μ₁) ∧
    (∃ (η₂ : ℕ → Measure ℝ) (μ₂ : Measure ℝ),
      (∀ k, IsPurelyAtomicMeasure (η₂ k)) ∧ HasInfiniteConv η₂ μ₂ ∧
      NullSingletonClass μ₂ ∧ μ₂ ⟂ₘ volume) ∧
    (∃ (η₃ : ℕ → Measure ℝ) (μ₃ : Measure ℝ),
      (∀ k, IsPurelyAtomicMeasure (η₃ k)) ∧ HasInfiniteConv η₃ μ₃ ∧
      μ₃ ≪ volume) :=
  ⟨⟨fun k ↦ Measure.dirac ((2⁻¹ : ℝ) ^ k), Measure.dirac (2 : ℝ),
      fun k ↦ isPurelyAtomicMeasure_dirac _,
      by simpa using hasInfiniteConv_dirac_geometric (1 : ℝ),
      isPurelyAtomicMeasure_dirac 2, fun h ↦ absurd
        (Measure.dirac_apply_of_mem (mem_singleton (2 : ℝ)) ▸ h.measure_singleton 2) one_ne_zero⟩,
    ⟨cantorDigitMeasure, TauCeti.cantorStieltjesFunction.measure,
      isPurelyAtomicMeasure_cantorDigitMeasure, cantorMeasure_eq_infiniteConv,
      inferInstance, TauCeti.mutuallySingular_cantorStieltjesFunction_measure_volume⟩,
    ⟨rademacherDigitMeasure, volume.restrict (Set.Icc (0 : ℝ) 1),
      isPurelyAtomicMeasure_rademacherDigitMeasure, volume_restrict_Icc_eq_infiniteConv,
      Measure.restrict_le_self.absolutelyContinuous⟩⟩

end TrichotomyWitnesses

end MeasureTheory
