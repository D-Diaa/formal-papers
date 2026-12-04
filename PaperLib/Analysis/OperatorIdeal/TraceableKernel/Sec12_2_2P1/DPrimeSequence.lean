module

public import PaperLib.Analysis.OperatorIdeal.TraceableKernel.Sec12_2_2P1.QuotientHaar
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Order.Zorn
import Mathlib.Topology.Compactness.SigmaCompact
import TauCeti.MeasureTheory.Function.Lp.LocallyCompact

/-!
# `D'`-Sequences, Smoothening, and Lebesgue Differentiation on Topological Groups

Reusable infrastructure for Edwards–Hewitt `D'`-sequences on locally compact topological groups,
closure under products and discrete quotients, neighborhood averages and smoothenings, regular
(Lebesgue) points and their stability under continuous multipliers, the Vitali weak-`(1, 1)`
maximal inequality, and the Lebesgue differentiation theorem. All declarations are proved
unconditionally under standard Lean axioms.

## Main declarations

All public declarations live in `namespace MeasureTheory.DiagonalIndentation`:

* `MeasureTheory.DiagonalIndentation.IsOpenDPrimeSequence`, `isOpenDPrimeSequence_iff`:
  Edwards–Hewitt `D'`-sequence of shrinking relatively compact open identity neighborhoods
  satisfying a uniform doubling condition `μ (U k * (U k)⁻¹) ≤ C * μ (U k)`.
* `IsOpenDPrimeSequence.nonempty`, `IsOpenDPrimeSequence.measurableSet`,
  `IsOpenDPrimeSequence.smul_isOpen`, `IsOpenDPrimeSequence.smul_measurableSet`,
  `IsOpenDPrimeSequence.smul_isCompact_closure`, `IsOpenDPrimeSequence.measure_pos`,
  `IsOpenDPrimeSequence.measure_ne_zero`, `IsOpenDPrimeSequence.measure_lt_top`,
  `IsOpenDPrimeSequence.measure_ne_top`, `IsOpenDPrimeSequence.measure_real_pos`,
  `IsOpenDPrimeSequence.measure_smul_eq`, `IsOpenDPrimeSequence.measureReal_smul_eq`,
  `IsOpenDPrimeSequence.of_smul`, `IsOpenDPrimeSequence.of_haarMeasure`,
  `IsOpenDPrimeSequence.eventually_smul_subset`:
  basic topological, measure-theoretic, and Haar-invariance API for `D'`-sequences.
* `IsOpenDPrimeSequence.prod`, `IsOpenDPrimeSequence.prod_self`,
  `IsOpenDPrimeSequence.quotient`, `IsOpenDPrimeSequence.quotient_prod_self`,
  `image_quotientGroup_mk_inv_eq`, `prod_inv_eq`:
  closure of `D'`-sequences and symmetry under products and quotients by discrete subgroups.
* `dPrimeAverage`, `dPrimeAverage_def`, `dPrimeAverage_eq`, `dPrimeAverage_prod_eq`,
  `dPrimeAverage_congr_ae`, `smoothening`, `smoothening_def`, `smoothening_eq_of_tendsto`,
  `smoothening_congr_ae`, `IsDPrimeRegularPoint`, `isDPrimeRegularPoint_def`,
  `isDPrimeRegularPoint_iff`, `IsDPrimeRegularPoint.tendsto_dPrimeAverage`,
  `IsDPrimeRegularPoint.tendsto_norm_sub_smoothening`, `isDPrimeRegularPoint_congr_ae`,
  `IsDPrimeRegularPoint.congr_ae`, `IsDPrimeRegularPoint.of_continuousAt`,
  `IsOpenDPrimeSequence.smoothening_eq_of_continuousAt`,
  `IsDPrimeRegularPoint.of_continuousAt_of_locallyIntegrable`,
  `IsOpenDPrimeSequence.smoothening_eq_of_continuousAt_of_locallyIntegrable`:
  `D'`-averages, smoothening limits, and regular (Lebesgue) points.
* `IsOpenDPrimeSequence.continuous_dPrimeAverage`,
  `IsOpenDPrimeSequence.aestronglyMeasurable_smoothening_comp`:
  continuity of `D'`-averages for locally integrable functions and strong measurability of
  smoothenings pulled back along measurable maps.
* `IsOpenDPrimeSequence.isDPrimeRegularPoint_smul_of_continuousAt`,
  `IsOpenDPrimeSequence.smoothening_smul_of_continuousAt`,
  `IsOpenDPrimeSequence.isDPrimeRegularPoint_smul_iff_of_continuousAt_ne_zero`,
  `IsOpenDPrimeSequence.isDPrimeRegularPoint_mul_of_continuousAt`,
  `IsOpenDPrimeSequence.smoothening_mul_of_continuousAt`,
  `IsOpenDPrimeSequence.isDPrimeRegularPoint_mul_iff_of_continuousAt_ne_zero`:
  stability of regular points and smoothenings under continuous scalar and complex multipliers.
* `IsOpenDPrimeSequence.weak_type_one_one`,
  `IsOpenDPrimeSequence.ae_tendsto_norm_sub_of_integrable`,
  `IsOpenDPrimeSequence.ae_tendsto_norm_sub_of_locallyIntegrable`,
  `IsOpenDPrimeSequence.ae_isDPrimeRegularPoint_of_locallyIntegrable`,
  `IsOpenDPrimeSequence.ae_tendsto_dPrimeAverage_of_locallyIntegrable`,
  `IsOpenDPrimeSequence.smoothening_ae_eq_of_locallyIntegrable`:
  Edwards–Hewitt Vitali weak-`(1, 1)` maximal inequality and Lebesgue differentiation theorem.
-/

public section

noncomputable section

open Filter Function MeasureTheory MeasureTheory.Measure Set TopologicalSpace Topology
open scoped ENNReal NNReal Pointwise

namespace MeasureTheory.DiagonalIndentation

/-! ### 1. `D'`-sequences and basic API -/

/-- An Edwards–Hewitt `D'`-sequence for a measure `μ` on a topological group `G`: an antitone
sequence of relatively compact open identity neighborhoods shrinking to `1` and satisfying a
uniform doubling inequality `μ (U k * (U k)⁻¹) ≤ C * μ (U k)`. -/
structure IsOpenDPrimeSequence {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    (μ : Measure G) (U : ℕ → Set G) : Prop where
  /-- Each neighborhood `U k` is open. -/
  isOpen : ∀ k, IsOpen (U k)
  /-- Each neighborhood `U k` contains the identity `1`. -/
  one_mem : ∀ k, (1 : G) ∈ U k
  /-- The closure of each `U k` is compact. -/
  isCompact_closure : ∀ k, IsCompact (closure (U k))
  /-- The sequence `U` is antitone (`U j ⊆ U i` for `i ≤ j`). -/
  antitone : Antitone U
  /-- Every neighborhood of `1` eventually contains `U k`. -/
  tendsto_nhds : ∀ W ∈ 𝓝 (1 : G), ∀ᶠ k in atTop, U k ⊆ W
  /-- Uniform doubling condition `μ (U k * (U k)⁻¹) ≤ C * μ (U k)`. -/
  exists_doubling : ∃ C : ℝ≥0, ∀ k, μ (U k * (U k)⁻¹) ≤ C * μ (U k)

/-- Explicit characterization of `IsOpenDPrimeSequence` in terms of its defining properties. -/
theorem isOpenDPrimeSequence_iff {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    (μ : Measure G) (U : ℕ → Set G) :
    IsOpenDPrimeSequence μ U ↔
      (∀ k, IsOpen (U k)) ∧
      (∀ k, (1 : G) ∈ U k) ∧
      (∀ k, IsCompact (closure (U k))) ∧
      Antitone U ∧
      (∀ W ∈ 𝓝 (1 : G), ∀ᶠ k in atTop, U k ⊆ W) ∧
      (∃ C : ℝ≥0, ∀ k, μ (U k * (U k)⁻¹) ≤ C * μ (U k)) := by
  exact ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩,
    fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

section BasicAPI

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  {μ : Measure G} {U : ℕ → Set G}

/-- Each set `U k` in a `D'`-sequence is nonempty. -/
theorem IsOpenDPrimeSequence.nonempty (hU : IsOpenDPrimeSequence μ U) (k : ℕ) : (U k).Nonempty :=
  ⟨1, hU.one_mem k⟩

/-- Each set `U k` in a `D'`-sequence is measurable. -/
theorem IsOpenDPrimeSequence.measurableSet [OpensMeasurableSpace G]
    (hU : IsOpenDPrimeSequence μ U) (k : ℕ) : MeasurableSet (U k) :=
  (hU.isOpen k).measurableSet

/-- Left translates `x • U k` of sets in a `D'`-sequence are open. -/
theorem IsOpenDPrimeSequence.smul_isOpen [ContinuousMul G]
    (hU : IsOpenDPrimeSequence μ U) (k : ℕ) (x : G) : IsOpen (x • U k) := by
  have heq : x • U k = (fun y : G ↦ x⁻¹ * y) ⁻¹' U k := by
    ext y
    simp [Set.mem_smul_set_iff_inv_smul_mem]
  rw [heq]
  exact (hU.isOpen k).preimage (continuous_const_mul x⁻¹)

/-- Left translates `x • U k` of sets in a `D'`-sequence are measurable. -/
theorem IsOpenDPrimeSequence.smul_measurableSet [ContinuousMul G] [OpensMeasurableSpace G]
    (hU : IsOpenDPrimeSequence μ U) (k : ℕ) (x : G) : MeasurableSet (x • U k) :=
  (hU.smul_isOpen k x).measurableSet

/-- Left translates `x • U k` of sets in a `D'`-sequence have compact closure. -/
theorem IsOpenDPrimeSequence.smul_isCompact_closure [IsTopologicalGroup G]
    (hU : IsOpenDPrimeSequence μ U) (k : ℕ) (x : G) : IsCompact (closure (x • U k)) := by
  have hsmul : x • U k = (Homeomorph.mulLeft x) '' U k := by
    ext y
    simp [Set.mem_smul_set_iff_inv_smul_mem]
  rw [hsmul, ← Homeomorph.image_closure]
  exact (hU.isCompact_closure k).image (continuous_const_mul x)

/-- Every `U k` in a `D'`-sequence has positive measure for an open-positive measure `μ`. -/
theorem IsOpenDPrimeSequence.measure_pos [μ.IsOpenPosMeasure]
    (hU : IsOpenDPrimeSequence μ U) (k : ℕ) : 0 < μ (U k) :=
  (hU.isOpen k).measure_pos μ (hU.nonempty k)

/-- Every `U k` in a `D'`-sequence has nonzero measure for an open-positive measure `μ`. -/
theorem IsOpenDPrimeSequence.measure_ne_zero [μ.IsOpenPosMeasure]
    (hU : IsOpenDPrimeSequence μ U) (k : ℕ) : μ (U k) ≠ 0 :=
  (hU.measure_pos k).ne'

/-- Every `U k` in a `D'`-sequence has finite measure for a measure finite on compacts. -/
theorem IsOpenDPrimeSequence.measure_lt_top [IsFiniteMeasureOnCompacts μ]
    (hU : IsOpenDPrimeSequence μ U) (k : ℕ) : μ (U k) < ∞ :=
  (measure_mono subset_closure).trans_lt (hU.isCompact_closure k).measure_lt_top

/-- Every `U k` in a `D'`-sequence has non-infinite measure for a measure finite on compacts. -/
theorem IsOpenDPrimeSequence.measure_ne_top [IsFiniteMeasureOnCompacts μ]
    (hU : IsOpenDPrimeSequence μ U) (k : ℕ) : μ (U k) ≠ ∞ :=
  (hU.measure_lt_top k).ne

/-- Every `U k` in a `D'`-sequence has strictly positive real measure `μ.real (U k)`. -/
theorem IsOpenDPrimeSequence.measure_real_pos [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ]
    (hU : IsOpenDPrimeSequence μ U) (k : ℕ) : 0 < μ.real (U k) :=
  ENNReal.toReal_pos (hU.measure_ne_zero k) (hU.measure_ne_top k)

omit [TopologicalSpace G] in
/-- Left invariance of `μ (x • s)` for any left-invariant measure on a measurable-mul group. -/
private lemma measure_smul_set_eq [MeasurableMul G] (μ : Measure G) [μ.IsMulLeftInvariant]
    (x : G) (s : Set G) : μ (x • s) = μ s := by
  have heq : x • s = (fun y : G ↦ x⁻¹ * y) ⁻¹' s := by
    ext y
    simp [Set.mem_smul_set_iff_inv_smul_mem]
  rw [heq, measure_preimage_mul]

/-- Every left translate `x • U k` has the same measure as `U k`. -/
theorem IsOpenDPrimeSequence.measure_smul_eq [MeasurableMul G] [μ.IsMulLeftInvariant]
    (_hU : IsOpenDPrimeSequence μ U) (k : ℕ) (x : G) : μ (x • U k) = μ (U k) :=
  measure_smul_set_eq μ x (U k)

/-- Every left translate `x • U k` has nonzero measure for a left-invariant open-positive
measure. -/
theorem IsOpenDPrimeSequence.smul_measure_ne_zero [MeasurableMul G] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] (hU : IsOpenDPrimeSequence μ U) (k : ℕ) (x : G) : μ (x • U k) ≠ 0 := by
  rw [hU.measure_smul_eq]
  exact hU.measure_ne_zero k

/-- Every left translate `x • U k` has finite measure for a left-invariant measure finite on
compacts. -/
theorem IsOpenDPrimeSequence.smul_measure_ne_top [MeasurableMul G] [μ.IsMulLeftInvariant]
    [IsFiniteMeasureOnCompacts μ] (hU : IsOpenDPrimeSequence μ U) (k : ℕ) (x : G) :
    μ (x • U k) ≠ ∞ := by
  rw [hU.measure_smul_eq]
  exact hU.measure_ne_top k

/-- Every left translate `x • U k` has the same real measure as `U k`. -/
theorem IsOpenDPrimeSequence.measureReal_smul_eq [MeasurableMul G] [μ.IsMulLeftInvariant]
    (hU : IsOpenDPrimeSequence μ U) (k : ℕ) (x : G) : μ.real (x • U k) = μ.real (U k) := by
  rw [measureReal_def, measureReal_def, hU.measure_smul_eq k x]

/-- Left translates `x • U k` eventually lie inside any neighborhood `W ∈ 𝓝 x`. -/
theorem IsOpenDPrimeSequence.eventually_smul_subset [ContinuousMul G]
    (hU : IsOpenDPrimeSequence μ U) {x : G} {W : Set G} (hW : W ∈ 𝓝 x) :
    ∀ᶠ k in atTop, x • U k ⊆ W := by
  have hpre : (fun z : G ↦ x * z) ⁻¹' W ∈ 𝓝 (1 : G) := by
    have hcont : ContinuousAt (fun z : G ↦ x * z) 1 := (continuous_const_mul x).continuousAt
    refine hcont.preimage_mem_nhds ?_
    simpa using hW
  filter_upwards [hU.tendsto_nhds _ hpre] with k hk
  rintro _ ⟨z, hz, rfl⟩
  exact hk hz

/-- Scaling a measure preserves `D'`-sequences with the same doubling constant. -/
theorem IsOpenDPrimeSequence.of_smul (hU : IsOpenDPrimeSequence μ U) (c : ℝ≥0∞) :
    IsOpenDPrimeSequence (c • μ) U where
  isOpen := hU.isOpen
  one_mem := hU.one_mem
  isCompact_closure := hU.isCompact_closure
  antitone := hU.antitone
  tendsto_nhds := hU.tendsto_nhds
  exists_doubling := by
    obtain ⟨C, hC⟩ := hU.exists_doubling
    refine ⟨C, fun k ↦ ?_⟩
    simp only [smul_apply, smul_eq_mul]
    calc
      c * μ (U k * (U k)⁻¹) ≤ c * ((C : ℝ≥0∞) * μ (U k)) := by gcongr; exact hC k
      _ = (C : ℝ≥0∞) * (c * μ (U k)) := by ring

/-- A `D'`-sequence for one Haar measure `μ` on a locally compact Hausdorff topological group is
automatically a `D'`-sequence for any other Haar measure `ν`. -/
theorem IsOpenDPrimeSequence.of_haarMeasure [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [BorelSpace G] {μ ν : Measure G} [IsHaarMeasure μ] [IsHaarMeasure ν]
    {U : ℕ → Set G} (hU : IsOpenDPrimeSequence μ U) : IsOpenDPrimeSequence ν U where
  isOpen := hU.isOpen
  one_mem := hU.one_mem
  isCompact_closure := hU.isCompact_closure
  antitone := hU.antitone
  tendsto_nhds := hU.tendsto_nhds
  exists_doubling := by
    obtain ⟨C, hC⟩ := hU.exists_doubling
    refine ⟨C, fun k ↦ ?_⟩
    have hK_mul : IsCompact (closure (U k) * (closure (U k))⁻¹) :=
      (hU.isCompact_closure k).mul (hU.isCompact_closure k).inv
    have hsub : closure (U k * (U k)⁻¹) ⊆ closure (U k) * (closure (U k))⁻¹ :=
      closure_minimal (Set.mul_subset_mul subset_closure (Set.inv_subset_inv.mpr subset_closure))
        hK_mul.isClosed
    have hmul_cpt : IsCompact (closure (U k * (U k)⁻¹)) :=
      hK_mul.of_isClosed_subset isClosed_closure hsub
    have h1 := measure_isMulInvariant_eq_smul_of_isCompact_closure ν μ hmul_cpt
    have h2 := measure_isMulInvariant_eq_smul_of_isCompact_closure ν μ (hU.isCompact_closure k)
    rw [h1, h2]
    simp only [ENNReal.smul_def, smul_eq_mul]
    calc
      (haarScalarFactor ν μ : ℝ≥0∞) * μ (U k * (U k)⁻¹)
        ≤ (haarScalarFactor ν μ : ℝ≥0∞) * ((C : ℝ≥0∞) * μ (U k)) := by gcongr; exact hC k
      _ = (C : ℝ≥0∞) * ((haarScalarFactor ν μ : ℝ≥0∞) * μ (U k)) := by ring

end BasicAPI

/-! ### 2. Closure under products, quotients, and symmetry -/

section ProductAndQuotient

/-- The product of two `D'`-sequences is a `D'`-sequence for the product measure. -/
theorem IsOpenDPrimeSequence.prod {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    [TopologicalSpace G₁] [TopologicalSpace G₂] [MeasurableSpace G₁] [MeasurableSpace G₂]
    {μ₁ : Measure G₁} {μ₂ : Measure G₂} [SFinite μ₂]
    {U₁ : ℕ → Set G₁} {U₂ : ℕ → Set G₂}
    (hU₁ : IsOpenDPrimeSequence μ₁ U₁) (hU₂ : IsOpenDPrimeSequence μ₂ U₂) :
    IsOpenDPrimeSequence (μ₁.prod μ₂) (fun k ↦ U₁ k ×ˢ U₂ k) where
  isOpen k := (hU₁.isOpen k).prod (hU₂.isOpen k)
  one_mem k := ⟨hU₁.one_mem k, hU₂.one_mem k⟩
  isCompact_closure k := by
    rw [closure_prod_eq]
    exact (hU₁.isCompact_closure k).prod (hU₂.isCompact_closure k)
  antitone _ _ h := Set.prod_mono (hU₁.antitone h) (hU₂.antitone h)
  tendsto_nhds W hW := by
    rw [nhds_prod_eq] at hW
    obtain ⟨W₁, hW₁, W₂, hW₂, hsub⟩ := Filter.mem_prod_iff.mp hW
    filter_upwards [hU₁.tendsto_nhds W₁ hW₁, hU₂.tendsto_nhds W₂ hW₂] with k hk₁ hk₂
    exact (Set.prod_mono hk₁ hk₂).trans hsub
  exists_doubling := by
    obtain ⟨C₁, hC₁⟩ := hU₁.exists_doubling
    obtain ⟨C₂, hC₂⟩ := hU₂.exists_doubling
    refine ⟨C₁ * C₂, fun k ↦ ?_⟩
    have hsub : (U₁ k ×ˢ U₂ k) * (U₁ k ×ˢ U₂ k)⁻¹ ⊆
        (U₁ k * (U₁ k)⁻¹) ×ˢ (U₂ k * (U₂ k)⁻¹) := by
      rintro ⟨x₁, x₂⟩ ⟨⟨a₁, a₂⟩, ⟨ha₁, ha₂⟩, ⟨b₁, b₂⟩, ⟨hb₁, hb₂⟩, hEq⟩
      have h1 : a₁ * b₁ = x₁ := congrArg Prod.fst hEq
      have h2 : a₂ * b₂ = x₂ := congrArg Prod.snd hEq
      exact ⟨⟨a₁, ha₁, b₁, hb₁, h1⟩, ⟨a₂, ha₂, b₂, hb₂, h2⟩⟩
    calc
      (μ₁.prod μ₂) ((U₁ k ×ˢ U₂ k) * (U₁ k ×ˢ U₂ k)⁻¹)
        ≤ (μ₁.prod μ₂) ((U₁ k * (U₁ k)⁻¹) ×ˢ (U₂ k * (U₂ k)⁻¹)) := measure_mono hsub
      _ = μ₁ (U₁ k * (U₁ k)⁻¹) * μ₂ (U₂ k * (U₂ k)⁻¹) := Measure.prod_prod _ _
      _ ≤ ((C₁ : ℝ≥0∞) * μ₁ (U₁ k)) * ((C₂ : ℝ≥0∞) * μ₂ (U₂ k)) :=
          mul_le_mul' (hC₁ k) (hC₂ k)
      _ = ((C₁ * C₂ : ℝ≥0) : ℝ≥0∞) * (μ₁ (U₁ k) * μ₂ (U₂ k)) := by
          rw [ENNReal.coe_mul]
          ring
      _ = ((C₁ * C₂ : ℝ≥0) : ℝ≥0∞) * (μ₁.prod μ₂) (U₁ k ×ˢ U₂ k) := by
          rw [Measure.prod_prod]

/-- The self-product `k ↦ U k ×ˢ U k` of a `D'`-sequence is a `D'`-sequence for `μ.prod μ`. -/
theorem IsOpenDPrimeSequence.prod_self {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] {μ : Measure G} [SFinite μ] {U : ℕ → Set G}
    (hU : IsOpenDPrimeSequence μ U) :
    IsOpenDPrimeSequence (μ.prod μ) (fun k ↦ U k ×ˢ U k) :=
  hU.prod hU

/-- The image of a `D'`-sequence contained in a fundamental domain `D` under the quotient map
`QuotientGroup.mk : G → G ⧸ H` is a `D'`-sequence for the quotient Haar measure `μGH`. -/
theorem IsOpenDPrimeSequence.quotient {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G]
    {H : Subgroup G} [DiscreteTopology H] [MeasurableSpace G] [BorelSpace G]
    {μG : Measure G} [IsHaarMeasure μG] (μGH : Measure (G ⧸ H))
    [QuotientMeasureEqMeasurePreimage μG μGH] {D : Set G} (hD : IsFundamentalDomain H D μG)
    {U : ℕ → Set G} (hU : IsOpenDPrimeSequence μG U) (hUD : ∀ k, U k ⊆ D) :
    IsOpenDPrimeSequence μGH (fun k ↦ (QuotientGroup.mk : G → G ⧸ H) '' U k) where
  isOpen k := QuotientGroup.isOpenMap_coe (U k) (hU.isOpen k)
  one_mem k := ⟨1, hU.one_mem k, rfl⟩
  isCompact_closure k := by
    have : IsClosed (H : Set G) := H.isClosed_of_discreteTopology
    have hK : IsCompact ((QuotientGroup.mk : G → G ⧸ H) '' closure (U k)) :=
      (hU.isCompact_closure k).image QuotientGroup.continuous_mk
    exact hK.of_isClosed_subset isClosed_closure
      (closure_minimal (Set.image_mono subset_closure) hK.isClosed)
  antitone _ _ h := Set.image_mono (hU.antitone h)
  tendsto_nhds W hW := by
    have hpre : (QuotientGroup.mk : G → G ⧸ H) ⁻¹' W ∈ 𝓝 (1 : G) :=
      QuotientGroup.continuous_mk.continuousAt.preimage_mem_nhds hW
    filter_upwards [hU.tendsto_nhds _ hpre] with k hk
    exact Set.image_subset_iff.mpr hk
  exists_doubling := by
    obtain ⟨C, hC⟩ := hU.exists_doubling
    refine ⟨C, fun k ↦ ?_⟩
    have hmul : ((QuotientGroup.mk : G → G ⧸ H) '' U k) *
        ((QuotientGroup.mk : G → G ⧸ H) '' U k)⁻¹ =
        (QuotientGroup.mk : G → G ⧸ H) '' (U k * (U k)⁻¹) := by
      ext q
      simp only [Set.mem_mul, Set.mem_inv, Set.mem_image]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, q₂, ⟨b, hb, hbq₂⟩, rfl⟩
        refine ⟨a * b⁻¹, ⟨a, ha, b⁻¹, by simpa using hb, rfl⟩, ?_⟩
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, ← inv_inv q₂, ← hbq₂]
      · rintro ⟨_, ⟨a, ha, c, hc, rfl⟩, rfl⟩
        refine ⟨QuotientGroup.mk a, ⟨a, ha, rfl⟩, QuotientGroup.mk c,
          ⟨c⁻¹, hc, by simp [QuotientGroup.mk_inv]⟩, ?_⟩
        rw [QuotientGroup.mk_mul]
    rw [hmul]
    calc
      μGH ((QuotientGroup.mk : G → G ⧸ H) '' (U k * (U k)⁻¹))
        ≤ μG (U k * (U k)⁻¹) :=
          quotient_measure_image_open_le μG μGH hD (hU.isOpen k).mul_right
      _ ≤ (C : ℝ≥0∞) * μG (U k) := hC k
      _ = (C : ℝ≥0∞) * μGH ((QuotientGroup.mk : G → G ⧸ H) '' U k) := by
          rw [quotient_measure_image_open_eq_of_subset_fundamentalDomain μG μGH hD (hUD k)
            (hU.isOpen k)]

/-- The self-product of the quotient image of a `D'`-sequence contained in a fundamental domain is
a `D'`-sequence for `μGH.prod μGH`. -/
theorem IsOpenDPrimeSequence.quotient_prod_self {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {H : Subgroup G} [DiscreteTopology H] [MeasurableSpace G] [BorelSpace G]
    {μG : Measure G} [IsHaarMeasure μG] (μGH : Measure (G ⧸ H))
    [QuotientMeasureEqMeasurePreimage μG μGH] {D : Set G} (hD : IsFundamentalDomain H D μG)
    {U : ℕ → Set G} (hU : IsOpenDPrimeSequence μG U) (hUD : ∀ k, U k ⊆ D) :
    IsOpenDPrimeSequence (μGH.prod μGH)
      (fun k ↦ ((QuotientGroup.mk : G → G ⧸ H) '' U k) ×ˢ
        ((QuotientGroup.mk : G → G ⧸ H) '' U k)) := by
  have hmap : μGH = (μG.restrict D).map (QuotientGroup.mk : G → G ⧸ H) :=
    (isFundamentalDomain_op_of_commGroup hD).projection_respects_measure μGH
  have : SFinite μGH := by
    rw [hmap]
    infer_instance
  exact (hU.quotient μGH hD hUD).prod_self

/-- Quotient projection preserves inverse-symmetry of subsets. -/
theorem image_quotientGroup_mk_inv_eq {G : Type*} [Group G] {H : Subgroup G} [H.Normal]
    {S : Set G} (hS : S⁻¹ = S) :
    ((QuotientGroup.mk : G → G ⧸ H) '' S)⁻¹ = (QuotientGroup.mk : G → G ⧸ H) '' S := by
  ext q
  simp only [Set.mem_inv, Set.mem_image]
  constructor
  · rintro ⟨a, ha, haq⟩
    refine ⟨a⁻¹, by rwa [← hS, Set.mem_inv, inv_inv], ?_⟩
    rw [QuotientGroup.mk_inv, haq, inv_inv]
  · rintro ⟨a, ha, rfl⟩
    refine ⟨a⁻¹, by rwa [← hS, Set.mem_inv, inv_inv], ?_⟩
    rw [QuotientGroup.mk_inv]

/-- Cartesian self-product preserves inverse-symmetry of subsets. -/
theorem prod_inv_eq {G : Type*} [Inv G] {S : Set G} (hS : S⁻¹ = S) :
    (S ×ˢ S)⁻¹ = S ×ˢ S := by
  rw [Set.inv_prod, hS]

end ProductAndQuotient

/-! ### 3. Averages, smoothening, and regular points -/

/-- The `k`-th `D'`-average of `f : G → E` at `x : G`: `⨍ y in x • U k, f y ∂μ`. -/
def dPrimeAverage {G E : Type*} [Group G] [MeasurableSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure G) (U : ℕ → Set G) (f : G → E) (k : ℕ) (x : G) : E :=
  ⨍ y in x • U k, f y ∂μ

/-- Definitional unfolding of `MeasureTheory.DiagonalIndentation.dPrimeAverage`. -/
theorem dPrimeAverage_def {G E : Type*} [Group G] [MeasurableSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure G) (U : ℕ → Set G) (f : G → E) (k : ℕ) (x : G) :
    dPrimeAverage μ U f k x = ⨍ y in x • U k, f y ∂μ := by
  rfl

/-- Explicit integral formula for `dPrimeAverage` under a left-invariant measure. -/
theorem dPrimeAverage_eq {G E : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure G) [μ.IsMulLeftInvariant] (U : ℕ → Set G) (f : G → E) (k : ℕ) (x : G) :
    dPrimeAverage μ U f k x = (μ.real (U k))⁻¹ • ∫ y in x • U k, f y ∂μ := by
  rw [dPrimeAverage_def, setAverage_eq, measureReal_def, measure_smul_set_eq, ← measureReal_def]

/-- Explicit integral formula for `dPrimeAverage` on a self-product `G × G`. -/
theorem dPrimeAverage_prod_eq {G E : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μG : Measure G) [SFinite μG] [μG.IsMulLeftInvariant]
    (U : ℕ → Set G) (f : G × G → E) (k : ℕ) (x y : G) :
    dPrimeAverage (μG.prod μG) (fun k ↦ U k ×ˢ U k) f k (x, y) =
      (μG.real (U k) ^ 2)⁻¹ • ∫ p in (x • U k) ×ˢ (y • U k), f p ∂(μG.prod μG) := by
  have hsmul : ((x, y) : G × G) • (U k ×ˢ U k) = (x • U k) ×ˢ (y • U k) := by
    ext ⟨a, b⟩
    simp [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_prod]
  rw [dPrimeAverage_def, hsmul, setAverage_eq, measureReal_def, Measure.prod_prod,
    measure_smul_set_eq, measure_smul_set_eq, ENNReal.toReal_mul, ← measureReal_def, sq]

/-- Almost-everywhere equal functions have identical `D'`-averages. -/
theorem dPrimeAverage_congr_ae {G E : Type*} [Group G] [MeasurableSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure G} {U : ℕ → Set G} {f g : G → E} (hfg : f =ᵐ[μ] g) (k : ℕ) (x : G) :
    dPrimeAverage μ U f k x = dPrimeAverage μ U g k x := by
  exact average_congr (ae_restrict_of_ae hfg)

/-- The `D'`-averages of the constant zero function vanish identically. -/
@[simp]
theorem dPrimeAverage_zero {G E : Type*} [Group G] [MeasurableSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure G) (U : ℕ → Set G) (k : ℕ) (x : G) :
    dPrimeAverage μ U (0 : G → E) k x = 0 := by
  simp [dPrimeAverage_def]

/-- Scaling commutes with `dPrimeAverage`. -/
@[simp]
theorem dPrimeAverage_smul {G E : Type*} [Group G] [MeasurableSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure G) (U : ℕ → Set G) (c : ℝ) (f : G → E) (k : ℕ) (x : G) :
    dPrimeAverage μ U (fun y ↦ c • f y) k x = c • dPrimeAverage μ U f k x := by
  simp [dPrimeAverage_def, average_const_smul]

/-- Left-translation change of variables for `dPrimeAverage`. -/
private lemma dPrimeAverage_eq_integral_mul {G E : Type*} [Group G] [TopologicalSpace G]
    [ContinuousMul G] [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableMul G]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure G} [μ.IsMulLeftInvariant] {U : ℕ → Set G}
    (hU : IsOpenDPrimeSequence μ U) (f : G → E) (k : ℕ) (x : G) :
    dPrimeAverage μ U f k x = (μ.real (U k))⁻¹ • ∫ z in U k, f (x * z) ∂μ := by
  rw [dPrimeAverage_eq]
  congr 1
  rw [← integral_indicator (hU.smul_measurableSet k x), ← integral_mul_left_eq_self _ x,
    ← integral_indicator (hU.measurableSet k)]
  congr 1
  ext z
  by_cases hz : z ∈ U k
  · have hxz : x * z ∈ x • U k := ⟨z, hz, rfl⟩
    simp [hz, hxz]
  · have hxz : x * z ∉ x • U k := by
      rintro ⟨w, hw, hwz⟩
      exact hz ((mul_left_cancel hwz) ▸ hw)
    simp [hz, hxz]

/-- The smoothening of `f : G → E` along a `D'`-sequence `U`: the limit of `dPrimeAverage μ U f k x`
as `k → ∞`. -/
def smoothening {G E : Type*} [Group G] [MeasurableSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure G) (U : ℕ → Set G) (f : G → E) (x : G) : E :=
  limUnder atTop (fun k ↦ dPrimeAverage μ U f k x)

/-- Definitional unfolding of `MeasureTheory.DiagonalIndentation.smoothening`. -/
theorem smoothening_def {G E : Type*} [Group G] [MeasurableSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure G) (U : ℕ → Set G) (f : G → E) (x : G) :
    smoothening μ U f x = limUnder atTop (fun k ↦ dPrimeAverage μ U f k x) := by
  rfl

/-- If the `D'`-averages of `f` at `x` converge to `c`, then `smoothening μ U f x = c`. -/
theorem smoothening_eq_of_tendsto {G E : Type*} [Group G] [MeasurableSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure G} {U : ℕ → Set G} {f : G → E} {x : G} {c : E}
    (h : Tendsto (fun k ↦ dPrimeAverage μ U f k x) atTop (𝓝 c)) :
    smoothening μ U f x = c := by
  exact h.limUnder_eq

/-- Almost-everywhere equal functions have identical smoothenings everywhere. -/
theorem smoothening_congr_ae {G E : Type*} [Group G] [MeasurableSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure G} {U : ℕ → Set G} {f g : G → E} (hfg : f =ᵐ[μ] g) (x : G) :
    smoothening μ U f x = smoothening μ U g x := by
  simp only [smoothening_def]
  congr 1
  ext k
  exact dPrimeAverage_congr_ae hfg k x

/-- A point `x : G` is a `D'`-regular (Lebesgue) point of `f : G → E` if `f` is eventually
integrable on `x • U k` and there exists `c : E` such that
`⨍ y in x • U k, ‖f y - c‖ ∂μ → 0` as `k → ∞`. -/
def IsDPrimeRegularPoint {G E : Type*} [Group G] [MeasurableSpace G]
    [NormedAddCommGroup E]
    (μ : Measure G) (U : ℕ → Set G) (f : G → E) (x : G) : Prop :=
  (∀ᶠ k in atTop, IntegrableOn f (x • U k) μ) ∧
    ∃ c : E, Tendsto (fun k ↦ ⨍ y in x • U k, ‖f y - c‖ ∂μ) atTop (𝓝 0)

/-- Definitional unfolding of `MeasureTheory.DiagonalIndentation.IsDPrimeRegularPoint`. -/
theorem isDPrimeRegularPoint_def {G E : Type*} [Group G] [MeasurableSpace G]
    [NormedAddCommGroup E]
    (μ : Measure G) (U : ℕ → Set G) (f : G → E) (x : G) :
    IsDPrimeRegularPoint μ U f x ↔
      (∀ᶠ k in atTop, IntegrableOn f (x • U k) μ) ∧
        ∃ c : E, Tendsto (fun k ↦ ⨍ y in x • U k, ‖f y - c‖ ∂μ) atTop (𝓝 0) := by
  rfl

/-- Equivalence characterization of `IsDPrimeRegularPoint`. -/
theorem isDPrimeRegularPoint_iff {G E : Type*} [Group G] [MeasurableSpace G]
    [NormedAddCommGroup E]
    (μ : Measure G) (U : ℕ → Set G) (f : G → E) (x : G) :
    IsDPrimeRegularPoint μ U f x ↔
      (∀ᶠ k in atTop, IntegrableOn f (x • U k) μ) ∧
        ∃ c : E, Tendsto (fun k ↦ ⨍ y in x • U k, ‖f y - c‖ ∂μ) atTop (𝓝 0) := by
  rfl

/-- Almost-everywhere equal functions have the same `D'`-regular points. -/
theorem isDPrimeRegularPoint_congr_ae {G E : Type*} [Group G] [MeasurableSpace G]
    [NormedAddCommGroup E]
    {μ : Measure G} {U : ℕ → Set G} {f g : G → E} (hfg : f =ᵐ[μ] g) (x : G) :
    IsDPrimeRegularPoint μ U f x ↔ IsDPrimeRegularPoint μ U g x := by
  have hint_iff : ∀ k, IntegrableOn f (x • U k) μ ↔ IntegrableOn g (x • U k) μ := fun k ↦
    integrable_congr (ae_restrict_of_ae hfg)
  have havg_eq : ∀ (c : E) (k : ℕ),
      ⨍ y in x • U k, ‖f y - c‖ ∂μ = ⨍ y in x • U k, ‖g y - c‖ ∂μ := fun c k ↦
    average_congr ((ae_restrict_of_ae hfg).mono fun y hy ↦ by dsimp only; rw [hy])
  simp only [isDPrimeRegularPoint_def, hint_iff, havg_eq]

/-- Transfer of `IsDPrimeRegularPoint` across almost-everywhere equality. -/
theorem IsDPrimeRegularPoint.congr_ae {G E : Type*} [Group G] [MeasurableSpace G]
    [NormedAddCommGroup E]
    {μ : Measure G} {U : ℕ → Set G} {f g : G → E} {x : G}
    (hx : IsDPrimeRegularPoint μ U f x) (hfg : f =ᵐ[μ] g) :
    IsDPrimeRegularPoint μ U g x :=
  (isDPrimeRegularPoint_congr_ae hfg x).mp hx

section RegularPointAPI

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  {μ : Measure G} {U : ℕ → Set G}

/-- Helper: convergence of `⨍ y in x • U k, ‖f y - c‖ ∂μ` to `0` implies convergence of
`dPrimeAverage μ U f k x` to `c`. -/
private lemma tendsto_dPrimeAverage_of_tendsto_norm_sub
    [MeasurableMul G] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hU : IsOpenDPrimeSequence μ U) {f : G → E} {x : G} {c : E}
    (hint : ∀ᶠ k in atTop, IntegrableOn f (x • U k) μ)
    (hc : Tendsto (fun k ↦ ⨍ y in x • U k, ‖f y - c‖ ∂μ) atTop (𝓝 0)) :
    Tendsto (fun k ↦ dPrimeAverage μ U f k x) atTop (𝓝 c) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hc
  filter_upwards [hint] with k hk
  have hne0 : μ (x • U k) ≠ 0 := hU.smul_measure_ne_zero k x
  have hnetop : μ (x • U k) ≠ ∞ := hU.smul_measure_ne_top k x
  have hsub_avg := setAverage_fun_sub hk (integrableOn_const (C := c) hnetop)
  have hsub : dPrimeAverage μ U f k x - c = ⨍ y in x • U k, (f y - c) ∂μ := by
    rw [dPrimeAverage_def, hsub_avg]
    congr 1
    exact (setAverage_const hne0 hnetop c).symm
  rw [hsub, setAverage_eq, setAverage_eq, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr measureReal_nonneg), smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
    (inv_nonneg.mpr measureReal_nonneg)

/-- At a `D'`-regular point `x` of `f`, the `D'`-averages converge to `smoothening μ U f x`. -/
theorem IsDPrimeRegularPoint.tendsto_dPrimeAverage
    [MeasurableMul G] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hU : IsOpenDPrimeSequence μ U) {f : G → E} {x : G}
    (hx : IsDPrimeRegularPoint μ U f x) :
    Tendsto (fun k ↦ dPrimeAverage μ U f k x) atTop (𝓝 (smoothening μ U f x)) := by
  obtain ⟨hint, c, hc⟩ := hx
  have ht := tendsto_dPrimeAverage_of_tendsto_norm_sub hU hint hc
  rwa [smoothening_eq_of_tendsto ht]

/-- At a `D'`-regular point `x` of `f`, the mean oscillation around `smoothening μ U f x` tends to
`0`. -/
theorem IsDPrimeRegularPoint.tendsto_norm_sub_smoothening
    [MeasurableMul G] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hU : IsOpenDPrimeSequence μ U) {f : G → E} {x : G}
    (hx : IsDPrimeRegularPoint μ U f x) :
    Tendsto (fun k ↦ ⨍ y in x • U k, ‖f y - smoothening μ U f x‖ ∂μ) atTop (𝓝 0) := by
  obtain ⟨hint, c, hc⟩ := hx
  have ht := tendsto_dPrimeAverage_of_tendsto_norm_sub hU hint hc
  rwa [smoothening_eq_of_tendsto ht]

/-- `IsDPrimeRegularPoint` is a local property depending only on the germ of `f` at `x`. -/
private lemma isDPrimeRegularPoint_congr_eventuallyEq_nhds [ContinuousMul G]
    [OpensMeasurableSpace G] {E : Type*} [NormedAddCommGroup E]
    (hU : IsOpenDPrimeSequence μ U) {f g : G → E} {x : G} (hfg : f =ᶠ[𝓝 x] g) :
    IsDPrimeRegularPoint μ U f x ↔ IsDPrimeRegularPoint μ U g x := by
  have hsub : ∀ᶠ k in atTop, x • U k ⊆ {y : G | f y = g y} :=
    hU.eventually_smul_subset hfg
  have h1 : (∀ᶠ k in atTop, IntegrableOn f (x • U k) μ) ↔
      (∀ᶠ k in atTop, IntegrableOn g (x • U k) μ) := by
    constructor <;> intro h <;> filter_upwards [h, hsub] with k hk hsubk
    · exact hk.congr_fun (fun y hy ↦ hsubk hy) (hU.smul_measurableSet k x)
    · exact hk.congr_fun (fun y hy ↦ (hsubk hy).symm) (hU.smul_measurableSet k x)
  have h2 : ∀ c : E,
      Tendsto (fun k ↦ ⨍ y in x • U k, ‖f y - c‖ ∂μ) atTop (𝓝 0) ↔
      Tendsto (fun k ↦ ⨍ y in x • U k, ‖g y - c‖ ∂μ) atTop (𝓝 0) := fun c ↦ by
    refine tendsto_congr' ?_
    filter_upwards [hsub] with k hsubk
    exact setAverage_congr_fun (hU.smul_measurableSet k x)
      (Eventually.of_forall fun y hy ↦ by rw [hsubk hy])
  simp only [isDPrimeRegularPoint_def, h1, h2]

/-- Helper: if `f` is continuous at `x` and eventually integrable on `x • U k`, then the mean
oscillation `⨍ y in x • U k, ‖f y - f x‖ ∂μ` tends to `0`. -/
private lemma tendsto_norm_sub_of_continuousAt [ContinuousMul G] [OpensMeasurableSpace G]
    [MeasurableMul G] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ]
    {E : Type*} [NormedAddCommGroup E]
    (hU : IsOpenDPrimeSequence μ U) {f : G → E} {x : G}
    (hcont : ContinuousAt f x) (hint : ∀ᶠ k in atTop, IntegrableOn f (x • U k) μ) :
    Tendsto (fun k ↦ ⨍ y in x • U k, ‖f y - f x‖ ∂μ) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hnhds : {y : G | ‖f y - f x‖ < ε / 2} ∈ 𝓝 x := by
    have hball : Metric.ball (f x) (ε / 2) ∈ 𝓝 (f x) := Metric.ball_mem_nhds (f x) (half_pos hε)
    filter_upwards [hcont.preimage_mem_nhds hball] with y hy
    simpa only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] using hy
  have hev : ∀ᶠ k in atTop, x • U k ⊆ {y : G | ‖f y - f x‖ < ε / 2} ∧ IntegrableOn f (x • U k) μ :=
    (hU.eventually_smul_subset hnhds).and hint
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun k hk ↦ ?_⟩
  obtain ⟨hsub, hint_k⟩ := hN k hk
  have hne0 : μ (x • U k) ≠ 0 := hU.smul_measure_ne_zero k x
  have hnetop : μ (x • U k) ≠ ∞ := hU.smul_measure_ne_top k x
  have hnonneg : 0 ≤ ⨍ y in x • U k, ‖f y - f x‖ ∂μ := by
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
      (integral_nonneg fun _ ↦ norm_nonneg _)
  have hle : ⨍ y in x • U k, ‖f y - f x‖ ∂μ ≤ ε / 2 := by
    have h1 : IntegrableOn (fun y ↦ ‖f y - f x‖) (x • U k) μ :=
      (hint_k.sub (integrableOn_const hnetop)).norm
    have h2 : IntegrableOn (fun _ : G ↦ ε / 2) (x • U k) μ := integrableOn_const hnetop
    calc
      ⨍ y in x • U k, ‖f y - f x‖ ∂μ
        = (μ.real (x • U k))⁻¹ * ∫ y in x • U k, ‖f y - f x‖ ∂μ := by
          rw [setAverage_eq, smul_eq_mul]
      _ ≤ (μ.real (x • U k))⁻¹ * ∫ _ in x • U k, (ε / 2) ∂μ := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr ENNReal.toReal_nonneg)
          exact setIntegral_mono_on h1 h2 (hU.smul_measurableSet k x) fun y hy ↦ (hsub hy).le
      _ = ⨍ _ in x • U k, (ε / 2) ∂μ := by rw [setAverage_eq, smul_eq_mul]
      _ = ε / 2 := setAverage_const hne0 hnetop (ε / 2)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  exact hle.trans_lt (half_lt_self hε)

/-- Any point of continuity of `f` where `f` is eventually integrable on `x • U k` is a
`D'`-regular point. -/
theorem IsDPrimeRegularPoint.of_continuousAt [ContinuousMul G] [OpensMeasurableSpace G]
    [MeasurableMul G] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ]
    {E : Type*} [NormedAddCommGroup E]
    (hU : IsOpenDPrimeSequence μ U) {f : G → E} {x : G}
    (hcont : ContinuousAt f x) (hint : ∀ᶠ k in atTop, IntegrableOn f (x • U k) μ) :
    IsDPrimeRegularPoint μ U f x := by
  exact ⟨hint, f x, tendsto_norm_sub_of_continuousAt hU hcont hint⟩

/-- At a point of continuity of `f` where `f` is eventually integrable on `x • U k`, the
smoothening equals `f x`. -/
theorem IsOpenDPrimeSequence.smoothening_eq_of_continuousAt [ContinuousMul G]
    [OpensMeasurableSpace G] [MeasurableMul G] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts μ] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (hU : IsOpenDPrimeSequence μ U) {f : G → E} {x : G}
    (hcont : ContinuousAt f x) (hint : ∀ᶠ k in atTop, IntegrableOn f (x • U k) μ) :
    smoothening μ U f x = f x :=
  smoothening_eq_of_tendsto
    (tendsto_dPrimeAverage_of_tendsto_norm_sub hU hint
      (tendsto_norm_sub_of_continuousAt hU hcont hint))

/-- Every point of continuity of a locally integrable function is a `D'`-regular point. -/
theorem IsDPrimeRegularPoint.of_continuousAt_of_locallyIntegrable [IsTopologicalGroup G]
    [OpensMeasurableSpace G] [MeasurableMul G] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts μ] {E : Type*} [NormedAddCommGroup E]
    (hU : IsOpenDPrimeSequence μ U) {f : G → E} (hf : LocallyIntegrable f μ) {x : G}
    (hcont : ContinuousAt f x) :
    IsDPrimeRegularPoint μ U f x :=
  IsDPrimeRegularPoint.of_continuousAt hU hcont
    (Eventually.of_forall fun k ↦
      (hf.integrableOn_isCompact (hU.smul_isCompact_closure k x)).mono_set subset_closure)

/-- At any point of continuity of a locally integrable function `f`, `smoothening μ U f x = f x`. -/
theorem IsOpenDPrimeSequence.smoothening_eq_of_continuousAt_of_locallyIntegrable
    [IsTopologicalGroup G] [OpensMeasurableSpace G] [MeasurableMul G] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (hU : IsOpenDPrimeSequence μ U) {f : G → E}
    (hf : LocallyIntegrable f μ) {x : G} (hcont : ContinuousAt f x) :
    smoothening μ U f x = f x :=
  hU.smoothening_eq_of_continuousAt hcont
    (Eventually.of_forall fun k ↦
      (hf.integrableOn_isCompact (hU.smul_isCompact_closure k x)).mono_set subset_closure)

/-- Constant functions are `D'`-regular everywhere. -/
@[simp]
theorem IsOpenDPrimeSequence.isDPrimeRegularPoint_const [ContinuousMul G] [OpensMeasurableSpace G]
    [MeasurableMul G] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ]
    {E : Type*} [NormedAddCommGroup E] (hU : IsOpenDPrimeSequence μ U) (c : E) (x : G) :
    IsDPrimeRegularPoint μ U (fun _ ↦ c) x :=
  IsDPrimeRegularPoint.of_continuousAt hU continuousAt_const
    (Eventually.of_forall fun k ↦ integrableOn_const (hU.smul_measure_ne_top k x))

/-- The smoothening of a constant function equals the constant. -/
@[simp]
theorem IsOpenDPrimeSequence.smoothening_const [ContinuousMul G] [OpensMeasurableSpace G]
    [MeasurableMul G] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hU : IsOpenDPrimeSequence μ U) (c : E) (x : G) :
    smoothening μ U (fun _ ↦ c) x = c :=
  hU.smoothening_eq_of_continuousAt continuousAt_const
    (Eventually.of_forall fun k ↦ integrableOn_const (hU.smul_measure_ne_top k x))

end RegularPointAPI

/-! ### 4. Continuity of `dPrimeAverage` and measurability of `smoothening` -/

section ContinuityAndMeasurability

/-- Every Haar measure on a second-countable locally compact Hausdorff topological group is
regular. -/
private lemma haar_regular {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] : μ.Regular := by
  obtain ⟨K, hK_cpt, hK_nhds⟩ := exists_compact_mem_nhds (1 : G)
  exact Measure.regular_of_isMulLeftInvariant hK_cpt
    ⟨1, mem_interior_iff_mem_nhds.mpr hK_nhds⟩ hK_cpt.measure_lt_top.ne

/-- Continuity of `x ↦ ∫ z in U k, g (x * z) ∂μ` for an integrable function `g : G → E`. -/
private lemma continuous_setIntegral_mul_of_integrable {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    {U : ℕ → Set G} (hU : IsOpenDPrimeSequence μ U) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : G → E} (hg : Integrable g μ) (k : ℕ) :
    Continuous (fun x : G ↦ ∫ z in U k, g (x * z) ∂μ) := by
  have : μ.Regular := haar_regular μ
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [Metric.continuousAt_iff']
  intro ε hε
  have hε3_pos : 0 < ε / 3 := by linarith
  have hδ : ENNReal.ofReal (ε / 3) ≠ 0 := (ENNReal.ofReal_pos.mpr hε3_pos).ne'
  obtain ⟨h, hh_supp, hgh, hh_cont, hh_lp⟩ :=
    (memLp_one_iff_integrable.mpr hg).exists_hasCompactSupport_eLpNorm_sub_le_of_locallyCompactSpace
      ENNReal.one_ne_top hδ
  have hh_int : Integrable h μ := memLp_one_iff_integrable.mp hh_lp
  have hdiff_bound : ∀ x : G,
      ‖(∫ z in U k, g (x * z) ∂μ) - (∫ z in U k, h (x * z) ∂μ)‖ ≤ ε / 3 := fun x ↦ by
    have hgx : IntegrableOn (fun z ↦ g (x * z)) (U k) μ := (hg.comp_mul_left x).integrableOn
    have hhx : IntegrableOn (fun z ↦ h (x * z)) (U k) μ := (hh_int.comp_mul_left x).integrableOn
    calc
      ‖(∫ z in U k, g (x * z) ∂μ) - (∫ z in U k, h (x * z) ∂μ)‖
        = ‖∫ z in U k, (g (x * z) - h (x * z)) ∂μ‖ := by rw [integral_sub hgx hhx]
      _ ≤ ∫ z in U k, ‖g (x * z) - h (x * z)‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ z, ‖g (x * z) - h (x * z)‖ ∂μ :=
          setIntegral_le_integral ((hg.sub hh_int).comp_mul_left x).norm
            (Eventually.of_forall fun _ ↦ norm_nonneg _)
      _ = ∫ y, ‖g y - h y‖ ∂μ := integral_mul_left_eq_self (fun y ↦ ‖g y - h y‖) x
      _ = (∫⁻ y, ‖(g - h) y‖ₑ ∂μ).toReal := by
          rw [← ofReal_integral_norm_eq_lintegral_eNorm (hg.sub hh_int),
            ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
          rfl
      _ = (eLpNorm (g - h) 1 μ).toReal := by
          rw [eLpNorm_one_eq_lintegral_eNorm (hg.sub hh_int).aestronglyMeasurable]
      _ ≤ (ENNReal.ofReal (ε / 3)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hgh
      _ = ε / 3 := ENNReal.toReal_ofReal hε3_pos.le
  obtain ⟨M, hM⟩ := hh_cont.bounded_above_of_compact_support hh_supp
  have hh_cont_int : Continuous (fun x : G ↦ ∫ z in U k, h (x * z) ∂μ) :=
    continuous_of_dominated
      (fun x ↦ (hh_cont.comp (continuous_const_mul x)).aestronglyMeasurable)
      (fun x ↦ Eventually.of_forall fun z ↦ hM (x * z))
      (integrableOn_const (hU.measure_ne_top k))
      (Eventually.of_forall fun z ↦ hh_cont.comp (continuous_mul_const z))
  have hnear : ∀ᶠ x in 𝓝 x₀,
      dist (∫ z in U k, h (x * z) ∂μ) (∫ z in U k, h (x₀ * z) ∂μ) < ε / 3 :=
    Metric.continuousAt_iff'.mp hh_cont_int.continuousAt (ε / 3) hε3_pos
  filter_upwards [hnear] with x hx
  rw [dist_eq_norm] at hx ⊢
  calc
    ‖(∫ z in U k, g (x * z) ∂μ) - (∫ z in U k, g (x₀ * z) ∂μ)‖
      = ‖((∫ z in U k, g (x * z) ∂μ) - (∫ z in U k, h (x * z) ∂μ)) +
          ((∫ z in U k, h (x * z) ∂μ) - (∫ z in U k, h (x₀ * z) ∂μ)) +
          ((∫ z in U k, h (x₀ * z) ∂μ) - (∫ z in U k, g (x₀ * z) ∂μ))‖ := by
        congr 1
        abel
    _ ≤ ‖(∫ z in U k, g (x * z) ∂μ) - (∫ z in U k, h (x * z) ∂μ)‖ +
        ‖(∫ z in U k, h (x * z) ∂μ) - (∫ z in U k, h (x₀ * z) ∂μ)‖ +
        ‖(∫ z in U k, h (x₀ * z) ∂μ) - (∫ z in U k, g (x₀ * z) ∂μ)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ = ‖(∫ z in U k, g (x * z) ∂μ) - (∫ z in U k, h (x * z) ∂μ)‖ +
        ‖(∫ z in U k, h (x * z) ∂μ) - (∫ z in U k, h (x₀ * z) ∂μ)‖ +
        ‖(∫ z in U k, g (x₀ * z) ∂μ) - (∫ z in U k, h (x₀ * z) ∂μ)‖ := by
        rw [norm_sub_rev (∫ z in U k, h (x₀ * z) ∂μ)]
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith [hdiff_bound x, hdiff_bound x₀, hx]
    _ = ε := by ring

/-- For a locally integrable function `f : G → E` on a second-countable locally compact Hausdorff
topological group with Haar measure `μ`, every `D'`-average `dPrimeAverage μ U f k` is
continuous. -/
theorem IsOpenDPrimeSequence.continuous_dPrimeAverage {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    {U : ℕ → Set G} (hU : IsOpenDPrimeSequence μ U)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : G → E} (hf : LocallyIntegrable f μ) (k : ℕ) :
    Continuous (dPrimeAverage μ U f k) := by
  have heq : dPrimeAverage μ U f k = fun x ↦ (μ.real (U k))⁻¹ • ∫ z in U k, f (x * z) ∂μ :=
    funext fun x ↦ dPrimeAverage_eq_integral_mul hU f k x
  rw [heq]
  refine Continuous.const_smul ?_ _
  rw [continuous_iff_continuousAt]
  intro x₀
  obtain ⟨K₀, hK₀_cpt, hK₀_nhds⟩ := exists_compact_mem_nhds x₀
  let K : Set G := K₀ * closure (U k)
  have hK_cpt : IsCompact K := hK₀_cpt.mul (hU.isCompact_closure k)
  let g : G → E := K.indicator f
  have hg : Integrable g μ :=
    (integrable_indicator_iff hK_cpt.measurableSet).mpr (hf.integrableOn_isCompact hK_cpt)
  have hg_cont : ContinuousAt (fun x : G ↦ ∫ z in U k, g (x * z) ∂μ) x₀ :=
    (continuous_setIntegral_mul_of_integrable hU hg k).continuousAt
  refine hg_cont.congr ?_
  filter_upwards [hK₀_nhds] with x hx
  refine setIntegral_congr_fun (hU.measurableSet k) fun z hz ↦ ?_
  exact Set.indicator_of_mem (show x * z ∈ K from ⟨x, hx, z, subset_closure hz, rfl⟩) f

/-- Pulling back `smoothening μ U f` along a measurable map `φ : Y → G` yields an almost-everywhere
strongly measurable function whenever `φ y` is `D'`-regular for `ν`-a.e. `y`. -/
theorem IsOpenDPrimeSequence.aestronglyMeasurable_smoothening_comp {G Y : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [MeasurableSpace Y]
    {μ : Measure G} [IsHaarMeasure μ] {ν : Measure Y}
    {U : ℕ → Set G} (hU : IsOpenDPrimeSequence μ U)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : G → E} (hf : LocallyIntegrable f μ) {φ : Y → G} (hφ : Measurable φ)
    (hreg : ∀ᵐ y ∂ν, IsDPrimeRegularPoint μ U f (φ y)) :
    AEStronglyMeasurable (fun y ↦ smoothening μ U f (φ y)) ν := by
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun k y ↦ dPrimeAverage μ U f k (φ y)) ?_ ?_
  · intro k
    exact ((hU.continuous_dPrimeAverage hf k).stronglyMeasurable.comp_measurable
      hφ).aestronglyMeasurable
  · filter_upwards [hreg] with y hy
    exact hy.tendsto_dPrimeAverage hU

end ContinuityAndMeasurability

/-! ### 5. Continuous-multiplier stability of regular points -/

section ContinuousMultiplier

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [OpensMeasurableSpace G]
  {μ : Measure G} [MeasurableMul G] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
  [IsFiniteMeasureOnCompacts μ] {U : ℕ → Set G}

/-- Helper: integrability and mean oscillation stability of `y ↦ φ y • f y` at `x` when `φ` is
a.e. strongly measurable and continuous at `x`. -/
private lemma smul_regular_aux {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (hU : IsOpenDPrimeSequence μ U) {φ : G → 𝕜} {f : G → E} {x : G} {c : E}
    (hφ_meas : AEStronglyMeasurable φ μ) (hφ : ContinuousAt φ x)
    (hint : ∀ᶠ k in atTop, IntegrableOn f (x • U k) μ)
    (hc : Tendsto (fun k ↦ ⨍ y in x • U k, ‖f y - c‖ ∂μ) atTop (𝓝 0)) :
    (∀ᶠ k in atTop, IntegrableOn (fun y ↦ φ y • f y) (x • U k) μ) ∧
      Tendsto (fun k ↦ ⨍ y in x • U k, ‖φ y • f y - φ x • c‖ ∂μ) atTop (𝓝 0) := by
  have hbd_nhds : {y : G | ‖φ y‖ ≤ ‖φ x‖ + 1} ∈ 𝓝 x := by
    have hball : Metric.ball (φ x) 1 ∈ 𝓝 (φ x) := Metric.ball_mem_nhds (φ x) one_pos
    filter_upwards [hφ.preimage_mem_nhds hball] with y hy
    simp only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at hy
    calc
      ‖φ y‖ = ‖φ x + (φ y - φ x)‖ := by rw [add_sub_cancel]
      _ ≤ ‖φ x‖ + ‖φ y - φ x‖ := norm_add_le _ _
      _ ≤ ‖φ x‖ + 1 := add_le_add_right hy.le _
  have hbd_ev : ∀ᶠ k in atTop, x • U k ⊆ {y : G | ‖φ y‖ ≤ ‖φ x‖ + 1} :=
    hU.eventually_smul_subset hbd_nhds
  have hint_smul : ∀ᶠ k in atTop, IntegrableOn (fun y ↦ φ y • f y) (x • U k) μ := by
    filter_upwards [hint, hbd_ev] with k hk hsub
    refine ((hk.norm.const_mul (‖φ x‖ + 1)).mono'
      (hφ_meas.restrict.smul hk.aestronglyMeasurable) ?_)
    filter_upwards [ae_restrict_mem (hU.smul_measurableSet k x)] with y hy
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hsub hy) (norm_nonneg _)
  refine ⟨hint_smul, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hM_pos : 0 < ‖φ x‖ + 1 := by positivity
  have hε2_pos : 0 < ε / 2 := half_pos hε
  have hdiff_nhds : {y : G | ‖φ y - φ x‖ * ‖c‖ ≤ ε / 4} ∈ 𝓝 x := by
    by_cases hc0 : ‖c‖ = 0
    · refine Eventually.of_forall fun y ↦ ?_
      simp [hc0, (by linarith : (0 : ℝ) ≤ ε / 4)]
    · have hc_pos : 0 < ‖c‖ := lt_of_le_of_ne (norm_nonneg c) (Ne.symm hc0)
      have hball : Metric.ball (φ x) (ε / (4 * ‖c‖)) ∈ 𝓝 (φ x) :=
        Metric.ball_mem_nhds (φ x) (div_pos hε (by positivity))
      filter_upwards [hφ.preimage_mem_nhds hball] with y hy
      simp only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at hy
      have hmul := mul_le_mul_of_nonneg_right hy.le hc_pos.le
      have hsimp : ε / (4 * ‖c‖) * ‖c‖ = ε / 4 := by
        field_simp [hc0]
      linarith
  have hdiff_ev : ∀ᶠ k in atTop, x • U k ⊆ {y : G | ‖φ y - φ x‖ * ‖c‖ ≤ ε / 4} :=
    hU.eventually_smul_subset hdiff_nhds
  have hc_ev : ∀ᶠ k in atTop, ⨍ y in x • U k, ‖f y - c‖ ∂μ < ε / (2 * (‖φ x‖ + 1)) := by
    have ht := Metric.tendsto_atTop.mp hc (ε / (2 * (‖φ x‖ + 1))) (div_pos hε (by positivity))
    obtain ⟨N, hN⟩ := ht
    refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
    have hnonneg : 0 ≤ ⨍ y in x • U k, ‖f y - c‖ ∂μ := by
      rw [setAverage_eq, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
        (integral_nonneg fun _ ↦ norm_nonneg _)
    have hd := hN k hk
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hd
  have hall := (((hint.and hint_smul).and (hbd_ev.and hdiff_ev)).and hc_ev)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hall
  refine ⟨N, fun k hk ↦ ?_⟩
  obtain ⟨⟨⟨hk_int, hk_smul⟩, ⟨hsub_bd, hsub_diff⟩⟩, hk_avg⟩ := hN k hk
  have hne0 : μ (x • U k) ≠ 0 := hU.smul_measure_ne_zero k x
  have hnetop : μ (x • U k) ≠ ∞ := hU.smul_measure_ne_top k x
  have hnonneg : 0 ≤ ⨍ y in x • U k, ‖φ y • f y - φ x • c‖ ∂μ := by
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
      (integral_nonneg fun _ ↦ norm_nonneg _)
  have h_int_lhs : IntegrableOn (fun y ↦ ‖φ y • f y - φ x • c‖) (x • U k) μ :=
    (hk_smul.sub (integrableOn_const hnetop)).norm
  have h_int_fc : IntegrableOn (fun y ↦ ‖f y - c‖) (x • U k) μ :=
    (hk_int.sub (integrableOn_const hnetop)).norm
  have h_int_rhs : IntegrableOn (fun y ↦ (‖φ x‖ + 1) * ‖f y - c‖ + ε / 4) (x • U k) μ :=
    (h_int_fc.const_mul (‖φ x‖ + 1)).add (integrableOn_const hnetop)
  have hpoint : ∀ y ∈ x • U k, ‖φ y • f y - φ x • c‖ ≤ (‖φ x‖ + 1) * ‖f y - c‖ + ε / 4 := by
    intro y hy
    calc
      ‖φ y • f y - φ x • c‖
        = ‖φ y • (f y - c) + (φ y - φ x) • c‖ := by
          congr 1
          rw [smul_sub, sub_smul, sub_add_sub_cancel]
      _ ≤ ‖φ y • (f y - c)‖ + ‖(φ y - φ x) • c‖ := norm_add_le _ _
      _ = ‖φ y‖ * ‖f y - c‖ + ‖φ y - φ x‖ * ‖c‖ := by rw [norm_smul, norm_smul]
      _ ≤ (‖φ x‖ + 1) * ‖f y - c‖ + ε / 4 :=
          add_le_add (mul_le_mul_of_nonneg_right (hsub_bd hy) (norm_nonneg _)) (hsub_diff hy)
  have hle : ⨍ y in x • U k, ‖φ y • f y - φ x • c‖ ∂μ ≤
      (‖φ x‖ + 1) * (⨍ y in x • U k, ‖f y - c‖ ∂μ) + ε / 4 := by
    calc
      ⨍ y in x • U k, ‖φ y • f y - φ x • c‖ ∂μ
        = (μ.real (x • U k))⁻¹ * ∫ y in x • U k, ‖φ y • f y - φ x • c‖ ∂μ := by
          rw [setAverage_eq, smul_eq_mul]
      _ ≤ (μ.real (x • U k))⁻¹ * ∫ y in x • U k, ((‖φ x‖ + 1) * ‖f y - c‖ + ε / 4) ∂μ := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr ENNReal.toReal_nonneg)
          exact setIntegral_mono_on h_int_lhs h_int_rhs (hU.smul_measurableSet k x) hpoint
      _ = ⨍ y in x • U k, ((‖φ x‖ + 1) * ‖f y - c‖ + ε / 4) ∂μ := by
          rw [setAverage_eq, smul_eq_mul]
      _ = (⨍ y in x • U k, (‖φ x‖ + 1) * ‖f y - c‖ ∂μ) + (⨍ _ in x • U k, (ε / 4) ∂μ) :=
          setAverage_fun_add (h_int_fc.const_mul _) (integrableOn_const hnetop)
      _ = (‖φ x‖ + 1) * (⨍ y in x • U k, ‖f y - c‖ ∂μ) + ε / 4 := by
          rw [average_const_mul, setAverage_const hne0 hnetop]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  have hmul_lt : (‖φ x‖ + 1) * (⨍ y in x • U k, ‖f y - c‖ ∂μ) < ε / 2 := by
    have hlt := mul_lt_mul_of_pos_left hk_avg hM_pos
    have hsimp : (‖φ x‖ + 1) * (ε / (2 * (‖φ x‖ + 1))) = ε / 2 := by
      field_simp [hM_pos.ne']
    linarith
  linarith

/-- Multiplying a function by a measurable scalar multiplier `φ : G → 𝕜` continuous at `x`
preserves `D'`-regularity at `x`. -/
theorem IsOpenDPrimeSequence.isDPrimeRegularPoint_smul_of_continuousAt {𝕜 E : Type*} [NormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hU : IsOpenDPrimeSequence μ U) {φ : G → 𝕜} {f : G → E} {x : G}
    (hφ_meas : AEStronglyMeasurable φ μ) (hφ : ContinuousAt φ x)
    (hx : IsDPrimeRegularPoint μ U f x) :
    IsDPrimeRegularPoint μ U (fun y ↦ φ y • f y) x := by
  obtain ⟨hint, c, hc⟩ := hx
  obtain ⟨hint', hc'⟩ := smul_regular_aux hU hφ_meas hφ hint hc
  exact ⟨hint', φ x • c, hc'⟩

/-- Multiplying a function by a measurable scalar multiplier `φ : G → 𝕜` continuous at a
`D'`-regular point `x` multiplies the smoothening by `φ x`. -/
theorem IsOpenDPrimeSequence.smoothening_smul_of_continuousAt {𝕜 E : Type*} [NormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (hU : IsOpenDPrimeSequence μ U) {φ : G → 𝕜} {f : G → E} {x : G}
    (hφ_meas : AEStronglyMeasurable φ μ) (hφ : ContinuousAt φ x)
    (hx : IsDPrimeRegularPoint μ U f x) :
    smoothening μ U (fun y ↦ φ y • f y) x = φ x • smoothening μ U f x := by
  obtain ⟨hint', hc'⟩ := smul_regular_aux hU hφ_meas hφ hx.1 (hx.tendsto_norm_sub_smoothening hU)
  exact smoothening_eq_of_tendsto (tendsto_dPrimeAverage_of_tendsto_norm_sub hU hint' hc')

/-- Multiplying by a measurable scalar multiplier `φ : G → 𝕜` that is continuous and nonzero at `x`
preserves and reflects `D'`-regularity at `x`. -/
theorem IsOpenDPrimeSequence.isDPrimeRegularPoint_smul_iff_of_continuousAt_ne_zero {𝕜 E : Type*}
    [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (hU : IsOpenDPrimeSequence μ U) {φ : G → 𝕜} {f : G → E} {x : G}
    (hφ_meas : AEStronglyMeasurable φ μ) (hφ : ContinuousAt φ x) (hφx : φ x ≠ 0) :
    IsDPrimeRegularPoint μ U (fun y ↦ φ y • f y) x ↔ IsDPrimeRegularPoint μ U f x := by
  refine ⟨fun hprod ↦ ?_, hU.isDPrimeRegularPoint_smul_of_continuousAt hφ_meas hφ⟩
  have hinv := hU.isDPrimeRegularPoint_smul_of_continuousAt hφ_meas.inv₀ (hφ.inv₀ hφx) hprod
  have hnz : ∀ᶠ y in 𝓝 x, φ y ≠ 0 := hφ.eventually_ne hφx
  have hgerms : (fun y ↦ (φ y)⁻¹ • (φ y • f y)) =ᶠ[𝓝 x] f := by
    filter_upwards [hnz] with y hy
    rw [inv_smul_smul₀ hy]
  exact (isDPrimeRegularPoint_congr_eventuallyEq_nhds hU hgerms).mp hinv

/-- Multiplying a complex-valued function by a measurable complex multiplier `φ : G → ℂ` continuous
at `x` preserves `D'`-regularity at `x`. -/
theorem IsOpenDPrimeSequence.isDPrimeRegularPoint_mul_of_continuousAt
    (hU : IsOpenDPrimeSequence μ U) {φ f : G → ℂ} {x : G}
    (hφ_meas : AEStronglyMeasurable φ μ) (hφ : ContinuousAt φ x)
    (hx : IsDPrimeRegularPoint μ U f x) :
    IsDPrimeRegularPoint μ U (fun y ↦ φ y * f y) x :=
  hU.isDPrimeRegularPoint_smul_of_continuousAt hφ_meas hφ hx

/-- Multiplying a complex-valued function by a measurable complex multiplier `φ : G → ℂ` continuous
at a `D'`-regular point `x` multiplies the smoothening by `φ x`. -/
theorem IsOpenDPrimeSequence.smoothening_mul_of_continuousAt
    (hU : IsOpenDPrimeSequence μ U) {φ f : G → ℂ} {x : G}
    (hφ_meas : AEStronglyMeasurable φ μ) (hφ : ContinuousAt φ x)
    (hx : IsDPrimeRegularPoint μ U f x) :
    smoothening μ U (fun y ↦ φ y * f y) x = φ x * smoothening μ U f x :=
  hU.smoothening_smul_of_continuousAt hφ_meas hφ hx

/-- Multiplying a complex-valued function by a measurable complex multiplier `φ : G → ℂ` that is
continuous and nonzero at `x` preserves and reflects `D'`-regularity at `x`. -/
theorem IsOpenDPrimeSequence.isDPrimeRegularPoint_mul_iff_of_continuousAt_ne_zero
    (hU : IsOpenDPrimeSequence μ U) {φ f : G → ℂ} {x : G}
    (hφ_meas : AEStronglyMeasurable φ μ) (hφ : ContinuousAt φ x) (hφx : φ x ≠ 0) :
    IsDPrimeRegularPoint μ U (fun y ↦ φ y * f y) x ↔ IsDPrimeRegularPoint μ U f x :=
  hU.isDPrimeRegularPoint_smul_iff_of_continuousAt_ne_zero hφ_meas hφ hφx

end ContinuousMultiplier

/-! ### 6. Edwards–Hewitt Vitali weak-`(1, 1)` inequality and Lebesgue differentiation -/

section VitaliAndLebesgue

/-- Zorn's lemma step: inside any set `A : Set G`, there exists a maximal subset `S ⊆ A` whose
translates `x • V` are pairwise disjoint. -/
private lemma exists_maximal_pairwiseDisjoint_smul {G : Type*} [Group G]
    (A V : Set G) :
    ∃ S : Set G, S ⊆ A ∧ S.PairwiseDisjoint (fun x ↦ x • V) ∧
      ∀ x ∈ A, x ∉ S → ∃ y ∈ S, ¬ Disjoint (x • V) (y • V) := by
  let P : Set (Set G) := {T : Set G | T ⊆ A ∧ T.PairwiseDisjoint (fun x ↦ x • V)}
  have hzorn : ∀ c ⊆ P, IsChain (· ⊆ ·) c → ∃ ub ∈ P, ∀ s ∈ c, s ⊆ ub := fun c hcP hchain ↦ by
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    · exact Set.sUnion_subset fun s hs ↦ (hcP hs).1
    · intro x hx y hy hxy
      obtain ⟨s₁, hs₁, hxs₁⟩ := Set.mem_sUnion.mp hx
      obtain ⟨s₂, hs₂, hys₂⟩ := Set.mem_sUnion.mp hy
      rcases hchain.total hs₁ hs₂ with h12 | h21
      · exact (hcP hs₂).2 (h12 hxs₁) hys₂ hxy
      · exact (hcP hs₁).2 hxs₁ (h21 hys₂) hxy
  obtain ⟨S, hS_max⟩ := zorn_subset P hzorn
  refine ⟨S, hS_max.prop.1, hS_max.prop.2, fun x hxA hxS ↦ ?_⟩
  by_contra hdisj
  push Not at hdisj
  have hins : insert x S ∈ P := by
    refine ⟨Set.insert_subset hxA hS_max.prop.1, ?_⟩
    intro a ha b hb hab
    rcases Set.mem_insert_iff.mp ha with rfl | haS <;>
      rcases Set.mem_insert_iff.mp hb with rfl | hbS
    · exact (hab rfl).elim
    · exact hdisj b hbS
    · exact (hdisj a haS).symm
    · exact hS_max.prop.2 haS hbS hab
  have heq : insert x S = S := (hS_max.eq_of_le hins (Set.subset_insert x S)).symm
  exact hxS (heq ▸ Set.mem_insert x S)

/-- Inductive Vitali selection across all scales `k : ℕ`. -/
private lemma exists_vitali_selection {G : Type*} [Group G] (U : ℕ → Set G)
    (h1 : ∀ k, (1 : G) ∈ U k) (E : ℕ → Set G) :
    ∃ S : ℕ → Set G,
      (∀ k, S k ⊆ E k) ∧
      (∀ k, (S k).PairwiseDisjoint (fun x ↦ x • U k)) ∧
      (∀ j k, j < k → ∀ x ∈ S k, ∀ y ∈ S j, Disjoint (x • U k) (y • U j)) ∧
      (∀ k, ∀ x ∈ E k, ∃ j ≤ k, ∃ y ∈ S j, ¬ Disjoint (x • U k) (y • U j)) := by
  let step : ∀ k : ℕ, (∀ j, j < k → Set G) → Set G := fun k prev ↦
    let A : Set G :=
      {x : G | x ∈ E k ∧ ∀ j (hj : j < k), ∀ y ∈ prev j hj, Disjoint (x • U k) (y • U j)}
    (exists_maximal_pairwiseDisjoint_smul A (U k)).choose
  let S : ℕ → Set G := WellFounded.fix Nat.lt_wfRel.wf step
  have hS_spec : ∀ k : ℕ,
      let A : Set G :=
        {x : G | x ∈ E k ∧ ∀ j < k, ∀ y ∈ S j, Disjoint (x • U k) (y • U j)}
      S k ⊆ A ∧ (S k).PairwiseDisjoint (fun x ↦ x • U k) ∧
        ∀ x ∈ A, x ∉ S k → ∃ y ∈ S k, ¬ Disjoint (x • U k) (y • U k) := fun k ↦ by
    have hfix : S k = step k (fun j _ ↦ S j) := WellFounded.fix_eq Nat.lt_wfRel.wf step k
    rw [hfix]
    exact (exists_maximal_pairwiseDisjoint_smul _ (U k)).choose_spec
  refine ⟨S, fun k x hx ↦ ((hS_spec k).1 hx).1, fun k ↦ (hS_spec k).2.1,
    fun j k hjk x hx y hy ↦ ((hS_spec k).1 hx).2 j hjk y hy, fun k x hxE ↦ ?_⟩
  by_cases hprev : ∀ j < k, ∀ y ∈ S j, Disjoint (x • U k) (y • U j)
  · by_cases hxS : x ∈ S k
    · refine ⟨k, le_rfl, x, hxS, ?_⟩
      exact Set.not_disjoint_iff.mpr ⟨x, ⟨1, h1 k, mul_one x⟩, ⟨1, h1 k, mul_one x⟩⟩
    · obtain ⟨y, hyS, hnd⟩ := (hS_spec k).2.2 x ⟨hxE, hprev⟩ hxS
      exact ⟨k, le_rfl, y, hyS, hnd⟩
  · push Not at hprev
    obtain ⟨j, hjk, y, hyS, hnd⟩ := hprev
    exact ⟨j, hjk.le, y, hyS, hnd⟩

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [IsHaarMeasure μ] {U : ℕ → Set G}

/-- **Edwards–Hewitt Vitali weak-`(1, 1)` maximal inequality**: for a `D'`-sequence `U` with
doubling constant `C`, an integrable function `f : G → E`, and `t > 0`,
`μ {x | ∃ k, t < ⨍ y in x • U k, ‖f y‖ ∂μ} ≤ (C / ENNReal.ofReal t) * ∫⁻ y, ‖f y‖ₑ ∂μ`. -/
theorem IsOpenDPrimeSequence.weak_type_one_one {E : Type*} [NormedAddCommGroup E]
    (hU : IsOpenDPrimeSequence μ U) {C : ℝ≥0} (hC : ∀ k, μ (U k * (U k)⁻¹) ≤ C * μ (U k))
    {f : G → E} (hf : Integrable f μ) {t : ℝ} (ht : 0 < t) :
    μ {x : G | ∃ k, t < ⨍ y in x • U k, ‖f y‖ ∂μ} ≤
      (C : ℝ≥0∞) / ENNReal.ofReal t * ∫⁻ y, ‖f y‖ₑ ∂μ := by
  let E_set : ℕ → Set G := fun k ↦ {x : G | t < ⨍ y in x • U k, ‖f y‖ ∂μ}
  obtain ⟨S, hSE, hSdisj, hScross, hScov⟩ := exists_vitali_selection U hU.one_mem E_set
  let ι := Σ j : ℕ, S j
  let B : ι → Set G := fun p ↦ (p.2 : G) • U p.1
  have hB_open : ∀ p : ι, IsOpen (B p) := fun p ↦ hU.smul_isOpen p.1 p.2
  have hB_ne : ∀ p : ι, (B p).Nonempty := fun p ↦ ⟨p.2, 1, hU.one_mem p.1, mul_one _⟩
  have hB_disj : Pairwise (Disjoint on B) := by
    intro p q hpq
    rcases lt_trichotomy p.1 q.1 with hlt | heq | hgt
    · exact (hScross p.1 q.1 hlt q.2 q.2.2 p.2 p.2.2).symm
    · rcases p with ⟨j₁, ⟨y₁, hy₁⟩⟩
      rcases q with ⟨j₂, ⟨y₂, hy₂⟩⟩
      dsimp only at heq
      subst heq
      have hne : y₁ ≠ y₂ := fun hy ↦ by
        subst hy
        exact hpq rfl
      exact hSdisj j₁ hy₁ hy₂ hne
    · exact hScross q.1 p.1 hgt p.2 p.2.2 q.2 q.2.2
  have : Countable ι := hB_disj.countable_of_isOpen_disjoint hB_open hB_ne
  have hcover : {x : G | ∃ k, t < ⨍ y in x • U k, ‖f y‖ ∂μ} ⊆
      ⋃ p : ι, (p.2 : G) • (U p.1 * (U p.1)⁻¹) := by
    rintro x ⟨k, hkx⟩
    obtain ⟨j, hjk, y, hyS, hnd⟩ := hScov k x hkx
    obtain ⟨z, ⟨u, hu, hzu⟩, ⟨v, hv, hzv⟩⟩ := Set.not_disjoint_iff.mp hnd
    have hu' : u ∈ U j := hU.antitone hjk hu
    have hx_eq : x = y * (v * u⁻¹) := by
      have hxu : x * u = y * v := hzu.trans hzv.symm
      calc
        x = (x * u) * u⁻¹ := (mul_inv_cancel_right x u).symm
        _ = (y * v) * u⁻¹ := by rw [hxu]
        _ = y * (v * u⁻¹) := mul_assoc y v u⁻¹
    exact Set.mem_iUnion.mpr ⟨⟨j, ⟨y, hyS⟩⟩, v * u⁻¹,
      ⟨v, hv, u⁻¹, Set.inv_mem_inv.mpr hu', rfl⟩, hx_eq.symm⟩
  have ht_pos : (0 : ℝ≥0∞) < ENNReal.ofReal t := ENNReal.ofReal_pos.mpr ht
  have hcell : ∀ p : ι, μ (B p) ≤ (ENNReal.ofReal t)⁻¹ * ∫⁻ z in B p, ‖f z‖ₑ ∂μ := fun p ↦ by
    have hgt : t < ⨍ z in B p, ‖f z‖ ∂μ := hSE p.1 p.2.2
    have hB_pos : 0 < μ.real (B p) := by
      rw [hU.measureReal_smul_eq]
      exact hU.measure_real_pos p.1
    have hB_netop : μ (B p) ≠ ∞ := hU.smul_measure_ne_top p.1 p.2
    have hmul_le : t * μ.real (B p) ≤ ∫ z in B p, ‖f z‖ ∂μ := by
      rw [setAverage_eq, smul_eq_mul] at hgt
      have h1 := mul_lt_mul_of_pos_right hgt hB_pos
      rw [mul_right_comm, inv_mul_cancel₀ hB_pos.ne', one_mul] at h1
      exact h1.le
    have hofReal : ENNReal.ofReal t * μ (B p) ≤ ∫⁻ z in B p, ‖f z‖ₑ ∂μ := by
      calc
        ENNReal.ofReal t * μ (B p)
          = ENNReal.ofReal t * ENNReal.ofReal (μ.real (B p)) := by
            rw [measureReal_def, ENNReal.ofReal_toReal hB_netop]
        _ = ENNReal.ofReal (t * μ.real (B p)) := (ENNReal.ofReal_mul ht.le).symm
        _ ≤ ENNReal.ofReal (∫ z in B p, ‖f z‖ ∂μ) := ENNReal.ofReal_le_ofReal hmul_le
        _ = ∫⁻ z in B p, ‖f z‖ₑ ∂μ := ofReal_integral_norm_eq_lintegral_eNorm hf.integrableOn
    calc
      μ (B p) = (ENNReal.ofReal t)⁻¹ * (ENNReal.ofReal t * μ (B p)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel ht_pos.ne' ENNReal.ofReal_ne_top, one_mul]
      _ ≤ (ENNReal.ofReal t)⁻¹ * ∫⁻ z in B p, ‖f z‖ₑ ∂μ := by gcongr
  calc
    μ {x : G | ∃ k, t < ⨍ y in x • U k, ‖f y‖ ∂μ}
      ≤ μ (⋃ p : ι, (p.2 : G) • (U p.1 * (U p.1)⁻¹)) := measure_mono hcover
    _ ≤ ∑' p : ι, μ ((p.2 : G) • (U p.1 * (U p.1)⁻¹)) := measure_iUnion_le _
    _ = ∑' p : ι, μ (U p.1 * (U p.1)⁻¹) := tsum_congr fun p ↦ measure_smul_set_eq μ p.2 _
    _ ≤ ∑' p : ι, (C : ℝ≥0∞) * μ (U p.1) := tsum_le_tsum fun p ↦ hC p.1
    _ = (C : ℝ≥0∞) * ∑' p : ι, μ (B p) := by
        rw [ENNReal.tsum_mul_left]
        congr 1
        exact tsum_congr fun p ↦ (hU.measure_smul_eq p.1 p.2).symm
    _ ≤ (C : ℝ≥0∞) * ∑' p : ι, (ENNReal.ofReal t)⁻¹ * ∫⁻ z in B p, ‖f z‖ₑ ∂μ := by
        gcongr
        exact hcell _
    _ = (C : ℝ≥0∞) / ENNReal.ofReal t * ∑' p : ι, ∫⁻ z in B p, ‖f z‖ₑ ∂μ := by
        rw [ENNReal.tsum_mul_left, ← mul_assoc, div_eq_mul_inv]
    _ = (C : ℝ≥0∞) / ENNReal.ofReal t * ∫⁻ z in ⋃ p : ι, B p, ‖f z‖ₑ ∂μ := by
        rw [lintegral_iUnion (fun p ↦ (hB_open p).measurableSet) hB_disj]
    _ ≤ (C : ℝ≥0∞) / ENNReal.ofReal t * ∫⁻ z, ‖f z‖ₑ ∂μ := by
        gcongr
        exact Measure.restrict_le_self

variable [LocallyCompactSpace G]

/-- **Lebesgue differentiation theorem (integrable case)**: for any integrable function `f : G → E`
and `D'`-sequence `U`, `⨍ y in x • U k, ‖f y - f x‖ ∂μ → 0` for `μ`-a.e. `x`. -/
theorem IsOpenDPrimeSequence.ae_tendsto_norm_sub_of_integrable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hU : IsOpenDPrimeSequence μ U) {f : G → E} (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun k ↦ ⨍ y in x • U k, ‖f y - f x‖ ∂μ) atTop (𝓝 0) := by
  have : μ.Regular := haar_regular μ
  obtain ⟨C, hC⟩ := hU.exists_doubling
  have hnull_r : ∀ r : ℝ, 0 < r →
      μ {x : G | ∀ N : ℕ, ∃ k ≥ N, r < ⨍ y in x • U k, ‖f y - f x‖ ∂μ} = 0 := fun r hr ↦ by
    let Sr : Set G := {x : G | ∀ N : ℕ, ∃ k ≥ N, r < ⨍ y in x • U k, ‖f y - f x‖ ∂μ}
    have hr3 : 0 < r / 3 := by linarith
    have hr3_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (r / 3) := ENNReal.ofReal_pos.mpr hr3
    let M : ℝ≥0∞ := (ENNReal.ofReal (r / 3))⁻¹ + (C : ℝ≥0∞) / ENNReal.ofReal (r / 3)
    have hM_ne_top : M ≠ ∞ := by
      refine ENNReal.add_ne_top.mpr ⟨ENNReal.inv_ne_top.mpr hr3_pos.ne', ?_⟩
      exact ENNReal.div_ne_top ENNReal.coe_ne_top hr3_pos.ne'
    have hbound_m : ∀ m : ℕ, μ Sr ≤ M * ENNReal.ofReal (1 / ((m : ℝ) + 1)) := fun m ↦ by
      have hm_pos : 0 < (1 : ℝ) / ((m : ℝ) + 1) := by positivity
      obtain ⟨g, hg_supp, hfg, hg_cont, hg_lp⟩ :=
        (memLp_one_iff_integrable.mpr
          hf).exists_hasCompactSupport_eLpNorm_sub_le_of_locallyCompactSpace
          ENNReal.one_ne_top (ENNReal.ofReal_pos.mpr hm_pos).ne'
      have hg_int : Integrable g μ := memLp_one_iff_integrable.mp hg_lp
      have hsub : Sr ⊆ {x : G | r / 3 < ‖(f - g) x‖} ∪
          {x : G | ∃ k, r / 3 < ⨍ y in x • U k, ‖(f - g) y‖ ∂μ} := by
        intro x hx
        by_contra hnot
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_exists] at hnot
        obtain ⟨hx1, hx2⟩ := hnot
        have hg_tendsto : Tendsto (fun k ↦ ⨍ y in x • U k, ‖g y - g x‖ ∂μ) atTop (𝓝 0) :=
          tendsto_norm_sub_of_continuousAt hU hg_cont.continuousAt
            (Eventually.of_forall fun k ↦ hg_int.integrableOn)
        have hgt_ev : ∀ᶠ k in atTop, ⨍ y in x • U k, ‖g y - g x‖ ∂μ < r / 3 := by
          obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hg_tendsto (r / 3) hr3
          refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
          have hnonneg : 0 ≤ ⨍ y in x • U k, ‖g y - g x‖ ∂μ := by
            rw [setAverage_eq, smul_eq_mul]
            exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
              (integral_nonneg fun _ ↦ norm_nonneg _)
          have hd := hN k hk
          rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hd
        obtain ⟨N, hN⟩ := eventually_atTop.mp hgt_ev
        obtain ⟨k, hkN, hkr⟩ := hx N
        have hne0 : μ (x • U k) ≠ 0 := hU.smul_measure_ne_zero k x
        have hnetop : μ (x • U k) ≠ ∞ := hU.smul_measure_ne_top k x
        have hi_fg : IntegrableOn (fun y ↦ ‖(f - g) y‖) (x • U k) μ :=
          (hf.sub hg_int).norm.integrableOn
        have hi_g : IntegrableOn (fun y ↦ ‖g y - g x‖) (x • U k) μ :=
          (hg_int.integrableOn.sub (integrableOn_const hnetop)).norm
        have hi_c : IntegrableOn (fun _ : G ↦ ‖(f - g) x‖) (x • U k) μ :=
          integrableOn_const hnetop
        have hi_f : IntegrableOn (fun y ↦ ‖f y - f x‖) (x • U k) μ :=
          (hf.integrableOn.sub (integrableOn_const hnetop)).norm
        have htri : ∀ y : G, ‖f y - f x‖ ≤ ‖(f - g) y‖ + ‖g y - g x‖ + ‖(f - g) x‖ := fun y ↦ by
          calc
            ‖f y - f x‖ = ‖(f y - g y) + (g y - g x) + (g x - f x)‖ := by
              congr 1
              abel
            _ ≤ ‖f y - g y‖ + ‖g y - g x‖ + ‖g x - f x‖ :=
              (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
            _ = ‖(f - g) y‖ + ‖g y - g x‖ + ‖(f - g) x‖ := by
              rw [norm_sub_rev (g x) (f x)]
              rfl
        have hadd1 := setAverage_fun_add
          (f := fun y ↦ ‖(f - g) y‖ + ‖g y - g x‖) (g := fun _ ↦ ‖(f - g) x‖)
          (hi_fg.add hi_g) hi_c
        have hadd2 := setAverage_fun_add
          (f := fun y ↦ ‖(f - g) y‖) (g := fun y ↦ ‖g y - g x‖) hi_fg hi_g
        have havg_le : ⨍ y in x • U k, ‖f y - f x‖ ∂μ ≤
            (⨍ y in x • U k, ‖(f - g) y‖ ∂μ) + (⨍ y in x • U k, ‖g y - g x‖ ∂μ) +
              ‖(f - g) x‖ := by
          calc
            ⨍ y in x • U k, ‖f y - f x‖ ∂μ
              = (μ.real (x • U k))⁻¹ * ∫ y in x • U k, ‖f y - f x‖ ∂μ := by
                rw [setAverage_eq, smul_eq_mul]
            _ ≤ (μ.real (x • U k))⁻¹ *
                ∫ y in x • U k, (‖(f - g) y‖ + ‖g y - g x‖ + ‖(f - g) x‖) ∂μ := by
                refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr ENNReal.toReal_nonneg)
                exact setIntegral_mono_on hi_f ((hi_fg.add hi_g).add hi_c)
                  (hU.smul_measurableSet k x) fun y _ ↦ htri y
            _ = ⨍ y in x • U k, (‖(f - g) y‖ + ‖g y - g x‖ + ‖(f - g) x‖) ∂μ := by
                rw [setAverage_eq, smul_eq_mul]
            _ = (⨍ y in x • U k, ‖(f - g) y‖ ∂μ) + (⨍ y in x • U k, ‖g y - g x‖ ∂μ) +
                (⨍ _ in x • U k, ‖(f - g) x‖ ∂μ) := by
                rw [hadd1, hadd2]
            _ = (⨍ y in x • U k, ‖(f - g) y‖ ∂μ) + (⨍ y in x • U k, ‖g y - g x‖ ∂μ) +
                ‖(f - g) x‖ := by
                rw [setAverage_const hne0 hnetop]
        linarith [hx1, hx2 k, hN k hkN]
      have hpiece1 : μ {x : G | r / 3 < ‖(f - g) x‖} ≤
          (ENNReal.ofReal (r / 3))⁻¹ * ∫⁻ y, ‖(f - g) y‖ₑ ∂μ := by
        have hmarkov := mul_meas_ge_le_lintegral₀ (hf.sub hg_int).aestronglyMeasurable.eNorm
          (ENNReal.ofReal (r / 3))
        have hinc : {x : G | r / 3 < ‖(f - g) x‖} ⊆
            {x : G | ENNReal.ofReal (r / 3) ≤ ‖(f - g) x‖ₑ} := fun x hx ↦ by
          rw [Set.mem_ofPred_eq, ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal hx.le
        calc
          μ {x : G | r / 3 < ‖(f - g) x‖}
            ≤ μ {x : G | ENNReal.ofReal (r / 3) ≤ ‖(f - g) x‖ₑ} := measure_mono hinc
          _ = (ENNReal.ofReal (r / 3))⁻¹ *
              (ENNReal.ofReal (r / 3) * μ {x : G | ENNReal.ofReal (r / 3) ≤ ‖(f - g) x‖ₑ}) := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel hr3_pos.ne' ENNReal.ofReal_ne_top, one_mul]
          _ ≤ (ENNReal.ofReal (r / 3))⁻¹ * ∫⁻ y, ‖(f - g) y‖ₑ ∂μ := by gcongr
      have hpiece2 : μ {x : G | ∃ k, r / 3 < ⨍ y in x • U k, ‖(f - g) y‖ ∂μ} ≤
          (C : ℝ≥0∞) / ENNReal.ofReal (r / 3) * ∫⁻ y, ‖(f - g) y‖ₑ ∂μ :=
        hU.weak_type_one_one hC (hf.sub hg_int) hr3
      calc
        μ Sr ≤ μ ({x : G | r / 3 < ‖(f - g) x‖} ∪
              {x : G | ∃ k, r / 3 < ⨍ y in x • U k, ‖(f - g) y‖ ∂μ}) := measure_mono hsub
        _ ≤ μ {x : G | r / 3 < ‖(f - g) x‖} +
            μ {x : G | ∃ k, r / 3 < ⨍ y in x • U k, ‖(f - g) y‖ ∂μ} := measure_union_le _ _
        _ ≤ (ENNReal.ofReal (r / 3))⁻¹ * ∫⁻ y, ‖(f - g) y‖ₑ ∂μ +
            (C : ℝ≥0∞) / ENNReal.ofReal (r / 3) * ∫⁻ y, ‖(f - g) y‖ₑ ∂μ :=
            add_le_add hpiece1 hpiece2
        _ = M * ∫⁻ y, ‖(f - g) y‖ₑ ∂μ := (add_mul _ _ _).symm
        _ = M * eLpNorm (f - g) 1 μ := by
            rw [eLpNorm_one_eq_lintegral_eNorm (hf.sub hg_int).aestronglyMeasurable]
        _ ≤ M * ENNReal.ofReal (1 / ((m : ℝ) + 1)) := by gcongr
    have htend : Tendsto (fun m : ℕ ↦ M * ENNReal.ofReal (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        exact (ENNReal.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul h0 (Or.inr hM_ne_top)
    exact nonpos_iff_eq_zero.mp (ge_of_tendsto' htend hbound_m)
  rw [ae_iff]
  have hsub : {x : G | ¬ Tendsto (fun k ↦ ⨍ y in x • U k, ‖f y - f x‖ ∂μ) atTop (𝓝 0)} ⊆
      ⋃ n : ℕ, {x : G | ∀ N : ℕ, ∃ k ≥ N, 1 / ((n : ℝ) + 1) < ⨍ y in x • U k, ‖f y - f x‖ ∂μ} := by
    intro x hx
    rw [Set.mem_ofPred_eq, Metric.tendsto_atTop] at hx
    push Not at hx
    obtain ⟨ε, hε, hxε⟩ := hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    refine Set.mem_iUnion.mpr ⟨n, fun N ↦ ?_⟩
    obtain ⟨k, hkN, hkε⟩ := hxε N
    have hnonneg : 0 ≤ ⨍ y in x • U k, ‖f y - f x‖ ∂μ := by
      rw [setAverage_eq, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
        (integral_nonneg fun _ ↦ norm_nonneg _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hkε
    exact ⟨k, hkN, hn.trans_le hkε⟩
  exact measure_mono_null hsub (measure_iUnion_null fun n ↦ hnull_r _ (by positivity))

variable [T2Space G]

/-- **Lebesgue differentiation theorem (locally integrable case)**: for any locally integrable
function `f : G → E` and `D'`-sequence `U`, `⨍ y in x • U k, ‖f y - f x‖ ∂μ → 0` for `μ`-a.e.
`x`. -/
theorem IsOpenDPrimeSequence.ae_tendsto_norm_sub_of_locallyIntegrable {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hU : IsOpenDPrimeSequence μ U) {f : G → E} (hf : LocallyIntegrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun k ↦ ⨍ y in x • U k, ‖f y - f x‖ ∂μ) atTop (𝓝 0) := by
  let K : CompactExhaustion G := CompactExhaustion.choice G
  have hcut : ∀ n : ℕ, ∀ᵐ x ∂μ,
      Tendsto (fun k ↦ ⨍ y in x • U k, ‖(K (n + 1)).indicator f y - (K (n + 1)).indicator f x‖ ∂μ)
        atTop (𝓝 0) := fun n ↦
    hU.ae_tendsto_norm_sub_of_integrable
      ((integrable_indicator_iff (K.isCompact (n + 1)).measurableSet).mpr
        (hf.integrableOn_isCompact (K.isCompact (n + 1))))
  filter_upwards [ae_all_iff.mpr hcut] with x hx
  obtain ⟨n, hxn⟩ : ∃ n, x ∈ K n := Set.mem_iUnion.mp (K.iUnion_eq ▸ Set.mem_univ x)
  have hKnhds : K (n + 1) ∈ 𝓝 x :=
    mem_interior_iff_mem_nhds.mp (K.subset_interior_succ n hxn)
  have hsub : ∀ᶠ k in atTop, x • U k ⊆ K (n + 1) := hU.eventually_smul_subset hKnhds
  have hxK : x ∈ K (n + 1) := mem_of_mem_nhds hKnhds
  refine (hx n).congr' ?_
  filter_upwards [hsub] with k hsubk
  exact setAverage_congr_fun (hU.smul_measurableSet k x)
    (Eventually.of_forall fun y hy ↦ by
      rw [Set.indicator_of_mem (hsubk hy), Set.indicator_of_mem hxK])

/-- Almost every point of `G` is a `D'`-regular point of any locally integrable function `f`. -/
theorem IsOpenDPrimeSequence.ae_isDPrimeRegularPoint_of_locallyIntegrable {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hU : IsOpenDPrimeSequence μ U) {f : G → E} (hf : LocallyIntegrable f μ) :
    ∀ᵐ x ∂μ, IsDPrimeRegularPoint μ U f x := by
  filter_upwards [hU.ae_tendsto_norm_sub_of_locallyIntegrable hf] with x hx
  exact ⟨Eventually.of_forall fun k ↦
    (hf.integrableOn_isCompact (hU.smul_isCompact_closure k x)).mono_set subset_closure,
    f x, hx⟩

/-- For any locally integrable function `f : G → E`, its `D'`-averages converge to `f x` at `μ`-a.e.
`x`. -/
theorem IsOpenDPrimeSequence.ae_tendsto_dPrimeAverage_of_locallyIntegrable {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hU : IsOpenDPrimeSequence μ U) {f : G → E} (hf : LocallyIntegrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun k ↦ dPrimeAverage μ U f k x) atTop (𝓝 (f x)) := by
  filter_upwards [hU.ae_tendsto_norm_sub_of_locallyIntegrable hf] with x hx
  exact tendsto_dPrimeAverage_of_tendsto_norm_sub hU
    (Eventually.of_forall fun k ↦
      (hf.integrableOn_isCompact (hU.smul_isCompact_closure k x)).mono_set subset_closure) hx

/-- For any locally integrable function `f : G → E`, `smoothening μ U f` agrees with `f` `μ`-a.e. -/
theorem IsOpenDPrimeSequence.smoothening_ae_eq_of_locallyIntegrable {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hU : IsOpenDPrimeSequence μ U) {f : G → E} (hf : LocallyIntegrable f μ) :
    smoothening μ U f =ᵐ[μ] f := by
  filter_upwards [hU.ae_tendsto_dPrimeAverage_of_locallyIntegrable hf] with x hx
  exact smoothening_eq_of_tendsto hx

end VitaliAndLebesgue

end MeasureTheory.DiagonalIndentation
