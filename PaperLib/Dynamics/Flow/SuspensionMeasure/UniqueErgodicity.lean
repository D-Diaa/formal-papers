module

public import PaperLib.Dynamics.Ergodic.UniqueErgodicity
public import PaperLib.Dynamics.Flow.SuspensionMeasure.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Measure.Regular

import PaperLib.Analysis.ErgodicDualityPrinciple.MeasureDuality
import PaperLib.Dynamics.Flow.SuspensionMeasure.Abramov
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Normed.Order.PositiveLinearMap
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact
import TauCeti.MeasureTheory.Measure.Regular

/-!
# Unique Ergodicity of Special Semiflows, Continuous-Roof Suspension Flows, and Factor Descent

Unique ergodicity and invariant-measure correspondences for positive-roof special semiflows,
continuous-roof suspension flows, and factor maps on compact Hausdorff Borel spaces under
standard Lean axioms.

## Main declarations
- `MeasureTheory.IsUniquelyErgodicSemiflow`, `MeasureTheory.IsUniquelyErgodicFlow`,
  `MeasureTheory.IsUniquelyErgodicRegular`, `MeasureTheory.IsUniquelyErgodicFlowRegular`
- `Dynamics.invariantSuspensionMeasureEquiv`, `Dynamics.invariantSpecialPhaseMeasureEquiv`,
  `Dynamics.isUniquelyErgodic_iff_isUniquelyErgodicSemiflow_specialSemiflowSubtype`
- `Homeomorph.birkhoffSumInt`, `Homeomorph.SuspensionRoofSpace`, `Homeomorph.suspensionRoofFlow`,
  `Homeomorph.suspensionRoofMeasure`, `Homeomorph.regularInvariantSuspensionRoofMeasureEquiv`,
  `Homeomorph.isUniquelyErgodicRegular_iff_isUniquelyErgodicFlowRegular_suspensionRoofFlow`
- `MeasureTheory.IsUniquelyErgodicRegular.of_surjective_semiconj`,
  `MeasureTheory.IsUniquelyErgodicFlowRegular.of_surjective_semiconj`
-/

public section
open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology
private lemma existsUnique_iff_of_equiv {α β : Type*} {P : α → Prop} {Q : β → Prop}
    (e : {a : α // P a} ≃ {b : β // Q b}) : (∃! a, P a) ↔ (∃! b, Q b) := by
  refine ⟨fun ⟨a₀, ha₀, hu⟩ ↦ ⟨(e ⟨a₀, ha₀⟩).1, (e ⟨a₀, ha₀⟩).2, fun b hb ↦ ?_⟩,
    fun ⟨b₀, hb₀, hu⟩ ↦ ⟨(e.symm ⟨b₀, hb₀⟩).1, (e.symm ⟨b₀, hb₀⟩).2, fun a ha ↦ ?_⟩⟩
  · exact congrArg Subtype.val <| (e.apply_symm_apply ⟨b, hb⟩).symm.trans <|
      congrArg e (Subtype.ext (hu (e.symm ⟨b, hb⟩).1 (e.symm ⟨b, hb⟩).2))
  · exact congrArg Subtype.val <| (e.symm_apply_apply ⟨a, ha⟩).symm.trans <|
      congrArg e.symm (Subtype.ext (hu (e ⟨a, ha⟩).1 (e ⟨a, ha⟩).2))

private lemma integral_pos_of_pos_bound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {f : X → ℝ} {ε : ℝ} (hε : 0 < ε) (hf_lo : ∀ x, ε ≤ f x)
    (hf_int : Integrable f μ) : 0 < ∫ x, f x ∂μ := hε.trans_le <|
  (by simp : ε = ∫ _x, ε ∂μ).trans_le (integral_mono (integrable_const ε) hf_int hf_lo)
/-! ### Semiflow, Flow, and Regular-Borel Unique Ergodicity -/
namespace MeasureTheory
section SemiflowAndFlowDefs
variable {Y : Type*} [MeasurableSpace Y]
/-- Unique invariant probability measure property for a semiflow `Φ : ℝ → Y → Y` (`0 ≤ t`). -/
def IsUniquelyErgodicSemiflow (Φ : ℝ → Y → Y) : Prop :=
  ∃! ν : Measure Y, IsProbabilityMeasure ν ∧ ∀ t : ℝ, 0 ≤ t → MeasurePreserving (Φ t) ν ν

theorem isUniquelyErgodicSemiflow_def (Φ : ℝ → Y → Y) : IsUniquelyErgodicSemiflow Φ =
    (∃! ν : Measure Y, IsProbabilityMeasure ν ∧
      ∀ t : ℝ, 0 ≤ t → MeasurePreserving (Φ t) ν ν) := by rfl

@[simp, grind =] theorem isUniquelyErgodicSemiflow_iff {Φ : ℝ → Y → Y} :
    IsUniquelyErgodicSemiflow Φ ↔ ∃! ν : Measure Y, IsProbabilityMeasure ν ∧
      ∀ t : ℝ, 0 ≤ t → MeasurePreserving (Φ t) ν ν := by rfl

/-- The unique invariant probability measure of a uniquely ergodic semiflow `Φ`. -/
noncomputable def IsUniquelyErgodicSemiflow.uniqueErgodicMeasure {Φ : ℝ → Y → Y}
    (h : IsUniquelyErgodicSemiflow Φ) : Measure Y := h.choose

theorem IsUniquelyErgodicSemiflow.isProbabilityMeasure_uniqueErgodicMeasure {Φ : ℝ → Y → Y}
    (h : IsUniquelyErgodicSemiflow Φ) : IsProbabilityMeasure h.uniqueErgodicMeasure :=
  h.choose_spec.1.1

theorem IsUniquelyErgodicSemiflow.measurePreserving_uniqueErgodicMeasure {Φ : ℝ → Y → Y}
    (h : IsUniquelyErgodicSemiflow Φ) {t : ℝ} (ht : 0 ≤ t) :
    MeasurePreserving (Φ t) h.uniqueErgodicMeasure h.uniqueErgodicMeasure :=
  h.choose_spec.1.2 t ht

theorem IsUniquelyErgodicSemiflow.eq_uniqueErgodicMeasure {Φ : ℝ → Y → Y}
    (h : IsUniquelyErgodicSemiflow Φ) {ν : Measure Y} (hprob : IsProbabilityMeasure ν)
    (hmp : ∀ t : ℝ, 0 ≤ t → MeasurePreserving (Φ t) ν ν) : ν = h.uniqueErgodicMeasure :=
  h.choose_spec.2 ν ⟨hprob, hmp⟩

theorem IsUniquelyErgodicSemiflow.nonempty {Φ : ℝ → Y → Y} (h : IsUniquelyErgodicSemiflow Φ) :
    Nonempty Y := have := h.isProbabilityMeasure_uniqueErgodicMeasure
  nonempty_of_isProbabilityMeasure h.uniqueErgodicMeasure

/-- Unique invariant probability measure property for a flow `Φ : ℝ → Y → Y` (`∀ t : ℝ`). -/
def IsUniquelyErgodicFlow (Φ : ℝ → Y → Y) : Prop :=
  ∃! ν : Measure Y, IsProbabilityMeasure ν ∧ ∀ t : ℝ, MeasurePreserving (Φ t) ν ν

theorem isUniquelyErgodicFlow_def (Φ : ℝ → Y → Y) : IsUniquelyErgodicFlow Φ =
    (∃! ν : Measure Y, IsProbabilityMeasure ν ∧ ∀ t : ℝ, MeasurePreserving (Φ t) ν ν) := by rfl

@[simp, grind =] theorem isUniquelyErgodicFlow_iff {Φ : ℝ → Y → Y} : IsUniquelyErgodicFlow Φ ↔
    ∃! ν : Measure Y, IsProbabilityMeasure ν ∧ ∀ t : ℝ, MeasurePreserving (Φ t) ν ν := by rfl

/-- The unique invariant probability measure of a uniquely ergodic flow `Φ`. -/
noncomputable def IsUniquelyErgodicFlow.uniqueErgodicMeasure {Φ : ℝ → Y → Y}
    (h : IsUniquelyErgodicFlow Φ) : Measure Y := h.choose

theorem IsUniquelyErgodicFlow.isProbabilityMeasure_uniqueErgodicMeasure {Φ : ℝ → Y → Y}
    (h : IsUniquelyErgodicFlow Φ) : IsProbabilityMeasure h.uniqueErgodicMeasure :=
  h.choose_spec.1.1

theorem IsUniquelyErgodicFlow.measurePreserving_uniqueErgodicMeasure {Φ : ℝ → Y → Y}
    (h : IsUniquelyErgodicFlow Φ) (t : ℝ) :
    MeasurePreserving (Φ t) h.uniqueErgodicMeasure h.uniqueErgodicMeasure := h.choose_spec.1.2 t

theorem IsUniquelyErgodicFlow.eq_uniqueErgodicMeasure {Φ : ℝ → Y → Y}
    (h : IsUniquelyErgodicFlow Φ) {ν : Measure Y} (hprob : IsProbabilityMeasure ν)
    (hmp : ∀ t : ℝ, MeasurePreserving (Φ t) ν ν) : ν = h.uniqueErgodicMeasure :=
  h.choose_spec.2 ν ⟨hprob, hmp⟩

theorem IsUniquelyErgodicFlow.nonempty {Φ : ℝ → Y → Y} (h : IsUniquelyErgodicFlow Φ) :
    Nonempty Y := have := h.isProbabilityMeasure_uniqueErgodicMeasure
  nonempty_of_isProbabilityMeasure h.uniqueErgodicMeasure
end SemiflowAndFlowDefs
section RegularDefs
variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
/-- Unique regular `T`-invariant probability measure property on `Y`. -/
def IsUniquelyErgodicRegular (T : Y → Y) : Prop :=
  ∃! ν : Measure Y, ν.Regular ∧ IsProbabilityMeasure ν ∧ MeasurePreserving T ν ν

theorem isUniquelyErgodicRegular_def (T : Y → Y) : IsUniquelyErgodicRegular T =
    (∃! ν : Measure Y, ν.Regular ∧ IsProbabilityMeasure ν ∧ MeasurePreserving T ν ν) := by rfl

@[simp, grind =] theorem isUniquelyErgodicRegular_iff {T : Y → Y} : IsUniquelyErgodicRegular T ↔
    ∃! ν : Measure Y, ν.Regular ∧ IsProbabilityMeasure ν ∧ MeasurePreserving T ν ν := by rfl

/-- The unique regular `T`-invariant probability measure of `IsUniquelyErgodicRegular T`. -/
noncomputable def IsUniquelyErgodicRegular.uniqueErgodicMeasure {T : Y → Y}
    (h : IsUniquelyErgodicRegular T) : Measure Y := h.choose

theorem IsUniquelyErgodicRegular.regular_uniqueErgodicMeasure {T : Y → Y}
    (h : IsUniquelyErgodicRegular T) : h.uniqueErgodicMeasure.Regular := h.choose_spec.1.1

theorem IsUniquelyErgodicRegular.isProbabilityMeasure_uniqueErgodicMeasure {T : Y → Y}
    (h : IsUniquelyErgodicRegular T) : IsProbabilityMeasure h.uniqueErgodicMeasure :=
  h.choose_spec.1.2.1

theorem IsUniquelyErgodicRegular.measurePreserving_uniqueErgodicMeasure {T : Y → Y}
    (h : IsUniquelyErgodicRegular T) :
    MeasurePreserving T h.uniqueErgodicMeasure h.uniqueErgodicMeasure := h.choose_spec.1.2.2

theorem IsUniquelyErgodicRegular.eq_uniqueErgodicMeasure {T : Y → Y}
    (h : IsUniquelyErgodicRegular T) {ν : Measure Y} (hreg : ν.Regular)
    (hprob : IsProbabilityMeasure ν) (hmp : MeasurePreserving T ν ν) :
    ν = h.uniqueErgodicMeasure := h.choose_spec.2 ν ⟨hreg, hprob, hmp⟩

theorem IsUniquelyErgodicRegular.nonempty {T : Y → Y} (h : IsUniquelyErgodicRegular T) :
    Nonempty Y := have := h.isProbabilityMeasure_uniqueErgodicMeasure
  nonempty_of_isProbabilityMeasure h.uniqueErgodicMeasure

/-- Unique regular flow-invariant probability measure property for `Φ : ℝ → Y → Y`. -/
def IsUniquelyErgodicFlowRegular (Φ : ℝ → Y → Y) : Prop :=
  ∃! ν : Measure Y, ν.Regular ∧ IsProbabilityMeasure ν ∧ ∀ t : ℝ, MeasurePreserving (Φ t) ν ν

theorem isUniquelyErgodicFlowRegular_def (Φ : ℝ → Y → Y) : IsUniquelyErgodicFlowRegular Φ =
    (∃! ν : Measure Y, ν.Regular ∧ IsProbabilityMeasure ν ∧
      ∀ t : ℝ, MeasurePreserving (Φ t) ν ν) := by rfl

@[simp, grind =] theorem isUniquelyErgodicFlowRegular_iff {Φ : ℝ → Y → Y} :
    IsUniquelyErgodicFlowRegular Φ ↔ ∃! ν : Measure Y, ν.Regular ∧ IsProbabilityMeasure ν ∧
      ∀ t : ℝ, MeasurePreserving (Φ t) ν ν := by rfl

/-- The unique regular invariant probability measure of `IsUniquelyErgodicFlowRegular Φ`. -/
noncomputable def IsUniquelyErgodicFlowRegular.uniqueErgodicMeasure {Φ : ℝ → Y → Y}
    (h : IsUniquelyErgodicFlowRegular Φ) : Measure Y := h.choose

theorem IsUniquelyErgodicFlowRegular.regular_uniqueErgodicMeasure {Φ : ℝ → Y → Y}
    (h : IsUniquelyErgodicFlowRegular Φ) : h.uniqueErgodicMeasure.Regular := h.choose_spec.1.1

theorem IsUniquelyErgodicFlowRegular.isProbabilityMeasure_uniqueErgodicMeasure {Φ : ℝ → Y → Y}
    (h : IsUniquelyErgodicFlowRegular Φ) : IsProbabilityMeasure h.uniqueErgodicMeasure :=
  h.choose_spec.1.2.1

theorem IsUniquelyErgodicFlowRegular.measurePreserving_uniqueErgodicMeasure {Φ : ℝ → Y → Y}
    (h : IsUniquelyErgodicFlowRegular Φ) (t : ℝ) :
    MeasurePreserving (Φ t) h.uniqueErgodicMeasure h.uniqueErgodicMeasure := h.choose_spec.1.2.2 t

theorem IsUniquelyErgodicFlowRegular.eq_uniqueErgodicMeasure {Φ : ℝ → Y → Y}
    (h : IsUniquelyErgodicFlowRegular Φ) {ν : Measure Y} (hreg : ν.Regular)
    (hprob : IsProbabilityMeasure ν) (hmp : ∀ t : ℝ, MeasurePreserving (Φ t) ν ν) :
    ν = h.uniqueErgodicMeasure := h.choose_spec.2 ν ⟨hreg, hprob, hmp⟩

theorem IsUniquelyErgodicFlowRegular.nonempty {Φ : ℝ → Y → Y}
    (h : IsUniquelyErgodicFlowRegular Φ) : Nonempty Y :=
  have := h.isProbabilityMeasure_uniqueErgodicMeasure
  nonempty_of_isProbabilityMeasure h.uniqueErgodicMeasure
end RegularDefs
section FlowAndMetrizableEquivalences
theorem forall_measurePreserving_flow_iff_nonneg {Y : Type*} [TopologicalSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (ϕ : _root_.Flow ℝ Y) (ν : Measure Y) :
    (∀ t : ℝ, MeasurePreserving (ϕ t) ν ν) ↔ ∀ t : ℝ, 0 ≤ t → MeasurePreserving (ϕ t) ν ν := by
  refine ⟨fun h t _ ↦ h t, fun h t ↦ ?_⟩; rcases le_or_gt 0 t with ht | ht; · exact h t ht
  have hsymm := (h (-t) (by linarith)).symm (ϕ.toHomeomorph (-t)).toMeasurableEquiv
  change MeasurePreserving (fun y ↦ (ϕ.toHomeomorph (-t)).symm y) ν ν at hsymm; simpa using hsymm

theorem isUniquelyErgodicFlow_iff_isUniquelyErgodicSemiflow {Y : Type*} [TopologicalSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (ϕ : _root_.Flow ℝ Y) :
    IsUniquelyErgodicFlow ϕ ↔ IsUniquelyErgodicSemiflow ϕ := by
  simp_rw [isUniquelyErgodicFlow_iff, isUniquelyErgodicSemiflow_iff,
    forall_measurePreserving_flow_iff_nonneg ϕ]

theorem isUniquelyErgodicRegular_iff_isUniquelyErgodic {Y : Type*} [TopologicalSpace Y]
    [PseudoMetrizableSpace Y] [SigmaCompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (T : Y → Y) : IsUniquelyErgodicRegular T ↔ IsUniquelyErgodic T := by
  rw [isUniquelyErgodicRegular_iff, isUniquelyErgodic_iff]
  exact existsUnique_congr fun _ ↦ ⟨fun h ↦ ⟨h.2.2, h.2.1⟩,
    fun ⟨hmp, hprob⟩ ↦ by have := hprob; exact ⟨inferInstance, hprob, hmp⟩⟩

theorem isUniquelyErgodicFlowRegular_iff_isUniquelyErgodicFlow {Y : Type*} [TopologicalSpace Y]
    [PseudoMetrizableSpace Y] [SigmaCompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (Φ : ℝ → Y → Y) : IsUniquelyErgodicFlowRegular Φ ↔ IsUniquelyErgodicFlow Φ := by
  rw [isUniquelyErgodicFlowRegular_iff, isUniquelyErgodicFlow_iff]
  exact existsUnique_congr fun _ ↦ ⟨fun h ↦ h.2,
    fun ⟨hprob, hmp⟩ ↦ by have := hprob; exact ⟨inferInstance, hprob, hmp⟩⟩
end FlowAndMetrizableEquivalences
end MeasureTheory
/-! ### Invariant-Measure Bijections and Unique Ergodicity for Special Semiflows -/
namespace Dynamics
section SemiflowBijection
variable {X : Type*} [MeasurableSpace X]
private lemma suspensionMeasure_compl_specialPhaseSpace_eq_zero (μ : Measure X) {f : X → ℝ}
    (hf : Measurable f) : suspensionMeasure μ f (specialPhaseSpace f)ᶜ = 0 := by
  rw [suspensionMeasure_apply μ hf, compl_inter_self, measure_empty, mul_zero]

/-- **Invariant-measure bijection for integrable positive roofs** via `suspensionMeasure μ f`. -/
noncomputable def invariantSuspensionMeasureEquiv {T : X → X} (hT : Measurable T) {f : X → ℝ}
    (hf : Measurable f) (hf_pos : ∃ ε > 0, ∀ x, ε ≤ f x) :
    {μ : Measure X // IsProbabilityMeasure μ ∧ MeasurePreserving T μ μ ∧ Integrable f μ} ≃
      {ν : Measure (X × ℝ) // IsProbabilityMeasure ν ∧ ν (specialPhaseSpace f)ᶜ = 0 ∧
        ∀ t : ℝ, 0 ≤ t → MeasurePreserving (specialSemiflow T f t) ν ν} where
  toFun μ := ⟨suspensionMeasure μ.1 f, by obtain ⟨ε, hε, hf_lo⟩ := hf_pos; have := μ.2.1; exact
    ⟨isProbabilityMeasure_suspensionMeasure μ.1 hf μ.2.2.2
      (integral_pos_of_pos_bound μ.1 hε hf_lo μ.2.2.2) (fun x ↦ hε.le.trans (hf_lo x)),
      suspensionMeasure_compl_specialPhaseSpace_eq_zero μ.1 hf,
      fun t ht ↦ measurePreserving_specialSemiflow_suspensionMeasure μ.2.2.1 hf hε hf_lo ht⟩⟩
  invFun ν := have := ν.2.1
    let hex := existsUnique_baseMeasure_of_measurePreserving_specialSemiflow hT hf
      hf_pos.choose_spec.1 hf_pos.choose_spec.2 ν.2.2.1 ν.2.2.2
    ⟨hex.choose, hex.choose_spec.1.1, hex.choose_spec.1.2.1, hex.choose_spec.1.2.2.1⟩
  left_inv μ := by
    let hε := hf_pos.choose_spec.1; let hf_lo := hf_pos.choose_spec.2
    apply Subtype.ext; dsimp only; have := μ.2.1
    have := isProbabilityMeasure_suspensionMeasure μ.1 hf μ.2.2.2
      (integral_pos_of_pos_bound μ.1 hε hf_lo μ.2.2.2) (fun x ↦ hε.le.trans (hf_lo x))
    let hex := existsUnique_baseMeasure_of_measurePreserving_specialSemiflow hT hf hε hf_lo
      (suspensionMeasure_compl_specialPhaseSpace_eq_zero μ.1 hf)
      (fun t ht ↦ measurePreserving_specialSemiflow_suspensionMeasure μ.2.2.1 hf hε hf_lo ht)
    have := hex.choose_spec.1.1
    exact suspensionMeasure_injective hf hε hf_lo hex.choose_spec.1.2.2.1
      hex.choose_spec.1.2.2.2.symm
  right_inv ν := Subtype.ext <| by dsimp only; have := ν.2.1; exact
    (existsUnique_baseMeasure_of_measurePreserving_specialSemiflow hT hf
      hf_pos.choose_spec.1 hf_pos.choose_spec.2 ν.2.2.1 ν.2.2.2).choose_spec.1.2.2.2.symm

@[simp, grind =] theorem coe_invariantSuspensionMeasureEquiv_apply {T : X → X} (hT : Measurable T)
    {f : X → ℝ} (hf : Measurable f) (hf_pos : ∃ ε > 0, ∀ x, ε ≤ f x)
    (μ : {μ : Measure X // IsProbabilityMeasure μ ∧ MeasurePreserving T μ μ ∧ Integrable f μ}) :
    (invariantSuspensionMeasureEquiv hT hf hf_pos μ : Measure (X × ℝ)) =
      suspensionMeasure μ.1 f := by rfl

@[simp, grind =] theorem suspensionMeasure_invariantSuspensionMeasureEquiv_symm {T : X → X}
    (hT : Measurable T) {f : X → ℝ} (hf : Measurable f) (hf_pos : ∃ ε > 0, ∀ x, ε ≤ f x)
    (ν : {ν : Measure (X × ℝ) // IsProbabilityMeasure ν ∧ ν (specialPhaseSpace f)ᶜ = 0 ∧
      ∀ t : ℝ, 0 ≤ t → MeasurePreserving (specialSemiflow T f t) ν ν}) :
    suspensionMeasure ((invariantSuspensionMeasureEquiv hT hf hf_pos).symm ν : Measure X) f =
      ν.1 := by
  exact congrArg Subtype.val ((invariantSuspensionMeasureEquiv hT hf hf_pos).apply_symm_apply ν)

private lemma integrable_of_pos_of_le (μ : Measure X) [IsFiniteMeasure μ] {f : X → ℝ}
    (hf : Measurable f) (hf_nn : ∀ x, 0 ≤ f x) {M : ℝ} (hf_hi : ∀ x, f x ≤ M) : Integrable f μ :=
  (integrable_const (max |M| 0)).mono' hf.aestronglyMeasurable <| Eventually.of_forall fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn x)]
    exact (hf_hi x).trans ((le_abs_self M).trans (le_max_left _ _))

/-- **Invariant-measure bijection for bounded positive roofs** via `suspensionMeasure μ f`. -/
noncomputable def invariantSuspensionMeasureEquivOfBounded {T : X → X} (hT : Measurable T)
    {f : X → ℝ} (hf : Measurable f) (hf_pos : ∃ ε > 0, ∀ x, ε ≤ f x)
    (hf_bdd : ∃ M : ℝ, ∀ x, f x ≤ M) :
    {μ : Measure X // IsProbabilityMeasure μ ∧ MeasurePreserving T μ μ} ≃
      {ν : Measure (X × ℝ) // IsProbabilityMeasure ν ∧ ν (specialPhaseSpace f)ᶜ = 0 ∧
        ∀ t : ℝ, 0 ≤ t → MeasurePreserving (specialSemiflow T f t) ν ν} :=
  (Equiv.subtypeEquivRight fun μ ↦ ⟨fun ⟨hprob, hmp⟩ ↦ have := hprob
    ⟨hprob, hmp, integrable_of_pos_of_le μ hf
      (fun x ↦ hf_pos.choose_spec.1.le.trans (hf_pos.choose_spec.2 x)) hf_bdd.choose_spec⟩,
    fun ⟨hprob, hmp, _⟩ ↦ ⟨hprob, hmp⟩⟩).trans (invariantSuspensionMeasureEquiv hT hf hf_pos)

@[simp, grind =] theorem coe_invariantSuspensionMeasureEquivOfBounded_apply {T : X → X}
    (hT : Measurable T) {f : X → ℝ} (hf : Measurable f) (hf_pos : ∃ ε > 0, ∀ x, ε ≤ f x)
    (hf_bdd : ∃ M : ℝ, ∀ x, f x ≤ M)
    (μ : {μ : Measure X // IsProbabilityMeasure μ ∧ MeasurePreserving T μ μ}) :
    (invariantSuspensionMeasureEquivOfBounded hT hf hf_pos hf_bdd μ : Measure (X × ℝ)) =
      suspensionMeasure μ.1 f := by rfl

/-- Total-time semiflow wrapper on `Dynamics.SpecialPhaseSubtype f` (`0 ≤ t` vs `t < 0`). -/
noncomputable def specialSemiflowSubtype {Y : Type*} (T : Y → Y) {f : Y → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hf : ∀ y, ε ≤ f y) (t : ℝ) (p : SpecialPhaseSubtype f) : SpecialPhaseSubtype f :=
  @dite _ (0 ≤ t) (Classical.propDecidable _)
    (fun ht ↦ specialSemiflowRestrict T hε hf ht p) (fun _ ↦ p)

theorem specialSemiflowSubtype_def {Y : Type*} (T : Y → Y) {f : Y → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hf : ∀ y, ε ≤ f y) (t : ℝ) (p : SpecialPhaseSubtype f) :
    specialSemiflowSubtype T hε hf t p = @dite _ (0 ≤ t) (Classical.propDecidable _)
      (fun ht ↦ specialSemiflowRestrict T hε hf ht p) (fun _ ↦ p) := by rfl

@[simp, grind =] theorem specialSemiflowSubtype_of_nonneg {Y : Type*} (T : Y → Y) {f : Y → ℝ}
    {ε : ℝ} (hε : 0 < ε) (hf : ∀ y, ε ≤ f y) {t : ℝ} (ht : 0 ≤ t) :
    specialSemiflowSubtype T hε hf t = specialSemiflowRestrict T hε hf ht := by
  classical funext p; rw [specialSemiflowSubtype_def]; exact dite_eq_left ht

private lemma measure_inter_specialPhaseSpace_of_compl_null {f : X → ℝ} {ν : Measure (X × ℝ)}
    (hν : ν (specialPhaseSpace f)ᶜ = 0) (E : Set (X × ℝ)) : ν (specialPhaseSpace f ∩ E) = ν E :=
  le_antisymm (measure_mono inter_subset_right) <|
    ((measure_mono (show E ⊆ specialPhaseSpace f ∩ E ∪ (specialPhaseSpace f)ᶜ from fun p hp ↦ by
      by_cases h : p ∈ specialPhaseSpace f; exacts [Or.inl ⟨h, hp⟩, Or.inr h])).trans
      (measure_union_le _ _)).trans_eq (by rw [hν, add_zero])

private noncomputable def ambientToSpecialPhaseMeasureEquiv {T : X → X} (hT : Measurable T)
    {f : X → ℝ} (hf : Measurable f) {ε : ℝ} (hε : 0 < ε) (hf_lo : ∀ x, ε ≤ f x) :
    {ν : Measure (X × ℝ) // IsProbabilityMeasure ν ∧ ν (specialPhaseSpace f)ᶜ = 0 ∧
      ∀ t : ℝ, 0 ≤ t → MeasurePreserving (specialSemiflow T f t) ν ν} ≃
    {ρ : Measure (SpecialPhaseSubtype f) // IsProbabilityMeasure ρ ∧
      ∀ t : ℝ, 0 ≤ t → MeasurePreserving (specialSemiflowSubtype T hε hf_lo t) ρ ρ} where
  toFun ν := ⟨ν.1.comap (Subtype.val : SpecialPhaseSubtype f → X × ℝ), by
    have := ν.2.1; have hS := measurableSet_specialPhaseSpace hf
    have hemb := MeasurableEmbedding.subtype_coe hS; refine ⟨⟨by
      rw [hemb.comap_apply, image_univ, Subtype.range_coe_subtype, ofPred_mem_eq]
      have h1 := measure_add_measure_compl (μ := ν.1) hS
      rwa [ν.2.2.1, add_zero, measure_univ] at h1⟩, fun t ht ↦ ?_⟩
    rw [specialSemiflowSubtype_of_nonneg T hε hf_lo ht]
    have hm := measurable_specialSemiflowRestrict hT hf hε hf_lo ht
    refine ⟨hm, Measure.ext fun A hA ↦ ?_⟩
    rw [Measure.map_apply hm hA, hemb.comap_apply, hemb.comap_apply,
      image_val_preimage_specialSemiflowRestrict T hε hf_lo ht A,
      measure_inter_specialPhaseSpace_of_compl_null ν.2.2.1,
      (ν.2.2.2 t ht).measure_preimage (hemb.measurableSet_image.mpr hA).nullMeasurableSet]⟩
  invFun ρ := ⟨ρ.1.map (Subtype.val : SpecialPhaseSubtype f → X × ℝ), by
    have := ρ.2.1; have hS := measurableSet_specialPhaseSpace hf
    refine ⟨(Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr ρ.2.1,
      by rw [Measure.map_apply measurable_subtype_coe hS.compl,
        show (Subtype.val : SpecialPhaseSubtype f → X × ℝ) ⁻¹' (specialPhaseSpace f)ᶜ = ∅ by
          ext p; exact ⟨fun hp ↦ hp p.2, False.elim⟩, measure_empty], fun t ht ↦ ?_⟩
    have hmp_sub := ρ.2.2 t ht; rw [specialSemiflowSubtype_of_nonneg T hε hf_lo ht] at hmp_sub
    exact MeasurePreserving.of_semiconj ⟨measurable_subtype_coe, rfl⟩ hmp_sub (fun _ ↦ rfl)
      (measurable_specialSemiflow hT hf hε hf_lo t)⟩
  left_inv ν := Subtype.ext <| by
    dsimp only; have hemb := MeasurableEmbedding.subtype_coe (measurableSet_specialPhaseSpace hf)
    rw [hemb.map_comap, Subtype.range_coe_subtype, ofPred_mem_eq]; ext E hE
    rw [Measure.restrict_apply hE, inter_comm, measure_inter_specialPhaseSpace_of_compl_null
      ν.2.2.1]
  right_inv ρ := Subtype.ext <| by
    dsimp only; have hemb := MeasurableEmbedding.subtype_coe (measurableSet_specialPhaseSpace hf)
    ext A hA; rw [hemb.comap_apply,
      Measure.map_apply measurable_subtype_coe (hemb.measurableSet_image.mpr hA),
      Subtype.val_injective.preimage_image]

/-- **Subtype invariant-measure bijection** on `SpecialPhaseSubtype f` for bounded roofs. -/
noncomputable def invariantSpecialPhaseMeasureEquiv {T : X → X} (hT : Measurable T) {f : X → ℝ}
    (hf : Measurable f) {ε : ℝ} (hε : 0 < ε) (hf_lo : ∀ x, ε ≤ f x)
    (hf_bdd : ∃ M : ℝ, ∀ x, f x ≤ M) :
    {μ : Measure X // IsProbabilityMeasure μ ∧ MeasurePreserving T μ μ} ≃
      {ρ : Measure (SpecialPhaseSubtype f) // IsProbabilityMeasure ρ ∧
        ∀ t : ℝ, 0 ≤ t → MeasurePreserving (specialSemiflowSubtype T hε hf_lo t) ρ ρ} :=
  (invariantSuspensionMeasureEquivOfBounded hT hf ⟨ε, hε, hf_lo⟩ hf_bdd).trans
    (ambientToSpecialPhaseMeasureEquiv hT hf hε hf_lo)

@[simp, grind =] theorem coe_invariantSpecialPhaseMeasureEquiv_apply {T : X → X}
    (hT : Measurable T) {f : X → ℝ} (hf : Measurable f) {ε : ℝ} (hε : 0 < ε)
    (hf_lo : ∀ x, ε ≤ f x) (hf_bdd : ∃ M : ℝ, ∀ x, f x ≤ M)
    (μ : {μ : Measure X // IsProbabilityMeasure μ ∧ MeasurePreserving T μ μ}) :
    (invariantSpecialPhaseMeasureEquiv hT hf hε hf_lo hf_bdd μ :
      Measure (SpecialPhaseSubtype f)) = (suspensionMeasure μ.1 f).comap Subtype.val := by rfl

/-- **Unique ergodicity equivalence for special semiflows** with bounded positive roof `f`. -/
theorem isUniquelyErgodic_iff_isUniquelyErgodicSemiflow_specialSemiflowSubtype {T : X → X}
    (hT : Measurable T) {f : X → ℝ} (hf : Measurable f) {ε : ℝ} (hε : 0 < ε)
    (hf_lo : ∀ x, ε ≤ f x) (hf_bdd : ∃ M : ℝ, ∀ x, f x ≤ M) :
    IsUniquelyErgodic T ↔ IsUniquelyErgodicSemiflow (specialSemiflowSubtype T hε hf_lo) := by
  rw [isUniquelyErgodic_iff, isUniquelyErgodicSemiflow_iff]; exact (existsUnique_congr fun _ ↦
    and_comm).trans (existsUnique_iff_of_equiv
      (invariantSpecialPhaseMeasureEquiv hT hf hε hf_lo hf_bdd))

/-- Explicit `specialSemiflowRestrict` form of unique ergodicity transfer for bounded roofs. -/
theorem isUniquelyErgodic_iff_existsUnique_specialSemiflowRestrict {T : X → X}
    (hT : Measurable T) {f : X → ℝ} (hf : Measurable f) {ε : ℝ} (hε : 0 < ε)
    (hf_lo : ∀ x, ε ≤ f x) (hf_bdd : ∃ M : ℝ, ∀ x, f x ≤ M) :
    IsUniquelyErgodic T ↔ ∃! ρ : Measure (SpecialPhaseSubtype f), IsProbabilityMeasure ρ ∧
      ∀ (t : ℝ) (ht : 0 ≤ t), MeasurePreserving (specialSemiflowRestrict T hε hf_lo ht) ρ ρ := by
  rw [isUniquelyErgodic_iff_isUniquelyErgodicSemiflow_specialSemiflowSubtype hT hf hε hf_lo
    hf_bdd, isUniquelyErgodicSemiflow_iff]
  exact existsUnique_congr fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun t ↦
    ⟨fun h ht ↦ by simpa [specialSemiflowSubtype_of_nonneg T hε hf_lo ht] using h ht,
      fun h ht ↦ by simpa [specialSemiflowSubtype_of_nonneg T hε hf_lo ht] using h ht⟩
end SemiflowBijection
end Dynamics
/-! ### Continuous-Roof Topological Suspension Spaces, Flows, and Regular Invariant Measures -/
namespace Homeomorph
section SuspensionRoof
variable {X : Type*} [TopologicalSpace X]
private lemma zpow_natCast_apply (T : X ≃ₜ X) (n : ℕ) (x : X) : (T ^ (n : ℤ)) x = T^[n] x := by
  induction n with | zero => simp | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, add_comm (n : ℤ) 1, zpow_add, zpow_one,
      Homeomorph.mul_apply, ih, Function.iterate_succ_apply']

/-- Two-sided Birkhoff sum `S_k f x` for `k : ℤ` along `T : X ≃ₜ X`. -/
noncomputable def birkhoffSumInt (T : X ≃ₜ X) (f : X → ℝ) (k : ℤ) (x : X) : ℝ :=
  if 0 ≤ k then birkhoffSum T f k.toNat x
  else -∑ j ∈ Finset.range (-k).toNat, f ((T ^ (-((j : ℤ) + 1))) x)

theorem birkhoffSumInt_def (T : X ≃ₜ X) (f : X → ℝ) (k : ℤ) (x : X) :
    T.birkhoffSumInt f k x = if 0 ≤ k then birkhoffSum T f k.toNat x
      else -∑ j ∈ Finset.range (-k).toNat, f ((T ^ (-((j : ℤ) + 1))) x) := by rfl

@[simp, grind =] theorem birkhoffSumInt_zero (T : X ≃ₜ X) (f : X → ℝ) (x : X) :
    T.birkhoffSumInt f 0 x = 0 := by simp [birkhoffSumInt_def]

@[simp, grind =] theorem birkhoffSumInt_natCast (T : X ≃ₜ X) (f : X → ℝ) (n : ℕ) (x : X) :
    T.birkhoffSumInt f (n : ℤ) x = birkhoffSum T f n x := by simp [birkhoffSumInt_def]

@[simp, grind =] theorem birkhoffSumInt_one (T : X ≃ₜ X) (f : X → ℝ) (x : X) :
    T.birkhoffSumInt f 1 x = f x := by
  simpa [birkhoffSum_one_apply] using T.birkhoffSumInt_natCast f 1 x

theorem birkhoffSumInt_add_one (T : X ≃ₜ X) (f : X → ℝ) (k : ℤ) (x : X) :
    T.birkhoffSumInt f (k + 1) x = T.birkhoffSumInt f k x + f ((T ^ k) x) := by
  simp only [birkhoffSumInt_def]; by_cases hk : 0 ≤ k
  · simp only [hk, show 0 ≤ k + 1 by omega, ↓reduceIte, show (k + 1).toNat = k.toNat + 1 by omega,
      birkhoffSum_succ_apply, ← T.zpow_natCast_apply k.toNat x, Int.toNat_of_nonneg hk]
  · by_cases hk1 : k = -1; · subst hk1; simp
    simp only [show ¬ 0 ≤ k by omega, show ¬ 0 ≤ k + 1 by omega, ↓reduceIte,
      show (-k).toNat = (-(k + 1)).toNat + 1 by omega, Finset.sum_range_succ,
      show -((((-(k + 1)).toNat : ℤ) + 1)) = k by omega]; ring

/-- Two-sided additive cocycle identity `S_{k₁ + k₂} f x = S_{k₁} f x + S_{k₂} f (T^{k₁} x)`. -/
theorem birkhoffSumInt_add (T : X ≃ₜ X) (f : X → ℝ) (k₁ k₂ : ℤ) (x : X) :
    T.birkhoffSumInt f (k₁ + k₂) x =
      T.birkhoffSumInt f k₁ x + T.birkhoffSumInt f k₂ ((T ^ k₁) x) := by
  induction k₂ using Int.induction_on with
  | zero => simp
  | succ n ih => rw [← add_assoc, birkhoffSumInt_add_one, ih, birkhoffSumInt_add_one,
      add_comm k₁ (n : ℤ), zpow_add, Homeomorph.mul_apply]; ring
  | pred n ih =>
    have h1 := T.birkhoffSumInt_add_one f (k₁ + (-(n : ℤ) - 1)) x
    have h2 := T.birkhoffSumInt_add_one f (-(n : ℤ) - 1) ((T ^ k₁) x)
    rw [show k₁ + (-(n : ℤ) - 1) + 1 = k₁ + -(n : ℤ) by omega, ih,
      show (T ^ (k₁ + (-(n : ℤ) - 1))) x = (T ^ (-(n : ℤ) - 1)) ((T ^ k₁) x) by
        rw [add_comm k₁, zpow_add, Homeomorph.mul_apply]] at h1
    rw [show -(n : ℤ) - 1 + 1 = -(n : ℤ) by omega] at h2; linarith

theorem birkhoffSumInt_neg (T : X ≃ₜ X) (f : X → ℝ) (k : ℤ) (x : X) :
    T.birkhoffSumInt f (-k) ((T ^ k) x) = -T.birkhoffSumInt f k x := by
  have h := T.birkhoffSumInt_add f k (-k) x
  rw [add_neg_cancel, birkhoffSumInt_zero] at h; linarith

theorem continuous_birkhoffSumInt (T : X ≃ₜ X) (f : C(X, ℝ)) (k : ℤ) :
    Continuous (T.birkhoffSumInt f k) := by
  induction k using Int.induction_on with
  | zero => exact (funext (T.birkhoffSumInt_zero f)) ▸ continuous_const
  | succ n ih =>
    rw [show T.birkhoffSumInt f ((n : ℤ) + 1) =
      fun x ↦ T.birkhoffSumInt f (n : ℤ) x + f ((T ^ (n : ℤ)) x) from
        funext (T.birkhoffSumInt_add_one f (n : ℤ))]
    exact ih.add (f.continuous.comp (T ^ (n : ℤ)).continuous)
  | pred n ih =>
    rw [show T.birkhoffSumInt f (-(n : ℤ) - 1) =
      fun x ↦ T.birkhoffSumInt f (-(n : ℤ)) x - f ((T ^ (-(n : ℤ) - 1)) x) from funext fun x ↦ by
        have h := T.birkhoffSumInt_add_one f (-(n : ℤ) - 1) x
        rw [show -(n : ℤ) - 1 + 1 = -(n : ℤ) by omega] at h; linarith]
    exact ih.sub (f.continuous.comp (T ^ (-(n : ℤ) - 1)).continuous)

private lemma zsmul_le_birkhoffSumInt_of_nonneg (T : X ≃ₜ X) {f : X → ℝ} {ε : ℝ}
    (hf_lo : ∀ y, ε ≤ f y) {k : ℤ} (hk : 0 ≤ k) (x : X) :
    (k : ℝ) * ε ≤ T.birkhoffSumInt f k x := by
  rw [(Int.toNat_of_nonneg hk).symm, birkhoffSumInt_natCast, Int.cast_natCast]
  exact Dynamics.nsmul_le_birkhoffSum_of_pos T hf_lo k.toNat x

private lemma birkhoffSumInt_le_zsmul_of_nonpos (T : X ≃ₜ X) {f : X → ℝ} {ε : ℝ}
    (hf_lo : ∀ y, ε ≤ f y) {k : ℤ} (hk : k ≤ 0) (x : X) :
    T.birkhoffSumInt f k x ≤ (k : ℝ) * ε := by
  have h1 := T.zsmul_le_birkhoffSumInt_of_nonneg hf_lo (neg_nonneg.mpr hk) ((T ^ k) x)
  rw [birkhoffSumInt_neg, Int.cast_neg] at h1; linarith

private lemma abs_zsmul_le_abs_birkhoffSumInt (T : X ≃ₜ X) {f : X → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hf_lo : ∀ y, ε ≤ f y) (k : ℤ) (x : X) : |(k : ℝ)| * ε ≤ |T.birkhoffSumInt f k x| := by
  rcases le_or_gt 0 k with hk | hk
  · have h1 := T.zsmul_le_birkhoffSumInt_of_nonneg hf_lo hk x
    have hnn : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    rwa [abs_of_nonneg hnn, abs_of_nonneg ((mul_nonneg hnn hε.le).trans h1)]
  · have h1 := T.birkhoffSumInt_le_zsmul_of_nonpos hf_lo hk.le x
    have hnp : (k : ℝ) ≤ 0 := by exact_mod_cast hk.le
    rw [abs_of_nonpos hnp, abs_of_nonpos (h1.trans (mul_nonpos_of_nonpos_of_nonneg hnp hε.le))]
    linarith

private lemma monotone_birkhoffSumInt (T : X ≃ₜ X) {f : X → ℝ} (hf₀ : ∀ y, 0 ≤ f y) (x : X) :
    Monotone (fun k : ℤ ↦ T.birkhoffSumInt f k x) :=
  monotone_int_of_le_succ fun k ↦ by rw [birkhoffSumInt_add_one]; linarith [hf₀ ((T ^ k) x)]

/-- The suspension equivalence relation on `X × ℝ` generated by `(x, t + f x) ~ (T x, t)`. -/
def suspensionRoofSetoid (T : X ≃ₜ X) (f : C(X, ℝ)) : Setoid (X × ℝ) where
  r p q := ∃ k : ℤ, q.1 = (T ^ k) p.1 ∧ q.2 = p.2 - T.birkhoffSumInt f k p.1
  iseqv := ⟨fun _ ↦ ⟨0, by simp⟩,
    fun ⟨k, hk1, hk2⟩ ↦ ⟨-k, by rw [hk1, ← Homeomorph.mul_apply, ← zpow_add, neg_add_cancel,
        zpow_zero, Homeomorph.one_apply], by rw [hk1, hk2, T.birkhoffSumInt_neg f k]; ring⟩,
    fun ⟨k₁, h1, h2⟩ ⟨k₂, h3, h4⟩ ↦ ⟨k₁ + k₂,
      by rw [h3, h1, ← Homeomorph.mul_apply, ← zpow_add, add_comm],
      by rw [h4, h2, h1, T.birkhoffSumInt_add f k₁ k₂]; ring⟩⟩

theorem suspensionRoofSetoid_rel_iff {T : X ≃ₜ X} {f : C(X, ℝ)} {p q : X × ℝ} :
    T.suspensionRoofSetoid f p q ↔
      ∃ k : ℤ, q.1 = (T ^ k) p.1 ∧ q.2 = p.2 - T.birkhoffSumInt f k p.1 := by rfl

/-- The continuous-roof topological suspension space `(X × ℝ) / ~_{T, f}`. -/
@[expose] def SuspensionRoofSpace (T : X ≃ₜ X) (f : C(X, ℝ)) : Type _ :=
  Quotient (T.suspensionRoofSetoid f)

instance instTopologicalSpaceSuspensionRoofSpace (T : X ≃ₜ X) (f : C(X, ℝ)) :
    TopologicalSpace (T.SuspensionRoofSpace f) := instTopologicalSpaceQuotient

instance instMeasurableSpaceSuspensionRoofSpace (T : X ≃ₜ X) (f : C(X, ℝ)) :
    MeasurableSpace (T.SuspensionRoofSpace f) := borel (T.SuspensionRoofSpace f)

instance instBorelSpaceSuspensionRoofSpace (T : X ≃ₜ X) (f : C(X, ℝ)) :
    BorelSpace (T.SuspensionRoofSpace f) := ⟨rfl⟩

/-- Canonical quotient map `X → ℝ → T.SuspensionRoofSpace f` sending `(x, t)` to `[x, t]`. -/
@[expose] def suspensionRoofMk (T : X ≃ₜ X) (f : C(X, ℝ)) (x : X) (t : ℝ) :
    T.SuspensionRoofSpace f := Quotient.mk (T.suspensionRoofSetoid f) (x, t)

/-- Uncurried quotient projection `X × ℝ → T.SuspensionRoofSpace f`. -/
@[expose] def suspensionRoofProj (T : X ≃ₜ X) (f : C(X, ℝ)) (p : X × ℝ) :
    T.SuspensionRoofSpace f := T.suspensionRoofMk f p.1 p.2

theorem suspensionRoofProj_def (T : X ≃ₜ X) (f : C(X, ℝ)) (p : X × ℝ) :
    T.suspensionRoofProj f p = T.suspensionRoofMk f p.1 p.2 := by rfl

@[simp, grind =] theorem suspensionRoofProj_mk (T : X ≃ₜ X) (f : C(X, ℝ)) (x : X) (t : ℝ) :
    T.suspensionRoofProj f (x, t) = T.suspensionRoofMk f x t := by rfl

theorem continuous_suspensionRoofProj (T : X ≃ₜ X) (f : C(X, ℝ)) :
    Continuous (T.suspensionRoofProj f) := continuous_quotient_mk'

theorem surjective_suspensionRoofProj (T : X ≃ₜ X) (f : C(X, ℝ)) :
    Surjective (T.suspensionRoofProj f) := Quotient.mk_surjective

theorem suspensionRoofMk_eq_iff {T : X ≃ₜ X} {f : C(X, ℝ)} {x₁ x₂ : X} {t₁ t₂ : ℝ} :
    T.suspensionRoofMk f x₁ t₁ = T.suspensionRoofMk f x₂ t₂ ↔
      ∃ k : ℤ, x₂ = (T ^ k) x₁ ∧ t₂ = t₁ - T.birkhoffSumInt f k x₁ := Quotient.eq

theorem suspensionRoofMk_add_birkhoffSumInt (T : X ≃ₜ X) (f : C(X, ℝ)) (x : X) (t : ℝ) (k : ℤ) :
    T.suspensionRoofMk f x (t + T.birkhoffSumInt f k x) = T.suspensionRoofMk f ((T ^ k) x) t :=
  suspensionRoofMk_eq_iff.mpr ⟨k, rfl, by ring⟩

@[simp, grind =] theorem suspensionRoofMk_add_roof (T : X ≃ₜ X) (f : C(X, ℝ)) (x : X) (t : ℝ) :
    T.suspensionRoofMk f x (t + f x) = T.suspensionRoofMk f (T x) t := by
  simpa using T.suspensionRoofMk_add_birkhoffSumInt f x t 1

theorem existsUnique_rep_specialPhaseSpace (T : X ≃ₜ X) {f : C(X, ℝ)} {ε : ℝ} (hε : 0 < ε)
    (hf_lo : ∀ x, ε ≤ f x) (z : T.SuspensionRoofSpace f) :
    ∃! p : X × ℝ, p ∈ Dynamics.specialPhaseSpace f ∧ T.suspensionRoofMk f p.1 p.2 = z := by
  have hf₀ : ∀ y, 0 ≤ f y := fun y ↦ hε.le.trans (hf_lo y)
  obtain ⟨⟨x, t⟩, rfl⟩ := T.surjective_suspensionRoofProj f z
  obtain ⟨M, hM⟩ := exists_nat_gt (|t| / ε); let klo : ℤ := -(M : ℤ) - 1
  have hklo_le : T.birkhoffSumInt f klo x ≤ t := by
    have h1 := T.birkhoffSumInt_le_zsmul_of_nonpos hf_lo (by omega : klo ≤ 0) x
    have h2 : |t| < (M : ℝ) * ε := (div_lt_iff₀ hε).mp hM
    have h3 : (klo : ℝ) * ε < -|t| := by
      simp only [klo, Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one]; nlinarith
    linarith [neg_abs_le t]
  let m : ℕ := Dynamics.lapCount T f ((T ^ klo) x) (t - T.birkhoffSumInt f klo x)
  obtain ⟨hm_lo, hm_hi⟩ := (Dynamics.lapCount_eq_iff_birkhoffSum_bounds T hε hf_lo ((T ^ klo) x)
    (sub_nonneg.mpr hklo_le) m).mp rfl; let k : ℤ := klo + (m : ℤ)
  have hk_lo : T.birkhoffSumInt f k x ≤ t := by
    rw [T.birkhoffSumInt_add f klo (m : ℤ) x, T.birkhoffSumInt_natCast]; linarith
  have hk_hi : t < T.birkhoffSumInt f k x + f ((T ^ k) x) := by
    have hstep := T.birkhoffSumInt_add f klo ((m + 1 : ℕ) : ℤ) x
    rw [T.birkhoffSumInt_natCast, show klo + ((m + 1 : ℕ) : ℤ) = k + 1 by omega,
      T.birkhoffSumInt_add_one] at hstep; linarith
  refine ⟨((T ^ k) x, t - T.birkhoffSumInt f k x), ⟨⟨by linarith, by linarith⟩,
    (suspensionRoofMk_eq_iff.mpr ⟨k, rfl, rfl⟩).symm⟩, fun ⟨y, u⟩ ⟨⟨hu0, huf⟩, hy⟩ ↦ ?_⟩
  obtain ⟨d, hd1, hd2⟩ :=
    suspensionRoofMk_eq_iff.mp (hy.trans (suspensionRoofMk_eq_iff.mpr ⟨k, rfl, rfl⟩))
  have hd0 : d = 0 := by
    rcases lt_trichotomy d 0 with hlt | rfl | hgt
    · have hle := T.monotone_birkhoffSumInt hf₀ y (show d + 1 ≤ 0 by omega)
      dsimp only at hle; rw [birkhoffSumInt_zero, birkhoffSumInt_add_one, ← hd1] at hle; linarith
    · rfl
    · have hle := T.monotone_birkhoffSumInt hf₀ y (show 1 ≤ d by omega)
      dsimp only at hle; rw [birkhoffSumInt_one] at hle; linarith
  subst hd0; ext <;> [simpa using hd1.symm; simpa using hd2.symm]

private noncomputable def suspensionRoofActHomeo (T : X ≃ₜ X) (f : C(X, ℝ)) (k : ℤ) :
    X × ℝ ≃ₜ X × ℝ where
  toFun p := ((T ^ k) p.1, p.2 - T.birkhoffSumInt f k p.1)
  invFun q := ((T ^ (-k)) q.1, q.2 - T.birkhoffSumInt f (-k) q.1)
  left_inv p := Prod.ext (by dsimp only; rw [← Homeomorph.mul_apply, ← zpow_add, neg_add_cancel,
    zpow_zero, Homeomorph.one_apply]) (by dsimp only; rw [T.birkhoffSumInt_neg f k p.1]; ring)
  right_inv q := Prod.ext (by dsimp only; rw [← Homeomorph.mul_apply, ← zpow_add, add_neg_cancel,
    zpow_zero, Homeomorph.one_apply])
    (by dsimp only; have h := T.birkhoffSumInt_neg f (-k) q.1; rw [neg_neg] at h; rw [h]; ring)
  continuous_toFun := ((T ^ k).continuous.comp continuous_fst).prodMk
    (continuous_snd.sub ((T.continuous_birkhoffSumInt f k).comp continuous_fst))
  continuous_invFun := ((T ^ (-k)).continuous.comp continuous_fst).prodMk
    (continuous_snd.sub ((T.continuous_birkhoffSumInt f (-k)).comp continuous_fst))

theorem isOpenMap_suspensionRoofProj (T : X ≃ₜ X) (f : C(X, ℝ)) :
    IsOpenMap (T.suspensionRoofProj f) := fun W hW ↦ by
  have hpre : T.suspensionRoofProj f ⁻¹' (T.suspensionRoofProj f '' W) =
      ⋃ k : ℤ, suspensionRoofActHomeo T f k '' W := by
    ext ⟨x₂, t₂⟩; simp only [mem_preimage, mem_image, mem_iUnion, Prod.exists]
    refine ⟨fun ⟨x₁, t₁, hmem, heq⟩ ↦ ?_, fun ⟨k, x₁, t₁, hmem, h⟩ ↦ ⟨x₁, t₁, hmem,
      suspensionRoofMk_eq_iff.mpr ⟨k, (congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩⟩⟩
    obtain ⟨k, rfl, rfl⟩ := suspensionRoofMk_eq_iff.mp heq; exact ⟨k, x₁, t₁, hmem, rfl⟩
  change IsOpen (T.suspensionRoofProj f ⁻¹' (T.suspensionRoofProj f '' W)); rw [hpre]
  exact isOpen_iUnion fun k ↦ (suspensionRoofActHomeo T f k).isOpenMap W hW

private lemma isOpenEmbedding_suspensionRoofSlice (T : X ≃ₜ X) {f : C(X, ℝ)} {ε : ℝ}
    (hε : 0 < ε) (hf_lo : ∀ x, ε ≤ f x) (r : ℝ) : Topology.IsOpenEmbedding
      (fun p : ((univ : Set X) ×ˢ Ioo r (r + ε)) ↦ T.suspensionRoofProj f p.1) := by
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    ((T.continuous_suspensionRoofProj f).comp continuous_subtype_val) ?_
    ((T.isOpenMap_suspensionRoofProj f).comp (isOpen_univ.prod isOpen_Ioo).isOpenMap_subtype_val)
  rintro ⟨⟨x₁, t₁⟩, _, ht₁⟩ ⟨⟨x₂, t₂⟩, _, ht₂⟩ heq
  obtain ⟨k, hk1, hk2⟩ := suspensionRoofMk_eq_iff.mp heq; have hk0 : k = 0 := by
    by_contra hk_ne; have hk_abs : (1 : ℝ) ≤ |(k : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk_ne
    have hge := (by nlinarith : ε ≤ |(k : ℝ)| * ε).trans
      (T.abs_zsmul_le_abs_birkhoffSumInt hε hf_lo k x₁)
    have hlt : |T.birkhoffSumInt f k x₁| < ε := by
      rw [show T.birkhoffSumInt f k x₁ = t₁ - t₂ by linarith]
      exact abs_lt.mpr ⟨by linarith [ht₁.1, ht₂.2], by linarith [ht₁.2, ht₂.1]⟩
    linarith
  subst hk0; ext <;> [simpa using hk1.symm; simpa using hk2.symm]

private lemma exists_pos_roof_bounds [CompactSpace X] {f : C(X, ℝ)} (hf : ∀ x, 0 < f x) :
    ∃ ε M : ℝ, 0 < ε ∧ 0 ≤ M ∧ (∀ x, ε ≤ f x) ∧ ∀ x, f x ≤ M := by
  rcases isEmpty_or_nonempty X with hE | _
  · exact ⟨1, 1, zero_lt_one, zero_le_one, fun x ↦ hE.elim x, fun x ↦ hE.elim x⟩
  · obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty f.continuous.continuousOn
    obtain ⟨x₁, -, hx₁⟩ := isCompact_univ.exists_isMaxOn univ_nonempty f.continuous.continuousOn
    exact ⟨f x₀, f x₁, hf x₀, (hf x₁).le, fun x ↦ hx₀ (mem_univ x), fun x ↦ hx₁ (mem_univ x)⟩

theorem compactSpace_suspensionRoofSpace [CompactSpace X] (T : X ≃ₜ X) {f : C(X, ℝ)}
    (hf : ∀ x, 0 < f x) : CompactSpace (T.SuspensionRoofSpace f) := by
  obtain ⟨ε, M, hε, _, hf_lo, hf_hi⟩ := exists_pos_roof_bounds hf
  refine ⟨Subset.antisymm (subset_univ _) (fun z _ ↦ ?_) ▸
    (isCompact_univ.prod (isCompact_Icc (a := (0 : ℝ)) (b := M))).image
      (T.continuous_suspensionRoofProj f)⟩
  obtain ⟨⟨x, u⟩, ⟨⟨hu0, huf⟩, rfl⟩, _⟩ := T.existsUnique_rep_specialPhaseSpace hε hf_lo z
  exact ⟨(x, u), ⟨trivial, hu0, huf.le.trans (hf_hi x)⟩, rfl⟩

instance instCompactSpaceSuspensionRoofSpace [CompactSpace X] (T : X ≃ₜ X) (f : C(X, ℝ))
    [Fact (∀ x, 0 < f x)] : CompactSpace (T.SuspensionRoofSpace f) :=
  T.compactSpace_suspensionRoofSpace Fact.out

theorem t2Space_suspensionRoofSpace_of_le [T2Space X] (T : X ≃ₜ X) {f : C(X, ℝ)} {ε : ℝ}
    (hε : 0 < ε) (hf_lo : ∀ x, ε ≤ f x) : T2Space (T.SuspensionRoofSpace f) := by
  refine ⟨fun z₁ z₂ hne ↦ ?_⟩; obtain ⟨p₁, rfl⟩ := T.surjective_suspensionRoofProj f z₁
  obtain ⟨p₂, rfl⟩ := T.surjective_suspensionRoofProj f z₂
  let N : ℕ := ⌈(|p₁.2 - p₂.2| + 2 * ε) / ε⌉₊; let F : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  choose A B hAo hBo hp₁A hp₂B hAB using fun k : ℤ ↦
    t2_separation (x := suspensionRoofActHomeo T f k p₁) (y := p₂) fun heq ↦ hne <|
      suspensionRoofMk_eq_iff.mpr ⟨k, (congrArg Prod.fst heq).symm, (congrArg Prod.snd heq).symm⟩
  let W₁ : Set (X × ℝ) := (univ ×ˢ Ioo (p₁.2 - ε / 3) (p₁.2 + ε / 3)) ∩
    ⋂ k ∈ F, suspensionRoofActHomeo T f k ⁻¹' A k
  let W₂ : Set (X × ℝ) := (univ ×ˢ Ioo (p₂.2 - ε / 3) (p₂.2 + ε / 3)) ∩ ⋂ k ∈ F, B k
  refine ⟨T.suspensionRoofProj f '' W₁, T.suspensionRoofProj f '' W₂,
    T.isOpenMap_suspensionRoofProj f W₁ ((isOpen_univ.prod isOpen_Ioo).inter <|
      isOpen_biInter_finset fun k _ ↦ (hAo k).preimage (suspensionRoofActHomeo T f k).continuous),
    T.isOpenMap_suspensionRoofProj f W₂ ((isOpen_univ.prod isOpen_Ioo).inter <|
      isOpen_biInter_finset fun k _ ↦ hBo k),
    ⟨p₁, ⟨⟨trivial, by linarith, by linarith⟩, mem_iInter₂.mpr fun k _ ↦ hp₁A k⟩, rfl⟩,
    ⟨p₂, ⟨⟨trivial, by linarith, by linarith⟩, mem_iInter₂.mpr fun k _ ↦ hp₂B k⟩, rfl⟩,
    disjoint_left.mpr ?_⟩
  rintro _ ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, heq⟩
  obtain ⟨k, hk1, hk2⟩ := suspensionRoofMk_eq_iff.mp heq.symm; by_cases hkF : k ∈ F
  · exact disjoint_left.mp (hAB k) ((mem_iInter₂.mp hu₁.2) k hkF)
      ((Prod.ext hk1.symm hk2.symm : suspensionRoofActHomeo T f k u₁ = u₂) ▸
        (mem_iInter₂.mp hu₂.2) k hkF)
  · have hk_int : (N + 1 : ℤ) ≤ |k| := by
      simp only [F, Finset.mem_Icc, not_and_or] at hkF
      rcases hkF with _ | _ <;> [rw [abs_of_neg (by omega)]; rw [abs_of_pos (by omega)]] <;> omega
    have hk_ge : ((N : ℝ) + 1) * ε ≤ |T.birkhoffSumInt f k u₁.1| :=
      (mul_le_mul_of_nonneg_right (by rw [← Int.cast_abs]; exact_mod_cast hk_int) hε.le).trans
        (T.abs_zsmul_le_abs_birkhoffSumInt hε hf_lo k u₁.1)
    have hceil : |p₁.2 - p₂.2| + 2 * ε ≤ (N : ℝ) * ε := (div_le_iff₀ hε).mp (Nat.le_ceil _)
    have hu₁_bd : |u₁.2 - p₁.2| < ε / 3 := abs_lt.mpr
      ⟨by linarith [hu₁.1.2.1], by linarith [hu₁.1.2.2]⟩
    have hu₂_bd : |p₂.2 - u₂.2| < ε / 3 := abs_lt.mpr
      ⟨by linarith [hu₂.1.2.2], by linarith [hu₂.1.2.1]⟩
    have htri1 := abs_add_le ((u₁.2 - p₁.2) + (p₁.2 - p₂.2)) (p₂.2 - u₂.2)
    have htri2 := abs_add_le (u₁.2 - p₁.2) (p₁.2 - p₂.2)
    rw [← show T.birkhoffSumInt f k u₁.1 = (u₁.2 - p₁.2) + (p₁.2 - p₂.2) + (p₂.2 - u₂.2) by
      linarith [hk2]] at htri1; linarith

theorem t2Space_suspensionRoofSpace [CompactSpace X] [T2Space X] (T : X ≃ₜ X) {f : C(X, ℝ)}
    (hf : ∀ x, 0 < f x) : T2Space (T.SuspensionRoofSpace f) :=
  let ⟨_, _, hε, _, hf_lo, _⟩ := exists_pos_roof_bounds hf
  T.t2Space_suspensionRoofSpace_of_le hε hf_lo

instance instT2SpaceSuspensionRoofSpace [CompactSpace X] [T2Space X] (T : X ≃ₜ X) (f : C(X, ℝ))
    [Fact (∀ x, 0 < f x)] : T2Space (T.SuspensionRoofSpace f) :=
  T.t2Space_suspensionRoofSpace Fact.out

/-- The continuous unit-speed suspension flow on `Homeomorph.SuspensionRoofSpace T f`. -/
noncomputable def suspensionRoofFlow (T : X ≃ₜ X) (f : C(X, ℝ)) :
    _root_.Flow ℝ (T.SuspensionRoofSpace f) where
  toFun s := Quotient.lift (fun p ↦ T.suspensionRoofMk f p.1 (p.2 + s)) fun _ _ hp ↦
    let ⟨k, hk1, hk2⟩ := suspensionRoofSetoid_rel_iff.mp hp
    suspensionRoofMk_eq_iff.mpr ⟨k, hk1, by linarith⟩
  cont' := let hq : IsOpenQuotientMap (T.suspensionRoofProj f) :=
      ⟨T.surjective_suspensionRoofProj f, T.continuous_suspensionRoofProj f,
        T.isOpenMap_suspensionRoofProj f⟩
    (IsOpenQuotientMap.id.prodMap hq).continuous_comp_iff.mp <|
      (T.continuous_suspensionRoofProj f).comp ((continuous_fst.comp continuous_snd).prodMk
        ((continuous_snd.comp continuous_snd).add continuous_fst))
  map_add' s₁ s₂ z := by
    obtain ⟨⟨x, t⟩, rfl⟩ := T.surjective_suspensionRoofProj f z
    exact congrArg (T.suspensionRoofMk f x) (by ring : t + (s₁ + s₂) = t + s₂ + s₁)
  map_zero' z := by
    obtain ⟨⟨x, t⟩, rfl⟩ := T.surjective_suspensionRoofProj f z
    exact congrArg (T.suspensionRoofMk f x) (add_zero t)

theorem suspensionRoofFlow_def (T : X ≃ₜ X) (f : C(X, ℝ)) (s : ℝ) :
    T.suspensionRoofFlow f s = Quotient.lift (fun p ↦ T.suspensionRoofMk f p.1 (p.2 + s))
      (fun _ _ hp ↦ let ⟨k, hk1, hk2⟩ := suspensionRoofSetoid_rel_iff.mp hp
        suspensionRoofMk_eq_iff.mpr ⟨k, hk1, by linarith⟩) := by rfl

@[simp, grind =] theorem suspensionRoofFlow_suspensionRoofMk (T : X ≃ₜ X) (f : C(X, ℝ)) (s : ℝ)
    (x : X) (t : ℝ) :
    T.suspensionRoofFlow f s (T.suspensionRoofMk f x t) = T.suspensionRoofMk f x (t + s) := by rfl

@[simp, grind =] theorem suspensionRoofFlow_zero (T : X ≃ₜ X) (f : C(X, ℝ))
    (z : T.SuspensionRoofSpace f) :
    T.suspensionRoofFlow f 0 z = z := (T.suspensionRoofFlow f).map_zero' z

@[simp, grind =] theorem suspensionRoofFlow_add (T : X ≃ₜ X) (f : C(X, ℝ)) (s₁ s₂ : ℝ)
    (z : T.SuspensionRoofSpace f) : T.suspensionRoofFlow f (s₁ + s₂) z =
      T.suspensionRoofFlow f s₁ (T.suspensionRoofFlow f s₂ z) :=
  (T.suspensionRoofFlow f).map_add s₁ s₂ z

theorem continuous_suspensionRoofFlow (T : X ≃ₜ X) (f : C(X, ℝ)) :
    Continuous (Function.uncurry (T.suspensionRoofFlow f)) :=
  (T.suspensionRoofFlow f).continuous continuous_fst continuous_snd

theorem suspensionRoofFlow_roof_zero (T : X ≃ₜ X) (f : C(X, ℝ)) (x : X) :
    T.suspensionRoofFlow f (f x) (T.suspensionRoofMk f x 0) = T.suspensionRoofMk f (T x) 0 := by
  rw [suspensionRoofFlow_suspensionRoofMk, suspensionRoofMk_add_roof]
end SuspensionRoof
section SuspensionRoofMeasureDef
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
/-- Pushforward suspension measure `(suspensionMeasure μ f).map (T.suspensionRoofProj f)`. -/
noncomputable def suspensionRoofMeasure (T : X ≃ₜ X) (f : C(X, ℝ)) (μ : Measure X) :
    Measure (T.SuspensionRoofSpace f) := (suspensionMeasure μ f).map (T.suspensionRoofProj f)

theorem suspensionRoofMeasure_def (T : X ≃ₜ X) (f : C(X, ℝ)) (μ : Measure X) :
    T.suspensionRoofMeasure f μ = (suspensionMeasure μ f).map (T.suspensionRoofProj f) := by rfl
end SuspensionRoofMeasureDef
section SuspensionRoofMeasurableAndRegular
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
private noncomputable def specialPhaseToSuspensionRoofEquiv (T : X ≃ₜ X) {f : C(X, ℝ)} {ε : ℝ}
    (hε : 0 < ε) (hf_lo : ∀ x, ε ≤ f x) :
    Dynamics.SpecialPhaseSubtype f ≃ T.SuspensionRoofSpace f where
  toFun p := T.suspensionRoofProj f p.1
  invFun z := ⟨(T.existsUnique_rep_specialPhaseSpace hε hf_lo z).choose,
    (T.existsUnique_rep_specialPhaseSpace hε hf_lo z).choose_spec.1.1⟩
  left_inv p := Subtype.ext <| (T.existsUnique_rep_specialPhaseSpace hε hf_lo
    (T.suspensionRoofProj f p.1)).unique (T.existsUnique_rep_specialPhaseSpace hε hf_lo
      (T.suspensionRoofProj f p.1)).choose_spec.1 ⟨p.2, rfl⟩
  right_inv z := (T.existsUnique_rep_specialPhaseSpace hε hf_lo z).choose_spec.1.2

/-- **Measurable equivalence between `SpecialPhaseSubtype f` and `SuspensionRoofSpace T f`**. -/
noncomputable def specialPhaseToSuspensionRoofMeasurableEquiv (T : X ≃ₜ X) {f : C(X, ℝ)} {ε : ℝ}
    (hε : 0 < ε) (hf_lo : ∀ x, ε ≤ f x) :
    Dynamics.SpecialPhaseSubtype f ≃ᵐ T.SuspensionRoofSpace f :=
  let e := T.specialPhaseToSuspensionRoofEquiv hε hf_lo
  { toEquiv := e
    measurable_toFun :=
      ((T.continuous_suspensionRoofProj f).comp continuous_subtype_val).measurable
    measurable_invFun := fun S hS ↦ by
      rw [← e.image_eq_preimage_symm]
      have hE : MeasurableSet (Subtype.val '' S : Set (X × ℝ)) := (MeasurableEmbedding.subtype_coe
        (measurableSet_specialPhaseSpace f.continuous.measurable)).measurableSet_image.mpr hS
      let U (r : ℚ) : Set (X × ℝ) := (univ : Set X) ×ˢ Ioo (r : ℝ) ((r : ℝ) + ε)
      have hcov : (⋃ r : ℚ, U r) = univ := by
        ext ⟨_, t⟩; simp only [mem_iUnion, U, mem_prod, mem_univ, true_and, mem_Ioo, iff_true]
        obtain ⟨r, _, hr2⟩ := exists_rat_btwn (sub_lt_self t hε); exact ⟨r, hr2, by linarith⟩
      have himg : e '' S = ⋃ r : ℚ, (fun p : U r ↦ T.suspensionRoofProj f p.1) ''
          ((Subtype.val : U r → X × ℝ) ⁻¹' (Subtype.val '' S)) := by
        ext z; simp only [e, specialPhaseToSuspensionRoofEquiv, mem_image, mem_iUnion,
          Subtype.exists, mem_preimage, exists_prop]; refine ⟨?_, ?_⟩
        · rintro ⟨p, hp, hpS, rfl⟩; obtain ⟨r, hr⟩ := mem_iUnion.mp (hcov.symm ▸ mem_univ p)
          exact ⟨r, p, hr, ⟨p, hp, hpS, rfl⟩, rfl⟩
        · rintro ⟨_, p, _, ⟨q, hq, hqS, rfl⟩, rfl⟩; exact ⟨q, hq, hqS, rfl⟩
      rw [himg]; exact MeasurableSet.iUnion fun r ↦ (T.isOpenEmbedding_suspensionRoofSlice hε
        hf_lo (r : ℝ)).measurableEmbedding.measurableSet_image' (measurable_subtype_coe hE) }

@[simp, grind =] theorem specialPhaseToSuspensionRoofMeasurableEquiv_apply (T : X ≃ₜ X)
    {f : C(X, ℝ)} {ε : ℝ} (hε : 0 < ε) (hf_lo : ∀ x, ε ≤ f x)
    (p : Dynamics.SpecialPhaseSubtype f) :
    T.specialPhaseToSuspensionRoofMeasurableEquiv hε hf_lo p =
      T.suspensionRoofMk f p.1.1 p.1.2 := by rfl

/-- `specialPhaseToSuspensionRoofMeasurableEquiv` intertwines `specialSemiflowRestrict` and
`T.suspensionRoofFlow f` for all `0 ≤ t`. -/
theorem semiconj_specialPhaseToSuspensionRoofMeasurableEquiv (T : X ≃ₜ X) {f : C(X, ℝ)} {ε : ℝ}
    (hε : 0 < ε) (hf_lo : ∀ x, ε ≤ f x) {t : ℝ} (ht : 0 ≤ t) :
    Semiconj (T.specialPhaseToSuspensionRoofMeasurableEquiv hε hf_lo)
      (Dynamics.specialSemiflowRestrict T hε hf_lo ht) (T.suspensionRoofFlow f t) := by
  rintro ⟨⟨x, s⟩, _⟩; rw [specialPhaseToSuspensionRoofMeasurableEquiv_apply,
    specialPhaseToSuspensionRoofMeasurableEquiv_apply, suspensionRoofFlow_suspensionRoofMk]
  dsimp only [Dynamics.coe_specialSemiflowRestrict, Dynamics.specialSemiflow_fst,
    Dynamics.specialSemiflow_snd]; set m := Dynamics.lapCount T f x (s + t)
  rw [← T.zpow_natCast_apply m x, ← T.birkhoffSumInt_natCast f m x]
  exact (suspensionRoofMk_eq_iff.mpr ⟨(m : ℤ), rfl, rfl⟩).symm

private lemma suspensionRoofMeasure_eq_map_comap (T : X ≃ₜ X) {f : C(X, ℝ)} {ε : ℝ} (hε : 0 < ε)
    (hf_lo : ∀ x, ε ≤ f x) (μ : Measure X) : T.suspensionRoofMeasure f μ =
      ((suspensionMeasure μ f).comap (Subtype.val : Dynamics.SpecialPhaseSubtype f → X × ℝ)).map
        (T.specialPhaseToSuspensionRoofMeasurableEquiv hε hf_lo) := by
  have hemb := MeasurableEmbedding.subtype_coe
    (measurableSet_specialPhaseSpace f.continuous.measurable)
  have heq : (T.specialPhaseToSuspensionRoofMeasurableEquiv hε hf_lo :
      Dynamics.SpecialPhaseSubtype f → T.SuspensionRoofSpace f) =
      T.suspensionRoofProj f ∘ Subtype.val := rfl
  rw [heq,
    ← Measure.map_map (T.continuous_suspensionRoofProj f).measurable measurable_subtype_coe,
    hemb.map_comap, Subtype.range_coe_subtype, ofPred_mem_eq, suspensionRoofMeasure_def]
  congr 1; ext E hE; rw [Measure.restrict_apply hE,
    suspensionMeasure_apply μ f.continuous.measurable,
    suspensionMeasure_apply μ f.continuous.measurable, inter_assoc, inter_self]

/-- **Fubini roof integral on `SuspensionRoofSpace`** for continuous observables `ψ`. -/
theorem integral_suspensionRoofMeasure [CompactSpace X] (T : X ≃ₜ X) {f : C(X, ℝ)}
    (hf : ∀ x, 0 < f x) (μ : Measure X) [IsProbabilityMeasure μ]
    (ψ : C(T.SuspensionRoofSpace f, ℝ)) : ∫ z, ψ z ∂(T.suspensionRoofMeasure f μ) =
      (∫ x, (∫ s in (0 : ℝ)..f x, ψ (T.suspensionRoofMk f x s)) ∂μ) / ∫ x, f x ∂μ := by
  have : CompactSpace (T.SuspensionRoofSpace f) := T.compactSpace_suspensionRoofSpace hf
  obtain ⟨ε, _, hε, _, hf_lo, _⟩ := exists_pos_roof_bounds hf
  have hf_int : Integrable f μ := integrable_continuousMap f
  have hpos : 0 < ∫ x, f x ∂μ := integral_pos_of_pos_bound μ hε hf_lo hf_int
  rw [suspensionRoofMeasure_def, integral_map
    (T.continuous_suspensionRoofProj f).measurable.aemeasurable ψ.continuous.aestronglyMeasurable]
  have : IsFiniteMeasure ((μ.prod volume).restrict (Dynamics.specialPhaseSpace f)) := ⟨by
    rw [Measure.restrict_apply_univ, prod_volume_specialPhaseSpace μ f.continuous.measurable]
    exact (lintegral_mono fun x ↦ (ENNReal.ofReal_le_ofReal (le_abs_self (f x))).trans_eq
      (ofReal_norm (f x))).trans_lt hf_int.2⟩
  exact integral_suspensionMeasure μ f.continuous.measurable (fun x ↦ (hf x).le) hf_int hpos <|
    (integrable_const ‖ψ‖).mono'
      (ψ.continuous.comp (T.continuous_suspensionRoofProj f)).measurable.aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact ψ.norm_coe_le_norm _)

/-- **Invariant-measure bijection for continuous-roof suspension flows** on compact Borel `X`. -/
noncomputable def invariantSuspensionRoofMeasureEquiv [CompactSpace X] (T : X ≃ₜ X)
    {f : C(X, ℝ)} (hf : ∀ x, 0 < f x) :
    {μ : Measure X // IsProbabilityMeasure μ ∧ MeasurePreserving T μ μ} ≃
      {η : Measure (T.SuspensionRoofSpace f) // IsProbabilityMeasure η ∧
        ∀ t : ℝ, MeasurePreserving (T.suspensionRoofFlow f t) η η} := by
  let hbounds := exists_pos_roof_bounds hf; let hε := hbounds.choose_spec.choose_spec.1
  let hf_lo := hbounds.choose_spec.choose_spec.2.2.1
  let e := T.specialPhaseToSuspensionRoofMeasurableEquiv hε hf_lo
  have hconj (t : ℝ) (ht : 0 ≤ t) :
      Semiconj e (Dynamics.specialSemiflowSubtype T hε hf_lo t) (T.suspensionRoofFlow f t) := by
    rw [Dynamics.specialSemiflowSubtype_of_nonneg T hε hf_lo ht]
    exact T.semiconj_specialPhaseToSuspensionRoofMeasurableEquiv hε hf_lo ht
  refine (Dynamics.invariantSpecialPhaseMeasureEquiv T.continuous.measurable
    f.continuous.measurable hε hf_lo
    ⟨hbounds.choose_spec.choose, hbounds.choose_spec.choose_spec.2.2.2⟩).trans
    { toFun := fun ρ ↦ ⟨ρ.1.map e,
        (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr ρ.2.1,
        (forall_measurePreserving_flow_iff_nonneg (T.suspensionRoofFlow f) _).mpr fun t ht ↦
          MeasurePreserving.of_semiconj ⟨e.measurable, rfl⟩ (ρ.2.2 t ht) (hconj t ht)
            ((T.suspensionRoofFlow f).continuous_toFun t).measurable⟩
      invFun := fun η ↦ ⟨η.1.map e.symm,
        (Measure.isProbabilityMeasure_map_iff e.symm.measurable.aemeasurable).mpr η.2.1,
        fun t ht ↦ by
          have hs : Semiconj e.symm (T.suspensionRoofFlow f t)
              (Dynamics.specialSemiflowSubtype T hε hf_lo t) := fun z ↦
            e.injective (by rw [e.apply_symm_apply, hconj t ht (e.symm z), e.apply_symm_apply])
          rw [Dynamics.specialSemiflowSubtype_of_nonneg T hε hf_lo ht] at hs ⊢
          exact MeasurePreserving.of_semiconj ⟨e.symm.measurable, rfl⟩ (η.2.2 t) hs
            (Dynamics.measurable_specialSemiflowRestrict T.continuous.measurable
              f.continuous.measurable hε hf_lo ht)⟩
      left_inv := fun _ ↦ Subtype.ext (by
        dsimp only; rw [Measure.map_map e.symm.measurable e.measurable]; simp)
      right_inv := fun _ ↦ Subtype.ext (by
        dsimp only; rw [Measure.map_map e.measurable e.symm.measurable]; simp) }

@[simp, grind =] theorem coe_invariantSuspensionRoofMeasureEquiv_apply [CompactSpace X]
    (T : X ≃ₜ X) {f : C(X, ℝ)} (hf : ∀ x, 0 < f x)
    (μ : {μ : Measure X // IsProbabilityMeasure μ ∧ MeasurePreserving T μ μ}) :
    (T.invariantSuspensionRoofMeasureEquiv hf μ : Measure (T.SuspensionRoofSpace f)) =
      T.suspensionRoofMeasure f μ.1 := by let hbounds := exists_pos_roof_bounds hf; exact
  (T.suspensionRoofMeasure_eq_map_comap hbounds.choose_spec.choose_spec.1
    hbounds.choose_spec.choose_spec.2.2.1 μ.1).symm

/-- **Unique ergodicity equivalence for continuous-roof suspension flows** on compact `X`. -/
theorem isUniquelyErgodic_iff_isUniquelyErgodicFlow_suspensionRoofFlow [CompactSpace X]
    (T : X ≃ₜ X) {f : C(X, ℝ)} (hf : ∀ x, 0 < f x) :
    IsUniquelyErgodic T ↔ IsUniquelyErgodicFlow (T.suspensionRoofFlow f) := by
  rw [isUniquelyErgodic_iff, isUniquelyErgodicFlow_iff]; exact (existsUnique_congr fun _ ↦
    and_comm).trans (existsUnique_iff_of_equiv (T.invariantSuspensionRoofMeasureEquiv hf))

private lemma innerRegularWRT_prod_isCompact_isOpen [T2Space X] (μ : Measure X)
    [IsFiniteMeasure μ] [μ.Regular] (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Measure.InnerRegularWRT (μ.prod ν) IsCompact IsOpen := by
  let ρ := μ.prod ν; let J (ab : ℚ × ℚ) : Set ℝ := Ioo (ab.1 : ℝ) (ab.2 : ℝ)
  let P (E : Set (X × ℝ)) : Prop :=
    MeasurableSet E ∧ ∀ ε ≠ 0, ∃ K ⊆ E, IsCompact K ∧ ρ (E \ K) < ε
  have hP_empty : P ∅ := ⟨.empty, fun ε hε ↦
    ⟨∅, Subset.rfl, isCompact_empty, by simp [pos_iff_ne_zero.mpr hε]⟩⟩
  have hP_union {E₁ E₂ : Set (X × ℝ)} (h₁ : P E₁) (h₂ : P E₂) : P (E₁ ∪ E₂) := by
    refine ⟨h₁.1.union h₂.1, fun ε hε ↦ ?_⟩
    obtain ⟨K₁, hK₁E, hK₁c, hK₁⟩ := h₁.2 (ε / 2) (ENNReal.half_pos hε).ne'
    obtain ⟨K₂, hK₂E, hK₂c, hK₂⟩ := h₂.2 (ε / 2) (ENNReal.half_pos hε).ne'
    refine ⟨K₁ ∪ K₂, union_subset_union hK₁E hK₂E, hK₁c.union hK₂c, ?_⟩
    have hsub : (E₁ ∪ E₂) \ (K₁ ∪ K₂) ⊆ (E₁ \ K₁) ∪ (E₂ \ K₂) := fun _ hp ↦ hp.1.elim
      (fun h ↦ Or.inl ⟨h, fun hk ↦ hp.2 (Or.inl hk)⟩)
      (fun h ↦ Or.inr ⟨h, fun hk ↦ hp.2 (Or.inr hk)⟩)
    exact ((measure_mono hsub).trans (measure_union_le _ _)).trans_lt
      ((ENNReal.add_lt_add hK₁ hK₂).trans_eq (ENNReal.add_halves ε))
  have hP_rect {V : Set X} (hVo : IsOpen V) {ab : ℚ × ℚ} : P (V ×ˢ J ab) := by
    refine ⟨hVo.measurableSet.prod isOpen_Ioo.measurableSet, fun ε hε ↦ ?_⟩
    let C : ℝ≥0∞ := max (μ univ) (ν univ) + 1; have hC0 : C ≠ 0 := by simp [C]
    have hCtop : C ≠ ∞ := ENNReal.add_ne_top.mpr
      ⟨(max_lt_iff.mpr ⟨measure_lt_top μ univ, measure_lt_top ν univ⟩).ne, ENNReal.one_ne_top⟩
    have h2Ctop : 2 * C ≠ ∞ := ENNReal.mul_ne_top (by norm_num) hCtop
    let δ : ℝ≥0∞ := ε / (2 * C); have hδ0 : δ ≠ 0 := (ENNReal.div_pos hε h2Ctop).ne'
    obtain ⟨K₁, hK₁V, hK₁c, hK₁⟩ := hVo.measurableSet.exists_isCompact_sdiff_lt
      (measure_ne_top μ V) hδ0
    obtain ⟨K₂, hK₂J, hK₂c, hK₂⟩ := isOpen_Ioo.measurableSet.exists_isCompact_sdiff_lt
      (measure_ne_top ν (J ab)) hδ0
    refine ⟨K₁ ×ˢ K₂, prod_mono hK₁V hK₂J, hK₁c.prod hK₂c, ?_⟩
    have hsub : (V ×ˢ J ab) \ (K₁ ×ˢ K₂) ⊆ ((V \ K₁) ×ˢ univ) ∪ (univ ×ˢ (J ab \ K₂)) := by
      rintro ⟨x, t⟩ ⟨⟨hxV, htJ⟩, hnot⟩; by_cases hxK : x ∈ K₁
      · exact Or.inr ⟨trivial, htJ, fun htK ↦ hnot ⟨hxK, htK⟩⟩
      · exact Or.inl ⟨⟨hxV, hxK⟩, trivial⟩
    have hlt1 : ρ ((V \ K₁) ×ˢ univ) < δ * C := by
      rw [Measure.prod_prod]; exact (mul_le_mul' le_rfl
        ((le_max_right _ _).trans le_self_add)).trans_lt (ENNReal.mul_lt_mul_left hC0 hCtop hK₁)
    have hlt2 : ρ (univ ×ˢ (J ab \ K₂)) < C * δ := by
      rw [Measure.prod_prod]; exact (mul_le_mul' ((le_max_left _ _).trans le_self_add)
        le_rfl).trans_lt (ENNReal.mul_lt_mul_right hC0 hCtop hK₂)
    have hdsum : δ * C + C * δ = ε := by
      rw [mul_comm δ C, ← two_mul, ← mul_assoc,
        ENNReal.mul_div_cancel (mul_ne_zero (by norm_num) hC0) h2Ctop]
    exact ((measure_mono hsub).trans (measure_union_le _ _)).trans_lt
      ((ENNReal.add_lt_add hlt1 hlt2).trans_eq hdsum)
  intro W hWo r hr; let V (ab : ℚ × ℚ) := {x : X | ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ×ˢ J ab ⊆ W}
  have hVo (ab : ℚ × ℚ) : IsOpen (V ab) := isOpen_iff_forall_mem_open.mpr
    fun _ ⟨U, hUo, hxU, hUW⟩ ↦ ⟨U, fun _ hx' ↦ ⟨U, hUo, hx', hUW⟩, hUo, hxU⟩
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℚ × ℚ); have hcov : (⋃ n, V (g n) ×ˢ J (g n)) = W := by
    ext ⟨x, t⟩; simp only [mem_iUnion, mem_prod]; refine ⟨fun ⟨_, ⟨U, _, hxU, hUW⟩, ht⟩ ↦
      hUW ⟨hxU, ht⟩, fun hxt ↦ ?_⟩
    obtain ⟨U, O, hUo, hOo, hxU, htO, hUOW⟩ := isOpen_prod_iff.mp hWo x t hxt
    obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp hOo t htO
    obtain ⟨a, _, ha2⟩ := exists_rat_btwn (sub_lt_self t hη)
    obtain ⟨b, hb1, _⟩ := exists_rat_btwn (lt_add_of_pos_right t hη); obtain ⟨n, hn⟩ := hg (a, b)
    refine ⟨n, hn ▸ ⟨U, hUo, hxU, fun ⟨x', t'⟩ ⟨hx', ht'⟩ ↦ hUOW ⟨hx', hball ?_⟩⟩,
      hn ▸ ⟨ha2, hb1⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
  let S (N : ℕ) : Set (X × ℝ) := ⋃ n ∈ Finset.range N, V (g n) ×ˢ J (g n)
  have hS_mono : Monotone S := fun _ _ hle ↦ biUnion_subset_biUnion_left (Finset.range_mono hle)
  have hS_iUnion : (⋃ N : ℕ, S N) = W := by
    rw [← hcov]; ext p; simp only [S, mem_iUnion, Finset.mem_range]
    exact ⟨fun ⟨_, n, _, h⟩ ↦ ⟨n, h⟩, fun ⟨n, h⟩ ↦ ⟨n + 1, n, n.lt_succ_self, h⟩⟩
  rw [← hS_iUnion, hS_mono.measure_iUnion] at hr; obtain ⟨N, hrN⟩ := lt_iSup_iff.mp hr
  have hPS (n : ℕ) : P (S n) := by
    induction n with
    | zero => simpa [S] using hP_empty
    | succ n ih =>
      have heq : S (n + 1) = S n ∪ V (g n) ×ˢ J (g n) := by
        ext p; simp only [S, mem_iUnion, Finset.mem_range, Nat.lt_succ_iff, le_iff_lt_or_eq,
          mem_union]
        exact ⟨fun ⟨i, hi, hp⟩ ↦ hi.elim (fun h ↦ Or.inl ⟨i, h, hp⟩) (fun h ↦ Or.inr (h ▸ hp)),
          fun h ↦ h.elim (fun ⟨i, hi, hp⟩ ↦ ⟨i, Or.inl hi, hp⟩) (fun hp ↦ ⟨n, Or.inr rfl, hp⟩)⟩
      exact heq ▸ hP_union ih (hP_rect (hVo (g n)))
  obtain ⟨K, hKS, hKc, hdiff⟩ := (hPS N).2 (ρ (S N) - r) (tsub_pos_of_lt hrN).ne'
  refine ⟨K, hKS.trans (by rw [← hS_iUnion]; exact subset_iUnion S N), hKc, ?_⟩
  have hle_add : ρ (S N) ≤ ρ K + ρ (S N \ K) :=
    (measure_mono fun p hp ↦ by by_cases hk : p ∈ K; exacts [Or.inl hk, Or.inr ⟨hp, hk⟩]).trans
      (measure_union_le _ _)
  by_contra! hle; have h1 := hle_add.trans_lt (ENNReal.add_lt_add_of_le_of_lt (measure_ne_top ρ K)
    hle hdiff); rw [add_tsub_cancel_of_le hrN.le] at h1; exact lt_irrefl _ h1

/-- **Two-way regularity equivalence under suspension** on compact Hausdorff Borel `X`. -/
theorem regular_suspensionRoofMeasure_iff [CompactSpace X] [T2Space X] (T : X ≃ₜ X)
    {f : C(X, ℝ)} (hf : ∀ x, 0 < f x) (μ : Measure X) [IsProbabilityMeasure μ] :
    (T.suspensionRoofMeasure f μ).Regular ↔ μ.Regular := by
  have := T.compactSpace_suspensionRoofSpace hf; have := T.t2Space_suspensionRoofSpace hf
  obtain ⟨ε, M, hε, _, hf_lo, hf_hi⟩ := exists_pos_roof_bounds hf
  have hf_int : Integrable f μ := integrable_continuousMap f
  have hpos : 0 < ∫ x, f x ∂μ := integral_pos_of_pos_bound μ hε hf_lo hf_int
  have : IsProbabilityMeasure (suspensionMeasure μ f) :=
    isProbabilityMeasure_suspensionMeasure μ f.continuous.measurable hf_int hpos fun x ↦ (hf x).le
  have : IsProbabilityMeasure (T.suspensionRoofMeasure f μ) :=
    (Measure.isProbabilityMeasure_map_iff
      (T.continuous_suspensionRoofProj f).measurable.aemeasurable).mpr inferInstance
  refine ⟨fun hreg ↦ ?_, fun hμ_reg ↦ ?_⟩
  · let U₀ : Set (X × ℝ) := (univ : Set X) ×ˢ Ioo (0 : ℝ) (0 + ε)
    have hj₀ := T.isOpenEmbedding_suspensionRoofSlice hε hf_lo 0
    let prX : U₀ → X := Prod.fst ∘ Subtype.val
    have hprX : Continuous prX := continuous_fst.comp continuous_subtype_val
    let η₀ : Measure U₀ :=
      (T.suspensionRoofMeasure f μ).comap (fun p : U₀ ↦ T.suspensionRoofProj f p.1)
    have : IsFiniteMeasure η₀ :=
      ⟨by rw [hj₀.measurableEmbedding.comap_apply]; exact measure_lt_top _ _⟩
    have : η₀.Regular := Measure.Regular.comap' (T.suspensionRoofMeasure f μ) hj₀
    have : (η₀.map prX).InnerRegular := Measure.InnerRegular.map_of_continuous hprX
    have : IsFiniteMeasure (η₀.map prX) :=
      ⟨by rw [Measure.map_apply hprX.measurable .univ]; exact measure_lt_top _ _⟩
    have : (η₀.map prX).Regular := inferInstance
    let c : ℝ≥0∞ := ENNReal.ofReal (∫ x, f x ∂μ)⁻¹ * ENNReal.ofReal ε
    have hc0 : c ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.mpr (inv_pos.mpr hpos)).ne'
      (ENNReal.ofReal_pos.mpr hε).ne'
    have hctop : c ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have hμ_eq : μ = c⁻¹ • (η₀.map prX) := Measure.ext fun A hA ↦ by
      rw [_root_.smul_apply, smul_eq_mul, Measure.map_apply hprX.measurable hA,
        hj₀.measurableEmbedding.comap_apply, suspensionRoofMeasure_def,
        Measure.map_apply (T.continuous_suspensionRoofProj f).measurable
          (hj₀.measurableEmbedding.measurableSet_image' (hprX.measurable hA)),
        suspensionMeasure_apply μ f.continuous.measurable]
      have hinter : T.suspensionRoofProj f ⁻¹'
          ((fun p : U₀ ↦ T.suspensionRoofProj f p.1) '' (prX ⁻¹' A)) ∩
            Dynamics.specialPhaseSpace f = A ×ˢ Ioo 0 ε := by
        ext ⟨x, s⟩; simp only [prX, U₀, Function.comp_apply, zero_add, mem_inter_iff,
          mem_preimage, mem_image, Subtype.exists, mem_prod, mem_univ, true_and, mem_Ioo,
          exists_prop, Dynamics.mem_specialPhaseSpace_iff]
        refine ⟨?_, fun ⟨hxA, hs0, hsε⟩ ↦
          ⟨⟨(x, s), ⟨hs0, hsε⟩, hxA, rfl⟩, hs0.le, hsε.trans_le (hf_lo x)⟩⟩
        rintro ⟨⟨⟨x', s'⟩, ⟨hs'0, hs'ε⟩, hx'A, heq⟩, hs0, hsf⟩
        have huniq := (T.existsUnique_rep_specialPhaseSpace hε hf_lo
          (T.suspensionRoofMk f x s)).unique (y₁ := (x, s)) (y₂ := (x', s')) ⟨⟨hs0, hsf⟩, rfl⟩
          ⟨⟨hs'0.le, hs'ε.trans_le (hf_lo x')⟩, heq⟩
        rcases Prod.mk.inj huniq with ⟨rfl, rfl⟩; exact ⟨hx'A, hs'0, hs'ε⟩
      have hmul : ENNReal.ofReal (∫ x, f x ∂μ)⁻¹ * (μ A * ENNReal.ofReal ε) = c * μ A := by
        dsimp [c]; ring
      rw [hinter, Measure.prod_prod, Real.volume_Ioo, sub_zero, hmul,
        ← mul_assoc, ENNReal.inv_mul_cancel hc0 hctop, one_mul]
    rw [hμ_eq]; exact Measure.Regular.smul (ENNReal.inv_ne_top.mpr hc0)
  · let ν_M : Measure ℝ := volume.restrict (Icc 0 M)
    have : Fact (volume (Icc (0 : ℝ) M) < ∞) := ⟨Real.volume_Icc ▸ ENNReal.ofReal_lt_top⟩
    have hprod_eq : (μ.prod volume).restrict (Dynamics.specialPhaseSpace f) =
        (μ.prod ν_M).restrict (Dynamics.specialPhaseSpace f) := Measure.ext fun E hE ↦ by
      have hS := measurableSet_specialPhaseSpace f.continuous.measurable
      rw [Measure.restrict_apply hE, Measure.restrict_apply hE,
        Measure.prod_apply (hE.inter hS), Measure.prod_apply (hE.inter hS)]
      refine lintegral_congr fun x ↦ ?_; rw [Measure.restrict_apply
        (measurable_prodMk_left (hE.inter hS))]; exact congrArg volume (Set.ext fun _ ↦
        ⟨fun hs ↦ ⟨hs, hs.2.1, hs.2.2.le.trans (hf_hi x)⟩, fun h ↦ h.1⟩)
    have hH := innerRegularWRT_prod_isCompact_isOpen μ ν_M
    have : (μ.prod ν_M).WeaklyRegular := Measure.InnerRegularWRT.weaklyRegular_of_finite _
      fun _ hUo r hr ↦ let ⟨K, hKU, hKc, hrK⟩ := hH hUo r hr; ⟨K, hKU, hKc.isClosed, hrK⟩
    have : (μ.prod ν_M).InnerRegularCompactLTTop :=
      ⟨Measure.InnerRegularWRT.measurableSet_of_isOpen hH fun _ _ hK hUo ↦ hK.diff hUo⟩
    have : ((μ.prod ν_M).restrict (Dynamics.specialPhaseSpace f)).InnerRegular := inferInstance
    have hsusp_ir : (suspensionMeasure μ f).InnerRegular := by
      rw [suspensionMeasure_of_integrable_pos μ hf_int hpos, hprod_eq]; infer_instance
    have : (T.suspensionRoofMeasure f μ).InnerRegular := by
      rw [suspensionRoofMeasure_def]
      exact @Measure.InnerRegular.map_of_continuous _ _ _ _ _ _ _ _ _ hsusp_ir _
        (T.continuous_suspensionRoofProj f)
    exact inferInstance

/-- **Regular invariant-measure bijection for continuous-roof suspension flows**. -/
noncomputable def regularInvariantSuspensionRoofMeasureEquiv [CompactSpace X] [T2Space X]
    (T : X ≃ₜ X) {f : C(X, ℝ)} (hf : ∀ x, 0 < f x) :
    {μ : Measure X // μ.Regular ∧ IsProbabilityMeasure μ ∧ MeasurePreserving T μ μ} ≃
      {η : Measure (T.SuspensionRoofSpace f) // η.Regular ∧ IsProbabilityMeasure η ∧
        ∀ t : ℝ, MeasurePreserving (T.suspensionRoofFlow f t) η η} where
  toFun μ := let η₀ := T.invariantSuspensionRoofMeasureEquiv hf ⟨μ.1, μ.2.2⟩
    ⟨η₀.1, by
      have := μ.2.2.1; rw [show η₀.1 = T.suspensionRoofMeasure f μ.1 from
        coe_invariantSuspensionRoofMeasureEquiv_apply T hf ⟨μ.1, μ.2.2⟩]
      exact (T.regular_suspensionRoofMeasure_iff hf μ.1).mpr μ.2.1, η₀.2.1, η₀.2.2⟩
  invFun η := let μ₀ := (T.invariantSuspensionRoofMeasureEquiv hf).symm ⟨η.1, η.2.2⟩
    ⟨μ₀.1, by
      have := μ₀.2.1; have heq : T.suspensionRoofMeasure f μ₀.1 = η.1 :=
        (coe_invariantSuspensionRoofMeasureEquiv_apply T hf μ₀).symm.trans <|
          congrArg Subtype.val ((T.invariantSuspensionRoofMeasureEquiv hf).apply_symm_apply _)
      exact (T.regular_suspensionRoofMeasure_iff hf μ₀.1).mp (heq ▸ η.2.1), μ₀.2.1, μ₀.2.2⟩
  left_inv μ := by
    apply Subtype.ext; dsimp only
    exact congrArg Subtype.val ((T.invariantSuspensionRoofMeasureEquiv hf).symm_apply_apply _)
  right_inv η := by
    apply Subtype.ext; dsimp only
    exact congrArg Subtype.val ((T.invariantSuspensionRoofMeasureEquiv hf).apply_symm_apply _)

@[simp, grind =] theorem coe_regularInvariantSuspensionRoofMeasureEquiv_apply [CompactSpace X]
    [T2Space X] (T : X ≃ₜ X) {f : C(X, ℝ)} (hf : ∀ x, 0 < f x)
    (μ : {μ : Measure X // μ.Regular ∧ IsProbabilityMeasure μ ∧ MeasurePreserving T μ μ}) :
    (T.regularInvariantSuspensionRoofMeasureEquiv hf μ : Measure (T.SuspensionRoofSpace f)) =
      T.suspensionRoofMeasure f μ.1 := by
  exact coe_invariantSuspensionRoofMeasureEquiv_apply T hf ⟨μ.1, μ.2.2⟩

theorem isUniquelyErgodicRegular_iff_isUniquelyErgodicFlowRegular_suspensionRoofFlow
    [CompactSpace X] [T2Space X] (T : X ≃ₜ X) {f : C(X, ℝ)} (hf : ∀ x, 0 < f x) :
    IsUniquelyErgodicRegular T ↔ IsUniquelyErgodicFlowRegular (T.suspensionRoofFlow f) := by
  rw [isUniquelyErgodicRegular_iff, isUniquelyErgodicFlowRegular_iff]
  exact existsUnique_iff_of_equiv (T.regularInvariantSuspensionRoofMeasureEquiv hf)
end SuspensionRoofMeasurableAndRegular
end Homeomorph
/-! ### Factor Descent of Regular Unique Ergodicity on Compact Hausdorff Spaces -/
namespace MeasureTheory
private def weakDualLiftSet {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace Y] {π : X → Y} (hπ : Continuous π) (ν : Measure Y) :
    Set (WeakDual ℝ C(X, ℝ)) := {ω | ω 1 = 1 ∧ (∀ f : C(X, ℝ), 0 ≤ f → 0 ≤ ω f) ∧
  ∀ g : C(Y, ℝ), ω (g.comp ⟨π, hπ⟩) = ∫ y, g y ∂ν}

private lemma abs_apply_le_norm_of_mem_weakDualLiftSet {X Y : Type*} [TopologicalSpace X]
    [CompactSpace X] [TopologicalSpace Y] [MeasurableSpace Y] {π : X → Y} {hπ : Continuous π}
    {ν : Measure Y} {ω : WeakDual ℝ C(X, ℝ)} (hω : ω ∈ weakDualLiftSet hπ ν) (f : C(X, ℝ)) :
    |ω f| ≤ ‖f‖ := by
  have h := PositiveLinearMap.abs_apply_le_mul_norm
    (PositiveLinearMap.mk₀ (WeakDual.toStrongDual ω).toLinearMap hω.2.1) (u := (1 : C(X, ℝ)))
    (fun g x ↦ by simpa using g.apply_le_norm x) f
  change |ω f| ≤ ω 1 * ‖f‖ at h; simpa [hω.1] using h

private lemma isClosed_weakDualLiftSet {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace Y] {π : X → Y} (hπ : Continuous π) (ν : Measure Y) :
    IsClosed (weakDualLiftSet hπ ν) := by
  have h1 : IsClosed {ω : WeakDual ℝ C(X, ℝ) | ∀ f : C(X, ℝ), 0 ≤ f → 0 ≤ ω f} := by
    simpa only [ofPred_forall] using isClosed_iInter fun f : C(X, ℝ) ↦ isClosed_iInter fun _ ↦
      isClosed_le continuous_const (WeakDual.eval_continuous f)
  have h2 : IsClosed {ω : WeakDual ℝ C(X, ℝ) | ∀ g : C(Y, ℝ),
      ω (g.comp ⟨π, hπ⟩) = ∫ y, g y ∂ν} := by
    simpa only [ofPred_forall] using isClosed_iInter fun g : C(Y, ℝ) ↦
      isClosed_eq (WeakDual.eval_continuous (g.comp ⟨π, hπ⟩)) continuous_const
  exact (isClosed_eq (WeakDual.eval_continuous 1) continuous_const).inter (h1.inter h2)

private lemma isCompact_weakDualLiftSet {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] {π : X → Y} (hπ : Continuous π) (ν : Measure Y) :
    IsCompact (weakDualLiftSet hπ ν) :=
  (WeakDual.isCompact_closedBall (0 : StrongDual ℝ C(X, ℝ)) 1).of_isClosed_subset
    (isClosed_weakDualLiftSet hπ ν) fun _ hω ↦ by
      rw [mem_preimage, Metric.mem_closedBall, dist_zero_right]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
      simpa [Real.norm_eq_abs] using
        (abs_apply_le_norm_of_mem_weakDualLiftSet hω f).trans_eq (one_mul ‖f‖).symm

private lemma nonempty_weakDualLiftSet {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] {π : X → Y}
    (hπ : Continuous π) (hsurj : Surjective π) (ν : Measure Y) [IsProbabilityMeasure ν] :
    (weakDualLiftSet hπ ν).Nonempty := by
  let Φ : C(Y, ℝ) →ₗ[ℝ] C(X, ℝ) :=
    { toFun := fun g ↦ g.comp ⟨π, hπ⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let eΦ : C(Y, ℝ) ≃ₗ[ℝ] LinearMap.range Φ := LinearEquiv.ofInjective Φ fun _ _ h ↦ by
    ext y; obtain ⟨x, rfl⟩ := hsurj y; exact DFunLike.congr_fun h x
  let Iν : C(Y, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun g ↦ ∫ y, g y ∂ν
      map_add' := fun g₁ g₂ ↦ integral_add (integrable_continuousMap g₁)
        (integrable_continuousMap g₂)
      map_smul' := fun c g ↦ integral_smul c (g : Y → ℝ) }
  let p : C(X, ℝ) →ₗ.[ℝ] ℝ :=
    { domain := LinearMap.range Φ, toFun := Iν.comp eΦ.symm.toLinearMap }
  have hp_le : ∀ z : p.domain, p z ≤ ‖(z : C(X, ℝ))‖ := fun z ↦ by
    let g := eΦ.symm z; have hzg : (z : C(X, ℝ)) = Φ g :=
      (congrArg Subtype.val (eΦ.apply_symm_apply z)).symm
    refine (integral_mono (integrable_continuousMap g) (integrable_const ‖(z : C(X, ℝ))‖)
      fun y ↦ ?_).trans_eq (by simp)
    obtain ⟨x, rfl⟩ := hsurj y
    exact (DFunLike.congr_fun hzg x).symm.trans_le ((z : C(X, ℝ)).apply_le_norm x)
  obtain ⟨L, hLp, hL_norm⟩ := exists_extension_of_le_sublinear p norm
    (fun c hc f ↦ by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]) norm_add_le hp_le
  have hL_pull (g : C(Y, ℝ)) : L (g.comp ⟨π, hπ⟩) = ∫ y, g y ∂ν := by
    have h1 : L (g.comp ⟨π, hπ⟩) = ∫ y, (eΦ.symm (eΦ g)) y ∂ν := hLp ⟨Φ g, ⟨g, rfl⟩⟩
    rwa [eΦ.symm_apply_apply] at h1
  have hL1 : L 1 = 1 := by simpa using hL_pull 1
  have hL_abs (f : C(X, ℝ)) : |L f| ≤ ‖f‖ :=
    abs_le.mpr ⟨by have h := hL_norm (-f); rw [map_neg, norm_neg] at h; linarith, hL_norm f⟩
  have hL_pos (f : C(X, ℝ)) (hf : 0 ≤ f) : 0 ≤ L f :=
    LinearMap.apply_nonneg_of_abs_apply_le_mul_norm L (u := (1 : C(X, ℝ)))
      (fun g ↦ by simpa [hL1] using hL_abs g) <|
      (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun x ↦ by
        change |‖f‖ * 1 - f x| ≤ ‖f‖; exact abs_le.mpr
          ⟨by linarith [f.apply_le_norm x, norm_nonneg f],
            by linarith [show (0 : ℝ) ≤ f x from hf x]⟩
  refine ⟨StrongDual.toWeakDual (L.mkContinuous 1 fun f ↦ ?_), hL1, hL_pos, hL_pull⟩
  simpa [Real.norm_eq_abs] using hL_abs f

private lemma exists_invariant_weakDualLift {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] {T : X → X}
    {S : Y → Y} {π : X → Y} (hT : Continuous T) (hS : Continuous S) (hπ : Continuous π)
    (hsurj : Surjective π) (hconj : Semiconj π T S) (ν : Measure Y) [IsProbabilityMeasure ν]
    (hν : MeasurePreserving S ν ν) :
    ∃ ω ∈ weakDualLiftSet hπ ν, ∀ f : C(X, ℝ), ω (f.comp ⟨T, hT⟩) = ω f := by
  obtain ⟨ω₀, hω₀⟩ := nonempty_weakDualLiftSet hπ hsurj ν
  let pull (k : ℕ) : C(X, ℝ) →L[ℝ] C(X, ℝ) := LinearMap.mkContinuous
    { toFun := fun f ↦ f.comp ⟨T^[k], hT.iterate k⟩, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl } 1 fun f ↦ (one_mul ‖f‖).symm ▸
      (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun _ ↦ f.norm_coe_le_norm _
  let avg (n : ℕ) : WeakDual ℝ C(X, ℝ) := ((n + 1 : ℕ) : ℝ)⁻¹ • ∑ k ∈ Finset.range (n + 1),
    StrongDual.toWeakDual ((WeakDual.toStrongDual ω₀).comp (pull k))
  have havg_apply (n : ℕ) (f : C(X, ℝ)) : avg n f = ((n + 1 : ℕ) : ℝ)⁻¹ *
      ∑ k ∈ Finset.range (n + 1), ω₀ (f.comp ⟨T^[k], hT.iterate k⟩) := by
    change (((n + 1 : ℕ) : ℝ)⁻¹ • ∑ k ∈ Finset.range (n + 1),
      (WeakDual.toStrongDual ω₀).comp (pull k)) f = _; simp [pull]
  have havg_mem (n : ℕ) : avg n ∈ weakDualLiftSet hπ ν := by
    have hn0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    refine ⟨?_, fun f hf ↦ ?_, fun g ↦ ?_⟩
    · rw [havg_apply]; simp_rw [show ∀ k, (1 : C(X, ℝ)).comp ⟨T^[k], hT.iterate k⟩ = 1 from
        fun _ ↦ rfl, hω₀.1]; rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
          inv_mul_cancel₀ hn0]
    · rw [havg_apply]; exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) <|
        Finset.sum_nonneg fun k _ ↦ hω₀.2.1 _ fun x ↦ hf (T^[k] x)
    · rw [havg_apply]; have hterm (k : ℕ) :
          ω₀ ((g.comp ⟨π, hπ⟩).comp ⟨T^[k], hT.iterate k⟩) = ∫ y, g y ∂ν := by
        have hc : (g.comp ⟨π, hπ⟩).comp ⟨T^[k], hT.iterate k⟩ =
            (g.comp ⟨S^[k], hS.iterate k⟩).comp ⟨π, hπ⟩ := by
          ext x; exact congrArg g (hconj.iterate_right k x)
        rw [hc, hω₀.2.2]; change ∫ y, g (S^[k] y) ∂ν = ∫ y, g y ∂ν
        rw [← integral_map (hS.iterate k).aemeasurable g.continuous.aestronglyMeasurable,
          (hν.iterate k).map_eq]
      simp_rw [hterm]; rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        inv_mul_cancel_left₀ hn0]
  obtain ⟨ω, hω_mem, hω_cl⟩ := (isCompact_weakDualLiftSet hπ ν).exists_clusterPt
    (f := Filter.map avg atTop) (Filter.tendsto_principal.mpr (Eventually.of_forall havg_mem))
  refine ⟨ω, hω_mem, fun f ↦ ?_⟩; let d : C(X, ℝ) := f.comp ⟨T, hT⟩ - f
  have hd_tendsto : Tendsto (fun n : ℕ ↦ avg n d) atTop (𝓝 0) := by
    have htel (n : ℕ) : avg n d = ((n + 1 : ℕ) : ℝ)⁻¹ *
        (ω₀ (f.comp ⟨T^[n + 1], hT.iterate (n + 1)⟩) - ω₀ f) := by
      rw [havg_apply]; congr 1; have hsub (k : ℕ) : ω₀ (d.comp ⟨T^[k], hT.iterate k⟩) =
          ω₀ (f.comp ⟨T^[k + 1], hT.iterate (k + 1)⟩) - ω₀ (f.comp ⟨T^[k], hT.iterate k⟩) := by
        have heq : d.comp ⟨T^[k], hT.iterate k⟩ = f.comp ⟨T^[k + 1], hT.iterate (k + 1)⟩ -
            f.comp ⟨T^[k], hT.iterate k⟩ := by
          ext x; exact sub_left_inj.mpr (congrArg f (Function.iterate_succ_apply' T k x).symm)
        rw [heq]; exact map_sub (WeakDual.toStrongDual ω₀) _ _
      simp_rw [hsub]; exact Finset.sum_range_sub
        (fun k ↦ ω₀ (f.comp ⟨T^[k], hT.iterate k⟩)) (n + 1)
    refine squeeze_zero_norm (fun n ↦ ?_)
      ((tendsto_const_div_atTop_nhds_zero_nat (2 * ‖f‖)).comp (tendsto_add_atTop_nat 1))
    rw [htel, Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
      inv_eq_one_div, div_mul_eq_mul_div, one_mul]
    refine div_le_div_of_nonneg_right ((abs_sub _ _).trans ?_) (Nat.cast_nonneg _)
    have h1 := (abs_apply_le_norm_of_mem_weakDualLiftSet hω₀
      (f.comp ⟨T^[n + 1], hT.iterate (n + 1)⟩)).trans
      ((ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun _ ↦ f.norm_coe_le_norm _)
    linarith [abs_apply_le_norm_of_mem_weakDualLiftSet hω₀ f]
  have hcl_d : ClusterPt (ω d) (Filter.map (fun n ↦ avg n d) atTop) := by
    rw [show (fun n ↦ avg n d) = (fun φ : WeakDual ℝ C(X, ℝ) ↦ φ d) ∘ avg from rfl,
      ← Filter.map_map]; exact hω_cl.map (WeakDual.eval_continuous d).continuousAt tendsto_map
  have h0 : ω d = 0 := eq_of_nhds_neBot (hcl_d.neBot.mono (inf_le_inf_left _ hd_tendsto))
  linarith [show ω d = ω (f.comp ⟨T, hT⟩) - ω f from map_sub (WeakDual.toStrongDual ω) _ _]

private lemma regular_map_of_continuous {α β : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [BorelSpace α] [TopologicalSpace β] [T2Space β] [MeasurableSpace β] [BorelSpace β]
    (μ : Measure α) [μ.Regular] [IsFiniteMeasure μ] {f : α → β} (hf : Continuous f) :
    (μ.map f).Regular := by
  have := Measure.InnerRegularCompactLTTop.map_of_continuous (μ := μ) hf
  have : IsFiniteMeasure (μ.map f) := ⟨by
    rw [Measure.map_apply hf.measurable .univ]; exact measure_lt_top _ _⟩
  exact inferInstance
section FactorDescent
variable {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X]
  [BorelSpace X] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y]
  [BorelSpace Y]
private lemma exists_regular_measure_of_weakDualLift {π : X → Y} (hπ : Continuous π)
    (ν : Measure Y) [ν.Regular] {ω : WeakDual ℝ C(X, ℝ)} (hω : ω ∈ weakDualLiftSet hπ ν) :
    ∃ μ : Measure X, μ.Regular ∧ IsProbabilityMeasure μ ∧
      (∀ f : C(X, ℝ), ∫ x, f x ∂μ = ω f) ∧ μ.map π = ν := by
  have h1 : (WeakDual.toStrongDual ω).toLinearMap 1 = 1 := hω.1
  obtain ⟨μ, hprob, hreg, hμ⟩ := LinearMap.exists_isProbabilityMeasure_integral_eq_div
    (WeakDual.toStrongDual ω).toLinearMap (by linarith) hω.2.1
  have hμ_eq (f : C(X, ℝ)) : ∫ x, f x ∂μ = ω f := by simpa [h1] using hμ f
  have : (μ.map π).Regular := regular_map_of_continuous μ hπ
  refine ⟨μ, hreg, hprob, hμ_eq, eq_of_regular_forall_integral_continuousMap_eq fun g ↦ ?_⟩
  rw [integral_map hπ.aemeasurable g.continuous.aestronglyMeasurable]
  exact (hμ_eq (g.comp ⟨π, hπ⟩)).trans (hω.2.2 g)

theorem exists_regular_measurePreserving_map_eq_of_surjective_semiconj {T : X → X} {S : Y → Y}
    {π : X → Y} (hT : Continuous T) (hS : Continuous S) (hπ : Continuous π) (hsurj : Surjective π)
    (hconj : Semiconj π T S) (ν : Measure Y) [ν.Regular] [IsProbabilityMeasure ν]
    (hν : MeasurePreserving S ν ν) : ∃ μ : Measure X, μ.Regular ∧ IsProbabilityMeasure μ ∧
      MeasurePreserving T μ μ ∧ μ.map π = ν := by
  obtain ⟨ω, hω, hinv⟩ := exists_invariant_weakDualLift hT hS hπ hsurj hconj ν hν
  obtain ⟨μ, hreg, hprob, hμ_int, hmap⟩ := exists_regular_measure_of_weakDualLift hπ ν hω
  have : (μ.map T).Regular := regular_map_of_continuous μ hT
  refine ⟨μ, hreg, hprob,
    ⟨hT.measurable, eq_of_regular_forall_integral_continuousMap_eq fun f ↦ ?_⟩, hmap⟩
  rw [integral_map hT.aemeasurable f.continuous.aestronglyMeasurable]
  exact (hμ_int (f.comp ⟨T, hT⟩)).trans ((hinv f).trans (hμ_int f).symm)

/-- **Factor descent of regular unique ergodicity** on compact Hausdorff Borel spaces. -/
theorem IsUniquelyErgodicRegular.of_surjective_semiconj {T : X → X} {S : Y → Y} {π : X → Y}
    (hT : Continuous T) (hS : Continuous S) (hπ : Continuous π) (hsurj : Surjective π)
    (hconj : Semiconj π T S) (h : IsUniquelyErgodicRegular T) : IsUniquelyErgodicRegular S := by
  have := h.regular_uniqueErgodicMeasure; have := h.isProbabilityMeasure_uniqueErgodicMeasure
  refine ⟨h.uniqueErgodicMeasure.map π, ⟨regular_map_of_continuous h.uniqueErgodicMeasure hπ,
    inferInstance, MeasurePreserving.of_semiconj ⟨hπ.measurable, rfl⟩
      h.measurePreserving_uniqueErgodicMeasure hconj hS.measurable⟩, fun ν ⟨_, _, hmp⟩ ↦ ?_⟩
  obtain ⟨μ, hμ_reg, hμ_prob, hμ_mp, hmap⟩ :=
    exists_regular_measurePreserving_map_eq_of_surjective_semiconj hT hS hπ hsurj hconj ν hmp
  rw [← hmap, h.eq_uniqueErgodicMeasure hμ_reg hμ_prob hμ_mp]

theorem IsUniquelyErgodicRegular.map_uniqueErgodicMeasure_of_surjective_semiconj {T : X → X}
    {S : Y → Y} {π : X → Y} (hT : Continuous T) (hS : Continuous S) (hπ : Continuous π)
    (hsurj : Surjective π) (hconj : Semiconj π T S) (h : IsUniquelyErgodicRegular T) :
    h.uniqueErgodicMeasure.map π =
      (h.of_surjective_semiconj hT hS hπ hsurj hconj).uniqueErgodicMeasure := by
  have := h.regular_uniqueErgodicMeasure; have := h.isProbabilityMeasure_uniqueErgodicMeasure
  exact (h.of_surjective_semiconj hT hS hπ hsurj hconj).eq_uniqueErgodicMeasure
    (regular_map_of_continuous h.uniqueErgodicMeasure hπ) inferInstance
    (MeasurePreserving.of_semiconj ⟨hπ.measurable, rfl⟩ h.measurePreserving_uniqueErgodicMeasure
      hconj hS.measurable)

theorem exists_regular_measurePreserving_flow_map_eq_of_surjective_semiconj (ϕ : _root_.Flow ℝ X)
    (ψ : _root_.Flow ℝ Y) {π : X → Y} (hπ : Continuous π) (hsurj : Surjective π)
    (hconj : ∀ t : ℝ, Semiconj π (ϕ t) (ψ t)) (ν : Measure Y) [ν.Regular] [IsProbabilityMeasure ν]
    (hν : ∀ t : ℝ, MeasurePreserving (ψ t) ν ν) : ∃ μ : Measure X, μ.Regular ∧
      IsProbabilityMeasure μ ∧ (∀ t : ℝ, MeasurePreserving (ϕ t) μ μ) ∧ μ.map π = ν := by
  let F (n : ℕ) : Set (WeakDual ℝ C(X, ℝ)) := weakDualLiftSet hπ ν ∩
    {ω | ∀ f : C(X, ℝ), ω (f.comp ⟨ϕ ((2⁻¹ : ℝ) ^ n), ϕ.continuous_toFun _⟩) = ω f}
  have hF_closed (n : ℕ) : IsClosed (F n) := (isClosed_weakDualLiftSet hπ ν).inter <| by
    simpa only [ofPred_forall] using isClosed_iInter fun f : C(X, ℝ) ↦
      isClosed_eq (WeakDual.eval_continuous _) (WeakDual.eval_continuous f)
  have hF_anti (n : ℕ) : F (n + 1) ⊆ F n := fun ω ⟨hω, hinv⟩ ↦ ⟨hω, fun (f : C(X, ℝ)) ↦ by
    have hstep : f.comp ⟨ϕ ((2⁻¹ : ℝ) ^ n), ϕ.continuous_toFun _⟩ =
        (f.comp ⟨ϕ ((2⁻¹ : ℝ) ^ (n + 1)), ϕ.continuous_toFun _⟩).comp
          ⟨ϕ ((2⁻¹ : ℝ) ^ (n + 1)), ϕ.continuous_toFun _⟩ := by
      ext x; change f (ϕ _ x) = f (ϕ _ (ϕ _ x))
      rw [show ((2⁻¹ : ℝ) ^ n : ℝ) = (2⁻¹ : ℝ) ^ (n + 1) + (2⁻¹ : ℝ) ^ (n + 1) by ring, ϕ.map_add]
    rw [hstep, hinv, hinv]⟩
  have hF_ne (n : ℕ) : (F n).Nonempty := exists_invariant_weakDualLift (ϕ.continuous_toFun _)
    (ψ.continuous_toFun _) hπ hsurj (hconj _) ν (hν _)
  obtain ⟨ω, hω_iInter⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F
    hF_anti hF_ne ((isCompact_weakDualLiftSet hπ ν).of_isClosed_subset (hF_closed 0)
      inter_subset_left) hF_closed
  have hω_dyadic (n m : ℕ) (f : C(X, ℝ)) :
      ω (f.comp ⟨ϕ ((m : ℝ) * (2⁻¹ : ℝ) ^ n), ϕ.continuous_toFun _⟩) = ω f := by
    induction m with
    | zero =>
      rw [show f.comp ⟨ϕ ((0 : ℕ) * (2⁻¹ : ℝ) ^ n), ϕ.continuous_toFun _⟩ = f by ext; simp]
    | succ m ih =>
      have hstep : f.comp ⟨ϕ (((m + 1 : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ n), ϕ.continuous_toFun _⟩ =
          (f.comp ⟨ϕ ((m : ℝ) * (2⁻¹ : ℝ) ^ n), ϕ.continuous_toFun _⟩).comp
            ⟨ϕ ((2⁻¹ : ℝ) ^ n), ϕ.continuous_toFun _⟩ := by
        ext x; change f (ϕ _ x) = f (ϕ _ (ϕ _ x))
        rw [show ((m + 1 : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ n =
          (m : ℝ) * (2⁻¹ : ℝ) ^ n + (2⁻¹ : ℝ) ^ n by push_cast; ring, ϕ.map_add]
      rw [hstep, (mem_iInter.mp hω_iInter n).2, ih]
  obtain ⟨μ, hreg, hprob, hμ_int, hmap⟩ := exists_regular_measure_of_weakDualLift hπ ν
    (mem_iInter.mp hω_iInter 0).1
  refine ⟨μ, hreg, hprob, (forall_measurePreserving_flow_iff_nonneg ϕ μ).mpr fun t ht ↦ ?_, hmap⟩
  have : (μ.map (ϕ t)).Regular := regular_map_of_continuous μ (ϕ.continuous_toFun t)
  refine ⟨(ϕ.continuous_toFun t).measurable,
    eq_of_regular_forall_integral_continuousMap_eq fun f ↦ ?_⟩
  rw [integral_map (ϕ.continuous_toFun t).aemeasurable f.continuous.aestronglyMeasurable]
  let tn (n : ℕ) : ℝ := (⌊t * (2 : ℝ) ^ n⌋₊ : ℝ) * (2⁻¹ : ℝ) ^ n
  have htn_lim : Tendsto tn atTop (𝓝 t) := by
    have hbd (n : ℕ) : ‖tn n - t‖ ≤ (2⁻¹ : ℝ) ^ n := by
      have hts : (t * (2 : ℝ) ^ n) * (2⁻¹ : ℝ) ^ n = t := by
        rw [mul_assoc, ← mul_pow, show (2 : ℝ) * 2⁻¹ = 1 by norm_num, one_pow, mul_one]
      have htn_le : tn n ≤ t := (mul_le_mul_of_nonneg_right
        (Nat.floor_le (mul_nonneg ht (by positivity))) (by positivity)).trans_eq hts
      have h_sub : t - (2⁻¹ : ℝ) ^ n ≤ tn n := by
        have h := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (t * (2 : ℝ) ^ n)).le
          (show (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ n by positivity)
        rw [add_mul, one_mul, hts] at h; dsimp only [tn]; linarith
      rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith, by linarith⟩
    simpa [sub_eq_zero] using tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero
      (fun _ ↦ norm_nonneg _) hbd (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num))
  have hint_lim : Tendsto (fun n : ℕ ↦ ∫ x, f (ϕ (tn n) x) ∂μ) atTop (𝓝 (∫ x, f (ϕ t x) ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
      (fun n ↦ (f.continuous.comp (ϕ.continuous_toFun (tn n))).measurable.aestronglyMeasurable)
      (integrable_const ‖f‖) (fun _ ↦ Eventually.of_forall fun _ ↦ f.norm_coe_le_norm _)
      (Eventually.of_forall fun _ ↦ (f.continuous.comp
        (ϕ.continuous continuous_id continuous_const)).continuousAt.tendsto.comp htn_lim)
  have hint_const (n : ℕ) : ∫ x, f (ϕ (tn n) x) ∂μ = ∫ x, f x ∂μ := (hμ_int
    (f.comp ⟨ϕ (tn n), ϕ.continuous_toFun _⟩)).trans <|
      (hω_dyadic n ⌊t * (2 : ℝ) ^ n⌋₊ f).trans (hμ_int f).symm
  exact tendsto_nhds_unique hint_lim (by simp_rw [hint_const]; exact tendsto_const_nhds)

/-- **Factor descent of regular flow unique ergodicity** on compact Hausdorff Borel spaces. -/
theorem IsUniquelyErgodicFlowRegular.of_surjective_semiconj {ϕ : _root_.Flow ℝ X}
    {ψ : _root_.Flow ℝ Y} {π : X → Y} (hπ : Continuous π) (hsurj : Surjective π)
    (hconj : ∀ t : ℝ, Semiconj π (ϕ t) (ψ t)) (h : IsUniquelyErgodicFlowRegular ϕ) :
    IsUniquelyErgodicFlowRegular ψ := by
  have := h.regular_uniqueErgodicMeasure; have := h.isProbabilityMeasure_uniqueErgodicMeasure
  refine ⟨h.uniqueErgodicMeasure.map π, ⟨regular_map_of_continuous h.uniqueErgodicMeasure hπ,
    inferInstance, fun t ↦ MeasurePreserving.of_semiconj ⟨hπ.measurable, rfl⟩
      (h.measurePreserving_uniqueErgodicMeasure t) (hconj t) (ψ.continuous_toFun t).measurable⟩,
    fun ν ⟨_, _, hmp⟩ ↦ ?_⟩
  obtain ⟨μ, hμ_reg, hμ_prob, hμ_mp, hmap⟩ :=
    exists_regular_measurePreserving_flow_map_eq_of_surjective_semiconj ϕ ψ hπ hsurj hconj ν hmp
  rw [← hmap, h.eq_uniqueErgodicMeasure hμ_reg hμ_prob hμ_mp]

theorem IsUniquelyErgodicFlowRegular.map_uniqueErgodicMeasure_of_surjective_semiconj
    {ϕ : _root_.Flow ℝ X} {ψ : _root_.Flow ℝ Y} {π : X → Y} (hπ : Continuous π)
    (hsurj : Surjective π) (hconj : ∀ t : ℝ, Semiconj π (ϕ t) (ψ t))
    (h : IsUniquelyErgodicFlowRegular ϕ) : h.uniqueErgodicMeasure.map π =
      (h.of_surjective_semiconj hπ hsurj hconj).uniqueErgodicMeasure := by
  have := h.regular_uniqueErgodicMeasure; have := h.isProbabilityMeasure_uniqueErgodicMeasure
  exact (h.of_surjective_semiconj hπ hsurj hconj).eq_uniqueErgodicMeasure
    (regular_map_of_continuous h.uniqueErgodicMeasure hπ) inferInstance fun t ↦
      MeasurePreserving.of_semiconj ⟨hπ.measurable, rfl⟩
        (h.measurePreserving_uniqueErgodicMeasure t) (hconj t) (ψ.continuous_toFun t).measurable
end FactorDescent
/-! ### Non-Vacuity and Separation Witnesses on `ZMod 2` -/
section ZMod2Witnesses
private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x; exacts [Or.inl rfl, Or.inr rfl]

private noncomputable def zmod2UniformMeasure : Measure (ZMod 2) :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1)

private lemma zmod2UniformMeasure_apply (s : Set (ZMod 2)) : zmod2UniformMeasure s =
    (2⁻¹ : ℝ≥0∞) * (s.indicator 1 (0 : ZMod 2) + s.indicator 1 (1 : ZMod 2)) := by
  rw [zmod2UniformMeasure, _root_.smul_apply, add_apply,
    Measure.dirac_apply' 0 (isOpen_discrete s).measurableSet,
    Measure.dirac_apply' 1 (isOpen_discrete s).measurableSet, smul_eq_mul]

private lemma zmod2UniformMeasure_singleton (x : ZMod 2) : zmod2UniformMeasure {x} = 2⁻¹ := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl
  · rw [zmod2UniformMeasure_apply, indicator_of_mem (mem_singleton 0),
      indicator_of_notMem (by decide : (1 : ZMod 2) ∉ ({0} : Set (ZMod 2))), Pi.one_apply,
      add_zero, mul_one]
  · rw [zmod2UniformMeasure_apply,
      indicator_of_notMem (by decide : (0 : ZMod 2) ∉ ({1} : Set (ZMod 2))),
      indicator_of_mem (mem_singleton 1), Pi.one_apply, zero_add, mul_one]

theorem isUniquelyErgodic_addRight_one_zmod2 :
    IsUniquelyErgodic (Homeomorph.addRight (1 : ZMod 2)) := by
  let T := Homeomorph.addRight (1 : ZMod 2)
  have hpre0 : T ⁻¹' {(0 : ZMod 2)} = {1} := by
    ext y; rcases zmod2_eq_zero_or_one y with rfl | rfl <;>
      { simp only [T, mem_preimage, mem_singleton_iff, Homeomorph.coe_addRight]; decide }
  have hpre1 : T ⁻¹' {(1 : ZMod 2)} = {0} := by
    ext y; rcases zmod2_eq_zero_or_one y with rfl | rfl <;>
      { simp only [T, mem_preimage, mem_singleton_iff, Homeomorph.coe_addRight]; decide }
  have hprob : IsProbabilityMeasure zmod2UniformMeasure := ⟨by
    rw [zmod2UniformMeasure_apply]
    simp only [indicator_univ, Pi.one_apply, show (1 : ℝ≥0∞) + 1 = 2 by norm_num]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  refine ⟨zmod2UniformMeasure, ⟨⟨T.continuous.measurable, Measure.ext_of_singleton fun x ↦ ?_⟩,
    hprob⟩, fun μ ⟨hmp, hμ_prob⟩ ↦ ?_⟩
  · rw [Measure.map_apply T.continuous.measurable (isOpen_discrete _).measurableSet]
    rcases zmod2_eq_zero_or_one x with rfl | rfl <;>
      simp only [hpre0, hpre1, zmod2UniformMeasure_singleton]
  · have := hμ_prob; have h01 : μ {(1 : ZMod 2)} = μ {(0 : ZMod 2)} := by
      rw [← hpre0, ← Measure.map_apply T.continuous.measurable (isOpen_discrete _).measurableSet,
        hmp.map_eq]
    have huniv : μ {(0 : ZMod 2)} + μ {(1 : ZMod 2)} = 1 := by
      rw [← measure_union (Set.disjoint_singleton.mpr (by decide : (0 : ZMod 2) ≠ 1))
        (isOpen_discrete _).measurableSet, show ({(0 : ZMod 2)} ∪ {1} : Set (ZMod 2)) = univ by
          ext y; rcases zmod2_eq_zero_or_one y with rfl | rfl <;> simp, measure_univ]
    have h2μ0 : 2 * μ {(0 : ZMod 2)} = 1 := by rwa [h01, ← two_mul] at huniv
    have h0 : μ {(0 : ZMod 2)} = 2⁻¹ := by
      rw [← one_mul (μ {0}), ← ENNReal.inv_mul_cancel (a := 2) (by norm_num) (by norm_num),
        mul_assoc, h2μ0, mul_one]
    refine Measure.ext_of_singleton fun x ↦ ?_; rw [zmod2UniformMeasure_singleton]
    exact (zmod2_eq_zero_or_one x).elim (fun hx ↦ hx ▸ h0) (fun hx ↦ hx ▸ h01.trans h0)

theorem not_isUniquelyErgodic_id_zmod2 : ¬ IsUniquelyErgodic (id : ZMod 2 → ZMod 2) ∧
    ¬ IsUniquelyErgodicRegular (id : ZMod 2 → ZMod 2) := by
  have hnot : ¬ IsUniquelyErgodic (id : ZMod 2 → ZMod 2) := fun ⟨_, _, huniq⟩ ↦ by
    have h0 := huniq (Measure.dirac 0) ⟨MeasurePreserving.id _, inferInstance⟩
    have h1 := huniq (Measure.dirac 1) ⟨MeasurePreserving.id _, inferInstance⟩
    have heq := congrArg (fun m : Measure (ZMod 2) ↦ m {0}) (h0.trans h1.symm)
    simp [show (1 : ZMod 2) ≠ 0 by decide] at heq
  exact ⟨hnot, mt (isUniquelyErgodicRegular_iff_isUniquelyErgodic id).mp hnot⟩

/-- Concrete `[Nontrivial]` positive and negative suspension-flow witnesses on `ZMod 2`. -/
theorem suspensionRoofFlow_zmod2_witnesses :
    Nontrivial ((Homeomorph.addRight (1 : ZMod 2)).SuspensionRoofSpace 1) ∧
      IsUniquelyErgodicFlowRegular ((Homeomorph.addRight (1 : ZMod 2)).suspensionRoofFlow 1) ∧
      IsUniquelyErgodicFlow ((Homeomorph.addRight (1 : ZMod 2)).suspensionRoofFlow 1) ∧
      ¬ IsUniquelyErgodicFlowRegular ((Homeomorph.refl (ZMod 2)).suspensionRoofFlow 1) ∧
      ¬ IsUniquelyErgodicFlow ((Homeomorph.refl (ZMod 2)).suspensionRoofFlow 1) := by
  let T := Homeomorph.addRight (1 : ZMod 2); let R := Homeomorph.refl (ZMod 2)
  have hf : ∀ x : ZMod 2, 0 < (1 : C(ZMod 2, ℝ)) x := fun _ ↦ zero_lt_one
  have hnt : Nontrivial (T.SuspensionRoofSpace 1) :=
    ⟨T.suspensionRoofMk 1 0 0, T.suspensionRoofMk 1 0 (1 / 2), fun heq ↦ absurd (congrArg Prod.snd
      ((T.existsUnique_rep_specialPhaseSpace zero_lt_one (fun _ ↦ le_rfl)
        (T.suspensionRoofMk 1 0 0)).unique (y₁ := (0, 0)) (y₂ := (0, 1 / 2))
        ⟨⟨le_rfl, zero_lt_one⟩, rfl⟩ ⟨⟨by norm_num, by norm_num⟩, heq.symm⟩)) (by norm_num)⟩
  have hue_T : IsUniquelyErgodicRegular T :=
    (isUniquelyErgodicRegular_iff_isUniquelyErgodic T).mpr isUniquelyErgodic_addRight_one_zmod2
  exact ⟨hnt,
    (T.isUniquelyErgodicRegular_iff_isUniquelyErgodicFlowRegular_suspensionRoofFlow hf).mp hue_T,
    (T.isUniquelyErgodic_iff_isUniquelyErgodicFlow_suspensionRoofFlow hf).mp
      isUniquelyErgodic_addRight_one_zmod2,
    mt (R.isUniquelyErgodicRegular_iff_isUniquelyErgodicFlowRegular_suspensionRoofFlow hf).mpr
      not_isUniquelyErgodic_id_zmod2.2,
    mt (R.isUniquelyErgodic_iff_isUniquelyErgodicFlow_suspensionRoofFlow hf).mpr
      not_isUniquelyErgodic_id_zmod2.1⟩
end ZMod2Witnesses
end MeasureTheory
end
