/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.AEMeasurableSequence
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Stationary-Target Optimal Search: Definitions and Regularity

Foundational definitions and elementary analytic/measure-theoretic properties for the
Koopman–Stone stationary-target optimal search problem on a measurable space
`(α : Type*) [MeasurableSpace α]` with search space `X : Set α` and base measure `μ : Measure α`:

1. **Target densities, allocations, and detection probability** (`Optimization.IsTargetPDF`,
   `Optimization.IsAllocation`, `Optimization.allocationCost`, `Optimization.detectionProb`).
2. **Search plans, budgets, and uniform optimality** (`Optimization.IsSearchPlan`,
   `Optimization.IsBudgetSearchPlan`, `Optimization.IsUniformlyOptimal`).
3. **Regular and exhaustive detection functions** (`Optimization.IsRegularDetection`,
   `Optimization.IsExhaustiveDetection`, `Optimization.expDetection`,
   `Optimization.expDetectionDeriv`).
4. **Marginal attractiveness, total effort, and Stone search plans**
   (`Optimization.marginalAttractiveness`, `Optimization.invMarginalAttractiveness`,
   `Optimization.totalEffort`, `Optimization.invTotalEffort`, `Optimization.stoneSearchPlan`).
5. **Searched regions, posterior densities, and additional effort**
   (`Optimization.searchedRegion`, `Optimization.posteriorDenom`, `Optimization.posteriorDensity`,
   `Optimization.additionalEffort`).

## Main declarations

- **Target densities & allocations**: `Optimization.IsTargetPDF`, `Optimization.isTargetPDF_def`,
  `Optimization.IsTargetPDF.of_measurable`, `Optimization.IsTargetPDF.aestronglyMeasurable`,
  `Optimization.IsTargetPDF.nonneg`, `Optimization.IsTargetPDF.integral_eq_one`,
  `Optimization.IsTargetPDF.integrableOn`, `Optimization.IsTargetPDF.measure_pos_of_pos`,
  `Optimization.IsAllocation`, `Optimization.isAllocation_def`,
  `Optimization.IsAllocation.of_measurable`, `Optimization.IsAllocation.aestronglyMeasurable`,
  `Optimization.IsAllocation.nonneg`, `Optimization.IsAllocation.integrableOn`,
  `Optimization.allocationCost`, `Optimization.allocationCost_def`,
  `Optimization.allocationCost_nonneg`, `Optimization.detectionProb`,
  `Optimization.detectionProb_def`, `Optimization.detectionProb_nonneg`,
  `Optimization.detectionProb_le_one`, `Optimization.one_sub_detectionProb_eq`.
- **Search plans & optimality**: `Optimization.IsSearchPlan`, `Optimization.isSearchPlan_def`,
  `Optimization.IsSearchPlan.isAllocation`, `Optimization.IsSearchPlan.monotoneOn`,
  `Optimization.IsBudgetSearchPlan`, `Optimization.isBudgetSearchPlan_def`,
  `Optimization.IsBudgetSearchPlan.isSearchPlan`, `Optimization.IsBudgetSearchPlan.cost_eq`,
  `Optimization.IsUniformlyOptimal`, `Optimization.isUniformlyOptimal_def`,
  `Optimization.IsUniformlyOptimal.isBudgetSearchPlan`, `Optimization.IsUniformlyOptimal.le`.
- **Detection functions**: `Optimization.IsRegularDetection`,
  `Optimization.isRegularDetection_def`, `Optimization.IsRegularDetection.continuousOn`,
  `Optimization.IsExhaustiveDetection`, `Optimization.isExhaustiveDetection_def`,
  `Optimization.expDetection`, `Optimization.expDetectionDeriv`,
  `Optimization.isRegularDetection_expDetection`,
  `Optimization.isExhaustiveDetection_expDetection`.
- **Stone search plan**: `Optimization.marginalAttractiveness`,
  `Optimization.marginalAttractiveness_apply`, `Optimization.invMarginalAttractiveness`,
  `Optimization.invMarginalAttractiveness_def`, `Optimization.invMarginalAttractiveness_nonneg`,
  `Optimization.totalEffort`, `Optimization.totalEffort_def`, `Optimization.totalEffort_nonneg`,
  `Optimization.invTotalEffort`, `Optimization.invTotalEffort_def`,
  `Optimization.invTotalEffort_nonneg`, `Optimization.stoneSearchPlan`,
  `Optimization.stoneSearchPlan_def`, `Optimization.stoneSearchPlan_apply_pos`,
  `Optimization.stoneSearchPlan_apply_nonpos`, `Optimization.stoneSearchPlan_nonneg`.
- **Posterior updates**: `Optimization.searchedRegion`, `Optimization.searchedRegion_def`,
  `Optimization.mem_searchedRegion_iff`, `Optimization.posteriorDenom`,
  `Optimization.posteriorDenom_def`, `Optimization.posteriorDensity`,
  `Optimization.posteriorDensity_def`, `Optimization.posteriorDensity_apply`,
  `Optimization.additionalEffort`, `Optimization.additionalEffort_apply`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Optimization

/-! ### 1. Target densities, allocations, and detection probability -/

section Allocations

/-- A function `π : α → ℝ` is a target probability density on `(X, μ)` if `π` is a.e. strongly
measurable on `(X, μ)`, nonnegative on `X`, and integrates to `1` over `X` with respect to
`μ`. -/
def IsTargetPDF {α : Type*} [MeasurableSpace α] (X : Set α) (μ : Measure α) (π : α → ℝ) : Prop :=
  AEStronglyMeasurable π (μ.restrict X) ∧ (∀ x ∈ X, 0 ≤ π x) ∧ ∫ x in X, π x ∂μ = 1

/-- Definitional unfolding of `Optimization.IsTargetPDF`. -/
theorem isTargetPDF_def {α : Type*} [MeasurableSpace α] (X : Set α) (μ : Measure α)
    (π : α → ℝ) :
    IsTargetPDF X μ π ↔
      AEStronglyMeasurable π (μ.restrict X) ∧ (∀ x ∈ X, 0 ≤ π x) ∧ ∫ x in X, π x ∂μ = 1 := by
  rfl

@[simp, grind =]
theorem isTargetPDF_iff {α : Type*} [MeasurableSpace α] {X : Set α} {μ : Measure α}
    {π : α → ℝ} :
    IsTargetPDF X μ π ↔
      AEStronglyMeasurable π (μ.restrict X) ∧ (∀ x ∈ X, 0 ≤ π x) ∧ ∫ x in X, π x ∂μ = 1 := by
  rfl

/-- Constructor for `Optimization.IsTargetPDF` from global `Measurable π`. -/
theorem IsTargetPDF.of_measurable {α : Type*} [MeasurableSpace α] {X : Set α} {μ : Measure α}
    {π : α → ℝ} (hm : Measurable π) (hnn : ∀ x ∈ X, 0 ≤ π x)
    (hint : ∫ x in X, π x ∂μ = 1) :
    IsTargetPDF X μ π :=
  ⟨hm.aestronglyMeasurable, hnn, hint⟩

/-- Almost-everywhere strong measurability of a target probability density on `μ.restrict X`. -/
theorem IsTargetPDF.aestronglyMeasurable {α : Type*} [MeasurableSpace α] {X : Set α}
    {μ : Measure α} {π : α → ℝ} (hπ : IsTargetPDF X μ π) :
    AEStronglyMeasurable π (μ.restrict X) :=
  hπ.1

/-- Nonnegativity of a target probability density on `X`. -/
theorem IsTargetPDF.nonneg {α : Type*} [MeasurableSpace α] {X : Set α} {μ : Measure α}
    {π : α → ℝ} (hπ : IsTargetPDF X μ π) {x : α} (hx : x ∈ X) : 0 ≤ π x :=
  hπ.2.1 x hx

/-- Total integral of a target probability density over `X` equals `1`. -/
theorem IsTargetPDF.integral_eq_one {α : Type*} [MeasurableSpace α] {X : Set α} {μ : Measure α}
    {π : α → ℝ} (hπ : IsTargetPDF X μ π) : ∫ x in X, π x ∂μ = 1 :=
  hπ.2.2

/-- A target probability density on `(X, μ)` is `μ`-integrable on `X`. -/
theorem IsTargetPDF.integrableOn {α : Type*} [MeasurableSpace α] {X : Set α} {μ : Measure α}
    {π : α → ℝ} (hπ : IsTargetPDF X μ π) : IntegrableOn π X μ :=
  Integrable.of_integral_ne_zero (by rw [hπ.integral_eq_one]; exact one_ne_zero)

private theorem ae_restrict_nonneg_of_aestronglyMeasurable {α : Type*} [MeasurableSpace α]
    {X : Set α} (μ : Measure α) {f : α → ℝ} (hm : AEStronglyMeasurable f (μ.restrict X))
    (hnn : ∀ x ∈ X, 0 ≤ f x) :
    ∀ᵐ x ∂(μ.restrict X), 0 ≤ f x := by
  let ft : α → ℝ := hm.mk f
  have hft_meas : Measurable ft := hm.measurable_mk
  have hae : f =ᵐ[μ.restrict X] ft := hm.ae_eq_mk
  have hS : MeasurableSet {x : α | ft x < 0} := measurableSet_lt hft_meas measurable_const
  have hsub : {x : α | ft x < 0} ∩ X ⊆ {x : α | f x ≠ ft x} := by
    intro x ⟨hlt, hxX⟩ heq
    simp only [mem_ofPred_eq] at hlt
    rw [← heq] at hlt
    exact (not_lt.mpr (hnn x hxX)) hlt
  have hzero : (μ.restrict X) {x : α | ft x < 0} = 0 := by
    rw [Measure.restrict_apply hS, ← Measure.restrict_eq_self μ inter_subset_right]
    exact measure_mono_null hsub (ae_iff.mp hae)
  have hset : {a : α | ¬ 0 ≤ ft a} = {x : α | ft x < 0} := by
    ext x
    exact not_le
  have hae_ft : ∀ᵐ x ∂(μ.restrict X), 0 ≤ ft x := ae_iff.mpr (hset ▸ hzero)
  filter_upwards [hae, hae_ft] with x heq hft
  rwa [heq]

/-- Almost-everywhere nonnegativity of a target probability density on `μ.restrict X`. -/
theorem IsTargetPDF.ae_nonneg {α : Type*} [MeasurableSpace α] {X : Set α} {μ : Measure α}
    {π : α → ℝ} (hπ : IsTargetPDF X μ π) : ∀ᵐ x ∂(μ.restrict X), 0 ≤ π x :=
  ae_restrict_nonneg_of_aestronglyMeasurable μ hπ.aestronglyMeasurable hπ.2.1

/-- The positivity locus `{x ∈ X | 0 < π x}` of a target probability density has positive
`μ`-measure. -/
theorem IsTargetPDF.measure_pos_of_pos {α : Type*} [MeasurableSpace α] {X : Set α}
    {μ : Measure α} {π : α → ℝ} (hπ : IsTargetPDF X μ π) :
    0 < μ {x ∈ X | 0 < π x} := by
  by_contra hnot
  have hzero : μ {x ∈ X | 0 < π x} = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hnot)
  let πt : α → ℝ := hπ.aestronglyMeasurable.mk π
  have hπt_meas : Measurable πt := hπ.aestronglyMeasurable.measurable_mk
  have hae : π =ᵐ[μ.restrict X] πt := hπ.aestronglyMeasurable.ae_eq_mk
  have hS : MeasurableSet {x : α | 0 < πt x} := measurableSet_lt measurable_const hπt_meas
  have hsub : {x : α | 0 < πt x} ∩ X ⊆ {x ∈ X | 0 < π x} ∪ {x : α | π x ≠ πt x} := by
    intro x ⟨hpos, hxX⟩
    simp only [mem_ofPred_eq] at hpos
    by_cases heq : π x = πt x
    · exact Or.inl ⟨hxX, heq ▸ hpos⟩
    · exact Or.inr heq
  have hres : (μ.restrict X) {x ∈ X | 0 < π x} = 0 :=
    nonpos_iff_eq_zero.mp ((Measure.restrict_le_self _).trans_eq hzero)
  have hzero' : (μ.restrict X) {x : α | 0 < πt x} = 0 := by
    rw [Measure.restrict_apply hS, ← Measure.restrict_eq_self μ inter_subset_right]
    exact measure_mono_null hsub (measure_union_null hres (ae_iff.mp hae))
  have hset : {a : α | ¬ πt a ≤ 0} = {x : α | 0 < πt x} := by
    ext x
    exact not_le
  have hae_πt : ∀ᵐ x ∂(μ.restrict X), πt x ≤ 0 := ae_iff.mpr (hset ▸ hzero')
  have hae_π : ∀ᵐ x ∂(μ.restrict X), π x ≤ 0 := by
    filter_upwards [hae, hae_πt] with x heq hle
    rwa [heq]
  have hint : ∫ x in X, π x ∂μ ≤ 0 := integral_nonpos_of_ae hae_π
  linarith [hπ.integral_eq_one]

/-- The positivity locus `{x | 0 < π x}` of a target probability density has positive
`μ.restrict X`-measure. -/
theorem IsTargetPDF.measure_restrict_pos_of_pos {α : Type*} [MeasurableSpace α] {X : Set α}
    {μ : Measure α} {π : α → ℝ} (hπ : IsTargetPDF X μ π) :
    0 < (μ.restrict X) {x | 0 < π x} := by
  by_contra hnot
  have hzero : (μ.restrict X) {x | 0 < π x} = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hnot)
  have hset : {a : α | ¬ π a ≤ 0} = {x : α | 0 < π x} := by
    ext x
    exact not_le
  have hae : ∀ᵐ x ∂(μ.restrict X), π x ≤ 0 := ae_iff.mpr (hset ▸ hzero)
  have hint : ∫ x in X, π x ∂μ ≤ 0 := integral_nonpos_of_ae hae
  linarith [hπ.integral_eq_one]

/-- A function `f : α → ℝ` is an effort allocation on `(X, μ)` if `f` is a.e. strongly measurable
on `(X, μ)`, `0 ≤ f x` for all `x ∈ X`, and `f` is `μ`-integrable on `X`. -/
def IsAllocation {α : Type*} [MeasurableSpace α] (X : Set α) (μ : Measure α) (f : α → ℝ) : Prop :=
  AEStronglyMeasurable f (μ.restrict X) ∧ (∀ x ∈ X, 0 ≤ f x) ∧ IntegrableOn f X μ

/-- Definitional unfolding of `Optimization.IsAllocation`. -/
theorem isAllocation_def {α : Type*} [MeasurableSpace α] (X : Set α) (μ : Measure α)
    (f : α → ℝ) :
    IsAllocation X μ f ↔
      AEStronglyMeasurable f (μ.restrict X) ∧ (∀ x ∈ X, 0 ≤ f x) ∧ IntegrableOn f X μ := by
  rfl

@[simp, grind =]
theorem isAllocation_iff {α : Type*} [MeasurableSpace α] {X : Set α} {μ : Measure α}
    {f : α → ℝ} :
    IsAllocation X μ f ↔
      AEStronglyMeasurable f (μ.restrict X) ∧ (∀ x ∈ X, 0 ≤ f x) ∧ IntegrableOn f X μ := by
  rfl

/-- Constructor for `Optimization.IsAllocation` from global `Measurable f`. -/
theorem IsAllocation.of_measurable {α : Type*} [MeasurableSpace α] {X : Set α} {μ : Measure α}
    {f : α → ℝ} (hm : Measurable f) (hnn : ∀ x ∈ X, 0 ≤ f x) (hint : IntegrableOn f X μ) :
    IsAllocation X μ f :=
  ⟨hm.aestronglyMeasurable, hnn, hint⟩

/-- Almost-everywhere strong measurability of an effort allocation on `μ.restrict X`. -/
theorem IsAllocation.aestronglyMeasurable {α : Type*} [MeasurableSpace α] {X : Set α}
    {μ : Measure α} {f : α → ℝ} (hf : IsAllocation X μ f) :
    AEStronglyMeasurable f (μ.restrict X) :=
  hf.1

/-- Nonnegativity of an effort allocation on `X`. -/
theorem IsAllocation.nonneg {α : Type*} [MeasurableSpace α] {X : Set α} {μ : Measure α}
    {f : α → ℝ} (hf : IsAllocation X μ f) {x : α} (hx : x ∈ X) : 0 ≤ f x :=
  hf.2.1 x hx

/-- Integrability of an effort allocation on `(X, μ)`. -/
theorem IsAllocation.integrableOn {α : Type*} [MeasurableSpace α] {X : Set α} {μ : Measure α}
    {f : α → ℝ} (hf : IsAllocation X μ f) : IntegrableOn f X μ :=
  hf.2.2

/-- Almost-everywhere nonnegativity of an effort allocation on `μ.restrict X`. -/
theorem IsAllocation.ae_nonneg {α : Type*} [MeasurableSpace α] {X : Set α} {μ : Measure α}
    {f : α → ℝ} (hf : IsAllocation X μ f) : ∀ᵐ x ∂(μ.restrict X), 0 ≤ f x :=
  ae_restrict_nonneg_of_aestronglyMeasurable μ hf.aestronglyMeasurable hf.2.1

/-- The zero function is an effort allocation on `(X, μ)`. -/
theorem isAllocation_zero {α : Type*} [MeasurableSpace α] (X : Set α) (μ : Measure α) :
    IsAllocation X μ 0 :=
  ⟨aestronglyMeasurable_zero, fun _ _ ↦ le_rfl, integrableOn_zero⟩

/-- Sum of two effort allocations is an effort allocation. -/
theorem IsAllocation.add {α : Type*} [MeasurableSpace α] {X : Set α} {μ : Measure α}
    {f g : α → ℝ} (hf : IsAllocation X μ f) (hg : IsAllocation X μ g) :
    IsAllocation X μ (f + g) :=
  ⟨hf.aestronglyMeasurable.add hg.aestronglyMeasurable,
    fun _ hx ↦ add_nonneg (hf.nonneg hx) (hg.nonneg hx), hf.integrableOn.add hg.integrableOn⟩

/-- Nonnegative scalar multiple of an effort allocation is an effort allocation. -/
theorem IsAllocation.smul {α : Type*} [MeasurableSpace α] {X : Set α} {μ : Measure α}
    {c : ℝ} (hc : 0 ≤ c) {f : α → ℝ} (hf : IsAllocation X μ f) :
    IsAllocation X μ (c • f) :=
  ⟨hf.aestronglyMeasurable.const_smul c, fun _ hx ↦ mul_nonneg hc (hf.nonneg hx),
    hf.integrableOn.smul c⟩

/-- Total linear effort cost `∫ x in X, f x ∂μ` of an allocation `f`. -/
noncomputable def allocationCost {α : Type*} [MeasurableSpace α] (X : Set α) (μ : Measure α)
    (f : α → ℝ) : ℝ :=
  ∫ x in X, f x ∂μ

/-- Definitional unfolding of `Optimization.allocationCost`. -/
theorem allocationCost_def {α : Type*} [MeasurableSpace α] (X : Set α) (μ : Measure α)
    (f : α → ℝ) :
    allocationCost X μ f = ∫ x in X, f x ∂μ := by
  rfl

/-- Total effort cost of the zero allocation vanishes. -/
@[simp]
theorem allocationCost_zero {α : Type*} [MeasurableSpace α] (X : Set α) (μ : Measure α) :
    allocationCost X μ 0 = 0 := by
  simp [allocationCost_def]

/-- Total effort cost of an allocation on `(X, μ)` is nonnegative. -/
theorem allocationCost_nonneg {α : Type*} [MeasurableSpace α] {X : Set α} {μ : Measure α}
    {f : α → ℝ} (hf : IsAllocation X μ f) :
    0 ≤ allocationCost X μ f := by
  rw [allocationCost_def]
  exact integral_nonneg_of_ae hf.ae_nonneg

/-- Additivity of `Optimization.allocationCost` on effort allocations. -/
theorem allocationCost_add {α : Type*} [MeasurableSpace α] {X : Set α} {μ : Measure α}
    {f g : α → ℝ} (hf : IsAllocation X μ f) (hg : IsAllocation X μ g) :
    allocationCost X μ (f + g) = allocationCost X μ f + allocationCost X μ g := by
  rw [allocationCost_def, allocationCost_def, allocationCost_def]
  exact integral_add hf.integrableOn hg.integrableOn

/-- Homogeneity of `Optimization.allocationCost` under scalar multiplication. -/
theorem allocationCost_smul {α : Type*} [MeasurableSpace α] (X : Set α) (μ : Measure α)
    (c : ℝ) (f : α → ℝ) :
    allocationCost X μ (c • f) = c * allocationCost X μ f := by
  simp only [allocationCost_def, Pi.smul_apply, smul_eq_mul]
  rw [integral_const_mul]

/-- Monotonicity of `Optimization.allocationCost` on a measurable set `X`. -/
theorem allocationCost_mono {α : Type*} [MeasurableSpace α] {X : Set α} (hX : MeasurableSet X)
    {μ : Measure α} {f g : α → ℝ} (hf : IsAllocation X μ f) (hg : IsAllocation X μ g)
    (hle : ∀ x ∈ X, f x ≤ g x) :
    allocationCost X μ f ≤ allocationCost X μ g := by
  rw [allocationCost_def, allocationCost_def]
  exact setIntegral_mono_on hf.integrableOn hg.integrableOn hX hle

/-- Detection probability `∫ x in X, d x (f x) * π x ∂μ` under detection function `d`, target
density `π`, and effort allocation `f`. -/
noncomputable def detectionProb {α : Type*} [MeasurableSpace α] (X : Set α) (μ : Measure α)
    (d : α → ℝ → ℝ) (π f : α → ℝ) : ℝ :=
  ∫ x in X, d x (f x) * π x ∂μ

/-- Definitional unfolding of `Optimization.detectionProb`. -/
theorem detectionProb_def {α : Type*} [MeasurableSpace α] (X : Set α) (μ : Measure α)
    (d : α → ℝ → ℝ) (π f : α → ℝ) :
    detectionProb X μ d π f = ∫ x in X, d x (f x) * π x ∂μ := by
  rfl

end Allocations

/-! ### 2. Search plans, budgets, and uniform optimality -/

section SearchPlans

/-- A search plan `φ : α → ℝ → ℝ` on `(X, μ)` assigns an effort allocation `φ · t` at every
time `t ≥ 0` and accumulates effort monotonically in `t` on `[0, ∞)` at every point `x ∈ X`. -/
def IsSearchPlan {α : Type*} [MeasurableSpace α] (X : Set α) (μ : Measure α)
    (φ : α → ℝ → ℝ) : Prop :=
  (∀ t ≥ 0, IsAllocation X μ (fun x ↦ φ x t)) ∧ (∀ x ∈ X, MonotoneOn (φ x) (Set.Ici 0))

/-- Definitional unfolding of `Optimization.IsSearchPlan`. -/
theorem isSearchPlan_def {α : Type*} [MeasurableSpace α] (X : Set α) (μ : Measure α)
    (φ : α → ℝ → ℝ) :
    IsSearchPlan X μ φ ↔
      (∀ t ≥ 0, IsAllocation X μ (fun x ↦ φ x t)) ∧ (∀ x ∈ X, MonotoneOn (φ x) (Set.Ici 0)) := by
  rfl

@[simp, grind =]
theorem isSearchPlan_iff {α : Type*} [MeasurableSpace α] {X : Set α} {μ : Measure α}
    {φ : α → ℝ → ℝ} :
    IsSearchPlan X μ φ ↔
      (∀ t ≥ 0, IsAllocation X μ (fun x ↦ φ x t)) ∧ (∀ x ∈ X, MonotoneOn (φ x) (Set.Ici 0)) := by
  rfl

/-- Time-slice effort allocation of a search plan at `t ≥ 0`. -/
theorem IsSearchPlan.isAllocation {α : Type*} [MeasurableSpace α] {X : Set α} {μ : Measure α}
    {φ : α → ℝ → ℝ} (hφ : IsSearchPlan X μ φ) {t : ℝ} (ht : 0 ≤ t) :
    IsAllocation X μ (fun x ↦ φ x t) :=
  hφ.1 t ht

/-- Pointwise monotonicity in time on `[0, ∞)` of a search plan on `X`. -/
theorem IsSearchPlan.monotoneOn {α : Type*} [MeasurableSpace α] {X : Set α} {μ : Measure α}
    {φ : α → ℝ → ℝ} (hφ : IsSearchPlan X μ φ) {x : α} (hx : x ∈ X) :
    MonotoneOn (φ x) (Set.Ici 0) :=
  hφ.2 x hx

/-- Pointwise nonnegativity of a search plan on `X × [0, ∞)`. -/
theorem IsSearchPlan.nonneg {α : Type*} [MeasurableSpace α] {X : Set α} {μ : Measure α}
    {φ : α → ℝ → ℝ} (hφ : IsSearchPlan X μ φ) {x : α} (hx : x ∈ X) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ φ x t :=
  (hφ.isAllocation ht).nonneg hx

/-- A search plan `φ` belongs to the budget class `E` on `(X, μ)` if `φ` is a search plan and
its total effort cost at every `t ≥ 0` equals `E t`. -/
def IsBudgetSearchPlan {α : Type*} [MeasurableSpace α] (X : Set α) (μ : Measure α)
    (E : ℝ → ℝ) (φ : α → ℝ → ℝ) : Prop :=
  IsSearchPlan X μ φ ∧ ∀ t ≥ 0, allocationCost X μ (fun x ↦ φ x t) = E t

/-- Definitional unfolding of `Optimization.IsBudgetSearchPlan`. -/
theorem isBudgetSearchPlan_def {α : Type*} [MeasurableSpace α] (X : Set α) (μ : Measure α)
    (E : ℝ → ℝ) (φ : α → ℝ → ℝ) :
    IsBudgetSearchPlan X μ E φ ↔
      IsSearchPlan X μ φ ∧ ∀ t ≥ 0, allocationCost X μ (fun x ↦ φ x t) = E t := by
  rfl

@[simp, grind =]
theorem isBudgetSearchPlan_iff {α : Type*} [MeasurableSpace α] {X : Set α} {μ : Measure α}
    {E : ℝ → ℝ} {φ : α → ℝ → ℝ} :
    IsBudgetSearchPlan X μ E φ ↔
      IsSearchPlan X μ φ ∧ ∀ t ≥ 0, allocationCost X μ (fun x ↦ φ x t) = E t := by
  rfl

/-- Underlying search plan of a budget-constrained search plan. -/
theorem IsBudgetSearchPlan.isSearchPlan {α : Type*} [MeasurableSpace α] {X : Set α}
    {μ : Measure α} {E : ℝ → ℝ} {φ : α → ℝ → ℝ} (hφ : IsBudgetSearchPlan X μ E φ) :
    IsSearchPlan X μ φ :=
  hφ.1

/-- Budget equality at time `t ≥ 0` for a budget-constrained search plan. -/
theorem IsBudgetSearchPlan.cost_eq {α : Type*} [MeasurableSpace α] {X : Set α} {μ : Measure α}
    {E : ℝ → ℝ} {φ : α → ℝ → ℝ} (hφ : IsBudgetSearchPlan X μ E φ) {t : ℝ} (ht : 0 ≤ t) :
    allocationCost X μ (fun x ↦ φ x t) = E t :=
  hφ.2 t ht

/-- A search plan `φstar` is uniformly optimal for `(d, π, E)` on `(X, μ)` if `φstar` satisfies
the budget `E` and maximizes detection probability at every time `t ≥ 0` among all search plans
with budget `E`. -/
def IsUniformlyOptimal {α : Type*} [MeasurableSpace α] (X : Set α) (μ : Measure α)
    (d : α → ℝ → ℝ) (π : α → ℝ) (E : ℝ → ℝ) (φstar : α → ℝ → ℝ) : Prop :=
  IsBudgetSearchPlan X μ E φstar ∧
    ∀ φ, IsBudgetSearchPlan X μ E φ →
      ∀ t ≥ 0, detectionProb X μ d π (fun x ↦ φ x t) ≤ detectionProb X μ d π (fun x ↦ φstar x t)

/-- Definitional unfolding of `Optimization.IsUniformlyOptimal`. -/
theorem isUniformlyOptimal_def {α : Type*} [MeasurableSpace α] (X : Set α) (μ : Measure α)
    (d : α → ℝ → ℝ) (π : α → ℝ) (E : ℝ → ℝ) (φstar : α → ℝ → ℝ) :
    IsUniformlyOptimal X μ d π E φstar ↔
      IsBudgetSearchPlan X μ E φstar ∧
        ∀ φ, IsBudgetSearchPlan X μ E φ →
          ∀ t ≥ 0,
            detectionProb X μ d π (fun x ↦ φ x t) ≤ detectionProb X μ d π (fun x ↦ φstar x t) := by
  rfl

@[simp, grind =]
theorem isUniformlyOptimal_iff {α : Type*} [MeasurableSpace α] {X : Set α} {μ : Measure α}
    {d : α → ℝ → ℝ} {π : α → ℝ} {E : ℝ → ℝ} {φstar : α → ℝ → ℝ} :
    IsUniformlyOptimal X μ d π E φstar ↔
      IsBudgetSearchPlan X μ E φstar ∧
        ∀ φ, IsBudgetSearchPlan X μ E φ →
          ∀ t ≥ 0,
            detectionProb X μ d π (fun x ↦ φ x t) ≤ detectionProb X μ d π (fun x ↦ φstar x t) := by
  rfl

/-- Budget-feasibility of a uniformly optimal search plan. -/
theorem IsUniformlyOptimal.isBudgetSearchPlan {α : Type*} [MeasurableSpace α] {X : Set α}
    {μ : Measure α} {d : α → ℝ → ℝ} {π : α → ℝ} {E : ℝ → ℝ} {φstar : α → ℝ → ℝ}
    (h : IsUniformlyOptimal X μ d π E φstar) :
    IsBudgetSearchPlan X μ E φstar :=
  h.1

/-- Pointwise-in-time optimality of a uniformly optimal search plan against any competing plan in
the same budget class. -/
theorem IsUniformlyOptimal.le {α : Type*} [MeasurableSpace α] {X : Set α} {μ : Measure α}
    {d : α → ℝ → ℝ} {π : α → ℝ} {E : ℝ → ℝ} {φstar : α → ℝ → ℝ}
    (h : IsUniformlyOptimal X μ d π E φstar) {φ : α → ℝ → ℝ}
    (hφ : IsBudgetSearchPlan X μ E φ) {t : ℝ} (ht : 0 ≤ t) :
    detectionProb X μ d π (fun x ↦ φ x t) ≤ detectionProb X μ d π (fun x ↦ φstar x t) :=
  h.2 φ hφ t ht

end SearchPlans

/-! ### 3. Regular and exhaustive detection functions -/

section DetectionFunctions

/-- A pair `(d, dy)` of detection probability and effort-derivative functions is regular on `X` if
on `X × [0, ∞)` we have `0 ≤ d x y ≤ 1`, `d x 0 = 0`, spatial measurability of `d · y` and
`dy · y`, continuity of `dy x` on `[0, ∞)`, right/interior differentiability `HasDerivWithinAt` of
`d x` with derivative `dy x y`, strict positivity `0 < dy x y`, and strict antitonicity of
`dy x` on `[0, ∞)`. -/
def IsRegularDetection {α : Type*} [MeasurableSpace α] (X : Set α)
    (d dy : α → ℝ → ℝ) : Prop :=
  (∀ x ∈ X, ∀ y ≥ 0, 0 ≤ d x y ∧ d x y ≤ 1) ∧
    (∀ x ∈ X, d x 0 = 0) ∧
    (∀ y ≥ 0, Measurable (fun x ↦ d x y)) ∧
    (∀ y ≥ 0, Measurable (fun x ↦ dy x y)) ∧
    (∀ x ∈ X, ContinuousOn (dy x) (Set.Ici 0)) ∧
    (∀ x ∈ X, ∀ y ≥ 0, HasDerivWithinAt (d x) (dy x y) (Set.Ici 0) y) ∧
    (∀ x ∈ X, ∀ y ≥ 0, 0 < dy x y) ∧
    (∀ x ∈ X, StrictAntiOn (dy x) (Set.Ici 0))

/-- Definitional unfolding of `Optimization.IsRegularDetection`. -/
theorem isRegularDetection_def {α : Type*} [MeasurableSpace α] (X : Set α)
    (d dy : α → ℝ → ℝ) :
    IsRegularDetection X d dy ↔
      (∀ x ∈ X, ∀ y ≥ 0, 0 ≤ d x y ∧ d x y ≤ 1) ∧
        (∀ x ∈ X, d x 0 = 0) ∧
        (∀ y ≥ 0, Measurable (fun x ↦ d x y)) ∧
        (∀ y ≥ 0, Measurable (fun x ↦ dy x y)) ∧
        (∀ x ∈ X, ContinuousOn (dy x) (Set.Ici 0)) ∧
        (∀ x ∈ X, ∀ y ≥ 0, HasDerivWithinAt (d x) (dy x y) (Set.Ici 0) y) ∧
        (∀ x ∈ X, ∀ y ≥ 0, 0 < dy x y) ∧
        (∀ x ∈ X, StrictAntiOn (dy x) (Set.Ici 0)) := by
  rfl

@[simp, grind =]
theorem isRegularDetection_iff {α : Type*} [MeasurableSpace α] {X : Set α}
    {d dy : α → ℝ → ℝ} :
    IsRegularDetection X d dy ↔
      (∀ x ∈ X, ∀ y ≥ 0, 0 ≤ d x y ∧ d x y ≤ 1) ∧
        (∀ x ∈ X, d x 0 = 0) ∧
        (∀ y ≥ 0, Measurable (fun x ↦ d x y)) ∧
        (∀ y ≥ 0, Measurable (fun x ↦ dy x y)) ∧
        (∀ x ∈ X, ContinuousOn (dy x) (Set.Ici 0)) ∧
        (∀ x ∈ X, ∀ y ≥ 0, HasDerivWithinAt (d x) (dy x y) (Set.Ici 0) y) ∧
        (∀ x ∈ X, ∀ y ≥ 0, 0 < dy x y) ∧
        (∀ x ∈ X, StrictAntiOn (dy x) (Set.Ici 0)) := by
  rfl

/-- Unit-interval bounds `0 ≤ d x y ∧ d x y ≤ 1` on `X × [0, ∞)`. -/
theorem IsRegularDetection.bound {α : Type*} [MeasurableSpace α] {X : Set α}
    {d dy : α → ℝ → ℝ} (hd : IsRegularDetection X d dy) {x : α} (hx : x ∈ X)
    {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ d x y ∧ d x y ≤ 1 :=
  hd.1 x hx y hy

/-- Nonnegativity `0 ≤ d x y` on `X × [0, ∞)`. -/
theorem IsRegularDetection.nonneg {α : Type*} [MeasurableSpace α] {X : Set α}
    {d dy : α → ℝ → ℝ} (hd : IsRegularDetection X d dy) {x : α} (hx : x ∈ X)
    {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ d x y :=
  (hd.bound hx hy).1

/-- Upper bound `d x y ≤ 1` on `X × [0, ∞)`. -/
theorem IsRegularDetection.le_one {α : Type*} [MeasurableSpace α] {X : Set α}
    {d dy : α → ℝ → ℝ} (hd : IsRegularDetection X d dy) {x : α} (hx : x ∈ X)
    {y : ℝ} (hy : 0 ≤ y) :
    d x y ≤ 1 :=
  (hd.bound hx hy).2

/-- Zero-effort boundary condition `d x 0 = 0` on `X`. -/
theorem IsRegularDetection.zero {α : Type*} [MeasurableSpace α] {X : Set α}
    {d dy : α → ℝ → ℝ} (hd : IsRegularDetection X d dy) {x : α} (hx : x ∈ X) :
    d x 0 = 0 :=
  hd.2.1 x hx

/-- Spatial measurability of `x ↦ d x y` for `y ≥ 0`. -/
theorem IsRegularDetection.measurable_fst {α : Type*} [MeasurableSpace α] {X : Set α}
    {d dy : α → ℝ → ℝ} (hd : IsRegularDetection X d dy) {y : ℝ} (hy : 0 ≤ y) :
    Measurable (fun x ↦ d x y) :=
  hd.2.2.1 y hy

/-- Spatial measurability of `x ↦ dy x y` for `y ≥ 0`. -/
theorem IsRegularDetection.measurable_deriv_fst {α : Type*} [MeasurableSpace α] {X : Set α}
    {d dy : α → ℝ → ℝ} (hd : IsRegularDetection X d dy) {y : ℝ} (hy : 0 ≤ y) :
    Measurable (fun x ↦ dy x y) :=
  hd.2.2.2.1 y hy

/-- Continuity of `y ↦ dy x y` on `[0, ∞)` for `x ∈ X`. -/
theorem IsRegularDetection.continuousOn_deriv {α : Type*} [MeasurableSpace α] {X : Set α}
    {d dy : α → ℝ → ℝ} (hd : IsRegularDetection X d dy) {x : α} (hx : x ∈ X) :
    ContinuousOn (dy x) (Set.Ici 0) :=
  hd.2.2.2.2.1 x hx

/-- Derivative within `[0, ∞)` of `y ↦ d x y` at `y ≥ 0` for `x ∈ X`. -/
theorem IsRegularDetection.hasDerivWithinAt {α : Type*} [MeasurableSpace α] {X : Set α}
    {d dy : α → ℝ → ℝ} (hd : IsRegularDetection X d dy) {x : α} (hx : x ∈ X)
    {y : ℝ} (hy : 0 ≤ y) :
    HasDerivWithinAt (d x) (dy x y) (Set.Ici 0) y :=
  hd.2.2.2.2.2.1 x hx y hy

/-- Strict positivity `0 < dy x y` on `X × [0, ∞)`. -/
theorem IsRegularDetection.deriv_pos {α : Type*} [MeasurableSpace α] {X : Set α}
    {d dy : α → ℝ → ℝ} (hd : IsRegularDetection X d dy) {x : α} (hx : x ∈ X)
    {y : ℝ} (hy : 0 ≤ y) :
    0 < dy x y :=
  hd.2.2.2.2.2.2.1 x hx y hy

/-- Strict antitonicity of `y ↦ dy x y` on `[0, ∞)` for `x ∈ X`. -/
theorem IsRegularDetection.strictAntiOn_deriv {α : Type*} [MeasurableSpace α] {X : Set α}
    {d dy : α → ℝ → ℝ} (hd : IsRegularDetection X d dy) {x : α} (hx : x ∈ X) :
    StrictAntiOn (dy x) (Set.Ici 0) :=
  hd.2.2.2.2.2.2.2 x hx

/-- Continuity of `y ↦ d x y` on `[0, ∞)` for `x ∈ X`. -/
theorem IsRegularDetection.continuousOn {α : Type*} [MeasurableSpace α] {X : Set α}
    {d dy : α → ℝ → ℝ} (hd : IsRegularDetection X d dy) {x : α} (hx : x ∈ X) :
    ContinuousOn (d x) (Set.Ici 0) :=
  fun _ hy ↦ (hd.hasDerivWithinAt hx hy).continuousWithinAt

/-- Strict monotonicity of `y ↦ d x y` on `[0, ∞)` for `x ∈ X`. -/
theorem IsRegularDetection.strictMonoOn {α : Type*} [MeasurableSpace α] {X : Set α}
    {d dy : α → ℝ → ℝ} (hd : IsRegularDetection X d dy) {x : α} (hx : x ∈ X) :
    StrictMonoOn (d x) (Set.Ici 0) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0) (hd.continuousOn hx)
    (fun _ hy ↦ (hd.hasDerivWithinAt hx (interior_subset hy)).mono interior_subset)
    (fun _ hy ↦ hd.deriv_pos hx (interior_subset hy))

/-- Monotonicity of `y ↦ d x y` on `[0, ∞)` for `x ∈ X`. -/
theorem IsRegularDetection.monotoneOn {α : Type*} [MeasurableSpace α] {X : Set α}
    {d dy : α → ℝ → ℝ} (hd : IsRegularDetection X d dy) {x : α} (hx : x ∈ X) :
    MonotoneOn (d x) (Set.Ici 0) :=
  (hd.strictMonoOn hx).monotoneOn

/-- A detection function `d` is exhaustive on `X` if `d x y → 1` as `y → ∞` for every `x ∈ X`. -/
def IsExhaustiveDetection {α : Type*} (X : Set α) (d : α → ℝ → ℝ) : Prop :=
  ∀ x ∈ X, Tendsto (d x) atTop (𝓝 1)

/-- Definitional unfolding of `Optimization.IsExhaustiveDetection`. -/
theorem isExhaustiveDetection_def {α : Type*} (X : Set α) (d : α → ℝ → ℝ) :
    IsExhaustiveDetection X d ↔ ∀ x ∈ X, Tendsto (d x) atTop (𝓝 1) := by
  rfl

@[simp, grind =]
theorem isExhaustiveDetection_iff {α : Type*} {X : Set α} {d : α → ℝ → ℝ} :
    IsExhaustiveDetection X d ↔ ∀ x ∈ X, Tendsto (d x) atTop (𝓝 1) := by
  rfl

/-- Asymptotic certainty of detection as effort tends to infinity at `x ∈ X`. -/
theorem IsExhaustiveDetection.tendsto {α : Type*} {X : Set α} {d : α → ℝ → ℝ}
    (hd : IsExhaustiveDetection X d) {x : α} (hx : x ∈ X) :
    Tendsto (d x) atTop (𝓝 1) :=
  hd x hx

/-- Homogeneous exponential detection function `d_α(x, y) := 1 - exp (-α * y)`. -/
noncomputable def expDetection (α : ℝ) {β : Type*} (_ : β) (y : ℝ) : ℝ :=
  1 - Real.exp (-α * y)

/-- Definitional unfolding of `Optimization.expDetection`. -/
theorem expDetection_def (α : ℝ) {β : Type*} (x : β) (y : ℝ) :
    expDetection α x y = 1 - Real.exp (-α * y) := by
  rfl

/-- Evaluation of `Optimization.expDetection`. -/
@[simp, grind =]
theorem expDetection_apply (α : ℝ) {β : Type*} (x : β) (y : ℝ) :
    expDetection α x y = 1 - Real.exp (-α * y) := by
  rfl

/-- Effort derivative `α * exp (-α * y)` of the homogeneous exponential detection function. -/
noncomputable def expDetectionDeriv (α : ℝ) {β : Type*} (_ : β) (y : ℝ) : ℝ :=
  α * Real.exp (-α * y)

/-- Definitional unfolding of `Optimization.expDetectionDeriv`. -/
theorem expDetectionDeriv_def (α : ℝ) {β : Type*} (x : β) (y : ℝ) :
    expDetectionDeriv α x y = α * Real.exp (-α * y) := by
  rfl

/-- Evaluation of `Optimization.expDetectionDeriv`. -/
@[simp, grind =]
theorem expDetectionDeriv_apply (α : ℝ) {β : Type*} (x : β) (y : ℝ) :
    expDetectionDeriv α x y = α * Real.exp (-α * y) := by
  rfl

/-- For any positive rate `α > 0`, the exponential detection pair
`(expDetection α, expDetectionDeriv α)` is regular on any subset `X`. -/
theorem isRegularDetection_expDetection {β : Type*} [MeasurableSpace β] (X : Set β)
    {α : ℝ} (hα : 0 < α) :
    IsRegularDetection X (expDetection α) (expDetectionDeriv α) := by
  have hfun : ∀ x : β, expDetection α x = fun y : ℝ ↦ 1 - Real.exp (-α * y) :=
    fun x ↦ funext fun y ↦ expDetection_apply α x y
  have hfun_deriv : ∀ x : β, expDetectionDeriv α x = fun y : ℝ ↦ α * Real.exp (-α * y) :=
    fun x ↦ funext fun y ↦ expDetectionDeriv_apply α x y
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ y hy
    simp only [expDetection_apply]
    have hexp_pos : 0 < Real.exp (-α * y) := Real.exp_pos _
    have hexp_le : Real.exp (-α * y) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    exact ⟨sub_nonneg.mpr hexp_le, by linarith⟩
  · intro _ _
    simp
  · intro y _
    simp only [expDetection_apply]
    exact measurable_const
  · intro y _
    simp only [expDetectionDeriv_apply]
    exact measurable_const
  · intro x _
    rw [hfun_deriv x]
    exact (by fun_prop : Continuous fun y : ℝ ↦ α * Real.exp (-α * y)).continuousOn
  · intro x _ y _
    rw [hfun x, hfun_deriv x]
    have hlin : HasDerivAt (fun t : ℝ ↦ -α * t) (-α) y := by
      simpa using (hasDerivAt_id y).const_mul (-α)
    have hd : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-α * t)) (α * Real.exp (-α * y)) y := by
      convert hlin.exp.const_sub 1 using 1
      ring
    exact hd.hasDerivWithinAt
  · intro _ _ y _
    simp only [expDetectionDeriv_apply]
    exact mul_pos hα (Real.exp_pos _)
  · intro _ _ y₁ _ y₂ _ hlt
    simp only [expDetectionDeriv_apply]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith)) hα

/-- For any positive rate `α > 0`, `expDetection α` is exhaustive on any subset `X`. -/
theorem isExhaustiveDetection_expDetection {β : Type*} (X : Set β) {α : ℝ} (hα : 0 < α) :
    IsExhaustiveDetection X (expDetection α) := by
  intro x _
  have hfun : expDetection α x = fun y : ℝ ↦ 1 - Real.exp (-α * y) :=
    funext fun y ↦ expDetection_apply α x y
  rw [hfun]
  have hlin : Tendsto (fun y : ℝ ↦ -α * y) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα)
  have hexp : Tendsto (fun y : ℝ ↦ Real.exp (-α * y)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hlin
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hexp

end DetectionFunctions

/-! ### 4. Detection probability bounds on measurable sets -/

section DetectionBounds

/-- Integrability of `x ↦ d x (f x) * π x` on a measurable set `X` for a regular detection pair,
target probability density, and effort allocation. -/
theorem detectionProb_integrableOn {α : Type*} [MeasurableSpace α] {X : Set α}
    (hX : MeasurableSet X) {μ : Measure α} {d dy : α → ℝ → ℝ} {π f : α → ℝ}
    (hd : IsRegularDetection X d dy) (hπ : IsTargetPDF X μ π) (hf : IsAllocation X μ f) :
    IntegrableOn (fun x ↦ d x (f x) * π x) X μ := by
  let step : ℕ → ℝ → ℝ := fun n y ↦ (Nat.floor ((2 : ℝ) ^ n * y) : ℝ) / (2 : ℝ) ^ n
  let ftilde : α → ℝ := hf.aestronglyMeasurable.mk f
  have hftilde_meas : Measurable ftilde := hf.aestronglyMeasurable.measurable_mk
  have hftilde_ae : f =ᵐ[μ.restrict X] ftilde := hf.aestronglyMeasurable.ae_eq_mk
  have hmeas_comp : ∀ n : ℕ, Measurable (fun x ↦ d x (step n (ftilde x))) := by
    intro n
    let k : α → ℕ := fun x ↦ Nat.floor ((2 : ℝ) ^ n * ftilde x)
    have hk : Measurable k := (hftilde_meas.const_mul _).nat_floor
    intro s hs
    have hpre : (fun x ↦ d x (step n (ftilde x))) ⁻¹' s =
        ⋃ m : ℕ, (k ⁻¹' {m} ∩ (fun x ↦ d x ((m : ℝ) / (2 : ℝ) ^ n)) ⁻¹' s) := by
      ext x
      simp [step, k]
    rw [hpre]
    exact MeasurableSet.iUnion fun m ↦
      (hk (measurableSet_singleton m)).inter ((hd.measurable_fst (by positivity)) hs)
  have htend : ∀ᵐ x ∂(μ.restrict X),
      Tendsto (fun n ↦ d x (step n (ftilde x))) atTop (𝓝 (d x (f x))) := by
    filter_upwards [ae_restrict_mem hX, hftilde_ae] with x hx hfeq
    have hfx : 0 ≤ f x := hf.nonneg hx
    rw [← hfeq]
    have hstep_tend : Tendsto (fun n ↦ step n (f x)) atTop (𝓝 (f x)) := by
      have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have hlow : Tendsto (fun n : ℕ ↦ f x - (1 / 2 : ℝ) ^ n) atTop (𝓝 (f x)) := by
        simpa using tendsto_const_nhds.sub hpow
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds ?_ ?_
      · intro n
        have hpos2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        have hlt : (2 : ℝ) ^ n * f x < ((Nat.floor ((2 : ℝ) ^ n * f x) : ℕ) : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        have hdiv : f x < step n (f x) + (1 / 2 : ℝ) ^ n := by
          rw [← mul_lt_mul_iff_right₀ hpos2]
          calc
            (2 : ℝ) ^ n * f x < ((Nat.floor ((2 : ℝ) ^ n * f x) : ℕ) : ℝ) + 1 := hlt
            _ = (2 : ℝ) ^ n * (step n (f x) + (1 / 2 : ℝ) ^ n) := by
              simp only [step, one_div, inv_pow, mul_add, mul_div_cancel₀ _ hpos2.ne',
                mul_inv_cancel₀ hpos2.ne']
        linarith
      · intro n
        have hpos2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        have hle : ((Nat.floor ((2 : ℝ) ^ n * f x) : ℕ) : ℝ) ≤ (2 : ℝ) ^ n * f x :=
          Nat.floor_le (mul_nonneg hpos2.le hfx)
        rw [div_le_iff₀ hpos2]
        linarith
    have hcont : ContinuousWithinAt (d x) (Set.Ici 0) (f x) := (hd.continuousOn hx) (f x) hfx
    exact hcont.tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hstep_tend
        (Eventually.of_forall fun n ↦
          div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) n)))
  have haesm : AEStronglyMeasurable (fun x ↦ d x (f x)) (μ.restrict X) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hmeas_comp n).aestronglyMeasurable) htend
  refine Integrable.mono' hπ.integrableOn (haesm.mul hπ.aestronglyMeasurable) ?_
  refine ae_restrict_of_forall_mem hX fun x hx ↦ ?_
  have hd_nonneg : 0 ≤ d x (f x) := hd.nonneg hx (hf.nonneg hx)
  have hd_le : d x (f x) ≤ 1 := hd.le_one hx (hf.nonneg hx)
  have hπ_nonneg : 0 ≤ π x := hπ.nonneg hx
  rw [Real.norm_of_nonneg (mul_nonneg hd_nonneg hπ_nonneg)]
  nlinarith

/-- Nonnegativity of detection probability `0 ≤ detectionProb X μ d π f`. -/
theorem detectionProb_nonneg {α : Type*} [MeasurableSpace α] {X : Set α}
    (hX : MeasurableSet X) {μ : Measure α} {d dy : α → ℝ → ℝ} {π f : α → ℝ}
    (hd : IsRegularDetection X d dy) (hπ : IsTargetPDF X μ π) (hf : IsAllocation X μ f) :
    0 ≤ detectionProb X μ d π f := by
  rw [detectionProb_def]
  exact setIntegral_nonneg hX fun x hx ↦
    mul_nonneg (hd.nonneg hx (hf.nonneg hx)) (hπ.nonneg hx)

/-- Upper bound `detectionProb X μ d π f ≤ 1`. -/
theorem detectionProb_le_one {α : Type*} [MeasurableSpace α] {X : Set α}
    (hX : MeasurableSet X) {μ : Measure α} {d dy : α → ℝ → ℝ} {π f : α → ℝ}
    (hd : IsRegularDetection X d dy) (hπ : IsTargetPDF X μ π) (hf : IsAllocation X μ f) :
    detectionProb X μ d π f ≤ 1 := by
  rw [detectionProb_def, ← hπ.integral_eq_one]
  refine setIntegral_mono_on (detectionProb_integrableOn hX hd hπ hf) hπ.integrableOn hX ?_
  intro x hx
  have hd_le : d x (f x) ≤ 1 := hd.le_one hx (hf.nonneg hx)
  have hπ_nonneg : 0 ≤ π x := hπ.nonneg hx
  nlinarith

/-- Monotonicity of `Optimization.detectionProb` with respect to pointwise effort on `X`. -/
theorem detectionProb_mono {α : Type*} [MeasurableSpace α] {X : Set α} (hX : MeasurableSet X)
    {μ : Measure α} {d dy : α → ℝ → ℝ} {π f g : α → ℝ}
    (hd : IsRegularDetection X d dy) (hπ : IsTargetPDF X μ π)
    (hf : IsAllocation X μ f) (hg : IsAllocation X μ g) (hle : ∀ x ∈ X, f x ≤ g x) :
    detectionProb X μ d π f ≤ detectionProb X μ d π g := by
  rw [detectionProb_def, detectionProb_def]
  refine setIntegral_mono_on (detectionProb_integrableOn hX hd hπ hf)
    (detectionProb_integrableOn hX hd hπ hg) hX fun x hx ↦ ?_
  exact mul_le_mul_of_nonneg_right
    ((hd.monotoneOn hx) (hf.nonneg hx) (hg.nonneg hx) (hle x hx)) (hπ.nonneg hx)

/-- Complement identity `1 - detectionProb X μ d π f = ∫ x in X, (1 - d x (f x)) * π x ∂μ`. -/
theorem one_sub_detectionProb_eq {α : Type*} [MeasurableSpace α] {X : Set α}
    (hX : MeasurableSet X) {μ : Measure α} {d dy : α → ℝ → ℝ} {π f : α → ℝ}
    (hd : IsRegularDetection X d dy) (hπ : IsTargetPDF X μ π) (hf : IsAllocation X μ f) :
    1 - detectionProb X μ d π f = ∫ x in X, (1 - d x (f x)) * π x ∂μ := by
  conv_lhs => rw [detectionProb_def, ← hπ.integral_eq_one]
  rw [← integral_sub hπ.integrableOn (detectionProb_integrableOn hX hd hπ hf)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  ring

end DetectionBounds

/-! ### 5. Marginal attractiveness, total effort, and Stone search plans -/

section StonePlan

/-- Marginal detection attractiveness `q_x(y) := π x * dy x y` at location `x` and effort `y`. -/
def marginalAttractiveness {α : Type*} (dy : α → ℝ → ℝ) (π : α → ℝ) (x : α) (y : ℝ) : ℝ :=
  π x * dy x y

/-- Definitional unfolding of `Optimization.marginalAttractiveness`. -/
theorem marginalAttractiveness_def {α : Type*} (dy : α → ℝ → ℝ) (π : α → ℝ) (x : α) (y : ℝ) :
    marginalAttractiveness dy π x y = π x * dy x y := by
  rfl

/-- Evaluation of `Optimization.marginalAttractiveness`. -/
@[simp, grind =]
theorem marginalAttractiveness_apply {α : Type*} (dy : α → ℝ → ℝ) (π : α → ℝ) (x : α) (y : ℝ) :
    marginalAttractiveness dy π x y = π x * dy x y := by
  rfl

/-- Inverse marginal attractiveness `q_x^{-1}(λ) := sSup {y : ℝ | 0 ≤ y ∧ lam ≤ π x * dy x y}`. -/
noncomputable def invMarginalAttractiveness {α : Type*} (dy : α → ℝ → ℝ) (π : α → ℝ)
    (x : α) (lam : ℝ) : ℝ :=
  sSup {y : ℝ | 0 ≤ y ∧ lam ≤ π x * dy x y}

/-- Definitional unfolding of `Optimization.invMarginalAttractiveness`. -/
theorem invMarginalAttractiveness_def {α : Type*} (dy : α → ℝ → ℝ) (π : α → ℝ)
    (x : α) (lam : ℝ) :
    invMarginalAttractiveness dy π x lam = sSup {y : ℝ | 0 ≤ y ∧ lam ≤ π x * dy x y} := by
  rfl

/-- Nonnegativity of `Optimization.invMarginalAttractiveness`. -/
theorem invMarginalAttractiveness_nonneg {α : Type*} (dy : α → ℝ → ℝ) (π : α → ℝ)
    (x : α) (lam : ℝ) :
    0 ≤ invMarginalAttractiveness dy π x lam :=
  Real.sSup_nonneg fun _ hy ↦ hy.1

/-- Total effort function `Q(λ) := ∫ x in X, invMarginalAttractiveness dy π x lam ∂μ`. -/
noncomputable def totalEffort {α : Type*} [MeasurableSpace α] (X : Set α) (μ : Measure α)
    (dy : α → ℝ → ℝ) (π : α → ℝ) (lam : ℝ) : ℝ :=
  ∫ x in X, invMarginalAttractiveness dy π x lam ∂μ

/-- Definitional unfolding of `Optimization.totalEffort`. -/
theorem totalEffort_def {α : Type*} [MeasurableSpace α] (X : Set α) (μ : Measure α)
    (dy : α → ℝ → ℝ) (π : α → ℝ) (lam : ℝ) :
    totalEffort X μ dy π lam = ∫ x in X, invMarginalAttractiveness dy π x lam ∂μ := by
  rfl

/-- Nonnegativity of `Optimization.totalEffort`. -/
theorem totalEffort_nonneg {α : Type*} [MeasurableSpace α] (X : Set α) (μ : Measure α)
    (dy : α → ℝ → ℝ) (π : α → ℝ) (lam : ℝ) :
    0 ≤ totalEffort X μ dy π lam :=
  integral_nonneg fun x ↦ invMarginalAttractiveness_nonneg dy π x lam

/-- Generalized inverse `Q^{-1}(B) := sSup {lam : ℝ | 0 < lam ∧ B ≤ totalEffort X μ dy π lam}`
of the total effort function. -/
noncomputable def invTotalEffort {α : Type*} [MeasurableSpace α] (X : Set α) (μ : Measure α)
    (dy : α → ℝ → ℝ) (π : α → ℝ) (B : ℝ) : ℝ :=
  sSup {lam : ℝ | 0 < lam ∧ B ≤ totalEffort X μ dy π lam}

/-- Definitional unfolding of `Optimization.invTotalEffort`. -/
theorem invTotalEffort_def {α : Type*} [MeasurableSpace α] (X : Set α) (μ : Measure α)
    (dy : α → ℝ → ℝ) (π : α → ℝ) (B : ℝ) :
    invTotalEffort X μ dy π B = sSup {lam : ℝ | 0 < lam ∧ B ≤ totalEffort X μ dy π lam} := by
  rfl

/-- Nonnegativity of `Optimization.invTotalEffort`. -/
theorem invTotalEffort_nonneg {α : Type*} [MeasurableSpace α] (X : Set α) (μ : Measure α)
    (dy : α → ℝ → ℝ) (π : α → ℝ) (B : ℝ) :
    0 ≤ invTotalEffort X μ dy π B :=
  Real.sSup_nonneg fun _ hy ↦ hy.1.le

/-- Stone search plan assigning `0` when `E t ≤ 0` and
`invMarginalAttractiveness dy π x (invTotalEffort X μ dy π (E t))` when `0 < E t`. -/
noncomputable def stoneSearchPlan {α : Type*} [MeasurableSpace α] (X : Set α) (μ : Measure α)
    (dy : α → ℝ → ℝ) (π : α → ℝ) (E : ℝ → ℝ) (x : α) (t : ℝ) : ℝ :=
  if E t ≤ 0 then 0 else invMarginalAttractiveness dy π x (invTotalEffort X μ dy π (E t))

/-- Definitional unfolding of `Optimization.stoneSearchPlan`. -/
theorem stoneSearchPlan_def {α : Type*} [MeasurableSpace α] (X : Set α) (μ : Measure α)
    (dy : α → ℝ → ℝ) (π : α → ℝ) (E : ℝ → ℝ) (x : α) (t : ℝ) :
    stoneSearchPlan X μ dy π E x t =
      if E t ≤ 0 then 0 else invMarginalAttractiveness dy π x (invTotalEffort X μ dy π (E t)) := by
  rfl

/-- Evaluation of `Optimization.stoneSearchPlan` at times of strictly positive effort budget. -/
@[simp]
theorem stoneSearchPlan_apply_pos {α : Type*} [MeasurableSpace α] {X : Set α} {μ : Measure α}
    {dy : α → ℝ → ℝ} {π : α → ℝ} {E : ℝ → ℝ} {x : α} {t : ℝ} (ht : 0 < E t) :
    stoneSearchPlan X μ dy π E x t =
      invMarginalAttractiveness dy π x (invTotalEffort X μ dy π (E t)) := by
  rw [stoneSearchPlan_def]
  exact ite_eq_right (not_le.mpr ht)

/-- Evaluation of `Optimization.stoneSearchPlan` at times of nonpositive effort budget. -/
@[simp]
theorem stoneSearchPlan_apply_nonpos {α : Type*} [MeasurableSpace α] {X : Set α} {μ : Measure α}
    {dy : α → ℝ → ℝ} {π : α → ℝ} {E : ℝ → ℝ} {x : α} {t : ℝ} (ht : E t ≤ 0) :
    stoneSearchPlan X μ dy π E x t = 0 := by
  rw [stoneSearchPlan_def]
  exact ite_eq_left ht

/-- Pointwise nonnegativity of `Optimization.stoneSearchPlan`. -/
theorem stoneSearchPlan_nonneg {α : Type*} [MeasurableSpace α] (X : Set α) (μ : Measure α)
    (dy : α → ℝ → ℝ) (π : α → ℝ) (E : ℝ → ℝ) (x : α) (t : ℝ) :
    0 ≤ stoneSearchPlan X μ dy π E x t := by
  rw [stoneSearchPlan_def]
  split_ifs
  · exact le_rfl
  · exact invMarginalAttractiveness_nonneg _ _ _ _

end StonePlan

/-! ### 6. Searched regions, posterior densities, and additional effort -/

section Posterior

/-- Searched region by time `T`, consisting of points `x ∈ X` whose initial marginal
attractiveness `marginalAttractiveness dy π x 0` is at least `invTotalEffort X μ dy π (E T)`. -/
def searchedRegion {α : Type*} [MeasurableSpace α] (X : Set α) (μ : Measure α)
    (dy : α → ℝ → ℝ) (π : α → ℝ) (E : ℝ → ℝ) (T : ℝ) : Set α :=
  {x ∈ X | invTotalEffort X μ dy π (E T) ≤ marginalAttractiveness dy π x 0}

/-- Definitional unfolding of `Optimization.searchedRegion`. -/
theorem searchedRegion_def {α : Type*} [MeasurableSpace α] (X : Set α) (μ : Measure α)
    (dy : α → ℝ → ℝ) (π : α → ℝ) (E : ℝ → ℝ) (T : ℝ) :
    searchedRegion X μ dy π E T =
      {x ∈ X | invTotalEffort X μ dy π (E T) ≤ marginalAttractiveness dy π x 0} := by
  rfl

/-- Membership characterization for `Optimization.searchedRegion`. -/
@[simp, grind =]
theorem mem_searchedRegion_iff {α : Type*} [MeasurableSpace α] {X : Set α} {μ : Measure α}
    {dy : α → ℝ → ℝ} {π : α → ℝ} {E : ℝ → ℝ} {T : ℝ} {x : α} :
    x ∈ searchedRegion X μ dy π E T ↔
      x ∈ X ∧ invTotalEffort X μ dy π (E T) ≤ marginalAttractiveness dy π x 0 := by
  rfl

/-- The searched region by time `T` is a subset of `X`. -/
theorem searchedRegion_subset {α : Type*} [MeasurableSpace α] (X : Set α) (μ : Measure α)
    (dy : α → ℝ → ℝ) (π : α → ℝ) (E : ℝ → ℝ) (T : ℝ) :
    searchedRegion X μ dy π E T ⊆ X :=
  fun _ hx ↦ hx.1

/-- Measurability of `Optimization.searchedRegion` when `X`, `π`, and `dy · 0` are measurable. -/
theorem measurableSet_searchedRegion {α : Type*} [MeasurableSpace α] {X : Set α}
    (hX : MeasurableSet X) (μ : Measure α) {dy : α → ℝ → ℝ}
    (hdy : Measurable (fun x ↦ dy x 0)) {π : α → ℝ} (hπ : Measurable π)
    (E : ℝ → ℝ) (T : ℝ) :
    MeasurableSet (searchedRegion X μ dy π E T) := by
  rw [searchedRegion_def]
  have heq : {x ∈ X | invTotalEffort X μ dy π (E T) ≤ marginalAttractiveness dy π x 0} =
      X ∩ {x : α | invTotalEffort X μ dy π (E T) ≤ π x * dy x 0} := by
    ext x
    simp [marginalAttractiveness_apply]
  rw [heq]
  exact MeasurableSet.inter hX (measurableSet_le measurable_const (hπ.mul hdy))

/-- Non-detection probability denominator `Z_T := ∫ x in X, (1 - d x (φ x T)) * π x ∂μ` at
time `T`. -/
noncomputable def posteriorDenom {α : Type*} [MeasurableSpace α] (X : Set α) (μ : Measure α)
    (d : α → ℝ → ℝ) (π : α → ℝ) (φ : α → ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ x in X, (1 - d x (φ x T)) * π x ∂μ

/-- Definitional unfolding of `Optimization.posteriorDenom`. -/
theorem posteriorDenom_def {α : Type*} [MeasurableSpace α] (X : Set α) (μ : Measure α)
    (d : α → ℝ → ℝ) (π : α → ℝ) (φ : α → ℝ → ℝ) (T : ℝ) :
    posteriorDenom X μ d π φ T = ∫ x in X, (1 - d x (φ x T)) * π x ∂μ := by
  rfl

/-- Relation `posteriorDenom X μ d π φ T = 1 - detectionProb X μ d π (fun x ↦ φ x T)` at
`T ≥ 0`. -/
theorem posteriorDenom_eq_one_sub {α : Type*} [MeasurableSpace α] {X : Set α}
    (hX : MeasurableSet X) {μ : Measure α} {d dy : α → ℝ → ℝ} {π : α → ℝ} {φ : α → ℝ → ℝ}
    (hd : IsRegularDetection X d dy) (hπ : IsTargetPDF X μ π) (hφ : IsSearchPlan X μ φ)
    {T : ℝ} (hT : 0 ≤ T) :
    posteriorDenom X μ d π φ T = 1 - detectionProb X μ d π (fun x ↦ φ x T) :=
  (one_sub_detectionProb_eq hX hd hπ (hφ.isAllocation hT)).symm

/-- Nonnegativity of the non-detection denominator at `T ≥ 0`. -/
theorem posteriorDenom_nonneg {α : Type*} [MeasurableSpace α] {X : Set α}
    (hX : MeasurableSet X) {μ : Measure α} {d dy : α → ℝ → ℝ} {π : α → ℝ} {φ : α → ℝ → ℝ}
    (hd : IsRegularDetection X d dy) (hπ : IsTargetPDF X μ π) (hφ : IsSearchPlan X μ φ)
    {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ posteriorDenom X μ d π φ T := by
  rw [posteriorDenom_eq_one_sub hX hd hπ hφ hT]
  exact sub_nonneg.mpr (detectionProb_le_one hX hd hπ (hφ.isAllocation hT))

/-- Upper bound `posteriorDenom X μ d π φ T ≤ 1` at `T ≥ 0`. -/
theorem posteriorDenom_le_one {α : Type*} [MeasurableSpace α] {X : Set α}
    (hX : MeasurableSet X) {μ : Measure α} {d dy : α → ℝ → ℝ} {π : α → ℝ} {φ : α → ℝ → ℝ}
    (hd : IsRegularDetection X d dy) (hπ : IsTargetPDF X μ π) (hφ : IsSearchPlan X μ φ)
    {T : ℝ} (hT : 0 ≤ T) :
    posteriorDenom X μ d π φ T ≤ 1 := by
  rw [posteriorDenom_eq_one_sub hX hd hπ hφ hT]
  exact sub_le_self 1 (detectionProb_nonneg hX hd hπ (hφ.isAllocation hT))

/-- Bayesian posterior target density given non-detection by time `T`:
`((1 - d x (φ x T)) * π x) / posteriorDenom X μ d π φ T`. -/
noncomputable def posteriorDensity {α : Type*} [MeasurableSpace α] (X : Set α) (μ : Measure α)
    (d : α → ℝ → ℝ) (π : α → ℝ) (φ : α → ℝ → ℝ) (T : ℝ) (x : α) : ℝ :=
  ((1 - d x (φ x T)) * π x) / posteriorDenom X μ d π φ T

/-- Definitional unfolding of `Optimization.posteriorDensity`. -/
theorem posteriorDensity_def {α : Type*} [MeasurableSpace α] (X : Set α) (μ : Measure α)
    (d : α → ℝ → ℝ) (π : α → ℝ) (φ : α → ℝ → ℝ) (T : ℝ) (x : α) :
    posteriorDensity X μ d π φ T x = ((1 - d x (φ x T)) * π x) / posteriorDenom X μ d π φ T := by
  rfl

/-- Evaluation of `Optimization.posteriorDensity`. -/
@[simp, grind =]
theorem posteriorDensity_apply {α : Type*} [MeasurableSpace α] (X : Set α) (μ : Measure α)
    (d : α → ℝ → ℝ) (π : α → ℝ) (φ : α → ℝ → ℝ) (T : ℝ) (x : α) :
    posteriorDensity X μ d π φ T x = ((1 - d x (φ x T)) * π x) / posteriorDenom X μ d π φ T := by
  rfl

/-- Nonnegativity of the Bayesian posterior target density on `X` at `T ≥ 0`. -/
theorem posteriorDensity_nonneg {α : Type*} [MeasurableSpace α] {X : Set α}
    (hX : MeasurableSet X) {μ : Measure α} {d dy : α → ℝ → ℝ} {π : α → ℝ} {φ : α → ℝ → ℝ}
    (hd : IsRegularDetection X d dy) (hπ : IsTargetPDF X μ π) (hφ : IsSearchPlan X μ φ)
    {T : ℝ} (hT : 0 ≤ T) {x : α} (hx : x ∈ X) :
    0 ≤ posteriorDensity X μ d π φ T x := by
  rw [posteriorDensity_apply]
  have hnum : 0 ≤ (1 - d x (φ x T)) * π x :=
    mul_nonneg (sub_nonneg.mpr (hd.le_one hx (hφ.nonneg hx hT))) (hπ.nonneg hx)
  exact div_nonneg hnum (posteriorDenom_nonneg hX hd hπ hφ hT)

/-- Additional effort density `φ x (T + t) - φ x T` accumulated on `[T, T + t]`. -/
def additionalEffort {α : Type*} (φ : α → ℝ → ℝ) (T t : ℝ) (x : α) : ℝ :=
  φ x (T + t) - φ x T

/-- Definitional unfolding of `Optimization.additionalEffort`. -/
theorem additionalEffort_def {α : Type*} (φ : α → ℝ → ℝ) (T t : ℝ) (x : α) :
    additionalEffort φ T t x = φ x (T + t) - φ x T := by
  rfl

/-- Evaluation of `Optimization.additionalEffort`. -/
@[simp, grind =]
theorem additionalEffort_apply {α : Type*} (φ : α → ℝ → ℝ) (T t : ℝ) (x : α) :
    additionalEffort φ T t x = φ x (T + t) - φ x T := by
  rfl

/-- Additional effort over a zero time increment vanishes. -/
theorem additionalEffort_zero {α : Type*} (φ : α → ℝ → ℝ) (T : ℝ) (x : α) :
    additionalEffort φ T 0 x = 0 := by
  simp [additionalEffort_apply]

/-- Nonnegativity of additional effort for a search plan on `X` when `0 ≤ T` and `0 ≤ t`. -/
theorem additionalEffort_nonneg {α : Type*} [MeasurableSpace α] {X : Set α} {μ : Measure α}
    {φ : α → ℝ → ℝ} (hφ : IsSearchPlan X μ φ) {x : α} (hx : x ∈ X)
    {T t : ℝ} (hT : 0 ≤ T) (ht : 0 ≤ t) :
    0 ≤ additionalEffort φ T t x :=
  sub_nonneg.mpr (hφ.monotoneOn hx hT (add_nonneg hT ht) (le_add_of_nonneg_right ht))

/-- Additional effort over `[T, T + t]` (`0 ≤ T`, `0 ≤ t`) of a search plan is an effort
allocation on `(X, μ)`. -/
theorem isAllocation_additionalEffort {α : Type*} [MeasurableSpace α] {X : Set α}
    {μ : Measure α} {φ : α → ℝ → ℝ} (hφ : IsSearchPlan X μ φ) {T t : ℝ}
    (hT : 0 ≤ T) (ht : 0 ≤ t) :
    IsAllocation X μ (additionalEffort φ T t) := by
  have h1 := hφ.isAllocation (add_nonneg hT ht)
  have h0 := hφ.isAllocation hT
  refine ⟨h1.aestronglyMeasurable.sub h0.aestronglyMeasurable,
    fun _ hx ↦ additionalEffort_nonneg hφ hx hT ht, ?_⟩
  exact h1.integrableOn.sub h0.integrableOn

/-- Total cost of additional effort over `[T, T + t]` equals the difference of total costs. -/
theorem allocationCost_additionalEffort {α : Type*} [MeasurableSpace α] {X : Set α}
    {μ : Measure α} {φ : α → ℝ → ℝ} (hφ : IsSearchPlan X μ φ) {T t : ℝ}
    (hT : 0 ≤ T) (ht : 0 ≤ t) :
    allocationCost X μ (additionalEffort φ T t) =
      allocationCost X μ (fun x ↦ φ x (T + t)) - allocationCost X μ (fun x ↦ φ x T) := by
  rw [allocationCost_def, allocationCost_def, allocationCost_def]
  exact integral_sub (hφ.isAllocation (add_nonneg hT ht)).integrableOn
    (hφ.isAllocation hT).integrableOn

end Posterior

end Optimization
