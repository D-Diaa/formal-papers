module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex

import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Configuration Spaces, Cylinder Weak Convergence, and Probabilistic Cellular Automata

This module develops general discrete-time probabilistic cellular automata (PCA) on lattice
configuration spaces `I → A` over countable index sets `I` and finite alphabets `A`:

1. **Configuration spaces and cylinder sets**:
   `PaperLib.ProbabilityTheory.configCylinder`, `PaperLib.ProbabilityTheory.configEqCylinder`, and
   `PaperLib.ProbabilityTheory.configAt`, together with clopenness, measurability, continuous
   indicator observables (`PaperLib.ProbabilityTheory.configCylinderIndicator`,
   `PaperLib.ProbabilityTheory.configEqCylinderIndicator`), Stone–Weierstrass approximation of
   continuous functions on `I → A` by finite-coordinate functions and cylinder indicator spans,
   cylinder uniqueness (`PaperLib.ProbabilityTheory.probabilityMeasure_eq_of_forall_cylinder_eq`),
   and weak convergence
   (`PaperLib.ProbabilityTheory.tendsto_probabilityMeasure_iff_forall_cylinder`).
2. **PCA kernels and pushforwards**:
   `PaperLib.ProbabilityTheory.pmfOfStochasticRow`, `PaperLib.ProbabilityTheory.caNoiseRule`,
   `PaperLib.ProbabilityTheory.pcaSiteLaw`, `PaperLib.ProbabilityTheory.pcaKernel` (via
   `Measure.infinitePi` and π-system measurability), `PaperLib.ProbabilityTheory.pcaStep`, cylinder
   evaluation formulas as Bochner integrals and finite sums over neighborhood stencils
   (`PaperLib.ProbabilityTheory.pcaStencil`), and weak continuity
   `PaperLib.ProbabilityTheory.continuous_pcaStep`.
3. **Spatial translations and reflection invariance**:
   `PaperLib.ProbabilityTheory.configShift`, `PaperLib.ProbabilityTheory.configShiftHomeomorph`,
   `PaperLib.ProbabilityTheory.IsShiftInvariant`, `PaperLib.ProbabilityTheory.configReflect`,
   `PaperLib.ProbabilityTheory.configReflectHomeomorph`,
   `PaperLib.ProbabilityTheory.IsReflectInvariant`, topological closedness, closure under binary
   and finite convex averages (`PaperLib.ProbabilityTheory.probConvexAvg`), equivariance
   `PaperLib.ProbabilityTheory.pcaStep_map_configShift`, and reflection commutation
   `PaperLib.ProbabilityTheory.pcaStep_map_configReflect_of_symm`.
4. **Symmetry separation on `ℤ → Bool`**:
   `PaperLib.ProbabilityTheory.exists_nontrivial_shift_and_reflect_separation` (separating
   shift-and-reflection invariance, reflection-only invariance, and non-invariance), together with
   an internal three-neighbor noisy PCA non-vacuity check.

## Main declarations

- `PaperLib.ProbabilityTheory.configCylinder`, `PaperLib.ProbabilityTheory.configEqCylinder`,
  `PaperLib.ProbabilityTheory.configAt`, `PaperLib.ProbabilityTheory.configCylinderIndicator`,
  `PaperLib.ProbabilityTheory.configEqCylinderIndicator`: cylinder sets and continuous indicators.
- `PaperLib.ProbabilityTheory.exists_comp_restrict_near_continuousMap`,
  `PaperLib.ProbabilityTheory.exists_linear_comb_configEqCylinderIndicator_near`,
  `PaperLib.ProbabilityTheory.probabilityMeasure_eq_of_forall_cylinder_eq`,
  `PaperLib.ProbabilityTheory.tendsto_probabilityMeasure_iff_forall_cylinder`: Stone–Weierstrass
  approximation, cylinder uniqueness, and weak-convergence characterization on `I → A`.
- `PaperLib.ProbabilityTheory.pmfOfStochasticRow`, `PaperLib.ProbabilityTheory.caNoiseRule`,
  `PaperLib.ProbabilityTheory.pcaSiteLaw`, `PaperLib.ProbabilityTheory.pcaKernel`,
  `PaperLib.ProbabilityTheory.pcaStep`, `PaperLib.ProbabilityTheory.pcaStencil`,
  `PaperLib.ProbabilityTheory.pcaStep_cylinder_real`,
  `PaperLib.ProbabilityTheory.pcaStep_cylinder_real_sum`,
  `PaperLib.ProbabilityTheory.continuous_pcaStep`: PCA transition kernels, single-step
  pushforwards, and weak continuity.
- `PaperLib.ProbabilityTheory.configShift`, `PaperLib.ProbabilityTheory.IsShiftInvariant`,
  `PaperLib.ProbabilityTheory.configReflect`, `PaperLib.ProbabilityTheory.IsReflectInvariant`,
  `PaperLib.ProbabilityTheory.probConvexAvg`, `PaperLib.ProbabilityTheory.pcaStep_map_configShift`,
  `PaperLib.ProbabilityTheory.pcaStep_map_configReflect_of_symm`: shift and reflection symmetries.
- `PaperLib.ProbabilityTheory.exists_nontrivial_shift_and_reflect_separation`: symmetry separation
  on `ℤ → Bool`.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal BoundedContinuousFunction

namespace PaperLib.ProbabilityTheory

/-! ### Configuration spaces and cylinder sets -/

section ConfigurationCylinders

variable {I A : Type*}

/-- Generalized cylinder `{η : I → A | ∀ x ∈ S, η x ∈ P x}` over a finite site set `S`. -/
def configCylinder (S : Finset I) (P : I → Set A) : Set (I → A) := {η | ∀ x ∈ S, η x ∈ P x}

/-- Equational unfolding of `PaperLib.ProbabilityTheory.configCylinder`. -/
lemma configCylinder_def (S : Finset I) (P : I → Set A) :
    configCylinder S P = {η : I → A | ∀ x ∈ S, η x ∈ P x} := by rfl

/-- Membership characterization for `PaperLib.ProbabilityTheory.configCylinder`. -/
@[grind =]
lemma mem_configCylinder_iff {S : Finset I} {P : I → Set A} {η : I → A} :
    η ∈ configCylinder S P ↔ ∀ x ∈ S, η x ∈ P x := by rfl

/-- Identification of `PaperLib.ProbabilityTheory.configCylinder` with `Set.pi` on `(S : Set I)`. -/
lemma configCylinder_eq_pi (S : Finset I) (P : I → Set A) :
    configCylinder S P = (S : Set I).pi P := by rfl

/-- A cylinder on the empty finset is the full configuration space. -/
@[simp, grind =]
lemma configCylinder_empty (P : I → Set A) : configCylinder ∅ P = Set.univ := by
  ext η; simp [mem_configCylinder_iff]

/-- A cylinder constraining every site to `Set.univ` is the full configuration space. -/
@[simp, grind =]
lemma configCylinder_univ (S : Finset I) :
    configCylinder S (fun _ ↦ (Set.univ : Set A)) = Set.univ := by
  ext η; simp [mem_configCylinder_iff]

/-- Pointwise cylinder `{η : I → A | ∀ x : ↥S, η x = a x}` fixing coordinates on `S` to `a`. -/
def configEqCylinder (S : Finset I) (a : ↥S → A) : Set (I → A) := {η | ∀ x : ↥S, η x = a x}

/-- Equational unfolding of `PaperLib.ProbabilityTheory.configEqCylinder`. -/
lemma configEqCylinder_def (S : Finset I) (a : ↥S → A) :
    configEqCylinder S a = {η : I → A | ∀ x : ↥S, η x = a x} := by rfl

/-- Membership characterization for `PaperLib.ProbabilityTheory.configEqCylinder`. -/
@[grind =]
lemma mem_configEqCylinder_iff {S : Finset I} {a : ↥S → A} {η : I → A} :
    η ∈ configEqCylinder S a ↔ ∀ x : ↥S, η x = a x := by rfl

/-- A configuration lies in `configEqCylinder S a` iff its restriction to `S` equals `a`. -/
lemma mem_configEqCylinder_iff_restrict {S : Finset I} {a : ↥S → A} {η : I → A} :
    η ∈ configEqCylinder S a ↔ S.restrict η = a :=
  ⟨fun h ↦ funext h, fun h x ↦ congrFun h x⟩

/-- A pointwise cylinder on the empty finset is the full configuration space. -/
@[simp, grind =]
lemma configEqCylinder_empty (a : ↥(∅ : Finset I) → A) : configEqCylinder ∅ a = Set.univ := by
  ext η; simp [mem_configEqCylinder_iff]

/-- Expressing `configEqCylinder S a` as a generalized `configCylinder`. -/
lemma configEqCylinder_eq_configCylinder (S : Finset I) (a : ↥S → A) :
    configEqCylinder S a =
      configCylinder S (fun x ↦ @dite _ (x ∈ S) (Classical.propDecidable _)
        (fun hx ↦ {a ⟨x, hx⟩}) (fun _ ↦ Set.univ)) := by
  classical
  ext η; simp only [mem_configEqCylinder_iff, mem_configCylinder_iff]
  exact ⟨fun h x hx ↦ by simp [hx, h ⟨x, hx⟩], fun h x ↦ by simpa [x.2] using h x.1 x.2⟩

/-- Distinct finite-block patterns determine disjoint pointwise cylinder sets. -/
lemma pairwise_disjoint_configEqCylinder (S : Finset I) :
    Pairwise (fun a b : ↥S → A ↦ Disjoint (configEqCylinder S a) (configEqCylinder S b)) := by
  intro a b hab; rw [Set.disjoint_left]
  exact fun η ha hb ↦ hab (funext fun x ↦ (ha x).symm.trans (hb x))

/-- Single-site cylinder set `{η : I → A | η x = a}`. -/
def configAt (x : I) (a : A) : Set (I → A) := {η | η x = a}

/-- Equational unfolding of `PaperLib.ProbabilityTheory.configAt`. -/
lemma configAt_def (x : I) (a : A) : configAt x a = {η : I → A | η x = a} := by rfl

/-- Membership characterization for `PaperLib.ProbabilityTheory.configAt`. -/
@[simp, grind =]
lemma mem_configAt_iff {x : I} {a : A} {η : I → A} : η ∈ configAt x a ↔ η x = a := by rfl

/-- Expressing `configAt x a` as a pointwise cylinder on `{x}`. -/
lemma configAt_eq_configEqCylinder (x : I) (a : A) :
    configAt x a = configEqCylinder {x} (fun _ ↦ a) := by ext η; simp [mem_configEqCylinder_iff]

/-- Expressing `configAt x a` as a generalized cylinder on `{x}`. -/
lemma configAt_eq_configCylinder (x : I) (a : A) :
    configAt x a = configCylinder {x} (fun _ ↦ {a}) := by ext η; simp [mem_configCylinder_iff]

/-- Every generalized cylinder `configCylinder S P` is clopen when `A` is discrete. -/
lemma isClopen_configCylinder [TopologicalSpace A] [DiscreteTopology A]
    (S : Finset I) (P : I → Set A) : IsClopen (configCylinder S P) := by
  have heq : configCylinder S P = ⋂ x ∈ S, Function.eval x ⁻¹' P x := by
    ext η; simp [mem_configCylinder_iff]
  rw [heq]
  exact isClopen_biInter_finset fun x _ ↦ (isClopen_discrete (P x)).preimage (continuous_apply x)

/-- Every generalized cylinder `configCylinder S P` is open when `A` is discrete. -/
lemma isOpen_configCylinder [TopologicalSpace A] [DiscreteTopology A]
    (S : Finset I) (P : I → Set A) : IsOpen (configCylinder S P) :=
  (isClopen_configCylinder S P).isOpen

/-- Every generalized cylinder `configCylinder S P` is closed when `A` is discrete. -/
lemma isClosed_configCylinder [TopologicalSpace A] [DiscreteTopology A]
    (S : Finset I) (P : I → Set A) : IsClosed (configCylinder S P) :=
  (isClopen_configCylinder S P).isClosed

/-- Every generalized cylinder `configCylinder S P` is measurable for discrete `A`. -/
@[measurability]
lemma measurableSet_configCylinder [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (S : Finset I) (P : I → Set A) : MeasurableSet (configCylinder S P) :=
  MeasurableSet.pi S.countable_toSet fun _ _ ↦ MeasurableSet.of_discrete

/-- Every pointwise cylinder `configEqCylinder S a` is clopen when `A` is discrete. -/
lemma isClopen_configEqCylinder [TopologicalSpace A] [DiscreteTopology A]
    (S : Finset I) (a : ↥S → A) : IsClopen (configEqCylinder S a) := by
  rw [configEqCylinder_eq_configCylinder]; exact isClopen_configCylinder S _

/-- Every pointwise cylinder `configEqCylinder S a` is open when `A` is discrete. -/
lemma isOpen_configEqCylinder [TopologicalSpace A] [DiscreteTopology A]
    (S : Finset I) (a : ↥S → A) : IsOpen (configEqCylinder S a) :=
  (isClopen_configEqCylinder S a).isOpen

/-- Every pointwise cylinder `configEqCylinder S a` is closed when `A` is discrete. -/
lemma isClosed_configEqCylinder [TopologicalSpace A] [DiscreteTopology A]
    (S : Finset I) (a : ↥S → A) : IsClosed (configEqCylinder S a) :=
  (isClopen_configEqCylinder S a).isClosed

/-- Every pointwise cylinder `configEqCylinder S a` is measurable for discrete `A`. -/
@[measurability]
lemma measurableSet_configEqCylinder [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (S : Finset I) (a : ↥S → A) : MeasurableSet (configEqCylinder S a) := by
  rw [configEqCylinder_eq_configCylinder]; exact measurableSet_configCylinder S _

/-- Every single-site cylinder `configAt x a` is clopen when `A` is discrete. -/
lemma isClopen_configAt [TopologicalSpace A] [DiscreteTopology A] (x : I) (a : A) :
    IsClopen (configAt x a) := by
  rw [configAt_eq_configCylinder]; exact isClopen_configCylinder {x} _

/-- Every single-site cylinder `configAt x a` is open when `A` is discrete. -/
lemma isOpen_configAt [TopologicalSpace A] [DiscreteTopology A] (x : I) (a : A) :
    IsOpen (configAt x a) := (isClopen_configAt x a).isOpen

/-- Every single-site cylinder `configAt x a` is closed when `A` is discrete. -/
lemma isClosed_configAt [TopologicalSpace A] [DiscreteTopology A] (x : I) (a : A) :
    IsClosed (configAt x a) := (isClopen_configAt x a).isClosed

/-- Every single-site cylinder `configAt x a` is measurable for discrete `A`. -/
@[measurability]
lemma measurableSet_configAt [MeasurableSpace A] [DiscreteMeasurableSpace A] (x : I) (a : A) :
    MeasurableSet (configAt x a) := by
  rw [configAt_eq_configCylinder]; exact measurableSet_configCylinder {x} _

/-- Continuous real-valued indicator of a generalized cylinder `configCylinder S P`. -/
noncomputable def configCylinderIndicator [TopologicalSpace A] [DiscreteTopology A]
    (S : Finset I) (P : I → Set A) : C(I → A, ℝ) :=
  (BoundedContinuousFunction.indicator (configCylinder S P)
    (isClopen_configCylinder S P)).toContinuousMap

/-- Equational unfolding of `PaperLib.ProbabilityTheory.configCylinderIndicator`. -/
lemma configCylinderIndicator_def [TopologicalSpace A] [DiscreteTopology A]
    (S : Finset I) (P : I → Set A) : configCylinderIndicator S P =
      (BoundedContinuousFunction.indicator (configCylinder S P)
        (isClopen_configCylinder S P)).toContinuousMap := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.configCylinderIndicator`. -/
@[simp, grind =]
lemma configCylinderIndicator_apply [TopologicalSpace A] [DiscreteTopology A]
    (S : Finset I) (P : I → Set A) (η : I → A) :
    configCylinderIndicator S P η = (configCylinder S P).indicator 1 η := by rfl

/-- Evaluating `configCylinderIndicator S P` inside the cylinder yields `1`. -/
lemma configCylinderIndicator_of_mem [TopologicalSpace A] [DiscreteTopology A]
    {S : Finset I} {P : I → Set A} {η : I → A} (hη : η ∈ configCylinder S P) :
    configCylinderIndicator S P η = 1 := by simp [hη]

/-- Evaluating `configCylinderIndicator S P` outside the cylinder yields `0`. -/
lemma configCylinderIndicator_of_notMem [TopologicalSpace A] [DiscreteTopology A]
    {S : Finset I} {P : I → Set A} {η : I → A} (hη : η ∉ configCylinder S P) :
    configCylinderIndicator S P η = 0 := by simp [hη]

/-- Integrating `configCylinderIndicator S P` returns `μ.real (configCylinder S P)`. -/
lemma integral_configCylinderIndicator [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (μ : Measure (I → A)) (S : Finset I) (P : I → Set A) :
    ∫ η, configCylinderIndicator S P η ∂μ = μ.real (configCylinder S P) :=
  integral_indicator_one (measurableSet_configCylinder S P)

/-- Continuous real-valued indicator of a pointwise cylinder `configEqCylinder S a`. -/
noncomputable def configEqCylinderIndicator [TopologicalSpace A] [DiscreteTopology A]
    (S : Finset I) (a : ↥S → A) : C(I → A, ℝ) :=
  (BoundedContinuousFunction.indicator (configEqCylinder S a)
    (isClopen_configEqCylinder S a)).toContinuousMap

/-- Equational unfolding of `PaperLib.ProbabilityTheory.configEqCylinderIndicator`. -/
lemma configEqCylinderIndicator_def [TopologicalSpace A] [DiscreteTopology A]
    (S : Finset I) (a : ↥S → A) : configEqCylinderIndicator S a =
      (BoundedContinuousFunction.indicator (configEqCylinder S a)
        (isClopen_configEqCylinder S a)).toContinuousMap := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.configEqCylinderIndicator`. -/
@[simp, grind =]
lemma configEqCylinderIndicator_apply [TopologicalSpace A] [DiscreteTopology A]
    (S : Finset I) (a : ↥S → A) (η : I → A) :
    configEqCylinderIndicator S a η = (configEqCylinder S a).indicator 1 η := by rfl

/-- Evaluating `configEqCylinderIndicator S a` inside the cylinder yields `1`. -/
lemma configEqCylinderIndicator_of_mem [TopologicalSpace A] [DiscreteTopology A]
    {S : Finset I} {a : ↥S → A} {η : I → A} (hη : η ∈ configEqCylinder S a) :
    configEqCylinderIndicator S a η = 1 := by simp [hη]

/-- Evaluating `configEqCylinderIndicator S a` outside the cylinder yields `0`. -/
lemma configEqCylinderIndicator_of_notMem [TopologicalSpace A] [DiscreteTopology A]
    {S : Finset I} {a : ↥S → A} {η : I → A} (hη : η ∉ configEqCylinder S a) :
    configEqCylinderIndicator S a η = 0 := by simp [hη]

/-- Integrating `configEqCylinderIndicator S a` returns `μ.real (configEqCylinder S a)`. -/
lemma integral_configEqCylinderIndicator [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (μ : Measure (I → A)) (S : Finset I) (a : ↥S → A) :
    ∫ η, configEqCylinderIndicator S a η ∂μ = μ.real (configEqCylinder S a) :=
  integral_indicator_one (measurableSet_configEqCylinder S a)

end ConfigurationCylinders

/-! ### Stone–Weierstrass approximation and weak convergence on configuration spaces -/

section WeakConvergence

variable {I A : Type*}

private def localContinuousSubalgebra (I A : Type*) [TopologicalSpace A] :
    Subalgebra ℝ C(I → A, ℝ) where
  carrier := {g : C(I → A, ℝ) | ∃ (S : Finset I) (ψ : (↥S → A) → ℝ), ∀ η, g η = ψ (S.restrict η)}
  mul_mem' := by
    rintro f₁ f₂ ⟨S₁, ψ₁, h₁⟩ ⟨S₂, ψ₂, h₂⟩
    classical
    refine ⟨S₁ ∪ S₂, fun u ↦ ψ₁ (fun i ↦ u ⟨i.1, Finset.subset_union_left i.2⟩) *
      ψ₂ (fun i ↦ u ⟨i.1, Finset.subset_union_right i.2⟩), fun η ↦ ?_⟩
    simp [h₁, h₂]; rfl
  one_mem' := ⟨∅, fun _ ↦ 1, fun _ ↦ rfl⟩
  add_mem' := by
    rintro f₁ f₂ ⟨S₁, ψ₁, h₁⟩ ⟨S₂, ψ₂, h₂⟩
    classical
    refine ⟨S₁ ∪ S₂, fun u ↦ ψ₁ (fun i ↦ u ⟨i.1, Finset.subset_union_left i.2⟩) +
      ψ₂ (fun i ↦ u ⟨i.1, Finset.subset_union_right i.2⟩), fun η ↦ ?_⟩
    simp [h₁, h₂]; rfl
  zero_mem' := ⟨∅, fun _ ↦ 0, fun _ ↦ rfl⟩
  algebraMap_mem' r := ⟨∅, fun _ ↦ r, fun _ ↦ rfl⟩

private lemma localContinuousSubalgebra_separatesPoints
    [TopologicalSpace A] [DiscreteTopology A] :
    (localContinuousSubalgebra I A).SeparatesPoints := by
  classical
  intro η₁ η₂ hne
  have hx : ∃ x : I, η₁ x ≠ η₂ x := by by_contra h; push Not at h; exact hne (funext h)
  obtain ⟨x, hx⟩ := hx
  let g : C(I → A, ℝ) := configEqCylinderIndicator {x} (fun _ ↦ η₁ x)
  have hg : g ∈ localContinuousSubalgebra I A := by
    refine ⟨{x}, fun u ↦ if u ⟨x, Finset.mem_singleton_self x⟩ = η₁ x then 1 else 0, fun η ↦ ?_⟩
    by_cases hη : η x = η₁ x
    · have hmem : η ∈ configEqCylinder {x} (fun _ ↦ η₁ x) := by
        rw [← configAt_eq_configEqCylinder]; exact hη
      simp [g, configEqCylinderIndicator_of_mem hmem, hη]
    · have hnmem : η ∉ configEqCylinder {x} (fun _ ↦ η₁ x) := by
        rw [← configAt_eq_configEqCylinder]; exact hη
      simp [g, configEqCylinderIndicator_of_notMem hnmem, hη]
  refine ⟨g, ⟨g, hg, rfl⟩, ?_⟩
  have h1 : g η₁ = 1 :=
    configEqCylinderIndicator_of_mem (by rw [← configAt_eq_configEqCylinder]; rfl)
  have h2 : g η₂ = 0 :=
    configEqCylinderIndicator_of_notMem (by rw [← configAt_eq_configEqCylinder]; exact hx.symm)
  rw [h1, h2]; norm_num

/-- Every real-valued continuous function on `I → A` (`A` finite discrete) is uniformly
approximated within `ε > 0` by a continuous map factoring through `S.restrict` for some
`S : Finset I`. -/
theorem exists_comp_restrict_near_continuousMap
    [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    (f : C(I → A, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset I) (ψ : (↥S → A) → ℝ) (g : C(I → A, ℝ)),
      (∀ η, g η = ψ (S.restrict η)) ∧ ‖g - f‖ < ε := by
  obtain ⟨g, hlt⟩ := ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
    (localContinuousSubalgebra I A) localContinuousSubalgebra_separatesPoints f ε hε
  obtain ⟨S, ψ, hψ⟩ := g.prop
  exact ⟨S, ψ, g, hψ, hlt⟩

/-- Every real-valued continuous function on `I → A` (`A` finite discrete) is uniformly
approximated within `ε > 0` by a finite real linear combination of pointwise cylinder indicators
`configEqCylinderIndicator S a`. -/
theorem exists_linear_comb_configEqCylinderIndicator_near
    [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    (f : C(I → A, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset I) (L : Finset (↥S → A)) (c : (↥S → A) → ℝ),
      ‖(∑ a ∈ L, c a • configEqCylinderIndicator S a) - f‖ < ε := by
  classical
  have := Fintype.ofFinite A
  obtain ⟨S, ψ, g, hψ, hlt⟩ := exists_comp_restrict_near_continuousMap f hε
  refine ⟨S, Finset.univ, ψ, ?_⟩
  have hEq : (∑ a : ↥S → A, ψ a • configEqCylinderIndicator S a) = g := by
    ext η
    simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul, Pi.smul_apply,
      smul_eq_mul, hψ η]
    rw [Finset.sum_eq_single (S.restrict η)
      (fun a _ ha ↦ by
        rw [configEqCylinderIndicator_of_notMem
          (by rw [mem_configEqCylinder_iff_restrict]; exact ha.symm), mul_zero])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    rw [configEqCylinderIndicator_of_mem (mem_configEqCylinder_iff_restrict.mpr rfl), mul_one]
  rwa [hEq]

/-- Two `ProbabilityMeasure (I → A)` agreeing on every pointwise cylinder `configEqCylinder S a`
are equal. -/
theorem probabilityMeasure_eq_of_forall_cylinder_eq
    [Finite A] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    {μ ν : ProbabilityMeasure (I → A)}
    (h : ∀ (S : Finset I) (a : ↥S → A),
      (μ : Measure (I → A)) (configEqCylinder S a) =
        (ν : Measure (I → A)) (configEqCylinder S a)) : μ = ν := by
  classical
  have := Fintype.ofFinite A
  apply ProbabilityMeasure.toMeasure_injective
  refine ext_of_generate_finite (measurableCylinders (fun _ : I ↦ A))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_ (by simp)
  intro T hT
  obtain ⟨S, U, _, rfl⟩ := (mem_measurableCylinders T).mp hT
  let F : Finset (↥S → A) := Finset.univ.filter (fun a : ↥S → A ↦ a ∈ U)
  have hcyl : cylinder S U = ⋃ a ∈ F, configEqCylinder S a := by
    ext η
    simp only [mem_cylinder, mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, F,
      mem_configEqCylinder_iff_restrict]
    exact ⟨fun hmem ↦ ⟨S.restrict η, hmem, rfl⟩, fun ⟨a, haU, haη⟩ ↦ haη ▸ haU⟩
  have hmeas : ∀ a ∈ F, MeasurableSet (configEqCylinder S a) :=
    fun a _ ↦ measurableSet_configEqCylinder S a
  have hdisj : Set.PairwiseDisjoint (F : Set (↥S → A)) (configEqCylinder S) :=
    fun a _ b _ hab ↦ pairwise_disjoint_configEqCylinder S hab
  rw [hcyl, measure_biUnion_finset hdisj hmeas, measure_biUnion_finset hdisj hmeas]
  exact Finset.sum_congr rfl fun a _ ↦ h S a

/-- Two `ProbabilityMeasure (I → A)` agreeing in `Measure.real` on every pointwise cylinder
`configEqCylinder S a` are equal. -/
theorem probabilityMeasure_eq_of_forall_cylinder_real_eq
    [Finite A] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    {μ ν : ProbabilityMeasure (I → A)}
    (h : ∀ (S : Finset I) (a : ↥S → A),
      (μ : Measure (I → A)).real (configEqCylinder S a) =
        (ν : Measure (I → A)).real (configEqCylinder S a)) : μ = ν := by
  refine probabilityMeasure_eq_of_forall_cylinder_eq fun S a ↦ ?_
  rw [← ofReal_measureReal (μ := (μ : Measure (I → A))) (s := configEqCylinder S a),
    ← ofReal_measureReal (μ := (ν : Measure (I → A))) (s := configEqCylinder S a), h S a]

/-- Two `ProbabilityMeasure (I → A)` agreeing on every generalized cylinder `configCylinder S P`
are equal. -/
theorem probabilityMeasure_eq_of_forall_configCylinder_eq
    [Finite A] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    {μ ν : ProbabilityMeasure (I → A)}
    (h : ∀ (S : Finset I) (P : I → Set A),
      (μ : Measure (I → A)) (configCylinder S P) =
        (ν : Measure (I → A)) (configCylinder S P)) : μ = ν := by
  refine probabilityMeasure_eq_of_forall_cylinder_eq fun S a ↦ ?_
  rw [configEqCylinder_eq_configCylinder]; exact h S _

private lemma tendsto_integral_continuousMap_of_forall_cylinder
    [Countable I] [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    {γ : Type*} {F : Filter γ} {μs : γ → ProbabilityMeasure (I → A)}
    {μ : ProbabilityMeasure (I → A)}
    (h : ∀ (S : Finset I) (a : ↥S → A),
      Tendsto (fun n ↦ (μs n : Measure (I → A)).real (configEqCylinder S a)) F
        (𝓝 ((μ : Measure (I → A)).real (configEqCylinder S a))))
    (f : (I → A) →ᵇ ℝ) :
    Tendsto (fun n ↦ ∫ η, f η ∂(μs n : Measure (I → A))) F
      (𝓝 (∫ η, f η ∂(μ : Measure (I → A)))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε3 : 0 < ε / 3 := by linarith
  obtain ⟨S, L, c, happrox⟩ :=
    exists_linear_comb_configEqCylinderIndicator_near f.toContinuousMap hε3
  let g : C(I → A, ℝ) := ∑ a ∈ L, c a • configEqCylinderIndicator S a
  have hbound : ∀ ν : ProbabilityMeasure (I → A),
      |∫ η, g η ∂(ν : Measure (I → A)) - ∫ η, f η ∂(ν : Measure (I → A))| ≤
        ‖g - f.toContinuousMap‖ := fun ν ↦ by
    have hgI : Integrable g (ν : Measure (I → A)) :=
      (BoundedContinuousFunction.mkOfCompact g).integrable _
    have hfI : Integrable f (ν : Measure (I → A)) := f.integrable _
    rw [← integral_sub hgI hfI, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      ∫ η, ‖g η - f η‖ ∂(ν : Measure (I → A))
        ≤ ∫ _, ‖g - f.toContinuousMap‖ ∂(ν : Measure (I → A)) :=
          integral_mono (hgI.sub hfI).norm (integrable_const _) fun η ↦ by
            simpa using ContinuousMap.norm_coe_le_norm (g - f.toContinuousMap) η
      _ = ‖g - f.toContinuousMap‖ := by simp
  have hg_eval : ∀ ν : ProbabilityMeasure (I → A),
      ∫ η, g η ∂(ν : Measure (I → A)) =
        ∑ a ∈ L, c a * (ν : Measure (I → A)).real (configEqCylinder S a) := fun ν ↦ by
    have hsm : ∀ a ∈ L, Integrable (fun η ↦ c a * configEqCylinderIndicator S a η)
        (ν : Measure (I → A)) := fun a _ ↦
      ((BoundedContinuousFunction.mkOfCompact
        (configEqCylinderIndicator S a)).integrable _).const_mul _
    simp only [g, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul,
      Pi.smul_apply, smul_eq_mul]
    rw [integral_finsetSum L hsm]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [integral_const_mul, integral_configEqCylinderIndicator]
  have hlim_g : Tendsto (fun n ↦ ∫ η, g η ∂(μs n : Measure (I → A))) F
      (𝓝 (∫ η, g η ∂(μ : Measure (I → A)))) := by
    simp_rw [hg_eval]; exact tendsto_finsetSum L fun a _ ↦ (h S a).const_mul (c a)
  refine (Metric.tendsto_nhds.mp hlim_g (ε / 3) hε3).mono fun n hn ↦ ?_
  rw [Real.dist_eq] at hn ⊢
  have h1 := hbound (μs n)
  have h2 := hbound μ
  rw [abs_sub_comm (∫ η, g η ∂(μs n : Measure (I → A)))] at h1
  have hsub : ∫ η, f η ∂(μs n : Measure (I → A)) - ∫ η, f η ∂(μ : Measure (I → A)) =
      (∫ η, f η ∂(μs n : Measure (I → A)) - ∫ η, g η ∂(μs n : Measure (I → A))) +
        ((∫ η, g η ∂(μs n : Measure (I → A)) - ∫ η, g η ∂(μ : Measure (I → A))) +
          (∫ η, g η ∂(μ : Measure (I → A)) - ∫ η, f η ∂(μ : Measure (I → A)))) := by ring
  have htri1 := abs_add_le
    (∫ η, f η ∂(μs n : Measure (I → A)) - ∫ η, g η ∂(μs n : Measure (I → A)))
    ((∫ η, g η ∂(μs n : Measure (I → A)) - ∫ η, g η ∂(μ : Measure (I → A))) +
      (∫ η, g η ∂(μ : Measure (I → A)) - ∫ η, f η ∂(μ : Measure (I → A))))
  have htri2 := abs_add_le
    (∫ η, g η ∂(μs n : Measure (I → A)) - ∫ η, g η ∂(μ : Measure (I → A)))
    (∫ η, g η ∂(μ : Measure (I → A)) - ∫ η, f η ∂(μ : Measure (I → A)))
  rw [hsub]; linarith

/-- Stone–Weierstrass characterization of weak convergence on `ProbabilityMeasure (I → A)`:
a net of probability measures converges weakly iff the real probability of every finite
pointwise cylinder `configEqCylinder S a` converges. -/
theorem tendsto_probabilityMeasure_iff_forall_cylinder
    [Countable I] [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    {γ : Type*} {F : Filter γ} {μs : γ → ProbabilityMeasure (I → A)}
    {μ : ProbabilityMeasure (I → A)} :
    Tendsto μs F (𝓝 μ) ↔
      ∀ (S : Finset I) (a : ↥S → A),
        Tendsto (fun n ↦ (μs n : Measure (I → A)).real (configEqCylinder S a)) F
          (𝓝 ((μ : Measure (I → A)).real (configEqCylinder S a))) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  refine ⟨fun h S a ↦ ?_, fun h f ↦ tendsto_integral_continuousMap_of_forall_cylinder h f⟩
  let b : (I → A) →ᵇ ℝ :=
    BoundedContinuousFunction.indicator (configEqCylinder S a) (isClopen_configEqCylinder S a)
  have hb : ∀ ν : ProbabilityMeasure (I → A),
      ∫ η, b η ∂(ν : Measure (I → A)) = (ν : Measure (I → A)).real (configEqCylinder S a) :=
    fun ν ↦ integral_configEqCylinderIndicator (ν : Measure (I → A)) S a
  simpa only [hb] using h b

/-- Extended-nonnegative-real (`ℝ≥0∞`) cylinder characterization of weak convergence on
`ProbabilityMeasure (I → A)`. -/
theorem tendsto_probabilityMeasure_iff_forall_cylinder_ennreal
    [Countable I] [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    {γ : Type*} {F : Filter γ} {μs : γ → ProbabilityMeasure (I → A)}
    {μ : ProbabilityMeasure (I → A)} :
    Tendsto μs F (𝓝 μ) ↔
      ∀ (S : Finset I) (a : ↥S → A),
        Tendsto (fun n ↦ (μs n : Measure (I → A)) (configEqCylinder S a)) F
          (𝓝 ((μ : Measure (I → A)) (configEqCylinder S a))) := by
  rw [tendsto_probabilityMeasure_iff_forall_cylinder]
  refine forall₂_congr fun S a ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [ofReal_measureReal] using ENNReal.tendsto_ofReal h
  · exact (ENNReal.tendsto_toReal (measure_ne_top (μ : Measure (I → A)) _)).comp h

/-- Generalized-cylinder (`configCylinder S P`) real characterization of weak convergence on
`ProbabilityMeasure (I → A)`. -/
theorem tendsto_probabilityMeasure_iff_forall_configCylinder
    [Countable I] [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    {γ : Type*} {F : Filter γ} {μs : γ → ProbabilityMeasure (I → A)}
    {μ : ProbabilityMeasure (I → A)} :
    Tendsto μs F (𝓝 μ) ↔
      ∀ (S : Finset I) (P : I → Set A),
        Tendsto (fun n ↦ (μs n : Measure (I → A)).real (configCylinder S P)) F
          (𝓝 ((μ : Measure (I → A)).real (configCylinder S P))) := by
  classical
  have := Fintype.ofFinite A
  rw [tendsto_probabilityMeasure_iff_forall_cylinder]
  refine ⟨fun h S P ↦ ?_, fun h S a ↦ ?_⟩
  · let Fset : Finset (↥S → A) := Finset.univ.filter (fun a : ↥S → A ↦ ∀ x : ↥S, a x ∈ P x.1)
    have hcyl : configCylinder S P = ⋃ a ∈ Fset, configEqCylinder S a := by
      ext η
      simp only [mem_configCylinder_iff, mem_iUnion, Finset.mem_filter, Finset.mem_univ,
        true_and, mem_configEqCylinder_iff, Fset]
      exact ⟨fun hη ↦ ⟨S.restrict η, fun x ↦ hη x.1 x.2, fun _ ↦ rfl⟩,
        fun ⟨a, haP, haη⟩ x hx ↦ by simpa [haη ⟨x, hx⟩] using haP ⟨x, hx⟩⟩
    have hsum : ∀ ν : ProbabilityMeasure (I → A),
        (ν : Measure (I → A)).real (configCylinder S P) =
          ∑ a ∈ Fset, (ν : Measure (I → A)).real (configEqCylinder S a) := fun ν ↦ by
      rw [hcyl]
      exact measureReal_biUnion_finset
        (fun a _ b _ hab ↦ pairwise_disjoint_configEqCylinder S hab)
        (fun a _ ↦ measurableSet_configEqCylinder S a)
    simp_rw [hsum]; exact tendsto_finsetSum Fset fun a _ ↦ h S a
  · rw [configEqCylinder_eq_configCylinder]; exact h S _

/-- Generalized-cylinder (`configCylinder S P`) `ℝ≥0∞` characterization of weak convergence on
`ProbabilityMeasure (I → A)`. -/
theorem tendsto_probabilityMeasure_iff_forall_configCylinder_ennreal
    [Countable I] [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    {γ : Type*} {F : Filter γ} {μs : γ → ProbabilityMeasure (I → A)}
    {μ : ProbabilityMeasure (I → A)} :
    Tendsto μs F (𝓝 μ) ↔
      ∀ (S : Finset I) (P : I → Set A),
        Tendsto (fun n ↦ (μs n : Measure (I → A)) (configCylinder S P)) F
          (𝓝 ((μ : Measure (I → A)) (configCylinder S P))) := by
  rw [tendsto_probabilityMeasure_iff_forall_configCylinder]
  refine forall₂_congr fun S P ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [ofReal_measureReal] using ENNReal.tendsto_ofReal h
  · exact (ENNReal.tendsto_toReal (measure_ne_top (μ : Measure (I → A)) _)).comp h

end WeakConvergence

/-! ### Probabilistic cellular automata kernels and pushforwards -/

section PCAKernel

variable {I ι A : Type*}

/-- Construct a `PMF A` on a finite alphabet `A` from a nonnegative stochastic row `p : A → ℝ`
summing to `1`. -/
noncomputable def pmfOfStochasticRow [Fintype A] (p : A → ℝ)
    (hp_nonneg : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1) : PMF A :=
  PMF.ofFintype (fun b ↦ ENNReal.ofReal (p b)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ ↦ hp_nonneg b), hp_sum, ENNReal.ofReal_one]

/-- Equational unfolding of `PaperLib.ProbabilityTheory.pmfOfStochasticRow`. -/
lemma pmfOfStochasticRow_def [Fintype A] (p : A → ℝ)
    (hp_nonneg : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1) :
    pmfOfStochasticRow p hp_nonneg hp_sum =
      PMF.ofFintype (fun b ↦ ENNReal.ofReal (p b))
        (by rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ ↦ hp_nonneg b), hp_sum,
          ENNReal.ofReal_one]) := by rfl

/-- Evaluating `pmfOfStochasticRow` at `b : A` returns `ENNReal.ofReal (p b)`. -/
@[simp, grind =]
lemma pmfOfStochasticRow_apply [Fintype A] (p : A → ℝ)
    (hp_nonneg : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1) (b : A) :
    pmfOfStochasticRow p hp_nonneg hp_sum b = ENNReal.ofReal (p b) := by rfl

/-- Real-valued probability assigned by `pmfOfStochasticRow` to `b : A`. -/
@[grind =]
lemma toReal_pmfOfStochasticRow_apply [Fintype A] (p : A → ℝ)
    (hp_nonneg : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1) (b : A) :
    (pmfOfStochasticRow p hp_nonneg hp_sum b).toReal = p b :=
  ENNReal.toReal_ofReal (hp_nonneg b)

/-- Local PCA update rule applying single-site noise `θ : A → PMF A` to a deterministic CA rule
`f : (ι → A) → A`. -/
noncomputable def caNoiseRule (f : (ι → A) → A) (θ : A → PMF A) (w : ι → A) : PMF A := θ (f w)

/-- Equational unfolding of `PaperLib.ProbabilityTheory.caNoiseRule`. -/
lemma caNoiseRule_def (f : (ι → A) → A) (θ : A → PMF A) (w : ι → A) :
    caNoiseRule f θ w = θ (f w) := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.caNoiseRule`. -/
@[simp, grind =]
lemma caNoiseRule_apply (f : (ι → A) → A) (θ : A → PMF A) (w : ι → A) (b : A) :
    caNoiseRule f θ w b = θ (f w) b := by rfl

/-- Single-site conditional update law at site `x : I` given configuration `η : I → A`. -/
noncomputable def pcaSiteLaw [Add I] [MeasurableSpace A]
    (nbr : ι → I) (φ : (ι → A) → PMF A) (η : I → A) (x : I) : Measure A :=
  (φ (fun k ↦ η (x + nbr k))).toMeasure

/-- Equational unfolding of `PaperLib.ProbabilityTheory.pcaSiteLaw`. -/
lemma pcaSiteLaw_def [Add I] [MeasurableSpace A]
    (nbr : ι → I) (φ : (ι → A) → PMF A) (η : I → A) (x : I) :
    pcaSiteLaw nbr φ η x = (φ (fun k ↦ η (x + nbr k))).toMeasure := by rfl

/-- Every site law `pcaSiteLaw nbr φ η x` is a probability measure. -/
instance instIsProbabilityMeasurePcaSiteLaw [Add I] [MeasurableSpace A]
    (nbr : ι → I) (φ : (ι → A) → PMF A) (η : I → A) (x : I) :
    IsProbabilityMeasure (pcaSiteLaw nbr φ η x) := by rw [pcaSiteLaw_def]; infer_instance

/-- Singleton evaluation of `PaperLib.ProbabilityTheory.pcaSiteLaw`. -/
@[simp, grind =]
lemma pcaSiteLaw_apply_singleton [Add I] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (nbr : ι → I) (φ : (ι → A) → PMF A) (η : I → A) (x : I) (b : A) :
    pcaSiteLaw nbr φ η x {b} = φ (fun k ↦ η (x + nbr k)) b := by
  rw [pcaSiteLaw_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b)]

private lemma measurable_pcaSiteLaw_apply [Add I] [Finite ι] [Finite A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (nbr : ι → I) (φ : (ι → A) → PMF A) (x : I) (B : Set A) :
    Measurable fun η : I → A ↦ pcaSiteLaw nbr φ η x B :=
  (measurable_of_countable (fun w : ι → A ↦ (φ w).toMeasure B)).comp
    (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (x + nbr k))

/-- Global Markov transition kernel on `I → A` of the PCA with neighborhood `nbr : ι → I` and
local update rule `φ : (ι → A) → PMF A`, given by the product of site laws `pcaSiteLaw`. -/
noncomputable def pcaKernel [Add I] [Finite ι] [Finite A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (nbr : ι → I) (φ : (ι → A) → PMF A) : Kernel (I → A) (I → A) where
  toFun η := Measure.infinitePi (pcaSiteLaw nbr φ η)
  measurable' := by
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      generateFrom_squareCylinders.symm
      (isPiSystem_squareCylinders (fun _ ↦ MeasurableSpace.isPiSystem_measurableSet)
        (fun _ ↦ MeasurableSet.univ)) ?_
    rintro S ⟨s, t, ht, rfl⟩
    simp only [mem_univ_pi, mem_ofPred_eq] at ht
    have hpi : (fun η : I → A ↦ Measure.infinitePi (pcaSiteLaw nbr φ η) ((s : Set I).pi t)) =
        fun η ↦ ∏ x ∈ s, pcaSiteLaw nbr φ η x (t x) := by
      ext η; exact Measure.infinitePi_pi _ fun x _ ↦ ht x
    rw [hpi]
    exact Finset.measurable_prod s fun x _ ↦ measurable_pcaSiteLaw_apply nbr φ x (t x)

/-- Equational unfolding of `PaperLib.ProbabilityTheory.pcaKernel` at a configuration `η`. -/
lemma pcaKernel_apply [Add I] [Finite ι] [Finite A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (nbr : ι → I) (φ : (ι → A) → PMF A) (η : I → A) :
    pcaKernel nbr φ η = Measure.infinitePi (pcaSiteLaw nbr φ η) := by rfl

/-- Every `PaperLib.ProbabilityTheory.pcaKernel` is a Markov kernel. -/
instance instIsMarkovKernelPcaKernel [Add I] [Finite ι] [Finite A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (nbr : ι → I) (φ : (ι → A) → PMF A) : IsMarkovKernel (pcaKernel nbr φ) :=
  ⟨fun η ↦ by rw [pcaKernel_apply]; infer_instance⟩

/-- Evaluating `pcaKernel nbr φ η` on a finite product set `(S : Set I).pi P`. -/
lemma pcaKernel_apply_pi [Add I] [Finite ι] [Finite A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (nbr : ι → I) (φ : (ι → A) → PMF A) (η : I → A) (S : Finset I) (P : I → Set A) :
    pcaKernel nbr φ η ((S : Set I).pi P) =
      ∏ x ∈ S, (φ (fun k ↦ η (x + nbr k))).toMeasure (P x) := by
  rw [pcaKernel_apply, Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete)]; rfl

/-- Evaluating `pcaKernel nbr φ η` on a generalized cylinder `configCylinder S P`. -/
@[simp, grind =]
lemma pcaKernel_apply_configCylinder [Add I] [Finite ι] [Finite A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (nbr : ι → I) (φ : (ι → A) → PMF A) (η : I → A) (S : Finset I) (P : I → Set A) :
    pcaKernel nbr φ η (configCylinder S P) =
      ∏ x ∈ S, (φ (fun k ↦ η (x + nbr k))).toMeasure (P x) :=
  pcaKernel_apply_pi nbr φ η S P

/-- Evaluating `pcaKernel nbr φ η` on a pointwise cylinder `configEqCylinder S a`. -/
@[simp, grind =]
lemma pcaKernel_apply_configEqCylinder [Add I] [Finite ι] [Finite A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (nbr : ι → I) (φ : (ι → A) → PMF A) (η : I → A) (S : Finset I) (a : ↥S → A) :
    pcaKernel nbr φ η (configEqCylinder S a) =
      ∏ x : ↥S, φ (fun k ↦ η (x.1 + nbr k)) (a x) := by
  classical
  rw [configEqCylinder_eq_configCylinder, pcaKernel_apply_configCylinder,
    ← Finset.prod_attach S, ← Finset.prod_coe_sort_eq_attach]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  simp [x.2, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

/-- Evaluating `pcaKernel nbr φ η` on a single-site cylinder `configAt x b`. -/
@[simp, grind =]
lemma pcaKernel_apply_configAt [Add I] [Finite ι] [Finite A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (nbr : ι → I) (φ : (ι → A) → PMF A) (η : I → A) (x : I) (b : A) :
    pcaKernel nbr φ η (configAt x b) = φ (fun k ↦ η (x + nbr k)) b := by
  rw [configAt_eq_configCylinder, pcaKernel_apply_configCylinder, Finset.prod_singleton,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b)]

/-- Real-valued evaluation of `pcaKernel nbr φ η` on `configCylinder S P`. -/
lemma pcaKernel_real_apply_configCylinder [Add I] [Finite ι] [Finite A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (nbr : ι → I) (φ : (ι → A) → PMF A) (η : I → A) (S : Finset I) (P : I → Set A) :
    (pcaKernel nbr φ η).real (configCylinder S P) =
      ∏ x ∈ S, ((φ (fun k ↦ η (x + nbr k))).toMeasure (P x)).toReal := by
  rw [measureReal_def, pcaKernel_apply_configCylinder, ENNReal.toReal_prod]

/-- Real-valued evaluation of `pcaKernel nbr φ η` on `configEqCylinder S a`. -/
lemma pcaKernel_real_apply_configEqCylinder [Add I] [Finite ι] [Finite A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (nbr : ι → I) (φ : (ι → A) → PMF A) (η : I → A) (S : Finset I) (a : ↥S → A) :
    (pcaKernel nbr φ η).real (configEqCylinder S a) =
      ∏ x : ↥S, (φ (fun k ↦ η (x.1 + nbr k)) (a x)).toReal := by
  rw [measureReal_def, pcaKernel_apply_configEqCylinder, ENNReal.toReal_prod]

/-- Real-valued evaluation of `pcaKernel nbr φ η` on `configAt x b`. -/
lemma pcaKernel_real_apply_configAt [Add I] [Finite ι] [Finite A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (nbr : ι → I) (φ : (ι → A) → PMF A) (η : I → A) (x : I) (b : A) :
    (pcaKernel nbr φ η).real (configAt x b) = (φ (fun k ↦ η (x + nbr k)) b).toReal := by
  rw [measureReal_def, pcaKernel_apply_configAt]

/-- One-step PCA pushforward operator on probability measures `ProbabilityMeasure (I → A)`. -/
noncomputable def pcaStep [Add I] [Finite ι] [Finite A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (nbr : ι → I) (φ : (ι → A) → PMF A) (μ : ProbabilityMeasure (I → A)) :
    ProbabilityMeasure (I → A) :=
  ⟨(pcaKernel nbr φ) ∘ₘ (μ : Measure (I → A)), inferInstance⟩

/-- Underlying measure of `PaperLib.ProbabilityTheory.pcaStep`. -/
@[simp]
lemma toMeasure_pcaStep [Add I] [Finite ι] [Finite A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (nbr : ι → I) (φ : (ι → A) → PMF A) (μ : ProbabilityMeasure (I → A)) :
    (pcaStep nbr φ μ : Measure (I → A)) = (pcaKernel nbr φ) ∘ₘ (μ : Measure (I → A)) := by rfl

/-- `ℝ≥0∞`-valued cylinder probability under `pcaStep nbr φ μ`. -/
lemma pcaStep_apply_configEqCylinder [Add I] [Finite ι] [Finite A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (nbr : ι → I) (φ : (ι → A) → PMF A) (μ : ProbabilityMeasure (I → A))
    (S : Finset I) (a : ↥S → A) :
    (pcaStep nbr φ μ : Measure (I → A)) (configEqCylinder S a) =
      ∫⁻ η, ∏ x : ↥S, φ (fun k ↦ η (x.1 + nbr k)) (a x) ∂(μ : Measure (I → A)) := by
  rw [toMeasure_pcaStep, Measure.bind_apply (measurableSet_configEqCylinder S a)
    (pcaKernel nbr φ).aemeasurable]
  simp only [pcaKernel_apply_configEqCylinder]

/-- Real-valued cylinder probability under `pcaStep nbr φ μ` as a Bochner integral. -/
lemma pcaStep_cylinder_real [Add I] [Finite ι] [Finite A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (nbr : ι → I) (φ : (ι → A) → PMF A) (μ : ProbabilityMeasure (I → A))
    (S : Finset I) (a : ↥S → A) :
    (pcaStep nbr φ μ : Measure (I → A)).real (configEqCylinder S a) =
      ∫ η, ∏ x : ↥S, (φ (fun k ↦ η (x.1 + nbr k)) (a x)).toReal ∂(μ : Measure (I → A)) := by
  rw [measureReal_def, pcaStep_apply_configEqCylinder]
  have heq : (fun η : I → A ↦ ∏ x : ↥S, φ (fun k ↦ η (x.1 + nbr k)) (a x)) =
      fun η ↦ pcaKernel nbr φ η (configEqCylinder S a) := by
    ext η; exact (pcaKernel_apply_configEqCylinder nbr φ η S a).symm
  have hmeas : Measurable fun η : I → A ↦ ∏ x : ↥S, φ (fun k ↦ η (x.1 + nbr k)) (a x) := by
    rw [heq]; exact (pcaKernel nbr φ).measurable_coe (measurableSet_configEqCylinder S a)
  have hlt : ∀ᵐ η ∂(μ : Measure (I → A)),
      (∏ x : ↥S, φ (fun k ↦ η (x.1 + nbr k)) (a x)) < ⊤ :=
    ae_of_all _ fun η ↦ by rw [congrFun heq η]; exact measure_lt_top _ _
  rw [← integral_toReal hmeas.aemeasurable hlt]
  exact integral_congr_ae (ae_of_all _ fun η ↦ by simp only [ENNReal.toReal_prod])

/-- Finite dependency stencil `⋃_{x ∈ S} (x + nbr(ι))` of a site set `S : Finset I`. -/
def pcaStencil [Add I] [DecidableEq I] [Fintype ι] (nbr : ι → I) (S : Finset I) : Finset I :=
  S.biUnion (fun x ↦ Finset.univ.image (fun k ↦ x + nbr k))

/-- Equational unfolding of `PaperLib.ProbabilityTheory.pcaStencil`. -/
lemma pcaStencil_def [Add I] [DecidableEq I] [Fintype ι] (nbr : ι → I) (S : Finset I) :
    pcaStencil nbr S = S.biUnion (fun x ↦ Finset.univ.image (fun k ↦ x + nbr k)) := by rfl

/-- Every translated neighbor `x + nbr k` for `x ∈ S` belongs to `pcaStencil nbr S`. -/
lemma add_nbr_mem_pcaStencil [Add I] [DecidableEq I] [Fintype ι]
    (nbr : ι → I) {S : Finset I} {x : I} (hx : x ∈ S) (k : ι) :
    x + nbr k ∈ pcaStencil nbr S :=
  Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩

/-- Real-valued cylinder probability under `pcaStep nbr φ μ` expressed as a finite sum over
configurations on `S.biUnion (fun x ↦ Finset.univ.image (fun k ↦ x + nbr k))`. -/
lemma pcaStep_cylinder_real_sum [Add I] [DecidableEq I] [Fintype ι] [Fintype A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (nbr : ι → I) (φ : (ι → A) → PMF A) (μ : ProbabilityMeasure (I → A))
    (S : Finset I) (a : ↥S → A) :
    (pcaStep nbr φ μ : Measure (I → A)).real (configEqCylinder S a) =
      ∑ b : ↥(S.biUnion (fun x ↦ Finset.univ.image (fun k ↦ x + nbr k))) → A,
        (μ : Measure (I → A)).real (configEqCylinder _ b) *
          ∏ x : ↥S,
            (φ (fun k ↦ b ⟨x.1 + nbr k,
              Finset.mem_biUnion.mpr ⟨x.1, x.2, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩⟩)
              (a x)).toReal := by
  classical
  let T : Finset I := S.biUnion (fun x ↦ Finset.univ.image (fun k ↦ x + nbr k))
  let w : (↥T → A) → ℝ := fun b ↦
    ∏ x : ↥S,
      (φ (fun k ↦ b ⟨x.1 + nbr k,
        Finset.mem_biUnion.mpr ⟨x.1, x.2, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩⟩)
        (a x)).toReal
  have hpt : ∀ η : I → A,
      (∏ x : ↥S, (φ (fun k ↦ η (x.1 + nbr k)) (a x)).toReal) =
        ∑ b : ↥T → A, (configEqCylinder T b).indicator (fun _ ↦ w b) η := fun η ↦ by
    rw [Finset.sum_eq_single (T.restrict η)
      (fun b _ hb ↦ by
        rw [Set.indicator_of_notMem
          (by rw [mem_configEqCylinder_iff_restrict]; exact hb.symm)])
      (fun h ↦ absurd (Finset.mem_univ _) h),
      Set.indicator_of_mem (mem_configEqCylinder_iff_restrict.mpr rfl)]
    rfl
  rw [pcaStep_cylinder_real]
  simp_rw [hpt]
  have hint : ∀ b ∈ (Finset.univ : Finset (↥T → A)),
      Integrable (fun η ↦ (configEqCylinder T b).indicator (fun _ ↦ w b) η)
        (μ : Measure (I → A)) := fun b _ ↦
    (integrable_indicator_iff (measurableSet_configEqCylinder T b)).mpr
      (integrable_const (w b)).integrableOn
  rw [integral_finsetSum Finset.univ hint]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [integral_indicator (measurableSet_configEqCylinder T b), setIntegral_const, smul_eq_mul]

/-- The one-step PCA pushforward `pcaStep nbr φ` is weakly continuous on
`ProbabilityMeasure (I → A)`. -/
@[fun_prop]
theorem continuous_pcaStep [Add I] [Countable I] [Finite ι] [Finite A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (nbr : ι → I) (φ : (ι → A) → PMF A) :
    Continuous (pcaStep (I := I) (A := A) nbr φ) := by
  classical
  cases nonempty_fintype ι
  cases nonempty_fintype A
  rw [continuous_iff_continuousAt]
  intro μ
  rw [ContinuousAt, tendsto_probabilityMeasure_iff_forall_cylinder]
  intro S a
  let T : Finset I := S.biUnion (fun x ↦ Finset.univ.image (fun k ↦ x + nbr k))
  have heval : ∀ ν : ProbabilityMeasure (I → A),
      (pcaStep nbr φ ν : Measure (I → A)).real (configEqCylinder S a) =
        ∑ b : ↥T → A,
          (∫ η, configEqCylinderIndicator T b η ∂(ν : Measure (I → A))) *
            ∏ x : ↥S,
              (φ (fun k ↦ b ⟨x.1 + nbr k,
                Finset.mem_biUnion.mpr ⟨x.1, x.2, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩⟩)
                (a x)).toReal := fun ν ↦ by
    rw [pcaStep_cylinder_real_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [integral_configEqCylinderIndicator]
  simp_rw [heval]
  refine tendsto_finsetSum (Finset.univ : Finset (↥T → A)) fun b _ ↦ ?_
  exact ((ProbabilityMeasure.continuous_integral_continuousMap
    (configEqCylinderIndicator T b)).continuousAt.tendsto).mul_const _

end PCAKernel

/-! ### Spatial translations (shifts), reflection invariance, and convex averages -/

section Symmetries

variable {I ι A : Type*}

/-- Spatial translation `(configShift y η) x = η (x + y)` on `I → A`. -/
def configShift [Add I] (y : I) (η : I → A) : I → A := fun x ↦ η (x + y)

/-- Equational unfolding of `PaperLib.ProbabilityTheory.configShift`. -/
lemma configShift_def [Add I] (y : I) (η : I → A) : configShift y η = fun x ↦ η (x + y) := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.configShift`. -/
@[simp, grind =]
lemma configShift_apply [Add I] (y : I) (η : I → A) (x : I) :
    configShift y η x = η (x + y) := by rfl

/-- Shifting by `0` leaves a configuration unchanged. -/
@[simp, grind =]
lemma configShift_zero [AddMonoid I] (η : I → A) : configShift 0 η = η := by ext x; simp

/-- Composing two spatial shifts on an additive semigroup. -/
lemma configShift_add [AddSemigroup I] (y z : I) (η : I → A) :
    configShift (y + z) η = configShift y (configShift z η) := by ext x; simp [add_assoc]

/-- Spatial translation `configShift y` is continuous on `I → A`. -/
@[fun_prop]
lemma continuous_configShift [Add I] [TopologicalSpace A] (y : I) :
    Continuous (configShift (A := A) y) := continuous_pi fun x ↦ continuous_apply (x + y)

/-- Spatial translation `configShift y` is measurable on `I → A`. -/
@[fun_prop]
lemma measurable_configShift [Add I] [MeasurableSpace A] (y : I) :
    Measurable (configShift (A := A) y) := measurable_pi_iff.mpr fun x ↦ measurable_pi_apply (x + y)

/-- Spatial translation by `y` as a self-homeomorphism of `I → A` for an additive group `I`. -/
def configShiftHomeomorph [AddGroup I] [TopologicalSpace A] (y : I) : (I → A) ≃ₜ (I → A) where
  toFun := configShift y
  invFun := configShift (-y)
  left_inv η := by ext x; simp
  right_inv η := by ext x; simp
  continuous_toFun := continuous_configShift y
  continuous_invFun := continuous_configShift (-y)

/-- Forward evaluation of `PaperLib.ProbabilityTheory.configShiftHomeomorph`. -/
@[simp, grind =]
lemma configShiftHomeomorph_apply [AddGroup I] [TopologicalSpace A] (y : I) (η : I → A) :
    configShiftHomeomorph y η = configShift y η := by rfl

/-- Inverse evaluation of `PaperLib.ProbabilityTheory.configShiftHomeomorph`. -/
@[simp, grind =]
lemma configShiftHomeomorph_symm_apply [AddGroup I] [TopologicalSpace A] (y : I) (η : I → A) :
    (configShiftHomeomorph y).symm η = configShift (-y) η := by rfl

/-- Spatial reflection `(configReflect η) x = η (-x)` on `I → A`. -/
def configReflect [Neg I] (η : I → A) : I → A := fun x ↦ η (-x)

/-- Equational unfolding of `PaperLib.ProbabilityTheory.configReflect`. -/
lemma configReflect_def [Neg I] (η : I → A) : configReflect η = fun x ↦ η (-x) := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.configReflect`. -/
@[simp, grind =]
lemma configReflect_apply [Neg I] (η : I → A) (x : I) : configReflect η x = η (-x) := by rfl

/-- Spatial reflection is an involution when negation on `I` is involutive. -/
@[simp, grind =]
lemma configReflect_configReflect [InvolutiveNeg I] (η : I → A) :
    configReflect (configReflect η) = η := by ext x; simp

/-- Spatial reflection `configReflect` is continuous on `I → A`. -/
@[fun_prop]
lemma continuous_configReflect [Neg I] [TopologicalSpace A] :
    Continuous (configReflect (I := I) (A := A)) := continuous_pi fun x ↦ continuous_apply (-x)

/-- Spatial reflection `configReflect` is measurable on `I → A`. -/
@[fun_prop]
lemma measurable_configReflect [Neg I] [MeasurableSpace A] :
    Measurable (configReflect (I := I) (A := A)) :=
  measurable_pi_iff.mpr fun x ↦ measurable_pi_apply (-x)

/-- Spatial reflection as a self-homeomorphism of `I → A` when negation is involutive. -/
def configReflectHomeomorph [InvolutiveNeg I] [TopologicalSpace A] : (I → A) ≃ₜ (I → A) where
  toFun := configReflect
  invFun := configReflect
  left_inv := configReflect_configReflect
  right_inv := configReflect_configReflect
  continuous_toFun := continuous_configReflect
  continuous_invFun := continuous_configReflect

/-- Evaluation of `PaperLib.ProbabilityTheory.configReflectHomeomorph`. -/
@[simp, grind =]
lemma configReflectHomeomorph_apply [InvolutiveNeg I] [TopologicalSpace A] (η : I → A) :
    configReflectHomeomorph η = configReflect η := by rfl

/-- Inverse evaluation of `PaperLib.ProbabilityTheory.configReflectHomeomorph`. -/
@[simp, grind =]
lemma configReflectHomeomorph_symm_apply [InvolutiveNeg I] [TopologicalSpace A] (η : I → A) :
    configReflectHomeomorph.symm η = configReflect η := by rfl

/-- Commutation between spatial reflection and spatial shift on an additive commutative group. -/
lemma configReflect_configShift [AddCommGroup I] (y : I) (η : I → A) :
    configReflect (configShift y η) = configShift (-y) (configReflect η) := by
  ext x; simp [add_comm]

/-- A probability measure `μ` on `I → A` is shift-invariant if `μ.map (configShift y) = μ` for
all `y : I`. -/
def IsShiftInvariant [Add I] [MeasurableSpace A] (μ : ProbabilityMeasure (I → A)) : Prop :=
  ∀ y : I, μ.map (configShift y) = μ

/-- Equational unfolding of `PaperLib.ProbabilityTheory.IsShiftInvariant`. -/
lemma isShiftInvariant_def [Add I] [MeasurableSpace A] (μ : ProbabilityMeasure (I → A)) :
    IsShiftInvariant μ = ∀ y : I, μ.map (configShift y) = μ := by rfl

/-- Characterization of `PaperLib.ProbabilityTheory.IsShiftInvariant`. -/
@[grind =]
lemma isShiftInvariant_iff [Add I] [MeasurableSpace A] {μ : ProbabilityMeasure (I → A)} :
    IsShiftInvariant μ ↔ ∀ y : I, μ.map (configShift y) = μ := by rfl

/-- Shift invariance holds iff every pointwise cylinder probability is preserved by all shifts. -/
lemma isShiftInvariant_iff_cylinder [Add I] [Finite A] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] {μ : ProbabilityMeasure (I → A)} :
    IsShiftInvariant μ ↔
      ∀ (y : I) (S : Finset I) (a : ↥S → A),
        (μ : Measure (I → A)) (configShift y ⁻¹' configEqCylinder S a) =
          (μ : Measure (I → A)) (configEqCylinder S a) := by
  refine ⟨fun h y S a ↦ ?_, fun h y ↦ ?_⟩
  · have hy := congrArg (fun ν : ProbabilityMeasure (I → A) ↦
      (ν : Measure (I → A)) (configEqCylinder S a)) (h y)
    rwa [ProbabilityMeasure.map_apply' _ (measurable_configShift y).aemeasurable
      (measurableSet_configEqCylinder S a)] at hy
  · refine probabilityMeasure_eq_of_forall_cylinder_eq fun S a ↦ ?_
    rw [ProbabilityMeasure.map_apply' _ (measurable_configShift y).aemeasurable
      (measurableSet_configEqCylinder S a)]
    exact h y S a

/-- Real-valued cylinder characterization of shift invariance. -/
lemma isShiftInvariant_iff_cylinder_real [Add I] [Finite A] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] {μ : ProbabilityMeasure (I → A)} :
    IsShiftInvariant μ ↔
      ∀ (y : I) (S : Finset I) (a : ↥S → A),
        (μ : Measure (I → A)).real (configShift y ⁻¹' configEqCylinder S a) =
          (μ : Measure (I → A)).real (configEqCylinder S a) := by
  rw [isShiftInvariant_iff_cylinder]
  refine forall₃_congr fun y S a ↦ ?_
  rw [measureReal_def, measureReal_def,
    ENNReal.toReal_eq_toReal_iff' (measure_ne_top (μ : Measure (I → A)) _)
      (measure_ne_top (μ : Measure (I → A)) _)]

private lemma integral_comp_configEqCylinderIndicator
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (μ : Measure (I → A)) {T : (I → A) → (I → A)}
    (hc : Continuous T) (hm : Measurable T) (S : Finset I) (a : ↥S → A) :
    ∫ η, (configEqCylinderIndicator S a).comp ⟨T, hc⟩ η ∂μ =
      μ.real (T ⁻¹' configEqCylinder S a) := by
  have hpre : ((configEqCylinderIndicator S a).comp ⟨T, hc⟩ : (I → A) → ℝ) =
      (T ⁻¹' configEqCylinder S a).indicator 1 := by
    ext η; by_cases h : T η ∈ configEqCylinder S a <;> simp [h]
  change ∫ η, ((configEqCylinderIndicator S a).comp ⟨T, hc⟩ : (I → A) → ℝ) η ∂μ = _
  rw [hpre, integral_indicator_one ((measurableSet_configEqCylinder S a).preimage hm)]

/-- The set of shift-invariant probability measures on `I → A` is closed in the weak topology. -/
lemma isClosed_isShiftInvariant [Add I] [Countable I] [Finite A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [DiscreteMeasurableSpace A] :
    IsClosed {μ : ProbabilityMeasure (I → A) | IsShiftInvariant μ} := by
  have heq : {μ : ProbabilityMeasure (I → A) | IsShiftInvariant μ} =
      ⋂ (y : I) (S : Finset I) (a : ↥S → A),
        {μ : ProbabilityMeasure (I → A) |
          ∫ η, (configEqCylinderIndicator S a).comp
            ⟨configShift y, continuous_configShift y⟩ η ∂(μ : Measure (I → A)) =
          ∫ η, configEqCylinderIndicator S a η ∂(μ : Measure (I → A))} := by
    ext μ; simp only [Set.mem_ofPred_eq, Set.mem_iInter, isShiftInvariant_iff_cylinder_real]
    refine forall₃_congr fun y S a ↦ ?_
    rw [integral_comp_configEqCylinderIndicator _ (continuous_configShift y)
      (measurable_configShift y), integral_configEqCylinderIndicator]
  rw [heq]
  exact isClosed_iInter fun y ↦ isClosed_iInter fun S ↦ isClosed_iInter fun a ↦ isClosed_eq
    (ProbabilityMeasure.continuous_integral_continuousMap
      ((configEqCylinderIndicator S a).comp ⟨configShift y, continuous_configShift y⟩))
    (ProbabilityMeasure.continuous_integral_continuousMap (configEqCylinderIndicator S a))

/-- A probability measure `μ` on `I → A` is reflection-invariant if `μ.map configReflect = μ`. -/
def IsReflectInvariant [Neg I] [MeasurableSpace A] (μ : ProbabilityMeasure (I → A)) : Prop :=
  μ.map configReflect = μ

/-- Equational unfolding of `PaperLib.ProbabilityTheory.IsReflectInvariant`. -/
lemma isReflectInvariant_def [Neg I] [MeasurableSpace A] (μ : ProbabilityMeasure (I → A)) :
    IsReflectInvariant μ = (μ.map configReflect = μ) := by rfl

/-- Characterization of `PaperLib.ProbabilityTheory.IsReflectInvariant`. -/
@[simp, grind =]
lemma isReflectInvariant_iff [Neg I] [MeasurableSpace A] {μ : ProbabilityMeasure (I → A)} :
    IsReflectInvariant μ ↔ μ.map configReflect = μ := by rfl

/-- Reflection invariance holds iff every pointwise cylinder probability is invariant under
reflection preimage. -/
lemma isReflectInvariant_iff_cylinder [Neg I] [Finite A] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] {μ : ProbabilityMeasure (I → A)} :
    IsReflectInvariant μ ↔
      ∀ (S : Finset I) (a : ↥S → A),
        (μ : Measure (I → A)) (configReflect ⁻¹' configEqCylinder S a) =
          (μ : Measure (I → A)) (configEqCylinder S a) := by
  refine ⟨fun h S a ↦ ?_, fun h ↦ ?_⟩
  · have hr := congrArg (fun ν : ProbabilityMeasure (I → A) ↦
      (ν : Measure (I → A)) (configEqCylinder S a)) h
    rwa [ProbabilityMeasure.map_apply' _ measurable_configReflect.aemeasurable
      (measurableSet_configEqCylinder S a)] at hr
  · refine probabilityMeasure_eq_of_forall_cylinder_eq fun S a ↦ ?_
    rw [ProbabilityMeasure.map_apply' _ measurable_configReflect.aemeasurable
      (measurableSet_configEqCylinder S a)]
    exact h S a

/-- Real-valued cylinder characterization of reflection invariance. -/
lemma isReflectInvariant_iff_cylinder_real [Neg I] [Finite A] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] {μ : ProbabilityMeasure (I → A)} :
    IsReflectInvariant μ ↔
      ∀ (S : Finset I) (a : ↥S → A),
        (μ : Measure (I → A)).real (configReflect ⁻¹' configEqCylinder S a) =
          (μ : Measure (I → A)).real (configEqCylinder S a) := by
  rw [isReflectInvariant_iff_cylinder]
  refine forall₂_congr fun S a ↦ ?_
  rw [measureReal_def, measureReal_def,
    ENNReal.toReal_eq_toReal_iff' (measure_ne_top (μ : Measure (I → A)) _)
      (measure_ne_top (μ : Measure (I → A)) _)]

/-- The set of reflection-invariant probability measures on `I → A` is closed in the weak
topology. -/
lemma isClosed_isReflectInvariant [Neg I] [Countable I] [Finite A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [DiscreteMeasurableSpace A] :
    IsClosed {μ : ProbabilityMeasure (I → A) | IsReflectInvariant μ} := by
  have heq : {μ : ProbabilityMeasure (I → A) | IsReflectInvariant μ} =
      ⋂ (S : Finset I) (a : ↥S → A),
        {μ : ProbabilityMeasure (I → A) |
          ∫ η, (configEqCylinderIndicator S a).comp
            ⟨configReflect, continuous_configReflect⟩ η ∂(μ : Measure (I → A)) =
          ∫ η, configEqCylinderIndicator S a η ∂(μ : Measure (I → A))} := by
    ext μ; simp only [Set.mem_ofPred_eq, Set.mem_iInter, isReflectInvariant_iff_cylinder_real]
    refine forall₂_congr fun S a ↦ ?_
    rw [integral_comp_configEqCylinderIndicator _ continuous_configReflect
      measurable_configReflect, integral_configEqCylinderIndicator]
  rw [heq]
  exact isClosed_iInter fun S ↦ isClosed_iInter fun a ↦ isClosed_eq
    (ProbabilityMeasure.continuous_integral_continuousMap
      ((configEqCylinderIndicator S a).comp ⟨configReflect, continuous_configReflect⟩))
    (ProbabilityMeasure.continuous_integral_continuousMap (configEqCylinderIndicator S a))

private lemma finset_sum_measure_apply {J Ω : Type*} [MeasurableSpace Ω]
    (s : Finset J) (μ : J → Measure Ω) (E : Set Ω) :
    (∑ j ∈ s, μ j) E = ∑ j ∈ s, μ j E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, add_apply, ih]

/-- Finite convex average `∑ j ∈ s, w j • μ j` of probability measures with weights summing to
`1`, bundled as a `ProbabilityMeasure`. -/
noncomputable def probConvexAvg {J Ω : Type*} [MeasurableSpace Ω]
    (s : Finset J) (w : J → ℝ≥0∞) (hw : ∑ j ∈ s, w j = 1)
    (μ : J → ProbabilityMeasure Ω) : ProbabilityMeasure Ω :=
  ⟨∑ j ∈ s, w j • (μ j : Measure Ω), ⟨by
    simp only [finset_sum_measure_apply, smul_apply, smul_eq_mul, measure_univ, mul_one, hw]⟩⟩

/-- Underlying measure of `PaperLib.ProbabilityTheory.probConvexAvg`. -/
@[simp]
lemma toMeasure_probConvexAvg {J Ω : Type*} [MeasurableSpace Ω]
    (s : Finset J) (w : J → ℝ≥0∞) (hw : ∑ j ∈ s, w j = 1)
    (μ : J → ProbabilityMeasure Ω) :
    (probConvexAvg s w hw μ : Measure Ω) = ∑ j ∈ s, w j • (μ j : Measure Ω) := by rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.probConvexAvg` on an arbitrary set in `ℝ≥0∞`. -/
lemma probConvexAvg_apply {J Ω : Type*} [MeasurableSpace Ω]
    (s : Finset J) (w : J → ℝ≥0∞) (hw : ∑ j ∈ s, w j = 1)
    (μ : J → ProbabilityMeasure Ω) (E : Set Ω) :
    (probConvexAvg s w hw μ : Measure Ω) E = ∑ j ∈ s, w j * (μ j : Measure Ω) E := by
  simp only [toMeasure_probConvexAvg, finset_sum_measure_apply, smul_apply, smul_eq_mul]

private lemma map_finset_sum_smul {J Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {f : Ω → Ω'} (hf : Measurable f) (s : Finset J) (w : J → ℝ≥0∞) (μ : J → Measure Ω) :
    (∑ j ∈ s, w j • μ j).map f = ∑ j ∈ s, w j • (μ j).map f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, Measure.map_add _ _ hf,
      Measure.map_smul _ hf.aemeasurable, ih]

private lemma map_convexComb_eq_self {Ω : Type*} [MeasurableSpace Ω]
    {T : Ω → Ω} (hT : Measurable T) {a b : ℝ≥0∞} (hab : a + b = 1)
    {μ ν : ProbabilityMeasure Ω} (hμ : μ.map T = μ) (hν : ν.map T = ν) :
    (ProbabilityMeasure.convexComb hab μ ν).map T = ProbabilityMeasure.convexComb hab μ ν := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_convexComb,
    Measure.map_add _ _ hT, Measure.map_smul _ hT.aemeasurable,
    Measure.map_smul _ hT.aemeasurable,
    ← ProbabilityMeasure.toMeasure_map, hμ, ← ProbabilityMeasure.toMeasure_map, hν]

/-- Shift invariance is closed under binary convex combinations `ProbabilityMeasure.convexComb`.
-/
lemma IsShiftInvariant.convexComb [Add I] [MeasurableSpace A]
    {a b : ℝ≥0∞} (hab : a + b = 1) {μ ν : ProbabilityMeasure (I → A)}
    (hμ : IsShiftInvariant μ) (hν : IsShiftInvariant ν) :
    IsShiftInvariant (ProbabilityMeasure.convexComb hab μ ν) :=
  fun y ↦ map_convexComb_eq_self (measurable_configShift y) hab (hμ y) (hν y)

/-- Shift invariance is closed under any finite convex-average representation
`∑ j ∈ s, w j • μ j`. -/
lemma IsShiftInvariant.of_toMeasure_eq_sum_smul {J : Type*} [Add I] [MeasurableSpace A]
    {ν : ProbabilityMeasure (I → A)} (s : Finset J) (w : J → ℝ≥0∞)
    (μ : J → ProbabilityMeasure (I → A))
    (hsum : (ν : Measure (I → A)) = ∑ j ∈ s, w j • (μ j : Measure (I → A)))
    (hinv : ∀ j ∈ s, IsShiftInvariant (μ j)) : IsShiftInvariant ν := fun y ↦ by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, hsum, map_finset_sum_smul (measurable_configShift y)]
  exact Finset.sum_congr rfl fun j hj ↦ by rw [← ProbabilityMeasure.toMeasure_map, hinv j hj y]

/-- Shift invariance is closed under `PaperLib.ProbabilityTheory.probConvexAvg`. -/
lemma IsShiftInvariant.probConvexAvg {J : Type*} [Add I] [MeasurableSpace A]
    (s : Finset J) (w : J → ℝ≥0∞) (hw : ∑ j ∈ s, w j = 1)
    (μ : J → ProbabilityMeasure (I → A)) (hinv : ∀ j ∈ s, IsShiftInvariant (μ j)) :
    IsShiftInvariant (probConvexAvg s w hw μ) :=
  IsShiftInvariant.of_toMeasure_eq_sum_smul s w μ (toMeasure_probConvexAvg s w hw μ) hinv

/-- Reflection invariance is closed under binary convex combinations. -/
lemma IsReflectInvariant.convexComb [Neg I] [MeasurableSpace A]
    {a b : ℝ≥0∞} (hab : a + b = 1) {μ ν : ProbabilityMeasure (I → A)}
    (hμ : IsReflectInvariant μ) (hν : IsReflectInvariant ν) :
    IsReflectInvariant (ProbabilityMeasure.convexComb hab μ ν) :=
  map_convexComb_eq_self measurable_configReflect hab hμ hν

/-- Reflection invariance is closed under any finite convex-average representation
`∑ j ∈ s, w j • μ j`. -/
lemma IsReflectInvariant.of_toMeasure_eq_sum_smul {J : Type*} [Neg I] [MeasurableSpace A]
    {ν : ProbabilityMeasure (I → A)} (s : Finset J) (w : J → ℝ≥0∞)
    (μ : J → ProbabilityMeasure (I → A))
    (hsum : (ν : Measure (I → A)) = ∑ j ∈ s, w j • (μ j : Measure (I → A)))
    (hinv : ∀ j ∈ s, IsReflectInvariant (μ j)) : IsReflectInvariant ν := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, hsum, map_finset_sum_smul measurable_configReflect]
  exact Finset.sum_congr rfl fun j hj ↦ by rw [← ProbabilityMeasure.toMeasure_map, hinv j hj]

/-- Reflection invariance is closed under `PaperLib.ProbabilityTheory.probConvexAvg`. -/
lemma IsReflectInvariant.probConvexAvg {J : Type*} [Neg I] [MeasurableSpace A]
    (s : Finset J) (w : J → ℝ≥0∞) (hw : ∑ j ∈ s, w j = 1)
    (μ : J → ProbabilityMeasure (I → A)) (hinv : ∀ j ∈ s, IsReflectInvariant (μ j)) :
    IsReflectInvariant (probConvexAvg s w hw μ) :=
  IsReflectInvariant.of_toMeasure_eq_sum_smul s w μ (toMeasure_probConvexAvg s w hw μ) hinv

private lemma infinitePi_map_configShift [AddGroup I] [MeasurableSpace A]
    (ν : I → Measure A) [∀ x, IsProbabilityMeasure (ν x)] (y : I) :
    (Measure.infinitePi ν).map (configShift y) = Measure.infinitePi (fun x ↦ ν (x + y)) := by
  classical
  refine Measure.eq_infinitePi (fun x ↦ ν (x + y)) fun s t ht ↦ ?_
  rw [Measure.map_apply (measurable_configShift y)
    (MeasurableSet.pi s.countable_toSet fun x _ ↦ ht x)]
  have hpre : configShift y ⁻¹' ((s : Set I).pi t) =
      ((s.image (· + y) : Finset I) : Set I).pi (fun z ↦ t (z - y)) := by
    ext η
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_image, configShift_apply]
    exact ⟨fun h z ⟨x, hx, hz⟩ ↦ hz ▸ by simpa using h x hx,
      fun h x hx ↦ by simpa using h (x + y) ⟨x, hx, rfl⟩⟩
  rw [hpre, Measure.infinitePi_pi _ (fun z _ ↦ ht (z - y)),
    Finset.prod_image (fun x₁ _ x₂ _ h ↦ add_right_cancel h)]
  exact Finset.prod_congr rfl fun x _ ↦ by simp

private lemma infinitePi_map_configReflect [InvolutiveNeg I] [MeasurableSpace A]
    (ν : I → Measure A) [∀ x, IsProbabilityMeasure (ν x)] :
    (Measure.infinitePi ν).map configReflect = Measure.infinitePi (fun x ↦ ν (-x)) := by
  classical
  refine Measure.eq_infinitePi (fun x ↦ ν (-x)) fun s t ht ↦ ?_
  rw [Measure.map_apply measurable_configReflect
    (MeasurableSet.pi s.countable_toSet fun x _ ↦ ht x)]
  have hpre : configReflect ⁻¹' ((s : Set I).pi t) =
      ((s.image Neg.neg : Finset I) : Set I).pi (fun z ↦ t (-z)) := by
    ext η
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_image, configReflect_apply]
    exact ⟨fun h z ⟨x, hx, hz⟩ ↦ hz ▸ by simpa using h x hx,
      fun h x hx ↦ by simpa using h (-x) ⟨x, hx, rfl⟩⟩
  rw [hpre, Measure.infinitePi_pi _ (fun z _ ↦ ht (-z)),
    Finset.prod_image (fun x₁ _ x₂ _ h ↦ neg_inj.mp h)]
  exact Finset.prod_congr rfl fun x _ ↦ by simp

/-- The one-step PCA pushforward `pcaStep nbr φ` commutes with spatial translations
`configShift y` on an additive commutative group. -/
theorem pcaStep_map_configShift [AddCommGroup I] [Finite ι] [Finite A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (nbr : ι → I) (φ : (ι → A) → PMF A) (μ : ProbabilityMeasure (I → A)) (y : I) :
    (pcaStep nbr φ μ).map (configShift y) = pcaStep nbr φ (μ.map (configShift y)) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, toMeasure_pcaStep, toMeasure_pcaStep,
    ProbabilityMeasure.toMeasure_map]
  change ((μ : Measure (I → A)).bind (pcaKernel nbr φ)).map (configShift y) =
    ((μ : Measure (I → A)).map (configShift y)).bind (pcaKernel nbr φ)
  rw [Measure.map_bind (pcaKernel nbr φ).aemeasurable (measurable_configShift y).aemeasurable,
    Measure.bind_map (measurable_configShift y).aemeasurable (pcaKernel nbr φ).aemeasurable]
  refine Measure.bind_congr_right (ae_of_all _ fun η ↦ ?_)
  dsimp only
  rw [pcaKernel_apply, infinitePi_map_configShift, pcaKernel_apply]
  congr 1; ext1 x; simp only [pcaSiteLaw_def, configShift_apply, add_right_comm]

/-- A PCA preserves shift invariance of probability measures on an additive commutative group. -/
theorem IsShiftInvariant.pcaStep [AddCommGroup I] [Finite ι] [Finite A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (nbr : ι → I) (φ : (ι → A) → PMF A) {μ : ProbabilityMeasure (I → A)}
    (hμ : IsShiftInvariant μ) :
    IsShiftInvariant (pcaStep nbr φ μ) := fun y ↦ by rw [pcaStep_map_configShift, hμ y]

/-- Reflection equivariance of `pcaStep nbr φ` up to a shift `c` when the neighborhood and local
update rule are symmetric under `e : ι ≃ ι` with `-nbr k = nbr (e k) + c`. -/
theorem pcaStep_map_configReflect_of_symm [AddCommGroup I] [Finite ι] [Finite A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (nbr : ι → I) (φ : (ι → A) → PMF A) (μ : ProbabilityMeasure (I → A))
    (e : ι ≃ ι) (c : I) (he : ∀ k, -nbr k = nbr (e k) + c)
    (hφ : ∀ w : ι → A, φ (w ∘ e) = φ w) :
    (pcaStep nbr φ μ).map configReflect =
      (pcaStep nbr φ (μ.map configReflect)).map (configShift c) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, toMeasure_pcaStep,
    ProbabilityMeasure.toMeasure_map, toMeasure_pcaStep,
    ProbabilityMeasure.toMeasure_map]
  change ((μ : Measure (I → A)).bind (pcaKernel nbr φ)).map configReflect =
    (((μ : Measure (I → A)).map configReflect).bind (pcaKernel nbr φ)).map (configShift c)
  rw [Measure.map_bind (pcaKernel nbr φ).aemeasurable measurable_configReflect.aemeasurable]
  conv_rhs =>
    rw [Measure.map_bind (pcaKernel nbr φ).aemeasurable (measurable_configShift c).aemeasurable]
  have hmap : Measurable fun η : I → A ↦ ((pcaKernel nbr φ) η).map (configShift c) :=
    (Measure.measurable_map _ (measurable_configShift c)).comp (pcaKernel nbr φ).measurable
  conv_rhs => rw [Measure.bind_map measurable_configReflect.aemeasurable hmap.aemeasurable]
  refine Measure.bind_congr_right (ae_of_all _ fun η ↦ ?_)
  dsimp only
  rw [pcaKernel_apply, infinitePi_map_configReflect, pcaKernel_apply, infinitePi_map_configShift]
  congr 1; ext1 x; simp only [pcaSiteLaw_def, configReflect_apply]
  have hw : (fun k ↦ η (-x + nbr k)) = (fun j ↦ η (-((x + c) + nbr j))) ∘ e := by
    ext k; simp only [Function.comp_apply]; congr 1
    have hk := congrArg Neg.neg (he k); simp only [neg_neg] at hk
    calc
      -x + nbr k = -x - (nbr (e k) + c) := by rw [hk, sub_eq_add_neg]
      _ = -(x + c + nbr (e k)) := by abel
  rw [hw, hφ]

/-- If `μ` is both shift-invariant and reflection-invariant, and the PCA satisfies shifted
reflection symmetry, then `pcaStep nbr φ μ` is also both shift- and reflection-invariant. -/
theorem IsReflectInvariant.pcaStep_of_symm [AddCommGroup I] [Finite ι] [Finite A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (nbr : ι → I) (φ : (ι → A) → PMF A) {μ : ProbabilityMeasure (I → A)}
    (hshift : IsShiftInvariant μ) (hrefl : IsReflectInvariant μ)
    (e : ι ≃ ι) (c : I) (he : ∀ k, -nbr k = nbr (e k) + c)
    (hφ : ∀ w : ι → A, φ (w ∘ e) = φ w) :
    IsShiftInvariant (pcaStep nbr φ μ) ∧ IsReflectInvariant (pcaStep nbr φ μ) := by
  have hstep_shift : IsShiftInvariant (pcaStep nbr φ μ) := hshift.pcaStep nbr φ
  refine ⟨hstep_shift, ?_⟩
  rw [isReflectInvariant_iff, pcaStep_map_configReflect_of_symm nbr φ μ e c he hφ,
    hrefl, hstep_shift c]

end Symmetries

/-! ### Concrete non-vacuity and separation witnesses on `ℤ → Bool` -/

section Witnesses

private def witnessNbr : Fin 3 → ℤ := fun k ↦ (k : ℤ)

private def witnessDetRule : (Fin 3 → Bool) → Bool := fun w ↦ w 0 || w 1 || w 2

private noncomputable def witnessNoisePMF (b : Bool) : PMF Bool :=
  if b then
    pmfOfStochasticRow (fun out ↦ if out then (4 : ℝ) / 5 else 1 / 5)
      (fun out ↦ by cases out <;> norm_num) (by simp; norm_num)
  else
    pmfOfStochasticRow (fun out ↦ if out then (2 : ℝ) / 3 else 1 / 3)
      (fun out ↦ by cases out <;> norm_num) (by simp; norm_num)

private noncomputable def witnessPCA : (Fin 3 → Bool) → PMF Bool :=
  caNoiseRule witnessDetRule witnessNoisePMF

private noncomputable def witnessDiracFalse : ProbabilityMeasure (ℤ → Bool) :=
  ⟨Measure.dirac (fun _ ↦ false), inferInstance⟩

private noncomputable def witnessDiracOrigin : ProbabilityMeasure (ℤ → Bool) :=
  ⟨Measure.dirac (fun x ↦ decide (x = 0)), inferInstance⟩

private noncomputable def witnessDiracOne : ProbabilityMeasure (ℤ → Bool) :=
  ⟨Measure.dirac (fun x ↦ decide (x = 1)), inferInstance⟩

private lemma isShiftInvariant_witnessDiracFalse : IsShiftInvariant witnessDiracFalse := by
  intro y; apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  simp only [witnessDiracFalse, ProbabilityMeasure.coe_mk,
    Measure.map_dirac' (measurable_configShift y)]
  exact congrArg Measure.dirac (by ext x; rfl)

private lemma isReflectInvariant_witnessDiracFalse : IsReflectInvariant witnessDiracFalse := by
  apply ProbabilityMeasure.toMeasure_injective; rw [ProbabilityMeasure.toMeasure_map]
  simp only [witnessDiracFalse, ProbabilityMeasure.coe_mk,
    Measure.map_dirac' measurable_configReflect]
  exact congrArg Measure.dirac (by ext x; rfl)

private lemma isReflectInvariant_witnessDiracOrigin : IsReflectInvariant witnessDiracOrigin := by
  apply ProbabilityMeasure.toMeasure_injective; rw [ProbabilityMeasure.toMeasure_map]
  simp only [witnessDiracOrigin, ProbabilityMeasure.coe_mk,
    Measure.map_dirac' measurable_configReflect]
  exact congrArg Measure.dirac (by ext x; simp [configReflect])

private lemma not_isShiftInvariant_witnessDiracOrigin : ¬ IsShiftInvariant witnessDiracOrigin := by
  intro h
  have h1 := congrArg (fun ν : ProbabilityMeasure (ℤ → Bool) ↦
    (ν : Measure (ℤ → Bool)) (configAt 0 true)) (h 1)
  rw [ProbabilityMeasure.map_apply' _ (measurable_configShift 1).aemeasurable
    (measurableSet_configAt 0 true)] at h1
  simp [witnessDiracOrigin, configAt, configShift] at h1

private lemma not_isReflectInvariant_witnessDiracOne : ¬ IsReflectInvariant witnessDiracOne := by
  intro h
  have h1 := congrArg (fun ν : ProbabilityMeasure (ℤ → Bool) ↦
    (ν : Measure (ℤ → Bool)) (configAt 1 true)) h
  rw [ProbabilityMeasure.map_apply' _ measurable_configReflect.aemeasurable
    (measurableSet_configAt 1 true)] at h1
  simp [witnessDiracOne, configAt, configReflect] at h1

/-- Non-vacuity witness on `ℤ → Bool`: there exist a three-site neighborhood `nbr`, a noisy
reflection-symmetric local rule `φ`, and a shift- and reflection-invariant initial law `μ` whose
transition kernel `pcaKernel nbr φ` is Markov, whose one-step pushforward assigns probability
`2 / 3` to `configAt 0 true` and `4 / 9` to sites `{0, 1}` simultaneously being `true`, and which
preserves both shift and reflection invariance. -/
private theorem exists_noisy_threeNbr_pcaStep_witness :
    ∃ (nbr : Fin 3 → ℤ) (φ : (Fin 3 → Bool) → PMF Bool)
      (μ : ProbabilityMeasure (ℤ → Bool)),
      IsMarkovKernel (pcaKernel nbr φ) ∧
      IsShiftInvariant μ ∧ IsReflectInvariant μ ∧
      (pcaStep nbr φ μ : Measure (ℤ → Bool)).real (configAt 0 true) = 2 / 3 ∧
      (pcaStep nbr φ μ : Measure (ℤ → Bool)).real
        (configEqCylinder {0, 1} (fun _ ↦ true)) = 4 / 9 ∧
      IsShiftInvariant (pcaStep nbr φ μ) ∧
      IsReflectInvariant (pcaStep nbr φ μ) := by
  have hval : (witnessPCA (fun _ ↦ false) true).toReal = 2 / 3 := by
    simp only [witnessPCA, caNoiseRule_apply, witnessDetRule, witnessNoisePMF]; norm_num
  have h1 : (pcaStep witnessNbr witnessPCA witnessDiracFalse : Measure (ℤ → Bool)).real
      (configAt 0 true) = 2 / 3 := by
    rw [configAt_eq_configEqCylinder, pcaStep_cylinder_real]
    simp only [witnessDiracFalse, ProbabilityMeasure.coe_mk, integral_dirac]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, Finset.card_singleton, pow_one,
      hval]
  have h2 : (pcaStep witnessNbr witnessPCA witnessDiracFalse : Measure (ℤ → Bool)).real
      (configEqCylinder {0, 1} (fun _ ↦ true)) = 4 / 9 := by
    rw [pcaStep_cylinder_real]
    simp only [witnessDiracFalse, ProbabilityMeasure.coe_mk, integral_dirac]
    have hcard : ({0, 1} : Finset ℤ).card = 2 := by decide
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, hcard, hval]; norm_num
  have hsym : IsShiftInvariant (pcaStep witnessNbr witnessPCA witnessDiracFalse) ∧
      IsReflectInvariant (pcaStep witnessNbr witnessPCA witnessDiracFalse) := by
    refine IsReflectInvariant.pcaStep_of_symm witnessNbr witnessPCA
      isShiftInvariant_witnessDiracFalse isReflectInvariant_witnessDiracFalse
      Fin.revPerm (-2) ?_ ?_
    · intro k; fin_cases k <;> simp [witnessNbr]
    · intro w
      simp only [witnessPCA, caNoiseRule_def, witnessDetRule, Function.comp_apply,
        Fin.revPerm_apply]
      have h0 : Fin.rev (0 : Fin 3) = 2 := rfl
      have h1' : Fin.rev (1 : Fin 3) = 1 := rfl
      have h2' : Fin.rev (2 : Fin 3) = 0 := rfl
      rw [h0, h1', h2']; cases w 0 <;> cases w 1 <;> cases w 2 <;> rfl
  exact ⟨witnessNbr, witnessPCA, witnessDiracFalse, inferInstance,
    isShiftInvariant_witnessDiracFalse, isReflectInvariant_witnessDiracFalse,
    h1, h2, hsym.1, hsym.2⟩

/-- Nontrivial separation witness on `ProbabilityMeasure (ℤ → Bool)` exhibiting three distinct
laws separating shift-and-reflection invariance, reflection-only invariance, and non-invariance. -/
theorem exists_nontrivial_shift_and_reflect_separation :
    Nontrivial (ℤ → Bool) ∧
      ∃ μ₁ μ₂ μ₃ : ProbabilityMeasure (ℤ → Bool),
        IsShiftInvariant μ₁ ∧ IsReflectInvariant μ₁ ∧
        ¬ IsShiftInvariant μ₂ ∧ IsReflectInvariant μ₂ ∧
        ¬ IsReflectInvariant μ₃ ∧ μ₁ ≠ μ₂ ∧ μ₂ ≠ μ₃ := by
  refine ⟨⟨⟨fun _ ↦ false, fun _ ↦ true, fun h ↦ by simpa using congrFun h 0⟩⟩,
    witnessDiracFalse, witnessDiracOrigin, witnessDiracOne,
    isShiftInvariant_witnessDiracFalse, isReflectInvariant_witnessDiracFalse,
    not_isShiftInvariant_witnessDiracOrigin, isReflectInvariant_witnessDiracOrigin,
    not_isReflectInvariant_witnessDiracOne, ?_, ?_⟩
  · intro h
    have h0 := congrArg (fun ν : ProbabilityMeasure (ℤ → Bool) ↦
      (ν : Measure (ℤ → Bool)) (configAt 0 true)) h
    simp [witnessDiracFalse, witnessDiracOrigin] at h0
  · intro h
    have h0 := congrArg (fun ν : ProbabilityMeasure (ℤ → Bool) ↦
      (ν : Measure (ℤ → Bool)) (configAt 0 true)) h
    simp [witnessDiracOrigin, witnessDiracOne] at h0

end Witnesses

end PaperLib.ProbabilityTheory
