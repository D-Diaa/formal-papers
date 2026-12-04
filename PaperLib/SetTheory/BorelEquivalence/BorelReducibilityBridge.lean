module

public import Mathlib.Probability.ProductMeasure
public import PaperLib.SetTheory.Descriptive.AnalyticComplete
public import PaperLib.SetTheory.Descriptive.BorelHomomorphism
public import PaperLib.SetTheory.Descriptive.IllFoundedTree
public import PaperLib.SetTheory.Descriptive.MeagerEquivalence
public import PaperLib.SetTheory.Descriptive.ShiftTailEquivalence

import PaperLib.Dynamics.OrbitEquivalence.BorelEquivalence
import PaperLib.MeasureTheory.Constructions.Basic
import PaperLib.MeasureTheory.Constructions.CoanalyticSet
import PaperLib.SetTheory.Descriptive.BorelGraph
import PaperLib.SetTheory.Descriptive.Defs
import PaperLib.SetTheory.Descriptive.EOne
import PaperLib.SetTheory.Descriptive.GlimmEffros
import PaperLib.SetTheory.Descriptive.HyperfiniteEquivalence
import PaperLib.SetTheory.Descriptive.Hypersmooth
import PaperLib.SetTheory.Descriptive.ProjectiveHierarchy
import PaperLib.SetTheory.Descriptive.PrunedTree
import PaperLib.SetTheory.Descriptive.SuslinBaire
import PaperLib.SetTheory.Descriptive.TreeTopology
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.MetricSpace.Perfect
import TauCeti.SetTheory.Descriptive.Antichain
import TauCeti.SetTheory.Descriptive.BorelReducibility
import TauCeti.SetTheory.Descriptive.ClosedEquivalence
import TauCeti.SetTheory.Descriptive.EZero
import TauCeti.SetTheory.Descriptive.Tree
import TauCeti.Topology.Instances.CantorSpace

/-!
# Setoid and Subset Borel Reducibility Bridges, Smoothness Equivalences, and Completeness

This module develops a unified bridge between Borel reducibility of subsets (`Set.BorelReducible`)
and Borel reducibility of equivalence relations (`Setoid.BorelReducible`) under standard Lean
axioms:

1. **Indicator setoids and subset-to-setoid reductions**:
   for any `A : Set X`, `indicatorSetoid A` partitions `X` into `A` and `Aᶜ`, characterizing
   Borelness (`(indicatorSetoid A).IsBorel ↔ MeasurableSet A`), smoothness
   (`(indicatorSetoid A).IsSmooth ↔ MeasurableSet A`), and subset Borel reducibility up to
   complementation (`Set.BorelReducible B A ∨ Set.BorelReducible B Aᶜ ↔
   (indicatorSetoid B).BorelReducible (indicatorSetoid A)`) as well as basepoint-anchored unary
   setoid reductions (`setBorelReducible_iff_unarySetoidReducible`).
2. **Preorder, bireducibility equivalence, quotient cardinality, and normal forms**:
   explicit `Preorder` and `Equivalence` structures and bundled laws for both `Set.BorelReducible`
   and `Setoid.BorelReducible`, quotient cardinality monotonicity and invariance, and countable
   quotient normal forms `⊥ : Setoid (Fin n)` and `⊥ : Setoid ℕ`.
3. **Downward closure and smoothness characterizations**:
   unifying `Setoid.IsSmooth` with Borel selectors (`isSmooth_of_borelSelector`), Borel
   transversals (`isSmooth_iff_borelTransversal_of_countableBorel`), closed equivalence graphs
   (`isSmooth_of_isClosedGraph`), countable quotients (`isSmooth_of_countableQuotient`), and
   downward closure of `IsBorel`, `IsSmooth`, `IsHyperfiniteBorel`, and `IsCountableBorel` under
   injective and countable-to-one Borel reductions (`borelReducible_isCountableBorel`).
4. **Eventual equality $E_0$, Baire category, product measure, and shift-tail equivalence**:
   Baire-category generic ergodicity (`eventualEquality_notSmooth_baireCategory`), a direct
   measure-theoretic proof of non-smoothness via product probability measures
   `Measure.infinitePi` (`eventualEquality_notSmooth_productMeasure`),
   bireducibility of `Descriptive.cantorShiftTailSetoid` and `Descriptive.cardEventualEqSetoid`
   with `TauCeti.eZero`, and strict reducibility chains (`Setoid.BorelStrictlyReducible`).
5. **Analytic hardness and ill-founded tree completeness**:
   unifying `Descriptive.IsAnalyticHard`, `Set.BorelReducible`, `Descriptive.Tree.illFoundedSet ℕ`,
   `Descriptive.illFoundedTreeSet`, `Descriptive.IsSigma11Complete`, non-smoothness of
   `indicatorSetoid A` for analytic-hard `A`, and concrete positive and negative witnesses.

## Main declarations

- `PaperLib.SetTheory.BorelEquivalence.indicatorSetoid`,
  `PaperLib.SetTheory.BorelEquivalence.isBorel_indicatorSetoid_iff`,
  `PaperLib.SetTheory.BorelEquivalence.isSmooth_indicatorSetoid_iff`,
  `PaperLib.SetTheory.BorelEquivalence.setBorelReducible_or_compl_iff_indicatorSetoid`,
  `PaperLib.SetTheory.BorelEquivalence.setBorelReducible_iff_unarySetoidReducible`.
- `PaperLib.SetTheory.BorelEquivalence.setBorelReduciblePreorder`,
  `PaperLib.SetTheory.BorelEquivalence.setBorelBireducibleEquivalence`,
  `PaperLib.SetTheory.BorelEquivalence.setoidBorelReduciblePreorder`,
  `PaperLib.SetTheory.BorelEquivalence.setoidBorelBireducibleEquivalence`,
  `PaperLib.SetTheory.BorelEquivalence.borelReducible_preorder_bireducibleEquiv`.
- `PaperLib.SetTheory.BorelEquivalence.isSmooth_of_borelSelector`,
  `PaperLib.SetTheory.BorelEquivalence.isSmooth_iff_borelTransversal_of_countableBorel`,
  `PaperLib.SetTheory.BorelEquivalence.isSmooth_of_isClosedGraph`,
  `PaperLib.SetTheory.BorelEquivalence.borelReducible_isCountableBorel`.
- `PaperLib.SetTheory.BorelEquivalence.eventualEquality_notSmooth_baireCategory`,
  `PaperLib.SetTheory.BorelEquivalence.eventualEquality_notSmooth_productMeasure`,
  `PaperLib.SetTheory.BorelEquivalence.cantorShiftTail_bireducible_eZero`.
- `PaperLib.SetTheory.BorelEquivalence.isAnalyticHard_of_borelReducible`,
  `PaperLib.SetTheory.BorelEquivalence.isAnalyticHard_not_borel`,
  `PaperLib.SetTheory.BorelEquivalence.setBorelReducible_illFoundedNat_of_analytic`,
  `PaperLib.SetTheory.BorelEquivalence.isSigma11Complete_iff_analyticComplete_illFoundedNat`.

## References

- A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics, vol. 156,
  Springer-Verlag, New York, 1995, ISBN 0-387-94374-9, DOI: 10.1007/978-1-4612-4190-4.
- V. Kanovei, *Borel Equivalence Relations*, University Lecture Series, vol. 44,
  American Mathematical Society, 2008, DOI: 10.1090/ulect/044.
- L. A. Harrington, A. S. Kechris, and A. Louveau, *A Glimm–Effros dichotomy for Borel
  equivalence relations*, Journal of the American Mathematical Society (1990),
  DOI: 10.1090/s0894-0347-1990-1057041-5.
-/

open Cardinal Descriptive Filter Function MeasureTheory PiNat Set TopologicalSpace Topology
open scoped Descriptive.Tree ENNReal

public section

namespace PaperLib.SetTheory.BorelEquivalence

universe u v

/-! ### 1. Indicator Setoids and Subset-to-Setoid Borel Reducibility Bridges -/

section IndicatorSetoid

variable {X Y : Type*}

/-- The two-class equivalence relation on `X` induced by membership in `A : Set X`: two points
are equivalent iff both belong to `A` or neither belongs to `A`. -/
@[expose]
def indicatorSetoid (A : Set X) : Setoid X where
  r x y := x ∈ A ↔ y ∈ A
  iseqv :=
    { refl := fun _ ↦ Iff.rfl
      symm := fun h ↦ h.symm
      trans := fun h₁ h₂ ↦ h₁.trans h₂ }

/-- Characterization of equivalence under `indicatorSetoid A`: `x` and `y` are equivalent iff
`x ∈ A ↔ y ∈ A`. -/
@[simp]
theorem indicatorSetoid_iff {A : Set X} {x y : X} :
    indicatorSetoid A x y ↔ (x ∈ A ↔ y ∈ A) :=
  Iff.rfl

/-- Taking complements does not change `indicatorSetoid`. -/
@[simp]
theorem indicatorSetoid_compl (A : Set X) :
    indicatorSetoid Aᶜ = indicatorSetoid A := by
  ext x y
  simp [not_iff_not]

/-- The indicator setoid of the empty set is the indiscrete equivalence relation `⊤`. -/
theorem indicatorSetoid_empty (X : Type*) :
    indicatorSetoid (∅ : Set X) = ⊤ := by
  ext x y
  simp

/-- The indicator setoid of `Set.univ` is the indiscrete equivalence relation `⊤`. -/
theorem indicatorSetoid_univ (X : Type*) :
    indicatorSetoid (Set.univ : Set X) = ⊤ := by
  ext x y
  simp

/-- `indicatorSetoid A` has a measurable graph in `X × X` iff `A` is measurable in `X`. -/
theorem isBorel_indicatorSetoid_iff [MeasurableSpace X] {A : Set X} :
    (indicatorSetoid A).IsBorel ↔ MeasurableSet A := by
  rw [Setoid.isBorel_iff]
  refine ⟨fun hgraph ↦ ?_, fun hA ↦ ?_⟩
  · rcases A.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · exact MeasurableSet.empty
    · have hcls : {y : X | indicatorSetoid A x₀ y} = A := by
        ext y
        simp [hx₀]
      have hm : MeasurableSet {y : X | indicatorSetoid A x₀ y} :=
        hgraph.preimage (measurable_const.prodMk measurable_id)
      rwa [hcls] at hm
  · have hgraph : {p : X × X | indicatorSetoid A p.1 p.2} =
        ((Prod.fst ⁻¹' A) ∩ (Prod.snd ⁻¹' A)) ∪
          ((Prod.fst ⁻¹' Aᶜ) ∩ (Prod.snd ⁻¹' Aᶜ)) := by
      ext ⟨x, y⟩
      simp only [mem_ofPred_eq, indicatorSetoid_iff, mem_union, mem_inter_iff, mem_preimage,
        mem_compl_iff]
      tauto
    rw [hgraph]
    exact ((hA.preimage measurable_fst).inter (hA.preimage measurable_snd)).union
      ((hA.compl.preimage measurable_fst).inter (hA.compl.preimage measurable_snd))

/-- `indicatorSetoid A` is smooth on `[MeasurableSpace X]` iff `A` is measurable. -/
theorem isSmooth_indicatorSetoid_iff [MeasurableSpace X] {A : Set X} :
    (indicatorSetoid A).IsSmooth ↔ MeasurableSet A := by
  refine ⟨fun hsm ↦ isBorel_indicatorSetoid_iff.mp hsm.isBorel, fun hA ↦ ?_⟩
  classical
  let f : X → ℕ → Bool := fun x _ ↦ if x ∈ A then true else false
  have hf_meas : Measurable f :=
    Measurable.of_eval fun _ ↦ Measurable.ite hA measurable_const measurable_const
  refine Setoid.isSmooth_iff.mpr ⟨f, hf_meas, fun x y ↦ ?_⟩
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
  · simp [f, hx, hy]
  · exact iff_of_false (by simp [hx, hy]) fun h ↦ absurd (congrFun h 0) (by simp [f, hx, hy])
  · exact iff_of_false (by simp [hx, hy]) fun h ↦ absurd (congrFun h 0) (by simp [f, hx, hy])
  · simp [f, hx, hy]

/-- With respect to the intrinsic Borel $\sigma$-algebra `borel X` of a topological space,
`indicatorSetoid A` is smooth iff `A` is Borel measurable. -/
theorem isSmooth_borel_indicatorSetoid_iff [TopologicalSpace X] {A : Set X} :
    @Setoid.IsSmooth X (borel X) (indicatorSetoid A) ↔ @MeasurableSet X (borel X) A :=
  @isSmooth_indicatorSetoid_iff X (borel X) A

/-- `indicatorSetoid A` is finite Borel iff `A` is measurable and both `A` and `Aᶜ` are finite. -/
theorem isFiniteBorel_indicatorSetoid_iff [MeasurableSpace X] {A : Set X} :
    (indicatorSetoid A).IsFiniteBorel ↔ MeasurableSet A ∧ A.Finite ∧ Aᶜ.Finite := by
  rw [Setoid.isFiniteBorel_iff, isBorel_indicatorSetoid_iff]
  refine ⟨fun ⟨hA, hfin⟩ ↦ ⟨hA, ?_, ?_⟩, fun ⟨hA, hfinA, hfinAc⟩ ↦ ⟨hA, fun x ↦ ?_⟩⟩
  · rcases A.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · exact finite_empty
    · have hcls : {y : X | indicatorSetoid A x₀ y} = A := by ext y; simp [hx₀]
      exact hcls ▸ hfin x₀
  · rcases Aᶜ.eq_empty_or_nonempty with hce | ⟨x₀, hx₀⟩
    · rw [hce]; exact finite_empty
    · have hx₀' : x₀ ∉ A := hx₀
      have hcls : {y : X | indicatorSetoid A x₀ y} = Aᶜ := by ext y; simp [hx₀']
      exact hcls ▸ hfin x₀
  · by_cases hx : x ∈ A
    · have hcls : {y : X | indicatorSetoid A x y} = A := by ext y; simp [hx]
      rw [hcls]; exact hfinA
    · have hcls : {y : X | indicatorSetoid A x y} = Aᶜ := by ext y; simp [hx]
      rw [hcls]; exact hfinAc

/-- `indicatorSetoid A` is countable Borel iff `A` is measurable and both `A` and `Aᶜ` are
countable. -/
theorem isCountableBorel_indicatorSetoid_iff [MeasurableSpace X] {A : Set X} :
    (indicatorSetoid A).IsCountableBorel ↔ MeasurableSet A ∧ A.Countable ∧ Aᶜ.Countable := by
  refine ⟨fun h ↦ ⟨isBorel_indicatorSetoid_iff.mp h.isBorel, ?_, ?_⟩,
    fun ⟨hA, hcntA, hcntAc⟩ ↦ (Setoid.isCountableBorel_iff _).mpr
      ⟨isBorel_indicatorSetoid_iff.mpr hA, fun x ↦ ?_⟩⟩
  · rcases A.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · exact countable_empty
    · have hcls : {y : X | indicatorSetoid A x₀ y} = A := by ext y; simp [hx₀]
      exact hcls ▸ h.countable_equivClass x₀
  · rcases Aᶜ.eq_empty_or_nonempty with hce | ⟨x₀, hx₀⟩
    · rw [hce]; exact countable_empty
    · have hx₀' : x₀ ∉ A := hx₀
      have hcls : {y : X | indicatorSetoid A x₀ y} = Aᶜ := by ext y; simp [hx₀']
      exact hcls ▸ h.countable_equivClass x₀
  · by_cases hx : x ∈ A
    · have hcls : {y : X | indicatorSetoid A x y} = A := by ext y; simp [hx]
      rw [hcls]; exact hcntA
    · have hcls : {y : X | indicatorSetoid A x y} = Aᶜ := by ext y; simp [hx]
      rw [hcls]; exact hcntAc

/-- Any subset Borel reduction `Set.BorelReducible B A` induces a Borel reduction from
`indicatorSetoid B` to `indicatorSetoid A`. -/
theorem borelReducible_indicatorSetoid_of_set [TopologicalSpace Y] [TopologicalSpace X]
    {B : Set Y} {A : Set X} (h : Set.BorelReducible B A) :
    @Setoid.BorelReducible Y X (borel Y) (borel X) (indicatorSetoid B) (indicatorSetoid A) := by
  obtain ⟨f, hf_meas, hpre⟩ := Set.borelReducible_iff.mp h
  have hmem : ∀ y : Y, y ∈ B ↔ f y ∈ A := fun y ↦ by rw [← hpre]; rfl
  exact (@Setoid.borelReducible_iff Y X (borel Y) (borel X)
    (indicatorSetoid B) (indicatorSetoid A)).mpr
    ⟨f, hf_meas, fun y₁ y₂ ↦ by simp only [indicatorSetoid_iff, hmem]⟩

/-- **Universal Set-to-Setoid Reducibility Bridge**: for any topological spaces `Y` and `X` and
arbitrary subsets `B : Set Y`, `A : Set X` (with zero side conditions), `B` is Borel reducible
to `A` or `Aᶜ` if and only if `indicatorSetoid B` is Borel reducible to `indicatorSetoid A`. -/
theorem setBorelReducible_or_compl_iff_indicatorSetoid
    [TopologicalSpace Y] [TopologicalSpace X] (B : Set Y) (A : Set X) :
    Set.BorelReducible B A ∨ Set.BorelReducible B Aᶜ ↔
      @Setoid.BorelReducible Y X (borel Y) (borel X) (indicatorSetoid B) (indicatorSetoid A) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with hBA | hBAc
    · exact borelReducible_indicatorSetoid_of_set hBA
    · have hred := borelReducible_indicatorSetoid_of_set hBAc
      rwa [indicatorSetoid_compl] at hred
  · obtain ⟨f, hf_meas, hred⟩ :=
      (@Setoid.borelReducible_iff Y X (borel Y) (borel X)
        (indicatorSetoid B) (indicatorSetoid A)).mp h
    by_cases hY : IsEmpty Y
    · refine Or.inl (Set.borelReducible_iff.mpr ⟨f, hf_meas, ?_⟩)
      ext y
      exact (hY.false y).elim
    · obtain ⟨y₀⟩ := not_isEmpty_iff.mp hY
      have hanchor : ∀ y : Y, (y ∈ B ↔ y₀ ∈ B) ↔ (f y ∈ A ↔ f y₀ ∈ A) := fun y ↦
        (@indicatorSetoid_iff Y B y y₀).symm.trans
          ((hred y y₀).trans (@indicatorSetoid_iff X A (f y) (f y₀)))
      by_cases hpol : y₀ ∈ B ↔ f y₀ ∈ A
      · refine Or.inl (Set.borelReducible_iff.mpr ⟨f, hf_meas, ?_⟩)
        ext y
        have hy := hanchor y
        tauto
      · refine Or.inr (Set.borelReducible_iff.mpr ⟨f, hf_meas, ?_⟩)
        ext y
        have hy := hanchor y
        simp only [mem_preimage, mem_compl_iff]
        tauto

/-- **Basepoint-Anchored Unary Setoid Reducibility Characterization**: on any nonempty topological
space `Y`, `Set.BorelReducible B A` holds if and only if there exists a Borel reduction from
`indicatorSetoid B` to `indicatorSetoid A` preserving membership polarity at a single anchor
point `y₀ : Y`. -/
theorem setBorelReducible_iff_unarySetoidReducible
    [TopologicalSpace Y] [TopologicalSpace X] [Nonempty Y] (B : Set Y) (A : Set X) :
    Set.BorelReducible B A ↔
      ∃ f : Y → X, @Measurable Y X (borel Y) (borel X) f ∧
        (∀ y₁ y₂ : Y, indicatorSetoid B y₁ y₂ ↔ indicatorSetoid A (f y₁) (f y₂)) ∧
        (∃ y₀ : Y, y₀ ∈ B ↔ f y₀ ∈ A) := by
  refine ⟨fun h ↦ ?_, fun ⟨f, hf_meas, hred, y₀, hy₀⟩ ↦ ?_⟩
  · obtain ⟨f, hf_meas, hpre⟩ := Set.borelReducible_iff.mp h
    obtain ⟨y₀⟩ := ‹Nonempty Y›
    have hmem : ∀ y : Y, y ∈ B ↔ f y ∈ A := fun y ↦ by rw [← hpre]; rfl
    exact ⟨f, hf_meas, fun y₁ y₂ ↦ by simp only [indicatorSetoid_iff, hmem], y₀, hmem y₀⟩
  · refine Set.borelReducible_iff.mpr ⟨f, hf_meas, ?_⟩
    ext y
    have h1 := @indicatorSetoid_iff Y B y y₀
    have h2 := @indicatorSetoid_iff X A (f y) (f y₀)
    have h12 := hred y y₀
    tauto

/-- Positive-anchor characterization of `Set.BorelReducible B A` when `B.Nonempty`. -/
theorem setBorelReducible_iff_indicatorSetoid_of_nonempty
    [TopologicalSpace Y] [TopologicalSpace X] {B : Set Y} (hB : B.Nonempty) (A : Set X) :
    Set.BorelReducible B A ↔
      ∃ f : Y → X, @Measurable Y X (borel Y) (borel X) f ∧
        (∀ y₁ y₂ : Y, indicatorSetoid B y₁ y₂ ↔ indicatorSetoid A (f y₁) (f y₂)) ∧
        (∃ y₀ ∈ B, f y₀ ∈ A) := by
  obtain ⟨y₀, hy₀⟩ := hB
  refine ⟨fun h ↦ ?_, fun ⟨f, hf_meas, hred, y₁, hy₁, hfy₁⟩ ↦ ?_⟩
  · obtain ⟨f, hf_meas, hpre⟩ := Set.borelReducible_iff.mp h
    have hmem : ∀ y : Y, y ∈ B ↔ f y ∈ A := fun y ↦ by rw [← hpre]; rfl
    exact ⟨f, hf_meas, fun y₁ y₂ ↦ by simp only [indicatorSetoid_iff, hmem], y₀, hy₀,
      (hmem y₀).mp hy₀⟩
  · refine Set.borelReducible_iff.mpr ⟨f, hf_meas, ?_⟩
    ext y
    have h1 := @indicatorSetoid_iff Y B y y₁
    have h2 := @indicatorSetoid_iff X A (f y) (f y₁)
    have h12 := hred y y₁
    tauto

/-- Every Borel subset `B ⊆ Y` Borel-reduces to every proper subset `A ⊆ X` (both `A` and `Aᶜ`
nonempty), and `indicatorSetoid B` Borel-reduces to `indicatorSetoid A`. -/
theorem borelReducible_indicatorSetoid_of_borel
    [TopologicalSpace Y] [TopologicalSpace X] {B : Set Y} (hB : @MeasurableSet Y (borel Y) B)
    {A : Set X} (hAne : A.Nonempty) (hAcne : Aᶜ.Nonempty) :
    Set.BorelReducible B A ∧
      @Setoid.BorelReducible Y X (borel Y) (borel X) (indicatorSetoid B) (indicatorSetoid A) := by
  obtain ⟨x₁, hx₁⟩ := hAne
  obtain ⟨x₀, hx₀⟩ := hAcne
  have hx₀' : x₀ ∉ A := hx₀
  let _ : MeasurableSpace Y := borel Y
  let _ : MeasurableSpace X := borel X
  classical
  let f : Y → X := fun y ↦ if y ∈ B then x₁ else x₀
  have hf_meas : @Measurable Y X (borel Y) (borel X) f :=
    Measurable.ite hB measurable_const measurable_const
  have hpre : f ⁻¹' A = B := by
    ext y
    by_cases hy : y ∈ B
    · simp [f, hy, hx₁]
    · simp [f, hy, hx₀']
  have hset : Set.BorelReducible B A := Set.borelReducible_iff.mpr ⟨f, hf_meas, hpre⟩
  exact ⟨hset, borelReducible_indicatorSetoid_of_set hset⟩

/-- Every proper Borel subset `A ⊆ X` induces an indicator setoid Borel bireducible with
equality `(⊥ : Setoid Bool)` on `Bool`. -/
theorem borelBireducible_indicatorSetoid_bot_bool
    [TopologicalSpace X] {A : Set X} (hA : @MeasurableSet X (borel X) A)
    (hAne : A.Nonempty) (hAcne : Aᶜ.Nonempty) :
    @Setoid.BorelBireducible X Bool (borel X) inferInstance (indicatorSetoid A) (⊥ : Setoid Bool)
      := by
  let _ : MeasurableSpace X := borel X
  obtain ⟨x₁, hx₁⟩ := hAne
  obtain ⟨x₀, hx₀⟩ := hAcne
  have hx₀' : x₀ ∉ A := hx₀
  classical
  refine Setoid.borelBireducible_iff.mpr ⟨?_, ?_⟩
  · let f : X → Bool := fun x ↦ if x ∈ A then true else false
    have hf_meas : @Measurable X Bool (borel X) inferInstance f :=
      Measurable.ite hA measurable_const measurable_const
    refine (@Setoid.borelReducible_iff X Bool (borel X) inferInstance
      (indicatorSetoid A) (⊥ : Setoid Bool)).mpr ⟨f, hf_meas, fun x y ↦ ?_⟩
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [f, hx, hy]
  · let g : Bool → X := fun b ↦ if b then x₁ else x₀
    have hg_meas : @Measurable Bool X inferInstance (borel X) g :=
      measurable_of_countable g
    refine (@Setoid.borelReducible_iff Bool X inferInstance (borel X)
      (⊥ : Setoid Bool) (indicatorSetoid A)).mpr ⟨g, hg_meas, fun b₁ b₂ ↦ ?_⟩
    cases b₁ <;> cases b₂ <;> simp [g, hx₁, hx₀']

end IndicatorSetoid

/-! ### 2. Preorders, Bireducibility Equivalences, Quotient Cardinalities, and Normal Forms -/

section PreorderAndEquivalence

variable {X Y Z : Type*}

/-- Reflexivity of `Set.BorelReducible`. -/
theorem setBorelReducible_refl [TopologicalSpace X] (A : Set X) :
    Set.BorelReducible A A :=
  Set.BorelReducible.refl A

/-- Transitivity of `Set.BorelReducible`. -/
theorem setBorelReducible_trans [TopologicalSpace Z] [TopologicalSpace Y] [TopologicalSpace X]
    {C : Set Z} {B : Set Y} {A : Set X}
    (h₁ : Set.BorelReducible C B) (h₂ : Set.BorelReducible B A) :
    Set.BorelReducible C A :=
  h₁.trans h₂

/-- Complementation invariance of `Set.BorelReducible`. -/
theorem setBorelReducible_compl_iff [TopologicalSpace Y] [TopologicalSpace X]
    (B : Set Y) (A : Set X) :
    Set.BorelReducible Bᶜ Aᶜ ↔ Set.BorelReducible B A :=
  Set.borelReducible_compl_iff

/-- Two subsets `B : Set Y` and `A : Set X` are **Borel bireducible** (`setBorelBireducible B A`)
when `Set.BorelReducible B A` and `Set.BorelReducible A B`. -/
@[expose]
def setBorelBireducible [TopologicalSpace Y] [TopologicalSpace X] (B : Set Y) (A : Set X) : Prop :=
  Set.BorelReducible B A ∧ Set.BorelReducible A B

/-- Characterization of `setBorelBireducible`. -/
@[grind =]
theorem setBorelBireducible_iff [TopologicalSpace Y] [TopologicalSpace X]
    {B : Set Y} {A : Set X} :
    setBorelBireducible B A ↔ Set.BorelReducible B A ∧ Set.BorelReducible A B :=
  Iff.rfl

/-- Explicit `Preorder` structure induced by `Set.BorelReducible` on `Set X`. -/
@[expose, instance_reducible]
def setBorelReduciblePreorder (X : Type*) [TopologicalSpace X] : Preorder (Set X) where
  le := fun B A : Set X ↦ Set.BorelReducible B A
  lt := fun B A : Set X ↦ Set.BorelReducible B A ∧ ¬ Set.BorelReducible A B
  le_refl := fun A : Set X ↦ Set.BorelReducible.refl A
  le_trans := fun _ _ _ h₁ h₂ ↦ h₁.trans h₂
  lt_iff_le_not_ge := fun _ _ ↦ Iff.rfl

/-- Order relation of `setBorelReduciblePreorder`. -/
@[simp]
lemma setBorelReduciblePreorder_le (X : Type*) [TopologicalSpace X] (B A : Set X) :
    (setBorelReduciblePreorder X).le B A ↔ Set.BorelReducible B A :=
  Iff.rfl

/-- Equivalence relation for `setBorelBireducible` on `Set X`. -/
theorem setBorelBireducibleEquivalence (X : Type*) [TopologicalSpace X] :
    Equivalence (@setBorelBireducible X X _ _) where
  refl A := ⟨Set.BorelReducible.refl A, Set.BorelReducible.refl A⟩
  symm h := ⟨h.2, h.1⟩
  trans h₁ h₂ := ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

/-- Explicit `Preorder` structure induced by `Setoid.BorelReducible` on `Setoid X`. -/
@[expose, instance_reducible]
def setoidBorelReduciblePreorder (X : Type*) [MeasurableSpace X] : Preorder (Setoid X) where
  le := fun E F : Setoid X ↦ E.BorelReducible F
  lt := fun E F : Setoid X ↦ E.BorelReducible F ∧ ¬ F.BorelReducible E
  le_refl := fun E : Setoid X ↦ Setoid.BorelReducible.refl E
  le_trans := fun _ _ _ h₁ h₂ ↦ h₁.trans h₂
  lt_iff_le_not_ge := fun _ _ ↦ Iff.rfl

/-- Order relation of `setoidBorelReduciblePreorder`. -/
@[simp]
lemma setoidBorelReduciblePreorder_le (X : Type*) [MeasurableSpace X] (E F : Setoid X) :
    (setoidBorelReduciblePreorder X).le E F ↔ E.BorelReducible F :=
  Iff.rfl

/-- Equivalence relation for `Setoid.BorelBireducible` on `Setoid X`. -/
theorem setoidBorelBireducibleEquivalence (X : Type*) [MeasurableSpace X] :
    Equivalence (@Setoid.BorelBireducible X X _ _) where
  refl := Setoid.BorelBireducible.refl
  symm h := h.symm
  trans h₁ h₂ := h₁.trans h₂

/-- Countable-quotient Borel reducibility reduces to universe-lifted quotient cardinality
comparison when `E` has measurable equivalence classes. -/
theorem countableQuotient_borelReducible_iff_lift_mk_le
    {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
    {E : Setoid X} {F : Setoid Y} [Countable (Quotient F)]
    (hE : ∀ x : X, MeasurableSet {y : X | E x y}) :
    E.BorelReducible F ↔ Cardinal.lift.{v} #(Quotient E) ≤ Cardinal.lift.{u} #(Quotient F) :=
  Setoid.borelReducible_iff_lift_mk_quotient_le_of_countable hE

/-- Countable-quotient Borel bireducibility reduces to universe-lifted quotient cardinality
equality when both `E` and `F` have measurable equivalence classes. -/
theorem countableQuotient_borelBireducible_iff_lift_mk_eq
    {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
    {E : Setoid X} {F : Setoid Y} [Countable (Quotient F)]
    (hE : ∀ x : X, MeasurableSet {y : X | E x y})
    (hF : ∀ y : Y, MeasurableSet {z : Y | F y z}) :
    E.BorelBireducible F ↔ Cardinal.lift.{v} #(Quotient E) = Cardinal.lift.{u} #(Quotient F) :=
  Setoid.borelBireducible_iff_lift_mk_quotient_eq_of_countable hE hF

/-- Every Borel equivalence relation with countable quotient and measurable classes is Borel
bireducible either to `(⊥ : Setoid (Fin n))` for some `n : ℕ` or to `(⊥ : Setoid ℕ)`. -/
theorem countableQuotient_exists_borelBireducible_fin_or_nat
    {X : Type*} [MeasurableSpace X] {E : Setoid X} [Countable (Quotient E)]
    (hE : ∀ x : X, MeasurableSet {y : X | E x y}) :
    (∃ n : ℕ, E.BorelBireducible (⊥ : Setoid (Fin n))) ∨
      E.BorelBireducible (⊥ : Setoid ℕ) :=
  Setoid.exists_borelBireducible_bot_fin_or_nat hE

/-- **Unified Preorder, Bireducibility Equivalence, Cardinality, and Normal Form Theorem**:
packages the preorder and equivalence laws for `Set.BorelReducible`, `setBorelBireducible`,
`Setoid.BorelReducible`, and `Setoid.BorelBireducible`, quotient cardinality monotonicity and
equality, and countable-quotient normal forms. -/
theorem borelReducible_preorder_bireducibleEquiv
    {X : Type u} {Y : Type v} [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y]
    (E : Setoid X) (F : Setoid Y) (A : Set X) (B : Set Y) :
    (E.BorelReducible E ∧ (E.BorelReducible F → F.BorelReducible E → E.BorelBireducible F)) ∧
    (Set.BorelReducible A A ∧ (Set.BorelReducible A B → Set.BorelReducible B A →
      setBorelBireducible A B)) ∧
    (E.BorelReducible F → Cardinal.lift.{v} #(Quotient E) ≤ Cardinal.lift.{u} #(Quotient F)) ∧
    (E.BorelBireducible F →
      Cardinal.lift.{v} #(Quotient E) = Cardinal.lift.{u} #(Quotient F)) ∧
    (E.BorelBireducible F → (E.IsBorel ↔ F.IsBorel) ∧ (E.IsSmooth ↔ F.IsSmooth)) ∧
    (Countable (Quotient E) → (∀ x : X, MeasurableSet {y : X | E x y}) →
      (∃ n : ℕ, E.BorelBireducible (⊥ : Setoid (Fin n))) ∨
        E.BorelBireducible (⊥ : Setoid ℕ)) := by
  refine ⟨⟨Setoid.BorelReducible.refl E, fun h₁ h₂ ↦ Setoid.borelBireducible_iff.mpr ⟨h₁, h₂⟩⟩,
    ⟨Set.BorelReducible.refl A, fun h₁ h₂ ↦ ⟨h₁, h₂⟩⟩,
    fun h ↦ h.lift_mk_quotient_le,
    fun h ↦ h.lift_mk_quotient_eq,
    fun h ↦ ⟨h.isBorel_iff,
      ⟨fun hE ↦ (Setoid.borelBireducible_iff.mp h).2.isSmooth hE,
       fun hF ↦ (Setoid.borelBireducible_iff.mp h).1.isSmooth hF⟩⟩,
    fun _ hE ↦ Setoid.exists_borelBireducible_bot_fin_or_nat hE⟩

end PreorderAndEquivalence

/-! ### 3. Smoothness Characterizations and Downward Closure -/

section SmoothnessAndDownwardClosure

variable {X Y Z : Type*}

/-- Any equivalence relation `E` admitting a Borel measurable classifier `f : X → Z` into a
countably separated measurable space `Z` (`E x y ↔ f x = f y`) is smooth. -/
theorem isSmooth_of_borelClassifier [MeasurableSpace X] [MeasurableSpace Z]
    [MeasurableSpace.CountablySeparated Z] {E : Setoid X} {f : X → Z}
    (hf_meas : Measurable f) (hf_rel : ∀ x y : X, E x y ↔ f x = f y) :
    E.IsSmooth := by
  obtain ⟨ι, hι_meas, hι_inj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated Z
  refine Setoid.isSmooth_iff.mpr ⟨ι ∘ f, hι_meas.comp hf_meas, fun x y ↦ ?_⟩
  exact (hf_rel x y).trans hι_inj.eq_iff.symm

/-- **Borel Selector to Smoothness**: on any countably separated measurable space `X` (in
particular, any `StandardBorelSpace X`), every equivalence relation `E : Setoid X` admitting a
Borel selector `σ : X → X` (`Measurable σ`, `∀ x, E x (σ x)`, and `∀ x y, E x y → σ x = σ y`) is
smooth. -/
theorem isSmooth_of_borelSelector [MeasurableSpace X] [MeasurableSpace.CountablySeparated X]
    {E : Setoid X} {σ : X → X}
    (hσ_meas : Measurable σ) (hσ_rel : ∀ x : X, E x (σ x))
    (hσ_inv : ∀ x y : X, E x y → σ x = σ y) :
    E.IsSmooth := by
  refine isSmooth_of_borelClassifier hσ_meas fun x y ↦ ⟨hσ_inv x y, fun hxy ↦ ?_⟩
  exact E.trans (hσ_rel x) (hxy ▸ E.symm (hσ_rel y))

/-- **Smoothness iff Borel Selector for Countable Borel Relations**: on a `StandardBorelSpace X`,
a countable Borel equivalence relation `E` is smooth if and only if it admits a Borel selector
`σ : X → X`. -/
theorem isSmooth_iff_borelSelector_of_countableBorel [MeasurableSpace X] [StandardBorelSpace X]
    {E : Setoid X} (hE : E.IsCountableBorel) :
    E.IsSmooth ↔
      ∃ σ : X → X, Measurable σ ∧ (∀ x : X, E x (σ x)) ∧ ∀ x y : X, E x y → σ x = σ y :=
  ⟨fun hsm ↦ hsm.exists_borel_selector hE,
    fun ⟨_, hσ_meas, hσ_rel, hσ_inv⟩ ↦ isSmooth_of_borelSelector hσ_meas hσ_rel hσ_inv⟩

/-- **Smoothness iff Borel Transversal for Countable Borel Relations**: on a `StandardBorelSpace X`,
a countable Borel equivalence relation `E` is smooth if and only if it admits a Borel transversal
`T : Set X`. -/
theorem isSmooth_iff_borelTransversal_of_countableBorel [MeasurableSpace X] [StandardBorelSpace X]
    {E : Setoid X} (hE : E.IsCountableBorel) :
    E.IsSmooth ↔ ∃ T : Set X, MeasurableSet T ∧ E.IsTransversal T :=
  hE.isSmooth_iff_exists_borel_isTransversal

/-- **Closed Graph to Smoothness**: on any Polish Borel space `X`, every equivalence relation
`E : Setoid X` with closed graph `{p : X × X | E p.1 p.2}` is smooth. -/
theorem isSmooth_of_isClosedGraph [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {E : Setoid X}
    (hE : IsClosed {p : X × X | E p.1 p.2}) :
    E.IsSmooth :=
  Setoid.isSmooth_of_isClosed E hE

/-- Every equivalence relation with countable quotient and measurable equivalence classes is
smooth. -/
theorem isSmooth_of_countableQuotient [MeasurableSpace X] {E : Setoid X}
    [Countable (Quotient E)] (hE : ∀ x : X, MeasurableSet {y : X | E x y}) :
    E.IsSmooth :=
  Setoid.isSmooth_of_countable_quotient hE

/-- Finite Borelness pulls back along injective Borel reductions (`Setoid.BorelEmbeddable`). -/
theorem borelEmbeddable_isFiniteBorel [MeasurableSpace X] [MeasurableSpace Y]
    {E : Setoid X} {F : Setoid Y} (h : E.BorelEmbeddable F) (hF : F.IsFiniteBorel) :
    E.IsFiniteBorel := by
  obtain ⟨f, _, hf_inj, hred⟩ := Setoid.borelEmbeddable_iff.mp h
  refine Setoid.isFiniteBorel_iff.mpr ⟨h.borelReducible.isBorel hF.isBorel, fun x ↦ ?_⟩
  have hsub : {y : X | E x y} ⊆ f ⁻¹' {z : Y | F (f x) z} := fun y hy ↦ (hred x y).mp hy
  exact ((hF.finite_equivClass (f x)).preimage hf_inj.injOn).subset hsub

/-- Countable Borelness pulls back along injective Borel reductions (`Setoid.BorelEmbeddable`). -/
theorem borelEmbeddable_isCountableBorel [MeasurableSpace X] [MeasurableSpace Y]
    {E : Setoid X} {F : Setoid Y} (h : E.BorelEmbeddable F) (hF : F.IsCountableBorel) :
    E.IsCountableBorel :=
  h.isCountableBorel hF

/-- Countable Borelness pulls back along weak Borel reductions (`Setoid.WeakBorelReducible`)
whenever the source relation `E` is Borel. -/
theorem weakBorelReducible_isCountableBorel [MeasurableSpace X] [MeasurableSpace Y]
    {E : Setoid X} {F : Setoid Y} (hE : E.IsBorel)
    (h : E.WeakBorelReducible F) (hF : F.IsCountableBorel) :
    E.IsCountableBorel := by
  obtain ⟨f, _, hf_cnt, hf_hom⟩ := Setoid.weakBorelReducible_iff.mp h
  refine (Setoid.isCountableBorel_iff E).mpr ⟨hE, fun x ↦ ?_⟩
  have hsub : {y : X | E x y} ⊆ ⋃ z ∈ {w : Y | F (f x) w}, f ⁻¹' {z} := fun y hy ↦
    mem_biUnion (hf_hom hy) rfl
  exact Set.Countable.mono hsub ((hF.countable_equivClass (f x)).biUnion fun z _ ↦ hf_cnt z)

/-- **Unified Downward Closure for Countable Borel, Hyperfinite, Smooth, and Borel Relations**:
packages downward closure along `BorelReducible`, `BorelEmbeddable`, and `WeakBorelReducible`. -/
theorem borelReducible_isCountableBorel [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y]
    {E : Setoid X} {F : Setoid Y} :
    (E.BorelReducible F → F.IsBorel → E.IsBorel) ∧
    (E.BorelReducible F → F.IsSmooth → E.IsSmooth) ∧
    (E.BorelReducible F → F.IsCountableBorel → (∀ x : X, {y : X | E x y}.Countable) →
      E.IsCountableBorel) ∧
    (E.BorelEmbeddable F → F.IsCountableBorel → E.IsCountableBorel) ∧
    (E.IsCountableBorel → F.IsCountableBorel → E.WeakBorelReducible F → F.IsSmooth → E.IsSmooth) ∧
    (E.IsCountableBorel → E.WeakBorelReducible F → F.IsHyperfiniteBorel →
      E.IsHyperfiniteBorel) ∧
    (E.IsCountableBorel → E.IsSmooth → E.IsHyperfiniteBorel) :=
  ⟨fun h hF ↦ h.isBorel hF,
    fun h hF ↦ h.isSmooth hF,
    fun h hF hcnt ↦ (Setoid.isCountableBorel_iff E).mpr ⟨h.isBorel hF.isBorel, hcnt⟩,
    fun h hF ↦ h.isCountableBorel hF,
    fun hE hF hred hFsm ↦ hred.isSmooth hE hF hFsm,
    fun hE hred hF ↦ hred.isHyperfiniteBorel hE hF,
    fun hE hsm ↦ hE.isHyperfiniteBorel_of_isSmooth hsm⟩

end SmoothnessAndDownwardClosure

/-! ### 4. Eventual Equality $E_0$: Baire Category, Product Measure, and Shift-Tail -/

section EventualEqualityAndErgodicity

private def wordOfFn {n : ℕ} (f : Fin n → Bool) : List Bool :=
  List.ofFn f

private lemma length_wordOfFn {n : ℕ} (f : Fin n → Bool) :
    (wordOfFn f).length = n :=
  List.length_ofFn

private lemma mem_wordCylinder_wordOfFn_self (n : ℕ) (x : ℕ → Bool) :
    x ∈ wordCylinder (wordOfFn fun i : Fin n ↦ x i.1) := by
  refine mem_wordCylinder_iff.mpr fun i hi ↦ ?_
  rw [length_wordOfFn] at hi
  simp [wordOfFn]

private lemma pairwise_disjoint_wordCylinder_wordOfFn (n : ℕ) :
    Pairwise (Disjoint on fun f : Fin n → Bool ↦ wordCylinder (wordOfFn f)) := by
  intro f g hfg
  refine disjoint_left.mpr fun x hxf hxg ↦ hfg (funext fun i ↦ ?_)
  have hi : i.1 < n := i.2
  have hf1 : x i.1 = (wordOfFn f)[i.1]'(by rw [length_wordOfFn]; exact hi) :=
    mem_wordCylinder_iff.mp hxf i.1 (by rw [length_wordOfFn]; exact hi)
  have hg1 : x i.1 = (wordOfFn g)[i.1]'(by rw [length_wordOfFn]; exact hi) :=
    mem_wordCylinder_iff.mp hxg i.1 (by rw [length_wordOfFn]; exact hi)
  simp only [wordOfFn, List.getElem_ofFn, Fin.eta] at hf1 hg1
  exact hf1.symm.trans hg1

private lemma iUnion_wordCylinder_wordOfFn (n : ℕ) :
    (⋃ f : Fin n → Bool, wordCylinder (wordOfFn f)) = Set.univ := by
  refine eq_univ_of_forall fun x ↦ mem_iUnion.mpr
    ⟨fun i : Fin n ↦ x i.1, mem_wordCylinder_wordOfFn_self n x⟩

private lemma image_prependWord_wordCylinder (w u : List Bool) :
    PiNat.prependWord w '' wordCylinder u = wordCylinder (w ++ u) := by
  ext y
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hxu, rfl⟩
    refine mem_wordCylinder_iff.mpr fun i hi ↦ ?_
    rw [List.length_append] at hi
    by_cases hiw : i < w.length
    · rw [prependWord_apply_of_lt hiw, List.getElem_append_left hiw]
    · have hle : w.length ≤ i := Nat.le_of_not_lt hiw
      have hsub : i - w.length < u.length := by omega
      rw [prependWord_apply_of_le hle, List.getElem_append_right hle]
      exact mem_wordCylinder_iff.mp hxu (i - w.length) hsub
  · intro hy
    refine ⟨fun k ↦ y (w.length + k), mem_wordCylinder_iff.mpr fun k hk ↦ ?_,
      prependWord_eq_self fun i hi ↦ ?_⟩
    · have hlt : w.length + k < (w ++ u).length := by rw [List.length_append]; omega
      have hyk := mem_wordCylinder_iff.mp hy (w.length + k) hlt
      simpa [List.getElem_append_right (Nat.le_add_right w.length k)] using hyk
    · have hlt : i < (w ++ u).length := by rw [List.length_append]; omega
      have hyi := mem_wordCylinder_iff.mp hy i hlt
      simpa [List.getElem_append_left hi] using hyi

private lemma infinitePi_wordCylinder_append (μ : Measure Bool) [IsProbabilityMeasure μ]
    (w u : List Bool) :
    Measure.infinitePi (fun _ : ℕ ↦ μ) (wordCylinder (w ++ u)) =
      Measure.infinitePi (fun _ : ℕ ↦ μ) (wordCylinder w) *
        Measure.infinitePi (fun _ : ℕ ↦ μ) (wordCylinder u) := by
  rw [infinitePi_wordCylinder, infinitePi_wordCylinder, infinitePi_wordCylinder]
  have hlen : (w ++ u).length = w.length + u.length := List.length_append
  let f : Fin (w.length + u.length) → ℝ≥0∞ := fun i ↦
    if h : i.1 < w.length then μ {w[i.1]'h} else μ {u[i.1 - w.length]'(by omega)}
  have hL : (∏ i : Fin (w ++ u).length, μ {(w ++ u)[i.1]'i.2}) =
      ∏ i : Fin (w.length + u.length), f i := by
    let e : Fin (w ++ u).length ≃ Fin (w.length + u.length) :=
      ⟨Fin.cast hlen, Fin.cast hlen.symm, fun _ ↦ Fin.ext rfl, fun _ ↦ Fin.ext rfl⟩
    refine Fintype.prod_equiv e _ f fun i ↦ ?_
    change μ {(w ++ u)[i.1]'i.2} = f (Fin.cast hlen i)
    by_cases hi : i.1 < w.length
    · rw [List.getElem_append_left hi]
      simp [f, hi]
    · have hle : w.length ≤ i.1 := Nat.le_of_not_lt hi
      rw [List.getElem_append_right hle]
      simp [f, hi]
  rw [hL, Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [f, i.2]
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hj : ¬ (w.length + j.1 < w.length) := by omega
    simp [f, hj]

private lemma infinitePi_image_prependWord (μ : Measure Bool) [IsProbabilityMeasure μ]
    (w : List Bool) (B : Set (ℕ → Bool)) :
    Measure.infinitePi (fun _ : ℕ ↦ μ) (PiNat.prependWord w '' B) =
      Measure.infinitePi (fun _ : ℕ ↦ μ) (wordCylinder w) *
        Measure.infinitePi (fun _ : ℕ ↦ μ) B := by
  let ν : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ ↦ μ
  let ν₁ : Measure (ℕ → Bool) := ν.comap (PiNat.prependWord w)
  let ν₂ : Measure (ℕ → Bool) := (ν (wordCylinder w)) • ν
  have hEmb : MeasurableEmbedding (PiNat.prependWord w) :=
    (PiNat.isOpenEmbedding_prependWord w).measurableEmbedding
  have hFin₁ : IsFiniteMeasure ν₁ := by
    refine ⟨?_⟩
    change ν.comap (PiNat.prependWord w) Set.univ < ⊤
    rw [hEmb.comap_apply]
    exact lt_of_le_of_lt (measure_mono (subset_univ _)) (measure_lt_top ν Set.univ)
  have hFin₂ : IsFiniteMeasure ν₂ := by
    refine ⟨?_⟩
    change (ν (wordCylinder w) • ν) Set.univ < ⊤
    rw [smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact measure_lt_top ν (wordCylinder w)
  have hEq : ν₁ = ν₂ := by
    refine measure_ext_of_wordCylinder fun u ↦ ?_
    change ν.comap (PiNat.prependWord w) (wordCylinder u) =
      (ν (wordCylinder w)) • ν (wordCylinder u)
    rw [hEmb.comap_apply, image_prependWord_wordCylinder, infinitePi_wordCylinder_append,
      smul_eq_mul]
  have hB' := congrArg (fun m : Measure (ℕ → Bool) ↦ m B) hEq
  change ν.comap (PiNat.prependWord w) B = (ν (wordCylinder w)) • ν B at hB'
  rwa [hEmb.comap_apply, smul_eq_mul] at hB'

private lemma eZero_prependWord_replicate (w : List Bool) (x : ℕ → Bool) :
    TauCeti.eZero (PiNat.prependWord w x) (PiNat.prependWord (List.replicate w.length false) x)
      := by
  refine TauCeti.eZero_iff.mpr (eventually_atTop.mpr ⟨w.length, fun k hk ↦ ?_⟩)
  have hlen : (List.replicate w.length false).length = w.length := List.length_replicate
  have hk' : (List.replicate w.length false).length ≤ k := by simpa [hlen] using hk
  rw [prependWord_apply_of_le hk, prependWord_apply_of_le hk', hlen]

/-- Bit-flipping `PiNat.flipAt n` is measure-preserving for every i.i.d. product probability
measure `Measure.infinitePi (fun _ ↦ μ)` on `ℕ → Bool` whose marginal satisfies
`μ {false} = μ {true}`. -/
theorem measurePreserving_flipAt_infinitePi (n : ℕ) (μ : Measure Bool) [IsProbabilityMeasure μ]
    (hμ : μ {false} = μ {true}) :
    MeasurePreserving (PiNat.flipAt n) (Measure.infinitePi fun _ : ℕ ↦ μ)
      (Measure.infinitePi fun _ : ℕ ↦ μ) := by
  refine ⟨(PiNat.flipAt n).continuous.measurable, ?_⟩
  refine measure_ext_of_wordCylinder fun w ↦ ?_
  rw [Measure.map_apply (PiNat.flipAt n).continuous.measurable (measurableSet_wordCylinder w),
    PiNat.preimage_flipAt_wordCylinder, infinitePi_wordCylinder, infinitePi_wordCylinder]
  have hlen : (w.modify n Bool.not).length = w.length := by simp
  let e : Fin (w.modify n Bool.not).length ≃ Fin w.length :=
    ⟨Fin.cast hlen, Fin.cast hlen.symm, fun _ ↦ Fin.ext rfl, fun _ ↦ Fin.ext rfl⟩
  refine Fintype.prod_equiv e _ _ fun i ↦ ?_
  change μ {(w.modify n Bool.not)[i.1]'i.2} = μ {w[i.1]'(hlen ▸ i.2)}
  rw [List.getElem_modify]
  split_ifs
  · cases w[i.1]'(hlen ▸ i.2) <;> simp [hμ]
  · rfl

/-- **Kolmogorov Zero–One Law for $E_0$-Invariant Borel Sets**: for any probability measure `μ`
on `Bool`, every measurable `TauCeti.eZero`-invariant subset `A` of Cantor space `ℕ → Bool` has
`Measure.infinitePi (fun _ ↦ μ)` equal to `0` or `1`. -/
theorem infinitePi_zero_one_of_eZero_invariant (μ : Measure Bool) [IsProbabilityMeasure μ]
    {A : Set (ℕ → Bool)} (hA : MeasurableSet A)
    (hinv : ∀ ⦃x y : ℕ → Bool⦄, TauCeti.eZero x y → (x ∈ A ↔ y ∈ A)) :
    Measure.infinitePi (fun _ : ℕ ↦ μ) A = 0 ∨
      Measure.infinitePi (fun _ : ℕ ↦ μ) A = 1 := by
  let ν : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ ↦ μ
  have hindep : ∀ w : List Bool, ν (A ∩ wordCylinder w) = ν (wordCylinder w) * ν A := by
    intro w
    let n := w.length
    let z₀ : List Bool := List.replicate n false
    let T : Set (ℕ → Bool) := PiNat.prependWord z₀ ⁻¹' A
    have hslice : ∀ v : List Bool, v.length = n →
        A ∩ wordCylinder v = PiNat.prependWord v '' T := by
      intro v hv
      ext y
      refine ⟨fun ⟨hyA, hyC⟩ ↦ ?_, ?_⟩
      · obtain ⟨x, rfl⟩ := range_prependWord v ▸ hyC
        refine ⟨x, ?_, rfl⟩
        have he0 := eZero_prependWord_replicate v x
        rw [hv] at he0
        exact (hinv he0).mp hyA
      · rintro ⟨x, hxT, rfl⟩
        have he0 := eZero_prependWord_replicate v x
        rw [hv] at he0
        exact ⟨(hinv he0).mpr hxT, prependWord_mem_wordCylinder v x⟩
    have hmeas_v : ∀ v : List Bool, v.length = n →
        ν (A ∩ wordCylinder v) = ν (wordCylinder v) * ν T := fun v hv ↦ by
      rw [hslice v hv, infinitePi_image_prependWord]
    have hpart : (∑' f : Fin n → Bool, ν (wordCylinder (wordOfFn f))) = 1 := by
      rw [← measure_iUnion (pairwise_disjoint_wordCylinder_wordOfFn n)
        fun f ↦ measurableSet_wordCylinder (wordOfFn f),
        iUnion_wordCylinder_wordOfFn, measure_univ]
    have hsum : ν A = ν T := by
      have hdecomp : A = ⋃ f : Fin n → Bool, A ∩ wordCylinder (wordOfFn f) := by
        rw [← inter_iUnion, iUnion_wordCylinder_wordOfFn, inter_univ]
      have hdisj : Pairwise (Disjoint on fun f : Fin n → Bool ↦ A ∩ wordCylinder (wordOfFn f)) :=
        fun f g hfg ↦ (pairwise_disjoint_wordCylinder_wordOfFn n hfg).mono
          inter_subset_right inter_subset_right
      have hmeas_f : ∀ f : Fin n → Bool, MeasurableSet (A ∩ wordCylinder (wordOfFn f)) :=
        fun f ↦ hA.inter (measurableSet_wordCylinder (wordOfFn f))
      calc
        ν A = ν (⋃ f : Fin n → Bool, A ∩ wordCylinder (wordOfFn f)) := by rw [← hdecomp]
        _ = ∑' f : Fin n → Bool, ν (A ∩ wordCylinder (wordOfFn f)) :=
          measure_iUnion hdisj hmeas_f
        _ = ∑' f : Fin n → Bool, ν (wordCylinder (wordOfFn f)) * ν T :=
          tsum_congr fun f ↦ hmeas_v (wordOfFn f) (length_wordOfFn f)
        _ = (∑' f : Fin n → Bool, ν (wordCylinder (wordOfFn f))) * ν T := by
          rw [ENNReal.tsum_mul_right]
        _ = ν T := by rw [hpart, one_mul]
    rw [hmeas_v w rfl, hsum]
  have hrest : ν.restrict A = (ν A) • ν := by
    refine measure_ext_of_wordCylinder fun w ↦ ?_
    rw [Measure.restrict_apply (measurableSet_wordCylinder w), inter_comm, hindep w,
      smul_apply, smul_eq_mul, mul_comm]
  have hself : ν A = ν A * ν A := by
    have hA_eq := congrArg (fun m : Measure (ℕ → Bool) ↦ m A) hrest
    rwa [Measure.restrict_apply hA, inter_self, smul_apply, smul_eq_mul] at hA_eq
  by_cases h0 : ν A = 0
  · exact Or.inl h0
  · refine Or.inr ?_
    have htop : ν A ≠ ⊤ := measure_ne_top ν A
    have h1 : ν A * 1 = ν A * ν A := by simpa only [mul_one] using hself
    exact ((ENNReal.mul_right_inj h0 htop).mp h1).symm

/-- **Product-Measure Proof of Non-Smoothness of $E_0$**: via fair coin-tossing product
measure `(2⁻¹ • Measure.count).infinitePi`, its $E_0$-invariant Kolmogorov $0$–$1$ law, and
atomlessness, `TauCeti.eZero` is not smooth, and no equivalence relation receiving a Borel
reduction from `TauCeti.eZero` is smooth. -/
theorem eventualEquality_notSmooth_productMeasure :
    ¬ TauCeti.eZero.IsSmooth ∧
      ∀ {Z : Type*} [MeasurableSpace Z] (F : Setoid Z),
        TauCeti.eZero.BorelReducible F → ¬ F.IsSmooth := by
  have hnot : ¬ TauCeti.eZero.IsSmooth := by
    intro hsm
    let μ₀ : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.count
    have hμ₀_prob : IsProbabilityMeasure μ₀ := by
      refine ⟨?_⟩
      change ((2⁻¹ : ℝ≥0∞) • (Measure.count : Measure Bool)) Set.univ = 1
      rw [smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
        Fintype.card_bool, Nat.cast_ofNat]
      exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
    let ν : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ ↦ μ₀
    have hν_cyl : ∀ w : List Bool, ν (wordCylinder w) = (2⁻¹ : ℝ≥0∞) ^ w.length := fun w ↦ by
      rw [infinitePi_wordCylinder]
      have h1 : ∀ i : Fin w.length, μ₀ {w[i.1]'i.2} = 2⁻¹ := fun i ↦ by
        simp [μ₀]
      simp_rw [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hν_null : NullSingletonClass ν := by
      refine ⟨fun x ↦ ?_⟩
      have hle : ∀ n : ℕ, ν ({x} : Set (ℕ → Bool)) ≤ (2⁻¹ : ℝ≥0∞) ^ n := fun n ↦ by
        have hsub : ({x} : Set (ℕ → Bool)) ⊆ wordCylinder (wordOfFn fun i : Fin n ↦ x i.1) :=
          singleton_subset_iff.mpr (mem_wordCylinder_wordOfFn_self n x)
        calc
          ν ({x} : Set (ℕ → Bool))
            ≤ ν (wordCylinder (wordOfFn fun i : Fin n ↦ x i.1)) := measure_mono hsub
          _ = (2⁻¹ : ℝ≥0∞) ^ n := by rw [hν_cyl, length_wordOfFn]
      have htend : Tendsto (fun n : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ n) atTop (𝓝 0) :=
        ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend hle) bot_le
    obtain ⟨f, hf_meas, hred⟩ := Setoid.isSmooth_iff.mp hsm
    let A : ℕ → Set (ℕ → Bool) := fun k ↦ {x : ℕ → Bool | f x k = true}
    have hA_meas : ∀ k : ℕ, MeasurableSet (A k) := fun k ↦
      (measurable_pi_apply k).comp hf_meas (measurableSet_singleton true)
    have hA_01 : ∀ k : ℕ, ν (A k) = 0 ∨ ν (A k) = 1 :=
      fun k ↦ infinitePi_zero_one_of_eZero_invariant μ₀ (hA_meas k) fun x y hxy ↦ by
        have hfx := (hred x y).mp hxy
        simp [A, hfx]
    let c : ℕ → Bool := fun k ↦ decide (ν (A k) = 1)
    have hcoord_null : ∀ k : ℕ, ν {x : ℕ → Bool | f x k ≠ c k} = 0 := by
      intro k
      rcases hA_01 k with hk0 | hk1
      · have hck : c k = false := decide_eq_false (by rw [hk0]; exact zero_ne_one)
        have hset : {x : ℕ → Bool | f x k ≠ c k} = A k := by
          ext x; simp [A, hck]
        rwa [hset]
      · have hck : c k = true := decide_eq_true hk1
        have hset : {x : ℕ → Bool | f x k ≠ c k} = (A k)ᶜ := by
          ext x; simp [A, hck]
        rw [hset, measure_compl (hA_meas k) (measure_ne_top ν _), measure_univ, hk1, tsub_self]
    have hne_null : ν {x : ℕ → Bool | f x ≠ c} = 0 := by
      have heq : {x : ℕ → Bool | f x ≠ c} = ⋃ k : ℕ, {x : ℕ → Bool | f x k ≠ c k} := by
        ext x; simp [funext_iff]
      rw [heq]
      exact measure_iUnion_null hcoord_null
    have heq_null : ν {x : ℕ → Bool | f x = c} = 0 := by
      rcases {x : ℕ → Bool | f x = c}.eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
      · rw [hemp, measure_empty]
      · have hcls : {x : ℕ → Bool | f x = c} = {x : ℕ → Bool | TauCeti.eZero x₀ x} := by
          ext x
          have hx₀' : f x₀ = c := hx₀
          simp only [mem_ofPred_eq, hred x₀ x, hx₀']
          exact eq_comm
        rw [hcls]
        exact (TauCeti.countable_setOf_eZero x₀).measure_zero ν
    have huniv : (Set.univ : Set (ℕ → Bool)) =
        {x : ℕ → Bool | f x = c} ∪ {x : ℕ → Bool | f x ≠ c} := by
      ext x; simp [em]
    have h1 : (1 : ℝ≥0∞) ≤ 0 := by
      calc
        (1 : ℝ≥0∞) = ν Set.univ := measure_univ.symm
        _ = ν ({x : ℕ → Bool | f x = c} ∪ {x : ℕ → Bool | f x ≠ c}) := by rw [← huniv]
        _ ≤ ν {x : ℕ → Bool | f x = c} + ν {x : ℕ → Bool | f x ≠ c} := measure_union_le _ _
        _ = 0 := by rw [heq_null, hne_null, add_zero]
    exact absurd h1 (by norm_num)
  exact ⟨hnot, fun F hred hF ↦ hnot (hred.isSmooth hF)⟩

/-- **Baire-Category Non-Smoothness and Generic Ergodicity of $E_0$ and $E_0(X)$**: unifies the
identification of `TauCeti.eZero` with `Filter.germSetoid Filter.atTop Bool` and
`Descriptive.eventualEqSetoid Bool`, Baire-category dichotomy for invariant Baire-measurable sets,
aperiodicity, hyperfiniteness, Cantor/perfect antichains, continuum quotient cardinality, and
non-smoothness of `Descriptive.eventualEqSetoid X` for every nontrivial measurable space `X`. -/
theorem eventualEquality_notSmooth_baireCategory :
    TauCeti.eZero = Filter.germSetoid Filter.atTop Bool ∧
    TauCeti.eZero = Descriptive.eventualEqSetoid Bool ∧
    (TauCeti.eZero.IsBorel ∧ TauCeti.eZero.IsCountableBorel ∧
      TauCeti.eZero.IsHyperfiniteBorel ∧ TauCeti.eZero.IsAperiodic) ∧
    (∀ B : Set (ℕ → Bool), BaireMeasurableSet B →
      Quotient.mk TauCeti.eZero ⁻¹' (Quotient.mk TauCeti.eZero '' B) = B →
      IsMeagre B ∨ B ∈ residual (ℕ → Bool)) ∧
    ¬ TauCeti.eZero.IsSmooth ∧
    ¬ MeasurableSpace.CountablySeparated (Quotient TauCeti.eZero) ∧
    TauCeti.eZero.HasCantorAntichainOn Set.univ ∧
    TauCeti.eZero.HasPerfectAntichainOn Set.univ ∧
    #(Quotient TauCeti.eZero) = 𝔠 ∧
    (⊥ : Setoid (ℕ → Bool)).BorelStrictlyReducible TauCeti.eZero ∧
    ∀ (X : Type*) [MeasurableSpace X] [Nontrivial X],
      TauCeti.eZero.BorelEmbeddable (Descriptive.eventualEqSetoid X) ∧
      ¬ (Descriptive.eventualEqSetoid X).IsSmooth := by
  refine ⟨Setoid.ext fun _ _ ↦ TauCeti.eZero_iff,
    Descriptive.eventualEqSetoid_bool_eq_eZero.symm,
    ⟨Setoid.isBorel_eZero, TauCeti.instIsCountableBorelEZero,
      Setoid.isHyperfiniteBorel_eZero, Setoid.isAperiodic_eZero⟩,
    fun _ hB hinv ↦ TauCeti.isMeagre_or_mem_residual_of_eZero_invariant hB hinv,
    TauCeti.not_isSmooth_eZero,
    TauCeti.not_countablySeparated_quotient_eZero,
    TauCeti.hasCantorAntichainOn_eZero,
    TauCeti.hasCantorAntichainOn_eZero.hasPerfectAntichainOn,
    TauCeti.mk_quotient_eZero,
    Setoid.borelStrictlyReducible_bot_eZero,
    fun X _ _ ↦ ⟨Descriptive.borelEmbeddable_eZero_eventualEqSetoid X,
      Descriptive.not_isSmooth_eventualEqSetoid X⟩⟩

/-- **Shift-Tail Equivalence Bireducibility with $E_0$**: `Descriptive.cantorShiftTailSetoid` is
Borel bireducible with `TauCeti.eZero`, countable Borel, hyperfinite Borel, and non-smooth. -/
theorem cantorShiftTail_bireducible_eZero :
    Descriptive.cantorShiftTailSetoid.BorelBireducible TauCeti.eZero ∧
    Descriptive.cantorShiftTailSetoid.IsCountableBorel ∧
    Descriptive.cantorShiftTailSetoid.IsHyperfiniteBorel ∧
    ¬ Descriptive.cantorShiftTailSetoid.IsSmooth :=
  ⟨Descriptive.cantorShiftTailSetoid_borelBireducible_eZero,
    Descriptive.isCountableBorel_cantorShiftTailSetoid,
    Descriptive.isHyperfiniteBorel_cantorShiftTailSetoid,
    Descriptive.not_isSmooth_cantorShiftTailSetoid⟩

private lemma cardUpTo_eq_of_eq_above {x y : ℕ → Bool} {N : ℕ}
    (hcard : ((Finset.Iic N).filter fun i ↦ x i = true).card =
      ((Finset.Iic N).filter fun i ↦ y i = true).card)
    (htail : ∀ i > N, x i = y i) (n : ℕ) (hn : N ≤ n) :
    ((Finset.Iic n).filter fun i ↦ x i = true).card =
      ((Finset.Iic n).filter fun i ↦ y i = true).card := by
  induction n with
  | zero =>
    obtain rfl : N = 0 := by omega
    exact hcard
  | succ m ih =>
    rcases eq_or_lt_of_le hn with rfl | hlt
    · exact hcard
    · have hm : N ≤ m := Nat.lt_succ_iff.mp hlt
      have hsplit : ∀ z : ℕ → Bool,
          ((Finset.Iic (m + 1)).filter fun i ↦ z i = true) =
            if z (m + 1) = true then
              insert (m + 1) ((Finset.Iic m).filter fun i ↦ z i = true)
            else
              (Finset.Iic m).filter fun i ↦ z i = true := by
        intro z
        split_ifs with hz
        · ext i
          simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_insert]
          refine ⟨fun ⟨hi, hzi⟩ ↦ ?_, fun h ↦ ?_⟩
          · rcases eq_or_lt_of_le hi with rfl | hlt
            · exact Or.inl rfl
            · exact Or.inr ⟨Nat.lt_succ_iff.mp hlt, hzi⟩
          · rcases h with rfl | ⟨hi, hzi⟩
            · exact ⟨le_rfl, hz⟩
            · exact ⟨Nat.le_succ_of_le hi, hzi⟩
        · ext i
          simp only [Finset.mem_filter, Finset.mem_Iic]
          refine ⟨fun ⟨hi, hzi⟩ ↦ ⟨?_, hzi⟩, fun ⟨hi, hzi⟩ ↦ ⟨Nat.le_succ_of_le hi, hzi⟩⟩
          have hne : i ≠ m + 1 := fun h ↦ hz (h ▸ hzi)
          exact Nat.le_of_lt_succ (lt_of_le_of_ne hi hne)
      have hnotmem : ∀ z : ℕ → Bool,
          (m + 1) ∉ (Finset.Iic m).filter fun i ↦ z i = true := by
        intro z hmem
        have := Finset.mem_Iic.mp (Finset.mem_filter.mp hmem).1
        omega
      rw [hsplit x, hsplit y, htail (m + 1) (by omega)]
      split_ifs
      · rw [Finset.card_insert_of_notMem (hnotmem x),
          Finset.card_insert_of_notMem (hnotmem y), ih hm]
      · exact ih hm

/-- `Descriptive.cardEventualEqSetoid` ($\mathbf{E}_0'$) is a strictly finer subrelation of
`TauCeti.eZero` (`cardEventualEqSetoid < TauCeti.eZero`), yet Borel bireducible with `TauCeti.eZero`
and non-smooth. -/
theorem cardEventualEq_strictlyFiner_and_bireducible_eZero :
    Descriptive.cardEventualEqSetoid < TauCeti.eZero ∧
    Descriptive.cardEventualEqSetoid.BorelBireducible TauCeti.eZero ∧
    ¬ Descriptive.cardEventualEqSetoid.IsSmooth := by
  have hle : Descriptive.cardEventualEqSetoid ≤ TauCeti.eZero :=
    Descriptive.cardEventualEqSetoid_le_eZero
  have hlt : Descriptive.cardEventualEqSetoid < TauCeti.eZero := by
    refine lt_of_le_not_ge hle fun hge ↦ ?_
    have he0 : TauCeti.eZero (Descriptive.cantorOfSet ∅) (Descriptive.cantorOfSet {0}) :=
      TauCeti.eZero_iff.mpr ((eventually_gt_atTop 0).mono fun i hi ↦ by
        have hi0 : i ∉ ({0} : Set ℕ) := by simp; omega
        rw [(Descriptive.cantorOfSet_eq_false_iff ∅ i).mpr (notMem_empty i),
          (Descriptive.cantorOfSet_eq_false_iff {0} i).mpr hi0])
    rcases Descriptive.cardEventualEqSetoid_rel.mp (hge he0) with ⟨n, hcard, _⟩
    have hempty : ((Finset.Iic n).filter fun i ↦ Descriptive.cantorOfSet ∅ i = true) = ∅ := by
      ext i; simp
    have hsingle : ((Finset.Iic n).filter fun i ↦ Descriptive.cantorOfSet {0} i = true) = {0} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Iic, Descriptive.cantorOfSet_eq_true_iff,
        mem_singleton_iff, Finset.mem_singleton]
      omega
    rw [hempty, hsingle] at hcard
    exact absurd hcard (by simp)
  have hred_to : Descriptive.cardEventualEqSetoid.BorelReducible TauCeti.eZero := by
    let φ : (ℕ → Bool) → ℕ → ℕ × Bool := fun x n ↦
      (((Finset.Iic n).filter fun i ↦ x i = true).card, x n)
    have hφ_cont : Continuous φ := by
      refine continuous_pi fun n ↦ Continuous.prodMk ?_ (continuous_apply n)
      refine continuous_discrete_rng.mpr fun k ↦ ?_
      let S : Set (Fin (n + 1) → Bool) :=
        {q | (Finset.univ.filter fun i : Fin (n + 1) ↦ q i = true).card = k}
      have hpre : (fun x : ℕ → Bool ↦
          ((Finset.Iic n).filter fun i ↦ x i = true).card) ⁻¹' {k} =
          (fun x : ℕ → Bool ↦ fun i : Fin (n + 1) ↦ x i.1) ⁻¹' S := by
        ext x
        have hbij : ((Finset.Iic n).filter fun i ↦ x i = true).card =
            (Finset.univ.filter fun i : Fin (n + 1) ↦ x i.1 = true).card :=
          Finset.card_bij
            (fun i hi ↦ ⟨i, Nat.lt_succ_of_le (Finset.mem_Iic.mp (Finset.mem_filter.mp hi).1)⟩)
            (fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]) (fun _ _ _ _ h ↦ Fin.mk.inj h)
            (fun j hj ↦ ⟨j.1, Finset.mem_filter.mpr
              ⟨Finset.mem_Iic.mpr (Nat.le_of_lt_succ j.2), (Finset.mem_filter.mp hj).2⟩, rfl⟩)
        simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq, S, hbij]
      rw [hpre]
      exact (isOpen_discrete S).preimage (continuous_pi fun i ↦ continuous_apply i.1)
    have hred1 : Descriptive.cardEventualEqSetoid.BorelReducible
        (Descriptive.eventualEqSetoid (ℕ × Bool)) := by
      refine Setoid.borelReducible_iff.mpr ⟨φ, hφ_cont.measurable, fun x y ↦ ?_⟩
      rw [Descriptive.cardEventualEqSetoid_rel, Descriptive.eventualEqSetoid_iff_exists]
      refine ⟨fun ⟨N, hcard, htail⟩ ↦ ⟨N + 1, fun n hn ↦ Prod.ext
        (cardUpTo_eq_of_eq_above hcard htail n (by omega)) (htail n (by omega))⟩,
        fun ⟨N, hN⟩ ↦ ⟨N, (Prod.ext_iff.mp (hN N le_rfl)).1, fun i hi ↦
          (Prod.ext_iff.mp (hN i (le_of_lt hi))).2⟩⟩
    exact hred1.trans (Descriptive.eventualEqSetoid_countable_borelReducible_eZero (ℕ × Bool))
  have hbirec : Descriptive.cardEventualEqSetoid.BorelBireducible TauCeti.eZero :=
    Setoid.borelBireducible_iff.mpr
      ⟨hred_to, Descriptive.borelReducible_eZero_cardEventualEqSetoid⟩
  exact ⟨hlt, hbirec, Descriptive.not_isSmooth_cardEventualEqSetoid⟩

/-- Strict Borel reducibility chain from finite equality through countable and Cantor equality to
$E_0$ and $E_0^\omega$: `(⊥ : Setoid Bool) <_B (⊥ : Setoid (Fin 3)) <_B (⊥ : Setoid ℕ) <_B
(⊥ : Setoid (ℕ → Bool)) <_B TauCeti.eZero <_B Descriptive.eZeroNat`. -/
theorem borelStrictlyReducible_hierarchy :
    (⊥ : Setoid Bool).BorelStrictlyReducible (⊥ : Setoid (Fin 3)) ∧
    (⊥ : Setoid (Fin 3)).BorelStrictlyReducible (⊥ : Setoid ℕ) ∧
    (⊥ : Setoid ℕ).BorelStrictlyReducible (⊥ : Setoid (ℕ → Bool)) ∧
    (⊥ : Setoid (ℕ → Bool)).BorelStrictlyReducible TauCeti.eZero ∧
    TauCeti.eZero.BorelStrictlyReducible Descriptive.eZeroNat := by
  have h12 : (⊥ : Setoid Bool).BorelStrictlyReducible (⊥ : Setoid (Fin 3)) := by
    refine Setoid.borelStrictlyReducible_iff.mpr ⟨?_, fun h ↦ ?_⟩
    · refine Setoid.borelReducible_bot_bot_iff.mpr
        ⟨fun b ↦ if b then 1 else 0, measurable_of_countable _, fun a b hab ↦ ?_⟩
      cases a <;> cases b <;> simp_all
    · obtain ⟨f, _, hf_inj⟩ := Setoid.borelReducible_bot_bot_iff.mp h
      have hcard := Fintype.card_le_of_injective f hf_inj
      simp at hcard
  have h2n : (⊥ : Setoid (Fin 3)).BorelStrictlyReducible (⊥ : Setoid ℕ) := by
    refine Setoid.borelStrictlyReducible_iff.mpr ⟨?_, fun h ↦ ?_⟩
    · exact Setoid.borelReducible_bot_bot_iff.mpr
        ⟨Fin.val, measurable_of_countable _, Fin.val_injective⟩
    · obtain ⟨f, _, hf_inj⟩ := Setoid.borelReducible_bot_bot_iff.mp h
      have hfin : Finite ℕ := Finite.of_injective f hf_inj
      exact not_finite ℕ
  have hnc : (⊥ : Setoid ℕ).BorelStrictlyReducible (⊥ : Setoid (ℕ → Bool)) := by
    refine Setoid.borelStrictlyReducible_iff.mpr ⟨?_, fun h ↦ ?_⟩
    · exact Setoid.borelReducible_bot_bot_iff.mpr
        ⟨fun n k ↦ decide (k = n), measurable_of_countable _, fun m n hmn ↦
          of_decide_eq_true (by simpa using congrFun hmn m)⟩
    · obtain ⟨f, _, hf_inj⟩ := Setoid.borelReducible_bot_bot_iff.mp h
      let g := Function.invFun f
      let d : ℕ → Bool := fun n ↦ ! (g n n)
      have hd : g (f d) = d := Function.leftInverse_invFun hf_inj d
      have hself : g (f d) (f d) = d (f d) := congrFun hd (f d)
      exact Bool.not_ne_self (g (f d) (f d)) (by simpa [d] using hself.symm)
  exact ⟨h12, h2n, hnc, Setoid.borelStrictlyReducible_bot_eZero,
    Descriptive.borelStrictlyReducible_eZero_eZeroNat⟩

end EventualEqualityAndErgodicity

/-! ### 5. Analytic Hardness, Completeness, and Ill-Founded Trees Bridge -/

section AnalyticHardnessAndTrees

variable {W X Y : Type*}

/-- Forward transfer of $\boldsymbol{\Sigma}^1_1$-hardness along `Set.BorelReducible`. -/
theorem isAnalyticHard_of_borelReducible [TopologicalSpace Y] [TopologicalSpace X]
    {B : Set Y} {A : Set X} (hB : Descriptive.IsAnalyticHard B) (hred : Set.BorelReducible B A) :
    Descriptive.IsAnalyticHard A :=
  hB.of_borelReducible hred

/-- Every $\boldsymbol{\Sigma}^1_1$-hard set `A : Set X` is non-Borel
(`¬ MeasurableSet[borel X] A`). -/
theorem isAnalyticHard_not_borel [TopologicalSpace X] {A : Set X}
    (hA : Descriptive.IsAnalyticHard A) :
    ¬ @MeasurableSet X (borel X) A :=
  hA.not_borel

/-- For every $\boldsymbol{\Sigma}^1_1$-hard set `A : Set X`, its induced indicator equivalence
relation `indicatorSetoid A` is non-Borel and non-smooth with respect to `borel X`. -/
theorem not_isSmooth_indicatorSetoid_of_isAnalyticHard [TopologicalSpace X] {A : Set X}
    (hA : Descriptive.IsAnalyticHard A) :
    ¬ @Setoid.IsBorel X (borel X) (indicatorSetoid A) ∧
      ¬ @Setoid.IsSmooth X (borel X) (indicatorSetoid A) := by
  have hnb : ¬ @MeasurableSet X (borel X) A := hA.not_borel
  exact ⟨fun hb ↦ hnb ((@isBorel_indicatorSetoid_iff X (borel X) A).mp hb),
    fun hs ↦ hnb (isSmooth_borel_indicatorSetoid_iff.mp hs)⟩

/-- Every analytic subset `B` of a Polish space `Y` is Borel reducible to
`Descriptive.Tree.illFoundedSet ℕ`. -/
theorem setBorelReducible_illFoundedNat_of_analytic [TopologicalSpace Y] [PolishSpace Y]
    {B : Set Y} (hB : MeasureTheory.AnalyticSet B) :
    Set.BorelReducible B (Descriptive.Tree.illFoundedSet ℕ) :=
  Descriptive.Tree.isAnalyticComplete_illFoundedSet_nat.isAnalyticHard.borelReducible_of_polishSpace
    hB

/-- A subset `A : Set X` of a topological space is $\boldsymbol{\Sigma}^1_1$-hard if and only if
`Descriptive.Tree.illFoundedSet ℕ` is Borel reducible to `A`. -/
theorem isAnalyticHard_iff_setBorelReducible_illFoundedNat [TopologicalSpace X] (A : Set X) :
    Descriptive.IsAnalyticHard A ↔ Set.BorelReducible (Descriptive.Tree.illFoundedSet ℕ) A :=
  ⟨fun hA ↦ hA.borelReducible_of_polishSpace Descriptive.Tree.analyticSet_illFoundedSet,
    fun hred ↦
      Descriptive.Tree.isAnalyticComplete_illFoundedSet_nat.isAnalyticHard.of_borelReducible hred⟩

private noncomputable def natListEnum : ℕ → List ℕ :=
  Classical.choose (exists_surjective_nat (List ℕ))

private lemma surjective_natListEnum : Surjective natListEnum :=
  Classical.choose_spec (exists_surjective_nat (List ℕ))

private def strictTree (f : List ℕ → Bool) : Descriptive.tree ℕ where
  val := {s : List ℕ | (∀ t : List ℕ, t <+: s → f t = true) ∧
    ∀ k : ℕ, k < s.length → ∀ t : List ℕ,
      t <+: natListEnum k → f (natListEnum k) = true → f t = true}
  property := fun s a ⟨hpref, hcode⟩ ↦
    ⟨fun t ht ↦ hpref t (ht.trans (List.prefix_append s [a])),
      fun k hk t htu hu ↦
        hcode k (Nat.lt_trans hk (by simp)) t htu hu⟩

private lemma mem_strictTree_iff (f : List ℕ → Bool) (s : List ℕ) :
    s ∈ strictTree f ↔ (∀ t : List ℕ, t <+: s → f t = true) ∧
      ∀ k : ℕ, k < s.length → ∀ t : List ℕ,
        t <+: natListEnum k → f (natListEnum k) = true → f t = true :=
  Iff.rfl

private lemma continuous_strictTree : Continuous strictTree := by
  classical
  rw [Descriptive.Tree.continuous_iff_isClopen_cylinder]
  intro s
  let P₁ : Set (List ℕ → Bool) :=
    ⋂ t ∈ s.inits.toFinset, {f : List ℕ → Bool | f t = true}
  let P₂ : Set (List ℕ → Bool) :=
    ⋂ k ∈ Finset.range s.length,
      ⋂ t ∈ (natListEnum k).inits.toFinset,
        {f : List ℕ → Bool | f (natListEnum k) = true → f t = true}
  have hEq : {f : List ℕ → Bool | s ∈ strictTree f} = P₁ ∩ P₂ := by
    ext f
    simp only [mem_ofPred_eq, mem_strictTree_iff, P₁, P₂, mem_inter_iff, mem_iInter,
      Finset.mem_range, List.mem_toFinset, List.mem_inits]
  have hP₁ : IsClopen P₁ :=
    isClopen_biInter_finset fun t _ ↦
      (isClopen_discrete ({true} : Set Bool)).preimage (continuous_apply t)
  have hP₂ : IsClopen P₂ := by
    refine isClopen_biInter_finset fun k _ ↦ isClopen_biInter_finset fun t _ ↦ ?_
    have hset : {f : List ℕ → Bool | f (natListEnum k) = true → f t = true} =
        {f : List ℕ → Bool | f (natListEnum k) = false} ∪
          {f : List ℕ → Bool | f t = true} := by
      ext f
      cases hval : f (natListEnum k) <;> simp [hval]
    rw [hset]
    exact ((isClopen_discrete ({false} : Set Bool)).preimage
      (continuous_apply (natListEnum k))).union
      ((isClopen_discrete ({true} : Set Bool)).preimage (continuous_apply t))
  rw [hEq]
  exact hP₁.inter hP₂

private lemma preimage_illFoundedSet_strictTree :
    strictTree ⁻¹' Descriptive.Tree.illFoundedSet ℕ = Descriptive.illFoundedTreeSet := by
  ext f
  rw [mem_preimage, Descriptive.Tree.mem_illFoundedSet_iff_nonempty_body,
    Descriptive.mem_illFoundedTreeSet_iff, Descriptive.treeBoolSet_def, mem_ofPred_eq]
  refine ⟨fun ⟨z, hz⟩ ↦ ⟨fun u t htu hu ↦ ?_, z, fun n ↦ ?_⟩,
    fun ⟨htree, z, hz⟩ ↦ ⟨z, fun n ↦ ?_⟩⟩
  · obtain ⟨k, hk⟩ := surjective_natListEnum t
    subst hk
    have hmem := (mem_strictTree_iff f (Descriptive.seqPrefix z (k + 1))).mp (hz (k + 1))
    exact hmem.2 k (by simp [Descriptive.length_seqPrefix]) u htu hu
  · have hmem := (mem_strictTree_iff f (Descriptive.seqPrefix z n)).mp (hz n)
    exact hmem.1 (Descriptive.seqPrefix z n) List.prefix_rfl
  · refine (mem_strictTree_iff f (Descriptive.seqPrefix z n)).mpr
      ⟨fun t htu ↦ ?_, fun k _ t htu hu ↦ htree htu hu⟩
    obtain ⟨r, hr⟩ := htu
    have hlen : t.length ≤ n := by
      have h1 : t.length ≤ (Descriptive.seqPrefix z n).length := by
        rw [← hr, List.length_append]
        exact Nat.le_add_right _ _
      rwa [Descriptive.length_seqPrefix] at h1
    have hteq : t = Descriptive.seqPrefix z t.length := by
      refine List.ext_getElem (by simp [Descriptive.length_seqPrefix]) fun i hi _ ↦ ?_
      have hi_seq : i < (Descriptive.seqPrefix z n).length := by
        rw [Descriptive.length_seqPrefix]
        exact lt_of_lt_of_le hi hlen
      have h1 : t[i] = (Descriptive.seqPrefix z n)[i]'hi_seq := by
        have htr : (t ++ r)[i]'(by rw [hr]; exact hi_seq) = t[i] :=
          List.getElem_append_left hi
        simpa [hr] using htr.symm
      rw [h1, Descriptive.getElem_seqPrefix, Descriptive.getElem_seqPrefix]
    rw [hteq]
    exact hz t.length

/-- `Descriptive.Tree.illFoundedSet ℕ` satisfies `Descriptive.IsSigma11Complete`. -/
theorem isSigma11Complete_illFoundedSet_nat :
    Descriptive.IsSigma11Complete (Descriptive.Tree.illFoundedSet ℕ) :=
  Descriptive.isSigma11Complete_illFoundedTreeSet.of_continuous_preimage
    Descriptive.Tree.analyticSet_illFoundedSet continuous_strictTree
    preimage_illFoundedSet_strictTree.symm

/-- Every `Descriptive.IsSigma11Complete` set is `Descriptive.IsAnalyticComplete`. -/
theorem isAnalyticComplete_of_isSigma11Complete {W : Type*} [TopologicalSpace W] {Z : Set W}
    (hZ : Descriptive.IsSigma11Complete Z) :
    Descriptive.IsAnalyticComplete Z := by
  refine ⟨hZ.analyticSet, fun Y _ _ B hB ↦ ?_⟩
  have hB_if : Set.BorelReducible B (Descriptive.Tree.illFoundedSet ℕ) :=
    setBorelReducible_illFoundedNat_of_analytic hB
  have hif_tree : Set.BorelReducible (Descriptive.Tree.illFoundedSet ℕ)
      Descriptive.illFoundedTreeSet := by
    refine Set.BorelReducible.of_continuous Descriptive.Tree.isClosedEmbedding_toBool.continuous ?_
    ext T
    rw [mem_preimage, Descriptive.mem_illFoundedTreeSet_iff,
      Descriptive.Tree.mem_illFoundedSet_iff_nonempty_body]
    exact ⟨fun ⟨_, z, hz⟩ ↦ ⟨z, fun n ↦ Descriptive.Tree.toBool_eq_true_iff.mp (hz n)⟩,
      fun ⟨z, hz⟩ ↦ ⟨fun u t htu hu ↦ Descriptive.Tree.toBool_eq_true_iff.mpr
        (Descriptive.Tree.mem_of_prefix htu (Descriptive.Tree.toBool_eq_true_iff.mp hu)),
        ⟨z, fun n ↦ Descriptive.Tree.toBool_eq_true_iff.mpr (hz n)⟩⟩⟩
  have hzd : Descriptive.IsZeroDimensionalSpace (List ℕ → Bool) :=
    Descriptive.isZeroDimensionalSpace_pi_discrete (List ℕ) Bool
  obtain ⟨f, hf_cont, hf_pre⟩ :=
    hZ.exists_continuous_preimage hzd Descriptive.analyticSet_illFoundedTreeSet
  have htree_Z : Set.BorelReducible Descriptive.illFoundedTreeSet Z :=
    Set.BorelReducible.of_continuous hf_cont hf_pre.symm
  exact (hB_if.trans hif_tree).trans htree_Z

/-- **Equivalence of $\boldsymbol{\Sigma}^1_1$-Completeness Definitions for Ill-Founded Trees**:
`Descriptive.IsSigma11Complete` and `Descriptive.IsAnalyticComplete` agree on both
`Descriptive.Tree.illFoundedSet ℕ` and `Descriptive.illFoundedTreeSet`, and the two canonical
ill-founded tree sets are Borel bireducible (`setBorelBireducible`). -/
theorem isSigma11Complete_iff_analyticComplete_illFoundedNat :
    (Descriptive.IsSigma11Complete (Descriptive.Tree.illFoundedSet ℕ) ↔
      Descriptive.IsAnalyticComplete (Descriptive.Tree.illFoundedSet ℕ)) ∧
    (Descriptive.IsSigma11Complete Descriptive.illFoundedTreeSet ↔
      Descriptive.IsAnalyticComplete Descriptive.illFoundedTreeSet) ∧
    setBorelBireducible Descriptive.illFoundedTreeSet (Descriptive.Tree.illFoundedSet ℕ) := by
  have hif_tree : Set.BorelReducible (Descriptive.Tree.illFoundedSet ℕ)
      Descriptive.illFoundedTreeSet := by
    refine Set.BorelReducible.of_continuous Descriptive.Tree.isClosedEmbedding_toBool.continuous ?_
    ext T
    rw [mem_preimage, Descriptive.mem_illFoundedTreeSet_iff,
      Descriptive.Tree.mem_illFoundedSet_iff_nonempty_body]
    exact ⟨fun ⟨_, z, hz⟩ ↦ ⟨z, fun n ↦ Descriptive.Tree.toBool_eq_true_iff.mp (hz n)⟩,
      fun ⟨z, hz⟩ ↦ ⟨fun u t htu hu ↦ Descriptive.Tree.toBool_eq_true_iff.mpr
        (Descriptive.Tree.mem_of_prefix htu (Descriptive.Tree.toBool_eq_true_iff.mp hu)),
        ⟨z, fun n ↦ Descriptive.Tree.toBool_eq_true_iff.mpr (hz n)⟩⟩⟩
  have htree_if : Set.BorelReducible Descriptive.illFoundedTreeSet
      (Descriptive.Tree.illFoundedSet ℕ) :=
    Set.BorelReducible.of_continuous continuous_strictTree preimage_illFoundedSet_strictTree
  exact ⟨⟨fun _ ↦ Descriptive.Tree.isAnalyticComplete_illFoundedSet_nat,
      fun _ ↦ isSigma11Complete_illFoundedSet_nat⟩,
    ⟨fun _ ↦
        isAnalyticComplete_of_isSigma11Complete Descriptive.isSigma11Complete_illFoundedTreeSet,
      fun _ ↦ Descriptive.isSigma11Complete_illFoundedTreeSet⟩,
    ⟨htree_if, hif_tree⟩⟩

end AnalyticHardnessAndTrees

/-! ### 6. Concrete Non-Degenerate Positive and Negative Witnesses -/

section Witnesses

-- **Domain-Authentic Non-Degenerate Positive and Negative Witnesses**: verifies joint
-- satisfiability and sharpness across smooth countable (`Descriptive.paritySetoid`), finite Borel
-- (`Descriptive.intSingleEdgeGraph.reachableSetoid`), smooth uncountable (`⊤ : Setoid ℝ`,
-- `⊥ : Setoid ℝ`), non-smooth hyperfinite (`TauCeti.eZero`), non-countable Borel eventual equality
-- (`Descriptive.eventualEqSetoid ℝ`), and $\boldsymbol{\Sigma}^1_1$-complete indicator setoids
-- (`Descriptive.Tree.illFoundedSet ℕ`, `TopologicalSpace.Compacts.uncountable ℝ`).
example :
    (Descriptive.paritySetoid.IsSmooth ∧ Descriptive.paritySetoid.IsCountableBorel ∧
      Descriptive.paritySetoid.IsHyperfiniteBorel ∧ ¬ Descriptive.paritySetoid.IsFiniteBorel) ∧
    (Descriptive.intSingleEdgeGraph.reachableSetoid.IsFiniteBorel ∧
      Descriptive.intSingleEdgeGraph.reachableSetoid.IsSmooth) ∧
    ((⊤ : Setoid ℝ).IsSmooth ∧ ¬ (⊤ : Setoid ℝ).IsCountableBorel) ∧
    ((⊥ : Setoid ℝ).IsSmooth ∧ (⊥ : Setoid ℝ).IsFiniteBorel ∧
      ¬ Countable (Quotient (⊥ : Setoid ℝ))) ∧
    (TauCeti.eZero.IsHyperfiniteBorel ∧ TauCeti.eZero.IsAperiodic ∧ ¬ TauCeti.eZero.IsSmooth) ∧
    ((Descriptive.eventualEqSetoid ℝ).IsAperiodic ∧
      ¬ (Descriptive.eventualEqSetoid ℝ).IsCountableBorel ∧
      ¬ (Descriptive.eventualEqSetoid ℝ).IsSmooth) ∧
    (Descriptive.IsAnalyticComplete (Descriptive.Tree.illFoundedSet ℕ) ∧
      ¬ @Setoid.IsBorel (Descriptive.tree ℕ) (borel _)
        (indicatorSetoid (Descriptive.Tree.illFoundedSet ℕ)) ∧
      ¬ @Setoid.IsSmooth (Descriptive.tree ℕ) (borel _)
        (indicatorSetoid (Descriptive.Tree.illFoundedSet ℕ))) ∧
    (Descriptive.IsAnalyticComplete (TopologicalSpace.Compacts.uncountable ℝ) ∧
      ¬ @Setoid.IsSmooth (TopologicalSpace.Compacts ℝ) (borel _)
        (indicatorSetoid (TopologicalSpace.Compacts.uncountable ℝ))) := by
  have htop_real_sm : (⊤ : Setoid ℝ).IsSmooth :=
    Setoid.isSmooth_iff.mpr ⟨fun _ _ ↦ false, measurable_const, fun _ _ ↦ by simp⟩
  have htop_real_ncnt : ¬ (⊤ : Setoid ℝ).IsCountableBorel := by
    intro h
    have hcnt : ({y : ℝ | (⊤ : Setoid ℝ) 0 y}).Countable := h.countable_equivClass 0
    have huniv : ({y : ℝ | (⊤ : Setoid ℝ) 0 y}) = Set.univ := by ext y; simp
    exact Cardinal.not_countable_real (huniv ▸ hcnt)
  have hbot_real_sm : (⊥ : Setoid ℝ).IsSmooth :=
    Setoid.isSmooth_bot_iff.mpr inferInstance
  have hbot_real_fin : (⊥ : Setoid ℝ).IsFiniteBorel :=
    Setoid.isFiniteBorel_bot
  have hbot_real_qncnt : ¬ Countable (Quotient (⊥ : Setoid ℝ)) := by
    intro h
    have hinj : Injective (fun x : (Set.univ : Set ℝ) ↦ Quotient.mk (⊥ : Setoid ℝ) x.1) :=
      fun x y hxy ↦ Subtype.ext (Quotient.exact hxy)
    exact Cardinal.not_countable_real hinj.countable
  have hif_ns := not_isSmooth_indicatorSetoid_of_isAnalyticHard
    Descriptive.Tree.isAnalyticComplete_illFoundedSet_nat.isAnalyticHard
  have hcomp_ns := not_isSmooth_indicatorSetoid_of_isAnalyticHard
    TopologicalSpace.Compacts.isAnalyticComplete_uncountable_real.isAnalyticHard
  exact ⟨⟨Descriptive.isSmooth_paritySetoid, Descriptive.isCountableBorel_paritySetoid,
      Descriptive.isHyperfiniteBorel_paritySetoid, Descriptive.not_isFiniteBorel_paritySetoid⟩,
    ⟨Descriptive.isFiniteBorel_reachableSetoid_intSingleEdgeGraph,
      Descriptive.isFiniteBorel_reachableSetoid_intSingleEdgeGraph.isSmooth⟩,
    ⟨htop_real_sm, htop_real_ncnt⟩,
    ⟨hbot_real_sm, hbot_real_fin, hbot_real_qncnt⟩,
    ⟨Setoid.isHyperfiniteBorel_eZero, Setoid.isAperiodic_eZero,
      TauCeti.not_isSmooth_eZero⟩,
    ⟨Descriptive.isAperiodic_eventualEqSetoid ℝ,
      Descriptive.not_isCountableBorel_eventualEqSetoid_real,
      Descriptive.not_isSmooth_eventualEqSetoid ℝ⟩,
    ⟨Descriptive.Tree.isAnalyticComplete_illFoundedSet_nat, hif_ns.1, hif_ns.2⟩,
    ⟨TopologicalSpace.Compacts.isAnalyticComplete_uncountable_real, hcomp_ns.2⟩⟩

end Witnesses

end PaperLib.SetTheory.BorelEquivalence
