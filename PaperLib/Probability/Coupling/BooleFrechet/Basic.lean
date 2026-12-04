module

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Measure.Real
public import TauCeti.MeasureTheory.Measure.BooleanPartition

import Mathlib.Tactic.Linarith

/-!
# The Boole–Fréchet Polytope, Canonical Realization, and LP Attainment

This module formalizes the finite Boolean probability reduction (Boole–Fréchet theorem) for finite
families of measurable events $A : \iota \to \mathrm{Set}\,\Omega$ on probability spaces:

1. **Boolean atoms and compounds**: `PaperLib.ProbabilityTheory.booleanAtom`
   ($A^I = \bigcap_i A_i^{I(i)}$) and `PaperLib.ProbabilityTheory.booleanCompound`, with
   measurability via `TauCeti.measurable_pi_decide_mem` and Boolean set algebra.
2. **Atom mass distributions**: `PaperLib.ProbabilityTheory.booleanAtomDist`
   ($I \mapsto \mu_{\mathbb{R}}(A^I)$), additivity on finite compounds, marginal incidence summation
   reusing `MeasureTheory.Measure.apply_eq_sum_mem_partition`, and polytope membership.
3. **Canonical realization**: coordinate events `PaperLib.ProbabilityTheory.booleanCoordEvent` on
   $\iota \to \mathrm{Bool}$, canonical realization of any `IsProbDist y` via `hp.toPMF.toMeasure`,
   and universe-polymorphic realization on `ULift.{u} (ι → Bool)` via `Measure.map ULift.up`.
4. **The Boole–Fréchet polytope and LP attainment**: `PaperLib.ProbabilityTheory.marginalIncidence`,
   `PaperLib.ProbabilityTheory.booleFrechetPolytope`, compactness and convexity
   (`PaperLib.ProbabilityTheory.isCompact_booleFrechetPolytope`,
   `PaperLib.ProbabilityTheory.convex_booleFrechetPolytope`), independent-slice witnesses
   `PaperLib.ProbabilityTheory.prodSliceWeight`, attainment for upper and lower LP values
   (`PaperLib.ProbabilityTheory.booleFrechetLPVal`,
   `PaperLib.ProbabilityTheory.booleFrechetLowerLPVal`), complement duality, and positive
   homogeneity.
5. **Feasible probability set and Fin 2 witnesses**:
   `PaperLib.ProbabilityTheory.feasibleProbSet`, the reduction
   `PaperLib.ProbabilityTheory.feasibleProbSet_eq_image_booleFrechetPolytope`, sharp upper/lower LP
   probability bounds (`PaperLib.ProbabilityTheory.isGreatest_feasibleProbSet_booleFrechetLPVal`,
   `PaperLib.ProbabilityTheory.isLeast_feasibleProbSet_booleFrechetLowerLPVal`), and
   $\mathrm{Fin}\,2$ witnesses (`PaperLib.ProbabilityTheory.exists_nontrivial_booleFrechetPolytope`,
   `PaperLib.ProbabilityTheory.exists_not_mem_booleFrechetPolytope`,
   `PaperLib.ProbabilityTheory.exists_empty_booleFrechetPolytope`).

## Main declarations

- `PaperLib.ProbabilityTheory.booleanAtom`, `PaperLib.ProbabilityTheory.booleanCompound`,
  `PaperLib.ProbabilityTheory.booleanAtomDist`, `PaperLib.ProbabilityTheory.booleanCoordEvent`.
- `PaperLib.ProbabilityTheory.marginalIncidence`, `PaperLib.ProbabilityTheory.booleFrechetPolytope`,
  `PaperLib.ProbabilityTheory.isCompact_booleFrechetPolytope`,
  `PaperLib.ProbabilityTheory.convex_booleFrechetPolytope`,
  `PaperLib.ProbabilityTheory.prodSliceWeight`,
  `PaperLib.ProbabilityTheory.prodSliceWeight_mem_booleFrechetPolytope`,
  `PaperLib.ProbabilityTheory.nonempty_booleFrechetPolytope_iff`,
  `PaperLib.ProbabilityTheory.booleFrechetLPVal`,
  `PaperLib.ProbabilityTheory.booleFrechetLowerLPVal`,
  `PaperLib.ProbabilityTheory.isGreatest_booleFrechetLPVal`,
  `PaperLib.ProbabilityTheory.isLeast_booleFrechetLowerLPVal`,
  `PaperLib.ProbabilityTheory.booleFrechetLPVal_add_booleFrechetLowerLPVal_compl`,
  `PaperLib.ProbabilityTheory.booleFrechetLPVal_smul`,
  `PaperLib.ProbabilityTheory.booleFrechetLowerLPVal_smul`.
- `PaperLib.ProbabilityTheory.feasibleProbSet`,
  `PaperLib.ProbabilityTheory.feasibleProbSet_eq_image_booleFrechetPolytope`,
  `PaperLib.ProbabilityTheory.isGreatest_feasibleProbSet_booleFrechetLPVal`,
  `PaperLib.ProbabilityTheory.isLeast_feasibleProbSet_booleFrechetLowerLPVal`,
  `PaperLib.ProbabilityTheory.booleFrechetLowerLPVal_le_measureReal_le_booleFrechetLPVal`.
- `PaperLib.ProbabilityTheory.exists_nontrivial_booleFrechetPolytope`,
  `PaperLib.ProbabilityTheory.exists_not_mem_booleFrechetPolytope`,
  `PaperLib.ProbabilityTheory.exists_empty_booleFrechetPolytope`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Function Matrix

namespace PaperLib.ProbabilityTheory

/-! ### 1. Boolean atoms and compounds -/

section BooleanAtomsAndCompounds

/-- The Boolean atom $\bigcap_{i \in \iota} A_i^{I(i)}$ attached to an event family
$A : \iota \to \mathrm{Set}\,\Omega$ and truth assignment $I : \iota \to \mathrm{Bool}$. -/
def booleanAtom {Ω ι : Type*} (A : ι → Set Ω) (I : ι → Bool) : Set Ω :=
  ⋂ i, if I i = true then A i else (A i)ᶜ

/-- Unfolding formula for `PaperLib.ProbabilityTheory.booleanAtom`. -/
lemma booleanAtom_def {Ω ι : Type*} (A : ι → Set Ω) (I : ι → Bool) :
    booleanAtom A I = ⋂ i, if I i = true then A i else (A i)ᶜ := by rfl

/-- Characterization of membership in `PaperLib.ProbabilityTheory.booleanAtom A I`. -/
@[grind =]
lemma mem_booleanAtom_iff {Ω ι : Type*} (A : ι → Set Ω) (I : ι → Bool) (ω : Ω) :
    ω ∈ booleanAtom A I ↔ ∀ i, (ω ∈ A i ↔ I i = true) := by
  simp only [booleanAtom, Set.mem_iInter]
  exact forall_congr' fun i ↦ by cases I i <;> simp

/-- Every Boolean atom is the singleton fiber of the Boolean membership map. -/
lemma booleanAtom_eq_preimage_singleton {Ω ι : Type*} (A : ι → Set Ω) (I : ι → Bool) :
    booleanAtom A I =
      (fun ω i ↦ @decide (ω ∈ A i) (Classical.propDecidable _)) ⁻¹' {I} := by
  classical
  ext ω
  simp only [mem_booleanAtom_iff, Set.mem_preimage, Set.mem_singleton_iff, funext_iff]
  exact forall_congr' fun i ↦ by by_cases hω : ω ∈ A i <;> cases I i <;> simp [hω]

/-- Distinct truth assignments yield pairwise disjoint Boolean atoms. -/
lemma pairwise_disjoint_booleanAtom {Ω ι : Type*} (A : ι → Set Ω) :
    Pairwise (Disjoint on booleanAtom A) := by
  intro I J hIJ
  rw [Function.onFun_apply, Set.disjoint_left]
  intro ω hI hJ
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hIJ
  have hIi := (mem_booleanAtom_iff A I ω).mp hI i
  have hJi := (mem_booleanAtom_iff A J ω).mp hJ i
  cases hIb : I i <;> cases hJb : J i <;> simp_all

/-- Any Boolean atom of a countable measurable family is measurable. -/
@[measurability]
lemma measurableSet_booleanAtom {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {A : ι → Set Ω} (hA : ∀ i, MeasurableSet (A i)) (I : ι → Bool) :
    MeasurableSet (booleanAtom A I) :=
  MeasurableSet.iInter fun i ↦ by cases I i <;> simp [hA i]

/-- The Boolean compound event generated by $E \subseteq (\iota \to \mathrm{Bool})$ along
$A : \iota \to \mathrm{Set}\,\Omega$ as the preimage under the Boolean membership vector. -/
noncomputable def booleanCompound {Ω ι : Type*} (A : ι → Set Ω) (E : Set (ι → Bool)) : Set Ω :=
  (fun ω i ↦ @decide (ω ∈ A i) (Classical.propDecidable _)) ⁻¹' E

/-- Unfolding formula for `PaperLib.ProbabilityTheory.booleanCompound`. -/
lemma booleanCompound_def {Ω ι : Type*} (A : ι → Set Ω) (E : Set (ι → Bool)) :
    booleanCompound A E =
      (fun ω i ↦ @decide (ω ∈ A i) (Classical.propDecidable _)) ⁻¹' E := by rfl

/-- Membership in `PaperLib.ProbabilityTheory.booleanCompound A E` via classical Boolean decision.
Membership in `PaperLib.ProbabilityTheory.booleanCompound A E` via classical Boolean decision. -/
lemma mem_booleanCompound_iff_decide {Ω ι : Type*} (A : ι → Set Ω) (E : Set (ι → Bool))
    (ω : Ω) :
    ω ∈ booleanCompound A E ↔
      (fun i ↦ @decide (ω ∈ A i) (Classical.propDecidable _)) ∈ E := by exact Iff.rfl

/-- Membership in `PaperLib.ProbabilityTheory.booleanCompound A E` via truth assignments in `E`. -/
@[grind =]
lemma mem_booleanCompound_iff {Ω ι : Type*} (A : ι → Set Ω) (E : Set (ι → Bool)) (ω : Ω) :
    ω ∈ booleanCompound A E ↔ ∃ I ∈ E, ∀ i, (ω ∈ A i ↔ I i = true) := by
  classical
  refine ⟨fun h ↦ ⟨fun i ↦ decide (ω ∈ A i), h, fun i ↦ by simp⟩, ?_⟩
  rintro ⟨I, hIE, hI⟩
  have heq : (fun i ↦ @decide (ω ∈ A i) (Classical.propDecidable _)) = I := by
    ext i; by_cases hω : ω ∈ A i
    · simp [(hI i).mp hω, @decide_eq_true _ (Classical.propDecidable _) hω]
    · have hIi : I i = false := Bool.eq_false_iff.mpr fun h ↦ hω ((hI i).mpr h)
      simp [hIi, @decide_eq_false _ (Classical.propDecidable _) hω]
  rwa [mem_booleanCompound_iff_decide, heq]

/-- Any Boolean compound of a measurable family along a measurable truth-table set is measurable. -/
@[measurability]
lemma measurableSet_booleanCompound {Ω ι : Type*} [MeasurableSpace Ω]
    {A : ι → Set Ω} (hA : ∀ i, MeasurableSet (A i)) {E : Set (ι → Bool)}
    (hE : MeasurableSet E) : MeasurableSet (booleanCompound A E) :=
  (TauCeti.measurable_pi_decide_mem hA) hE

/-- The Boolean compound of the empty set is empty. -/
@[simp, grind =]
lemma booleanCompound_empty {Ω ι : Type*} (A : ι → Set Ω) : booleanCompound A ∅ = ∅ := by rfl

/-- The Boolean compound of `Set.univ` is `Set.univ`. -/
@[simp, grind =]
lemma booleanCompound_univ {Ω ι : Type*} (A : ι → Set Ω) :
    booleanCompound A Set.univ = Set.univ := by rfl

/-- The Boolean compound of a singleton truth assignment `{I}` is `booleanAtom A I`. -/
@[simp, grind =]
lemma booleanCompound_singleton {Ω ι : Type*} (A : ι → Set Ω) (I : ι → Bool) :
    booleanCompound A {I} = booleanAtom A I := (booleanAtom_eq_preimage_singleton A I).symm

/-- Complement distributes over `PaperLib.ProbabilityTheory.booleanCompound`. -/
@[simp, grind =]
lemma booleanCompound_compl {Ω ι : Type*} (A : ι → Set Ω) (E : Set (ι → Bool)) :
    booleanCompound A Eᶜ = (booleanCompound A E)ᶜ := by rfl

/-- Binary union distributes over `PaperLib.ProbabilityTheory.booleanCompound`. -/
@[simp, grind =]
lemma booleanCompound_union {Ω ι : Type*} (A : ι → Set Ω) (E₁ E₂ : Set (ι → Bool)) :
    booleanCompound A (E₁ ∪ E₂) = booleanCompound A E₁ ∪ booleanCompound A E₂ := by rfl

/-- Binary intersection distributes over `PaperLib.ProbabilityTheory.booleanCompound`. -/
@[simp, grind =]
lemma booleanCompound_inter {Ω ι : Type*} (A : ι → Set Ω) (E₁ E₂ : Set (ι → Bool)) :
    booleanCompound A (E₁ ∩ E₂) = booleanCompound A E₁ ∩ booleanCompound A E₂ := by rfl

/-- Every Boolean compound is the union of the Boolean atoms indexed by `E`. -/
lemma booleanCompound_eq_biUnion {Ω ι : Type*} (A : ι → Set Ω) (E : Set (ι → Bool)) :
    booleanCompound A E = ⋃ I ∈ E, booleanAtom A I := by
  ext ω; simp [mem_booleanCompound_iff, mem_booleanAtom_iff]

end BooleanAtomsAndCompounds

/-! ### 2. Atom mass distributions -/

section AtomDistributions

/-- The real-valued atom mass vector $I \mapsto \mu_{\mathbb{R}}(A^I)$ induced by $\mu$ and $A$. -/
noncomputable def booleanAtomDist {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A : ι → Set Ω) (I : ι → Bool) : ℝ := μ.real (booleanAtom A I)

/-- Unfolding formula for `PaperLib.ProbabilityTheory.booleanAtomDist`. -/
lemma booleanAtomDist_def {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : ι → Set Ω) :
    booleanAtomDist μ A = fun I ↦ μ.real (booleanAtom A I) := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.booleanAtomDist`. -/
@[simp, grind =]
lemma booleanAtomDist_apply {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A : ι → Set Ω) (I : ι → Bool) :
    booleanAtomDist μ A I = μ.real (booleanAtom A I) := by rfl

/-- Every atom mass in `PaperLib.ProbabilityTheory.booleanAtomDist` is nonnegative. -/
lemma booleanAtomDist_nonneg {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A : ι → Set Ω) (I : ι → Bool) : 0 ≤ booleanAtomDist μ A I :=
  measureReal_nonneg

/-- For a finite measure $\mu$ and countable measurable family $A$, the real measure of any finite
Boolean compound $E$ is the sum of atom masses over $I \in E$. -/
theorem measureReal_booleanCompound_eq_sum {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] [Countable ι]
    {A : ι → Set Ω} (hA : ∀ i, MeasurableSet (A i)) (E : Finset (ι → Bool)) :
    μ.real (booleanCompound A (E : Set (ι → Bool))) = ∑ I ∈ E, booleanAtomDist μ A I := by
  classical
  let f : Ω → ι → Bool := fun ω i ↦ decide (ω ∈ A i)
  have hf : Measurable f := TauCeti.measurable_pi_decide_mem hA
  have hsum := sum_measureReal_preimage_singleton (μ := μ) E (f := f)
    (fun I _ ↦ hf (measurableSet_singleton I)) (fun _ _ ↦ measure_ne_top μ _)
  have hcomp : booleanCompound A (E : Set (ι → Bool)) = f ⁻¹' (E : Set (ι → Bool)) := rfl
  rw [hcomp, ← hsum]
  exact Finset.sum_congr rfl fun I _ ↦ by
    rw [booleanAtomDist_apply, booleanAtom_eq_preimage_singleton]

/-- For a probability measure $\mu$ and finite measurable family $A$,
`PaperLib.ProbabilityTheory.booleanAtomDist μ A` is a probability distribution on $\iota \to
\mathrm{Bool}$.
-/
theorem isProbDist_booleanAtomDist {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] [Fintype ι] [DecidableEq ι]
    {A : ι → Set Ω} (hA : ∀ i, MeasurableSet (A i)) :
    IsProbDist (booleanAtomDist μ A) := by
  refine isProbDist_iff.mpr ⟨booleanAtomDist_nonneg μ A, ?_⟩
  simpa using (measureReal_booleanCompound_eq_sum μ hA (Finset.univ : Finset (ι → Bool))).symm

/-- Summing `booleanAtomDist μ A I` over assignments with $I(i) = \mathrm{true}$ recovers
$\mu_{\mathbb{R}}(A_i)$ via `MeasureTheory.Measure.apply_eq_sum_mem_partition`. -/
theorem sum_booleanAtomDist_filter_eq {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] [Fintype ι] [DecidableEq ι]
    {A : ι → Set Ω} (hA : ∀ i, MeasurableSet (A i)) (i : ι) :
    ∑ I ∈ Finset.univ.filter (fun I : ι → Bool ↦ I i = true),
      booleanAtomDist μ A I = μ.real (A i) := by
  have hreal := congrArg ENNReal.toReal (μ.apply_eq_sum_mem_partition hA i)
  rw [ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _] at hreal
  simp_rw [← Measure.real_def] at hreal
  rw [hreal]
  exact Finset.sum_congr rfl fun I _ ↦ by
    rw [booleanAtomDist_apply, booleanAtom_eq_preimage_singleton]

end AtomDistributions

/-! ### 3. Coordinate events and canonical realization -/

section CanonicalRealization

/-- The $i$-th coordinate event $\{I : \iota \to \mathrm{Bool} \mid I(i) = \mathrm{true}\}$. -/
def booleanCoordEvent {ι : Type*} (i : ι) : Set (ι → Bool) := {I | I i = true}

/-- Unfolding formula for `PaperLib.ProbabilityTheory.booleanCoordEvent`. -/
lemma booleanCoordEvent_def {ι : Type*} (i : ι) : booleanCoordEvent i = {I | I i = true} := by rfl

/-- Pointwise membership characterization for `PaperLib.ProbabilityTheory.booleanCoordEvent`. -/
@[simp, grind =]
lemma mem_booleanCoordEvent_iff {ι : Type*} (i : ι) (I : ι → Bool) :
    I ∈ booleanCoordEvent i ↔ I i = true := by exact Iff.rfl

/-- Every coordinate event on $\iota \to \mathrm{Bool}$ is measurable. -/
@[measurability]
lemma measurableSet_booleanCoordEvent {ι : Type*} (i : ι) :
    MeasurableSet (booleanCoordEvent i) := by
  have h : booleanCoordEvent i = (fun I : ι → Bool ↦ I i) ⁻¹' {true} := by
    ext I; simp [booleanCoordEvent]
  rw [h]; exact measurable_pi_apply i (measurableSet_singleton true)

/-- On $\iota \to \mathrm{Bool}$ with coordinate events, each Boolean atom is a singleton. -/
@[simp, grind =]
lemma booleanAtom_booleanCoordEvent {ι : Type*} (I : ι → Bool) :
    booleanAtom (booleanCoordEvent (ι := ι)) I = {I} := by
  ext J
  simp only [mem_booleanAtom_iff, mem_booleanCoordEvent_iff, Set.mem_singleton_iff, funext_iff]
  exact forall_congr' fun i ↦ by cases J i <;> cases I i <;> simp

/-- Every subset of $\iota \to \mathrm{Bool}$ is its own Boolean compound along coordinate events.
-/
@[simp, grind =]
lemma booleanCompound_booleanCoordEvent {ι : Type*} (E : Set (ι → Bool)) :
    booleanCompound (booleanCoordEvent (ι := ι)) E = E := by
  ext J; simp only [mem_booleanCompound_iff, mem_booleanCoordEvent_iff]
  refine ⟨?_, fun hE ↦ ⟨J, hE, fun _ ↦ Iff.rfl⟩⟩
  rintro ⟨I, hIE, hI⟩
  have heq : J = I := funext fun i ↦ by
    have hi := hI i; cases hJ : J i <;> cases hIi : I i <;> simp_all
  rwa [heq]

/-- Evaluating a Boolean compound of `A` at the $i$-th coordinate event recovers `A i`. -/
@[simp, grind =]
lemma booleanCompound_apply_booleanCoordEvent {Ω ι : Type*} (A : ι → Set Ω) (i : ι) :
    booleanCompound A (booleanCoordEvent i) = A i := by
  classical
  ext ω; simp only [mem_booleanCompound_iff, mem_booleanCoordEvent_iff]
  refine ⟨?_, fun hω ↦ ⟨fun j ↦ decide (ω ∈ A j), by simp [hω], fun j ↦ by simp⟩⟩
  rintro ⟨I, hIi, hI⟩; exact (hI i).mpr hIi

private lemma booleanCompound_preimage_coordEvent {Ω ι : Type*} (e : Ω → ι → Bool)
    (E : Set (ι → Bool)) :
    booleanCompound (fun i ↦ e ⁻¹' booleanCoordEvent i) E = e ⁻¹' E := by
  ext ω; simp only [mem_booleanCompound_iff, Set.mem_preimage, mem_booleanCoordEvent_iff]
  refine ⟨?_, fun hE ↦ ⟨e ω, hE, fun _ ↦ Iff.rfl⟩⟩
  rintro ⟨I, hIE, hI⟩
  have heq : e ω = I := funext fun i ↦ by
    have hi := hI i; cases he : e ω i <;> cases hIi : I i <;> simp_all
  rwa [heq]

private lemma measureReal_map_equiv_toPMF {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] {y : (ι → Bool) → ℝ} (hy : IsProbDist y) (e : Ω ≃ (ι → Bool))
    (he : Measurable e) (hesymm : Measurable e.symm) (E : Finset (ι → Bool)) :
    (Measure.map e.symm hy.toPMF.toMeasure).real
        (booleanCompound (fun i ↦ e ⁻¹' booleanCoordEvent i) (E : Set (ι → Bool))) =
      ∑ I ∈ E, y I := by
  rw [booleanCompound_preimage_coordEvent, map_measureReal_apply hesymm (he E.measurableSet)]
  have hpre : e.symm ⁻¹' (e ⁻¹' (E : Set (ι → Bool))) = (E : Set (ι → Bool)) := by ext I; simp
  rw [hpre, Measure.real_def, hy.toPMF.toMeasure_apply_finset E,
    ENNReal.toReal_sum fun I _ ↦ hy.toPMF.apply_ne_top I]
  exact Finset.sum_congr rfl fun I _ ↦ hy.toReal_toPMF_apply I

/-- Canonical realization on $\iota \to \mathrm{Bool}$: the atom mass vector of
`hy.toPMF.toMeasure` with respect to coordinate events equals `y`. -/
theorem booleanAtomDist_toPMF_booleanCoordEvent {ι : Type*} [Fintype ι] [DecidableEq ι]
    {y : (ι → Bool) → ℝ} (hy : IsProbDist y) :
    booleanAtomDist hy.toPMF.toMeasure booleanCoordEvent = y := by
  ext I
  rw [booleanAtomDist_apply, booleanAtom_booleanCoordEvent, Measure.real_def,
    hy.toPMF.toMeasure_apply_singleton I (measurableSet_singleton I)]
  exact hy.toReal_toPMF_apply I

/-- Under `hy.toPMF.toMeasure`, each coordinate event has probability $\sum_{I(i)=\mathrm{true}}
y(I)$. -/
theorem measureReal_toPMF_booleanCoordEvent {ι : Type*} [Fintype ι] [DecidableEq ι]
    {y : (ι → Bool) → ℝ} (hy : IsProbDist y) (i : ι) :
    hy.toPMF.toMeasure.real (booleanCoordEvent i) =
      ∑ I ∈ Finset.univ.filter (fun I : ι → Bool ↦ I i = true), y I := by
  have h := sum_booleanAtomDist_filter_eq hy.toPMF.toMeasure
    (fun j ↦ measurableSet_booleanCoordEvent j) i
  rw [← h, booleanAtomDist_toPMF_booleanCoordEvent hy]

/-- Under `hy.toPMF.toMeasure`, any finite Boolean compound along coordinate events has real
probability $\sum_{I \in E} y(I)$. -/
theorem measureReal_toPMF_booleanCompound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {y : (ι → Bool) → ℝ} (hy : IsProbDist y) (E : Finset (ι → Bool)) :
    hy.toPMF.toMeasure.real
        (booleanCompound (booleanCoordEvent (ι := ι)) (E : Set (ι → Bool))) =
      ∑ I ∈ E, y I := by
  rw [booleanCompound_booleanCoordEvent, Measure.real_def, hy.toPMF.toMeasure_apply_finset E,
    ENNReal.toReal_sum fun I _ ↦ hy.toPMF.apply_ne_top I]
  exact Finset.sum_congr rfl fun I _ ↦ hy.toReal_toPMF_apply I

/-- Universe-polymorphic canonical realization on `ULift.{u} (ι → Bool)` via `Measure.map ULift.up`.
-/
theorem booleanAtomDist_map_ulift_booleanCoordEvent.{u} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {y : (ι → Bool) → ℝ} (hy : IsProbDist y) :
    booleanAtomDist (Measure.map (ULift.up : (ι → Bool) → ULift.{u} (ι → Bool))
        hy.toPMF.toMeasure) (fun i ↦ ULift.down ⁻¹' booleanCoordEvent i) = y := by
  ext I
  have he : (booleanAtom (fun i ↦ (ULift.down : ULift.{u} (ι → Bool) → _) ⁻¹'
      booleanCoordEvent i) I) = ULift.down ⁻¹' {I} := by
    rw [← booleanCompound_singleton, booleanCompound_preimage_coordEvent]
  rw [booleanAtomDist_apply, he, map_measureReal_apply measurable_up
    (measurable_down (measurableSet_singleton I))]
  have hpre : ULift.up ⁻¹' (ULift.down ⁻¹' {I}) = ({I} : Set (ι → Bool)) := rfl
  rw [hpre, Measure.real_def, hy.toPMF.toMeasure_apply_singleton I (measurableSet_singleton I)]
  exact hy.toReal_toPMF_apply I

/-- Under `Measure.map ULift.up hy.toPMF.toMeasure`, each lifted coordinate event has probability
equal to the marginal sum of `y I` over `I i = true`. -/
theorem measureReal_map_ulift_booleanCoordEvent.{u} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {y : (ι → Bool) → ℝ} (hy : IsProbDist y) (i : ι) :
    (Measure.map (ULift.up : (ι → Bool) → ULift.{u} (ι → Bool)) hy.toPMF.toMeasure).real
        (ULift.down ⁻¹' booleanCoordEvent i) =
      ∑ I ∈ Finset.univ.filter (fun I : ι → Bool ↦ I i = true), y I := by
  have h := sum_booleanAtomDist_filter_eq
    (Measure.map (ULift.up : (ι → Bool) → ULift.{u} (ι → Bool)) hy.toPMF.toMeasure)
    (fun j ↦ measurable_down (measurableSet_booleanCoordEvent j)) i
  rw [← h, booleanAtomDist_map_ulift_booleanCoordEvent.{u} hy]

/-- Under `Measure.map ULift.up hy.toPMF.toMeasure`, any finite Boolean compound of lifted
coordinate events has real probability $\sum_{I \in E} y(I)$. -/
theorem measureReal_map_ulift_booleanCompound.{u} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {y : (ι → Bool) → ℝ} (hy : IsProbDist y) (E : Finset (ι → Bool)) :
    (Measure.map (ULift.up : (ι → Bool) → ULift.{u} (ι → Bool)) hy.toPMF.toMeasure).real
        (booleanCompound (fun i ↦ ULift.down ⁻¹' booleanCoordEvent i)
          (E : Set (ι → Bool))) = ∑ I ∈ E, y I :=
  measureReal_map_equiv_toPMF hy Equiv.ulift measurable_down measurable_up E

end CanonicalRealization

/-! ### 4. The Boole–Fréchet polytope and LP attainment -/

section PolytopeAndAttainment

/-- The $0$-$1$ marginal incidence matrix
$M \in \mathbb{R}^{\iota \times (\iota \to \mathrm{Bool})}$
with entry $M_{i, I} = 1$ if $I(i) = \mathrm{true}$ and $0$ otherwise. -/
def marginalIncidence (ι : Type*) : Matrix ι (ι → Bool) ℝ :=
  Matrix.of fun i I ↦ if I i = true then 1 else 0

/-- Unfolding formula for `PaperLib.ProbabilityTheory.marginalIncidence`. -/
lemma marginalIncidence_def (ι : Type*) :
    marginalIncidence ι = Matrix.of fun i I ↦ if I i = true then (1 : ℝ) else 0 := by rfl

/-- Entrywise evaluation of `PaperLib.ProbabilityTheory.marginalIncidence`. -/
@[simp, grind =]
lemma marginalIncidence_apply {ι : Type*} (i : ι) (I : ι → Bool) :
    marginalIncidence ι i I = if I i = true then 1 else 0 := by rfl

/-- Applying `PaperLib.ProbabilityTheory.marginalIncidence ι *ᵥ y` at `i` sums `y I` over `I i =
true`. -/
@[simp, grind =]
lemma marginalIncidence_mulVec_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : (ι → Bool) → ℝ) (i : ι) :
    (marginalIncidence ι *ᵥ y) i =
      ∑ I ∈ Finset.univ.filter (fun I : ι → Bool ↦ I i = true), y I := by
  rw [Matrix.mulVec_apply_eq_sum]
  simp only [marginalIncidence_apply, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]

/-- The **Boole–Fréchet polytope** $\mathcal{P}_{\mathrm{BF}}(\iota, t, l)$ of nonnegative atom
weights $y : (\iota \to \mathrm{Bool}) \to \mathbb{R}$ summing to $t$ with $M y = l$. -/
noncomputable def booleFrechetPolytope (ι : Type*) [Fintype ι] (t : ℝ) (l : ι → ℝ) :
    Set ((ι → Bool) → ℝ) :=
  let _ : DecidableEq ι := Classical.typeDecidableEq ι
  {y | (∀ I, 0 ≤ y I) ∧ (∑ I, y I = t) ∧ marginalIncidence ι *ᵥ y = l}

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.booleFrechetPolytope`. -/
lemma booleFrechetPolytope_def (ι : Type*) [Fintype ι] [DecidableEq ι] (t : ℝ) (l : ι → ℝ) :
    booleFrechetPolytope ι t l =
      {y | (∀ I, 0 ≤ y I) ∧ (∑ I, y I = t) ∧ marginalIncidence ι *ᵥ y = l} := by
  obtain rfl : ‹DecidableEq ι› = Classical.typeDecidableEq ι := Subsingleton.elim _ _; rfl

/-- Membership characterization for `PaperLib.ProbabilityTheory.booleFrechetPolytope`. -/
@[grind =]
lemma mem_booleFrechetPolytope_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {t : ℝ} {l : ι → ℝ} {y : (ι → Bool) → ℝ} :
    y ∈ booleFrechetPolytope ι t l ↔
      (∀ I, 0 ≤ y I) ∧ (∑ I, y I = t) ∧ marginalIncidence ι *ᵥ y = l := by
  obtain rfl : ‹DecidableEq ι› = Classical.typeDecidableEq ι := Subsingleton.elim _ _; rfl

/-- Every vector in `PaperLib.ProbabilityTheory.booleFrechetPolytope ι t l` is coordinatewise
nonnegative. -/
lemma nonneg_of_mem_booleFrechetPolytope {ι : Type*} [Fintype ι] {t : ℝ} {l : ι → ℝ}
    {y : (ι → Bool) → ℝ} (hy : y ∈ booleFrechetPolytope ι t l) (I : ι → Bool) :
    0 ≤ y I := by
  let _ : DecidableEq ι := Classical.typeDecidableEq ι
  exact (mem_booleFrechetPolytope_iff.mp hy).1 I

/-- Every partial sum $\sum_{I \in E} y(I)$ of `y ∈ booleFrechetPolytope ι t l` is at most `t`. -/
lemma sum_subset_le_of_mem_booleFrechetPolytope {ι : Type*} [Fintype ι] {t : ℝ} {l : ι → ℝ}
    {y : (ι → Bool) → ℝ} (hy : y ∈ booleFrechetPolytope ι t l) (E : Finset (ι → Bool)) :
    ∑ I ∈ E, y I ≤ t := by
  let _ : DecidableEq ι := Classical.typeDecidableEq ι
  rcases mem_booleFrechetPolytope_iff.mp hy with ⟨h0, hsum, -⟩
  exact (Finset.sum_le_univ_sum_of_nonneg h0).trans_eq hsum

/-- Every coordinate `y I` of `y ∈ booleFrechetPolytope ι t l` is at most `t`. -/
lemma le_of_mem_booleFrechetPolytope {ι : Type*} [Fintype ι] {t : ℝ} {l : ι → ℝ}
    {y : (ι → Bool) → ℝ} (hy : y ∈ booleFrechetPolytope ι t l) (I : ι → Bool) : y I ≤ t := by
  simpa using sum_subset_le_of_mem_booleFrechetPolytope hy {I}

/-- Every vector in `PaperLib.ProbabilityTheory.booleFrechetPolytope ι 1 l` is a `IsProbDist`. -/
lemma isProbDist_of_mem_booleFrechetPolytope {ι : Type*} [Fintype ι] [DecidableEq ι]
    {l : ι → ℝ} {y : (ι → Bool) → ℝ} (hy : y ∈ booleFrechetPolytope ι 1 l) : IsProbDist y :=
  isProbDist_iff.mpr ⟨(mem_booleFrechetPolytope_iff.mp hy).1,
    (mem_booleFrechetPolytope_iff.mp hy).2.1⟩

/-- Every Boole–Fréchet polytope is closed in `(ι → Bool) → ℝ`. -/
theorem isClosed_booleFrechetPolytope (ι : Type*) [Fintype ι] (t : ℝ) (l : ι → ℝ) :
    IsClosed (booleFrechetPolytope ι t l) := by
  let _ : DecidableEq ι := Classical.typeDecidableEq ι
  rw [booleFrechetPolytope_def]
  have h1 : IsClosed {y : (ι → Bool) → ℝ | ∀ I, 0 ≤ y I} := by
    simpa only [Set.ofPred_forall] using
      isClosed_iInter fun I ↦ isClosed_le continuous_const (continuous_apply I)
  have h2 : IsClosed {y : (ι → Bool) → ℝ | ∑ I, y I = t} :=
    isClosed_eq (continuous_finsetSum _ fun I _ ↦ continuous_apply I) continuous_const
  have h3 : IsClosed {y : (ι → Bool) → ℝ | marginalIncidence ι *ᵥ y = l} := by
    have heq : {y : (ι → Bool) → ℝ | marginalIncidence ι *ᵥ y = l} =
        ⋂ i : ι, {y : (ι → Bool) → ℝ | (marginalIncidence ι *ᵥ y) i = l i} := by
      ext y; simp [funext_iff]
    rw [heq]; refine isClosed_iInter fun i ↦ isClosed_eq ?_ continuous_const
    simp_rw [Matrix.mulVec_apply_eq_sum]
    exact continuous_finsetSum _ fun I _ ↦ continuous_const.mul (continuous_apply I)
  exact h1.inter (h2.inter h3)

/-- Every Boole–Fréchet polytope `PaperLib.ProbabilityTheory.booleFrechetPolytope ι t l` is compact.
Every Boole–Fréchet polytope `PaperLib.ProbabilityTheory.booleFrechetPolytope ι t l` is compact. -/
theorem isCompact_booleFrechetPolytope (ι : Type*) [Fintype ι] (t : ℝ) (l : ι → ℝ) :
    IsCompact (booleFrechetPolytope ι t l) := by
  refine (isCompact_univ_pi fun _ : ι → Bool ↦
      isCompact_Icc (a := (0 : ℝ)) (b := max t 0)).of_isClosed_subset
    (isClosed_booleFrechetPolytope ι t l) fun y hy I _ ↦
    ⟨nonneg_of_mem_booleFrechetPolytope hy I,
      (le_of_mem_booleFrechetPolytope hy I).trans (le_max_left t 0)⟩

/-- Every Boole–Fréchet polytope `PaperLib.ProbabilityTheory.booleFrechetPolytope ι t l` is convex.
Every Boole–Fréchet polytope `PaperLib.ProbabilityTheory.booleFrechetPolytope ι t l` is convex. -/
theorem convex_booleFrechetPolytope (ι : Type*) [Fintype ι] (t : ℝ) (l : ι → ℝ) :
    Convex ℝ (booleFrechetPolytope ι t l) := by
  let _ : DecidableEq ι := Classical.typeDecidableEq ι
  intro x hx y hy a b ha hb hab
  have hxm := mem_booleFrechetPolytope_iff.mp hx
  have hym := mem_booleFrechetPolytope_iff.mp hy
  refine mem_booleFrechetPolytope_iff.mpr ⟨fun I ↦ add_nonneg (mul_nonneg ha (hxm.1 I))
    (mul_nonneg hb (hym.1 I)), ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hxm.2.1, hym.2.1]
    calc a * t + b * t = (a + b) * t := (add_mul a b t).symm
      _ = t := by rw [hab, one_mul]
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hxm.2.2, hym.2.2]
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc a * l i + b * l i = (a + b) * l i := (add_mul a b (l i)).symm
      _ = l i := by rw [hab, one_mul]

/-- Independent-slice atom weights $t \prod_i p_i^{I(i)}$ matching total mass $t$ and marginal
vector $l$, where $p_i^{\mathrm{true}} = l_i / t$ and $p_i^{\mathrm{false}} = 1 - l_i / t$. -/
noncomputable def prodSliceWeight {ι : Type*} [Fintype ι] (t : ℝ) (l : ι → ℝ)
    (I : ι → Bool) : ℝ := t * ∏ i, if I i = true then l i / t else 1 - l i / t

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.prodSliceWeight`. -/
lemma prodSliceWeight_def {ι : Type*} [Fintype ι] (t : ℝ) (l : ι → ℝ) :
    prodSliceWeight t l = fun I ↦ t * ∏ i, if I i = true then l i / t else 1 - l i / t := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.prodSliceWeight`. -/
@[simp, grind =]
lemma prodSliceWeight_apply {ι : Type*} [Fintype ι] (t : ℝ) (l : ι → ℝ) (I : ι → Bool) :
    prodSliceWeight t l I = t * ∏ i, if I i = true then l i / t else 1 - l i / t := by rfl

/-- At total mass `0`, `PaperLib.ProbabilityTheory.prodSliceWeight` vanishes identically. -/
lemma prodSliceWeight_zero {ι : Type*} [Fintype ι] (l : ι → ℝ) (I : ι → Bool) :
    prodSliceWeight 0 l I = 0 := by simp

/-- Nonnegativity of `PaperLib.ProbabilityTheory.prodSliceWeight t l` for `0 ≤ t` and
`∀ i, 0 ≤ l i ∧ l i ≤ t`. -/
lemma prodSliceWeight_nonneg {ι : Type*} [Fintype ι] {t : ℝ} (ht : 0 ≤ t) {l : ι → ℝ}
    (hl : ∀ i, 0 ≤ l i ∧ l i ≤ t) (I : ι → Bool) : 0 ≤ prodSliceWeight t l I := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  refine mul_nonneg ht (Finset.prod_nonneg fun i _ ↦ ?_)
  cases I i
  · simpa using sub_nonneg.mpr (div_le_one_of_le₀ (hl i).2 ht)
  · simpa using div_nonneg (hl i).1 ht

/-- Whenever `0 ≤ t` and `∀ i, 0 ≤ l i ∧ l i ≤ t`, `PaperLib.ProbabilityTheory.prodSliceWeight t l`
belongs to `PaperLib.ProbabilityTheory.booleFrechetPolytope ι t l`. -/
theorem prodSliceWeight_mem_booleFrechetPolytope {ι : Type*} [Fintype ι]
    {t : ℝ} (ht : 0 ≤ t) {l : ι → ℝ} (hl : ∀ i, 0 ≤ l i ∧ l i ≤ t) :
    prodSliceWeight t l ∈ booleFrechetPolytope ι t l := by
  let _ : DecidableEq ι := Classical.typeDecidableEq ι
  rw [mem_booleFrechetPolytope_iff]
  refine ⟨prodSliceWeight_nonneg ht hl, ?_, ?_⟩
  · rcases ht.eq_or_lt with rfl | ht_pos
    · simp
    · let f : ι → Bool → ℝ := fun i b ↦ if b = true then l i / t else 1 - l i / t
      have hsum_f : (∑ I : ι → Bool, ∏ i, f i (I i)) = ∏ i, ∑ b : Bool, f i b :=
        (Fintype.prod_sum f).symm
      simp_rw [prodSliceWeight_apply, ← Finset.mul_sum]
      change t * ∑ I : ι → Bool, ∏ i, f i (I i) = t
      rw [hsum_f, Finset.prod_eq_one fun i _ ↦ by simp [f], mul_one]
  · ext i
    rcases ht.eq_or_lt with rfl | ht_pos
    · simp [le_antisymm (hl i).2 (hl i).1]
    · rw [marginalIncidence_mulVec_apply]
      let g : ι → Bool → ℝ := fun j b ↦
        if j = i then (if b = true then l i / t else 0)
        else (if b = true then l j / t else 1 - l j / t)
      have hterm : ∀ I : ι → Bool,
          (if I i = true then ∏ j, (if I j = true then l j / t else 1 - l j / t) else 0) =
            ∏ j, g j (I j) := by
        intro I; split_ifs with hIi
        · exact Finset.prod_congr rfl fun j _ ↦ by
            by_cases hj : j = i
            · subst hj; simp [g, hIi]
            · simp [g, hj]
        · exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [g, hIi])).symm
      have hsum_g : (∑ I : ι → Bool, ∏ j, g j (I j)) = ∏ j, ∑ b : Bool, g j b :=
        (Fintype.prod_sum g).symm
      have hinner_g : ∀ j, ∑ b : Bool, g j b = if j = i then l i / t else 1 := fun j ↦ by
        by_cases hj : j = i <;> simp [g, hj]
      rw [Finset.sum_congr rfl fun I _ ↦ prodSliceWeight_apply t l I, ← Finset.mul_sum,
        Finset.sum_filter]
      simp_rw [hterm]
      rw [hsum_g, Finset.prod_congr rfl fun j _ ↦ hinner_g j, Finset.prod_ite_eq',
        ite_eq_left (Finset.mem_univ i), mul_div_cancel₀ _ ht_pos.ne']

/-- Whenever `0 ≤ t` and `∀ i, 0 ≤ l i ∧ l i ≤ t`, `booleFrechetPolytope ι t l` is nonempty. -/
theorem nonempty_booleFrechetPolytope_of_le {ι : Type*} [Fintype ι]
    {t : ℝ} (ht : 0 ≤ t) {l : ι → ℝ} (hl : ∀ i, 0 ≤ l i ∧ l i ≤ t) :
    (booleFrechetPolytope ι t l).Nonempty :=
  ⟨prodSliceWeight t l, prodSliceWeight_mem_booleFrechetPolytope ht hl⟩

/-- Exact feasibility criterion: `booleFrechetPolytope ι t l` is nonempty iff `0 ≤ t` and
`∀ i, 0 ≤ l i ∧ l i ≤ t`. -/
theorem nonempty_booleFrechetPolytope_iff {ι : Type*} [Fintype ι] (t : ℝ) (l : ι → ℝ) :
    (booleFrechetPolytope ι t l).Nonempty ↔ 0 ≤ t ∧ ∀ i, 0 ≤ l i ∧ l i ≤ t := by
  let _ : DecidableEq ι := Classical.typeDecidableEq ι
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨ht, hl⟩ ↦ nonempty_booleFrechetPolytope_of_le ht hl⟩
  have hmem := mem_booleFrechetPolytope_iff.mp hy
  refine ⟨hmem.2.1 ▸ Finset.sum_nonneg fun I _ ↦ hmem.1 I, fun i ↦ ?_⟩
  have hli : l i = ∑ I ∈ Finset.univ.filter (fun I : ι → Bool ↦ I i = true), y I := by
    simpa [marginalIncidence_mulVec_apply] using (congr_fun hmem.2.2 i).symm
  rw [hli]
  exact ⟨Finset.sum_nonneg fun I _ ↦ hmem.1 I, sum_subset_le_of_mem_booleFrechetPolytope hy _⟩

/-- The Boole–Fréchet upper linear program value: $\sup \{ \sum_{I \in E} y(I) :
y \in \mathcal{P}_{\mathrm{BF}}(\iota, t, l) \}$. -/
noncomputable def booleFrechetLPVal {ι : Type*} [Fintype ι]
    (t : ℝ) (l : ι → ℝ) (E : Finset (ι → Bool)) : ℝ :=
  sSup ((fun y ↦ ∑ I ∈ E, y I) '' booleFrechetPolytope ι t l)

/-- Unfolding formula for `PaperLib.ProbabilityTheory.booleFrechetLPVal`. -/
lemma booleFrechetLPVal_def {ι : Type*} [Fintype ι] (t : ℝ) (l : ι → ℝ)
    (E : Finset (ι → Bool)) :
    booleFrechetLPVal t l E = sSup ((fun y ↦ ∑ I ∈ E, y I) '' booleFrechetPolytope ι t l) := by rfl

/-- The Boole–Fréchet lower linear program value: $\inf \{ \sum_{I \in E} y(I) :
y \in \mathcal{P}_{\mathrm{BF}}(\iota, t, l) \}$. -/
noncomputable def booleFrechetLowerLPVal {ι : Type*} [Fintype ι]
    (t : ℝ) (l : ι → ℝ) (E : Finset (ι → Bool)) : ℝ :=
  sInf ((fun y ↦ ∑ I ∈ E, y I) '' booleFrechetPolytope ι t l)

/-- Unfolding formula for `PaperLib.ProbabilityTheory.booleFrechetLowerLPVal`. -/
lemma booleFrechetLowerLPVal_def {ι : Type*} [Fintype ι] (t : ℝ) (l : ι → ℝ)
    (E : Finset (ι → Bool)) :
    booleFrechetLowerLPVal t l E =
      sInf ((fun y ↦ ∑ I ∈ E, y I) '' booleFrechetPolytope ι t l) := by rfl

/-- **LP maximum attainment**: when `booleFrechetPolytope ι t l` is nonempty,
$y \mapsto \sum_{I \in E} y(I)$ attains its maximum on the polytope. -/
theorem exists_isMaxOn_booleFrechetPolytope {ι : Type*} [Fintype ι]
    {t : ℝ} {l : ι → ℝ} (hne : (booleFrechetPolytope ι t l).Nonempty) (E : Finset (ι → Bool)) :
    ∃ y ∈ booleFrechetPolytope ι t l,
      IsMaxOn (fun y ↦ ∑ I ∈ E, y I) (booleFrechetPolytope ι t l) y :=
  (isCompact_booleFrechetPolytope ι t l).exists_isMaxOn hne
    (continuous_finsetSum _ fun I _ ↦ continuous_apply I).continuousOn

/-- When `booleFrechetPolytope ι t l` is nonempty, `booleFrechetLPVal t l E` is the greatest
value of $y \mapsto \sum_{I \in E} y(I)$ on the polytope. -/
theorem isGreatest_booleFrechetLPVal {ι : Type*} [Fintype ι]
    {t : ℝ} {l : ι → ℝ} (hne : (booleFrechetPolytope ι t l).Nonempty) (E : Finset (ι → Bool)) :
    IsGreatest ((fun y ↦ ∑ I ∈ E, y I) '' booleFrechetPolytope ι t l) (booleFrechetLPVal t l E) :=
  ((isCompact_booleFrechetPolytope ι t l).image
    (continuous_finsetSum _ fun I _ ↦ continuous_apply I)).isGreatest_sSup (hne.image _)

/-- **LP minimum attainment**: when `booleFrechetPolytope ι t l` is nonempty,
$y \mapsto \sum_{I \in E} y(I)$ attains its minimum on the polytope. -/
theorem exists_isMinOn_booleFrechetPolytope {ι : Type*} [Fintype ι]
    {t : ℝ} {l : ι → ℝ} (hne : (booleFrechetPolytope ι t l).Nonempty) (E : Finset (ι → Bool)) :
    ∃ y ∈ booleFrechetPolytope ι t l,
      IsMinOn (fun y ↦ ∑ I ∈ E, y I) (booleFrechetPolytope ι t l) y :=
  (isCompact_booleFrechetPolytope ι t l).exists_isMinOn hne
    (continuous_finsetSum _ fun I _ ↦ continuous_apply I).continuousOn

/-- When `booleFrechetPolytope ι t l` is nonempty, `booleFrechetLowerLPVal t l E` is the least
value of $y \mapsto \sum_{I \in E} y(I)$ on the polytope. -/
theorem isLeast_booleFrechetLowerLPVal {ι : Type*} [Fintype ι]
    {t : ℝ} {l : ι → ℝ} (hne : (booleFrechetPolytope ι t l).Nonempty) (E : Finset (ι → Bool)) :
    IsLeast ((fun y ↦ ∑ I ∈ E, y I) '' booleFrechetPolytope ι t l)
      (booleFrechetLowerLPVal t l E) :=
  ((isCompact_booleFrechetPolytope ι t l).image
    (continuous_finsetSum _ fun I _ ↦ continuous_apply I)).isLeast_sInf (hne.image _)

/-- Any polytope vector bounds `PaperLib.ProbabilityTheory.booleFrechetLPVal t l E` from below. -/
lemma le_booleFrechetLPVal {ι : Type*} [Fintype ι] {t : ℝ} {l : ι → ℝ}
    {y : (ι → Bool) → ℝ} (hy : y ∈ booleFrechetPolytope ι t l) (E : Finset (ι → Bool)) :
    ∑ I ∈ E, y I ≤ booleFrechetLPVal t l E :=
  (isGreatest_booleFrechetLPVal ⟨y, hy⟩ E).2 ⟨y, hy, rfl⟩

/-- `PaperLib.ProbabilityTheory.booleFrechetLowerLPVal t l E` bounds any polytope partial sum from
below. -/
lemma booleFrechetLowerLPVal_le_sum {ι : Type*} [Fintype ι] {t : ℝ} {l : ι → ℝ}
    {y : (ι → Bool) → ℝ} (hy : y ∈ booleFrechetPolytope ι t l) (E : Finset (ι → Bool)) :
    booleFrechetLowerLPVal t l E ≤ ∑ I ∈ E, y I :=
  (isLeast_booleFrechetLowerLPVal ⟨y, hy⟩ E).2 ⟨y, hy, rfl⟩

/-- Nonnegativity of `PaperLib.ProbabilityTheory.booleFrechetLPVal t l E` for all parameters. -/
@[simp]
lemma booleFrechetLPVal_nonneg {ι : Type*} [Fintype ι] (t : ℝ) (l : ι → ℝ)
    (E : Finset (ι → Bool)) : 0 ≤ booleFrechetLPVal t l E := by
  refine Real.sSup_nonneg ?_; rintro _ ⟨y, hy, rfl⟩
  exact Finset.sum_nonneg fun I _ ↦ nonneg_of_mem_booleFrechetPolytope hy I

/-- Nonnegativity of `PaperLib.ProbabilityTheory.booleFrechetLowerLPVal t l E` for all parameters.
Nonnegativity of `PaperLib.ProbabilityTheory.booleFrechetLowerLPVal t l E` for all parameters. -/
@[simp]
lemma booleFrechetLowerLPVal_nonneg {ι : Type*} [Fintype ι] (t : ℝ) (l : ι → ℝ)
    (E : Finset (ι → Bool)) : 0 ≤ booleFrechetLowerLPVal t l E := by
  refine Real.sInf_nonneg ?_; rintro _ ⟨y, hy, rfl⟩
  exact Finset.sum_nonneg fun I _ ↦ nonneg_of_mem_booleFrechetPolytope hy I

/-- Upper bound `booleFrechetLPVal t l E ≤ t` whenever `0 ≤ t`. -/
lemma booleFrechetLPVal_le {ι : Type*} [Fintype ι] {t : ℝ} (ht : 0 ≤ t) (l : ι → ℝ)
    (E : Finset (ι → Bool)) : booleFrechetLPVal t l E ≤ t := by
  rcases ((fun y ↦ ∑ I ∈ E, y I) '' booleFrechetPolytope ι t l).eq_empty_or_nonempty
    with hne | hne
  · rw [booleFrechetLPVal, hne, Real.sSup_empty]; exact ht
  · refine csSup_le hne ?_; rintro _ ⟨y, hy, rfl⟩
    exact sum_subset_le_of_mem_booleFrechetPolytope hy E

/-- `booleFrechetLowerLPVal t l E ≤ booleFrechetLPVal t l E` whenever `booleFrechetPolytope` is
nonempty (and unconditionally since `sInf ∅ = 0 = sSup ∅`). -/
lemma booleFrechetLowerLPVal_le_booleFrechetLPVal {ι : Type*} [Fintype ι] (t : ℝ) (l : ι → ℝ)
    (E : Finset (ι → Bool)) : booleFrechetLowerLPVal t l E ≤ booleFrechetLPVal t l E := by
  rcases (booleFrechetPolytope ι t l).eq_empty_or_nonempty with h | ⟨y, hy⟩
  · simp [booleFrechetLowerLPVal, booleFrechetLPVal, h]
  · exact (booleFrechetLowerLPVal_le_sum hy E).trans (le_booleFrechetLPVal hy E)

/-- Upper bound `booleFrechetLowerLPVal t l E ≤ t` whenever `0 ≤ t`. -/
lemma booleFrechetLowerLPVal_le {ι : Type*} [Fintype ι] {t : ℝ} (ht : 0 ≤ t) (l : ι → ℝ)
    (E : Finset (ι → Bool)) : booleFrechetLowerLPVal t l E ≤ t :=
  (booleFrechetLowerLPVal_le_booleFrechetLPVal t l E).trans (booleFrechetLPVal_le ht l E)

/-- At total mass `0`, `PaperLib.ProbabilityTheory.booleFrechetLPVal 0 l E` vanishes identically. -/
@[simp]
lemma booleFrechetLPVal_zero {ι : Type*} [Fintype ι] (l : ι → ℝ) (E : Finset (ι → Bool)) :
    booleFrechetLPVal 0 l E = 0 :=
  le_antisymm (booleFrechetLPVal_le le_rfl l E) (booleFrechetLPVal_nonneg 0 l E)

/-- At total mass `0`, `PaperLib.ProbabilityTheory.booleFrechetLowerLPVal 0 l E` vanishes
identically. -/
@[simp]
lemma booleFrechetLowerLPVal_zero {ι : Type*} [Fintype ι] (l : ι → ℝ) (E : Finset (ι → Bool)) :
    booleFrechetLowerLPVal 0 l E = 0 :=
  le_antisymm (booleFrechetLowerLPVal_le le_rfl l E) (booleFrechetLowerLPVal_nonneg 0 l E)

/-- For the empty compound event `∅`, `PaperLib.ProbabilityTheory.booleFrechetLPVal t l ∅ = 0`. -/
@[simp]
lemma booleFrechetLPVal_empty {ι : Type*} [Fintype ι] (t : ℝ) (l : ι → ℝ) :
    booleFrechetLPVal t l ∅ = 0 := by
  refine le_antisymm ?_ (booleFrechetLPVal_nonneg t l ∅)
  rcases ((fun y : (ι → Bool) → ℝ ↦ ∑ I ∈ (∅ : Finset (ι → Bool)), y I) ''
      booleFrechetPolytope ι t l).eq_empty_or_nonempty with hne | hne
  · rw [booleFrechetLPVal, hne, Real.sSup_empty]
  · refine csSup_le hne ?_; rintro _ ⟨_, _, rfl⟩; simp

/-- For the empty compound event `∅`, `PaperLib.ProbabilityTheory.booleFrechetLowerLPVal t l ∅ = 0`.
For the empty compound event `∅`, `PaperLib.ProbabilityTheory.booleFrechetLowerLPVal t l ∅ = 0`. -/
@[simp]
lemma booleFrechetLowerLPVal_empty {ι : Type*} [Fintype ι] (t : ℝ) (l : ι → ℝ) :
    booleFrechetLowerLPVal t l ∅ = 0 := by
  refine le_antisymm ?_ (booleFrechetLowerLPVal_nonneg t l ∅)
  rcases (booleFrechetPolytope ι t l).eq_empty_or_nonempty with h | ⟨y, hy⟩
  · simp [booleFrechetLowerLPVal, h]
  · exact (booleFrechetLowerLPVal_le_sum hy ∅).trans_eq Finset.sum_empty

/-- When `booleFrechetPolytope ι t l` is nonempty, `booleFrechetLPVal t l Finset.univ = t`. -/
lemma booleFrechetLPVal_univ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {t : ℝ} {l : ι → ℝ} (hne : (booleFrechetPolytope ι t l).Nonempty) :
    booleFrechetLPVal t l Finset.univ = t := by
  obtain ⟨y, hy⟩ := hne
  have ht : 0 ≤ t := ((nonempty_booleFrechetPolytope_iff t l).mp ⟨y, hy⟩).1
  refine le_antisymm (booleFrechetLPVal_le ht l Finset.univ) ?_
  exact ((mem_booleFrechetPolytope_iff.mp hy).2.1).symm.trans_le (le_booleFrechetLPVal hy _)

/-- When `booleFrechetPolytope ι t l` is nonempty, `booleFrechetLowerLPVal t l Finset.univ = t`. -/
lemma booleFrechetLowerLPVal_univ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {t : ℝ} {l : ι → ℝ} (hne : (booleFrechetPolytope ι t l).Nonempty) :
    booleFrechetLowerLPVal t l Finset.univ = t := by
  obtain ⟨y, hy⟩ := hne
  refine le_antisymm ?_ ?_
  · exact (booleFrechetLowerLPVal_le_sum hy Finset.univ).trans_eq
      (mem_booleFrechetPolytope_iff.mp hy).2.1
  · rcases isLeast_booleFrechetLowerLPVal ⟨y, hy⟩ Finset.univ with ⟨⟨y', hy', hy'eq⟩, -⟩
    dsimp only at hy'eq
    rw [← hy'eq, (mem_booleFrechetPolytope_iff.mp hy').2.1]

/-- **Complement duality**: when `booleFrechetPolytope ι t l` is nonempty,
$\Phi(t, l; E) + \underline{\Phi}(t, l; E^{\mathsf{c}}) = t$. -/
theorem booleFrechetLPVal_add_booleFrechetLowerLPVal_compl {ι : Type*} [Fintype ι] [DecidableEq ι]
    {t : ℝ} {l : ι → ℝ} (hne : (booleFrechetPolytope ι t l).Nonempty)
    (E : Finset (ι → Bool)) :
    booleFrechetLPVal t l E + booleFrechetLowerLPVal t l Eᶜ = t := by
  have hpart : ∀ y ∈ booleFrechetPolytope ι t l,
      (∑ I ∈ E, y I) + ∑ I ∈ Eᶜ, y I = t := fun y hy ↦ by
    rw [Finset.sum_add_sum_compl, (mem_booleFrechetPolytope_iff.mp hy).2.1]
  rcases isGreatest_booleFrechetLPVal hne E with ⟨⟨y₁, hy₁, hy₁_eq⟩, hy₁_max⟩
  rcases isLeast_booleFrechetLowerLPVal hne Eᶜ with ⟨⟨y₂, hy₂, hy₂_eq⟩, hy₂_min⟩
  refine le_antisymm ?_ ?_
  · have h2 := hy₂_min ⟨y₁, hy₁, rfl⟩
    linarith [hpart y₁ hy₁]
  · have h1 := hy₁_max ⟨y₂, hy₂, rfl⟩
    linarith [hpart y₂ hy₂]

/-- **Positive homogeneity of the upper LP**: for `0 < t`,
$\Phi(t, l; E) = t \cdot \Phi(1, t^{-1} l; E)$. -/
theorem booleFrechetLPVal_smul {ι : Type*} [Fintype ι] {t : ℝ} (ht : 0 < t)
    (l : ι → ℝ) (E : Finset (ι → Bool)) :
    booleFrechetLPVal t l E = t * booleFrechetLPVal 1 (fun i ↦ t⁻¹ * l i) E := by
  let _ : DecidableEq ι := Classical.typeDecidableEq ι
  have hmem_iff : ∀ y : (ι → Bool) → ℝ,
      y ∈ booleFrechetPolytope ι t l ↔
        (fun I ↦ t⁻¹ * y I) ∈ booleFrechetPolytope ι 1 (fun i ↦ t⁻¹ * l i) := fun y ↦ by
    simp only [mem_booleFrechetPolytope_iff]
    constructor
    · rintro ⟨h0, hsum, hmul⟩
      refine ⟨fun I ↦ mul_nonneg (inv_nonneg.mpr ht.le) (h0 I), ?_, ?_⟩
      · rw [← Finset.mul_sum, hsum, inv_mul_cancel₀ ht.ne']
      · ext i; rw [marginalIncidence_mulVec_apply, ← Finset.mul_sum]
        have hi := congr_fun hmul i
        rw [marginalIncidence_mulVec_apply] at hi; rw [hi]
    · rintro ⟨h0, hsum, hmul⟩
      refine ⟨fun I ↦ ?_, ?_, ?_⟩
      · have h := mul_nonneg ht.le (h0 I)
        rwa [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul] at h
      · rw [← Finset.mul_sum] at hsum
        have h := congrArg (t * ·) hsum
        rwa [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul, mul_one] at h
      · ext i; have hi := congr_fun hmul i
        rw [marginalIncidence_mulVec_apply, ← Finset.mul_sum] at hi
        have hi' := congrArg (t * ·) hi
        rw [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul,
          ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul] at hi'
        rwa [marginalIncidence_mulVec_apply]
  rcases (booleFrechetPolytope ι t l).eq_empty_or_nonempty with hemp | hne
  · have hemp' : booleFrechetPolytope ι 1 (fun i ↦ t⁻¹ * l i) = ∅ :=
      Set.eq_empty_of_forall_notMem fun z hz ↦ by
        have hz' : (fun I ↦ t * z I) ∈ booleFrechetPolytope ι t l := by
          rw [hmem_iff]
          simpa [← mul_assoc, inv_mul_cancel₀ ht.ne'] using hz
        rw [hemp] at hz'; exact hz'
    simp [booleFrechetLPVal, hemp, hemp']
  · have hne' : (booleFrechetPolytope ι 1 (fun i ↦ t⁻¹ * l i)).Nonempty := by
      rcases hne with ⟨y, hy⟩; exact ⟨_, (hmem_iff y).mp hy⟩
    rcases isGreatest_booleFrechetLPVal hne E with ⟨⟨y₁, hy₁, hy₁_eq⟩, hy₁_max⟩
    rcases isGreatest_booleFrechetLPVal hne' E with ⟨⟨z₁, hz₁, hz₁_eq⟩, hz₁_max⟩
    dsimp only at hy₁_eq hz₁_eq
    refine le_antisymm ?_ ?_
    · have hz : ∑ I ∈ E, (t⁻¹ * y₁ I) ≤ booleFrechetLPVal 1 (fun i ↦ t⁻¹ * l i) E :=
        hz₁_max ⟨_, (hmem_iff y₁).mp hy₁, rfl⟩
      rw [← Finset.mul_sum] at hz
      have hmul := mul_le_mul_of_nonneg_left hz ht.le
      rwa [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul, hy₁_eq] at hmul
    · have hy_mem : (fun I ↦ t * z₁ I) ∈ booleFrechetPolytope ι t l := by
        rw [hmem_iff]; simpa [← mul_assoc, inv_mul_cancel₀ ht.ne'] using hz₁
      have hy : ∑ I ∈ E, (t * z₁ I) ≤ booleFrechetLPVal t l E := hy₁_max ⟨_, hy_mem, rfl⟩
      rwa [← Finset.mul_sum, hz₁_eq] at hy

/-- **Positive homogeneity of the lower LP**: for `0 < t`,
$\underline{\Phi}(t, l; E) = t \cdot \underline{\Phi}(1, t^{-1} l; E)$. -/
theorem booleFrechetLowerLPVal_smul {ι : Type*} [Fintype ι] {t : ℝ} (ht : 0 < t)
    (l : ι → ℝ) (E : Finset (ι → Bool)) :
    booleFrechetLowerLPVal t l E = t * booleFrechetLowerLPVal 1 (fun i ↦ t⁻¹ * l i) E := by
  let _ : DecidableEq ι := Classical.typeDecidableEq ι
  rcases (booleFrechetPolytope ι t l).eq_empty_or_nonempty with hemp | hne
  · have hemp' : booleFrechetPolytope ι 1 (fun i ↦ t⁻¹ * l i) = ∅ := by
      rw [← Set.not_nonempty_iff_eq_empty, nonempty_booleFrechetPolytope_iff] at hemp ⊢
      intro ⟨_, hl'⟩; apply hemp; refine ⟨ht.le, fun i ↦ ?_⟩
      have h1 := mul_le_mul_of_nonneg_left (hl' i).1 ht.le
      have h2 := mul_le_mul_of_nonneg_left (hl' i).2 ht.le
      rw [mul_zero, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul] at h1
      rw [mul_one, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul] at h2
      exact ⟨h1, h2⟩
    simp [booleFrechetLowerLPVal, hemp, hemp']
  · have hne' : (booleFrechetPolytope ι 1 (fun i ↦ t⁻¹ * l i)).Nonempty := by
      rw [nonempty_booleFrechetPolytope_iff] at hne ⊢
      refine ⟨zero_le_one, fun i ↦ ⟨mul_nonneg (inv_nonneg.mpr ht.le) (hne.2 i).1, ?_⟩⟩
      exact (inv_mul_le_iff₀ ht).mpr (by simpa using (hne.2 i).2)
    have h1 := booleFrechetLPVal_add_booleFrechetLowerLPVal_compl hne Eᶜ
    have h2 := booleFrechetLPVal_add_booleFrechetLowerLPVal_compl hne' Eᶜ
    rw [compl_compl] at h1 h2
    have hsmul := booleFrechetLPVal_smul ht l Eᶜ
    linarith [congrArg (t * ·) h2]

end PolytopeAndAttainment

/-! ### 5. Feasible probability set and reduction theorem -/

section FeasibleSetAndReduction

/-- Every probability measure $\mu$ and measurable family $A$ yields an atom distribution in
`PaperLib.ProbabilityTheory.booleFrechetPolytope ι 1 (fun i ↦ μ.real (A i))`. -/
theorem booleanAtomDist_mem_booleFrechetPolytope {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] [Fintype ι] {A : ι → Set Ω}
    (hA : ∀ i, MeasurableSet (A i)) :
    booleanAtomDist μ A ∈ booleFrechetPolytope ι 1 (fun i ↦ μ.real (A i)) := by
  let _ : DecidableEq ι := Classical.typeDecidableEq ι
  rw [mem_booleFrechetPolytope_iff]
  have hprob := isProbDist_booleanAtomDist μ hA
  refine ⟨hprob.nonneg, hprob.sum_eq_one, ?_⟩
  ext i; rw [marginalIncidence_mulVec_apply]; exact sum_booleanAtomDist_filter_eq μ hA i

/-- The **feasible probability set** of values $\mu_{\mathbb{R}}(\mathrm{booleanCompound}\,A\,E)$
achievable over probability spaces $(\Omega, \mu)$ in `Type u` with marginals
$\mu_{\mathbb{R}}(A_i) = p_i$. -/
def feasibleProbSet.{u} (ι : Type*) (p : ι → ℝ) (E : Finset (ι → Bool)) : Set ℝ :=
  {r : ℝ | ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω)
    (_ : IsProbabilityMeasure μ) (A : ι → Set Ω),
    (∀ i, MeasurableSet (A i)) ∧ (∀ i, μ.real (A i) = p i) ∧
    μ.real (booleanCompound A (E : Set (ι → Bool))) = r}

/-- Unfolding formula for `PaperLib.ProbabilityTheory.feasibleProbSet`. -/
lemma feasibleProbSet_def.{u} (ι : Type*) (p : ι → ℝ) (E : Finset (ι → Bool)) :
    feasibleProbSet.{u} ι p E =
      {r : ℝ | ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω)
        (_ : IsProbabilityMeasure μ) (A : ι → Set Ω),
        (∀ i, MeasurableSet (A i)) ∧ (∀ i, μ.real (A i) = p i) ∧
        μ.real (booleanCompound A (E : Set (ι → Bool))) = r} := by rfl

/-- Membership characterization for `PaperLib.ProbabilityTheory.feasibleProbSet`. -/
@[grind =]
lemma mem_feasibleProbSet_iff.{u} {ι : Type*} {p : ι → ℝ}
    {E : Finset (ι → Bool)} {r : ℝ} :
    r ∈ feasibleProbSet.{u} ι p E ↔
      ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω)
        (_ : IsProbabilityMeasure μ) (A : ι → Set Ω),
        (∀ i, MeasurableSet (A i)) ∧ (∀ i, μ.real (A i) = p i) ∧
        μ.real (booleanCompound A (E : Set (ι → Bool))) = r := by exact Iff.rfl

/-- **Boole–Fréchet Reduction Theorem**: `PaperLib.ProbabilityTheory.feasibleProbSet.{u} ι p E`
equals the
linear image of `PaperLib.ProbabilityTheory.booleFrechetPolytope ι 1 p` under $y \mapsto \sum_{I \in
E}
y(I)$. -/
theorem feasibleProbSet_eq_image_booleFrechetPolytope.{u} (ι : Type*) [Fintype ι] (p : ι → ℝ)
    (E : Finset (ι → Bool)) :
    feasibleProbSet.{u} ι p E = (fun y ↦ ∑ I ∈ E, y I) '' booleFrechetPolytope ι 1 p := by
  let _ : DecidableEq ι := Classical.typeDecidableEq ι
  ext r; simp only [mem_feasibleProbSet_iff, Set.mem_image]
  constructor
  · rintro ⟨Ω, _, μ, _, A, hA, hp, hr⟩
    refine ⟨booleanAtomDist μ A, ?_, ?_⟩
    · have hmem := booleanAtomDist_mem_booleFrechetPolytope μ hA
      have hfun : (fun i ↦ μ.real (A i)) = p := funext hp
      rwa [hfun] at hmem
    · rw [← hr]; exact (measureReal_booleanCompound_eq_sum μ hA E).symm
  · rintro ⟨y, hy, rfl⟩
    have hprob := isProbDist_of_mem_booleFrechetPolytope hy
    let eFin := Fintype.equivFin (ι → Bool)
    let e : ULift.{u, 0} (Fin (Fintype.card (ι → Bool))) ≃ (ι → Bool) :=
      Equiv.ulift.trans eFin.symm
    have hdown : Measurable (ULift.down :
        ULift.{u, 0} (Fin (Fintype.card (ι → Bool))) → Fin (Fintype.card (ι → Bool))) :=
      (MeasurableEquiv.ulift.{0, u} (α := Fin (Fintype.card (ι → Bool)))).measurable
    have hup : Measurable (ULift.up :
        Fin (Fintype.card (ι → Bool)) → ULift.{u, 0} (Fin (Fintype.card (ι → Bool)))) :=
      (MeasurableEquiv.ulift.{0, u} (α := Fin (Fintype.card (ι → Bool)))).symm.measurable
    have he : Measurable e := by
      change Measurable (eFin.symm ∘ ULift.down); exact measurable_from_top.comp hdown
    have hesymm : Measurable e.symm := by
      change Measurable (ULift.up ∘ eFin); exact hup.comp Measurable.of_discrete
    let μ : Measure (ULift.{u, 0} (Fin (Fintype.card (ι → Bool)))) :=
      Measure.map e.symm hprob.toPMF.toMeasure
    let A : ι → Set (ULift.{u, 0} (Fin (Fintype.card (ι → Bool)))) :=
      fun i ↦ e ⁻¹' booleanCoordEvent i
    refine ⟨ULift.{u, 0} (Fin (Fintype.card (ι → Bool))), inferInstance, μ, inferInstance, A,
      fun i ↦ he (measurableSet_booleanCoordEvent i), fun i ↦ ?_,
      measureReal_map_equiv_toPMF hprob e he hesymm E⟩
    have hAi : A i = booleanCompound A
        (Finset.univ.filter (fun I : ι → Bool ↦ I i = true) : Set (ι → Bool)) := by
      rw [booleanCompound_preimage_coordEvent]; ext ω; simp [A, booleanCoordEvent]
    rw [hAi, measureReal_map_equiv_toPMF hprob e he hesymm]
    have hmul := congr_fun (mem_booleFrechetPolytope_iff.mp hy).2.2 i
    simpa [marginalIncidence_mulVec_apply] using hmul

/-- Nonemptiness of `PaperLib.ProbabilityTheory.feasibleProbSet.{u} ι p E` holds iff `∀ i, p i ∈ [0,
1]`. -/
theorem nonempty_feasibleProbSet_iff.{u} {ι : Type*} [Finite ι] (p : ι → ℝ)
    (E : Finset (ι → Bool)) : (feasibleProbSet.{u} ι p E).Nonempty ↔ ∀ i, 0 ≤ p i ∧ p i ≤ 1 := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [feasibleProbSet_eq_image_booleFrechetPolytope, Set.image_nonempty,
    nonempty_booleFrechetPolytope_iff]
  simp [zero_le_one]

/-- When `∀ i, 0 ≤ p i ∧ p i ≤ 1`, `PaperLib.ProbabilityTheory.booleFrechetLPVal 1 p E` is the
greatest
element of `PaperLib.ProbabilityTheory.feasibleProbSet.{u} ι p E`. -/
theorem isGreatest_feasibleProbSet_booleFrechetLPVal.{u} {ι : Type*} [Fintype ι]
    {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (E : Finset (ι → Bool)) :
    IsGreatest (feasibleProbSet.{u} ι p E) (booleFrechetLPVal 1 p E) := by
  rw [feasibleProbSet_eq_image_booleFrechetPolytope]
  exact isGreatest_booleFrechetLPVal (nonempty_booleFrechetPolytope_of_le zero_le_one hp) E

/-- `sSup (feasibleProbSet.{u} ι p E) = booleFrechetLPVal 1 p E` unconditionally. -/
theorem sSup_feasibleProbSet_eq_booleFrechetLPVal.{u} (ι : Type*) [Fintype ι]
    (p : ι → ℝ) (E : Finset (ι → Bool)) :
    sSup (feasibleProbSet.{u} ι p E) = booleFrechetLPVal 1 p E := by
  rw [feasibleProbSet_eq_image_booleFrechetPolytope, booleFrechetLPVal]

/-- When `∀ i, 0 ≤ p i ∧ p i ≤ 1`, `PaperLib.ProbabilityTheory.booleFrechetLowerLPVal 1 p E` is the
least
element of `PaperLib.ProbabilityTheory.feasibleProbSet.{u} ι p E`. -/
theorem isLeast_feasibleProbSet_booleFrechetLowerLPVal.{u} {ι : Type*} [Fintype ι]
    {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (E : Finset (ι → Bool)) :
    IsLeast (feasibleProbSet.{u} ι p E) (booleFrechetLowerLPVal 1 p E) := by
  rw [feasibleProbSet_eq_image_booleFrechetPolytope]
  exact isLeast_booleFrechetLowerLPVal (nonempty_booleFrechetPolytope_of_le zero_le_one hp) E

/-- `sInf (feasibleProbSet.{u} ι p E) = booleFrechetLowerLPVal 1 p E` unconditionally. -/
theorem sInf_feasibleProbSet_eq_booleFrechetLowerLPVal.{u} (ι : Type*) [Fintype ι]
    (p : ι → ℝ) (E : Finset (ι → Bool)) :
    sInf (feasibleProbSet.{u} ι p E) = booleFrechetLowerLPVal 1 p E := by
  rw [feasibleProbSet_eq_image_booleFrechetPolytope, booleFrechetLowerLPVal]

/-- Two-sided general Boole–Fréchet inequality on any probability space:
$\underline{\Phi}(1, p; E) \le \mu_{\mathbb{R}}(A_E) \le \Phi(1, p; E)$. -/
theorem booleFrechetLowerLPVal_le_measureReal_le_booleFrechetLPVal {Ω ι : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] [Fintype ι]
    {A : ι → Set Ω} (hA : ∀ i, MeasurableSet (A i)) {p : ι → ℝ}
    (hp : ∀ i, μ.real (A i) = p i) (E : Finset (ι → Bool)) :
    booleFrechetLowerLPVal 1 p E ≤ μ.real (booleanCompound A (E : Set (ι → Bool))) ∧
      μ.real (booleanCompound A (E : Set (ι → Bool))) ≤ booleFrechetLPVal 1 p E := by
  have hp_mem : ∀ i, 0 ≤ p i ∧ p i ≤ 1 := fun i ↦ by
    rw [← hp i]; exact ⟨measureReal_nonneg, measureReal_le_one⟩
  have hmem : μ.real (booleanCompound A (E : Set (ι → Bool))) ∈ feasibleProbSet ι p E :=
    ⟨Ω, inferInstance, μ, inferInstance, A, hA, hp, rfl⟩
  exact ⟨(isLeast_feasibleProbSet_booleFrechetLowerLPVal hp_mem E).2 hmem,
    (isGreatest_feasibleProbSet_booleFrechetLPVal hp_mem E).2 hmem⟩

end FeasibleSetAndReduction

/-! ### 6. Fin 2 non-vacuity and sharpness witnesses -/

section Witnesses

private lemma sum_fin_two_bool (f : (Fin 2 → Bool) → ℝ) :
    ∑ I : Fin 2 → Bool, f I =
      f ![true, true] + f ![true, false] + (f ![false, true] + f ![false, false]) := by
  have h := Fintype.sum_equiv (piFinTwoEquiv fun _ : Fin 2 ↦ Bool) f
    (fun p : Bool × Bool ↦ f ![p.1, p.2]) fun I ↦ by congr 1; ext i; fin_cases i <;> simp
  rw [h, Fintype.sum_prod_type]; simp

/-- Nontrivial positive witness on `Fin 2`: for interior marginals `(1 / 2, 1 / 2)`, the
Boole–Fréchet polytope contains two distinct distributions. -/
theorem exists_nontrivial_booleFrechetPolytope :
    ∃ (l : Fin 2 → ℝ), (∀ i, 0 < l i ∧ l i < 1) ∧ ∃ y₁ y₂ : (Fin 2 → Bool) → ℝ,
      y₁ ∈ booleFrechetPolytope (Fin 2) 1 l ∧ y₂ ∈ booleFrechetPolytope (Fin 2) 1 l ∧ y₁ ≠ y₂ := by
  let l : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let y₁ : (Fin 2 → Bool) → ℝ := prodSliceWeight 1 l
  let y₂ : (Fin 2 → Bool) → ℝ := fun I ↦ if I 0 = I 1 then 1 / 2 else 0
  have hy₁ : y₁ ∈ booleFrechetPolytope (Fin 2) 1 l :=
    prodSliceWeight_mem_booleFrechetPolytope zero_le_one fun _ ↦ by norm_num [l]
  have hy₂ : y₂ ∈ booleFrechetPolytope (Fin 2) 1 l := by
    rw [mem_booleFrechetPolytope_iff]
    refine ⟨fun I ↦ by dsimp [y₂]; split_ifs <;> norm_num,
      by rw [sum_fin_two_bool]; norm_num [y₂], ?_⟩
    ext i; rw [marginalIncidence_mulVec_apply, Finset.sum_filter, sum_fin_two_bool]
    fin_cases i <;> norm_num [y₂, l]
  have hne : y₁ ≠ y₂ := fun h ↦ by
    have hval := congr_fun h (fun _ ↦ true); simp [y₁, y₂, l] at hval; norm_num at hval
  exact ⟨l, fun _ ↦ by norm_num [l], y₁, y₂, hy₁, hy₂, hne⟩

/-- Negative membership witness on `Fin 2`: there exists a probability distribution on
`Fin 2 → Bool` outside `booleFrechetPolytope (Fin 2) 1 (fun _ ↦ 1 / 2)`. -/
theorem exists_not_mem_booleFrechetPolytope :
    ∃ (l : Fin 2 → ℝ) (y : (Fin 2 → Bool) → ℝ),
      IsProbDist y ∧ y ∉ booleFrechetPolytope (Fin 2) 1 l := by
  let l : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let y : (Fin 2 → Bool) → ℝ := Pi.single (fun _ ↦ true) 1
  refine ⟨l, y, isProbDist_pi_single _, fun hy ↦ ?_⟩
  have hmul := congr_fun (mem_booleFrechetPolytope_iff.mp hy).2.2 0
  rw [marginalIncidence_mulVec_apply, Finset.sum_filter, sum_fin_two_bool] at hmul
  have h01 : (![true, false] : Fin 2 → Bool) ≠ (fun _ ↦ true) := by decide
  have h11 : (![true, true] : Fin 2 → Bool) = (fun _ ↦ true) := by decide
  simp [y, l, h11, Pi.single_eq_of_ne h01] at hmul

/-- Negative feasibility witness on `Fin 2`: marginals exceeding `1` yield an empty polytope. -/
theorem exists_empty_booleFrechetPolytope :
    ∃ l : Fin 2 → ℝ, (∀ i, 0 ≤ l i) ∧ booleFrechetPolytope (Fin 2) 1 l = ∅ := by
  refine ⟨fun _ ↦ 2, fun _ ↦ by norm_num, Set.eq_empty_of_forall_notMem fun y hy ↦ ?_⟩
  have hle := ((nonempty_booleFrechetPolytope_iff 1 (fun _ : Fin 2 ↦ (2 : ℝ))).mp ⟨y, hy⟩).2 0
  norm_num at hle

end Witnesses

end PaperLib.ProbabilityTheory
