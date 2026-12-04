module

public import PaperLib.Probability.ParabolicSPDE.SuperprocessProblem
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.Sub
public import Mathlib.Topology.Algebra.Support
public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.PointProcess.Poisson.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL1
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Level Counting Measures, Ulam–Harris Labels, and Conditional Poisson Functionals

This module develops foundational structures for level-indexed counting measures on product spaces
$X \times \mathbb{R}_{\ge 0}$, as used in lookdown and particle-system representations of
measure-valued processes. It provides:

* The Ulam–Harris label tree `ProbabilityTheory.UlamHarrisLabel` of nonempty finite sequences of
  natural numbers, together with singleton, concatenation, length, append, and prefix operations.
* Counting-measure predicates `ProbabilityTheory.IsCountingMeasureOn`,
  `ProbabilityTheory.IsLocallyFiniteCountingMeasure`, and
  `ProbabilityTheory.IsBoundedLevelCountingMeasure` on space–level products
  $X \times \mathbb{R}_{\ge 0}$.
* Finite-level and asymptotic spatial projections `ProbabilityTheory.levelSpatialProjN`,
  `ProbabilityTheory.HasLevelSpatialProj`, and `ProbabilityTheory.levelSpatialProj`.
* Laplace transform kernels and conditional level uniformity / Poisson-level predicates
  `ProbabilityTheory.levelLaplaceTransformN`, `ProbabilityTheory.levelLaplaceTransform`,
  `ProbabilityTheory.IsConditionallyUniformLevel`, and
  `ProbabilityTheory.IsConditionallyPoissonLevel`.
* Multiplicative test functionals `ProbabilityTheory.levelProdTestFun`, leave-one-out product
  functionals `ProbabilityTheory.levelProdLeaveOneOut`, and smooth test-kernel predicates
  `ProbabilityTheory.IsLevelTestKernel`.

## Main declarations

* `ProbabilityTheory.UlamHarrisLabel`, `ProbabilityTheory.UlamHarrisLabel.singleton`,
  `ProbabilityTheory.UlamHarrisLabel.concat`, `ProbabilityTheory.UlamHarrisLabel.length`,
  `ProbabilityTheory.UlamHarrisLabel.append`, `ProbabilityTheory.UlamHarrisLabel.IsPrefix`.
* `ProbabilityTheory.IsCountingMeasureOn`, `ProbabilityTheory.IsLocallyFiniteCountingMeasure`,
  `ProbabilityTheory.IsBoundedLevelCountingMeasure`,
  `ProbabilityTheory.not_isCountingMeasureOn_volume_real`.
* `ProbabilityTheory.levelSpatialProjN`, `ProbabilityTheory.HasLevelSpatialProj`,
  `ProbabilityTheory.levelSpatialProj`, `ProbabilityTheory.HasLevelSpatialProj.unique`,
  `ProbabilityTheory.HasLevelSpatialProj.levelSpatialProj_eq`,
  `ProbabilityTheory.hasLevelSpatialProj_prod_nnvolume`.
* `ProbabilityTheory.levelLaplaceTransformN`, `ProbabilityTheory.levelLaplaceTransform`,
  `ProbabilityTheory.IsConditionallyUniformLevel`,
  `ProbabilityTheory.IsConditionallyPoissonLevel`.
* `ProbabilityTheory.levelProdTestFun`, `ProbabilityTheory.levelProdLeaveOneOut`,
  `ProbabilityTheory.levelProdLeaveOneOut_mul_eq`, `ProbabilityTheory.IsLevelTestKernel`.

## Axioms

All results in this module rely strictly on standard Lean axioms.
-/

public section

namespace ProbabilityTheory

open MeasureTheory Filter Set Real
open scoped ENNReal NNReal Topology

/-! ### Ulam–Harris label tree -/

section UlamHarris

/-- An element of the Ulam–Harris label tree: a nonempty finite sequence of natural numbers
encoding the genealogical address of an individual in a branching population. -/
@[ext]
structure UlamHarrisLabel where
  /-- The underlying finite list of natural numbers. -/
  toList : List ℕ
  /-- Nonemptiness of the genealogical address. -/
  nonempty : toList ≠ []

namespace UlamHarrisLabel

instance instDecidableEq : DecidableEq UlamHarrisLabel := fun a b ↦
  decidable_of_iff (a.toList = b.toList) UlamHarrisLabel.ext_iff.symm

instance instCountable : Countable UlamHarrisLabel :=
  Function.Injective.countable fun _ _ h ↦ UlamHarrisLabel.ext h

/-- The root-level Ulam–Harris label consisting of a single ancestor index $n \in \mathbb{N}$. -/
def singleton (n : ℕ) : UlamHarrisLabel :=
  ⟨[n], List.cons_ne_nil n []⟩

/-- Definitional formula for `ProbabilityTheory.UlamHarrisLabel.singleton`. -/
lemma singleton_def : singleton = fun n ↦ ⟨[n], List.cons_ne_nil n []⟩ := by
  funext n
  rw [singleton]

/-- The underlying list of a singleton Ulam–Harris label. -/
@[simp, grind =]
lemma toList_singleton (n : ℕ) : (singleton n).toList = [n] := by
  rw [singleton]

/-- The map `singleton` is injective. -/
theorem singleton_injective : Function.Injective singleton := by
  intro m n h
  have hlist := congrArg UlamHarrisLabel.toList h
  simpa using hlist

instance instInhabited : Inhabited UlamHarrisLabel := ⟨singleton 0⟩

instance instNontrivial : Nontrivial UlamHarrisLabel :=
  ⟨⟨singleton 0, singleton 1, fun h ↦ by
    have := singleton_injective h
    omega⟩⟩

/-- Appends an offspring index $j \in \mathbb{N}$ to the end of an Ulam–Harris label $a$. -/
def concat (a : UlamHarrisLabel) (j : ℕ) : UlamHarrisLabel :=
  ⟨a.toList ++ [j], List.append_ne_nil_of_right_ne_nil a.toList (List.cons_ne_nil j [])⟩

/-- Definitional formula for `ProbabilityTheory.UlamHarrisLabel.concat`. -/
lemma concat_def : concat = fun a j ↦
    ⟨a.toList ++ [j], List.append_ne_nil_of_right_ne_nil a.toList (List.cons_ne_nil j [])⟩ := by
  funext a j
  rw [concat]

/-- The underlying list of a concatenated Ulam–Harris label. -/
@[simp, grind =]
lemma toList_concat (a : UlamHarrisLabel) (j : ℕ) : (a.concat j).toList = a.toList ++ [j] := by
  rw [concat]

/-- Generation length $|a| \ge 1$ of an Ulam–Harris label. -/
def length (a : UlamHarrisLabel) : ℕ :=
  a.toList.length

/-- Definitional formula for `ProbabilityTheory.UlamHarrisLabel.length`. -/
lemma length_def : length = fun a ↦ a.toList.length := by
  funext a
  rw [length]

/-- Pointwise evaluation of `ProbabilityTheory.UlamHarrisLabel.length`. -/
@[simp, grind =]
lemma length_apply (a : UlamHarrisLabel) : a.length = a.toList.length := by
  rw [length]

/-- A singleton Ulam–Harris label has length $1$. -/
lemma length_singleton (n : ℕ) : (singleton n).length = 1 := by
  simp [length_apply, toList_singleton]

/-- Concatenating an offspring index increases the generation length by $1$. -/
lemma length_concat (a : UlamHarrisLabel) (j : ℕ) : (a.concat j).length = a.length + 1 := by
  simp [length_apply, toList_concat]

/-- Every Ulam–Harris label has strictly positive length. -/
theorem length_pos (a : UlamHarrisLabel) : 0 < a.length := by
  rw [length_apply]
  exact List.length_pos_iff.mpr a.nonempty

/-- No concatenated label can equal a singleton label. -/
theorem concat_ne_singleton (a : UlamHarrisLabel) (j n : ℕ) : a.concat j ≠ singleton n := by
  intro h
  have hlen := congrArg length h
  have hpos := length_pos a
  simp only [length_concat, length_singleton] at hlen
  omega

/-- Concatenation is jointly injective in the parent label and offspring index. -/
theorem concat_injective : Function.Injective (fun p : UlamHarrisLabel × ℕ ↦ p.1.concat p.2) := by
  rintro ⟨a, j⟩ ⟨b, k⟩ h
  have hlist := congrArg UlamHarrisLabel.toList h
  simp only [toList_concat] at hlist
  have hpair := List.append_inj hlist (by
    have hlen := congrArg List.length hlist
    simp only [List.length_append, List.length_singleton] at hlen
    omega)
  exact Prod.ext (UlamHarrisLabel.ext hpair.1) (List.cons.inj hpair.2).1

/-- Concatenation of two Ulam–Harris labels $a$ and $b$. -/
def append (a b : UlamHarrisLabel) : UlamHarrisLabel :=
  ⟨a.toList ++ b.toList, List.append_ne_nil_of_left_ne_nil a.nonempty b.toList⟩

/-- Definitional formula for `ProbabilityTheory.UlamHarrisLabel.append`. -/
lemma append_def : append = fun a b ↦
    ⟨a.toList ++ b.toList, List.append_ne_nil_of_left_ne_nil a.nonempty b.toList⟩ := by
  funext a b
  rw [append]

/-- The underlying list of an appended Ulam–Harris label. -/
@[simp, grind =]
lemma toList_append (a b : UlamHarrisLabel) : (a.append b).toList = a.toList ++ b.toList := by
  rw [append]

/-- Appending adds generation lengths. -/
lemma length_append (a b : UlamHarrisLabel) : (a.append b).length = a.length + b.length := by
  simp [length_apply, toList_append]

/-- Appending Ulam–Harris labels is associative. -/
theorem append_assoc (a b c : UlamHarrisLabel) :
    (a.append b).append c = a.append (b.append c) := by
  ext
  simp [toList_append, List.append_assoc]

/-- Appending a singleton label agrees with `concat`. -/
@[simp]
lemma append_singleton (a : UlamHarrisLabel) (j : ℕ) :
    a.append (singleton j) = a.concat j := by
  ext
  simp [toList_append, toList_singleton, toList_concat]

/-- Prefix (ancestral) order on the Ulam–Harris tree. -/
def IsPrefix (a b : UlamHarrisLabel) : Prop :=
  a.toList <+: b.toList

/-- Definitional characterization of `ProbabilityTheory.UlamHarrisLabel.IsPrefix`. -/
lemma isPrefix_def : IsPrefix = fun a b ↦ a.toList <+: b.toList := by
  funext a b
  rw [IsPrefix]

/-- Unfolding lemma for `ProbabilityTheory.UlamHarrisLabel.IsPrefix`. -/
@[simp, grind =]
lemma isPrefix_iff (a b : UlamHarrisLabel) : a.IsPrefix b ↔ a.toList <+: b.toList := Iff.rfl

/-- Every label is a prefix of itself. -/
theorem isPrefix_refl (a : UlamHarrisLabel) : a.IsPrefix a :=
  List.prefix_refl a.toList

/-- The ancestral prefix relation is transitive. -/
theorem isPrefix_trans {a b c : UlamHarrisLabel} (hab : a.IsPrefix b) (hbc : b.IsPrefix c) :
    a.IsPrefix c :=
  hab.trans hbc

/-- Every label is an ancestor of its concatenation with any offspring index. -/
theorem isPrefix_concat (a : UlamHarrisLabel) (j : ℕ) : a.IsPrefix (a.concat j) :=
  ⟨[j], by rw [toList_concat]⟩

end UlamHarrisLabel

end UlamHarris

/-! ### Counting measures on space × level -/

section CountingMeasures

/-- A measure $\xi$ on a measurable space $Y$ is a counting measure if every measurable set of
finite measure has natural-number mass. -/
def IsCountingMeasureOn {Y : Type*} [MeasurableSpace Y] (ξ : Measure Y) : Prop :=
  ∀ A : Set Y, MeasurableSet A → ξ A < ⊤ → ∃ n : ℕ, ξ A = (n : ℝ≥0∞)

/-- Definitional formula for `ProbabilityTheory.IsCountingMeasureOn`. -/
lemma isCountingMeasureOn_def {Y : Type*} [MeasurableSpace Y] :
    (IsCountingMeasureOn : Measure Y → Prop) =
      fun ξ ↦ ∀ A : Set Y, MeasurableSet A → ξ A < ⊤ → ∃ n : ℕ, ξ A = (n : ℝ≥0∞) := by
  funext ξ
  rw [IsCountingMeasureOn]

/-- Characterization of `ProbabilityTheory.IsCountingMeasureOn`. -/
lemma isCountingMeasureOn_iff {Y : Type*} [MeasurableSpace Y] {ξ : Measure Y} :
    IsCountingMeasureOn ξ ↔
      ∀ A : Set Y, MeasurableSet A → ξ A < ⊤ → ∃ n : ℕ, ξ A = (n : ℝ≥0∞) := Iff.rfl

/-- The zero measure is a counting measure. -/
theorem isCountingMeasureOn_zero {Y : Type*} [MeasurableSpace Y] :
    IsCountingMeasureOn (0 : Measure Y) := by
  intro A _ _
  exact ⟨0, by simp⟩

/-- Every Dirac measure is a counting measure. -/
theorem isCountingMeasureOn_dirac {Y : Type*} [MeasurableSpace Y] (y : Y) :
    IsCountingMeasureOn (Measure.dirac y) := by
  intro A hA _
  rw [Measure.dirac_apply' y hA]
  by_cases hy : y ∈ A
  · exact ⟨1, by simp [hy]⟩
  · exact ⟨0, by simp [hy]⟩

/-- The sum of two counting measures is a counting measure. -/
theorem IsCountingMeasureOn.add {Y : Type*} [MeasurableSpace Y] {ξ η : Measure Y}
    (hξ : IsCountingMeasureOn ξ) (hη : IsCountingMeasureOn η) :
    IsCountingMeasureOn (ξ + η) := by
  intro A hA hfin
  rw [add_apply] at hfin ⊢
  have hξ_lt : ξ A < ⊤ := lt_of_le_of_lt le_self_add hfin
  have hη_lt : η A < ⊤ := lt_of_le_of_lt le_add_self hfin
  obtain ⟨m, hm⟩ := hξ A hA hξ_lt
  obtain ⟨n, hn⟩ := hη A hA hη_lt
  exact ⟨m + n, by simp [hm, hn]⟩

/-- Restricting a counting measure to a measurable set yields a counting measure. -/
theorem IsCountingMeasureOn.restrict {Y : Type*} [MeasurableSpace Y] {ξ : Measure Y}
    (hξ : IsCountingMeasureOn ξ) {s : Set Y} (hs : MeasurableSet s) :
    IsCountingMeasureOn (ξ.restrict s) := by
  intro A hA hfin
  rw [Measure.restrict_apply hA] at hfin ⊢
  exact hξ (A ∩ s) (hA.inter hs) hfin

/-- Pushing forward a counting measure along a measurable map yields a counting measure. -/
theorem IsCountingMeasureOn.map {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    {ξ : Measure Y} (hξ : IsCountingMeasureOn ξ) {f : Y → Z} (hf : Measurable f) :
    IsCountingMeasureOn (ξ.map f) := by
  intro A hA hfin
  rw [Measure.map_apply hf hA] at hfin ⊢
  exact hξ (f ⁻¹' A) (hf hA) hfin

/-- Lebesgue measure on $\mathbb{R}$ is not a counting measure, witnessed by $[0, 1/2]$. -/
theorem not_isCountingMeasureOn_volume_real :
    ¬ IsCountingMeasureOn (volume : Measure ℝ) := by
  intro h
  have hfin : (volume : Measure ℝ) (Icc (0 : ℝ) (1 / 2)) < ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  obtain ⟨n, hn⟩ := h (Icc (0 : ℝ) (1 / 2)) measurableSet_Icc hfin
  rw [Real.volume_Icc, sub_zero] at hn
  have h0 : (0 : ℝ≥0∞) < (n : ℝ≥0∞) := by
    rw [← hn]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  have h1 : (n : ℝ≥0∞) < 1 := by
    rw [← hn]
    exact ENNReal.ofReal_lt_one.mpr (by norm_num)
  have h0' : 0 < n := Nat.cast_pos.mp h0
  have h1' : n < 1 := by exact_mod_cast h1
  omega

/-- A counting measure on $X \times \mathbb{R}_{\ge 0}$ is locally finite in the level coordinate
if every strip $X \times [0, u_0]$ has finite mass. -/
def IsLocallyFiniteCountingMeasure {X : Type*} [MeasurableSpace X]
    (ξ : Measure (X × ℝ≥0)) : Prop :=
  IsCountingMeasureOn ξ ∧ ∀ u₀ : ℝ≥0, ξ (Set.univ ×ˢ Set.Iic u₀) < ⊤

/-- Definitional formula for `ProbabilityTheory.IsLocallyFiniteCountingMeasure`. -/
lemma isLocallyFiniteCountingMeasure_def {X : Type*} [MeasurableSpace X] :
    (IsLocallyFiniteCountingMeasure : Measure (X × ℝ≥0) → Prop) =
      fun ξ ↦ IsCountingMeasureOn ξ ∧ ∀ u₀ : ℝ≥0, ξ (Set.univ ×ˢ Set.Iic u₀) < ⊤ := by
  funext ξ
  rw [IsLocallyFiniteCountingMeasure]

/-- Characterization of `ProbabilityTheory.IsLocallyFiniteCountingMeasure`. -/
lemma isLocallyFiniteCountingMeasure_iff {X : Type*} [MeasurableSpace X]
    {ξ : Measure (X × ℝ≥0)} :
    IsLocallyFiniteCountingMeasure ξ ↔
      IsCountingMeasureOn ξ ∧ ∀ u₀ : ℝ≥0, ξ (Set.univ ×ˢ Set.Iic u₀) < ⊤ := Iff.rfl

/-- The zero measure on $X \times \mathbb{R}_{\ge 0}$ is a locally finite counting measure. -/
theorem isLocallyFiniteCountingMeasure_zero {X : Type*} [MeasurableSpace X] :
    IsLocallyFiniteCountingMeasure (0 : Measure (X × ℝ≥0)) :=
  ⟨isCountingMeasureOn_zero, fun _ ↦ by simp⟩

/-- Every Dirac measure on $X \times \mathbb{R}_{\ge 0}$ is a locally finite counting measure. -/
theorem isLocallyFiniteCountingMeasure_dirac {X : Type*} [MeasurableSpace X]
    (x : X) (u : ℝ≥0) :
    IsLocallyFiniteCountingMeasure (Measure.dirac (x, u)) :=
  ⟨isCountingMeasureOn_dirac (x, u), fun u₀ ↦ by
    calc Measure.dirac (x, u) (Set.univ ×ˢ Set.Iic u₀)
        ≤ Measure.dirac (x, u) Set.univ := measure_mono (Set.subset_univ _)
      _ < ⊤ := by simp⟩

/-- The sum of two locally finite counting measures is a locally finite counting measure. -/
theorem IsLocallyFiniteCountingMeasure.add {X : Type*} [MeasurableSpace X]
    {ξ η : Measure (X × ℝ≥0)} (hξ : IsLocallyFiniteCountingMeasure ξ)
    (hη : IsLocallyFiniteCountingMeasure η) :
    IsLocallyFiniteCountingMeasure (ξ + η) :=
  ⟨hξ.1.add hη.1, fun u₀ ↦ by
    rw [add_apply]
    exact ENNReal.add_lt_top.mpr ⟨hξ.2 u₀, hη.2 u₀⟩⟩

/-- For a locally finite counting measure, every rectangle $A \times [0, u_0]$ has finite mass. -/
theorem IsLocallyFiniteCountingMeasure.measure_prod_Iic_lt_top {X : Type*} [MeasurableSpace X]
    {ξ : Measure (X × ℝ≥0)} (hξ : IsLocallyFiniteCountingMeasure ξ)
    (A : Set X) (u₀ : ℝ≥0) :
    ξ (A ×ˢ Set.Iic u₀) < ⊤ :=
  lt_of_le_of_lt (measure_mono (Set.prod_mono_left (Set.subset_univ A))) (hξ.2 u₀)

/-- A Poisson random measure on $X \times \mathbb{R}_{\ge 0}$ whose intensity gives finite mass to
the strip $X \times [0, u_0]$ assigns natural-number mass to that strip almost surely. -/
theorem ae_exists_natCast_Iic_of_isPoissonRandomMeasure {X Ω : Type*}
    [MeasurableSpace X] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ξ : Ω → Measure (X × ℝ≥0)} {Λ : Measure (X × ℝ≥0)}
    (hξ : TauCeti.Probability.IsPoissonRandomMeasure P ξ Λ)
    {u₀ : ℝ≥0} (hfin : Λ (Set.univ ×ˢ Set.Iic u₀) < ⊤) :
    ∀ᵐ ω ∂P, ∃ n : ℕ, ξ ω (Set.univ ×ˢ Set.Iic u₀) = n :=
  hξ.ae_exists_eq_natCast (MeasurableSet.univ.prod measurableSet_Iic) hfin

/-- A counting measure on $X \times \mathbb{R}_{\ge 0}$ has bounded level $N \in \mathbb{R}_{\ge 0}$
if it has total finite mass and assigns zero mass above level $N$. -/
def IsBoundedLevelCountingMeasure {X : Type*} [MeasurableSpace X]
    (N : ℝ≥0) (ξ : Measure (X × ℝ≥0)) : Prop :=
  IsCountingMeasureOn ξ ∧ ξ (Set.univ ×ˢ Set.Ioi N) = 0 ∧ ξ Set.univ < ⊤

/-- Definitional formula for `ProbabilityTheory.IsBoundedLevelCountingMeasure`. -/
lemma isBoundedLevelCountingMeasure_def {X : Type*} [MeasurableSpace X] :
    (IsBoundedLevelCountingMeasure : ℝ≥0 → Measure (X × ℝ≥0) → Prop) =
      fun N ξ ↦ IsCountingMeasureOn ξ ∧ ξ (Set.univ ×ˢ Set.Ioi N) = 0 ∧ ξ Set.univ < ⊤ := by
  funext N ξ
  rw [IsBoundedLevelCountingMeasure]

/-- Characterization of `ProbabilityTheory.IsBoundedLevelCountingMeasure`. -/
lemma isBoundedLevelCountingMeasure_iff {X : Type*} [MeasurableSpace X]
    {N : ℝ≥0} {ξ : Measure (X × ℝ≥0)} :
    IsBoundedLevelCountingMeasure N ξ ↔
      IsCountingMeasureOn ξ ∧ ξ (Set.univ ×ˢ Set.Ioi N) = 0 ∧ ξ Set.univ < ⊤ := Iff.rfl

/-- The zero measure is a bounded-level counting measure at every level $N$. -/
theorem isBoundedLevelCountingMeasure_zero {X : Type*} [MeasurableSpace X] (N : ℝ≥0) :
    IsBoundedLevelCountingMeasure N (0 : Measure (X × ℝ≥0)) :=
  ⟨isCountingMeasureOn_zero, by simp, by simp⟩

/-- A Dirac measure at $(x, u)$ with $u \le N$ is a bounded-level counting measure at level $N$. -/
theorem isBoundedLevelCountingMeasure_dirac_of_le {X : Type*} [MeasurableSpace X]
    (x : X) {u N : ℝ≥0} (hu : u ≤ N) :
    IsBoundedLevelCountingMeasure N (Measure.dirac (x, u)) := by
  refine ⟨isCountingMeasureOn_dirac (x, u), ?_, by simp⟩
  rw [Measure.dirac_apply' (x, u) (MeasurableSet.univ.prod measurableSet_Ioi)]
  have hnot : (x, u) ∉ Set.univ ×ˢ Set.Ioi N := by
    simp [not_lt.mpr hu]
  simp [hnot]

/-- A Dirac measure at $(x, u)$ with $N < u$ fails to be a bounded-level counting measure at $N$. -/
theorem not_isBoundedLevelCountingMeasure_dirac_of_lt {X : Type*} [MeasurableSpace X]
    (x : X) {u N : ℝ≥0} (hu : N < u) :
    ¬ IsBoundedLevelCountingMeasure N (Measure.dirac (x, u)) := by
  intro h
  have hzero := h.2.1
  rw [Measure.dirac_apply' (x, u) (MeasurableSet.univ.prod measurableSet_Ioi)] at hzero
  have hmem : (x, u) ∈ Set.univ ×ˢ Set.Ioi N := ⟨trivial, hu⟩
  simp [hmem] at hzero

/-- Every bounded-level counting measure is a finite measure. -/
theorem IsBoundedLevelCountingMeasure.isFiniteMeasure {X : Type*} [MeasurableSpace X]
    {N : ℝ≥0} {ξ : Measure (X × ℝ≥0)} (hξ : IsBoundedLevelCountingMeasure N ξ) :
    IsFiniteMeasure ξ :=
  ⟨hξ.2.2⟩

/-- Every bounded-level counting measure is a locally finite counting measure. -/
theorem IsLocallyFiniteCountingMeasure.of_isBoundedLevel {X : Type*} [MeasurableSpace X]
    {N : ℝ≥0} {ξ : Measure (X × ℝ≥0)} (hξ : IsBoundedLevelCountingMeasure N ξ) :
    IsLocallyFiniteCountingMeasure ξ :=
  ⟨hξ.1, fun _ ↦ lt_of_le_of_lt (measure_mono (Set.subset_univ _)) hξ.2.2⟩

/-- The sum of two bounded-level counting measures at level $N$ has bounded level $N$. -/
theorem IsBoundedLevelCountingMeasure.add {X : Type*} [MeasurableSpace X]
    {N : ℝ≥0} {ξ η : Measure (X × ℝ≥0)}
    (hξ : IsBoundedLevelCountingMeasure N ξ) (hη : IsBoundedLevelCountingMeasure N η) :
    IsBoundedLevelCountingMeasure N (ξ + η) :=
  ⟨hξ.1.add hη.1, by simp [hξ.2.1, hη.2.1],
    by rw [add_apply]; exact ENNReal.add_lt_top.mpr ⟨hξ.2.2, hη.2.2⟩⟩

end CountingMeasures

/-! ### Spatial projections -/

section SpatialProjections

/-- The normalized spatial projection at cutoff level $N \in \mathbb{R}_{\ge 0}$, defined by
$\pi_N(\xi)(A) = N^{-1} \xi(A \times [0, N])$. -/
noncomputable def levelSpatialProjN {X : Type*} [MeasurableSpace X]
    (N : ℝ≥0) (ξ : Measure (X × ℝ≥0)) : Measure X :=
  (N : ℝ≥0∞)⁻¹ • (ξ.restrict (Set.univ ×ˢ Set.Iic N)).map Prod.fst

/-- Definitional formula for `ProbabilityTheory.levelSpatialProjN`. -/
lemma levelSpatialProjN_def {X : Type*} [MeasurableSpace X] :
    (levelSpatialProjN : ℝ≥0 → Measure (X × ℝ≥0) → Measure X) =
      fun (N : ℝ≥0) (ξ : Measure (X × ℝ≥0)) ↦
        (N : ℝ≥0∞)⁻¹ • (ξ.restrict (Set.univ ×ˢ Set.Iic N)).map Prod.fst := by
  funext N ξ
  rw [levelSpatialProjN]

/-- Evaluation of `ProbabilityTheory.levelSpatialProjN` on a measurable spatial set $A$. -/
@[simp, grind =]
lemma levelSpatialProjN_apply {X : Type*} [MeasurableSpace X]
    (N : ℝ≥0) (ξ : Measure (X × ℝ≥0)) {A : Set X} (hA : MeasurableSet A) :
    levelSpatialProjN N ξ A = (N : ℝ≥0∞)⁻¹ * ξ (A ×ˢ Set.Iic N) := by
  rw [levelSpatialProjN, smul_apply, smul_eq_mul, Measure.map_apply measurable_fst hA,
    Measure.restrict_apply (measurable_fst hA)]
  have hset : Prod.fst ⁻¹' A ∩ (Set.univ ×ˢ Set.Iic N) = A ×ˢ Set.Iic N := by
    ext ⟨x, u⟩
    simp
  rw [hset]

/-- The finite-level spatial projection of the zero measure is zero. -/
@[simp]
lemma levelSpatialProjN_zero {X : Type*} [MeasurableSpace X] (N : ℝ≥0) :
    levelSpatialProjN N (0 : Measure (X × ℝ≥0)) = 0 := by
  simp [levelSpatialProjN]

/-- The finite-level spatial projection is additive in the counting measure. -/
theorem levelSpatialProjN_add {X : Type*} [MeasurableSpace X]
    (N : ℝ≥0) (ξ η : Measure (X × ℝ≥0)) :
    levelSpatialProjN N (ξ + η) = levelSpatialProjN N ξ + levelSpatialProjN N η := by
  ext A hA
  simp [levelSpatialProjN_apply N _ hA, mul_add]

/-- The finite-level spatial projection of $\delta_{(x, u)}$ with $u \le N$ is $N^{-1} \delta_x$. -/
theorem levelSpatialProjN_dirac_of_le {X : Type*} [MeasurableSpace X]
    (x : X) {u N : ℝ≥0} (hu : u ≤ N) :
    levelSpatialProjN N (Measure.dirac (x, u)) = (N : ℝ≥0∞)⁻¹ • Measure.dirac x := by
  ext A hA
  rw [levelSpatialProjN_apply N _ hA, smul_apply, smul_eq_mul,
    Measure.dirac_apply' (x, u) (hA.prod measurableSet_Iic), Measure.dirac_apply' x hA]
  by_cases hx : x ∈ A
  · have hmem : (x, u) ∈ A ×ˢ Set.Iic N := ⟨hx, hu⟩
    simp [hx, hmem]
  · have hnot : (x, u) ∉ A ×ˢ Set.Iic N := fun h ↦ hx h.1
    simp [hx, hnot]

/-- The finite-level spatial projection of $\delta_{(x, u)}$ with $N < u$ is zero. -/
theorem levelSpatialProjN_dirac_of_lt {X : Type*} [MeasurableSpace X]
    (x : X) {u N : ℝ≥0} (hu : N < u) :
    levelSpatialProjN N (Measure.dirac (x, u)) = 0 := by
  ext A hA
  rw [levelSpatialProjN_apply N _ hA, Measure.dirac_apply' (x, u) (hA.prod measurableSet_Iic)]
  have hnot : (x, u) ∉ A ×ˢ Set.Iic N := fun h ↦ (not_le_of_gt hu) h.2
  simp [hnot]

/-- For $N > 0$, the level-$N$ spatial projection of a bounded-level counting measure is finite. -/
theorem levelSpatialProjN_isFiniteMeasure {X : Type*} [MeasurableSpace X]
    {N : ℝ≥0} {ξ : Measure (X × ℝ≥0)} (hξ : IsBoundedLevelCountingMeasure N ξ) (hN : 0 < N) :
    IsFiniteMeasure (levelSpatialProjN N ξ) := by
  refine ⟨?_⟩
  rw [levelSpatialProjN_apply N ξ MeasurableSet.univ]
  have hN0 : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast hN.ne'
  have hinv_lt : (N : ℝ≥0∞)⁻¹ < ⊤ := ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hN0)
  have hstrip : ξ (Set.univ ×ˢ Set.Iic N) < ⊤ :=
    lt_of_le_of_lt (measure_mono (Set.subset_univ _)) hξ.2.2
  exact ENNReal.mul_lt_top hinv_lt hstrip

/-- A measure $\eta$ on $X$ is the asymptotic spatial projection of $\xi$ on
$X \times \mathbb{R}_{\ge 0}$ if $u_0^{-1} \xi(A \times [0, u_0]) \to \eta(A)$ as
$u_0 \to \infty$ for every measurable set $A \subseteq X$. -/
def HasLevelSpatialProj {X : Type*} [MeasurableSpace X]
    (ξ : Measure (X × ℝ≥0)) (η : Measure X) : Prop :=
  ∀ A : Set X, MeasurableSet A →
    Tendsto (fun u₀ : ℝ≥0 ↦ (u₀ : ℝ≥0∞)⁻¹ * ξ (A ×ˢ Set.Iic u₀)) atTop (𝓝 (η A))

/-- Definitional formula for `ProbabilityTheory.HasLevelSpatialProj`. -/
lemma hasLevelSpatialProj_def {X : Type*} [MeasurableSpace X] :
    (HasLevelSpatialProj : Measure (X × ℝ≥0) → Measure X → Prop) =
      fun ξ η ↦ ∀ A : Set X, MeasurableSet A →
        Tendsto (fun u₀ : ℝ≥0 ↦ (u₀ : ℝ≥0∞)⁻¹ * ξ (A ×ˢ Set.Iic u₀)) atTop (𝓝 (η A)) := by
  funext ξ η
  rw [HasLevelSpatialProj]

/-- Characterization of `ProbabilityTheory.HasLevelSpatialProj`. -/
lemma hasLevelSpatialProj_iff {X : Type*} [MeasurableSpace X]
    {ξ : Measure (X × ℝ≥0)} {η : Measure X} :
    HasLevelSpatialProj ξ η ↔
      ∀ A : Set X, MeasurableSet A →
        Tendsto (fun u₀ : ℝ≥0 ↦ (u₀ : ℝ≥0∞)⁻¹ * ξ (A ×ˢ Set.Iic u₀)) atTop (𝓝 (η A)) := Iff.rfl

/-- The asymptotic spatial projection of a measure on $X \times \mathbb{R}_{\ge 0}$ is unique. -/
theorem HasLevelSpatialProj.unique {X : Type*} [MeasurableSpace X]
    {ξ : Measure (X × ℝ≥0)} {η₁ η₂ : Measure X}
    (h₁ : HasLevelSpatialProj ξ η₁) (h₂ : HasLevelSpatialProj ξ η₂) :
    η₁ = η₂ := by
  ext A hA
  exact tendsto_nhds_unique (h₁ A hA) (h₂ A hA)

/-- The zero measure on $X \times \mathbb{R}_{\ge 0}$ has asymptotic spatial projection $0$. -/
theorem hasLevelSpatialProj_zero {X : Type*} [MeasurableSpace X] :
    HasLevelSpatialProj (0 : Measure (X × ℝ≥0)) 0 := by
  intro A _
  simp

/-- For any measure $\eta$ on $X$, the product measure
$\eta \otimes \mathrm{Leb}_{\mathbb{R}_{\ge 0}}$ has asymptotic spatial projection $\eta$. -/
theorem hasLevelSpatialProj_prod_nnvolume {X : Type*} [MeasurableSpace X]
    (η : Measure X) :
    HasLevelSpatialProj (η.prod TauCeti.nnvolume) η := by
  intro A _
  have hev : ∀ᶠ u₀ : ℝ≥0 in atTop,
      η A = (u₀ : ℝ≥0∞)⁻¹ * (η.prod TauCeti.nnvolume) (A ×ˢ Set.Iic u₀) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with u₀ hu₀
    rw [Measure.prod_prod, TauCeti.nnvolume_Iic]
    have h0 : (u₀ : ℝ≥0∞) ≠ 0 := by exact_mod_cast hu₀.ne'
    have htop : (u₀ : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
    rw [mul_comm (η A), ← mul_assoc, ENNReal.inv_mul_cancel h0 htop, one_mul]
  exact tendsto_const_nhds.congr' hev

/-- The canonical asymptotic spatial projection of a measure $\xi$ on $X \times \mathbb{R}_{\ge 0}$,
returning the unique limiting measure when `HasLevelSpatialProj ξ η` holds and $0$ otherwise. -/
noncomputable def levelSpatialProj {X : Type*} [MeasurableSpace X]
    (ξ : Measure (X × ℝ≥0)) : Measure X :=
  @dite _ (∃ η, HasLevelSpatialProj ξ η) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ 0)

/-- Definitional formula for `ProbabilityTheory.levelSpatialProj`. -/
lemma levelSpatialProj_def {X : Type*} [MeasurableSpace X] :
    (levelSpatialProj : Measure (X × ℝ≥0) → Measure X) =
      fun ξ ↦ @dite _ (∃ η, HasLevelSpatialProj ξ η) (Classical.propDecidable _)
        (fun h ↦ Classical.choose h) (fun _ ↦ 0) := by
  funext ξ
  rw [levelSpatialProj]

/-- If $\xi$ has asymptotic spatial projection $\eta$, then `levelSpatialProj ξ = η`. -/
theorem HasLevelSpatialProj.levelSpatialProj_eq {X : Type*} [MeasurableSpace X]
    {ξ : Measure (X × ℝ≥0)} {η : Measure X} (h : HasLevelSpatialProj ξ η) :
    levelSpatialProj ξ = η := by
  have hex : ∃ μ, HasLevelSpatialProj ξ μ := ⟨η, h⟩
  rw [levelSpatialProj]
  split_ifs
  exact (Classical.choose_spec hex).unique h

/-- The asymptotic spatial projection of the zero measure is zero. -/
@[simp]
lemma levelSpatialProj_zero {X : Type*} [MeasurableSpace X] :
    levelSpatialProj (0 : Measure (X × ℝ≥0)) = 0 :=
  hasLevelSpatialProj_zero.levelSpatialProj_eq

/-- For any measure $\eta$ on $X$, the asymptotic spatial projection of
$\eta \otimes \mathrm{Leb}_{\mathbb{R}_{\ge 0}}$ is $\eta$. -/
theorem levelSpatialProj_prod_nnvolume {X : Type*} [MeasurableSpace X]
    (η : Measure X) :
    levelSpatialProj (η.prod TauCeti.nnvolume) = η :=
  (hasLevelSpatialProj_prod_nnvolume η).levelSpatialProj_eq

end SpatialProjections

/-! ### Conditional uniformity and conditional Poisson Laplace functionals -/

section ConditionalLevelLaws

/-- The finite-level Laplace transform kernel at cutoff $N \in \mathbb{R}$:
$(T_N f)(x) = -N \log \left( N^{-1} \int_0^N e^{-f(x, u)}\,\mathrm{d}u \right)$. -/
noncomputable def levelLaplaceTransformN {X : Type*} (N : ℝ) (f : X → ℝ → ℝ) (x : X) : ℝ :=
  -N * Real.log (N⁻¹ * ∫ u in (0 : ℝ)..N, Real.exp (-f x u))

/-- Definitional formula for `ProbabilityTheory.levelLaplaceTransformN`. -/
lemma levelLaplaceTransformN_def {X : Type*} (N : ℝ) (f : X → ℝ → ℝ) :
    levelLaplaceTransformN N f =
      fun x ↦ -N * Real.log (N⁻¹ * ∫ u in (0 : ℝ)..N, Real.exp (-f x u)) := by
  funext x
  rw [levelLaplaceTransformN]

/-- Pointwise evaluation of `ProbabilityTheory.levelLaplaceTransformN`. -/
@[simp, grind =]
lemma levelLaplaceTransformN_apply {X : Type*} (N : ℝ) (f : X → ℝ → ℝ) (x : X) :
    levelLaplaceTransformN N f x =
      -N * Real.log (N⁻¹ * ∫ u in (0 : ℝ)..N, Real.exp (-f x u)) := by
  rw [levelLaplaceTransformN]

/-- For any $N > 0$, the finite-level Laplace transform of the zero function vanishes. -/
theorem levelLaplaceTransformN_zero_fun {X : Type*} {N : ℝ} (hN : 0 < N) (x : X) :
    levelLaplaceTransformN N (fun _ _ ↦ 0) x = 0 := by
  rw [levelLaplaceTransformN_apply]
  simp [hN.ne']

/-- For any $N > 0$ and constant $c \in \mathbb{R}$, $(T_N c)(x) = N c$. -/
theorem levelLaplaceTransformN_const {X : Type*} {N : ℝ} (hN : 0 < N) (c : ℝ) (x : X) :
    levelLaplaceTransformN N (fun _ _ ↦ c) x = N * c := by
  rw [levelLaplaceTransformN_apply]
  have hne : N ≠ 0 := hN.ne'
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, ← mul_assoc, inv_mul_cancel₀ hne,
    one_mul, Real.log_exp]
  ring

/-- The infinite-level Poisson Laplace transform kernel:
$(T f)(x) = \int_0^\infty (1 - e^{-f(x, u)})\,\mathrm{d}u$. -/
noncomputable def levelLaplaceTransform {X : Type*} (f : X → ℝ → ℝ) (x : X) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), (1 - Real.exp (-f x u))

/-- Definitional formula for `ProbabilityTheory.levelLaplaceTransform`. -/
lemma levelLaplaceTransform_def {X : Type*} (f : X → ℝ → ℝ) :
    levelLaplaceTransform f = fun x ↦ ∫ u in Set.Ioi (0 : ℝ), (1 - Real.exp (-f x u)) := by
  funext x
  rw [levelLaplaceTransform]

/-- Pointwise evaluation of `ProbabilityTheory.levelLaplaceTransform`. -/
@[simp, grind =]
lemma levelLaplaceTransform_apply {X : Type*} (f : X → ℝ → ℝ) (x : X) :
    levelLaplaceTransform f x = ∫ u in Set.Ioi (0 : ℝ), (1 - Real.exp (-f x u)) := by
  rw [levelLaplaceTransform]

/-- The infinite-level Laplace transform of the zero function vanishes identically. -/
lemma levelLaplaceTransform_zero_fun {X : Type*} (x : X) :
    levelLaplaceTransform (fun _ _ ↦ 0) x = 0 := by
  simp [levelLaplaceTransform_apply]

/-- For a nonnegative test function, the infinite-level Laplace transform is nonnegative. -/
theorem levelLaplaceTransform_nonneg {X : Type*} {f : X → ℝ → ℝ} {x : X}
    (hf : ∀ u, 0 ≤ f x u) :
    0 ≤ levelLaplaceTransform f x := by
  rw [levelLaplaceTransform_apply]
  refine setIntegral_nonneg measurableSet_Ioi fun u _ ↦ ?_
  have hle : Real.exp (-f x u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf u))
  linarith

/-- A random counting measure $\xi$ on $X \times \mathbb{R}_{\ge 0}$ has conditionally uniform
levels on $[0, N]$ given a sub-$\sigma$-algebra $\mathcal{F}$ if its conditional Laplace
functional satisfies
$\mathbb{E}[\exp(-\langle f, \xi \rangle) \mid \mathcal{F}] =
\exp(-\langle T_N f, \pi_N(\xi) \rangle)$ almost surely for every continuous, compactly
supported, nonnegative $f : X \times \mathbb{R} \to \mathbb{R}$. -/
def IsConditionallyUniformLevel {X Ω : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {mΩ : MeasurableSpace Ω} (P : Measure Ω) (ℱ : MeasurableSpace Ω) (N : ℝ≥0)
    (ξ : Ω → Measure (X × ℝ≥0)) : Prop :=
  ∀ f : X → ℝ → ℝ,
    Continuous (Function.uncurry f) →
    HasCompactSupport (Function.uncurry f) →
    (∀ x u, 0 ≤ f x u) →
    P[fun ω ↦ Real.exp (-∫ p, f p.1 (p.2 : ℝ) ∂(ξ ω)) | ℱ] =ᵐ[P]
      fun ω ↦ Real.exp (-∫ x, levelLaplaceTransformN (N : ℝ) f x ∂(levelSpatialProjN N (ξ ω)))

/-- Definitional formula for `ProbabilityTheory.IsConditionallyUniformLevel`. -/
lemma isConditionallyUniformLevel_def {X Ω : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {mΩ : MeasurableSpace Ω} (P : Measure Ω) (ℱ : MeasurableSpace Ω) (N : ℝ≥0) :
    (IsConditionallyUniformLevel P ℱ N : (Ω → Measure (X × ℝ≥0)) → Prop) =
      fun ξ ↦ ∀ f : X → ℝ → ℝ,
        Continuous (Function.uncurry f) →
        HasCompactSupport (Function.uncurry f) →
        (∀ x u, 0 ≤ f x u) →
        P[fun ω ↦ Real.exp (-∫ p, f p.1 (p.2 : ℝ) ∂(ξ ω)) | ℱ] =ᵐ[P]
          fun ω ↦ Real.exp
            (-∫ x, levelLaplaceTransformN (N : ℝ) f x ∂(levelSpatialProjN N (ξ ω))) := by
  funext ξ
  rw [IsConditionallyUniformLevel]

/-- Characterization of `ProbabilityTheory.IsConditionallyUniformLevel`. -/
lemma isConditionallyUniformLevel_iff {X Ω : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : MeasurableSpace Ω} {N : ℝ≥0}
    {ξ : Ω → Measure (X × ℝ≥0)} :
    IsConditionallyUniformLevel P ℱ N ξ ↔
      ∀ f : X → ℝ → ℝ,
        Continuous (Function.uncurry f) →
        HasCompactSupport (Function.uncurry f) →
        (∀ x u, 0 ≤ f x u) →
        P[fun ω ↦ Real.exp (-∫ p, f p.1 (p.2 : ℝ) ∂(ξ ω)) | ℱ] =ᵐ[P]
          fun ω ↦ Real.exp
            (-∫ x, levelLaplaceTransformN (N : ℝ) f x ∂(levelSpatialProjN N (ξ ω))) := Iff.rfl

/-- The identically zero random measure has conditionally uniform levels for any
sub-$\sigma$-algebra $\mathcal{F} \le m_\Omega$ on a finite measure space. -/
theorem isConditionallyUniformLevel_zero {X Ω : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : MeasurableSpace Ω} (hℱ : ℱ ≤ mΩ) (N : ℝ≥0) :
    IsConditionallyUniformLevel P ℱ N (fun _ ↦ (0 : Measure (X × ℝ≥0))) := by
  intro f _ _ _
  simp only [integral_zero_measure, neg_zero, Real.exp_zero, levelSpatialProjN_zero]
  rw [condExp_const hℱ (1 : ℝ)]

/-- A random counting measure $\xi$ on $X \times \mathbb{R}_{\ge 0}$ is conditionally Poisson with
spatial intensity $\eta$ given $\mathcal{F}$ if $\eta$ is almost surely the asymptotic spatial
projection of $\xi$ and
$\mathbb{E}[\exp(-\langle f, \xi \rangle) \mid \mathcal{F}] =
\exp(-\langle T f, \eta \rangle)$ almost surely for all continuous, compactly supported,
nonnegative $f : X \times \mathbb{R} \to \mathbb{R}$. -/
def IsConditionallyPoissonLevel {X Ω : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {mΩ : MeasurableSpace Ω} (P : Measure Ω) (ℱ : MeasurableSpace Ω)
    (ξ : Ω → Measure (X × ℝ≥0)) (η : Ω → Measure X) : Prop :=
  (∀ᵐ ω ∂P, HasLevelSpatialProj (ξ ω) (η ω)) ∧
    ∀ f : X → ℝ → ℝ,
      Continuous (Function.uncurry f) →
      HasCompactSupport (Function.uncurry f) →
      (∀ x u, 0 ≤ f x u) →
      P[fun ω ↦ Real.exp (-∫ p, f p.1 (p.2 : ℝ) ∂(ξ ω)) | ℱ] =ᵐ[P]
        fun ω ↦ Real.exp (-∫ x, levelLaplaceTransform f x ∂(η ω))

/-- Definitional formula for `ProbabilityTheory.IsConditionallyPoissonLevel`. -/
lemma isConditionallyPoissonLevel_def {X Ω : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {mΩ : MeasurableSpace Ω} (P : Measure Ω) (ℱ : MeasurableSpace Ω) :
    (IsConditionallyPoissonLevel P ℱ :
      (Ω → Measure (X × ℝ≥0)) → (Ω → Measure X) → Prop) =
      fun ξ η ↦
        (∀ᵐ ω ∂P, HasLevelSpatialProj (ξ ω) (η ω)) ∧
          ∀ f : X → ℝ → ℝ,
            Continuous (Function.uncurry f) →
            HasCompactSupport (Function.uncurry f) →
            (∀ x u, 0 ≤ f x u) →
            P[fun ω ↦ Real.exp (-∫ p, f p.1 (p.2 : ℝ) ∂(ξ ω)) | ℱ] =ᵐ[P]
              fun ω ↦ Real.exp (-∫ x, levelLaplaceTransform f x ∂(η ω)) := by
  funext ξ η
  rw [IsConditionallyPoissonLevel]

/-- Characterization of `ProbabilityTheory.IsConditionallyPoissonLevel`. -/
lemma isConditionallyPoissonLevel_iff {X Ω : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : MeasurableSpace Ω}
    {ξ : Ω → Measure (X × ℝ≥0)} {η : Ω → Measure X} :
    IsConditionallyPoissonLevel P ℱ ξ η ↔
      (∀ᵐ ω ∂P, HasLevelSpatialProj (ξ ω) (η ω)) ∧
        ∀ f : X → ℝ → ℝ,
          Continuous (Function.uncurry f) →
          HasCompactSupport (Function.uncurry f) →
          (∀ x u, 0 ≤ f x u) →
          P[fun ω ↦ Real.exp (-∫ p, f p.1 (p.2 : ℝ) ∂(ξ ω)) | ℱ] =ᵐ[P]
            fun ω ↦ Real.exp (-∫ x, levelLaplaceTransform f x ∂(η ω)) := Iff.rfl

/-- For a conditionally Poisson level random measure, the asymptotic spatial projection coincides
almost surely with the spatial intensity $\eta$. -/
theorem IsConditionallyPoissonLevel.ae_levelSpatialProj_eq {X Ω : Type*}
    [TopologicalSpace X] [MeasurableSpace X] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : MeasurableSpace Ω}
    {ξ : Ω → Measure (X × ℝ≥0)} {η : Ω → Measure X}
    (h : IsConditionallyPoissonLevel P ℱ ξ η) :
    ∀ᵐ ω ∂P, levelSpatialProj (ξ ω) = η ω :=
  h.1.mono fun _ hω ↦ hω.levelSpatialProj_eq

/-- The identically zero random measure is conditionally Poisson with zero spatial intensity on any
finite measure space. -/
theorem isConditionallyPoissonLevel_zero {X Ω : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : MeasurableSpace Ω} (hℱ : ℱ ≤ mΩ) :
    IsConditionallyPoissonLevel P ℱ (fun _ ↦ (0 : Measure (X × ℝ≥0))) (fun _ ↦ (0 : Measure X))
      := by
  refine ⟨Eventually.of_forall fun _ ↦ hasLevelSpatialProj_zero, ?_⟩
  intro f _ _ _
  simp only [integral_zero_measure, neg_zero, Real.exp_zero]
  rw [condExp_const hℱ (1 : ℝ)]

end ConditionalLevelLaws

/-! ### Product test functions and level test kernels -/

section ProductTestFunctions

/-- The multiplicative test functional on space–level counting measures:
$F_g(\xi) = \exp\bigl(\int_{X \times \mathbb{R}_{\ge 0}} \log g(x, u)\,\xi(\mathrm{d}x,
\mathrm{d}u)\bigr)$ when $g > 0$ $\xi$-a.e. and $\log g \in L^1(\xi)$, and $0$ otherwise. -/
noncomputable def levelProdTestFun {X : Type*} [MeasurableSpace X]
    (g : X → ℝ → ℝ) (ξ : Measure (X × ℝ≥0)) : ℝ := by
  classical
  exact if ξ {p : X × ℝ≥0 | g p.1 (p.2 : ℝ) ≤ 0} = 0 ∧
      Integrable (fun p : X × ℝ≥0 ↦ Real.log (g p.1 (p.2 : ℝ))) ξ then
    Real.exp (∫ p, Real.log (g p.1 (p.2 : ℝ)) ∂ξ)
  else 0

/-- Definitional formula for `ProbabilityTheory.levelProdTestFun`. -/
lemma levelProdTestFun_def {X : Type*} [MeasurableSpace X] :
    (levelProdTestFun : (X → ℝ → ℝ) → Measure (X × ℝ≥0) → ℝ) =
      fun g ξ ↦ by
        classical
        exact if ξ {p : X × ℝ≥0 | g p.1 (p.2 : ℝ) ≤ 0} = 0 ∧
            Integrable (fun p : X × ℝ≥0 ↦ Real.log (g p.1 (p.2 : ℝ))) ξ then
          Real.exp (∫ p, Real.log (g p.1 (p.2 : ℝ)) ∂ξ)
        else 0 := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.levelProdTestFun`. -/
@[simp, grind =]
lemma levelProdTestFun_apply {X : Type*} [MeasurableSpace X]
    (g : X → ℝ → ℝ) (ξ : Measure (X × ℝ≥0)) :
    levelProdTestFun g ξ = by
      classical
      exact if ξ {p : X × ℝ≥0 | g p.1 (p.2 : ℝ) ≤ 0} = 0 ∧
          Integrable (fun p : X × ℝ≥0 ↦ Real.log (g p.1 (p.2 : ℝ))) ξ then
        Real.exp (∫ p, Real.log (g p.1 (p.2 : ℝ)) ∂ξ)
      else 0 := by
  rfl

/-- Relation between `levelProdTestFun` and the linear measure pairing `measurePairing`. -/
theorem levelProdTestFun_eq_exp_measurePairing {X : Type*} [MeasurableSpace X]
    (g : X → ℝ → ℝ) (ξ : Measure (X × ℝ≥0))
    (hpos : ξ {p : X × ℝ≥0 | g p.1 (p.2 : ℝ) ≤ 0} = 0)
    (hint : Integrable (fun p : X × ℝ≥0 ↦ Real.log (g p.1 (p.2 : ℝ))) ξ) :
    levelProdTestFun g ξ =
      Real.exp (measurePairing (fun p : X × ℝ≥0 ↦ Real.log (g p.1 (p.2 : ℝ))) ξ) := by
  classical
  rw [levelProdTestFun_apply, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hpos, hint⟩ h),
    measurePairing_apply]

/-- The product test functional evaluated on the zero measure equals $1$. -/
lemma levelProdTestFun_zero_measure {X : Type*} [MeasurableSpace X] (g : X → ℝ → ℝ) :
    levelProdTestFun g (0 : Measure (X × ℝ≥0)) = 1 := by
  simp [levelProdTestFun_apply]

/-- The product test functional for the constant-one kernel equals $1$ on every measure. -/
lemma levelProdTestFun_const_one {X : Type*} [MeasurableSpace X] (ξ : Measure (X × ℝ≥0)) :
    levelProdTestFun (fun _ _ ↦ 1) ξ = 1 := by
  have hset : {p : X × ℝ≥0 | (1 : ℝ) ≤ 0} = ∅ := by
    ext p
    simp
  rw [levelProdTestFun_apply, hset, measure_empty]
  simp

/-- The product test functional is everywhere nonnegative. -/
theorem levelProdTestFun_nonneg {X : Type*} [MeasurableSpace X]
    (g : X → ℝ → ℝ) (ξ : Measure (X × ℝ≥0)) :
    0 ≤ levelProdTestFun g ξ := by
  rw [levelProdTestFun_apply]
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

/-- The product test functional is strictly positive whenever $g > 0$ $\xi$-a.e. and
$\log g \in L^1(\xi)$. -/
theorem levelProdTestFun_pos_of_integrable {X : Type*} [MeasurableSpace X]
    {g : X → ℝ → ℝ} {ξ : Measure (X × ℝ≥0)}
    (hpos : ξ {p : X × ℝ≥0 | g p.1 (p.2 : ℝ) ≤ 0} = 0)
    (hint : Integrable (fun p : X × ℝ≥0 ↦ Real.log (g p.1 (p.2 : ℝ))) ξ) :
    0 < levelProdTestFun g ξ := by
  classical
  rw [levelProdTestFun_apply, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hpos, hint⟩ h)]
  exact Real.exp_pos _

/-- The product test functional vanishes whenever the nonpositive locus $\{g \le 0\}$ has
nonzero $\xi$-measure. -/
theorem levelProdTestFun_eq_zero_of_measure_nonpos_ne_zero {X : Type*} [MeasurableSpace X]
    {g : X → ℝ → ℝ} {ξ : Measure (X × ℝ≥0)}
    (h : ξ {p : X × ℝ≥0 | g p.1 (p.2 : ℝ) ≤ 0} ≠ 0) :
    levelProdTestFun g ξ = 0 := by
  classical
  rw [levelProdTestFun_apply, ite_eq_right_iff.mpr (fun hc ↦ absurd hc.1 h)]

/-- On a Dirac atom $\delta_{(x, u)}$ where $g(x, u) = 0$, the product test functional
vanishes. -/
theorem levelProdTestFun_dirac_zero {X : Type*} [MeasurableSpace X]
    {g : X → ℝ → ℝ} {x : X} {u : ℝ≥0} (hg : g x (u : ℝ) = 0) :
    levelProdTestFun g (Measure.dirac (x, u)) = 0 := by
  apply levelProdTestFun_eq_zero_of_measure_nonpos_ne_zero
  have hmem : (x, u) ∈ {p : X × ℝ≥0 | g p.1 (p.2 : ℝ) ≤ 0} := by
    simp [hg]
  rw [Measure.dirac_apply_of_mem hmem]
  exact one_ne_zero

/-- On a Dirac atom $\delta_{(x, u)}$ where $g(x, u) \ge 0$, the product test functional
evaluates to $g(x, u)$. -/
theorem levelProdTestFun_dirac {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {g : X → ℝ → ℝ} {x : X} {u : ℝ≥0} (hg : 0 ≤ g x (u : ℝ)) :
    levelProdTestFun g (Measure.dirac (x, u)) = g x (u : ℝ) := by
  rcases eq_or_lt_of_le hg with hg0 | hgpos
  · rw [← hg0]
    exact levelProdTestFun_dirac_zero hg0.symm
  · classical
    have hnot : (x, u) ∉ {p : X × ℝ≥0 | g p.1 (p.2 : ℝ) ≤ 0} := by
      simp [not_le.mpr hgpos]
    have h0 : Measure.dirac (x, u) {p : X × ℝ≥0 | g p.1 (p.2 : ℝ) ≤ 0} = 0 := by
      rw [Measure.dirac_apply, Set.indicator_of_notMem hnot]
    have hint : Integrable (fun p : X × ℝ≥0 ↦ Real.log (g p.1 (p.2 : ℝ)))
        (Measure.dirac (x, u)) :=
      integrable_dirac (by simp)
    rw [levelProdTestFun_apply, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨h0, hint⟩ h),
      integral_dirac, Real.exp_log hgpos]

/-- Multiplicativity of `levelProdTestFun` on sums of measures when $g > 0$ almost everywhere
and $\log g$ is integrable. -/
theorem levelProdTestFun_add {X : Type*} [MeasurableSpace X]
    {g : X → ℝ → ℝ} {ξ η : Measure (X × ℝ≥0)}
    (hξ0 : ξ {p : X × ℝ≥0 | g p.1 (p.2 : ℝ) ≤ 0} = 0)
    (hη0 : η {p : X × ℝ≥0 | g p.1 (p.2 : ℝ) ≤ 0} = 0)
    (hξ : Integrable (fun p : X × ℝ≥0 ↦ Real.log (g p.1 (p.2 : ℝ))) ξ)
    (hη : Integrable (fun p : X × ℝ≥0 ↦ Real.log (g p.1 (p.2 : ℝ))) η) :
    levelProdTestFun g (ξ + η) = levelProdTestFun g ξ * levelProdTestFun g η := by
  classical
  have hsum0 : (ξ + η) {p : X × ℝ≥0 | g p.1 (p.2 : ℝ) ≤ 0} = 0 := by
    rw [add_apply, hξ0, hη0, zero_add]
  have hsum : Integrable (fun p : X × ℝ≥0 ↦ Real.log (g p.1 (p.2 : ℝ))) (ξ + η) :=
    hξ.add_measure hη
  rw [levelProdTestFun_apply, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hsum0, hsum⟩ h),
    levelProdTestFun_apply, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hξ0, hξ⟩ h),
    levelProdTestFun_apply, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hη0, hη⟩ h),
    integral_add_measure hξ hη, Real.exp_add]

/-- The leave-one-out multiplicative product test functional obtained by removing one Dirac atom
$\delta_p$ from $\xi$: $F_g(\xi - \delta_p)$. -/
noncomputable def levelProdLeaveOneOut {X : Type*} [MeasurableSpace X]
    (g : X → ℝ → ℝ) (ξ : Measure (X × ℝ≥0)) (p : X × ℝ≥0) : ℝ :=
  levelProdTestFun g (ξ - Measure.dirac p)

/-- Definitional formula for `ProbabilityTheory.levelProdLeaveOneOut`. -/
lemma levelProdLeaveOneOut_def {X : Type*} [MeasurableSpace X] :
    (levelProdLeaveOneOut : (X → ℝ → ℝ) → Measure (X × ℝ≥0) → X × ℝ≥0 → ℝ) =
      fun g ξ p ↦ levelProdTestFun g (ξ - Measure.dirac p) := by
  funext g ξ p
  rw [levelProdLeaveOneOut]

/-- Pointwise evaluation of `ProbabilityTheory.levelProdLeaveOneOut`. -/
@[simp, grind =]
lemma levelProdLeaveOneOut_apply {X : Type*} [MeasurableSpace X]
    (g : X → ℝ → ℝ) (ξ : Measure (X × ℝ≥0)) (p : X × ℝ≥0) :
    levelProdLeaveOneOut g ξ p = levelProdTestFun g (ξ - Measure.dirac p) := by
  rw [levelProdLeaveOneOut]

/-- The leave-one-out product functional evaluated on the zero measure equals $1$. -/
lemma levelProdLeaveOneOut_zero_measure {X : Type*} [MeasurableSpace X]
    (g : X → ℝ → ℝ) (p : X × ℝ≥0) :
    levelProdLeaveOneOut g (0 : Measure (X × ℝ≥0)) p = 1 := by
  rw [levelProdLeaveOneOut_apply, Measure.zero_sub, levelProdTestFun_zero_measure]

/-- The leave-one-out product functional for the constant-one kernel equals $1$. -/
lemma levelProdLeaveOneOut_const_one {X : Type*} [MeasurableSpace X]
    (ξ : Measure (X × ℝ≥0)) (p : X × ℝ≥0) :
    levelProdLeaveOneOut (fun _ _ ↦ 1) ξ p = 1 := by
  rw [levelProdLeaveOneOut_apply, levelProdTestFun_const_one]

/-- Evaluating the leave-one-out functional of a single Dirac atom $\delta_p$ at $p$ equals $1$. -/
lemma levelProdLeaveOneOut_dirac_self {X : Type*} [MeasurableSpace X]
    (g : X → ℝ → ℝ) (p : X × ℝ≥0) :
    levelProdLeaveOneOut g (Measure.dirac p) p = 1 := by
  rw [levelProdLeaveOneOut_apply, Measure.sub_self, levelProdTestFun_zero_measure]

/-- Adding and removing the same Dirac atom $\delta_p$ recovers `levelProdTestFun`. -/
theorem levelProdLeaveOneOut_add_dirac {X : Type*} [MeasurableSpace X]
    (g : X → ℝ → ℝ) (ξ : Measure (X × ℝ≥0)) (p : X × ℝ≥0) :
    levelProdLeaveOneOut g (ξ + Measure.dirac p) p = levelProdTestFun g ξ := by
  rw [levelProdLeaveOneOut_apply, Measure.add_sub_cancel]

/-- Removing a Dirac atom $\delta_p \le \xi$ factors out $g(p)$, including when $g(p) = 0$. -/
theorem levelProdLeaveOneOut_mul_eq {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {g : X → ℝ → ℝ} {ξ : Measure (X × ℝ≥0)} {p : X × ℝ≥0}
    (hsub : Measure.dirac p ≤ ξ)
    (hg : 0 ≤ g p.1 (p.2 : ℝ))
    (h0 : (ξ - Measure.dirac p) {q : X × ℝ≥0 | g q.1 (q.2 : ℝ) ≤ 0} = 0)
    (hint : Integrable (fun q : X × ℝ≥0 ↦ Real.log (g q.1 (q.2 : ℝ))) (ξ - Measure.dirac p)) :
    levelProdLeaveOneOut g ξ p * g p.1 (p.2 : ℝ) = levelProdTestFun g ξ := by
  rcases eq_or_lt_of_le hg with hg0 | hgpos
  · rw [← hg0, mul_zero]
    symm
    apply levelProdTestFun_eq_zero_of_measure_nonpos_ne_zero
    have hmem : p ∈ {q : X × ℝ≥0 | g q.1 (q.2 : ℝ) ≤ 0} := by
      simp [← hg0]
    have hle : (1 : ℝ≥0∞) ≤ ξ {q : X × ℝ≥0 | g q.1 (q.2 : ℝ) ≤ 0} := by
      calc (1 : ℝ≥0∞)
          = Measure.dirac p {q : X × ℝ≥0 | g q.1 (q.2 : ℝ) ≤ 0} :=
            (Measure.dirac_apply_of_mem hmem).symm
        _ ≤ ξ {q : X × ℝ≥0 | g q.1 (q.2 : ℝ) ≤ 0} :=
            Measure.le_iff'.mp hsub _
    exact ne_of_gt (lt_of_lt_of_le zero_lt_one hle)
  · have hnot : p ∉ {q : X × ℝ≥0 | g q.1 (q.2 : ℝ) ≤ 0} := by
      simp [not_le.mpr hgpos]
    have hp0 : Measure.dirac p {q : X × ℝ≥0 | g q.1 (q.2 : ℝ) ≤ 0} = 0 := by
      rw [Measure.dirac_apply, Set.indicator_of_notMem hnot]
    have hpint : Integrable (fun q : X × ℝ≥0 ↦ Real.log (g q.1 (q.2 : ℝ)))
        (Measure.dirac p) :=
      integrable_dirac (by simp)
    rw [levelProdLeaveOneOut_apply, ← levelProdTestFun_dirac hg,
      ← levelProdTestFun_add h0 hp0 hint hpint, Measure.sub_add_cancel_of_le hsub]

/-- A test kernel $g : X \times \mathbb{R} \to [0, 1]$ for multiplicative functionals is smooth in
the spatial coordinate, differentiable in the level coordinate, and identically equal to $1$ above
some finite cutoff level $u_0$. -/
def IsLevelTestKernel {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (g : X → ℝ → ℝ) : Prop :=
  (∀ x u, 0 ≤ g x u ∧ g x u ≤ 1) ∧
    (∀ u, ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ g x u)) ∧
    (∀ x, Differentiable ℝ (fun u ↦ g x u)) ∧
    ∃ u₀ : ℝ, ∀ x u, u₀ < u → g x u = 1

/-- Definitional formula for `ProbabilityTheory.IsLevelTestKernel`. -/
lemma isLevelTestKernel_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    (IsLevelTestKernel : (X → ℝ → ℝ) → Prop) =
      fun g ↦
        (∀ x u, 0 ≤ g x u ∧ g x u ≤ 1) ∧
          (∀ u, ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ g x u)) ∧
          (∀ x, Differentiable ℝ (fun u ↦ g x u)) ∧
          ∃ u₀ : ℝ, ∀ x u, u₀ < u → g x u = 1 := by
  funext g
  rw [IsLevelTestKernel]

/-- Characterization of `ProbabilityTheory.IsLevelTestKernel`. -/
lemma isLevelTestKernel_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : X → ℝ → ℝ} :
    IsLevelTestKernel g ↔
      (∀ x u, 0 ≤ g x u ∧ g x u ≤ 1) ∧
        (∀ u, ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ g x u)) ∧
        (∀ x, Differentiable ℝ (fun u ↦ g x u)) ∧
        ∃ u₀ : ℝ, ∀ x u, u₀ < u → g x u = 1 := Iff.rfl

/-- The constant-one function is a valid level test kernel. -/
theorem isLevelTestKernel_const_one {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    IsLevelTestKernel (fun (_ : X) (_ : ℝ) ↦ (1 : ℝ)) :=
  ⟨fun _ _ ↦ ⟨zero_le_one, le_rfl⟩,
    fun _ ↦ contDiff_const,
    fun _ ↦ differentiable_const 1,
    ⟨0, fun _ _ _ ↦ rfl⟩⟩

/-- The identically zero function is not a level test kernel on a nonempty space. -/
theorem not_isLevelTestKernel_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    ¬ IsLevelTestKernel (fun (_ : X) (_ : ℝ) ↦ (0 : ℝ)) := by
  rintro ⟨_, _, _, ⟨u₀, hu₀⟩⟩
  have h := hu₀ 0 (u₀ + 1) (lt_add_one u₀)
  norm_num at h

end ProductTestFunctions

end ProbabilityTheory
