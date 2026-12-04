module

public import PaperLib.Probability.Possibility.Distribution
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Measure.Real

import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.Linarith

/-!
# Normalized Capacities, Continuity Predicates, and Submodular Examples

This module develops normalized capacities on measurable spaces, continuity from below and above,
subadditivity and submodularity (two-alternating) typeclasses, completely maxitive possibility
measures, and canonical instances from probability measures, concave distortions, and point
possibility distributions, all proved in Lean with standard Lean axioms.

## Main declarations

* `ProbabilityTheory.IsCapacity`, `ProbabilityTheory.IsSubadditiveCapacity`,
  `ProbabilityTheory.IsSubmodularCapacity`: typeclasses for normalized capacities, subadditive
  capacities, and submodular (two-alternating) capacities.
* `ProbabilityTheory.IsLowerContinuousCapacity`, `ProbabilityTheory.IsUpperContinuousCapacity`:
  continuity from below and from above along monotone sequences of measurable sets.
* `ProbabilityTheory.isSubmodularCapacity_measureReal`,
  `ProbabilityTheory.isLowerContinuousCapacity_measureReal`,
  `ProbabilityTheory.isUpperContinuousCapacity_measureReal`: probability measure instances.
* `ProbabilityTheory.isCapacity_comp_measureReal`,
  `ProbabilityTheory.isSubmodularCapacity_comp_measureReal`: monotone and concave-monotone
  distortions of probability measures.
* `ProbabilityTheory.IsMaxitivePossibilityMeasure`,
  `ProbabilityTheory.isMaxitivePossibilityMeasure_possSetReal`: completely maxitive possibility
  measures, their submodular capacity instance, and point-profile generation.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace ProbabilityTheory

section CapacityClasses

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A normalized capacity on a measurable space `(Ω, ℱ)` is a set function `μ : Set Ω → ℝ`
vanishing on `∅`, normalized by `μ Set.univ = 1`, and monotone on measurable sets. -/
class IsCapacity (μ : Set Ω → ℝ) : Prop where
  /-- Empty event has capacity `0`. -/
  map_empty : μ ∅ = 0
  /-- Full space has capacity `1`. -/
  map_univ : μ Set.univ = 1
  /-- Monotonicity on measurable sets. -/
  mono : ∀ ⦃A B : Set Ω⦄, MeasurableSet A → MeasurableSet B → A ⊆ B → μ A ≤ μ B

/-- Unfolding characterization of `ProbabilityTheory.IsCapacity`. -/
theorem isCapacity_def (μ : Set Ω → ℝ) :
    IsCapacity μ ↔ μ ∅ = 0 ∧ μ Set.univ = 1 ∧
      ∀ ⦃A B : Set Ω⦄, MeasurableSet A → MeasurableSet B → A ⊆ B → μ A ≤ μ B :=
  ⟨fun h ↦ ⟨h.map_empty, h.map_univ, h.mono⟩, fun ⟨h0, h1, hm⟩ ↦ ⟨h0, h1, hm⟩⟩

/-- Logical characterization of `ProbabilityTheory.IsCapacity`. -/
@[simp, grind =] theorem isCapacity_iff {μ : Set Ω → ℝ} :
    IsCapacity μ ↔ μ ∅ = 0 ∧ μ Set.univ = 1 ∧
      ∀ ⦃A B : Set Ω⦄, MeasurableSet A → MeasurableSet B → A ⊆ B → μ A ≤ μ B :=
  isCapacity_def μ

namespace IsCapacity

/-- Every measurable event has nonnegative capacity. -/
theorem nonneg {μ : Set Ω → ℝ} (hμ : IsCapacity μ) {A : Set Ω} (hA : MeasurableSet A) :
    0 ≤ μ A := by
  rw [← hμ.map_empty]
  exact hμ.mono MeasurableSet.empty hA (Set.empty_subset A)

/-- Every measurable event has capacity at most `1`. -/
theorem le_one {μ : Set Ω → ℝ} (hμ : IsCapacity μ) {A : Set Ω} (hA : MeasurableSet A) :
    μ A ≤ 1 := by
  rw [← hμ.map_univ]
  exact hμ.mono hA MeasurableSet.univ (Set.subset_univ A)

/-- Every measurable event has capacity in `Set.Icc 0 1`. -/
theorem mem_Icc {μ : Set Ω → ℝ} (hμ : IsCapacity μ) {A : Set Ω} (hA : MeasurableSet A) :
    μ A ∈ Set.Icc 0 1 :=
  ⟨hμ.nonneg hA, hμ.le_one hA⟩

/-- A carrier admitting a normalized capacity is nonempty. -/
theorem nonempty {μ : Set Ω → ℝ} (hμ : IsCapacity μ) : Nonempty Ω := by
  by_contra h
  have huniv : (Set.univ : Set Ω) = ∅ := Set.univ_eq_empty_iff.mpr (not_nonempty_iff.mp h)
  exact one_ne_zero (by rw [← hμ.map_univ, huniv, hμ.map_empty])

end IsCapacity

/-- A subadditive normalized capacity satisfies `μ (A ∪ B) ≤ μ A + μ B` on measurable sets. -/
class IsSubadditiveCapacity (μ : Set Ω → ℝ) : Prop extends IsCapacity μ where
  /-- Binary union subadditivity on measurable sets. -/
  union_le : ∀ ⦃A B : Set Ω⦄, MeasurableSet A → MeasurableSet B → μ (A ∪ B) ≤ μ A + μ B

/-- Unfolding characterization of `ProbabilityTheory.IsSubadditiveCapacity`. -/
theorem isSubadditiveCapacity_def (μ : Set Ω → ℝ) :
    IsSubadditiveCapacity μ ↔ IsCapacity μ ∧
      ∀ ⦃A B : Set Ω⦄, MeasurableSet A → MeasurableSet B → μ (A ∪ B) ≤ μ A + μ B :=
  ⟨fun h ↦ ⟨h.toIsCapacity, h.union_le⟩, fun ⟨_, hu⟩ ↦ ⟨hu⟩⟩

/-- Logical characterization of `ProbabilityTheory.IsSubadditiveCapacity`. -/
@[simp, grind =] theorem isSubadditiveCapacity_iff {μ : Set Ω → ℝ} :
    IsSubadditiveCapacity μ ↔ IsCapacity μ ∧
      ∀ ⦃A B : Set Ω⦄, MeasurableSet A → MeasurableSet B → μ (A ∪ B) ≤ μ A + μ B :=
  isSubadditiveCapacity_def μ

/-- Finite-union subadditivity for a subadditive capacity. -/
theorem IsSubadditiveCapacity.biUnion_finset_le {ι : Type*} {μ : Set Ω → ℝ}
    (hμ : IsSubadditiveCapacity μ) (s : Finset ι) (A : ι → Set Ω)
    (hA : ∀ i ∈ s, MeasurableSet (A i)) :
    μ (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, μ (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hμ.map_empty]
  | @insert j t hjt ih =>
    have hj : MeasurableSet (A j) := hA j (Finset.mem_insert_self j t)
    have ht : ∀ i ∈ t, MeasurableSet (A i) := fun i hi ↦ hA i (Finset.mem_insert_of_mem hi)
    have hUt : MeasurableSet (⋃ i ∈ t, A i) := Finset.measurableSet_biUnion t fun i hi ↦ ht i hi
    rw [Finset.set_biUnion_insert, Finset.sum_insert hjt]
    exact (hμ.union_le hj hUt).trans (add_le_add_right (ih ht) _)

/-- A submodular (two-alternating) normalized capacity satisfies
`μ (A ∪ B) + μ (A ∩ B) ≤ μ A + μ B` on measurable sets. -/
class IsSubmodularCapacity (μ : Set Ω → ℝ) : Prop extends IsCapacity μ where
  /-- Submodularity inequality on measurable sets. -/
  union_add_inter_le :
    ∀ ⦃A B : Set Ω⦄, MeasurableSet A → MeasurableSet B → μ (A ∪ B) + μ (A ∩ B) ≤ μ A + μ B

/-- Unfolding characterization of `ProbabilityTheory.IsSubmodularCapacity`. -/
theorem isSubmodularCapacity_def (μ : Set Ω → ℝ) :
    IsSubmodularCapacity μ ↔ IsCapacity μ ∧
      ∀ ⦃A B : Set Ω⦄, MeasurableSet A → MeasurableSet B → μ (A ∪ B) + μ (A ∩ B) ≤ μ A + μ B :=
  ⟨fun h ↦ ⟨h.toIsCapacity, h.union_add_inter_le⟩, fun ⟨_, hs⟩ ↦ ⟨hs⟩⟩

/-- Logical characterization of `ProbabilityTheory.IsSubmodularCapacity`. -/
@[simp, grind =] theorem isSubmodularCapacity_iff {μ : Set Ω → ℝ} :
    IsSubmodularCapacity μ ↔ IsCapacity μ ∧
      ∀ ⦃A B : Set Ω⦄, MeasurableSet A → MeasurableSet B → μ (A ∪ B) + μ (A ∩ B) ≤ μ A + μ B :=
  isSubmodularCapacity_def μ

/-- Every submodular normalized capacity is subadditive. -/
instance IsSubmodularCapacity.toIsSubadditiveCapacity (μ : Set Ω → ℝ)
    [hμ : IsSubmodularCapacity μ] : IsSubadditiveCapacity μ where
  toIsCapacity := hμ.toIsCapacity
  union_le A B hA hB := by
    linarith [hμ.union_add_inter_le hA hB, hμ.nonneg (hA.inter hB)]

/-- Lower continuity (continuity from below) of a set function along increasing sequences of
measurable sets. -/
def IsLowerContinuousCapacity (μ : Set Ω → ℝ) : Prop :=
  ∀ ⦃A : ℕ → Set Ω⦄, (∀ n, MeasurableSet (A n)) → Monotone A →
    Tendsto (fun n ↦ μ (A n)) atTop (𝓝 (μ (⋃ n, A n)))

/-- Unfolding characterization of `ProbabilityTheory.IsLowerContinuousCapacity`. -/
theorem isLowerContinuousCapacity_def (μ : Set Ω → ℝ) :
    IsLowerContinuousCapacity μ ↔ ∀ ⦃A : ℕ → Set Ω⦄, (∀ n, MeasurableSet (A n)) → Monotone A →
      Tendsto (fun n ↦ μ (A n)) atTop (𝓝 (μ (⋃ n, A n))) :=
  Iff.rfl

/-- Logical characterization of `ProbabilityTheory.IsLowerContinuousCapacity`. -/
@[simp, grind =] theorem isLowerContinuousCapacity_iff {μ : Set Ω → ℝ} :
    IsLowerContinuousCapacity μ ↔ ∀ ⦃A : ℕ → Set Ω⦄, (∀ n, MeasurableSet (A n)) → Monotone A →
      Tendsto (fun n ↦ μ (A n)) atTop (𝓝 (μ (⋃ n, A n))) :=
  Iff.rfl

/-- Upper continuity (continuity from above) of a set function along decreasing sequences of
measurable sets. -/
def IsUpperContinuousCapacity (μ : Set Ω → ℝ) : Prop :=
  ∀ ⦃A : ℕ → Set Ω⦄, (∀ n, MeasurableSet (A n)) → Antitone A →
    Tendsto (fun n ↦ μ (A n)) atTop (𝓝 (μ (⋂ n, A n)))

/-- Unfolding characterization of `ProbabilityTheory.IsUpperContinuousCapacity`. -/
theorem isUpperContinuousCapacity_def (μ : Set Ω → ℝ) :
    IsUpperContinuousCapacity μ ↔ ∀ ⦃A : ℕ → Set Ω⦄, (∀ n, MeasurableSet (A n)) → Antitone A →
      Tendsto (fun n ↦ μ (A n)) atTop (𝓝 (μ (⋂ n, A n))) :=
  Iff.rfl

/-- Logical characterization of `ProbabilityTheory.IsUpperContinuousCapacity`. -/
@[simp, grind =] theorem isUpperContinuousCapacity_iff {μ : Set Ω → ℝ} :
    IsUpperContinuousCapacity μ ↔ ∀ ⦃A : ℕ → Set Ω⦄, (∀ n, MeasurableSet (A n)) → Antitone A →
      Tendsto (fun n ↦ μ (A n)) atTop (𝓝 (μ (⋂ n, A n))) :=
  Iff.rfl

/-- Under lower continuity of a capacity, `μ (⋃ n, A n)` equals `⨆ n, μ (A n)`. -/
theorem IsLowerContinuousCapacity.iUnion_eq_iSup {μ : Set Ω → ℝ} (hlc : IsLowerContinuousCapacity μ)
    (hμ : IsCapacity μ) {A : ℕ → Set Ω} (hm : ∀ n, MeasurableSet (A n))
    (hmono : Monotone A) : μ (⋃ n, A n) = ⨆ n, μ (A n) := by
  have hbdd : BddAbove (Set.range fun n ↦ μ (A n)) :=
    ⟨1, by rintro _ ⟨n, rfl⟩; exact hμ.le_one (hm n)⟩
  have hmono_val : Monotone (fun n ↦ μ (A n)) :=
    fun m n hmn ↦ hμ.mono (hm m) (hm n) (hmono hmn)
  exact tendsto_nhds_unique (hlc hm hmono) (tendsto_atTop_ciSup hmono_val hbdd)

/-- Under upper continuity of a capacity, `μ (⋂ n, A n)` equals `⨅ n, μ (A n)`. -/
theorem IsUpperContinuousCapacity.iInter_eq_iInf {μ : Set Ω → ℝ} (huc : IsUpperContinuousCapacity μ)
    (hμ : IsCapacity μ) {A : ℕ → Set Ω} (hm : ∀ n, MeasurableSet (A n))
    (hanti : Antitone A) : μ (⋂ n, A n) = ⨅ n, μ (A n) := by
  have hbdd : BddBelow (Set.range fun n ↦ μ (A n)) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact hμ.nonneg (hm n)⟩
  have hanti_val : Antitone (fun n ↦ μ (A n)) :=
    fun m n hmn ↦ hμ.mono (hm n) (hm m) (hanti hmn)
  exact tendsto_nhds_unique (huc hm hanti) (tendsto_atTop_ciInf hanti_val hbdd)

end CapacityClasses

section ProbabilityAndDistortion

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Real-valued probability measure `A ↦ P.real A` is a submodular normalized capacity. -/
theorem isSubmodularCapacity_measureReal (P : Measure Ω) [IsProbabilityMeasure P] :
    IsSubmodularCapacity (fun A ↦ P.real A) where
  map_empty := measureReal_empty
  map_univ := probReal_univ
  mono _ _ _ _ hAB := measureReal_mono hAB
  union_add_inter_le _ _ _ hB :=
    (measureReal_union_add_inter hB (measure_ne_top P _) (measure_ne_top P _)).le

/-- Real-valued probability measure `A ↦ P.real A` is lower continuous. -/
theorem isLowerContinuousCapacity_measureReal (P : Measure Ω) [IsProbabilityMeasure P] :
    IsLowerContinuousCapacity (fun A ↦ P.real A) := by
  intro A _ hmono
  have ht := tendsto_measure_iUnion_atTop (μ := P) hmono
  exact (ENNReal.tendsto_toReal (measure_ne_top P _)).comp ht

/-- Real-valued probability measure `A ↦ P.real A` is upper continuous. -/
theorem isUpperContinuousCapacity_measureReal (P : Measure Ω) [IsProbabilityMeasure P] :
    IsUpperContinuousCapacity (fun A ↦ P.real A) := by
  intro A hm hanti
  have ht := tendsto_measure_iInter_atTop (μ := P) (fun n ↦ (hm n).nullMeasurableSet)
    hanti ⟨0, measure_ne_top P _⟩
  exact (ENNReal.tendsto_toReal (measure_ne_top P _)).comp ht

/-- A monotone distortion `u : [0, 1] → ℝ` with `u 0 = 0`, `u 1 = 1` applied to a probability
measure yields a normalized capacity. -/
theorem isCapacity_comp_measureReal (P : Measure Ω) [IsProbabilityMeasure P] {u : ℝ → ℝ}
    (hu0 : u 0 = 0) (hu1 : u 1 = 1) (humono : MonotoneOn u (Set.Icc 0 1)) :
    IsCapacity (fun A ↦ u (P.real A)) where
  map_empty := by simp [hu0]
  map_univ := by simp [hu1]
  mono A B _ _ hAB := humono ⟨measureReal_nonneg, measureReal_le_one⟩
    ⟨measureReal_nonneg, measureReal_le_one⟩ (measureReal_mono hAB)

private lemma concaveOn_submodular_values {u : ℝ → ℝ}
    (huconc : ConcaveOn ℝ (Set.Icc 0 1) u) {a b c d : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (hd : d ∈ Set.Icc (0 : ℝ) 1)
    (hab : a ≤ b) (hcd : c ≤ d) (hbd : b ≤ d) (hsum : d + a = b + c) :
    u d + u a ≤ u b + u c := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · have hdc : d = c := by linarith
    subst hdc; ring_nf; exact le_rfl
  · have hcd_lt : c < d := by linarith
    have hac : a ≤ c := by linarith
    have had_lt : a < d := hab_lt.trans_le hbd
    have hconv : ConvexOn ℝ (Set.Icc 0 1) (-u) := neg_convexOn_iff.mpr huconc
    have h1 := hconv.secant_mono ha hb hd hab_lt.ne' had_lt.ne' hbd
    have h2 := hconv.secant_mono hd ha hc had_lt.ne hcd_lt.ne hac
    simp only [Pi.neg_apply] at h1 h2
    have hslope1 : (u d - u a) / (d - a) ≤ (u b - u a) / (b - a) := by
      have hsub1 : (-u b - -u a) / (b - a) = -((u b - u a) / (b - a)) := by ring
      have hsub2 : (-u d - -u a) / (d - a) = -((u d - u a) / (d - a)) := by ring
      linarith
    have hslope2 : (u d - u c) / (d - c) ≤ (u d - u a) / (d - a) := by
      have hsub1 : (-u a - -u d) / (a - d) = -((u d - u a) / (d - a)) := by
        have hda : d - a ≠ 0 := by linarith
        have had : a - d ≠ 0 := by linarith
        field_simp; ring
      have hsub2 : (-u c - -u d) / (c - d) = -((u d - u c) / (d - c)) := by
        have hdc : d - c ≠ 0 := by linarith
        have hcd' : c - d ≠ 0 := by linarith
        field_simp; ring
      linarith
    have hslope : (u d - u c) / (d - c) ≤ (u b - u a) / (b - a) := hslope2.trans hslope1
    have hpos : 0 < b - a := sub_pos.mpr hab_lt
    have hdc_eq : d - c = b - a := by linarith
    rw [hdc_eq, div_le_div_iff_of_pos_right hpos] at hslope
    linarith

/-- A concave monotone distortion `u : [0, 1] → ℝ` with `u 0 = 0`, `u 1 = 1` applied to a
probability measure yields a submodular normalized capacity. -/
theorem isSubmodularCapacity_comp_measureReal (P : Measure Ω) [IsProbabilityMeasure P]
    {u : ℝ → ℝ} (hu0 : u 0 = 0) (hu1 : u 1 = 1) (humono : MonotoneOn u (Set.Icc 0 1))
    (huconc : ConcaveOn ℝ (Set.Icc 0 1) u) :
    IsSubmodularCapacity (fun A ↦ u (P.real A)) where
  toIsCapacity := isCapacity_comp_measureReal P hu0 hu1 humono
  union_add_inter_le A B _ hB := by
    have hmem : ∀ S : Set Ω, P.real S ∈ Set.Icc (0 : ℝ) 1 :=
      fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩
    exact concaveOn_submodular_values huconc (hmem (A ∩ B)) (hmem A) (hmem B) (hmem (A ∪ B))
      (measureReal_mono Set.inter_subset_left) (measureReal_mono Set.subset_union_right)
      (measureReal_mono Set.subset_union_left)
      (measureReal_union_add_inter hB (measure_ne_top P _) (measure_ne_top P _))

end ProbabilityAndDistortion

section MaxitivePossibility

/-- A completely maxitive possibility measure `μ : Set Ω → ℝ` satisfies `μ ∅ = 0`, `μ Set.univ = 1`,
and `μ (⋃₀ S) = sSup (μ '' S)` for every family `S : Set (Set Ω)`. -/
class IsMaxitivePossibilityMeasure {Ω : Type*} (μ : Set Ω → ℝ) : Prop where
  /-- Empty set has possibility `0`. -/
  map_empty : μ ∅ = 0
  /-- Full space has possibility `1`. -/
  map_univ : μ Set.univ = 1
  /-- Complete union maxitivity over arbitrary families `S : Set (Set Ω)`. -/
  map_sUnion : ∀ S : Set (Set Ω), μ (⋃₀ S) = sSup (μ '' S)

/-- Unfolding characterization of `ProbabilityTheory.IsMaxitivePossibilityMeasure`. -/
theorem isMaxitivePossibilityMeasure_def {Ω : Type*} (μ : Set Ω → ℝ) :
    IsMaxitivePossibilityMeasure μ ↔
      μ ∅ = 0 ∧ μ Set.univ = 1 ∧ ∀ S : Set (Set Ω), μ (⋃₀ S) = sSup (μ '' S) :=
  ⟨fun h ↦ ⟨h.map_empty, h.map_univ, h.map_sUnion⟩, fun ⟨h0, h1, hs⟩ ↦ ⟨h0, h1, hs⟩⟩

/-- Logical characterization of `ProbabilityTheory.IsMaxitivePossibilityMeasure`. -/
@[simp, grind =] theorem isMaxitivePossibilityMeasure_iff {Ω : Type*} {μ : Set Ω → ℝ} :
    IsMaxitivePossibilityMeasure μ ↔
      μ ∅ = 0 ∧ μ Set.univ = 1 ∧ ∀ S : Set (Set Ω), μ (⋃₀ S) = sSup (μ '' S) :=
  isMaxitivePossibilityMeasure_def μ

namespace IsMaxitivePossibilityMeasure

variable {Ω : Type*}

/-- Binary union maxitivity `μ (A ∪ B) = max (μ A) (μ B)`. -/
theorem map_union {μ : Set Ω → ℝ} (hμ : IsMaxitivePossibilityMeasure μ) (A B : Set Ω) :
    μ (A ∪ B) = max (μ A) (μ B) := by
  have h := hμ.map_sUnion ({A, B} : Set (Set Ω))
  rw [Set.sUnion_pair, Set.image_pair, csSup_pair] at h
  exact h

/-- A completely maxitive possibility measure is an elementary possibility measure. -/
theorem toIsPossibilityMeasure {μ : Set Ω → ℝ} (hμ : IsMaxitivePossibilityMeasure μ) :
    IsPossibilityMeasure μ :=
  ⟨hμ.map_empty, hμ.map_univ, hμ.map_union⟩

/-- Unrestricted monotonicity `A ⊆ B → μ A ≤ μ B` of a maxitive possibility measure. -/
theorem mono {μ : Set Ω → ℝ} (hμ : IsMaxitivePossibilityMeasure μ) {A B : Set Ω} (h : A ⊆ B) :
    μ A ≤ μ B :=
  hμ.toIsPossibilityMeasure.mono h

/-- Every event has nonnegative possibility. -/
theorem nonneg {μ : Set Ω → ℝ} (hμ : IsMaxitivePossibilityMeasure μ) (A : Set Ω) :
    0 ≤ μ A :=
  hμ.toIsPossibilityMeasure.nonneg A

/-- Every event has possibility at most `1`. -/
theorem le_one {μ : Set Ω → ℝ} (hμ : IsMaxitivePossibilityMeasure μ) (A : Set Ω) :
    μ A ≤ 1 :=
  hμ.toIsPossibilityMeasure.le_one A

/-- Indexed-family union maxitivity `μ (⋃ i, A i) = ⨆ i, μ (A i)`. -/
theorem map_iUnion {ι : Type*} {μ : Set Ω → ℝ} (hμ : IsMaxitivePossibilityMeasure μ)
    (A : ι → Set Ω) : μ (⋃ i, A i) = ⨆ i, μ (A i) := by
  rw [← Set.sUnion_range, hμ.map_sUnion, ← Set.range_comp]
  rfl

/-- Every maxitive possibility measure on a measurable space is a submodular capacity. -/
instance toIsSubmodularCapacity [MeasurableSpace Ω] (μ : Set Ω → ℝ)
    [hμ : IsMaxitivePossibilityMeasure μ] : IsSubmodularCapacity μ where
  map_empty := hμ.map_empty
  map_univ := hμ.map_univ
  mono _ _ _ _ h := hμ.mono h
  union_add_inter_le A B _ _ := by
    rw [hμ.map_union A B]
    have hi : μ (A ∩ B) ≤ min (μ A) (μ B) :=
      le_min (hμ.mono Set.inter_subset_left) (hμ.mono Set.inter_subset_right)
    linarith [max_add_min (μ A) (μ B)]

/-- Every maxitive possibility measure is lower continuous. -/
theorem isLowerContinuousCapacity [MeasurableSpace Ω] {μ : Set Ω → ℝ}
    (hμ : IsMaxitivePossibilityMeasure μ) : IsLowerContinuousCapacity μ := by
  intro A _ hmono
  have hb : BddAbove (Set.range fun n ↦ μ (A n)) := ⟨1, by rintro _ ⟨n, rfl⟩; exact hμ.le_one _⟩
  have hm : Monotone (fun n ↦ μ (A n)) := fun m n hmn ↦ hμ.mono (hmono hmn)
  rw [hμ.map_iUnion]
  exact tendsto_atTop_ciSup hm hb

end IsMaxitivePossibilityMeasure

/-- A nonnegative point profile `p : Ω → ℝ` with `sSup (Set.range p) = 1` generates a
completely maxitive possibility measure `possSetReal p`. -/
theorem isMaxitivePossibilityMeasure_possSetReal {Ω : Type*} {p : Ω → ℝ}
    (h0 : ∀ ω, 0 ≤ p ω) (hs : sSup (Set.range p) = 1) :
    IsMaxitivePossibilityMeasure (possSetReal p) := by
  have hbdd : BddAbove (Set.range p) := by
    by_contra h
    exact one_ne_zero (hs.symm.trans (Real.sSup_of_not_bddAbove h))
  refine ⟨possSetReal_empty p, (possSetReal_univ p).trans hs, fun S ↦ ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · exact possSetReal_sUnion h0 hbdd hS

end MaxitivePossibility

end ProbabilityTheory

end
